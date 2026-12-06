// Combine exact canonical corner columns, unmarked shared gains and full-marked ranks.
#define CORNER_LIBRARY
#include "corners.cpp"
struct Problem {
    int q;
    Test local;
    SignedKernel sk;
    std::vector<SignedKernel> further;
    std::vector<std::vector<int>> choose;
    Problem(int q):q(q),local(q),sk(q),choose(q+1,Seq(q+1)){
        for(int k=2;k<=4;k++)further.emplace_back(q,k);
        for(int n=0;n<=q;n++){
            choose[n][0]=1;for(int i=1;i<=n;i++)choose[n][i]=choose[n-1][i-1]+choose[n-1][i];
        }
    }
    std::vector<Q> fullmark(Mask s,const Row& row){
        int i=size(s);Z den=1;
        for(Mask t=s;t;t&=t-1)den*=q-node(t);
        Poly terms(i+1);Z rise=1;
        for(int j=i;j>=0;j--){terms[j]=row.coeff[j]*rise;rise*=3*q-j;}
        std::vector<Q> v(q+1);
        for(int k=1;k<=i;k++) {
            Z n=0;
            for(int j=k;j<=i;j++)n+=((j-k)%2?-1:1)*choose[j][k]*terms[j];
            v[k]=frac(n,den*local.bin[k]*local.bin[k]);
        }
        return v;
    }
    // Every column is a unit repair at the full strip. Find nonnegative shares.
    bool certify(const std::vector<std::vector<Q>>& cols,const Seq& rewards,std::vector<double>* dual=nullptr) const {
        if(cols.empty())return false;
        int n=cols.size(),m=cols[0].size()+1;
        std::vector<std::vector<double>> tab(m+1,std::vector<double>(n+1));
        Seq basic(m),nonbasic(n);
        for(int j=0;j<n;j++){
            nonbasic[j]=j;
            for(int i=0;i<m-1;i++)tab[i][j]=cols[j][i].get_d();
            tab[m-1][j]=rewards[j];tab[m][j]=-rewards[j];
        }
        for(int i=0;i<m;i++){basic[i]=n+i;tab[i][n]=1;}
        tab[m-1][n]=1.01;
        for(int step=0;step<160 && tab[m][n]<1.000001;step++) {
            int in=0;
            for(int j=1;j<n;j++)if(tab[m][j]<tab[m][in])in=j;
            if(tab[m][in]>=-1e-11)break;
            int leave=-1;
            for(int i=0;i<m;i++)if(tab[i][in]>1e-13 &&
                (leave<0 || tab[i][n]/tab[i][in]<tab[leave][n]/tab[leave][in]))leave=i;
            if(leave<0)return false;
            double pivot=tab[leave][in];
            for(int i=0;i<=m;i++)if(i!=leave) {
                double f=tab[i][in]/pivot;
                for(int j=0;j<=n;j++)if(j!=in)tab[i][j]-=f*tab[leave][j];
                tab[i][in]=-f;
            }
            for(int j=0;j<=n;j++)if(j!=in)tab[leave][j]/=pivot;
            tab[leave][in]=1/pivot;std::swap(basic[leave],nonbasic[in]);
        }
        if(dual){
            dual->assign(m-1,0.0);
            for(int j=0;j<n;j++)if(nonbasic[j]>=n && nonbasic[j]<n+m-1)
                (*dual)[nonbasic[j]-n]=std::max(0.,tab[m][j]);
            double sum=std::accumulate(dual->begin(),dual->end(),0.);
            if(sum>0)for(auto &x:*dual)x/=sum;
        }
        if(tab[m][n]<0.9999999)return false;
        std::vector<std::pair<int,int>> w;long den=0;
        for(int i=0;i<m;i++)if(basic[i]<n && tab[i][n]>1e-10){
            int v=std::lround(1e8*tab[i][n]);
            if(v>0){w.push_back({basic[i],v});den+=long(v)*rewards[basic[i]];}
        }
        if(den<=0)return false;
        for(int i=0;i<m-1;i++){
            Q v=0;for(auto& kv:w)v+=kv.second*cols[kv.first][i];
            if(v>den)return false;
        }
        return true;
    }
    std::unordered_map<Mask,std::vector<Q>> moments_cache;
    const std::vector<Q>& moments(Mask s,const Row& row){
        auto it=moments_cache.find(s);
        if(it!=moments_cache.end())return it->second;
        return moments_cache.emplace(s,fullmark(s,row)).first->second;
    }
    int run(const Seq& z,int orders,bool adapt){
        if(local.cache.size()>60000)local.cache.clear();
        if(moments_cache.size()>20000)moments_cache.clear();
        Mask top=mask(z);
        auto ss=strips(top);
        ss.erase(std::remove(ss.begin(),ss.end(),0),ss.end());
        ss.erase(std::remove(ss.begin(),ss.end(),top),ss.end());
        std::vector<const Row*> rows;
        for(auto s:ss)rows.push_back(&local.row(s));
        const Row& full=local.row(top);
        if(full.gap>=0)return 0;
        Q B=-full.gap;
        std::vector<std::vector<Q>> cols;
        auto gain=local.benefits(z,full);
        auto vtop=moments(top,full);
        for(int k=1;k<q;k++){
            if(gain[k]>0){
                auto& v=cols.emplace_back();
                for(auto r:rows)v.push_back(k<int(r->coeff.size()) ? r->coeff[k]/(gain[k]*r->gap):Q(0));
            }
            Q mk=(vtop[q]-local.bin[k]*vtop[k])/B;
            if(mk>0){
                auto& v=cols.emplace_back();
                for(size_t i=0;i<ss.size();i++)v.push_back(local.bin[k]*moments(ss[i],*rows[i])[k]/(mk*rows[i]->gap));
            }
        }
        Seq rewards(cols.size(),1);
        if(certify(cols,rewards))return 1;
        ss.push_back(top);
        for(auto it=z.rbegin();it!=z.rend();++it){
            int c=*it;if(top&bit(c+1))continue;
            auto col=sk.column(z,c,ss);
            if(col.back()>=0)continue;
            Q scale=-B/col.back();
            col.pop_back();
            for(size_t i=0;i<col.size();i++)col[i]*=scale/rows[i]->gap;
            cols.push_back(std::move(col));
            rewards.push_back(1);
            if(certify(cols,rewards))return 2;
        }
        for(int k=2;k<=orders;k++){
            for(Mask j:ss)if(size(j)==k){
                auto col=further[k-2].marked_column(z,j,ss);
                if(col.back()>=0)continue;
                Q scale=-B/col.back();col.pop_back();
                for(size_t i=0;i<col.size();i++)col[i]*=scale/rows[i]->gap;
                cols.push_back(std::move(col));rewards.push_back(1);
                if(certify(cols,rewards))return 2;
            }
        }
        if(adapt)for(int step=0;step<16;step++){
            std::vector<double> dual;
            if(certify(cols,rewards,&dual))return 3;
            if(dual.empty())break;
            auto state=dual;
            for(size_t i=0;i<rows.size();i++)state[i]*=B.get_d()/rows[i]->gap.get_d();
            state.push_back(1);
            bool added=false;
            for(Mask j:ss)if(size(j)<=orders){
                int k=size(j);
                auto col=(k==1? sk:further[k-2]).marked_column(z,j,ss,&state);
                double expectation=0;
                for(size_t i=0;i<ss.size();i++)expectation+=state[i]*col[i].get_d();
                if(expectation>=-1e-10)continue;
                int reward=sgn(-col.back());
                Q scale=col.back()!=0 ? B/abs(col.back()) : Q(1);
                col.pop_back();
                for(size_t i=0;i<col.size();i++)col[i]*=scale/rows[i]->gap;
                cols.push_back(std::move(col));rewards.push_back(reward);added=true;
            }
            if(!added)break;
        }
        return -1;
    }
};
int main(int argc,char** argv) {
    if(argc<4 || argc>6)return 2;
    int orders=argc>=5?std::stoi(argv[4]):1;
    if(orders<1 || orders>4)return 2;
    int q=std::stoi(argv[1]);if(q<3 || q>20)return 2;
    Problem test(q);std::ifstream in(argv[2]);std::ofstream out(argv[3]);
    if(!in || !out)return 2;
    std::string line;unsigned long count=0,open=0,marked=0;
    while(std::getline(in,line)){
        Seq z(q);std::istringstream is(line);
        for(auto& x:z)if(!(is>>x))return 2;
        int result=test.run(z,orders,argc==6);
        if(result<0){++open;out<<line<<'\n';}
        if(result==1)++marked;
        if(++count%250==0)std::cout<<"tested "<<count<<" marked "<<marked<<" remaining "<<open<<std::endl;
    }
    std::cout<<"width "<<q<<" tested "<<count<<" marked "<<marked<<" remaining "<<open<<std::endl;
}
