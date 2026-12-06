// Type-specific shared prices on proper-strip corners. Compile with GMP.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <vector>
using Z=mpz_class;
using Q=mpq_class;
using Seq=std::vector<int>;
using Poly=std::vector<Z>;
using Matrix=std::vector<Poly>;

Z determinant(Matrix a) {
    const int n=a.size();
    Z prev=1;
    int sign=1;
    for(int i=0;i<n-1;++i) {
        if(!a[i][i]) {
            int j=i+1;
            while(j<n && !a[j][i]) ++j;
            if(j==n)return 0;
            std::swap(a[i],a[j]);sign=-sign;
        }
        const Z pivot=a[i][i];
        for(int j=i+1;j<n;++j) for(int k=i+1;k<n;++k) {
            Z v=pivot*a[j][k]-a[j][i]*a[i][k];
            mpz_divexact(a[j][k].get_mpz_t(),v.get_mpz_t(),prev.get_mpz_t());
        }
        prev=pivot;
    }
    return sign*a.back().back();
}

struct Row {
    Q gap;
    Poly coeff;
    std::vector<double> ratio;
};

struct Test {
    int q,r=12;
    const unsigned grid=4096;
    std::vector<Z> bin,fact;
    std::unordered_map<unsigned,Row> cache;
    unsigned long solves=0;
    Test(int q):q(q),bin(q+1),fact(q+1) {
        bin[0]=fact[0]=1;
        for(int k=1;k<=q;++k){bin[k]=bin[k-1]*(q-k+1)/k;fact[k]=fact[k-1]*k;}
    }
    Row compute(const Seq &s) const {
        const int n=s.size();
        Z top=1,bottom=1,highden=1,lowden=1;
        Poly a(n+1);a[0]=1;
        for(int j=0;j<n;j++) {
            const int c=s[j];
            top*=r+2*q-1+c;bottom*=q-1+c;
            highden*=r+j;lowden*=q-j;
            for(int k=j+1;k>=1;k--)a[k]+=(2*q-n+c+j+1-k)*a[k-1];
        }
        Q h(top*lowden-(n%2?-1:1)*bottom*highden,highden*lowden);h.canonicalize();
        std::vector<double> ratio(n+1);
        for(int k=1;k<=n;k++)ratio[k]=a[k].get_d()/h.get_d();
        return {h,a,ratio};
    }
    const Row& row(unsigned mask) {
        auto it=cache.find(mask);
        if(it!=cache.end())return it->second;
        Seq s;
        for(int c=1-r;c<q;c++)if(mask&(1U<<(c+r-1)))s.push_back(c);
        return cache.emplace(mask,compute(s)).first->second;
    }
    std::vector<Q> benefits(const Seq &z,const Row& full) const {
        Z den=1,binprod=1,plus=1,minus=1;
        Seq u;
        for(int i=0;i<q;i++) {
            binprod*=fact[i];
            for(int j=0;j<i;j++)den*=z[i]-z[j];
            plus*=q+z[i];minus*=q-z[i];
            unsigned a=std::sqrt(double(grid)*grid*(q-z[i]));
            if(1ULL*a*a>1ULL*grid*grid*(q-z[i]))throw std::runtime_error("root");
            u.push_back(a);
        }
        den/=binprod;
        Z bound;mpz_ui_pow_ui(bound.get_mpz_t(),1+*std::max_element(u.begin(),u.end()),q);
        bound*=den;
        const unsigned bits=mpz_sizeinbase(bound.get_mpz_t(),2);
        Matrix mat(q,Poly(q));
        for(int i=0;i<q;i++)for(int k=0;k<q;k++){
            Z a,b;
            mpz_bin_uiui(a.get_mpz_t(),z[i]-z[0],k);
            mpz_bin_uiui(b.get_mpz_t(),z[i]-z[0]+1,k);
            mat[i][k]=a+((u[i]*b)<<bits);
        }
        Z value=determinant(std::move(mat)),power=1,mask=(Z(1)<<bits)-1;
        std::vector<Q> out(q);
        for(int k=0;k<q;k++) {
            Z part=value&mask;
            if(k==0 && part!=den)throw std::runtime_error("constant");
            value>>=bits;
            if(k){
                Q g(plus*part*part,minus*bin[k]*den*den*power*power);
                g.canonicalize();
                out[k]=(g-full.coeff[k])/(-full.gap);
            }
            power*=grid;
        }
        Z last=den;for(int a:u)last*=a;
        if(value!=last)throw std::runtime_error("leading");
        return out;
    }
    // Floating packing LP. A proposed price is always checked over the rationals.
    bool packed(const std::vector<const Row*>& rows,const std::vector<Q>& benefit) const {
        const int n=q-1,m=rows.size();
        std::vector<double> norm(n,0);
        for(auto &a:rows)for(int j=0;j<n && j+1<int(a->ratio.size());j++)
            norm[j]=std::max(norm[j],a->ratio[j+1]);
        std::vector<std::vector<double>> tab(m+1,std::vector<double>(n+1));
        std::vector<int> basic(m),nonbasic(n);
        for(int j=0;j<n;++j) {
            if(norm[j]<=0)return false;
            nonbasic[j]=j;
            tab[m][j]=-benefit[j+1].get_d()/norm[j];
        }
        for(int i=0;i<m;++i){
            basic[i]=n+i;tab[i][n]=1;
            for(int j=0;j<n && j+1<int(rows[i]->ratio.size());++j)
                tab[i][j]=rows[i]->ratio[j+1]/norm[j];
        }
        for(int step=0;step<150;++step) {
            int in=0;
            for(int j=1;j<n;j++) if(tab[m][j]<tab[m][in])in=j;
            if(tab[m][in]>=-1e-11 || tab[m][n]>1.00001)break;
            int leave=-1;
            for(int i=0;i<m;i++) if(tab[i][in]>1e-11 &&
                (leave<0 || tab[i][n]/tab[i][in]<tab[leave][n]/tab[leave][in]))leave=i;
            if(leave<0)return false;
            double pivot=tab[leave][in];
            for(int i=0;i<=m;i++) if(i!=leave) {
                double f=tab[i][in]/pivot;
                for(int j=0;j<=n;j++) if(j!=in)tab[i][j]-=f*tab[leave][j];
                tab[i][in]=-f;
            }
            for(int j=0;j<=n;j++)if(j!=in)tab[leave][j]/=pivot;
            tab[leave][in]=1/pivot;
            std::swap(basic[leave],nonbasic[in]);
        }
        if(tab[m][n]<0.9999999)return false;
        std::vector<std::pair<int,Q>> price;
        Q paid=0;
        for(int i=0;i<m;i++)if(basic[i]<n && tab[i][n]>1e-13) {
            int k=basic[i]+1;
            double raw=0.99999999*tab[i][n]/norm[k-1];
            if(!std::isfinite(raw) || raw<=0)return false;
            Q p(raw);
            price.push_back({k,p});
            paid+=p*benefit[k];
        }
        if(paid<1)return false;
        for(auto a:rows){
            Q cost=0;
            for(auto &kv:price)if(kv.first<int(a->coeff.size()))cost+=kv.second*a->coeff[kv.first];
            if(cost>a->gap)return false;
        }
        return true;
    }
    bool prove(const Seq &z) {
        if(cache.size()>60000)cache.clear();
        Row full=compute(z);
        if(full.gap>=0)return true;
        auto benefit=benefits(z,full);
        std::vector<const Row*> rows;
        Seq pre(q+1),suf(q+1);
        for(int j=1;j<=q;j++) {
            pre[j]=pre[j-1]|(1U<<(z[j-1]+r-1));
            suf[j]=suf[j-1]|(1U<<(z[q-j]+r-1));
        }
        for(int i=1;i<q;i++)for(int j=0;j<=i;j++) {
            auto &a=row(pre[j]|suf[i-j]);
            if(a.gap<=0)throw std::runtime_error("proper gap");
            rows.push_back(&a);
        }
        // Each comparison checks the required price against every proper corner.
        for(int k=1;k<q;k++) {
            double gain=benefit[k].get_d();
            if(gain<=0)continue;
            bool good=true;
            for(auto a:rows)if(k<int(a->ratio.size()) && gain<0.9999999*a->ratio[k]){good=false;break;}
            if(!good)continue;
            for(auto a:rows)if(k<int(a->coeff.size()) && benefit[k]*a->gap<a->coeff[k]){good=false;break;}
            if(good)return true;
        }
        return packed(rows,benefit);
    }
};
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    Test t(std::stoi(argv[1]));
    if(t.q+t.r-1>31)return 2;
    std::ifstream in(argv[2]);std::ofstream out(argv[3]);
    if(!in || !out)return 2;
    std::string line;
    unsigned long count=0,open=0;
    while(std::getline(in,line)) {
        std::istringstream is(line);Seq z(t.q);
        for(int& x:z)if(!(is>>x))return 2;
        if(!std::is_sorted(z.begin(),z.end()) || z[0]<1-t.r || z.back()>=t.q)return 2;
        if(!t.prove(z)){out<<line<<'\n';++open;}
        if(++count%5000==0)std::cout<<"tested "<<count<<" remaining "<<open<<std::endl;
    }
    std::cout<<"width "<<t.q<<" tested "<<count<<" remaining "<<open<<std::endl;
    return 0;
}
