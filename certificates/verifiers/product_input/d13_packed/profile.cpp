// Use the polynomial basis changes and hook factors from the earlier verifier.
#define main previous_interval_main
#include "../d12_even/interval.cpp"
#undef main
#include <array>

struct Profile : Search {
    static constexpr unsigned grid=1U<<18;
    std::vector<mpq_class> single;
    Profile(int width,int height,std::ostream& out):Search(width,height,out),single(q) {
        for(int k=1;k<q;++k) std::cin>>single[k];
    }

    static unsigned ratio_bound(unsigned d,unsigned t) {
        return grid*d/((d+t)*(d+t));
    }

    bool profile(int h) const {
        std::vector<int> up(q),down(q),u(q),v(q);
        Z pos=1,bup=1,bdown=1,cup=1,ddown=1;
        for(int j=0;j<q;++j) {
            up[j]=j<int(prefix.size())?prefix[j]:j;
            down[j]=j<int(prefix.size())?prefix[j]:j+1-h;
            pos*=r+2*q-1+up[j];
            bup*=q-1+up[j];
            bdown*=q-1+down[j];
            cup*=q+up[j];
            ddown*=q-down[j];
            u[j]=q+up[j];
        }
        const Z raw=(factorial*pos-rising*bup)*bdown*ddown;
        if(raw>=0)return true;
        const Z gain=cup*bdown, cost=bup*ddown, mult=factorial*rising;
        const Poly A=polynomial(u,false);
        const Z required=-raw;
        Poly best(q);
        // Include the minimum-mark gain in the same units.
        Z suffix=1;
        for(int k=1;k<q;++k){
            suffix*=q-down[q-k];
            best[k]=choose[k]*suffix;
        }
        for(unsigned t : {8U,4U,16U,2U,32U}) {
            std::vector<unsigned> ratios(q);
            for(int j=0;j<q;++j){
                ratios[j]=std::min(ratio_bound(q-up[j],t),ratio_bound(q-down[j],t));
                v[j]=q+int(t)-up[j];
            }
            std::sort(ratios.begin(),ratios.end());
            const Poly G=polynomial(v,true);
            Z ratio_num=1,price_sum=0;
            for(int k=1;k<q;++k){
                ratio_num*=ratios[k-1];
                // Divide by the dyadic denominator before the small binomial.
                Z shifted=(G[k]*G[k]*ratio_num)>>(18*k);
                Z shared=shifted/choose[k];
                if(shared>best[k]) best[k]=std::move(shared);
                Z inc=gain*best[k]-cost*A[k];
                if(inc<=0) continue;
                if(mult*inc*single[k].get_num()>=required*single[k].get_den()) return true;
                price_sum+=scaled[k]*inc;
            }
            if(mult*price_sum>=required*price_den) return true;
        }
        return false;
    }

    void run(int h) {
        if(covered(h) || profile(h)) {++prefixes;return;}
        if(int(prefix.size())==q) {
            ++leaves;
            for(int j=0;j<q;j++) open<<prefix[j]<<(j+1==q?'\n':' ');
            return;
        }
        const int j=int(prefix.size())+1;
        for(int t=1;t<=h;++t){
            prefix.push_back(j-t);
            run(t);
            prefix.pop_back();
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=4) return 2;
    std::ofstream out(argv[3]);
    Profile search(std::stoi(argv[1]),std::stoi(argv[2]),out);
    if(!std::cin) return 2;
    search.run(search.r);
    std::cout<<"width "<<search.q<<" accepted prefixes "<<search.prefixes
             <<" remaining leaves "<<search.leaves<<std::endl;
}
