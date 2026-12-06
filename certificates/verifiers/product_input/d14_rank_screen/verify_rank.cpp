// Replay Theorem 5.7 pairwise rank prices. A common integer denominator avoids
// rational reductions inside the loop over marked strips at one sector.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <ctime>
#include <fstream>
#include <cstdlib>
#include <map>
#include <sstream>
#include <vector>
using Z=mpz_class;
using Q=mpq_class;
using Mask=unsigned;
using Seq=std::vector<int>;
int first(Mask m){return __builtin_ctz(m);}
int size(Mask m){return __builtin_popcount(m);}
Z binom(int n,int k){Z v;mpz_bin_uiui(v.get_mpz_t(),n,k);return v;}
Q frac(Z n,Z d){Q a(n,d);a.canonicalize();return a;}

struct Checker {
    int q,b,maxDegree=0;
    unsigned long checked=0;
    Seq z;
    Mask all;
    std::vector<Mask> sectors{0};
    std::map<Mask,Q> prices;
    std::vector<Z> hi,lo;
    Checker(int q,const Seq& h):q(q),b(h.size()),all((1U<<b)-1),hi(q+1,1),lo(q+1,1){
        if(q%2==0 || q<15 || q>23 || (b!=q && b!=q-1) || h.front()>13 || h.back()<1 ||
            !std::is_sorted(h.rbegin(),h.rend()))throw std::runtime_error("input type");
        for(int i=0;i<b;++i)z.push_back(i+1-h[i]);
        for(int k=1;k<=q;++k){hi[k]=hi[k-1]*(12+k);lo[k]=lo[k-1]*(q+1-k);}
        for(int i=0;i<b;) {
            int j=i+1;while(j<b && h[i]==h[j])++j;
            size_t n=sectors.size();
            for(int k=j-1;k>=i;--k){
                Mask suffix=((1U<<j)-(1U<<k));
                for(size_t l=0;l<n;++l)sectors.push_back(sectors[l]|suffix);
            }
            i=j;
        }
        std::sort(sectors.begin(),sectors.end());
    }
    void add(Mask y,int k,const Q& price){
        if(price<=0 || size(y)!=q-1 || k<=0 || k>=q-1 || !std::binary_search(sectors.begin(),sectors.end(),y))
            throw std::runtime_error("rank comparison");
        maxDegree=std::max(maxDegree,k);
        prices[y]-=price/q;
        Q factor=price*frac(std::min(binom(q,k),binom(q,q-1-k)),binom(q-1,k)*binom(q,k));
        for(Mask m:sectors)if(size(m)==k && (m&y)==m){
            Z n=1,d=1;
            for(Mask a=m;a;a&=a-1)for(Mask t=m^y;t;t&=t-1){
                int v=z[first(a)]-z[first(t)];n*=v+1;d*=v;
            }
            prices[m]+=factor*frac(n,d);
        }
    }
    bool verify(bool reduced,const std::vector<Q>* extra=nullptr){
        // Confirmed by the independent proper-size tests in Theorem 5.7.
        static const int caps[5][4]={{1,4,7,13},{1,3,5,9},{1,3,5,7},{1,3,4,6},{1,2,4,6}};
        int cap=reduced && maxDegree>0 && maxDegree<=4?caps[(q-15)/2][maxDegree-1]:q;
        Z priceDen=1;
        for(const auto& kv:prices)mpz_lcm(priceDen.get_mpz_t(),priceDen.get_mpz_t(),kv.second.get_den_mpz_t());
        prices.emplace(0,Q(0));
        for(auto it=prices.rbegin();it!=prices.rend();++it)
            for(Mask m=it->first;m;m&=m-1)prices.emplace(m&(m-1),Q(0));
        std::map<Mask,int> idx;
        std::vector<Mask> masks;
        Seq parent,bit;
        std::vector<Z> coeff;
        for(const auto& kv:prices){
            Mask m=kv.first;
            int index=masks.size();
            idx[m]=index;masks.push_back(m);
            parent.push_back(m?idx.at(m&(m-1)):0);bit.push_back(m?first(m):0);
            coeff.push_back(kv.second.get_num()*(priceDen/kv.second.get_den()));
        }
        std::vector<Z> a(b),d(b),terms(masks.size());
        for(size_t row=1;row<sectors.size();++row){
            Mask s=sectors[row];
            int i=size(s);
            if(i>cap && i!=q-1)continue;
            ++checked;
            Z top=1,bottom=1,den=1;
            for(Mask t=s;t;t&=t-1){
                int j=first(t);
                top*=13+2*q-1+z[j];bottom*=q-1+z[j];
                Z n=2*q-i+z[j],v=b-z[j];
                for(Mask u=all^s;u;u&=u-1){
                    int diff=z[j]-z[first(u)];n*=diff;v*=diff+1;
                }
                Q f=frac(n,v);
                if(f<=0)throw std::runtime_error("invalid hook");
                a[j]=f.get_num();d[j]=f.get_den();den*=d[j];
            }
            Z gap=top*lo[i]-(i%2?-1:1)*bottom*hi[i],cost=0;
            terms[0]=den;
            for(size_t t=1;t<masks.size();++t)if((masks[t]&s)==masks[t]){
                int j=bit[t];
                mpz_divexact(terms[t].get_mpz_t(),terms[parent[t]].get_mpz_t(),d[j].get_mpz_t());
                terms[t]*=a[j];
                mpz_addmul(cost.get_mpz_t(),terms[t].get_mpz_t(),coeff[t].get_mpz_t());
            }
            Z slack=den*priceDen*gap-cost*hi[i]*lo[i];
            if(extra){
                const Q& e=extra->at(row);
                if(slack*e.get_den()<e.get_num()*den*priceDen*hi[i]*lo[i])return false;
            }else if(slack<0)return false;
        }
        return true;
    }
};
int main(int argc,char** argv){
    if(argc!=2 && (argc!=3 || std::string(argv[2])!="reduced"))return 2;
    int q=std::stoi(argv[1]),count=0;
    unsigned long total=0;
    std::ofstream timing;
    if(const char* path=std::getenv("LIEB_RANK_PROFILE")){
        timing.open(path);
        if(!timing)return 2;
    }
    std::string line;
    while(std::getline(std::cin,line)){
        auto begin=timing.is_open()?std::clock():0;
        std::istringstream in(line);
        int b,k,n;Mask y;Q w;
        if(!(in>>b) || b<1 || b>q)return 2;
        Seq h(b);
        for(int& x:h)if(!(in>>x))return 2;
        Checker c(q,h);
        if(!(in>>n) || n<=0)return 2;
        int terms=n;
        while(n--){if(!(in>>y>>k>>w))return 2;c.add(y,k,w);}
        if(!c.verify(argc==3)){std::cerr<<"failed row "<<count+1<<std::endl;return 1;}
        if(timing.is_open()){
            for(int x:h)timing<<x<<' ';
            timing<<terms<<' '<<(argc==3?c.checked:c.sectors.size())<<' '
                  <<static_cast<double>(std::clock()-begin)/CLOCKS_PER_SEC<<'\n';
        }
        ++count;total+=argc==3?c.checked:c.sectors.size();
    }
    std::cout<<"width "<<q<<" verified "<<count<<" types "<<total<<(argc==3?" retained nonempty sectors":" sectors")<<std::endl;
}
