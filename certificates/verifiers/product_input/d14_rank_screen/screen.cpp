// Exact reduced one-box test. Input lists column heights, one candidate per line.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <sstream>
#include <vector>
using Q=mpq_class;
using Z=mpz_class;
using Seq=std::vector<int>;
using Vec=std::vector<Q>;
using Mat=std::vector<Vec>;

Q frac(Z n,Z d){Q a(n,d);a.canonicalize();return a;}

struct Test {
    int q,r=13;
    Z hiDen=1,loDen=1;
    Q e;
    explicit Test(int width):q(width),e(frac(q+r,q*r)){
        for(int i=0;i<q-1;++i){hiDen*=r+i;loDen*=q-i;}
    }

    bool check(const Seq& h) const {
        int b=h.size();
        Seq z,ends,omit;
        Z hi=1,lo=1,num=1,den=1;
        for(int j=0;j<b;++j){
            int c=j+1-h[j];z.push_back(c);
            hi*=r+2*q-1+c;lo*=q-1+c;
            num*=q+1+c;den*=b-c;
            if(j+1==b || h[j]!=h[j+1])ends.push_back(j);
            if(b==q && (j==0 || h[j]!=h[j-1]))omit.push_back(j);
        }
        if(b==q-1)omit.push_back(-1);
        Vec gaps,diag,lambda(omit.size()),budget;
        bool needed=false;
        for(int j:omit) {
            Z H=hi,L=lo;
            if(j>=0){H/=r+2*q-1+z[j];L/=q-1+z[j];}
            gaps.push_back(frac(H*loDen-L*hiDen,hiDen*loDen));
            needed|=gaps.back()<0;
        }
        if(!needed)return true;
        Vec weights;
        for(int j:ends){
            Z n=1,d=1;
            for(int u=0;u<b;++u)if(u!=j){n*=z[j]-z[u]+1;d*=z[j]-z[u];}
            weights.push_back(frac(n,d));
            budget.push_back(e*q*weights.back()*(b-z[j]));
        }
        Mat cost(omit.size(),Vec(ends.size())),g=cost;
        Vec combined(ends.size());
        for(size_t i=0;i<omit.size();++i){
            const int u=omit[i];
            Z n=num,d=den*q;
            if(u>=0){
                n/=q+1+z[u];d/=b-z[u];
                for(int j=0;j<b;++j)if(j!=u){n*=z[j]-z[u];d*=z[j]-z[u]+1;}
            }
            diag.push_back(frac(n,d));
            Q self=0;
            for(size_t l=0;l<ends.size();++l){
                const int j=ends[l];
                if(j==u)continue;
                const Q ratio=u<0?Q(1):frac(z[j]-z[u],z[j]-z[u]+1);
                cost[i][l]=frac(q,q-1)*weights[l]*ratio;
                g[i][l]=frac(q+1+z[j],q*(b-z[j]))*ratio;
                self+=cost[i][l]*g[i][l];
            }
            if(gaps[i]<0){
                if(self>=diag[i])return false;
                lambda[i]=gaps[i]/(self-diag[i]);
                for(size_t l=0;l<ends.size();++l)combined[l]+=lambda[i]*cost[i][l];
            }
        }
        Vec net(omit.size());
        Q lower=0;
        for(size_t i=0;i<omit.size();++i){
            net[i]=-lambda[i]*diag[i];
            for(size_t l=0;l<ends.size();++l)net[i]+=combined[l]*g[i][l];
            if(net[i]<0){Q bound=gaps[i]/net[i];if(bound>lower)lower=bound;}
        }
        for(size_t i=0;i<omit.size();++i)if(lower*net[i]>gaps[i])return false;
        for(size_t l=0;l<ends.size();++l)if(lower*combined[l]>budget[l])return false;
        return true;
    }
};

int main(int argc,char**argv) {
    if(argc!=2)return 2;
    const int q=std::stoi(argv[1]);
    if(q<15 || q>23 || !(q%2))return 2;
    Test test(q);
    std::string line;
    int count=0,open=0;
    while(std::getline(std::cin,line)){
        std::istringstream in(line);Seq h;
        for(int t;in>>t;)h.push_back(t);
        if((int(h.size())!=q && int(h.size())!=q-1) || h.front()>13 ||
            h.back()<1 || !std::is_sorted(h.rbegin(),h.rend()))return 2;
        if(!test.check(h)){++open;std::cout<<line<<'\n';}
        if(++count%50000==0)std::cerr<<"q "<<q<<" candidates "<<count<<" open "<<open<<std::endl;
    }
    std::cerr<<"q "<<q<<" final candidates "<<count<<" open "<<open<<std::endl;
}
