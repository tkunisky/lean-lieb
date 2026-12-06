// The canonical one-corner signs, from the one-hole formula for a full Pieri swap.
#define main local_price_main
#include "local.cpp"
#undef main
#include <cstdlib>
#include <utility>
#include <numeric>
#include <iomanip>
using Mask=unsigned;
static constexpr int origin=11;
static int size(Mask s){return __builtin_popcount(s);}
static int node(Mask s){return __builtin_ctz(s)-origin;}
static Mask bit(int x){return 1U<<(x+origin);}
static Seq values(Mask s){Seq v;for(;s;s&=s-1)v.push_back(node(s));return v;}
static Mask mask(const Seq& v){Mask s=0;for(int x:v)s|=bit(x);return s;}
static std::vector<Mask> strips(Mask s) {
    std::vector<Mask> out{0};
    while(s) {
        Mask lo=s&-s,run=lo;s^=lo;
        while((lo<<1) && (s&(lo<<1))){lo<<=1;run|=lo;s^=lo;}
        const auto n=out.size();
        for(Mask t=run;t;t&=t-1)for(size_t i=0;i<n;++i)out.push_back(out[i]|t);
    }
    return out;
}
static Q frac(const Z&a,const Z&b){Q v(a,b);v.canonicalize();return v;}

struct SignedKernel {
    int q,p;
    Poly fact;
    std::unordered_map<Mask,Z> vand_cache;
    struct Term{Mask mark;Z coefficient;};
    struct Expansion{Z den;std::vector<Term> terms;};
    std::unordered_map<Mask,Expansion> exp_cache;
    SignedKernel(int q,int k=1):q(q),p(q-k),fact(400) {
        fact[0]=1;for(int i=1;i<int(fact.size());i++)fact[i]=fact[i-1]*i;
    }
    Z vand(Mask s) {
        auto it=vand_cache.find(s);
        if(it!=vand_cache.end())return it->second;
        Z val=1;
        for(Mask a=s;a;a&=a-1)for(Mask b=a&(a-1);b;b&=b-1)val*=node(b)-node(a);
        if(vand_cache.size()>70000)vand_cache.clear();
        vand_cache.emplace(s,val);return val;
    }
    const Expansion& expansion(Mask s) {
        auto it=exp_cache.find(s);if(it!=exp_cache.end())return it->second;
        if(exp_cache.size()>6000)exp_cache.clear();
        int i=size(s);
        Expansion e{vand(s)*(fact[p]/fact[p-i]),{}};
        for(Mask k:strips(s)){
            Z v=vand((s^k)|(k<<1));
            for(Mask a=k;a;a&=a-1)v*=q+p-i+node(a);
            for(Mask a=s^k;a;a&=a-1)v*=1-q-node(a);
            e.terms.push_back({k,std::move(v)});
        }
        return exp_cache.emplace(s,std::move(e)).first->second;
    }
    struct Output{Q pi;std::vector<Q> factors;bool negative;Seq shape;};
    // Enumerate a horizontal addition via the prefixes of equal-height columns
    // that receive new cells, with the remaining new cells placed in row one.
    // The reduced determinants on the exceptional content runs select the full-sector sign exactly.
    bool full_sign(const Seq& z,Mask mark,unsigned K,const Seq& h) {
        const int b=h.size(),first=p-size(K);
        int overlap=0;
        Seq y,extra;
        for(int j=0;j<q;j++) {
            if(mark&bit(z[j])){
                if(K&(1U<<j))extra.push_back(j-h[j]);
            }else if(K&(1U<<j))++overlap;
            else y.push_back(z[j]);
        }
        std::vector<std::pair<int,int>> runs;
        for(int x:extra){
            if(runs.empty() || runs.back().second+1!=x)runs.push_back({x,x});
            else runs.back().second=x;
        }
        if(runs.empty())return overlap%2;
        auto A=[&](int x){Z v=b+first-x;for(auto t:runs)v*=t.second+1-x;return v;};
        auto B=[&](int x){Z v=b-x;for(auto t:runs)v*=t.first-x;return v;};
        int d=runs.size();Matrix V(d,Poly(d)),W=V;
        for(int i=0;i<d;i++){
            int l=runs[i].first,u=runs[i].second;
            Z w=1;for(int x=l+1;x<=u+1;x++)w*=B(x);
            for(int x=l;x<=u+1;x++){
                if(x>l){w*=A(x-1);Z denom=B(x);mpz_divexact(w.get_mpz_t(),w.get_mpz_t(),denom.get_mpz_t());}
                Z py=1;for(int a:y)py*=x-a;
                Z moment=w;
                for(int j=0;j<d;j++){V[i][j]+=moment;W[i][j]+=moment*py;moment*=x;}
            }
        }
        Z den=determinant(std::move(V));if(!den)throw std::runtime_error("singular run functionals");
        Z num=determinant(std::move(W));if(!num)return false;
        int sign=sgn(num)*sgn(den)*(overlap%2?-1:1);
        for(int x:y)sign*=sgn(B(x));
        if(!sign)throw std::runtime_error("uncancelled run pole");
        return sign<0;
    }
    std::vector<Output> outputs(const Seq& z,Mask mark,bool all) {
        Seq h;
        for(int l=0;l<q;l++)h.push_back(l+1-z[l]-bool(mark&bit(z[l])));
        while(!h.empty() && !h.back())h.pop_back();
        if(h.empty())throw std::runtime_error("empty residual long shape");
        int b=h.size(),len=h[0]+1;
        Seq mu(len);
        for(int ht:h)for(int i=0;i<ht;i++)mu[i]++;
        auto degree=[&](const Seq& shape) {
            Z v=fact[std::accumulate(shape.begin(),shape.end(),0)];
            Z den=1;
            for(int i=0;i<len;i++){
                den*=fact[shape[i]+len-1-i];
                for(int j=i+1;j<len;j++)v*=shape[i]-shape[j]+j-i;
            }
            Z result;mpz_divexact(result.get_mpz_t(),v.get_mpz_t(),den.get_mpz_t());return result;
        };
        int n=std::accumulate(mu.begin(),mu.end(),0);
        Z induced=(fact[n+p]/(fact[p]*fact[n]))*degree(mu);
        std::vector<unsigned> choices{0};
        for(int i=0;i<b;){
            int end=i+1;while(end<b && h[end]==h[i])end++;
            int old=choices.size();unsigned section=0;
            for(int k=i;k<end;k++){
                section|=1U<<k;
                for(int j=0;j<old;j++)choices.push_back(choices[j]|section);
            }
            i=end;
        }
        std::vector<Output> out;
        for(unsigned K:choices){
            if(size(K)>p)continue;
            bool negative=all ? false : full_sign(z,mark,K,h);
            if(!all && !negative)continue;
            Seq nu=mu,newcells;
            for(int j=0;j<b;j++)if(K&(1U<<j)){nu[h[j]]++;newcells.push_back(j-h[j]);}
            int extra=p-size(K);nu[0]+=extra;
            for(int j=0;j<extra;j++)newcells.push_back(b+j);
            Output o{frac(degree(nu),induced),{},negative,nu};
            for(int j=0;j<q;j++)if(!(mark&bit(z[j]))) {
                if(K&(1U<<j)){o.factors.emplace_back(0);continue;}
                Z num=1,den=1;
                for(int x:newcells){num*=x-z[j]+1;den*=x-z[j];}
                if(!den)throw std::runtime_error("unshared pole");
                o.factors.push_back(frac(num,den));
            }
            out.push_back(std::move(o));
        }
        return out;
    }
    std::vector<Q> marked_column(const Seq& z,Mask mark,const std::vector<Mask>& labels,
                          const std::vector<double>* state=nullptr,std::vector<Seq>* selection=nullptr) {
        const Mask old=mask(z)^mark;
        const Seq zz=values(old);
        auto ks=strips(old);
        std::sort(ks.begin(),ks.end());
        std::unordered_map<Mask,int> ids;
        for(size_t i=0;i<ks.size();i++)ids[ks[i]]=i;
        Seq parent(ks.size()),site(ks.size());
        for(size_t i=1;i<ks.size();i++){
            parent[i]=ids.at(ks[i]&(ks[i]-1));
            site[i]=std::lower_bound(zz.begin(),zz.end(),node(ks[i]))-zz.begin();
        }
        // Earlier checkpoints chose multi-cell full-sector signs by evaluating
        // the spectrum in floating point. Every chosen column is replayed exactly.
        std::vector<double> canonical;
        if(!state && size(mark)>1 && std::getenv("LIEB_NUMERIC_SIGN_SELECTION")){
            auto it=std::find(labels.begin(),labels.end(),mask(z));
            if(it==labels.end())throw std::runtime_error("missing full sector");
            canonical.assign(labels.size(),0.0);
            canonical[it-labels.begin()]=1;state=&canonical;
        }
        auto selected=outputs(z,mark,state!=nullptr);
        if(state) {
            std::vector<long double> dual(ks.size()),symbol(ks.size());
            for(size_t i=0;i<labels.size();i++) {
                Mask s=labels[i];
                if(!((*state)[i]>0) || (s&mark)!=mark)continue;
                Mask t=s^mark;const auto& ex=expansion(t);
                long double g=1;
                for(Mask J=mark;J;J&=J-1){
                    int c=node(J);g*=((long double)2*q-size(s)+c)/(q+c);
                    for(Mask m=t;m;m&=m-1)g*=((long double)c+1-node(m))/(c-node(m));
                }
                long double sc=(*state)[i]*g/ex.den.get_d();
                for(auto &v:ex.terms)dual[ids.at(v.mark)]+=sc*v.coefficient.get_d();
            }
            for(auto& o:selected) {
                symbol[0]=1;
                long double result=dual[0];
                for(size_t i=1;i<ks.size();i++) {
                    symbol[i]=symbol[parent[i]]*o.factors[site[i]].get_d();
                    result+=dual[i]*symbol[i];
                }
                o.negative=result<0;
            }
            selected.erase(std::remove_if(selected.begin(),selected.end(),[](const Output& o){return !o.negative;}),selected.end());
        }
        if(selection)for(auto& o:selected)selection->push_back(o.shape);
        Z den=1;
        for(auto &o:selected){
            Z d=o.pi.get_den();for(auto &f:o.factors)d*=f.get_den();
            mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),d.get_mpz_t());
        }
        Poly aggregate(ks.size()),v(ks.size());
        for(auto &o:selected){
            v[0]=(den/o.pi.get_den())*o.pi.get_num();aggregate[0]+=v[0];
            for(size_t i=1;i<ks.size();i++){
                const auto& f=o.factors[site[i]];
                if(!f || !v[parent[i]]){v[i]=0;continue;}
                mpz_divexact(v[i].get_mpz_t(),v[parent[i]].get_mpz_t(),f.get_den_mpz_t());
                v[i]*=f.get_num();aggregate[i]+=v[i];
            }
        }
        std::vector<Q> col;col.reserve(labels.size());
        for(Mask s:labels){
            if((s&mark)!=mark){col.emplace_back(0);continue;}
            Mask t=s^mark;const auto& ex=expansion(t);
            Z val=0;
            for(const auto& v:ex.terms)val+=v.coefficient*aggregate[ids.at(v.mark)];
            Q cost=fact[q]/(fact[p]*fact[q-p])-1+2*frac(val,den*ex.den);
            Z n=1,d=1;
            for(Mask J=mark;J;J&=J-1){
                int c=node(J);n*=2*q-size(s)+c;d*=q+c;
                for(Mask m=t;m;m&=m-1){n*=c+1-node(m);d*=c-node(m);}
            }
            col.push_back(cost*frac(n,d));
        }
        return col;
    }
    std::vector<Q> column(const Seq& z,int c,const std::vector<Mask>& labels,const std::vector<double>* state=nullptr){
        return marked_column(z,bit(c),labels,state);
    }
};

#ifndef CORNER_LIBRARY
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int q=std::stoi(argv[1]);SignedKernel sk(q);Seq z(q);
    for(int &v:z)std::cin>>v;
    if(!std::cin)return 2;
    auto labels=strips(mask(z));
    for(int c:z)if(!(mask(z)&bit(c+1))) {
        auto col=sk.column(z,c,labels);
        for(size_t i=0;i<labels.size();i++)std::cout<<c<<' '<<labels[i]<<' '<<col[i]<<'\n';
    }
}
#endif
