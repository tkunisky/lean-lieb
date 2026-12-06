// Apply the exact one-box interval test of Theorem 5.7 at q=13, r=12.
// Read column heights, one restricted type per line. Print unresolved types.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>

using R = mpq_class;
using Z = mpz_class;
int q = 13;
constexpr int r = 12;
struct Sector {
    unsigned mask;
    int size;
    R gap;
};

std::vector<int> contents(const std::vector<int>& heights) {
    std::vector<int> c;
    for (size_t j = 0; j < heights.size(); ++j)
        c.push_back(int(j)+1-heights[j]);
    return c;
}

void sectors(const std::vector<int>& c, int j, unsigned mask, int size,
             const R& high, const R& low, std::vector<Sector>& out) {
    if (j == int(c.size())) {
        out.push_back({mask,size,high-low});
        return;
    }
    // In each row the chosen columns must be a suffix.
    if (!(j && c[j] == c[j-1]+1 && (mask & (1U<<(j-1)))))
        sectors(c,j+1,mask,size,high,low,out);
    sectors(c,j+1,mask|(1U<<j),size+1,
            high*(r+2*q-1+c[j])/(r+size),-low*(q-1+c[j])/(q-size),out);
}

R weight(const std::vector<int>& c, unsigned j, unsigned s) {
    R w=1;
    for (int i=0;i<int(c.size());++i) if (j & (1U<<i))
        for (int t=0;t<int(c.size());++t) if ((s&~j) & (1U<<t)) {
            w*=c[i]-c[t]+1;
            w/=c[i]-c[t];
        }
    return w;
}

int choose(int n, int k) {
    int v=1;
    for (int i=1;i<=k;++i) v=v*(n-i+1)/i;
    return v;
}

R marked(const std::vector<int>& c, const Sector& j, const Sector& s,
         const R& normalizer) {
    if ((j.mask & s.mask) != j.mask) return 0;
    R v=weight(c,j.mask,s.mask)/normalizer;
    for (int i=0;i<int(c.size());++i) if (j.mask & (1U<<i)) {
        v*=2*q-s.size+c[i];
        v/=int(c.size())-c[i];
    }
    return v;
}

bool screen(const std::vector<int>& c, unsigned long& count) {
    std::vector<Sector> ss;
    sectors(c,0,0,0,1,1,ss);
    count+=ss.size();
    const unsigned top=(1U<<c.size())-1;
    std::vector<std::vector<R>> singles;
    std::vector<unsigned> bits;
    for (const auto& j:ss) if (j.size==1) {
        R norm=q*weight(c,j.mask,top);
        bits.push_back(j.mask);
        auto& row=singles.emplace_back();
        for (const auto& s:ss) row.push_back(marked(c,j,s,norm));
    }
    std::vector<R> combined(ss.size());
    for (size_t i=0;i<ss.size();++i) if (ss[i].gap<0) {
        const auto& y=ss[i];
        if (y.size!=q-1) throw std::runtime_error("unexpected negative strip size");
        R norm=choose(q,y.size)*weight(c,y.mask,top);
        std::vector<R> col(ss.size());
        for (size_t k=0;k<bits.size();++k) if (bits[k]&y.mask) {
            R w=weight(c,bits[k],y.mask)*q/y.size;
            for (size_t a=0;a<ss.size();++a) col[a]+=w*singles[k][a];
        }
        for (size_t a=0;a<ss.size();++a) col[a]-=marked(c,y,ss[a],norm);
        if (col[i]>=0) return false;
        R scale=y.gap/col[i];
        for (size_t a=0;a<ss.size();++a) combined[a]+=scale*col[a];
    }
    R lo=0;
    for (size_t a=0;a<ss.size();++a) if (combined[a]<0) {
        R ratio=ss[a].gap/combined[a];
        if (ratio>lo) lo=ratio;
    }
    for (size_t a=0;a<ss.size();++a) if (ss[a].gap<lo*combined[a]) return false;
    return true;
}

int main(int argc,char** argv) {
    if (argc>2) return 2;
    if (argc==2) q=std::stoi(argv[1]);
    if (q<3 || q>21 || q%2==0) throw std::runtime_error("unsupported odd width");
    int total=0,miss=0;
    unsigned long count=0;
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream in(line);
        std::vector<int> h;
        for(int x;in>>x;) h.push_back(x);
        if(int(h.size())<q-1 || int(h.size())>q || !std::is_sorted(h.rbegin(),h.rend()) ||
           h.front()>r || h.back()<1) throw std::runtime_error("invalid heights");
        if(!screen(contents(h),count)) { std::cout<<line<<'\n'; ++miss; }
        if (++total%1000==0) std::cerr<<total<<" types, "<<miss<<" unresolved\n";
    }
    std::cerr<<"finished "<<total<<" types, "<<count<<" sectors, "<<miss<<" unresolved\n";
}
