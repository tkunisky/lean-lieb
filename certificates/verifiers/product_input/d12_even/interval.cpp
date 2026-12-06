// Exact prefix bounds for the ordinary and shared hook gains. Link with GMP.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Z = mpz_class;
using Poly = std::vector<Z>;

struct Search {
    int q, r;
    Z factorial=1, rising=1, price_den=1;
    std::vector<mpq_class> prices;
    Poly scaled, choose;
    std::vector<int> prefix;
    unsigned long prefixes=0, leaves=0;
    std::ostream& open;

    Search(int width,int height,std::ostream& file):q(width),r(height),open(file) {
        prices.resize(q);
        scaled.resize(q);
        choose.resize(q);
        choose[0]=1;
        for(int k=1;k<=q;k++) {
            factorial*=k;
            rising*=r+k-1;
            if(k==q) break;
            choose[k]=choose[k-1]*(q-k+1)/k;
            std::cin>>prices[k];
            mpz_lcm(price_den.get_mpz_t(),price_den.get_mpz_t(),prices[k].get_den_mpz_t());
        }
        for(int k=1;k<q;k++) scaled[k]=prices[k].get_num()*(price_den/prices[k].get_den());
    }

    // Coefficients in decreasing degree, in the falling or rising factorial basis.
    Poly polynomial(const std::vector<int>& roots,bool rising_basis) const {
        Poly coef(q+1);
        coef[0]=1;
        int n=0;
        for(int x:roots) {
            n++;
            for(int k=n;k>=1;k--)
                coef[k]+=(x+(rising_basis ? -(n-k) : n-k))*coef[k-1];
        }
        return coef;
    }

    // Test every completion between contents with future heights 1 and h.
    bool covered(int h) const {
        std::vector<int> up(q),down(q);
        Z high=1,den_up=1,den_down=1,plus_up=1,minus_down=1;
        for(int j=0;j<q;j++) {
            up[j]=j<int(prefix.size()) ? prefix[j] : j;
            down[j]=j<int(prefix.size()) ? prefix[j] : j+1-h;
            high*=r+2*q-1+up[j];
            den_up*=q-1+up[j];
            den_down*=q-1+down[j];
            plus_up*=q+up[j];
            minus_down*=q-down[j];
        }
        Z raw=factorial*high-rising*den_up;
        if(raw>=0) return true;
        Z coeff=raw*den_down*minus_down*price_den;
        const Z cost_pref=den_up*minus_down;
        const Z gain_pref=plus_up*den_down;
        const Z multiplier=factorial*rising;
        int first=q*(2*q-1)-q*(q-1)/2;
        for(int x:up) first+=x;
        Z old=choose[1]*(q-down.back())*gain_pref-first*cost_pref;
        if(old>0 && coeff+scaled[1]*multiplier*old>=0) return true;

        int a=int(std::sqrt(q-up.back()));
        int b=int(std::sqrt(q-down.front()-1))+1;
        if(a*a>q-up.back() || b*b<q-down.front()) throw std::runtime_error("chord range");
        std::vector<int> u(q),v(q);
        for(int j=0;j<q;j++){u[j]=q+up[j];v[j]=q+a*b-up[j];}
        Poly A=polynomial(u,false), G=polynomial(v,true);
        Z suffix=1,power=1;
        for(int k=1;k<q;k++) {
            suffix*=q-down[q-k];
            power*=(a+b)*(a+b);
            if(scaled[k]==0) continue;
            Z base=choose[k]*suffix;
            Z div=choose[k]*power;
            // Rounding an integer gain downward keeps a sufficient condition.
            Z shared=G[k]*G[k]/div;
            Z improvement=gain_pref*std::max(base,shared)-cost_pref*A[k];
            if(improvement>0) coeff+=multiplier*scaled[k]*improvement;
            if(coeff>=0) return true;
        }
        return false;
    }

    void visit(int h) {
        if(covered(h)){prefixes++;return;}
        if(int(prefix.size())==q) {
            leaves++;
            for(int j=0;j<q;j++) open<<prefix[j]<<(j+1==q?'\n':' ');
            return;
        }
        int j=int(prefix.size())+1;
        for(int t=1;t<=h;t++) {
            prefix.push_back(j-t);
            visit(t);
            prefix.pop_back();
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=4) return 2;
    std::ofstream file(argv[3]);
    if(!file) return 2;
    Search search(std::stoi(argv[1]),std::stoi(argv[2]),file);
    if(!std::cin) return 2;
    search.visit(search.r);
    std::cout<<"width "<<search.q<<" accepted prefixes "<<search.prefixes
             <<" remaining leaves "<<search.leaves<<std::endl;
}
