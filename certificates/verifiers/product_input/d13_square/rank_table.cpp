// Floating search table of the columns checked independently in rank.py.
#include <algorithm>
#include <cmath>
#include <vector>
static int width=13;
extern "C" void set_width(int q){width=q;}
static int count(int x){return __builtin_popcount(static_cast<unsigned>(x));}
static int bit(int x){return __builtin_ctz(static_cast<unsigned>(x));}
static double binom(int n,int k){
    double a=1;
    for(int i=1;i<=k;++i) a=a*(n-i+1)/i;
    return a;
}
extern "C" void rank_table(int b,const int* c,int n,const int* masks,
                          int ny,const int* bad,double* out) {
    const int q=width,top=(1<<b)-1;
    std::vector<double> scale(n),w(n*ny),draw(1<<b);
    for(int yi=0;yi<ny;++yi) for(int mi=0;mi<n;++mi){
        int m=masks[mi],y=bad[yi],k=count(m);
        if((m&y)!=m || k<1 || k>=q-1) continue;
        double a=std::min(binom(q,k),binom(q,q-1-k))/(binom(q-1,k)*binom(q,k));
        for(int jj=m;jj;jj&=jj-1) for(int tt=y^m;tt;tt&=tt-1){
            int d=c[bit(jj)]-c[bit(tt)];
            a*=double(d+1)/d;
        }
        w[yi*n+mi]=a;
    }
    for(int i=0;i<n;++i){
        int s=masks[i],size=count(s);
        double high=1;
        for(int tt=s,j=0;tt;tt&=tt-1,++j) high*=double(12+2*q-1+c[bit(tt)])/(12+j);
        std::vector<double> factor(b);
        for(int jj=s;jj;jj&=jj-1){
            int j=bit(jj);
            factor[j]=double(2*width-size+c[j])/(b-c[j]);
            for(int tt=top^s;tt;tt&=tt-1){
                int d=c[j]-c[bit(tt)];
                factor[j]*=double(d)/(d+1);
            }
        }
        draw[0]=1;
        // Descending submask order with a lookup for its already processed complement.
        for(int omitted=s;;omitted=(omitted-1)&s){
            int m=omitted^s;
            if(m) draw[m]=draw[m&(m-1)]*factor[bit(m)];
            if(!omitted) break;
        }
        for(int yi=0;yi<ny;++yi){
            double* col=out+(i*ny+yi)*(q-2);
            int y=bad[yi];
            for(int mi=1;mi<n;++mi){
                int m=masks[mi];
                if((s&m)==m && w[yi*n+mi]!=0)
                    col[count(m)-1]+=draw[m]*w[yi*n+mi];
            }
            const double gy=(s&y)==y ? draw[y]/binom(q,q-1) : 0;
            for(int k=0;k<q-2;++k) col[k]=(col[k]-gy)/high;
        }
    }
}

extern "C" void norms_table(int b,const int* c,int n,const int* masks,double* output) {
    const int top=(1<<b)-1;
    std::vector<double> draw(1<<b);
    for(int i=0;i<n;++i){
        int s=masks[i],size=count(s);
        std::vector<double> factor(b);
        for(int jj=s;jj;jj&=jj-1){
            int j=bit(jj);
            factor[j]=double(2*width-size+c[j])/(b-c[j]);
            for(int tt=top^s;tt;tt&=tt-1){
                int d=c[j]-c[bit(tt)];
                factor[j]*=double(d)/(d+1);
            }
        }
        draw[0]=1;
        for(int omitted=s;;omitted=(omitted-1)&s){
            int m=omitted^s;
            if(m) draw[m]=draw[m&(m-1)]*factor[bit(m)];
            if(!omitted) break;
        }
        for(int j=0;j<n;++j){
            int m=masks[j];
            if((s&m)==m) output[i*n+j]=draw[m]/binom(width,count(m));
        }
    }
}
