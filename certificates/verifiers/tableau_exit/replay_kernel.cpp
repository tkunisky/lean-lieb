// Independent determinant replay, with the Vandermonde minors supplied by the formula of pieri_audit.py.
#include <gmpxx.h>
#include <cstdint>
#include <vector>
extern "C" int replay(int nr,int nz,int np,int nt,int bits,
        const char** deg,const char** numerator,const char** denominator,
        const int* prior,const int* site,const int* start,const int* product,
        const char** coefficient,const int64_t* price,const int* sign,
        int64_t* high,uint64_t* low,uint64_t* error) {
    std::vector<mpz_class> den(nr,1),num(nz),div(nz),monomial(np),z(nt*nr),constants(start[nt]);
    for(int k=0;k<start[nt];k++)constants[k].set_str(coefficient[k],10);
    mpz_class common=1,degree;
    for(int i=0;i<nr;i++) {
        degree.set_str(deg[i],10);
        for(int j=0;j<nz;j++){
            num[j].set_str(numerator[i*nz+j],10);div[j].set_str(denominator[i*nz+j],10);
            if(div[j]<=0)return 1;
            den[i]*=div[j];
        }
        mpz_lcm(common.get_mpz_t(),common.get_mpz_t(),den[i].get_mpz_t());
        monomial[0]=den[i];
        for(int k=1;k<np;k++){
            int j=site[k];
            if(!mpz_divisible_p(monomial[prior[k]].get_mpz_t(),div[j].get_mpz_t()))return 2;
            mpz_divexact(monomial[k].get_mpz_t(),monomial[prior[k]].get_mpz_t(),div[j].get_mpz_t());
            monomial[k]*=num[j];
        }
        for(int t=0;t<nt;t++){
            auto& v=z[t*nr+i];
            for(int k=start[t];k<start[t+1];k++)
                mpz_addmul(v.get_mpz_t(),monomial[product[k]].get_mpz_t(),constants[k].get_mpz_t());
            v*=degree;
            if(sign[t]<0)v=-v;
        }
    }
    for(auto &d:den)d=common/d;
    std::vector<mpz_class> accum(nr);
    mpz_class peak,total,mult,q,r;
    for(int t=0;t<nt;t++){
        peak=0;total=0;
        for(int i=0;i<nr;i++){
            auto& v=z[t*nr+i];v*=den[i];total+=v;
            if(mpz_cmpabs(v.get_mpz_t(),peak.get_mpz_t())>0)peak=abs(v);
        }
        if(total!=0 || peak==0)return 3;
        for(int i=0;i<nr;i++){
            mult=z[t*nr+i]<<bits;
            mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),mult.get_mpz_t(),peak.get_mpz_t());
            mpz_addmul_ui(accum[i].get_mpz_t(),q.get_mpz_t(),price[t]);
            if(r!=0)error[i]+=price[t];
        }
    }
    for(int i=0;i<nr;i++){
        mpz_fdiv_q_2exp(q.get_mpz_t(),accum[i].get_mpz_t(),64);
        mpz_fdiv_r_2exp(r.get_mpz_t(),accum[i].get_mpz_t(),64);
        if(!mpz_fits_slong_p(q.get_mpz_t()))return 4;
        high[i]=q.get_si();low[i]=r.get_ui();
    }
    return 0;
}
