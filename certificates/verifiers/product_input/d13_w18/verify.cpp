// Replay raw rational multipliers. No optimization, selection of prices or LP solver.
#define CORNER_LIBRARY
#include "../d13_packed/corners.cpp"
#include <ctime>
#include <set>

struct Term {
    char family;
    unsigned key;
    Q weight;
};

class Checker {
    Test tables;
    std::vector<SignedKernel> signs;
    std::unordered_map<Mask, std::vector<Q>> marked_cache;
    const int q;

    const std::vector<Q>& marked(Mask s) {
        auto hit=marked_cache.find(s);
        if (hit!=marked_cache.end()) return hit->second;
        const Seq nodes=values(s);
        const auto& row=tables.row(s);
        const int i=nodes.size();
        Z denominator=1;
        for (int c:nodes) denominator*=q-c;
        std::vector<Q> result(q+1);
        Z rising=1;
        for (int j=i;j>=1;--j) {
            Z binomial=1;
            for (int k=j;k>=1;--k) {
                Q term=frac(row.coeff[j]*rising*binomial,denominator*tables.bin[k]*tables.bin[k]);
                result[k]+=(j-k)%2 ? -term : term;
                binomial=binomial*k/(j-k+1);
            }
            rising*=3*q-j;
        }
        return marked_cache.emplace(s,std::move(result)).first->second;
    }

public:
    explicit Checker(int width):tables(width),q(width) {
        for(int k=1;k<=4;++k) signs.emplace_back(q,k);
    }

    void verify(Mask top,const std::vector<Term>& terms) {
        if(size(top)!=q || (top>>(q+11))) throw std::runtime_error("invalid top sector");
        if(tables.cache.size()>60000) tables.cache.clear();
        if(marked_cache.size()>20000) marked_cache.clear();
        const Seq z=values(top);
        const auto labels=strips(top);
        std::vector<Q> slack;
        for(Mask s:labels) slack.push_back(tables.row(s).gap);
        const auto full=tables.row(top);
        if(full.gap>=0 && !terms.empty()) throw std::runtime_error("unexpected positive type");
        std::vector<Q> gains;
        if(full.gap<0) gains=tables.benefits(z,full);
        for(const auto& t:terms) {
            if(t.weight<=0) throw std::runtime_error("nonpositive multiplier");
            if(t.family=='r') {
                if(!t.key || size(t.key)>4 || std::find(labels.begin(),labels.end(),t.key)==labels.end())
                    throw std::runtime_error("illegal signed mark");
                const auto col=signs[size(t.key)-1].marked_column(z,t.key,labels);
                for(size_t i=0;i<labels.size();++i) slack[i]-=t.weight*col[i];
                continue;
            }
            if(t.key<1 || t.key>=unsigned(q)) throw std::runtime_error("bad matching degree");
            for(size_t i=0;i<labels.size();++i) {
                Mask s=labels[i];
                Q entry;
                if(t.family=='s') {
                    if(s==top) entry=full.gap*gains.at(t.key);
                    else if(size(s)>=int(t.key)) entry=tables.row(s).coeff.at(t.key);
                } else if(t.family=='m') {
                    const auto& v=marked(s);
                    entry=tables.bin[t.key]*v[t.key]-v[q];
                } else throw std::runtime_error("unknown column family");
                slack[i]-=t.weight*entry;
            }
        }
        if(*std::min_element(slack.begin(),slack.end())<0) throw std::runtime_error("negative sector slack");
    }
};

int main(int argc,char** argv) {
    if((argc!=2 && argc!=3) || std::getenv("LIEB_NUMERIC_SIGN_SELECTION")) return 2;
    int q=std::stoi(argv[1]);
    if(q<3 || q>20) return 2;
    std::ofstream timings;
    if(argc==3) { timings.open(argv[2]); if(!timings) return 2; }
    Checker check(q);
    std::set<Mask> seen;
    std::string line;
    size_t count=0;
    while(std::getline(std::cin,line)) {
        std::istringstream input(line);
        Mask top;
        if(!(input>>top) || !seen.insert(top).second) return 2;
        std::vector<Term> terms;
        char family;
        while(input>>family) {
            Term t{family,0,0};
            if(!(input>>t.key>>t.weight)) return 2;
            terms.push_back(t);
        }
        const auto start=std::clock();
        try { check.verify(top,terms); }
        catch(const std::exception& e) {
            std::cerr<<"type "<<top<<" failed: "<<e.what()<<'\n';
            return 1;
        }
        if(argc==3) timings<<top<<' '<<terms.size()<<' '
            <<(std::clock()-start)/double(CLOCKS_PER_SEC)<<'\n';
        count+=terms.size();
    }
    std::cout<<"verified "<<seen.size()<<" types, "<<count<<" positive rational terms\n";
    return seen.empty();
}
