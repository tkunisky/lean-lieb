#define CORNER_LIBRARY
#include "trialcorner.cpp"
int main(){
    Seq z(16);
    for(auto& x:z)if(!(std::cin>>x))return 1;
    auto labels=strips(mask(z));size_t tested=0,lower=0,tied=0,roundedHigher=0;
    double ratio=0;
    for(int k=1;k<=2;k++){
        SignedKernel sk(16,k);
        for(Mask mark:labels)if(size(mark)==k){
            setenv("UNCONDITION","1",1);auto old=sk.bounded_mark(z,mark,labels);
            unsetenv("UNCONDITION");auto b=sk.bounded_mark(z,mark,labels);
            auto exact=sk.marked_column(z,mark,labels);
            for(size_t i=0;i<labels.size();i++)if((labels[i]&mark)==mark){
                if(exact[i]>b[i] || exact[i]>old[i])throw std::runtime_error("invalid upper bound");
                if(labels[i]==mark || labels[i]==mask(z)){if(b[i]!=exact[i])return 2;continue;}
                tested++;
                if(b[i]<old[i])lower++;else if(b[i]==old[i])tied++;else roundedHigher++;
                if(exact[i]<old[i])ratio+=Q((old[i]-b[i])/(old[i]-exact[i])).get_d();
            }
        }
    }
    std::cout<<"tested "<<tested<<" proper comparisons, improved "<<lower<<", tied "<<tied
             <<", rounded higher "<<roundedHigher<<", mean fraction of slack removed "<<ratio/tested<<"\n";
}
