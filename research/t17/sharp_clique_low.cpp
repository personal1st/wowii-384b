// Finite reduction for an eight-clique with at most one non-leaf outside.
// The full reduction and expected output are in sharp_cliques.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=unsigned;
using Values=uint64_t;
static int cnt(U m){return std::popcount(m);}
static unsigned tri(int n){return n*(n-1)/2;}
struct Block {U a,b;bool leaf;};
struct State {
    std::array<int,256> used{};
    std::array<bool,256> isolatedPair{};
    std::array<int,8> color{};
    unsigned occupied=0;
    bool disjoint=true;
    int blocks=0,edges=0;
    Values known=1;
};
static uint64_t total[9]{},open=0;
static int high=0;
static bool audit=false;
static std::vector<Block> blocks;
static std::array<std::vector<Block>,256> options;
static bool canon(const State& s,U a,U b){
    for(int i=1;i<8;i++)
        for(int j=0;j<i;j++)if(s.color[i]==s.color[j] &&
            (2*((a>>j)&1)+((b>>j)&1)>2*((a>>i)&1)+((b>>i)&1)))return false;
    return true;
}
static void color(State& s,U a,U b){
    // Refine equivalent clique vertices without growing integer labels.
    std::array<int,8> raw;
    for(int i=0;i<8;i++)raw[i]=4*s.color[i]+2*((a>>i)&1)+((b>>i)&1);
    for(int i=0;i<8;i++)s.color[i]=int(std::find(raw.begin(),raw.end(),raw[i])-raw.begin());
}
static bool add(State& s,Block t,bool isolated=false){
    for(U p=1;p<256;p++)if(cnt(p)>=2){
        int x=cnt(t.a&p), y=cnt(t.b&p);
        int more=isolated?(x>=2):t.leaf?(x>=1):
            (x>=2 && y>=2?2:(x||y?1:0));
        if((s.used[p]+=more)>cnt(p))return false;
    }
    color(s,t.a,t.b);
    return true;
}
static int attained(Values vals,const std::vector<int>& leaves){
    // A leaf with a clique neighbours takes one integer in [C(a,2), C(a+1,2)].
    for(int a:leaves){
        for(unsigned v=tri(a);v<=tri(a)+a;v++)if(!(vals>>v&1)){
            vals|=Values(1)<<v;break;
        }
    }
    return std::popcount(vals)+high;
}
static void isolates(const State& s,int degree,const std::vector<int>& leaves,U matchVertices){
    if(attained(s.known,leaves)>=9){
        ++open;
        if(open<=12){
            std::cout<<"candidate high="<<high<<" blocks";
            for(auto b:blocks)std::cout<<" ("<<b.a<<","<<b.b<<","<<b.leaf<<")";
            std::cout<<" iso";for(int d=2;d<=8;d++)if((s.known>>tri(d))&1)std::cout<<" "<<d;
            std::cout<<"\n"<<std::flush;
        }
        return;
    }
    Values potential=s.known;
    for(int d=2;d<=degree;d++)potential|=Values(1)<<tri(d);
    if(attained(potential,leaves)<9)return;
    for(int d=degree;d>=2;d--){
        Values v=Values(1)<<tri(d);
        if(s.known&v)continue;
        // With a retained centre of outside degree >=2, two isolates
        // cannot both be deleted along with it for a retained clique pair.
        for(U a=1;a<256;a++)if(cnt(a)==d && !(a&matchVertices) && canon(s,a,0)){
            bool compatible=true;
            if(high)for(U p=a;p;p=(p-1)&a)if(cnt(p)==2 && s.isolatedPair[p]){
                compatible=false;break;
            }
            if(!compatible)continue;
            State child=s;
            if(add(child,{a,0,false},true)){
                if(high)for(U p=a;p;p=(p-1)&a)if(cnt(p)==2)
                    child.isolatedPair[p]=true;
                child.known|=v;
                blocks.push_back({a,0,false});
                isolates(child,d-1,leaves,matchVertices);
                blocks.pop_back();
            }
        }
        potential &= ~v;
        if(attained(potential,leaves)<9)return;
    }
}
static void visit(const State& s,std::vector<int> leaves,U matchVertices,int lastKey){
    ++total[s.blocks];
    std::sort(leaves.begin(),leaves.end());
    isolates(s,8,leaves,matchVertices);
    if(s.blocks==8 || (s.blocks>=2 && !s.disjoint))return;
    for(auto type:options[s.blocks>=2?255^s.occupied:255]){
        U a=type.a,b=type.b;
        bool leaf=!b;
        if(leaf && (!high || !a))continue;
        if(!leaf && (b<a || (high&&s.edges)))continue;
        const int key=(leaf?1:0)*10000+cnt(a|b)*1000+100*cnt(a&b)+cnt(a)+cnt(b);
        if((!audit && key>lastKey) || (s.blocks>=2 && ((a|b)&s.occupied)))continue;
        if(!canon(s,a,b) && (leaf || !canon(s,b,a)))continue;
        Values fresh=0;
        if(!leaf){
            int c=cnt(a&b);
            fresh=(Values(1)<<(tri(cnt(a))+c))|(Values(1)<<(tri(cnt(b))+c));
            if(!audit && !(fresh&~s.known))continue;
        }
        State child=s;
        if(!add(child,{a,b,leaf}))continue;
        child.blocks++;
        child.edges+=!leaf;
        child.disjoint &= !((a|b)&s.occupied);
        child.occupied|=a|b; child.known|=fresh;
        auto next=leaves;if(leaf)next.push_back(cnt(a));
        blocks.push_back({a,b,leaf});
        visit(child,next,matchVertices | (high&&!leaf?a|b:0),key);
        blocks.pop_back();
    }
}
int main(int argc,char** argv){
    if(argc<2||argc>3)return 2;
    high=std::stoi(argv[1]);
    if(high<0||high>1)return 2;
    audit=argc==3 && std::string(argv[2])=="--audit";
    if(argc==3 && !audit)return 2;
    for(U avail=0;avail<256;avail++)for(U a=avail;;a=(a-1)&avail){
        if(a && high)options[avail].push_back({a,0,true});
        for(U b=avail;b;b=(b-1)&avail)if(b>=a && (a&b))
            options[avail].push_back({a,b,false});
        if(!a)break;
    }
    visit(State{}, {},0,999999);
    for(int i=0;i<=8;i++)std::cout<<i<<" blocks "<<total[i]<<"\n";
    std::cout<<"unresolved "<<open<<"\n";
    return open?1:0;
}
