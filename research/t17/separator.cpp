// A rooted half at an articulation of the fifteen high vertices.
// Read connected high graphs in graph6. Output the unique signatures whose
// root-kept witness does not already settle the full graph by a maximum cut.
#include "../graphs/triangle_search.hpp"
#include <set>
#include <tuple>

using Signature = std::tuple<int,int,std::uint64_t,int,int,int,int,int>;

static void examine(const Graph& g, int h, int kind, std::set<Signature>& output) {
    for (int x=0; x<h; ++x) {
        std::uint64_t values=0;
        bool ok=true;
        for (int v=0; v<h; ++v) {
            if (v==x) continue;
            int t=g.triangles[v];
            if (std::popcount(g.row[v])<3 || t<2 || t>38 || (values>>t&1u)) {
                ok=false; break;
            }
            values |= std::uint64_t{1}<<t;
        }
        if (!ok) continue;
        int keep=0;
        std::array<int,3> drop={-100,-100,-100};
        Mask universe=full(g.n)^bit(x);
        for (Mask s=universe;;s=(s-1)&universe) {
            int size=std::popcount(s);
            if (size>keep && removable(g,s)) keep=size;
            Mask retained=universe^s;
            int available=std::min(2,std::popcount(retained&g.row[x]));
            bool can=true;
            for (Mask left=s;left;left&=left-1)
                if (!two(g.row[first(left)]&retained)) {can=false;break;}
            if (can) for (int j=0;j<=available;++j) drop[j]=std::max(drop[j],size);
            if (!s) break;
        }
        int k=h-1;
        if (keep+(15-k)/2<9)
            output.emplace(k,kind,values,g.triangles[x],keep,drop[0],drop[1],drop[2]);
    }
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    const int kind=std::stoi(argv[1]); // 0 clean, 1 ordinary ear, 2 pendant
    if (kind<0 || kind>2) return 2;
    std::set<Signature> output;
    std::string line;
    while (std::getline(std::cin,line)) {
        if (!line.empty() && line.back()=='\r') line.pop_back();
        auto g=decode(line);
        std::uint64_t distinct=0;
        int efficient=0;
        for (int i=0;i<g.n;++i) {
            if (g.triangles[i]>=2) distinct |= std::uint64_t{1}<<g.triangles[i];
            efficient+=std::popcount(g.row[i])>=3;
        }
        int modified=kind==0?0:kind==1?2:1;
        if (std::popcount(distinct)+modified<g.n-1 || efficient+modified<g.n-1) continue;
        for (int i=0;i<g.n;++i) {
            if (kind==0) {examine(g,g.n,kind,output);break;}
            if (kind==2) {
                auto extension=g;
                extension.append(bit(i));
                extension.append(bit(i)|bit(g.n));
                examine(extension,g.n,kind,output);
            } else for (Mask ends=g.row[i]&full(i);ends;ends&=ends-1) {
                auto extension=g;
                extension.append(bit(i)|bit(first(ends)));
                examine(extension,g.n,kind,output);
            }
        }
    }
    for (auto [k,kind_,values,t,keep,d0,d1,d2]:output)
        std::cout<<k<<' '<<kind_<<' '<<values<<' '<<t<<' '<<keep<<' '
                 <<d0<<' '<<d1<<' '<<d2<<'\n';
    return std::cin.bad()?1:0;
}
