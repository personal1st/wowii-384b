// Enumerate a Hamming ball of labelled 15-vertex cores. Vary every ear
// support and (if needed) every leaf attachment, including the ear itself.
#include "../t15/fast_witness.hpp"
#include <utility>

class Search {
    Graph h;
    std::vector<std::pair<int,int>> pairs;
    const int radius;
    fast_witness::Table nine{16,9};
    struct Stats {Total cores=0, supports=0, positive_fails=0, examples=0;};
    std::vector<Stats> counts;

    void visit(int dist) {
        auto& stats=counts[dist];
        ++stats.cores;
        std::array<int,96> freq{};
        int excess=0;
        for (int v=0;v<15;++v) {
            int t=h.triangles[v];
            excess+=(t<2 || freq[t]>0);
            ++freq[t];
        }
        if (excess>2) return;
        // Each end of the support gains exactly one triangle.
        auto move=[&](int t,int delta) {
            int capacity=t>=2;
            excess-=std::max(0,freq[t]-capacity);
            freq[t]+=delta;
            excess+=std::max(0,freq[t]-capacity);
        };
        for (auto [a,b]:pairs) {
            if (!(h.row[a]&bit(b))) continue;
            int ta=h.triangles[a], tb=h.triangles[b];
            move(ta,-1); move(tb,-1); move(ta+1,1); move(tb+1,1);
            bool eligible=!excess;
            move(ta+1,-1); move(tb+1,-1); move(ta,1); move(tb,1);
            if (!eligible) continue;
            ++stats.supports;
            Graph p=h;
            p.append(bit(a)|bit(b));
            if (nine.has(p)) continue;
            ++stats.positive_fails;
            for (int root=0;root<16;++root) {
                Graph g=p;
                g.append(bit(root));
                if (has_set(g,9)) continue;
                ++stats.examples;
                std::cerr<<"candidate "<<dist<<' '<<a<<' '<<b<<' '<<root<<' ';
                for (int v=0;v<g.n;++v) std::cerr<<g.row[v]<<' ';
                std::cerr<<'\n';
            }
        }
    }

    void flip(int a,int b) {
        Mask common=h.row[a]&h.row[b];
        int delta=(h.row[a]&bit(b))?-1:1;
        h.triangles[a]+=delta*std::popcount(common);
        h.triangles[b]+=delta*std::popcount(common);
        for (Mask s=common;s;s&=s-1) h.triangles[first(s)]+=delta;
        h.row[a]^=bit(b);
        h.row[b]^=bit(a);
    }

    void extend(int first_edge,int dist) {
        visit(dist);
        if (dist==radius) return;
        for (int i=first_edge;i<int(pairs.size());++i) {
            auto [a,b]=pairs[i];
            flip(a,b);
            extend(i+1,dist+1);
            flip(a,b);
        }
    }
public:
    Search(int r,const std::array<Mask,15>& rows):radius(r),counts(r+1) {
        for (int v=0;v<15;++v) {
            h.append(rows[v]&full(v));
            for (int u=0;u<v;++u) pairs.emplace_back(u,v);
        }
        for (int v=0;v<15;++v)
            if (h.row[v]!=rows[v]) throw std::runtime_error("invalid core");
    }

    void run() {
        extend(0,0);
        for (int i=0;i<=radius;++i) {
            auto s=counts[i];
            std::cout<<i<<' '<<s.cores<<' '<<s.supports<<' '<<s.positive_fails<<' '<<s.examples<<'\n';
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int radius=std::stoi(argv[1]);
    if (radius<0 || radius>5) return 2;
    std::array<Mask,15> rows{};
    for (auto& row:rows) if (!(std::cin>>row)) return 2;
    Search(radius,rows).run();
}
