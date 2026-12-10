// Residual high vertices after deleting all ordinary ears and retaining their supports.
#include "../graphs/triangle_search.hpp"
#include <utility>

struct Test { Mask needs_one, needs_two; };

struct Counts {
    Total graphs=0, surviving_graphs=0, surviving_profiles=0;
};

class Check {
    Graph g;
    int target;
    const std::string& example;
    Mask no_zero=0, only_two=0;
    std::vector<Test> tests;

    bool deletes(Mask positive, Mask twice) const {
        for (auto t:tests)
            if (!(t.needs_one & ~positive) && !(t.needs_two & ~twice)) return true;
        return false;
    }

    bool distinct_possible(Mask positive, Mask twice) const {
        // With one support, the unique edge to the support must lie in a triangle.
        // Only neighbours which also have a support may supply the third vertex.
        std::array<std::pair<int,int>,16> intervals;
        int k=0;
        for (int i=0;i<g.n;++i) {
            if (twice & bit(i)) continue;
            int t=g.triangles[i];
            if (positive & bit(i))
                intervals[k++]={t+std::popcount(g.row[i]&positive), std::max(2,t+1)};
            else intervals[k++]={t, std::max(2,t)};
        }
        std::sort(intervals.begin(),intervals.begin()+k);
        std::array<bool,128> used{};
        for (int j=0;j<k;++j) {
            auto [hi,lo]=intervals[j];
            while (lo<=hi && used[lo]) ++lo;
            if (lo>hi) return false;
            used[lo]=true;
        }
        return true;
    }

    Total profiles(int v, Mask positive, Mask twice, std::uint64_t unavailable_values) const {
        if (deletes(positive,twice)) return 0;
        if (v==g.n) {
            if (!distinct_possible(positive,twice)) return 0;
            if (!example.empty()) std::cerr<<example<<' '<<positive<<' '<<twice<<'\n';
            return 1;
        }
        int t=g.triangles[v];
        Total found=0;
        auto value=t<64 ? std::uint64_t{1}<<t : 0;
        if (!(no_zero&bit(v)) && !(unavailable_values&value))
            found+=profiles(v+1,positive,twice,unavailable_values|value);
        if (!(only_two&bit(v))) found+=profiles(v+1,positive|bit(v),twice,unavailable_values);
        found+=profiles(v+1,positive|bit(v),twice|bit(v),unavailable_values);
        return found;
    }

public:
    Check(Graph graph, int deletion_target, const std::string& record)
        :g(graph),target(deletion_target),example(record) {
        if (g.n>14 || target<1 || target>g.n) throw std::invalid_argument("expected order <=14");
        for (int i=0;i<g.n;++i) {
            if (g.triangles[i]<2 || std::popcount(g.row[i])<3) no_zero|=bit(i);
            if (std::popcount(g.row[i])<2) only_two|=bit(i);
            for (Mask m=g.row[i];m;m&=m-1)
                if (!(g.row[i]&g.row[first(m)])) no_zero|=bit(i);
        }
        for (Mask s=full(target);s<bit(g.n);s=next_set(s)) {
            Test test{};
            for (Mask m=s;m;m&=m-1) {
                int v=first(m);
                int outside=std::popcount(g.row[v]&~s);
                if (outside<=1) test.needs_one|=bit(v);
                if (!outside) test.needs_two|=bit(v);
            }
            tests.push_back(test);
        }
        std::sort(tests.begin(),tests.end(),[](auto a,auto b){
            return std::popcount(a.needs_one)+std::popcount(a.needs_two) <
                   std::popcount(b.needs_one)+std::popcount(b.needs_two);
        });
    }

    Total run() const { return profiles(0,0,0,0); }
};

int main(int argc,char** argv) {
    try {
        if (argc!=3 && argc!=4) throw std::invalid_argument("usage: cut-residual order deletions [--examples] < unlabelled.g6");
        int n=std::stoi(argv[1]), k=std::stoi(argv[2]);
        if (argc==4 && std::string(argv[3])!="--examples") throw std::invalid_argument("invalid option");
        Counts c;
        std::string line;
        while (std::getline(std::cin,line)) {
            if (!line.empty() && line.back()=='\r') line.pop_back();
            Graph g=decode(line);
            if (g.n!=n) throw std::invalid_argument("wrong graph order");
            std::string example=argc==4 ? line : "";
            auto count=Check(g,k,example).run();
            ++c.graphs; c.surviving_graphs+=(count>0); c.surviving_profiles+=count;
        }
        if (!std::cin.eof() || std::cin.bad()) throw std::runtime_error("input stream error");
        std::cout<<"{\"order\":"<<n<<",\"deletion_target\":"<<k
          <<",\"graphs\":"<<c.graphs<<",\"surviving_graphs\":"<<c.surviving_graphs
          <<",\"surviving_profiles\":"<<c.surviving_profiles<<"}\n";
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
