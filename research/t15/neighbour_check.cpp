// Read graph6 from stdin. In --verify mode every line must be a candidate.
// In --filter mode only candidate lines are emitted, retaining the input order.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Counts = std::array<std::array<std::uint64_t,50>,15>;

struct Checker {
    std::array<std::vector<Mask>,16> eight_sets;
    Counts accepted{};

    Checker() {
        for (int n=7; n<=15; ++n)
            for (Mask s=0; s<(1u<<n); ++s)
                if (std::popcount(s)==8) eight_sets[n].push_back(s);
    }

    bool candidate(const std::string& line) {
        int q=static_cast<unsigned char>(line.at(0))-63;
        if (q<6 || q>14 || line.size()!=std::size_t(1+(q*(q-1)/2+5)/6))
            throw std::runtime_error("invalid graph6 order or length");
        std::array<Mask,15> rows{};
        int pos=0, edges=0;
        for (int v=1; v<q; ++v) for (int u=0; u<v; ++u,++pos) {
            int block=static_cast<unsigned char>(line[1+pos/6])-63;
            if (block<0 || block>63) throw std::runtime_error("invalid graph6 byte");
            if (block & (32>>(pos%6))) {
                rows[u] |= 1u<<v;
                rows[v] |= 1u<<u;
                ++edges;
            }
        }
        if (edges<14) return false;
        for (int v=0; v<q; ++v) {
            if (!rows[v] || std::popcount(rows[v])>7) return false;
            rows[v] |= 1u<<q;
        }
        rows[q]=(1u<<q)-1;
        for (Mask deleted : eight_sets[q+1]) {
            Mask to_check=deleted;
            while (to_check) {
                unsigned v=std::countr_zero(to_check);
                if (std::popcount(rows[v] & ~deleted)<2) break;
                to_check &= to_check-1;
            }
            if (!to_check) return false;
        }
        ++accepted[q][edges];
        return true;
    }
};

int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::runtime_error("usage: checker --verify|--filter");
        std::string mode=argv[1];
        if (mode!="--verify" && mode!="--filter") throw std::runtime_error("invalid mode");
        Checker checker;
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        std::string line;
        while (std::getline(std::cin,line)) {
            if (!line.empty() && line.back()=='\r') line.pop_back();
            if (checker.candidate(line)) {
                if (mode=="--filter") std::cout<<line<<'\n';
            } else if (mode=="--verify") throw std::runtime_error("invalid candidate "+line);
        }
        if (!std::cin.eof() || std::cin.bad()) throw std::runtime_error("input read failed");
        if (mode=="--verify") {
            std::cout << "{";
            for (int q=6;q<=14;++q) {
                if(q>6) std::cout << ",";
                std::cout << "\"" << q << "\":{";
                bool comma=false;
                for(int m=14;m<50;++m) if(checker.accepted[q][m]) {
                    if(comma) std::cout << ",";
                    std::cout << "\"" << m << "\":" << checker.accepted[q][m];
                    comma=true;
                }
                std::cout << "}";
            }
            std::cout << "}\n";
        }
        if (!std::cout) throw std::runtime_error("output write failed");
    } catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
