// Extend each supplied order-13 graph6 input by every possible vertex that
// survives the old seven-deletion witnesses. Output still needs eight-set
// filtering, canonical labelling and deduplication.
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
constexpr int order = 13;
constexpr Mask full = (1u << order) - 1;

void extend(std::string line, const std::vector<Mask>& six_sets) {
    if (!line.empty() && line.back() == '\r') line.pop_back();
    if (line.size() != 14 || line.front() != order + 63)
        throw std::runtime_error("invalid order-13 graph6 line");
    std::array<Mask, order> rows{};
    int edges = 0, pos = 0;
    for (int v = 1; v < order; ++v) for (int u = 0; u < v; ++u, ++pos) {
        const int block = line[1 + pos/6] - 63;
        if (block < 0 || block > 63) throw std::runtime_error("invalid graph6 byte");
        if (block & (32 >> (pos%6))) {
            rows[v] |= 1u << u;
            rows[u] |= 1u << v;
            ++edges;
        }
    }
    Mask allowed = full;
    for (Mask keep : six_sets) {
        Mask covered = keep;
        for (Mask bits = keep; bits && covered != full; bits &= bits-1)
            covered |= rows[std::countr_zero(bits)];
        if (covered == full) allowed &= ~keep;
        if (!allowed) return;
    }
    for (int u = 0; u < order; ++u)
        if (std::popcount(rows[u]) >= 7) allowed &= ~(1u << u);

    // The 78 old edge bits end on a byte boundary in graph6.
    line[0] = order + 1 + 63;
    line.resize(17);
    for (Mask neighbours = allowed; neighbours; neighbours = (neighbours-1) & allowed) {
        const int degree = std::popcount(neighbours);
        if (degree > 7 || edges + degree < 14) continue;
        std::array<unsigned, 3> extra{};
        for (int u = 0; u < order; ++u)
            if (neighbours & (1u << u)) extra[u/6] |= 32 >> (u%6);
        for (int i = 0; i < 3; ++i) line[14+i] = static_cast<char>(63 + extra[i]);
        std::cout << line << '\n';
    }
}

int main(int argc, char** argv) {
    try {
        if (argc < 2) throw std::runtime_error("supply order-13 graph6 files");
        std::ios::sync_with_stdio(false);
        std::vector<Mask> six_sets;
        for (Mask s = 0; s <= full; ++s)
            if (std::popcount(s) == 6) six_sets.push_back(s);
        for (int i = 1; i < argc; ++i) {
            std::ifstream input(argv[i]);
            if (!input) throw std::runtime_error("cannot open parent file");
            std::string line;
            while (std::getline(input, line)) extend(line, six_sets);
            if (!input.eof() || input.bad()) throw std::runtime_error("parent read failed");
        }
        if (!std::cout) throw std::runtime_error("output write failed");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
