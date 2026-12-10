// Print the two family sizes and their matching lower bounds for each neighbourhood.
#include "m17_matching_average.hpp"

int main() {
    std::string code;
    while (std::cin >> code) {
        Graph neighbourhood = decode(code);
        std::cout << code;
        std::array<bool,4> excluded{};
        for (int k : {4, 5})
            for (int edges = 0; edges <= 3; ++edges) {
                auto result = matching_average::evaluate(neighbourhood, edges, k);
                excluded[edges] |= result.excludes();
                if (edges == 0) std::cout << ' ' << result.family_size;
                std::cout << ' ' << result.minimum;
            }
        for (int r=0; r<=3; ++r)
            std::cout << ' ' << (excluded[r] ? -1 : matching_average::evaluate(neighbourhood,r,4,true).minimum);
        // A retained star centre with two leaves and two edges, then four leaves and one edge.
        std::array<bool,2> star_excluded{};
        for (int leaves : {2,4}) for (int k : {4,5}) {
            auto v = matching_average::evaluate_components(neighbourhood,(6-leaves)/2,0,leaves,k);
            star_excluded[leaves/2-1] |= v.excludes();
            std::cout << ' ' << v.minimum;
        }
        for (int leaves : {2,4}) for (int k : {4,5}) {
            int i = leaves/2-1;
            if (star_excluded[i]) std::cout << " -1";
            else {
                auto v = matching_average::evaluate_components(neighbourhood,(6-leaves)/2,0,leaves,k,true);
                star_excluded[i] = v.excludes();
                std::cout << ' ' << v.minimum;
            }
        }
        std::cout << ' ' << (star_excluded[0] ? -1 :
                             matching_average::evaluate_components(neighbourhood,2,0,2,4,true,true).minimum);
        std::cout << '\n';
    }
    return std::cin.bad();
}
