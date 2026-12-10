#include "m17_exterior_capacity.hpp"
#include <optional>

int main() {
    std::string j, w, previous;
    std::optional<exterior_capacity::Cone> cone;
    while (std::cin >> j >> w) {
        if (previous != j) {
            cone.emplace(decode(j));
            previous = j;
        }
        std::cout << j << ' ' << w << ' ' << cone->excludes(decode(w)) << '\n';
    }
}
