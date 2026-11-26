// Independent enumeration. Build with c++ -O3 -std=c++20 verify.cpp -o verify.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bits = std::vector<std::uint64_t>;
using Seven = std::array<int, 7>;

int distance(const std::string& a, const std::string& b) {
    std::vector<int> row(b.size() + 1);
    for (std::size_t j = 0; j < row.size(); ++j) row[j] = static_cast<int>(j);
    for (char c : a) {
        int diagonal = row[0]++;
        for (std::size_t j = 1; j < row.size(); ++j) {
            const int old = row[j];
            row[j] = std::min({old + 1, row[j-1] + 1, diagonal + (c != b[j-1])});
            diagonal = old;
        }
    }
    return row.back();
}

void checkWitness(const std::vector<std::string>& code, std::size_t count,
                  std::size_t longest, int required) {
    std::size_t maxLength = 0;
    int minimum = static_cast<int>(longest) + 1;
    for (std::size_t i = 0; i < code.size(); ++i) {
        if (code[i].find_first_not_of("012") != std::string::npos) throw std::logic_error("alphabet");
        maxLength = std::max(maxLength, code[i].size());
        for (std::size_t j = 0; j < i; ++j) minimum = std::min(minimum, distance(code[i], code[j]));
    }
    if (code.size() != count || maxLength != longest || minimum < required)
        throw std::logic_error("invalid lower-bound witness");
    std::cout << "Witness (" << longest << ',' << required << "): " << count
              << " words, minimum distance " << minimum << '\n';
}

void listTails(const std::string& prefix, std::vector<std::string>& words) {
    if (prefix.size() >= 6) words.push_back(prefix);
    if (prefix.size() < 8)
        for (char c : std::string("012")) listTails(prefix + c, words);
}

template<class F> void forEachBit(std::uint64_t mask, std::size_t block, F visit) {
    while (mask != 0) {
        visit(static_cast<int>(64 * block + std::countr_zero(mask)));
        mask &= mask - 1;
    }
}

struct Graph {
    explicit Graph(const std::vector<std::string>& words)
        : blocks((words.size() + 63) / 64), rows(words.size(), Bits(blocks)) {
        for (int i = 0; i < static_cast<int>(words.size()); ++i) {
            for (int j = 0; j < i; ++j) {
                if (distance(words[i], words[j]) < 6) continue;
                rows[i][j/64] |= std::uint64_t{1} << (j%64);
                rows[j][i/64] |= std::uint64_t{1} << (i%64);
                ++edges;
            }
        }
    }
    bool joined(int i, int j) const { return (rows[i][j/64] >> (j%64)) & 1; }
    std::size_t blocks;
    std::vector<Bits> rows;
    std::uint64_t edges = 0;
};

// Inductively, candidates are adjacent to all choices and come in increasing order.
void extend(const Graph& g, Seven& chosen, int size, const std::vector<int>& candidates,
            std::set<Seven>& cliques) {
    if (size == 7) {
        Seven key = chosen;
        std::sort(key.begin(), key.end());
        cliques.insert(key);
        return;
    }
    const int count = static_cast<int>(candidates.size());
    for (int i = 0; i + (7-size) <= count; ++i) {
        chosen[size] = candidates[i];
        std::vector<int> next;
        for (int j = i+1; j < count; ++j)
            if (g.joined(chosen[size], candidates[j])) next.push_back(candidates[j]);
        extend(g, chosen, size+1, next, cliques);
    }
}

std::set<Seven> sevenCliques(const Graph& g, const std::vector<std::string>& words) {
    std::set<Seven> cliques;
    for (char c : std::string("012")) {
        std::vector<int> group;
        Bits groupMask(g.blocks), pair(g.blocks);
        for (int i = 0; i < static_cast<int>(words.size()); ++i) {
            if (words[i].front() != c) continue;
            group.push_back(i);
            groupMask[i/64] |= std::uint64_t{1} << (i%64);
        }
        // Seven tails have three with the same first symbol. Distinct triples can
        // lead to the same clique, so store the sorted seven-element set.
        for (int a : group) for (int b : group) {
            if (b <= a || !g.joined(a,b)) continue;
            for (std::size_t k = 0; k < g.blocks; ++k) pair[k] = g.rows[a][k] & g.rows[b][k];
            for (std::size_t k = b/64; k < g.blocks; ++k)
                forEachBit(pair[k] & groupMask[k], k, [&](int t) {
                    if (t <= b) return;
                    std::vector<int> common;
                    for (std::size_t j = 0; j < g.blocks; ++j)
                        forEachBit(pair[j] & g.rows[t][j], j, [&](int v) { common.push_back(v); });
                    Seven picked{a,b,t};
                    extend(g, picked, 3, common, cliques);
                });
        }
    }
    return cliques;
}

bool hasStrongTriangle(const Seven& clique, const std::vector<std::string>& words) {
    bool strong[7][7]{};
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j)
            strong[i][j] = distance(words[clique[i]], words[clique[j]]) >= 7;
    for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) for (int k = 0; k < j; ++k)
        if (strong[i][j] && strong[i][k] && strong[j][k]) return true;
    return false;
}
} // namespace

int main() {
    checkWitness({"","10000000","000111111","002022222","111221120","221110022","222202101"},7,9,7);
    checkWitness({"","0220122022","0000001211","1112222111","1121000000","2011111120"},6,10,8);
    checkWitness({"","0000000000","1111111111","2222222222"},4,10,9);
    std::vector<std::string> words;
    listTails("", words);
    Graph g(words);
    const auto cliques = sevenCliques(g, words);
    const auto bad = std::count_if(cliques.begin(), cliques.end(),
                                  [&](const Seven& s) { return hasStrongTriangle(s, words); });
    std::cout << "Suffix graph: " << words.size() << " vertices, " << g.edges << " weak edges\n"
              << "Distinct weak seven-cliques: " << cliques.size() << '\n'
              << "Seven-cliques containing a strong triangle: " << bad << '\n';
    return words.size() == 9477 && g.edges == 8158530 && cliques.size() == 3198 && bad == 0 ? 0 : 1;
}
