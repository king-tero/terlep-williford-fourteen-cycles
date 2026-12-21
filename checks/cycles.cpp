// Exact cycle enumeration from the seven triangular incidence equations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

void require(bool condition, const std::string &message) {
    if (!condition)
        throw std::runtime_error(message);
}

struct Field {
    int q, p, degree;
    std::vector<int> modulus;
    int add[25][25]{}, mul[25][25]{}, neg[25]{};
    explicit Field(int order) : q(order), p(order), degree(1) {
        if (q == 4) {
            p = 2;
            degree = 2;
            modulus = {1, 1};
        }
        if (q == 8) {
            p = 2;
            degree = 3;
            modulus = {1, 1, 0};
        }
        if (q == 9) {
            p = 3;
            degree = 2;
            modulus = {1, 0};
        }
        if (q == 25) {
            p = 5;
            degree = 2;
            modulus = {2, 0};
        }
        require(q == 2 || q == 3 || q == 4 || q == 5 || q == 7 || q == 8 || q == 9 ||
                    q == 11 || q == 13 || q == 25,
                "supported orders: 2,3,4,5,7,8,9,11,13,25");
        if (degree == 1)
            modulus = {0};
        for (int a = 0; a < q; ++a)
            for (int b = 0; b < q; ++b) {
                int ac[3]{}, bc[3]{}, sum = 0, power = 1, aa = a, bb = b, c[5]{};
                for (int i = 0; i < degree; ++i) {
                    ac[i] = aa % p;
                    bc[i] = bb % p;
                    aa /= p;
                    bb /= p;
                    sum += ((ac[i] + bc[i]) % p) * power;
                    power *= p;
                }
                add[a][b] = sum;
                for (int i = 0; i < degree; ++i)
                    for (int j = 0; j < degree; ++j)
                        c[i + j] += ac[i] * bc[j];
                for (int i = 2 * degree - 2; i >= degree; --i)
                    for (int j = 0; j < degree; ++j)
                        c[i - degree + j] -= c[i] * modulus[j];
                sum = 0;
                power = 1;
                for (int i = 0; i < degree; ++i) {
                    sum += ((c[i] % p + p) % p) * power;
                    power *= p;
                }
                mul[a][b] = sum;
            }
        for (int a = 0; a < q; ++a)
            for (int b = 0; b < q; ++b)
                if (add[a][b] == 0)
                    neg[a] = b;
    }
    void check() const {
        for (int a = 0; a < q; ++a) {
            require(add[a][0] == a && mul[a][1] == a && add[a][neg[a]] == 0, "field identity");
            bool inverse = (a == 0);
            for (int b = 0; b < q; ++b) {
                inverse = inverse || mul[a][b] == 1;
                require(add[a][b] == add[b][a] && mul[a][b] == mul[b][a],
                        "field commutativity");
                for (int c = 0; c < q; ++c) {
                    require(add[add[a][b]][c] == add[a][add[b][c]], "addition associativity");
                    require(mul[mul[a][b]][c] == mul[a][mul[b][c]],
                            "multiplication associativity");
                    require(mul[a][add[b][c]] == add[mul[a][b]][mul[a][c]], "distributivity");
                }
            }
            require(inverse, "nonzero field element has no inverse");
        }
    }
};
const Field *field = nullptr;
struct E {
    int v = 0;
    E() = default;
    E(int integer) : v((integer % field->p + field->p) % field->p) {}
    static E raw(int a) {
        E e;
        e.v = a;
        return e;
    }
    E operator+(E b) const { return raw(field->add[v][b.v]); }
    E operator-(E b) const { return raw(field->add[v][field->neg[b.v]]); }
    E operator*(E b) const { return raw(field->mul[v][b.v]); }
    bool operator==(E b) const { return v == b.v; }
    bool operator!=(E b) const { return v != b.v; }
};
E operator*(int a, E b) { return E(a) * b; }
using Vertex = std::array<E, 8>;
uint64_t code(const Vertex &a) {
    uint64_t z = 0;
    for (E x : a)
        z = z * field->q + x.v;
    return z;
}

Vertex neighbor(const Vertex &a, E z, bool point) {
    Vertex b{};
    b[0] = z;
    if (point) {
        b[1] = a[0] * z - a[1];
        b[2] = a[0] * b[1] - a[2];
        b[3] = a[0] * b[2] - a[3];
        b[4] = a[0] * b[3] - a[4];
        b[5] = a[1] * b[2] - 2 * a[2] * b[1] + a[3] * z - a[5];
        b[6] = a[0] * b[5] + a[1] * b[3] - 3 * a[3] * b[1] + 2 * a[4] * z - a[6];
        b[7] = 2 * a[1] * b[5] - 3 * a[5] * b[1] + a[6] * z - a[7];
    } else {
        b[1] = z * a[0] - a[1];
        b[2] = z * a[1] - a[2];
        b[3] = z * a[2] - a[3];
        b[4] = z * a[3] - a[4];
        b[5] = b[1] * a[2] - 2 * b[2] * a[1] + b[3] * a[0] - a[5];
        b[6] = z * a[5] + b[1] * a[3] - 3 * b[3] * a[1] + 2 * b[4] * a[0] - a[6];
        b[7] = 2 * b[1] * a[5] - 3 * b[5] * a[1] + b[6] * a[0] - a[7];
    }
    return b;
}
bool incident(const Vertex &p, const Vertex &l) {
    return p[1] + l[1] == p[0] * l[0] && p[2] + l[2] == p[0] * l[1] &&
           p[3] + l[3] == p[0] * l[2] && p[4] + l[4] == p[0] * l[3] &&
           p[5] + l[5] == p[1] * l[2] - 2 * p[2] * l[1] + p[3] * l[0] &&
           p[6] + l[6] == p[0] * l[5] + p[1] * l[3] - 3 * p[3] * l[1] + 2 * p[4] * l[0] &&
           p[7] + l[7] == 2 * p[1] * l[5] - 3 * p[5] * l[1] + p[6] * l[0];
}

void local_checks() {
    for (int side = 0; side < 2; ++side)
        for (int seed = 0; seed < field->q; ++seed) {
            Vertex a{};
            for (int i = 0; i < 8; ++i)
                a[i] = E::raw((seed * (i + 1) + i * i) % field->q);
            for (int z = 0; z < field->q; ++z) {
                auto b = neighbor(a, E::raw(z), side == 0);
                require(side == 0 ? incident(a, b) : incident(b, a), "incidence residual");
                require(neighbor(b, a[0], side != 0) == a, "neighbor round trip");
            }
        }
}
int explicit_cycles() {
    if (field->p != 2 && field->p != 3)
        return 0;
    int count = 0;
    for (int value = 2; value < field->q; ++value) {
        E t = E::raw(value), a = (t - E(1)) * (t - E(1)), c = t * t * (t - E(1));
        std::array<E, 7> xs = {E(0), E(1), E(0), t, E(0), E(1), t};
        std::array<E, 7> bs = {
            a, c, E(0) - t * a, E(1), (t - E(1)) * (t - E(1)) * (t - E(1)), E(0) - c, E(-1)};
        Vertex line{};
        std::set<uint64_t> points, lines;
        for (int i = 0; i < 7; ++i) {
            require(lines.insert(code(line)).second, "repeated line in explicit cycle");
            auto p = neighbor(line, xs[i], false);
            require(points.insert(code(p)).second, "repeated point in explicit cycle");
            auto next = neighbor(p, line[0] + bs[i], true);
            require(incident(p, line) && incident(p, next), "explicit cycle incidence");
            line = next;
        }
        require(code(line) == 0, "explicit cycle is not closed");
        ++count;
    }
    return count;
}

uint64_t twelve_cycles(int q, int p) {
    int factor = q * q - 7 * q + 16;
    if (p == 3)
        factor = 2 * q * q - 11 * q + 18;
    if (p == 2)
        factor = (q - 2) * (q * q * q - 7 * q * q + 36 * q - 54);
    return uint64_t(q - 1) * (q - 1) * factor;
}

struct Enumerator {
    int q, target;
    bool exact;
    std::array<uint64_t, 8> path{};
    struct Walk {
        std::array<uint64_t, 8> nodes;
        int first;
    };
    std::vector<uint64_t> records;
    std::vector<Walk> walks;
    uint64_t repeats = 0;
    explicit Enumerator(int order) : q(order), exact(order <= 8) {}
    void dfs(const Vertex &a, int depth, int previous, int first) {
        if (depth == target) {
            records.push_back(path[depth] * q + first);
            if (exact)
                walks.push_back({path, first});
            return;
        }
        for (int z = 0; z < q; ++z) {
            if (depth && z == previous)
                continue;
            auto b = neighbor(a, E::raw(z), depth % 2 == 0);
            auto c = code(b);
            bool repeat = false;
            for (int j = (depth + 1) % 2; j < depth; j += 2)
                if (path[j] == c) {
                    repeat = true;
                    break;
                }
            if (repeat) {
                ++repeats;
                continue;
            }
            path[depth + 1] = c;
            dfs(b, depth + 1, a[0].v, depth ? first : z);
        }
    }
    uint64_t exact_count() const {
        std::map<uint64_t, std::vector<const Walk *>> groups;
        for (const auto &w : walks)
            groups[w.nodes[target]].push_back(&w);
        uint64_t answer = 0;
        for (const auto &entry : groups)
            for (auto a : entry.second)
                if (a->first == 0)
                    for (auto b : entry.second)
                        if (b->first != 0) {
                            bool disjoint = true;
                            for (int i = 1; i < target && disjoint; ++i)
                                for (int j = 1; j < target; ++j)
                                    if (i % 2 == j % 2 && a->nodes[i] == b->nodes[j]) {
                                        disjoint = false;
                                        break;
                                    }
                            if (disjoint)
                                ++answer;
                        }
        return answer;
    }
    void run(bool corrupt) {
        std::set<uint64_t> earlier[2];
        earlier[0].insert(0);
        bool clean = true;
        uint64_t c12 = 0;
        int girth = 0;
        int limit = 7;
        for (target = 1; target <= limit; ++target) {
            records.clear();
            walks.clear();
            repeats = 0;
            uint64_t expected = q;
            for (int i = 1; i < target; ++i)
                expected *= q - 1;
            records.reserve(expected);
            path.fill(0);
            dfs(Vertex{}, 0, -1, -1);
            if (clean)
                require(records.size() == expected, "nonbacktracking path coverage");
            std::sort(records.begin(), records.end());
            uint64_t pairs = 0, same = 0, lower = 0, duplicates = 0;
            for (size_t i = 0; i < records.size();) {
                size_t j = i + 1;
                while (j < records.size() && records[j] / q == records[i] / q)
                    ++j;
                uint64_t n = j - i, n0 = 0;
                for (size_t h = i; h < j; ++h)
                    if (records[h] % q == 0)
                        ++n0;
                pairs += n0 * (n - n0);
                duplicates += n * (n - 1) / 2;
                for (size_t h = i; h < j;) {
                    size_t k = h + 1;
                    while (k < j && records[k] % q == records[h] % q)
                        ++k;
                    same += (k - h) * (k - h - 1) / 2;
                    h = k;
                }
                if (earlier[target % 2].count(records[i] / q))
                    lower += n;
                if (target <= 5)
                    earlier[target % 2].insert(records[i] / q);
                i = j;
            }
            if (target <= 5 && (duplicates || lower || repeats))
                clean = false;
            if (target == 6 && (same || lower || repeats))
                clean = false;
            uint64_t cycles = 0;
            bool counted = exact || (target <= 6 && clean) || (target == 7 && clean);
            if (exact)
                cycles = exact_count();
            else if (target <= 6 && clean)
                cycles = pairs;
            else if (target == 7 && clean) {
                require(repeats == 0, "depth-seven repeated path");
                require(pairs >= uint64_t(q - 2) * c12, "negative corrected cycle count");
                cycles = pairs - uint64_t(q - 2) * c12;
            }
            if (q == 8 && target == 4)
                require(cycles == pairs, "independent C8 pair check");
            if (cycles && !girth)
                girth = 2 * target;
            if (clean && exact && target == 6)
                require(cycles == pairs, "independent C12 pair check");
            if (clean && exact && target == 7)
                require(cycles == pairs - uint64_t(q - 2) * c12,
                        "independent C14 correction check");
            if (target == 6)
                c12 = cycles;
            if (target >= 2 && counted) {
                std::cout << "q=" << q << " length=" << 2 * target
                          << " cycles_through_zero_edge=" << cycles;
                if (target == 7 && !exact)
                    std::cout << " endpoint_pairs=" << pairs
                              << " removed=" << uint64_t(q - 2) * c12;
                std::cout << "\n";
                if (target == 6 || field->p >= 5) {
                    uint64_t wanted = target == 6 ? twelve_cycles(q, field->p) : 0;
                    require(cycles == wanted, "cycle count disagrees with formula");
                }
            }
            if (target == 4 && field->p == 2) {
                uint64_t wanted = uint64_t(q - 1) * (q - 1) * (q - 1);
                if (corrupt)
                    ++wanted;
                require(cycles == wanted, "C8 control count disagrees with expectation");
            }

            if (q == 3 && target == 7)
                require(cycles == 28, "F3 C14 control");

            if (q == 4 && target == 7)
                require(cycles == 4536, "F4 C14 control");

            if (q == 8 && target == 7)
                require(cycles == 2762424, "F8 C14 control");

            if (q == 9 && target == 7)
                require(cycles == 92736, "F9 C14 control");
        }
        require(girth == (field->p == 2 ? 8 : 12), "girth control");
        std::cout << "q=" << q << " girth_at_zero_edge=" << girth << " status=PASS\n";
    }
};

void full_binary_graph() {
    const int size = 256;
    std::vector<bool> seen(2 * size);
    int components = 0;
    for (int start = 0; start < 2 * size; ++start)
        if (!seen[start]) {
            std::vector<int> stack{start};
            seen[start] = true;
            int count = 0;
            while (!stack.empty()) {
                int v = stack.back();
                stack.pop_back();
                ++count;
                int id = v % size;
                Vertex a{};
                for (int i = 7; i >= 0; --i) {
                    a[i] = E::raw(id % 2);
                    id /= 2;
                }
                for (int z = 0; z < 2; ++z) {
                    auto b = neighbor(a, E::raw(z), v < size);
                    int w = int(code(b)) + (v < size ? size : 0);
                    if (!seen[w]) {
                        seen[w] = true;
                        stack.push_back(w);
                    }
                }
            }
            require(count == 8, "binary component does not have eight vertices");
            ++components;
        }
    require(components == 64, "binary component count");
    std::cout << "q=2 full_graph_components=64 component_type=C8 status=PASS\n";
}
int main(int argc, char **argv) {
    try {
        bool corrupt = argc > 1 && std::string(argv[1]) == "--negative-control";
        std::vector<int> orders = {2, 3, 4, 5, 7, 8, 9, 11, 13, 25};
        if (corrupt)
            orders = {2};
        else if (argc > 1) {
            orders.clear();
            for (int i = 1; i < argc; ++i)
                orders.push_back(std::stoi(argv[i]));
        }
        for (int q : orders) {
            Field f(q);
            field = &f;
            f.check();
            local_checks();
            std::cout << "q=" << q << " characteristic=" << f.p
                      << " field_axioms_and_incidence=PASS\n";
            int witnesses = explicit_cycles();
            if (f.p == 2 || f.p == 3)
                std::cout << "q=" << q << " verified_simple_C14_witnesses=" << witnesses
                          << "\n";
            if (q == 2)
                full_binary_graph();
            if (q <= 13) {
                Enumerator e(q);
                e.run(corrupt);
            }
        }
        std::cout << "All requested checks passed.\n";
    } catch (const std::exception &e) {
        std::cerr << "FAIL: " << e.what() << "\n";
        return 1;
    }
}
