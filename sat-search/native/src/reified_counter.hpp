#pragma once

// Fully reified sequential counter (opt-in companion of Percy's one-way Sinz counter).
//
// For literals x_0..x_{n-1} and a cap K >= 1, s[i][j] <=> |{l <= i : x_l}| >= j + 1 for j < K.
// Both directions are encoded, so every s is a function of x:
//   row 0      : s[0][0] <=> x_0
//   row i >= 1 : s[i][j] <=> s[i-1][j] OR (x_i AND s[i-1][j-1])   (s[i-1][-1] = true)
// Prefix thresholds beyond the prefix length are implicitly false.
// The cap is the usual overflow clause NOT x_i OR NOT s[i-1][K-1]. thresholds[t] (1 <= t <= K)
// is s[n-1][t-1] <=> count >= t; thresholds[0] is unused (-1). A one-way register may be true
// while the count is low, so only a reified threshold can be falsified by a model and used
// positively in a learned clause.
//
// Literals use ABC's encoding (2 * var + negated). `fresh()` returns a new positive literal and
// `add(clause)` takes a std::vector<int>.

#include <algorithm>
#include <cstddef>
#include <vector>

namespace synthesis {

template <class Fresh, class Add>
std::vector<int> reified_at_most(const std::vector<int>& x, int K, Fresh&& fresh, Add&& add) {
    const int n = int(x.size());
    std::vector<int> thresholds(K < 0 ? 1 : std::size_t(K) + 1, -1);
    if (K < 0) {
        add(std::vector<int>{});
        return thresholds;
    }
    if (n == 0 || K == 0) {
        for (const int l : x) add(std::vector<int>{l ^ 1});
        for (int t = 1; t <= K; ++t) {
            thresholds[t] = fresh();
            add(std::vector<int>{thresholds[t] ^ 1});
        }
        return thresholds;
    }
    std::vector<int> prev{fresh()}, curr;
    prev.reserve(std::min(n, K));
    curr.reserve(std::min(n, K));
    add({x[0] ^ 1, prev[0]});
    add({prev[0] ^ 1, x[0]});
    for (int i = 1; i < n; ++i) {
        curr.resize(std::min(i + 1, K));
        for (int& v : curr) v = fresh();
        // j = 0: s[i][0] <=> s[i-1][0] OR x_i.
        add({prev[0] ^ 1, curr[0]});
        add({x[i] ^ 1, curr[0]});
        add({curr[0] ^ 1, prev[0], x[i]});
        for (std::size_t j = 1; j < prev.size(); ++j) {
            add({prev[j] ^ 1, curr[j]});
            add({x[i] ^ 1, prev[j - 1] ^ 1, curr[j]});
            add({curr[j] ^ 1, prev[j], x[i]});
            add({curr[j] ^ 1, prev[j], prev[j - 1]});
        }
        if (curr.size() > prev.size()) {
            // The new largest threshold requires every input of this prefix.
            add({x[i] ^ 1, prev.back() ^ 1, curr.back()});
            add({curr.back() ^ 1, x[i]});
            add({curr.back() ^ 1, prev.back()});
        } else {
            add({x[i] ^ 1, prev.back() ^ 1});
        }
        prev.swap(curr);
    }
    for (std::size_t t = 1; t < thresholds.size(); ++t) {
        if (t <= prev.size()) {
            thresholds[t] = prev[t - 1];
        } else {
            thresholds[t] = fresh();
            add({thresholds[t] ^ 1});
        }
    }
    return thresholds;
}

}  // namespace synthesis
