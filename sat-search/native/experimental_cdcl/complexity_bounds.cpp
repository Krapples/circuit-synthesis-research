#include "complexity_bounds.hpp"
#include "math_certificate.hpp"
#include "archived_bounds.hpp"
#include "enumerated_bounds4.hpp"
#include "proof_checked_bounds4.hpp"
#include <algorithm>
#include <array>
#include <limits>
#include <map>
#include <ostream>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <cmath>
#include <unordered_map>
#include <unordered_set>
#include <utility>
namespace synsat { namespace {
using Bytes = std::vector<std::uint8_t>;
// Regenerate with tools/enumerate_small.cpp. Index = normalized TT >> 1.
constexpr std::array<int,128> min3{{
0,2,2,4,2,1,1,2,2,4,4,6,5,4,4,4,2,1,5,4,4,2,4,3,1,2,4,4,4,3,3,4,2,5,1,4,4,4,2,3,1,4,2,4,4,3,3,4,4,4,4,3,6,4,4,4,2,3,3,4,4,4,4,5,2,4,4,6,1,2,2,4,4,6,6,6,4,4,4,6,1,2,4,4,2,0,3,2,2,4,4,6,3,2,4,4,1,4,2,4,2,3,0,2,2,4,4,6,3,4,2,4,2,3,3,4,4,2,2,1,0,2,2,4,2,1,1,2
}};
// NPN transforms preserve size in the free-NOT AND/OR basis.
template<class Entries> std::array<std::uint8_t,65536> expand_bounds(const Entries& entries) {
  std::array<std::uint8_t,65536> t{};
  for (const auto& entry : entries) {
    std::array<int,4> p{{0,1,2,3}};
    do {
      for (int phase=0;phase<16;++phase) {
        unsigned f=0;
        for(int r=0;r<16;++r) {
          int old=phase;
          for(int i=0;i<4;++i) if(r&(1<<i)) old^=1<<p[i];
          f|=((entry.tt>>old)&1u)<<r;
        }
        t[f]=std::max(t[f],static_cast<std::uint8_t>(entry.lower));
        t[f^65535u]=std::max(t[f^65535u],static_cast<std::uint8_t>(entry.lower));
      }
    } while(std::next_permutation(p.begin(),p.end()));
  }
  return t;
}
const std::array<std::uint8_t,65536>& archive_table() {
  static const auto table=expand_bounds(detail::archived_bounds);return table;
}
#ifdef SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS
const std::array<std::uint8_t,65536>& checked_table() {
  static const auto table=expand_bounds(detail::checked_bounds);return table;
}
#endif
int four_input_lookup(unsigned truth, unsigned care, bool trust) {
  const unsigned free = 65535u ^ care;
  int missing = 0;
  for (unsigned x = free; x; x &= x - 1) ++missing;
  if (missing > 8) return 0;
  int best = 99;
  for (unsigned sub = free;; sub = (sub - 1) & free) {
    const unsigned full = truth | sub;
    int lb = detail::enumerated_bounds4[(full ^ (full & 1u ? 65535u : 0u)) >> 1];
    if (trust) lb = std::max(lb, int(archive_table()[full]));
#ifdef SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS
    lb = std::max(lb, int(checked_table()[full]));
#endif
    best = std::min(best, lb);
    if (!sub) return best;
  }
}
void restrict_tables(int n, const Bytes& truth, const Bytes& care,
    const std::vector<int>& inputs, int assignment, Bytes& rt, Bytes& rc) {
  unsigned fixed_mask=0,fixed_bits=0;
  for (std::size_t j=0;j<inputs.size();++j) {
    int i=inputs[j];
    if(i<0||i>=n||(fixed_mask&(1u<<i))) throw std::invalid_argument("invalid restriction subset");
    fixed_mask|=1u<<i;
    if(assignment&(1<<j)) fixed_bits|=1u<<i;
  }
  for(unsigned r=0;r<truth.size();++r) if((r&fixed_mask)==fixed_bits) {
    rt.push_back(truth[r]); rc.push_back(care[r]);
  }
}
int support_bound(int n,const Bytes& t,const Bytes& c) {
  int support=0;
  for(int i=0;i<n;++i) {
    bool essential=false;
    for(unsigned r=0;r<t.size();++r) if(!(r&(1u<<i))) {
      const unsigned s=r|(1u<<i);
      if(c[r]&&c[s]&&t[r]!=t[s]){essential=true;break;}
    }
    support+=essential;
  }
  return std::max(0,support-1);
}
int small_exact(int n,const Bytes& t,const Bytes& c) {
  // Expand to three variables. For partial functions this remains exact:
  // unused inputs can be fixed without increasing the size of a completion.
  unsigned care=0,truth=0;
  for(unsigned r=0;r<8;++r) {
    const unsigned j=r&((1u<<n)-1);
    care|=unsigned(c[j])<<r;
    truth|=unsigned(t[j]&&c[j])<<r;
  }
  if(care==255u) return min3[(truth^(truth&1u?255u:0u))>>1];
  int best=7;
  for(unsigned f=0;f<256;++f) if((f&care)==truth)
    best=std::min(best,min3[(f^(f&1u?255u:0u))>>1]);
  return best;
}
std::uint64_t canonical_residual_key(int n,const Bytes& t,const Bytes& c) {
  // Free input phases, input permutations, and output phase preserve minimum
  // AIG size. Canonicalize the complete partial specification (care and cared
  // truth bits together), not just one arbitrary completion.
  std::vector<int> permutation(static_cast<std::size_t>(n));
  for(int i=0;i<n;++i) permutation[static_cast<std::size_t>(i)]=i;
  std::uint64_t best=std::numeric_limits<std::uint64_t>::max();
  do {
    for(unsigned input_phase=0;input_phase<(1u<<n);++input_phase) {
      unsigned care_bits=0,truth_bits=0;
      for(unsigned row=0;row<(1u<<n);++row) {
        unsigned old=input_phase;
        for(int i=0;i<n;++i)
          if(row&(1u<<i)) old^=1u<<permutation[static_cast<std::size_t>(i)];
        if(c[old]) {
          care_bits|=1u<<row;
          if(t[old]) truth_bits|=1u<<row;
        }
      }
      for(unsigned output_phase=0;output_phase<2;++output_phase) {
        unsigned phased_truth=truth_bits;
        if(output_phase) phased_truth^=care_bits;
        const std::uint64_t key=(std::uint64_t(n)<<32)|
            (std::uint64_t(care_bits)<<16)|phased_truth;
        best=std::min(best,key);
      }
    }
  } while(std::next_permutation(permutation.begin(),permutation.end()));
  return best;
}
int bound(int n,const Bytes& t,const Bytes& c,bool trust,
          std::unordered_map<std::uint64_t,int>& memo,
          bool canonicalize_residual=false) {
  if(n<=3) return small_exact(n,t,c);
  // A literal is essential but has a zero-gate realization: the reader
  // elimination argument requires a nontrivial target. Check all zero-gate
  // completions before applying it, including partial-care specifications.
  for(int node=-1;node<n;++node) {
    int phase=-1; bool possible=true;
    for(unsigned r=0;r<t.size();++r) if(c[r]) {
      int required=t[r]^(node<0?0:static_cast<int>((r>>node)&1u));
      if(phase<0)phase=required;
      else if(phase!=required){possible=false;break;}
    }
    if(possible)return 0;
  }
  // Limit recursive lookup to small tables; larger API inputs use support.
  if(n>6) return support_bound(n,t,c);
  // Cache complete/partial pairs for n<=5 (two 32-bit masks). Avoid n=6 key overflow.
  std::uint64_t key=0;
  if(n<=5) {
    if(n<=4) {
      if(canonicalize_residual) key=canonical_residual_key(n,t,c);
      else {
        std::uint64_t care=0,truth=0;
        for(unsigned r=0;r<t.size();++r) {
          care|=std::uint64_t(c[r])<<r;
          truth|=std::uint64_t(c[r]&&t[r])<<r;
        }
        key=(std::uint64_t(n)<<32)|(care<<16)|truth;
      }
    }
    if(n<=4){auto it=memo.find(key);if(it!=memo.end())return it->second;}
  }
  int result=support_bound(n,t,c);
  if(n==4) {
    unsigned f=0, mask=0;
    for(unsigned r=0;r<16;++r){mask|=unsigned(c[r])<<r;f|=unsigned(t[r]&&c[r])<<r;}
    // Enumerate at most 256 completions. A partial table with more don't-cares
    // still receives the independent support and restriction bounds below.
    result = std::max(result, four_input_lookup(f, mask, trust));
  }
  for(int i=0;i<n;++i) {
    bool essential=false;
    for(unsigned r=0;r<t.size();++r) if(!(r&(1u<<i))) {
      unsigned s=r|(1u<<i);
      if(c[r]&&c[s]&&t[r]!=t[s]) {essential=true;break;}
    }
    if(!essential) continue;
    int lb[2]; bool nonconstant[2]={false,false};
    for(int a=0;a<2;++a) {
      Bytes rt,rc;restrict_tables(n,t,c,{i},a,rt,rc);
      lb[a]=bound(n-1,rt,rc,trust,memo,true);
      bool zero=false,one=false;
      for(unsigned r=0;r<rt.size();++r) if(rc[r]) {zero=zero||rt[r]==0;one=one||rt[r]!=0;}
      nonconstant[a]=zero&&one;
    }
    result=std::max(result,1+std::max(lb[0],lb[1]));
    // Either >=2 readers, or a single internal reader has a controlling
    // input value and its constant output eliminates at least one successor.
    // Both cofactors nonconstant ensures that reader cannot be the root.
    if(nonconstant[0]&&nonconstant[1]) result=std::max(result,2+std::min(lb[0],lb[1]));
  }
  if(n<=4) memo.emplace(key,result);
  return result;
}

using Word = std::uint64_t;
constexpr std::array<Word, 6> input_columns{{
    0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
    0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL}};

Word project_cofactor(Word table, int n, int input, int value) {
  const int width = 1 << input;
  const Word block = (Word{1} << width) - 1;
  Word result = 0;
  for (int row = 0; row < (1 << (n - 1)); row += width)
    result |= ((table >> (2 * row + value * width)) & block) << row;
  return result;
}

bool has_zero_gate_completion(int n, Word truth, Word care) {
  if (truth == 0 || truth == care) return true;
  for (int input = 0; input < n; ++input) {
    const Word column = input_columns[input] & care;
    if (truth == column || truth == (care ^ column)) return true;
  }
  return false;
}

int minimum_readers(int n, Word differences) {
  // A set of omitted inputs is invalid iff it contains a conflicting
  // pair's difference mask. Each shift closes upward in one coordinate.
  Word invalid_omissions = differences;
  for (int input = 0; input < n; ++input)
    invalid_omissions |= (invalid_omissions & ~input_columns[input]) << (1 << input);
  int fewest_kept = n;
  for (unsigned omit = 0; omit < (1u << n); ++omit) {
    if ((invalid_omissions >> omit) & 1) continue;
    int kept = n;
    for (unsigned bits = omit; bits; bits &= bits - 1) --kept;
    fewest_kept = std::min(fewest_kept, kept);
  }
  return fewest_kept;
}

int fanout_weight(int lb0, int lb1, bool constant0, bool constant1) {
  const int control0 = constant0 ? 1 + lb1 : std::max(2 + lb0, 1 + lb1);
  const int control1 = constant1 ? 1 + lb0 : std::max(2 + lb1, 1 + lb0);
  return std::min(control0, control1);
}

class FanoutBound {
public:
  explicit FanoutBound(bool trust) : trust_(trust) {}

  int compute(int n, Word truth, Word care) {
    if (has_zero_gate_completion(n, truth, care)) return 0;
    // Complementing the output leaves its minimum size unchanged.
    truth = std::min(truth, care ^ truth);
    if (n <= 3) {
      const unsigned free = 255u ^ static_cast<unsigned>(care);
      int best = 7;
      for (unsigned sub = free;; sub = (sub - 1) & free) {
        const unsigned full = static_cast<unsigned>(truth) | sub;
        best = std::min(best, min3[(full ^ (full & 1u ? 255u : 0u)) >> 1]);
        if (!sub) return best;
      }
    }
    // A six-input root has no six-input descendants. The smaller arities
    // fit both masks in one key and need no permutation canonicalization.
    const Word key = n < 6 ? (care << 32) | truth : 0;
    if (n < 6) {
      const auto found = memo_[n].find(key);
      if (found != memo_[n].end()) return found->second;
    }

    const unsigned rows = 1u << n;
    Word differences = 0;
    for (unsigned a = 0; a < rows; ++a)
      if ((truth >> a) & 1)
        for (unsigned b = 0; b < rows; ++b)
          if (((care ^ truth) >> b) & 1) differences |= Word{1} << (a ^ b);

    int result = std::max(minimum_readers(n, differences) - 1, 1);
    if (n == 4)
      result = std::max(result, four_input_lookup(static_cast<unsigned>(truth),
                                                  static_cast<unsigned>(care), trust_));

    unsigned relevant = 0;
    for (unsigned d = 1; d < rows; ++d)
      if ((differences >> d) & 1) relevant |= d;
    std::array<int, 6> weights{};
    for (int input = 0; input < n; ++input) {
      if (!(relevant & (1u << input))) continue;
      const Word care0 = project_cofactor(care, n, input, 0);
      const Word care1 = project_cofactor(care, n, input, 1);
      const Word truth0 = project_cofactor(truth, n, input, 0);
      const Word truth1 = project_cofactor(truth, n, input, 1);
      const int lb0 = compute(n - 1, truth0, care0);
      const int lb1 = compute(n - 1, truth1, care1);
      // A controlling value removes the reader and a successor, unless the
      // reader is the output. That exception requires a constant cofactor.
      weights[input] = fanout_weight(lb0, lb1, truth0 == 0 || truth0 == care0,
                                    truth1 == 0 || truth1 == care1);
    }
    for (unsigned d = 1; d < rows; ++d) {
      if (!((differences >> d) & 1)) continue;
      int weakest = std::numeric_limits<int>::max();
      for (int input = 0; input < n; ++input)
        if (d & (1u << input)) weakest = std::min(weakest, weights[input]);
      result = std::max(result, weakest);
    }
    if (n < 6) memo_[n].emplace(key, result);
    return result;
  }

private:
  bool trust_;
  std::array<std::unordered_map<Word, int>, 6> memo_;
};

struct CertificateOrbit {
  Word key = 0;
  std::array<unsigned, 4> axes{};
  unsigned input_phase = 0;
  unsigned output_phase = 0;
};

CertificateOrbit certificate_orbit(int n, Word truth, Word care) {
  CertificateOrbit best;
  best.key = std::numeric_limits<Word>::max();
  std::array<unsigned, 4> axes{0, 1, 2, 3};
  const unsigned rows = 1u << n;
  do {
    std::array<unsigned, 16> permuted{};
    for (unsigned row = 0; row < rows; ++row)
      for (int i = 0; i < n; ++i) permuted[row] |= ((row >> i) & 1u) << axes[i];
    for (unsigned phase = 0; phase < rows; ++phase) {
      Word canonical_care = 0, canonical_truth = 0;
      for (unsigned row = 0; row < rows; ++row) {
        const unsigned original = permuted[row] ^ phase;
        canonical_care |= ((care >> original) & 1) << row;
        canonical_truth |= ((truth >> original) & 1) << row;
      }
      const Word complement = canonical_care ^ canonical_truth;
      const unsigned output_phase = complement < canonical_truth;
      const Word key = (Word(n) << 32) | (canonical_care << 16) |
                       std::min(canonical_truth, complement);
      if (key < best.key) best = {key, axes, phase, output_phase};
    }
  } while (std::next_permutation(axes.begin(), axes.begin() + n));
  return best;
}

class MathCertificateBuilder {
public:
  MathCertificateBuilder(std::ostream& out, bool enumerate_four)
      : out_(out), enumerate_four_(enumerate_four) {}

  struct Node { int lower; unsigned id; };

  Node prove(int n, Word truth, Word care) {
    const auto key = std::make_tuple(n, truth, care);
    const auto found = memo_.find(key);
    if (found != memo_.end()) return found->second;

    CertificateOrbit orbit;
    const auto emit = [&](int lower, const char* rule) {
      out_ << n << ' ' << truth << ' ' << care << ' ' << rule;
      const Node node{lower, static_cast<unsigned>(memo_.size())};
      memo_.emplace(key, node);
      if (orbit.key != 0) representatives_.try_emplace(orbit.key, Representative{node, orbit});
      return node;
    };
    if (has_zero_gate_completion(n, truth, care)) {
      const Node node = emit(0, "trivial");
      out_ << '\n';
      return node;
    }

    // Canonicalize only small residuals. The checker validates the explicit
    // transform and never relies on the producer's canonicalization.
    if (n <= 4) {
      orbit = certificate_orbit(n, truth, care);
      const auto previous = representatives_.find(orbit.key);
      if (previous != representatives_.end()) {
        const auto& representative = previous->second;
        const Node node = emit(representative.node.lower, "npn");
        out_ << ' ' << representative.node.id;
        std::array<unsigned, 4> axes{};
        unsigned phase = representative.orbit.input_phase;
        for (int i = 0; i < n; ++i) {
          const unsigned target_axis = orbit.axes[i];
          const unsigned source_axis = representative.orbit.axes[i];
          axes[target_axis] = source_axis;
          phase ^= ((orbit.input_phase >> target_axis) & 1u) << source_axis;
        }
        for (int i = 0; i < n; ++i) out_ << ' ' << axes[i];
        out_ << ' ' << phase << ' ' << (orbit.output_phase ^ representative.orbit.output_phase)
             << '\n';
        return node;
      }
    }

    // Only the enumerator in the standalone checker is needed to trust this
    // leaf. The small table here just tells the producer which rule to try.
    if (n <= 3) {
      const int small = FanoutBound(false).compute(n, truth, care);
      const Node node = emit(small, "small");
      out_ << ' ' << small << '\n';
      return node;
    }

    const unsigned rows = 1u << n;
    std::array<std::pair<unsigned,unsigned>, 64> example{};
    Word differences = 0;
    unsigned relevant = 0;
    for (unsigned a = 0; a < rows; ++a) {
      if (!((truth >> a) & 1)) continue;
      for (unsigned b = 0; b < rows; ++b) {
        if (!(((care ^ truth) >> b) & 1)) continue;
        example[a ^ b] = {a, b};
        differences |= Word{1} << (a ^ b);
        relevant |= a ^ b;
      }
    }

    std::array<Node, 6> low{}, high{};
    std::array<int, 6> weights{};
    for (int i = 0; i < n; ++i) {
      if (!(relevant & (1u << i))) continue;
      const Word t0 = project_cofactor(truth, n, i, 0);
      const Word t1 = project_cofactor(truth, n, i, 1);
      const Word c0 = project_cofactor(care, n, i, 0);
      const Word c1 = project_cofactor(care, n, i, 1);
      low[i] = prove(n - 1, t0, c0);
      high[i] = prove(n - 1, t1, c1);
      weights[i] = fanout_weight(low[i].lower, high[i].lower,
                                 t0 == 0 || t0 == c0, t1 == 0 || t1 == c1);
    }

    const int readers = minimum_readers(n, differences);
    int best = std::max(1, readers - 1);
    unsigned witness = 0;
    int basic_for_witness = 0;
    for (unsigned d = 1; d < rows; ++d) {
      if (!((differences >> d) & 1)) continue;
      int fanout = std::numeric_limits<int>::max();
      int basic = fanout;
      for (int i = 0; i < n; ++i) {
        if (!(d & (1u << i))) continue;
        fanout = std::min(fanout, weights[i]);
        basic = std::min(basic, 1 + std::max(low[i].lower, high[i].lower));
      }
      if (fanout <= best) continue;
      best = fanout;
      witness = d;
      basic_for_witness = basic;
    }

    if (enumerate_four_ && n == 4 && best < certified_four_input_cap) {
      const int enumerated = independent_four_input_lower_bound({n, truth, care});
      if (enumerated > best) {
        const Node node = emit(enumerated, "small4");
        out_ << ' ' << enumerated << '\n';
        return node;
      }
    }
    if (witness) {
      const Node node = emit(best, basic_for_witness == best ? "eliminate" : "fanout");
      out_ << ' ' << example[witness].first << ' ' << example[witness].second;
      for (int i = 0; i < n; ++i)
        if (witness & (1u << i)) out_ << ' ' << low[i].id << ' ' << high[i].id;
      out_ << '\n';
      return node;
    }
    if (readers - 1 == best) {
      const Node node = emit(best, "read");
      out_ << ' ' << readers << '\n';
      return node;
    }
    const Node node = emit(best, "nonliteral");
    out_ << '\n';
    return node;
  }

private:
  struct Representative { Node node; CertificateOrbit orbit; };
  std::ostream& out_;
  bool enumerate_four_;
  std::map<std::tuple<int,Word,Word>, Node> memo_;
  std::unordered_map<Word, Representative> representatives_;
};

int fanout_bound(int n, const Bytes& truth, const Bytes& care, bool trust) {
  Word cared = 0, value = 0;
  for (unsigned row = 0; row < truth.size(); ++row) {
    if (!care[row]) continue;
    cared |= Word{1} << row;
    if (truth[row]) value |= Word{1} << row;
  }
  return FanoutBound(trust).compute(n, value, cared);
}
void validate(int n,const Bytes& t,const Bytes& c) {
  if(n<0||n>16||t.size()!=(std::size_t(1)<<n)||c.size()!=t.size())
    throw std::invalid_argument("invalid Boolean tables for complexity bound");
  for(unsigned r=0;r<t.size();++r) if(t[r]>1||c[r]>1) throw std::invalid_argument("non-Boolean table");
}
// Read-set bound for partial (and complete) specifications. If a circuit's
// output cone reads only inputs R, cared rows agreeing on R get the same
// output, so R must separate every cared 0-row from every cared 1-row. The
// cone connects |R| distinct inputs through two-input gates, so it has at
// least |R|-1 gates. tau = the minimum such |R| (exact when the search fits;
// otherwise the essential inputs, which every separating R contains).
int min_read_set(int n,const Bytes& t,const Bytes& c) {
  std::vector<unsigned> zeros,ones;
  for(unsigned r=0;r<t.size();++r) if(c[r]) (t[r]?ones:zeros).push_back(r);
  if(zeros.empty()||ones.empty()) return 0;
  unsigned essential=0;
  for(int i=0;i<n;++i) for(unsigned r=0;r<t.size();++r)
    if(!(r&(1u<<i))&&c[r]&&c[r|(1u<<i)]&&t[r]!=t[r|(1u<<i)]) {essential|=1u<<i;break;}
  const auto popcount=[](unsigned x){int k=0;for(;x;x&=x-1)++k;return k;};
  const unsigned full=n>=32?~0u:((1u<<n)-1u);
  const unsigned others=full&~essential;
  int free_count=popcount(others);
  // Work: 2^free subsets, each testing |zeros|*|ones| pairs at worst.
  const double work=std::ldexp(double(zeros.size())*double(ones.size()),free_count);
  if(work>4e8) return popcount(essential);
  std::vector<unsigned> free_bits;
  for(int i=0;i<n;++i) if(others&(1u<<i)) free_bits.push_back(1u<<i);
  for(int extra=0;extra<=free_count;++extra) {
    // Enumerate subsets of free_bits of size extra (Gosper over indices).
    if(extra==0) {
      std::unordered_set<unsigned> zero_proj;bool ok=true;
      for(unsigned r:zeros) zero_proj.insert(r&essential);
      for(unsigned r:ones) if(zero_proj.count(r&essential)) {ok=false;break;}
      if(ok) return popcount(essential);
      continue;
    }
    unsigned sub=(1u<<extra)-1u;
    while(sub<(1u<<free_count)) {
      unsigned mask=essential;
      for(int k=0;k<free_count;++k) if(sub&(1u<<k)) mask|=free_bits[std::size_t(k)];
      std::unordered_set<unsigned> zero_proj;
      for(unsigned r:zeros) zero_proj.insert(r&mask);
      bool ok=true;
      for(unsigned r:ones) if(zero_proj.count(r&mask)) {ok=false;break;}
      if(ok) return popcount(mask);
      const unsigned low=sub&(~sub+1u),ripple=sub+low;
      sub=(((ripple^sub)>>2)/low)|ripple;
    }
  }
  return n;
}
} // namespace
bool proof_checked_bounds_enabled() {
#ifdef SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS
  return true;
#else
  return false;
#endif
}
int circuit_lower_bound(int n,const Bytes& t,const Bytes& c,bool trust,bool fanout) {
  validate(n,t,c);
  if (fanout && n <= 6) return fanout_bound(n,t,c,trust);
  std::unordered_map<std::uint64_t,int> memo;
  return std::max(bound(n,t,c,trust,memo,false), std::max(0, min_read_set(n,t,c) - 1));
}
int read_set_lower_bound(int n,const Bytes& t,const Bytes& c) {
  validate(n,t,c);return std::max(0,min_read_set(n,t,c)-1);
}
int restricted_circuit_lower_bound(int n,const Bytes& t,const Bytes& c,
    const std::vector<int>& inputs,int assignment,bool trust,bool fanout) {
  validate(n,t,c);
  if(inputs.size()>static_cast<unsigned>(n)||assignment<0||assignment>=(1<<inputs.size()))
    throw std::invalid_argument("invalid restriction assignment");
  Bytes rt,rc;restrict_tables(n,t,c,inputs,assignment,rt,rc);
  const int remaining = n - static_cast<int>(inputs.size());
  if (fanout && remaining <= 6) return fanout_bound(remaining,rt,rc,trust);
  std::unordered_map<std::uint64_t,int> memo;return bound(remaining,rt,rc,trust,memo,false);
}

void write_math_certificate(std::ostream& out, int n, const Bytes& truth, const Bytes& care,
                            bool enumerate_four) {
  const auto t = pack_math_target(n, truth, care);
  out << "SYNSAT-AIG-BOUND-1\n";
  const auto root = MathCertificateBuilder(out, enumerate_four).prove(t.inputs, t.truth, t.care);
  out << "root " << root.id << '\n';
}

std::vector<std::array<int, 4>> certified_first_gate_floors(int n,
    const Bytes& truth, const Bytes& care) {
  const auto target = pack_math_target(n, truth, care);
  std::array<std::array<MathBound, 2>, 6> restrictions{};
  for (int axis = 0; axis < n; ++axis) {
    for (int value = 0; value < 2; ++value) {
      Bytes sub_truth, sub_care;
      restrict_tables(n, truth, care, {axis}, value, sub_truth, sub_care);
      const auto projected = pack_math_target(n - 1, sub_truth, sub_care);
      std::stringstream proof;
      write_math_certificate(proof, n - 1, sub_truth, sub_care);
      restrictions[axis][value] = check_math_certificate(proof, &projected);
    }
  }
  constexpr std::array<int, 4> operations{8, 2, 4, 14};
  std::vector<std::array<int, 4>> floors;
  for (int second = 1; second < n; ++second) {
    for (int first = 0; first < second; ++first) {
      auto& pair = floors.emplace_back();
      for (std::size_t op = 0; op < operations.size(); ++op)
        pair[op] = checked_first_gate_floor(target, first, second, operations[op],
                                            restrictions[first], restrictions[second]);
    }
  }
  return floors;
}
} // namespace synsat
