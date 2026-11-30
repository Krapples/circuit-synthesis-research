#include "complexity_bounds.hpp"
#include "archived_bounds.hpp"
#include "enumerated_bounds4.hpp"
#include "proof_checked_bounds4.hpp"
#include <algorithm>
#include <array>
#include <limits>
#include <stdexcept>
#include <cmath>
#include <unordered_map>
#include <unordered_set>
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
    unsigned free=65535u^mask;
    // Enumerate at most 256 completions. A partial table with more don't-cares
    // still receives the independent support and restriction bounds below.
    int missing=0;for(unsigned x=free;x;x&=x-1)++missing;
    if(missing<=8) {
      int best=99;
      for(unsigned sub=free;;sub=(sub-1)&free) {
        unsigned full=f|sub;
        int lb=detail::enumerated_bounds4[(full^(full&1u?65535u:0u))>>1];
        if(trust)lb=std::max(lb,int(archive_table()[full]));
#ifdef SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS
        lb=std::max(lb,int(checked_table()[full]));
#endif
        best=std::min(best,lb);
        if(!sub)break;
      }
      result=std::max(result,best);
    }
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
int circuit_lower_bound(int n,const Bytes& t,const Bytes& c,bool trust) {
  validate(n,t,c);std::unordered_map<std::uint64_t,int> memo;
  return std::max(bound(n,t,c,trust,memo,false),read_set_lower_bound(n,t,c));
}
int read_set_lower_bound(int n,const Bytes& t,const Bytes& c) {
  validate(n,t,c);return std::max(0,min_read_set(n,t,c)-1);
}
int restricted_circuit_lower_bound(int n,const Bytes& t,const Bytes& c,
    const std::vector<int>& inputs,int assignment,bool trust) {
  validate(n,t,c);
  if(inputs.size()>static_cast<unsigned>(n)||assignment<0||assignment>=(1<<inputs.size()))
    throw std::invalid_argument("invalid restriction assignment");
  Bytes rt,rc;restrict_tables(n,t,c,inputs,assignment,rt,rc);
  std::unordered_map<std::uint64_t,int> memo;return bound(n-static_cast<int>(inputs.size()),rt,rc,trust,memo,false);
}
} // namespace synsat
