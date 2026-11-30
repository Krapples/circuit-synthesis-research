#include "constructive.hpp"
#include "enumerated_witnesses.hpp"
#include "supplemental_witnesses.hpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <functional>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <utility>

namespace synsat { namespace {
using U = std::uint64_t;
using Bytes = std::vector<std::uint8_t>;
constexpr int ops[]={2,4,8,14};
U mask(int n){return n==6?~U(0):(U(1)<<(1<<n))-1;}
U pack(const Bytes& b){U t=0;for(std::size_t i=0;i<b.size();++i)if(b[i])t|=U(1)<<i;return t;}
U pi_bits(int n,int i){U f=0;for(int r=0;r<(1<<n);++r)if(r&(1<<i))f|=U(1)<<r;return f;}
U apply(int op,U a,U b,U m){U f=0;if(op&1)f|=~a&~b;if(op&2)f|=a&~b;if(op&4)f|=~a&b;if(op&8)f|=a&b;return f&m;}
using W=ConstructiveResult;
struct Sig {int node=-1;bool inv=false;}; // node -1 = constant zero (or one if inverted)
Sig neg(Sig a){a.inv=!a.inv;return a;}
struct Builder {
  int n; U full; std::vector<U> bits; std::vector<AigGate> gates;
  explicit Builder(int inputs):n(inputs),full(mask(n)){for(int i=0;i<n;++i)bits.push_back(pi_bits(n,i));}
  U value(Sig s)const {return (s.node<0?0:bits.at(s.node))^(s.inv?full:0);}
  Sig gate(int op,Sig a,Sig b){
    U f=apply(op,value(a),value(b),full);bool inv=f&1;U norm=f^(inv?full:0);
    if(!norm)return {-1,inv};
    auto same=std::find(bits.begin(),bits.end(),norm);
    if(same!=bits.end())return {int(same-bits.begin()),inv};
    // If the result is neither constant nor an existing signal, neither
    // operand can be constant and the two nodes must be different.
    if(a.node<0||b.node<0||a.node==b.node)throw std::logic_error("unsimplified unary gate");
    if(a.node>b.node){std::swap(a,b);op=(op&9)|((op&2)<<1)|((op&4)>>1);}
    int tt=0;for(int r=0;r<4;++r){int t=r^(a.inv?1:0)^(b.inv?2:0);tt|=(((op>>t)&1)^int(inv))<<r;}
    if(tt!=2&&tt!=4&&tt!=8&&tt!=14)throw std::logic_error("non-AIG constructive gate");
    int node=int(bits.size());bits.push_back(norm);gates.push_back({tt,a.node,b.node});return {node,inv};
  }
  W finish(Sig out,const std::string& method)const {
    W w;w.found=true;w.method=method;w.output_inverted=out.inv;
    if(out.node<0){w.output_is_constant=true;w.constant_value=out.inv;return w;}
    std::vector<int> remap(bits.size(),-1);for(int i=0;i<n;++i)remap[i]=i;
    std::function<int(int)> visit=[&](int v){if(remap[v]>=0)return remap[v];const auto& g=gates[v-n];int a=visit(g.fanin0),b=visit(g.fanin1),op=g.truth_table;
      if(a>b){std::swap(a,b);op=(op&9)|((op&2)<<1)|((op&4)>>1);}
      int node=n+int(w.gates.size());w.gates.push_back({op,a,b});return remap[v]=node;};
    w.output_node=visit(out.node);return w;
  }
};
Sig embed(Builder& b,const W& w,std::vector<Sig> nodes){
  if(w.output_is_constant)return {-1,bool(w.constant_value)};
  for(const auto& g:w.gates)nodes.push_back(b.gate(g.truth_table,nodes.at(g.fanin0),nodes.at(g.fanin1)));
  Sig out=nodes.at(w.output_node);return w.output_inverted?neg(out):out;
}
Sig xor_by_aig(Builder& b,Sig lhs,Sig rhs){
  // XOR = (lhs & !rhs) | (!lhs & rhs), using the three normalized
  // zero-preserving AIG operators and free complemented edges.
  Sig left_only=b.gate(2,lhs,rhs);
  Sig right_only=b.gate(4,lhs,rhs);
  return b.gate(14,left_only,right_only);
}
bool valid_witness(int n,U f,U c,const W& w){
  if(!w.found)return false;
  if(w.output_is_constant)return w.gates.empty()&&(((w.constant_value?mask(n):0)^f)&c)==0;
  if(w.output_node<0||w.output_node>=n+int(w.gates.size()))return false;
  std::vector<U> v;for(int i=0;i<n;++i)v.push_back(pi_bits(n,i));
  for(const auto& g:w.gates){if(g.fanin0<0||g.fanin0>=g.fanin1||g.fanin1>=int(v.size())||std::find(std::begin(ops),std::end(ops),g.truth_table)==std::end(ops))return false;v.push_back(apply(g.truth_table,v[g.fanin0],v[g.fanin1],mask(n)));}
  return ((v[w.output_node]^(w.output_inverted?mask(n):0)^f)&c)==0;
}
W zero_witness(int n,U f,U c){
  for(int i=-1;i<n;++i)for(bool inv:{false,true}){U v=(i<0?0:pi_bits(n,i))^(inv?mask(n):0);if(((v^f)&c)==0){W w;w.found=true;w.method="literal";w.output_node=i;w.output_is_constant=i<0;w.constant_value=inv;w.output_inverted=inv;return w;}}
  return {};
}
// Supplemental library maps all normalized NPN orbit members to a recipe.
struct Recipe {const detail::SupplementalWitness* w=nullptr;std::array<int,4> p{};int phase=0;bool inv=false;};
// This table is about a megabyte. Keep its initialization buffer on the heap:
// Windows commonly gives executables a 1 MiB stack, and a local std::array
// here can overflow it before the first four-input fallback lookup completes.
const std::vector<Recipe>& recipes(){static const auto table=[](){std::vector<Recipe> t(32768);
  for(const auto& w:detail::supplemental_witnesses){std::array<int,4> p{{0,1,2,3}};do{for(int phase=0;phase<16;++phase){unsigned f=0;for(int r=0;r<16;++r){int old=phase;for(int i=0;i<4;++i)if(r&(1<<p[i]))old^=1<<i;f|=((w.tt>>old)&1u)<<r;}bool inv=f&1;f^=inv?65535:0;
    auto& e=t[f>>1];if(!e.w||e.w->gates.size()>w.gates.size())e={&w,p,phase,inv};}
  }while(std::next_permutation(p.begin(),p.end()));}return t;}();return table;}
W lookup_complete(int n,U f){
  W z=zero_witness(n,f,mask(n));if(z.found)return z;
  if(n<2||n>4)return {};
  bool inv=f&1;U norm=f^(inv?mask(n):0);U code=n==2?detail::witness2[norm>>1]:n==3?detail::witness3[norm>>1]:detail::witness4[norm>>1];
  if(code){W w;w.found=true;w.method="enumerated-library";w.output_inverted=inv;int count=code&7;w.output_node=n+count-1;
    for(int i=0;i<count;++i){unsigned byte=(code>>(3+8*i))&255u;int rank=byte/4,b=1;while(b*(b+1)/2<=rank)++b;int a=rank-b*(b-1)/2;w.gates.push_back({ops[byte%4],a,b});}return w;}
  if(n==4){auto& e=recipes()[norm>>1];if(e.w){Builder b(n);std::vector<Sig> inputs;for(int i=0;i<4;++i)inputs.push_back({e.p[i],bool(e.phase&(1<<i))});W w;w.found=true;w.gates=e.w->gates;w.output_node=e.w->out;w.output_inverted=e.w->inv;Sig s=embed(b,w,inputs);s.inv^=e.inv^inv;return b.finish(s,"supplemental-library");}}
  return {};
}
using Key=std::tuple<int,U,U>;
using Cache=std::map<Key,W>;
Cache load_cache(const std::string& path){Cache cache;if(path.empty())return cache;std::ifstream in(path);if(!in)return cache;std::string line;int lineno=0;
  while(std::getline(in,line)){++lineno;if(line.empty()||line[0]=='#')continue;std::istringstream s(line);std::string ver;int n,k,out,inv;U f;
    if(!(s>>ver>>n>>std::hex>>f>>std::dec>>k>>out>>inv)||ver!="SW1"||n<0||n>6||k<0||k>1000||inv<0||inv>1||(f&~mask(n)))throw std::runtime_error("invalid witness cache line "+std::to_string(lineno));
    W w;w.found=true;w.method="witness-cache";w.output_node=out;w.output_inverted=bool(inv);w.output_is_constant=out==-1;w.constant_value=inv;
    for(int i=0;i<k;++i){AigGate g;if(!(s>>g.truth_table>>g.fanin0>>g.fanin1))throw std::runtime_error("truncated witness cache");w.gates.push_back(g);}std::string extra;if(s>>extra||!valid_witness(n,f,mask(n),w))throw std::runtime_error("invalid cached witness at line "+std::to_string(lineno));
    // Cache complemented targets together; a witness is never a lower bound.
    bool phase=f&1;if(phase){f^=mask(n);w.output_inverted=!w.output_inverted;w.constant_value^=1;}
    Key key{n,f,mask(n)};auto it=cache.find(key);if(it==cache.end()||it->second.gates.size()>w.gates.size())cache[key]=std::move(w);
  }return cache;}
void restrict_one(int n,U f,U c,int i,int a,U& rf,U& rc){rf=rc=0;int j=0;for(int r=0;r<(1<<n);++r)if(((r>>i)&1)==a){rf|=((f>>r)&1)<<j;rc|=((c>>r)&1)<<j;++j;}}
std::vector<Sig> other_inputs(int n,int i){std::vector<Sig> r;for(int j=0;j<n;++j)if(j!=i)r.push_back({j,false});return r;}

class Search {
  const AigOptions& options_;Cache cache_;std::uint64_t used_=0,limit_;
  struct Realization {
    W witness;
    std::vector<U> signals;
    U output;
  };
  using Alternatives = std::vector<Realization>;
  std::map<std::tuple<int, U, U, int>, Alternatives> recursive_cache_;
  bool tick(){if(used_>=limit_)return false;++used_;return true;}
  bool consider(W& best,W w,int k,int n,U f,U c){if(!w.found||int(w.gates.size())>k|| (best.found&&w.gates.size()>=best.gates.size()))return false;
    if(!valid_witness(n,f,c,w))throw std::logic_error("constructive candidate failed independent simulation");
    best=std::move(w);return true;}
  W lookup(int n,U f,U c,int k){W best=zero_witness(n,f,c);if(best.found)return best;
    if(c==mask(n)){bool inv=f&1;U norm=f^(inv?mask(n):0);auto it=cache_.find({n,norm,c});if(it!=cache_.end()){W w=it->second;w.output_inverted^=inv;if(w.output_is_constant)w.constant_value^=static_cast<int>(inv);consider(best,std::move(w),k,n,f,c);}consider(best,lookup_complete(n,f),k,n,f,c);}
    else if(n<=4){U free=mask(n)^c;int missing=0;for(U x=free;x;x&=x-1)++missing;if(missing<=8)for(U sub=free;;sub=(sub-1)&free){if(!tick())break;consider(best,lookup_complete(n,(f&c)|sub),k,n,f,c);if(!sub|| (best.found&&best.gates.empty()))break;}}
    return best;}
  bool done(const W& w,int stop){return w.found&&int(w.gates.size())<=stop;}

  void retain(Alternatives& out, W w, int k, int n, U f, U c) {
    constexpr std::size_t beam = 3;
    if (!w.found || int(w.gates.size()) > k ||
        (out.size() == beam && w.gates.size() > out.back().witness.gates.size())) return;
    if (!valid_witness(n, f, c, w))
      throw std::logic_error("recursive constructive candidate failed independent simulation");
    Builder builder(n);
    std::vector<Sig> inputs;
    for (int axis = 0; axis < n; ++axis) inputs.push_back({axis, false});
    const U value = builder.value(embed(builder, w, std::move(inputs)));
    std::vector<U> signals(builder.bits.begin() + n, builder.bits.end());
    std::sort(signals.begin(), signals.end());
    for (const auto& existing : out)
      if (existing.output == value && existing.signals == signals) return;
    auto pos = std::upper_bound(out.begin(), out.end(), w.gates.size(),
        [](std::size_t size, const Realization& item) { return size < item.witness.gates.size(); });
    if (out.size() == beam && pos == out.end()) return;
    out.insert(pos, {std::move(w), std::move(signals), value});
    if (out.size() > beam) out.pop_back();
  }

  void decompose_block(Alternatives& out, int n, U f, U c, int k,
                       unsigned block, int width, int goal) {
    std::vector<Sig> selected, outside;
    for (int axis = 0; axis < n; ++axis)
      (block & (1u << axis) ? selected : outside).push_back({axis, false});
    struct Slice { U zero = 0; U one = 0; };
    std::array<Slice, 16> slices{};
    const int slice_count = 1 << (n - width);
    for (int row = 0; row < (1 << n); ++row) {
      if (!((c >> row) & 1)) continue;
      int inner = 0, outer = 0;
      for (std::size_t i = 0; i < selected.size(); ++i)
        inner |= ((row >> selected[i].node) & 1) << i;
      for (std::size_t i = 0; i < outside.size(); ++i)
        outer |= ((row >> outside[i].node) & 1) << i;
      U& rows = (f >> row) & 1 ? slices[outer].one : slices[outer].zero;
      rows |= U(1) << inner;
    }
    if (std::none_of(slices.begin(), slices.begin() + slice_count,
                     [](const Slice& slice) { return slice.zero && slice.one; })) return;

    for (U signal = 2; signal <= mask(width) && tick(); signal += 2) {
      U residual_truth = 0, residual_care = 0;
      bool consistent = true;
      for (int i = 0; i < slice_count; ++i) {
        const auto [zero, one] = slices[i];
        // Within a fixed outside assignment, each output fiber of the
        // block function must be uniform over cared rows.
        if (((zero & signal) && (one & signal)) ||
            ((zero & ~signal) && (one & ~signal))) {
          consistent = false;
          break;
        }
        if ((zero | one) & ~signal) residual_care |= U(1) << (2 * i);
        if ((zero | one) & signal) residual_care |= U(1) << (2 * i + 1);
        if (one & ~signal) residual_truth |= U(1) << (2 * i);
        if (one & signal) residual_truth |= U(1) << (2 * i + 1);
      }
      if (!consistent) continue;
      const W implementation = lookup_complete(width, signal);
      const int cost = static_cast<int>(implementation.gates.size());
      if (!implementation.found || cost == 0 || cost > k) continue;
      const auto& residual = recursive(n - width + 1, residual_truth, residual_care, k - cost);
      for (const auto& realization : residual) {
        if (!tick()) return;
        Builder builder(n);
        const Sig block_signal = embed(builder, implementation, selected);
        std::vector<Sig> inputs{block_signal};
        inputs.insert(inputs.end(), outside.begin(), outside.end());
        const Sig output = embed(builder, realization.witness, std::move(inputs));
        const char* method = width == 2 ? "recursive-pair-decomposition" :
                                          "recursive-ternary-decomposition";
        retain(out, builder.finish(output, method), k, n, f, c);
        if (!out.empty() && done(out.front().witness, goal)) return;
      }
    }
  }

  const Alternatives& recursive(int n, U f, U c, int k, int goal = -1) {
    const auto key = std::make_tuple(n, f & c, c, k);
    auto [entry, fresh] = recursive_cache_.try_emplace(key);
    auto& out = entry->second;
    if (!fresh || k < 0 || !tick()) return out;
    retain(out, n <= 3 ? lookup(n, f & c, c, k) : zero_witness(n, f, c), k, n, f, c);
    if (n < 2 || k == 0 || (!out.empty() && out.front().witness.gates.empty())) return out;
    const auto reached_goal = [&] { return !out.empty() && done(out.front().witness, goal); };
    for (int axis = 0; axis < n && !reached_goal() && tick(); ++axis) {
      U f0, f1, c0, c1;
      restrict_one(n, f, c, axis, 0, f0, c0);
      restrict_one(n, f, c, axis, 1, f1, c1);
      const auto inputs = other_inputs(n, axis);
      // Compatible partial cofactors can share one completion and omit the
      // selector even if their original don't-care masks differ.
      if (!((f0 ^ f1) & c0 & c1)) {
        for (const auto& shared : recursive(n - 1, (f0 & c0) | (f1 & c1), c0 | c1, k)) {
          if (!tick()) break;
          Builder builder(n);
          const Sig out_signal = embed(builder, shared.witness, inputs);
          retain(out, builder.finish(out_signal, "recursive-cofactor-merge"), k, n, f, c);
        }
      }
      if (reached_goal()) break;
      const auto& low = recursive(n - 1, f0, c0, k);
      const auto& high = recursive(n - 1, f1, c1, k);
      for (const auto& a : low) for (const auto& b : high) {
        if (reached_goal() || !tick()) break;
        Builder builder(n);
        const Sig lo = embed(builder, a.witness, inputs);
        const Sig hi = embed(builder, b.witness, inputs);
        const Sig x{axis, false};
        const U lo_bits = builder.value(lo), hi_bits = builder.value(hi);
        if ((lo_bits & ~hi_bits) == 0 || (hi_bits & ~lo_bits) == 0) {
          const bool increasing = (lo_bits & ~hi_bits) == 0;
          const Sig narrow = increasing ? lo : hi;
          const Sig wide = increasing ? hi : lo;
          const Sig select = increasing ? x : neg(x);
          // If narrow implies wide, the two forms are equivalent to the
          // Shannon mux and each drops one selector conjunction.
          const Sig by_union = builder.gate(14, narrow, builder.gate(8, select, wide));
          retain(out, builder.finish(by_union, "recursive-cofactor-implication"), k, n, f, c);
          if (reached_goal() || !tick()) continue;
          const Sig by_intersection = builder.gate(8, wide, builder.gate(14, select, narrow));
          retain(out, builder.finish(by_intersection, "recursive-cofactor-implication"), k, n, f, c);
        } else {
          const Sig l = builder.gate(8, neg(x), lo);
          const Sig h = builder.gate(8, x, hi);
          const Sig joined = builder.gate(14, l, h);
          retain(out, builder.finish(joined, "recursive-cofactor-shannon"), k, n, f, c);
        }
      }
    }
    for (int width : {2, 3}) {
      if (width >= n || reached_goal()) break;
      for (unsigned block = 1; block < (1u << n) && !reached_goal() && used_ < limit_; ++block) {
        unsigned bits = block;
        int count = 0;
        for (; bits; bits &= bits - 1) ++count;
        if (count == width && tick()) decompose_block(out, n, f, c, k, block, width, goal);
      }
    }
    return out;
  }
  // Insert one gate controlled by x on any nonempty subset of uses of a
  // cofactor signal. At x=a it is identity, at x=1-a a constant. Covers
  // both controlling values, including output use. No completeness claim.
  void insert_one(W& best,int n,U f,U c,int k,int stop,int x,int a,const W& base){
    if(!base.found||base.output_is_constant||int(base.gates.size())+1>k)return;
    int count=n-1+int(base.gates.size());
    for(int source=0;source<count&&!done(best,stop);++source){int uses=base.output_node==source;for(const auto& g:base.gates)uses+=(g.fanin0==source)+(g.fanin1==source);
      if(!uses||uses>=63)continue;
      for(int control=0;control<2;++control)for(U subset=1;subset<(U(1)<<uses);++subset){if(!tick()||done(best,stop))return;Builder b(n);auto nodes=other_inputs(n,x);int use=0;Sig h;bool have=false;
        auto read=[&](int id){Sig s=nodes.at(id);if(id!=source)return s;bool replace=(subset>>use++)&1;if(!replace)return s;if(!have){Sig enabled{x,a==0};h=control?b.gate(14,s,neg(enabled)):b.gate(8,s,enabled);have=true;}return h;};
        for(const auto& g:base.gates){Sig u=read(g.fanin0),v=read(g.fanin1);nodes.push_back(b.gate(g.truth_table,u,v));}
        Sig out=read(base.output_node);out.inv^=base.output_inverted;
        if(((b.value(out)^f)&c)==0)consider(best,b.finish(out,"cofactor-insertion"),k,n,f,c);
      }
    }
  }
  // Enumerate a bounded suffix over the cofactor prefix plus the omitted PI.
  // This is heuristic witness generation, not an UNSAT procedure.
  void extend(W& best,int n,U f,U c,int k,int stop,Builder b,int depth){
    if(depth<=0||done(best,stop))return;
    const int count=int(b.bits.size());
    for(int i=0;i<count;++i)for(int j=i+1;j<count;++j)for(int op:ops){if(!tick()||done(best,stop))return;
      U norm=apply(op,b.bits[i],b.bits[j],b.full);if(!norm||std::find(b.bits.begin(),b.bits.end(),norm)!=b.bits.end())continue;
      Builder next=b;Sig s=next.gate(op,{i,false},{j,false});
      for(bool inv:{false,true}){Sig out=s;out.inv^=inv;if(((next.value(out)^f)&c)==0)consider(best,next.finish(out,"cofactor-suffix"),k,n,f,c);}
      if(depth>1)extend(best,n,f,c,k,stop,std::move(next),depth-1);
    }
  }
public:
  Search(const AigOptions& o):options_(o),cache_(load_cache(o.witness_cache)),limit_(o.constructive_attempts){}
  W run_recursive(int n, U f, U c, int k, int stop) {
    const auto total_limit = limit_;
    // Preserve a share for the established Davio, insertion and suffix
    // methods when the recursive phase cannot reach the target bound.
    limit_ -= limit_ / 4;
    const auto& alternatives = recursive(n, f, c, k, stop);
    limit_ = total_limit;
    W best = alternatives.empty() ? W{} : alternatives.front().witness;
    // Preserve the known witness upper bound, including when the attempt
    // budget interrupts a recursive subproblem.
    if (!done(best, stop))
      consider(best, lookup(n, f & c, c, k), k, n, f, c);
    if (!done(best, stop) && used_ < limit_)
      consider(best, run(n, f, c, k, stop), k, n, f, c);
    return best;
  }
  W run(int n,U f,U c,int k,int stop,int recursion=0){
    if(k<0||used_>=limit_)return {};
    f&=c;W best=lookup(n,f,c,k);if(done(best,stop)||n<2||!options_.constructive)return best;
    // When a known witness reaches the independently established lower bound,
    // the caller can certify minimum without SAT. Otherwise continue only
    // within a bounded heuristic budget.
    struct Cof {W w[2];U f[2]{},c[2]{};};std::vector<Cof> cofs(n);
    for(int x=0;x<n;++x){for(int a=0;a<2;++a){auto& z=cofs[x];restrict_one(n,f,c,x,a,z.f[a],z.c[a]);z.w[a]=lookup(n-1,z.f[a],z.c[a],k);}}
    // Cheap direct Shannon construction, with semantic sharing. Canalizing
    // targets need only one additional gate when the other branch is constant.
    for(int x=0;x<n&&!done(best,stop);++x){auto& z=cofs[x];if(!z.w[0].found||!z.w[1].found)continue;if(!tick())break;
      Builder b(n);auto inputs=other_inputs(n,x);Sig lo=embed(b,z.w[0],inputs),hi=embed(b,z.w[1],inputs);Sig p{x,false};Sig l=b.gate(8,neg(p),lo),h=b.gate(8,p,hi);Sig out=b.gate(14,l,h);
      consider(best,b.finish(out,"cofactor-shannon"),k,n,f,c);
    }
    // Positive and negative Davio forms can share most of the two cofactors:
    // f = f0 XOR (x AND (f0 XOR f1)), or
    // f = f1 XOR (!x AND (f0 XOR f1)). These are witness constructions only;
    // each result is simulated against the exact cared truth-table rows.
    for(int x=0;x<n&&!done(best,stop);++x){auto& z=cofs[x];if(!z.w[0].found||!z.w[1].found)continue;if(!tick())break;
      Builder b(n);auto inputs=other_inputs(n,x);Sig lo=embed(b,z.w[0],inputs),hi=embed(b,z.w[1],inputs);Sig delta=xor_by_aig(b,lo,hi);Sig p{x,false};
      Sig positive=xor_by_aig(b,lo,b.gate(8,p,delta));
      consider(best,b.finish(positive,"cofactor-davio-positive"),k,n,f,c);
      Sig negative=xor_by_aig(b,hi,b.gate(8,neg(p),delta));
      consider(best,b.finish(negative,"cofactor-davio-negative"),k,n,f,c);
    }
    // One-gate functional decomposition: collapse a primary pair to a signal
    // exactly when the induced residual partial function is consistent.
    for(int i=0;i<n&&!done(best,stop);++i)for(int j=i+1;j<n&&!done(best,stop);++j)for(int op:ops){if(!tick()||done(best,stop))break;
      U rf=0,rc=0;bool consistent=true;for(int r=0;r<(1<<n);++r)if((c>>r)&1){int t=(op>>(((r>>i)&1)+2*((r>>j)&1)))&1;int p=1;for(int q=0;q<n;++q)if(q!=i&&q!=j)t|=((r>>q)&1)<<p++;U bit=U(1)<<t;if((rc&bit)&&bool(rf&bit)!=bool((f>>r)&1)){consistent=false;break;}rc|=bit;if((f>>r)&1)rf|=bit;}
      if(!consistent)continue;
      W w=lookup(n-1,rf,rc,k-1);
      if(!w.found&&recursion<1&&n>4)w=run(n-1,rf,rc,k-1,stop-1,recursion+1);
      if(!w.found)continue;
      Builder b(n);std::vector<Sig> inputs{b.gate(op,{i,false},{j,false})};for(int q=0;q<n;++q)if(q!=i&&q!=j)inputs.push_back({q,false});Sig out=embed(b,w,inputs);consider(best,b.finish(out,"pair-decomposition"),k,n,f,c);
    }
    for(int x=0;x<n&&!done(best,stop);++x)for(int a=0;a<2;++a)insert_one(best,n,f,c,k,stop,x,a,cofs[x].w[a]);
    // Only try expensive suffixes after cheap candidates, shallow depth first.
    for(int depth=1;depth<=options_.constructive_extra_gates&&!done(best,stop)&&used_<limit_;++depth)for(int x=0;x<n&&!done(best,stop)&&used_<limit_;++x)for(int a=0;a<2;++a){auto& w=cofs[x].w[a];if(!w.found||int(w.gates.size())+depth>k)continue;Builder b(n);embed(b,w,other_inputs(n,x));extend(best,n,f,c,k,stop,std::move(b),depth);}
    return best;
  }
  std::uint64_t used()const{return used_;}
};
} // namespace
ConstructiveResult construct_aig(int n,const Bytes& t,const Bytes& c,int k,int stop,const AigOptions& options){
  if(n<0||n>6||(!options.constructive&&options.witness_cache.empty()))return {};
  if(t.size()!=(std::size_t(1)<<n)||c.size()!=t.size())
    throw std::invalid_argument("constructive truth/care size mismatch");
  if(std::any_of(t.begin(),t.end(),[](auto v){return v>1;})||
     std::any_of(c.begin(),c.end(),[](auto v){return v>1;}))
    throw std::invalid_argument("constructive tables must be Boolean");
  if(options.constructive_extra_gates<0||options.constructive_extra_gates>3||!options.constructive_attempts)
    throw std::invalid_argument("invalid constructive search limits");
  Search search(options);
  const U truth = pack(t), care = pack(c);
  W w = options.recursive_constructive ? search.run_recursive(n, truth, care, k, stop) :
                                        search.run(n, truth, care, k, stop);
  w.attempts=search.used();
  return w;
}
void append_witness_cache(const std::string& path,int n,const Bytes& t,const Bytes& c,const AigMinimumResult& result){
  if(path.empty()||n<0||n>6||result.status!=AigStatus::Sat)return;
  if(t.size()!=(std::size_t(1)<<n)||c.size()!=t.size()||
     std::any_of(t.begin(),t.end(),[](auto v){return v>1;})||
     std::any_of(c.begin(),c.end(),[](auto v){return v>1;}))
    throw std::invalid_argument("invalid witness cache truth/care tables");
  if(pack(c)!=mask(n))return;
  W w;w.found=true;w.gates=result.gates;w.output_node=result.output_node;w.output_inverted=result.output_inverted;w.output_is_constant=result.output_is_constant;w.constant_value=result.constant_value;
  U f=pack(t);if(!valid_witness(n,f,mask(n),w))throw std::logic_error("refusing invalid cache witness");
  auto cache=load_cache(path);auto it=cache.find({n,f^(f&1?mask(n):0),mask(n)});if(it!=cache.end()&&it->second.gates.size()<=w.gates.size())return;
  std::ostringstream line;line<<"SW1 "<<n<<' '<<std::hex<<f<<std::dec<<' '<<w.gates.size()<<' '<<(w.output_is_constant?-1:w.output_node)<<' '<<(w.output_is_constant?w.constant_value:int(w.output_inverted));for(const auto& g:w.gates)line<<' '<<g.truth_table<<' '<<g.fanin0<<' '<<g.fanin1;line<<'\n';
  std::ofstream out(path,std::ios::app);if(!out||!(out<<line.str()))throw std::runtime_error("cannot write witness cache: "+path);
}
} // namespace synsat
