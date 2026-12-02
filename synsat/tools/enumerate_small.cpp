// Independent exhaustive search of sets of available normalized signals.
// Compile: c++ -O3 -std=c++17 enumerate_small.cpp -o enumerate_small
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
struct Key { uint64_t lo=0,hi=0; bool operator==(const Key& b) const {return lo==b.lo&&hi==b.hi;} };
struct Hash {size_t operator()(const Key& k) const {return k.lo ^ (k.hi*0x9e3779b97f4a7c15ULL);}};
std::array<int,128> minima;
std::array<std::unordered_set<Key,Hash>,6> seen;
int signals[9]={0xAA,0xCC,0xF0};
void visit(int depth, Key key) {
  if(depth<5 && !seen[depth].insert(key).second) return;
  const int count=3+depth;
  bool used[128]={};
  for(int i=0;i<count;++i) used[signals[i]>>1]=true;
  for(int i=0;i<count;++i) for(int j=i+1;j<count;++j) {
    const int a=signals[i], b=signals[j];
    for(int f: {a&b,a&(~b&255),(~a&255)&b,a|b}) {
      int v=f>>1;
      if(used[v]||v==0) continue;
      used[v]=true;
      minima[v]=std::min(minima[v],depth+1);
      if(depth<5) {
        signals[count]=f;
        Key next=key;
        if(v<64) next.lo|=uint64_t(1)<<v; else next.hi|=uint64_t(1)<<(v-64);
        visit(depth+1,next);
      }
    }
  }
}
int main(){
  minima.fill(99); minima[0]=0;
  Key key;
  for(int i=0;i<3;++i){int v=signals[i]>>1; minima[v]=0; if(v<64)key.lo|=uint64_t(1)<<v;else key.hi|=uint64_t(1)<<(v-64);}
  visit(0,key);
  for(int i=0;i<128;++i){if(minima[i]==99) return 2; std::cout<<minima[i]<<(i==127?'\n':',');}
}
