// Exhaustively validate every complete truth table through four inputs using
// a separate scalar simulator (not the constructive builder).
#include "constructive.hpp"
#include "complexity_bounds.hpp"
#include "enumerated_bounds4.hpp"
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace synsat;
void require(bool ok,const char* what,int n,unsigned f){if(!ok)throw std::runtime_error(std::string(what)+" n="+std::to_string(n)+" tt="+std::to_string(f));}
int main(){
  AigOptions o;o.constructive=true;o.constructive_attempts=1;
  int all=0,exact=0;
  for(int n=0;n<=4;++n){int rows=1<<n;unsigned mask=(1u<<rows)-1;
    for(unsigned f=0;f<=mask;++f){std::vector<std::uint8_t> t(rows),c(rows,1);for(int r=0;r<rows;++r)t[r]=(f>>r)&1;
      auto w=construct_aig(n,t,c,15,15,o);require(w.found,"missing witness",n,f);require(w.attempts==0,"unexpected search",n,f);
      for(int r=0;r<rows;++r){std::vector<int> v;for(int i=0;i<n;++i)v.push_back((r>>i)&1);
        for(auto g:w.gates){require(g.fanin0>=0&&g.fanin0<g.fanin1&&g.fanin1<int(v.size()),"bad fanins",n,f);require(g.truth_table==2||g.truth_table==4||g.truth_table==8||g.truth_table==14,"bad operator",n,f);v.push_back((g.truth_table>>(v[g.fanin0]+2*v[g.fanin1]))&1);}
        int out=w.output_is_constant?w.constant_value:v.at(w.output_node)^static_cast<int>(w.output_inverted);require(out==t[r],"incorrect witness",n,f);
      }
      int size=int(w.gates.size()),lb=circuit_lower_bound(n,t,c);require(lb<=size,"bound exceeds witness",n,f);
      if(n<=3)require(lb==size,"small exact size mismatch",n,f);
      if(n==4){int e=detail::enumerated_bounds4[(f^(f&1?mask:0))>>1];if(e<=6)require(size==e,"enumerated size mismatch",n,f);}
      ++all;exact+=lb==size;
    }
  }
  std::cout<<"Exhaustive scalar witness validation: "<<all<<" truth tables; "<<exact<<" meet the independent mathematical lower bound.\n";
}
