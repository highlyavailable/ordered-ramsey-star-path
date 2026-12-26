// From the definition: vertices 1..N; colouring = for each z at most one red neighbour to the right (no red S_3 centred at smallest vertex).
// For every such colouring find the largest b with a blue ordered copy of P_b^alt / its mirror: choose a vertex subset, sort it, walk 1,b,2,b-1,...
#include <stdio.h>
#include <string.h>
#include <math.h>
int N; int red[12][12]; int w[2]; long cnt;
int okset(int*v,int b,int mir){ int prev=-1; for(int m=0;m<b;m++){ int i=(m%2==0)?m/2:b-1-m/2; if(mir)i=b-1-i; int x=v[i]; if(prev>=0&&red[prev][x])return 0; prev=x;} return 1; }
void eval(){ cnt++; for(int mir=0;mir<2;mir++){ int best=0; for(int s=1;s<(1<<N);s++){ int b=__builtin_popcount(s); if(b<=best)continue; int v[12],k=0; for(int i=0;i<N;i++)if(s>>i&1)v[k++]=i; if(okset(v,b,mir))best=b;} if(best<w[mir])w[mir]=best; } }
void rec(int z){ if(z==N){eval();return;} rec(z+1); for(int x=z+1;x<N;x++){red[z][x]=red[x][z]=1; rec(z+1); red[z][x]=red[x][z]=0;} }
int main(){ for(N=2;N<=9;N++){ w[0]=w[1]=99;cnt=0;memset(red,0,sizeof red);rec(0); int a=N-(int)floor(sqrt(N)+1e-9), r=N-(int)floor(sqrt(N-1)+1e-9); printf("N=%d colourings %ld: guaranteed alt %d (formula %d), reversed %d (formula %d) %s\n",N,cnt,w[0],a,w[1],r,(w[0]==a&&w[1]==r)?"OK":"MISMATCH"); fflush(stdout);} }
