// explicit colouring chi_k: x in block i (offset j, 0<=j<k-i) red to y=M+1+i-j-x 
// general N: M=N (ralt, k=isqrt(N-1)), M=N+1 (alt, k=isqrt(N)).  prints failures only.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#define S 460
int N,r[S],memo[S][S];
int F(int x,int y);
int G(int z,int y){int b=0;for(int w=z+1;w<y&&w<=N;w++)if(r[z]!=w){int t=1+F(z,w);if(t>b)b=t;}return b;}
int F(int x,int y){return memo[x][y];}
void fill(){for(int x=N;x>=0;x--)for(int y=x+1;y<=N+1;y++){int b=(x+1<y)?memo[x+1][y]:0;int z=x+1;if(z<y&&z<=N&&(y>N||r[z]!=y)){int t=1+G(z,y);if(t>b)b=t;}memo[x][y]=b;}}
int isq(int n){int s=0;while((s+1)*(s+1)<=n)s++;return s;}
int main(int c,char**a){int M=atoi(a[1]);int bad=0;for(int kind=0;kind<2;kind++)for(N=kind?1:2;N<=M;N++){
 int k=kind?isq(N-1):isq(N);memset(r,0,sizeof r);
 int M1=kind?N:N+1; // ralt: M1=N ; alt: colour [N+1], drop N+1, recolour {1,N}
 {int x=1;for(int i=0;i<k;i++)for(int j=0;j<k-i;j++,x++){int y=M1+1+i-j-x;if(!(x<y&&y<=M1)){printf("bad edge N=%d\n",N);return 1;}r[x]=y;}
  if(!kind){if(r[1]!=M1)return 2;r[1]=N; for(x=2;x<M1;x++)if(r[x]==M1)return 3;}}
 fill();int q=0;if(kind){for(int y=1;y<=N;y++){int t=1+F(0,y);if(t>q)q=t;}}else q=F(0,N+1);
 if(q!=N-k){bad++;printf("FAIL kind=%d N=%d longest=%d want %d\n",kind,N,q,N-k);}
 }printf("done N<=%d failures=%d\n",M,bad);}
