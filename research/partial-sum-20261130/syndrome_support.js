/* Exact syndrome-constrained support and linear vs nonlinear prefix lower bound. */
function syndromeResearch(){
"use strict";
const assert=(a,m)=>{if(!a)throw Error(m)};
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const parity=x=>pop(x)&1;
let seed=0x491cfbaa;const rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
function checks(n,H,b){
 const piv=new Map();
 for(let i=0;i<H.length;i++){
  let h=H[i],v=b[i];assert(h>=0&&h<2**n&&(v===0||v===1),"check range");
  while(h){const j=31-Math.clz32(h);if(piv.has(j)){const [p,q]=piv.get(j);h^=p;v^=q}else{piv.set(j,[h,v]);break}}
  if(!h&&v)return null;
 }
 return [...piv.values()];
}
function maxSupport(c,H,b){
 const n=c.length,R=checks(n,H,b);if(R===null)return null;
 const r=R.length,M=2**r,columns=c.map((_,j)=>R.reduce((a,[h],i)=>a|((h>>j&1)<<i),0));
 let goal=R.reduce((a,[,v],i)=>a|(v<<i),0),ideal=0;
 for(let j=0;j<n;j++){ideal+=Math.abs(c[j]);if(c[j]<0)goal^=columns[j]}
 let dp=Array(M).fill(Infinity);dp[0]=0;
 for(let j=0;j<n;j++){const v=columns[j],w=2*Math.abs(c[j]);dp=dp.map((a,t)=>Math.min(a,dp[t^v]+w))}
 return dp[goal]===Infinity?null:ideal-dp[goal];
}
function support(c,H,b){const h=maxSupport(c,H,b);return h===null?null:[-maxSupport(c.map(x=>-x),H,b),h]}
function brute(c,H,b){let l=Infinity,h=-Infinity;for(let s=0;s<2**c.length;s++)if(H.every((v,i)=>parity(v&s)===b[i])){let z=c.reduce((a,v,i)=>a+(s>>i&1?-v:v),0);l=Math.min(l,z);h=Math.max(h,z)}return l===Infinity?null:[l,h]}
let random=0,infeasible=0,dependent=0;
for(let t=0;t<420;t++){
 const n=3+rng(10),r=rng(n+3),H=Array.from({length:r},()=>rng(2**n)),x=rng(2**n),b=H.map(h=>parity(h&x)),c=Array.from({length:n},()=>rng(43)-21);
 if(t%5===0&&r){H.push(H[0]);b.push(b[0]^1)}
 const got=support(c,H,b),ref=brute(c,H,b);assert(JSON.stringify(got)===JSON.stringify(ref),"syndrome");
 random++;if(got===null)infeasible++;else if(checks(n,H,b).length<H.length)dependent++;
}
// IQ2 native sign IDs: parity extension, including signed-byte PSIGN -128.
// Synthetic magnitudes only, no assumption of learned weights.
const ext=s=>s|(parity(s)<<7);
const native=(q,g,s)=>q.reduce((z,v,j)=>z+g[j]*(v===-128?v:((s>>j&1)?-v:v)),0);
let iqCases=0,refinements=0,strict=0,constant=0,bruteWorlds=0;
for(let t=0;t<80;t++){
 const q=Array.from({length:2},()=>Array.from({length:8},()=>rng(256)-128)),g=q.map(()=>Array.from({length:8},()=>[8,25,43][rng(3)])),alpha=[rng(7)-3,rng(7)-3],s0=rng(128),s1=rng(128),x=ext(s0)|(ext(s1)<<8);
 if(t%8===0){q[1]=q[0].slice();g[1]=g[0].slice();alpha[0]=1;alpha[1]=-1}
 q[0][0]=-128;
 let C=0,c=[];for(let a=0;a<2;a++)for(let j=0;j<8;j++){const z=alpha[a]*g[a][j]*q[a][j];if(q[a][j]===-128){C+=z;c.push(0)}else c.push(z)}
 const H=[255,65280],b=[0,0],R=[];
 for(let j=0;j<7;j++){const h=(1<<j)|(1<<(j+8));R.push(h)}
 const steps=[0,1,3,7];let prev=null;
 for(const k of steps){
  const A=H.concat(R.slice(0,k)),B=b.concat(R.slice(0,k).map(h=>parity(h&x))),s=support(c,A,B);assert(s,"feasible IQ2");
  const got=[s[0]+C,s[1]+C];let l=Infinity,h=-Infinity;
  for(let u=0;u<128;u++)for(let v=0;v<128;v++){
   const w=ext(u)|(ext(v)<<8);if(!A.every((p,i)=>parity(p&w)===B[i]))continue;
   const z=alpha[0]*native(q[0],g[0],ext(u))+alpha[1]*native(q[1],g[1],ext(v));l=Math.min(l,z);h=Math.max(h,z);bruteWorlds++;
  }
  assert(got[0]===l&&got[1]===h,"IQ2 exact support");if(prev){assert(prev[0]<=l&&h<=prev[1],"monotone");strict+=+(prev[0]<l||h<prev[1]);refinements++}
  prev=got;if(l===h)constant++;
 }
 iqCases++;
}
// A rank-complete parity code preserves the original 14 bits exactly.
function rank(H,n){return checks(n,H,H.map(()=>0)).length}
function complete(H,n){const A=[];for(const h of H.concat(Array.from({length:n},(_,i)=>1<<i)))if(rank(A.concat(h),n)>A.length)A.push(h);assert(A.length===n,"complete");return A}
function encode(A,x){return A.reduce((s,h,i)=>s|(parity(h&x)<<i),0)}
const n=14,H=Array.from({length:7},(_,i)=>(1<<i)|(1<<(7+i))),A=complete(H,n),inverse=Array(2**n).fill(-1);
for(let x=0;x<2**n;x++){const y=encode(A,x);assert(inverse[y]===-1,"injective");inverse[y]=x}
let roundtrips=0;for(let x=0;x<2**n;x++){assert(inverse[encode(A,x)]===x,"inverse");roundtrips++}
function v2(n){let r=0;while(n%2===0){r++;n/=2}return r}
function prefixCosts(F,n){
 const C=new Map();for(const f of F)C.set(f,(C.get(f)||0)+1);
 const dAny=n-Math.min(...[...C.values()].map(v2)),stab=[];
 for(let h=0;h<2**n;h++)if(F.every((v,x)=>v===F[x^h]))stab.push(h);
 assert((stab.length&(stab.length-1))===0,"stabilizer subgroup");
 return {arbitrary:dAny,linear:n-Math.log2(stab.length),stabilizer:stab};
}
// independently enumerate all subspaces for n<=3 via spans of all subsets of vectors
function spans(n){const N=2**n,M=new Map();for(let t=0;t<2**(N-1);t++){let s=[0];for(let j=1;j<N;j++)if(t>>(j-1)&1&&!s.includes(j))s=s.concat(s.map(v=>v^j));s.sort((a,b)=>a-b);M.set(s.join(","),s)}return [...M.values()]}
let predicates=0,linearGap=0,arbitraryLower=0;
for(let n=1;n<=3;n++){
 const N=2**n,S=spans(n);
 for(let m=0;m<2**N;m++){
  const F=Array.from({length:N},(_,i)=>m>>i&1),c=prefixCosts(F,n);
  const a=Math.min(...S.filter(s=>s.every(h=>F.every((v,x)=>F[x^h]===v))).map(s=>n-Math.log2(s.length)));
  const d=Array.from({length:n+1},(_,i)=>i).find(d=>{const b=2**(n-d),k=pop(m);return k%b===0&&(N-k)%b===0});
  assert(c.linear===a&&c.arbitrary===d&&c.arbitrary<=c.linear,"prefix minima");
  predicates++;linearGap+=+(c.arbitrary<c.linear);
 }
}
const K=[0,1,3,7,15,31,63,127],aff=[0,1,2,3,4,5,6,7];
const relCosts=k=>prefixCosts(Array.from({length:128},(_,x)=>+k.includes(x)),7);
const irr=relCosts(K),regular=relCosts(aff);assert(irr.arbitrary===4&&irr.linear===7&&regular.arbitrary===4&&regular.linear===4,"K8 prefix separation");
const equality=prefixCosts(Array.from({length:128},(_,i)=>+(i===0)),7);assert(equality.arbitrary===7&&equality.linear===7,"equality");
return {scope:"exact integer supports and finite binary prefix code; synthetic IQ2 sign/magnitude controls, not native DLL or learned distribution",random,infeasible,dependent,iqCases,refinements,strict,constant,bruteWorlds,roundtrips,predicates,linearGap,irregularK:{K,...irr},affineK:{K:aff,...regular},equality};
}
console.log(JSON.stringify(syndromeResearch(),null,2));
