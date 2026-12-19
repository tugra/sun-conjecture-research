// Exact ingredients for composite cofactor kernel; not an actual collision search.
function check(ok,msg){if(!ok)throw Error(msg);}

function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}

function mu(n){let s=1;for(let p=2;p*p<=n;p++)if(n%p===0){n/=p;s=-s;if(n%p===0)return 0;}return n>1?-s:s;}

function divs(n){return Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);}

function phi(n,q){
 const vals=new Map();
 for(const d of divs(n)){
  let v=q**BigInt(d)-1n;
  for(const j of divs(d))if(j<d){const w=vals.get(j);check(v%w===0n,"exact quotient");v/=w;}
  vals.set(d,v);
 }
 return vals.get(n);
}

function nullVector(rows,n){
 const M=rows.map(r=>r.map(BigInt));let rank=0;const piv=[];
 for(let col=0;col<n&&rank<M.length;col++){
  let p=rank;while(p<M.length&&!M[p][col])p++;
  if(p===M.length)continue;
  [M[p],M[rank]]=[M[rank],M[p]];
  for(let i=0;i<M.length;i++)if(i!==rank&&M[i][col]){
   const a=M[rank][col],b=M[i][col];M[i]=M[i].map((v,j)=>a*v-b*M[rank][j]);
   const g=M[i].reduce(gcd,0n);if(g>1n)M[i]=M[i].map(v=>v/g);
  }
  piv.push(col);rank++;
 }
 const free=Array.from({length:n},(_,i)=>i).find(i=>!piv.includes(i));check(free!==undefined,"kernel");
 let den=1n;for(let i=0;i<rank;i++){const d=M[i][piv[i]];den=den/gcd(den,d)*d;}
 const x=Array(n).fill(0n);x[free]=den;
 for(let i=0;i<rank;i++)x[piv[i]]=-M[i][free]*den/M[i][piv[i]];
 check(x.some(v=>v!==0n),"nonzero");
 check(rows.every(r=>r.reduce((s,v,i)=>s+BigInt(v)*x[i],0n)===0n),"kernel exact");
 return x;
}

function run(){
 const ds=[1,2,4],primes=[3,5,7,11,13,17,19,23];
 let quotientChecks=0,kernelChecks=0,orderChecks=0,nonprimitiveControls=0;
 for(const h of primes)for(const k of primes.filter(k=>k>=h)){
  const m=h*k;
  for(const d of ds){
   const sub=divs(d);
   const A=sub.reduce((v,j)=>v*phi(j*k,2n),1n);
   const B=sub.reduce((v,j)=>v*phi(j*m,2n),1n);
   check(A*(2n**BigInt(d)-1n)===2n**BigInt(d*k)-1n,"first block");
   const den=2n**BigInt(d*(h===k?1:h))-1n;
   check(A*B*den===2n**BigInt(d*m)-1n,"merged block");
   quotientChecks+=2;
   // Illustrate nonprimitive largest-index-prime issue, not a high-high classification test.
   if(phi(d*m,2n)%BigInt(k)===0n)nonprimitiveControls++;
  }
  check(new Set(ds.flatMap(d=>[d*k,d*m])).size===6,"six orders");
  check(ds.flatMap(d=>[d*k,d*m]).every(j=>(4*m)%j===0&&512n*BigInt(j)**3n>=BigInt(4*m)),"qualifying");
  orderChecks++;
 }
 const constraints=ds.map(d=>Array.from({length:14},(_,i)=>{
  if(i>=4&&i<7){const j=ds[i-4];return j%d===0?mu(j/d):0;}
  if(i>=7&&i<10){const j=ds[i-7];return j%d===0?-mu(j/d):0;}
  return 0;
 }));
 for(let seed=1;seed<=180;seed++){
  let state=BigInt(seed);const rand=()=>{state=(1103515245n*state+12345n)%2147483648n;return Number(state%31n);};
  const rows=Array.from({length:10},()=>Array.from({length:14},rand)).concat(constraints);
  const x=nullVector(rows,14);
  const transform=(start)=>ds.map(d=>ds.reduce((a,j,i)=>a+(j%d===0?BigInt(mu(j/d))*x[start+i]:0n),0n));
  const a=transform(4),b=transform(7);
  check(a.every((v,i)=>v===b[i]),"three equal transformed weights");
  check([...x.slice(0,4),...a,...x.slice(10)].some(v=>v!==0n),"merged vector nonzero");
  kernelChecks++;
 }
 return {quotientChecks,kernelChecks,orderChecks,nonprimitiveControls};
}
console.log(JSON.stringify(run(),null,2));
