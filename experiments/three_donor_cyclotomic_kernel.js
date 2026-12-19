// Exact structural controls for the 12-column, 11-constraint kernel proof.
function check(ok,msg){if(!ok)throw Error(msg);}

function divisors(n){return Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);}

function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}

function mu(n){let s=1;for(let p=2;p*p<=n;p++)if(n%p===0){n/=p;s=-s;if(n%p===0)return 0;}if(n>1)s=-s;return s;}

function transform(f,a){const ds=divisors(f);return ds.map(k=>ds.reduce((s,d,i)=>s+(d%k===0?BigInt(mu(d/k))*a[i]:0n),0n));}

function inverse(f,c){const ds=divisors(f);return ds.map(d=>ds.reduce((s,k,i)=>s+(k%d===0?c[i]:0n),0n));}

function nullVector(rows,n){
 const M=rows.map(r=>r.map(BigInt));let rank=0;const piv=[];
 for(let col=0;col<n&&rank<M.length;col++){
  let p=rank;while(p<M.length&&!M[p][col])p++;
  if(p===M.length)continue;
  [M[p],M[rank]]=[M[rank],M[p]];
  for(let i=0;i<M.length;i++)if(i!==rank&&M[i][col]){
   const a=M[rank][col],b=M[i][col];
   M[i]=M[i].map((v,j)=>a*v-b*M[rank][j]);
   const g=M[i].reduce(gcd,0n);if(g>1n)M[i]=M[i].map(v=>v/g);
  }
  piv.push(col);rank++;
 }
 const free=Array.from({length:n},(_,i)=>i).find(i=>!piv.includes(i));
 check(free!==undefined,"nonzero kernel dimension");
 let den=1n;for(let i=0;i<rank;i++){const d=M[i][piv[i]];den=den/gcd(den,d)*d;}
 const x=Array(n).fill(0n);x[free]=den;
 for(let i=0;i<rank;i++)x[piv[i]]=-M[i][free]*den/M[i][piv[i]];
 check(x.some(v=>v!==0n),"nonzero vector");
 check(rows.every(r=>r.reduce((s,v,i)=>s+BigInt(v)*x[i],0n)===0n),"kernel identity");
 return x;
}

function run(){
 const rs=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
 let rateChecks=0,transformChecks=0,kernelChecks=0,identityChecks=0;
 for(const r of rs){
  const fs=[2*r,8,8],groups=new Map();
  for(let i=0;i<3;i++)for(const d of divisors(fs[i])){
   if(i===0&&d===r)continue;
   const g=Number(gcd(BigInt(d),BigInt(fs[i]))),key=[d/g,fs[i]/g].join("/");
   if(!groups.has(key))groups.set(key,[]);
   groups.get(key).push(i);
  }
  for(const [k,v] of groups){if(k!=="1/1")check(v.length<=2&&new Set(v).size===v.length,"at most two distinct donors below 1");else check(v.length===3,"full rate group");rateChecks++;}
  const f=2*r;
  for(let seed=0;seed<24;seed++){
   const a=divisors(f).map((d,i)=>BigInt(((seed+2)*(i+3)+d)%13-6));
   check(inverse(f,transform(f,a)).every((v,i)=>v===a[i]),"Mobius inversion");transformChecks++;
  }
  const ds=divisors(f),half=ds.map(d=>d%r===0?mu(d/r):0).concat(Array(8).fill(0));
  for(let seed=1;seed<=20;seed++){
   // deterministic nonnegative abstract valuation fixtures, not actual prime supports
   let state=BigInt(seed+100*r);const rand=()=>{state=(1103515245n*state+12345n)%2147483648n;return Number(state%19n);};
   const rows=Array.from({length:10},()=>Array.from({length:12},rand));rows.push(half);
   const x=nullVector(rows,12);
   check(transform(f,x.slice(0,4))[ds.indexOf(r)]===0n,"extra half-rate coefficient zero");kernelChecks++;
  }
 }
 for(const f of [6,8,10,14,22])for(const q of [2n,3n,5n])for(const s of [11n,13n,17n]){
  if(f%Number(s)===0)continue;
  const ds=divisors(f),B=ds.map(d=>(q**(BigInt(d)*s)-1n)/(q**BigInt(d)-1n));
  // integer reconstruction of Phi_(d*s)(q) by division
  const P=[];
  for(let i=0;i<ds.length;i++){let v=B[i];for(let j=0;j<i;j++)if(ds[i]%ds[j]===0){check(v%P[j]===0n,"exact division");v/=P[j];}P.push(v);}
  for(let i=0;i<ds.length;i++){let prod=1n;for(let j=0;j<=i;j++)if(ds[i]%ds[j]===0)prod*=P[j];check(prod===B[i],"cyclotomic product");identityChecks++;}
 }
 return {primeCoreFixtures:rs.length,rateChecks,transformChecks,kernelChecks,identityChecks};
}
console.log(JSON.stringify(run(),null,2));
