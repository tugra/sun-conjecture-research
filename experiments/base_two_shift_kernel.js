// Exact ingredient controls for prime-cofactor shift branch; not a collision search.
function check(ok,msg){if(!ok)throw Error(msg);}

function divs(n){return Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);}

function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}

function run(){
 const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
 let rateChecks=0,coeffChecks=0,shiftChecks=0,signChecks=0;
 for(const r of primes){
  const cores=[2*r,4,8],groups=new Map();
  for(let i=0;i<3;i++)for(const d of divs(cores[i])){
   const g=gcd(d,cores[i]),key=[d/g,cores[i]/g].join("/");
   if(!groups.has(key))groups.set(key,[]);
   groups.get(key).push(i);
  }
  for(const [k,v] of groups){
   if(k!=="1/1"&&k!=="1/2")check(v.length<=2&&(!v.includes(0)||!v.includes(1)),"distinct bases below half");
   else check(v.join()==="0,1,2","three half/full terms");
   rateChecks++;
  }
 }
 // Compare coefficients with denominators cleared: first 2*cL+cU;
 // second 8*(cL/2+cU/8+cF+cG/4)=4*cL+cU+8*cF+2*cG.
 for(let a=-8;a<=8;a++)for(let b=-16;b<=16;b++){
  if(2*a+b!==0)continue;
  for(let c=-5;c<=5;c++)for(let d=-5;d<=5;d++){
   check(4*a+b+8*c+2*d===2*(a+4*c+d),"second coefficient after cancellation");coeffChecks++;
  }
 }
 for(let L=2n;L<=120n;L+=2n){
  const U=L+2n,lower=2n**(L/2n),upper=2n**(U/2n);
  check(upper===2n*lower&&2n**U===4n*2n**L,"exact base2 shifts");shiftChecks++;
 }
 // The fixed-support count forces composite upper m to have exactly two prime factors:
 // m with >=3 factors produces 3 distinct qualifying divisors and their doubles in minus.
 for(const f of [3,5,7,11,13,17])for(const g of [19,23,29,31])for(const h of [37,41,43]){
   const m=BigInt(f*g*h),e=4n*m,orders=[m,m/BigInt(f),m/BigInt(f*g)];
   const all=[...orders,...orders.map(x=>2n*x)];
   check(new Set(all.map(String)).size===6&&all.every(d=>(e/2n)%d===0n&&512n*d**3n>=e),"six qualifying minus orders");signChecks++;
 }
 return {rateChecks,coeffChecks,shiftChecks,compositeDivisorChecks:signChecks};
}
console.log(JSON.stringify(run(),null,2));
