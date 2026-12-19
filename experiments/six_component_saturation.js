// Exact ingredient checks for six-component saturation; not a collision enumeration.
function gcd(a,b){while(b!==0n){[a,b]=[b,a%b];}return a;}

function assert(x,msg){if(!x)throw Error(msg);}

function divisors(n){const a=[];for(let i=1;i<=n;i++)if(n%i===0)a.push(i);return a;}

function phiValue(d,x){
  // Recursive cyclotomic identity, exact positive integer arithmetic.
  const vals=new Map();
  for(const k of divisors(d)){
    let a=x**BigInt(k)-1n;
    for(const j of divisors(k))if(j<k){const b=vals.get(j);assert(a%b===0n,"cyclotomic division");a/=b;}
    vals.set(k,a);
  }
  return vals.get(d);
}

function run(){
  const types=[[1,1],[2,1],[3,1],[4,1],[5,1],[1,2],[2,2],[1,3]];
  let incidence=0,quotients=0,components=0,coprime=0,composite=0,controls=0;
  const feasible=[];
  for(const [v,T] of types){
    let n=0;
    for(let a=2;a<=10;a++)for(let b=2;b<=10;b++)for(let c=2;c<=10;c++)for(let d=2;d<=10;d++){
      if(a+b+c+d>10||a<T||b<v*T)continue;
      incidence++;n++;
      if((v===2&&T===2)||(v===1&&T===3))assert(a===T&&b===v*T&&c===2&&d===2,"saturation");
    }
    feasible.push({v,T,assignments:n});
  }
  assert(feasible.find(x=>x.v===5&&x.T===1).assignments===0,"v5");
  for(const [v,a] of [[2,1],[1,2]])for(const r of [3,5,7]){
    const f=2**v*r**a, ds=divisors(f);
    assert(ds.length===6,"six divisors");
    assert(ds.filter(d=>(f/2)%d===0).length===v*(a+1),"minus");
    for(const p of [2n,3n,5n,7n,11n])for(const s of [11,13,17,19,23,29,31]){
      if(f%s===0||BigInt(s)<=p)continue;
      const P=p**BigInt(s);
      let product=1n;
      const vals=[];
      for(const d of ds){
        const denom=phiValue(d,p),numer=phiValue(d,P);
        assert(numer%denom===0n,"quotient integral");
        const value=numer/denom;
        assert(value>1n,"component positive");
        vals.push(value);product*=value;components++;
      }
      assert(product===(P**BigInt(f)-1n)/(p**BigInt(f)-1n),"product identity");
      quotients++;
      if((p**BigInt(f)-1n)%BigInt(s)!==0n){
        for(let i=0;i<vals.length;i++)for(let j=0;j<i;j++){assert(gcd(vals[i],vals[j])===1n,"component gcd");coprime++;}
      }
    }
    for(const h of [101,103,107,109,113])for(const k of [127,131,137]){
      const m=h*k,e=f*m;
      if(m<f*f||f%h===0||f%k===0)continue;
      const orders=new Set();
      for(const d of divisors(f/2))for(const n of [m,m/h]){
        const ord=d*n;
        assert((e/2)%ord===0,"minus order divides");
        assert(512n*BigInt(ord)**3n>=BigInt(e),"qualifying order");
        orders.add(ord);
      }
      assert(orders.size===2*v*(a+1),"extra distinct minus orders");
      composite++;
    }
  }
  // Combinatorial contradiction uses six pairwise distinct labels at each donor.
  // Positive controls: 12 distinct labels fit N=12, not N=10; overlapping labels are not excluded by counting alone.
  assert(new Set([...Array(12).keys()]).size===12,"12 distinct");controls++;
  assert(new Set([0,1,2,3,4,5,4,5,6,7,8,9]).size===10,"overlap control");controls++;
  return {feasible,incidence,quotients,components,coprime,composite,controls};
}
console.log(JSON.stringify(run(),null,2));
