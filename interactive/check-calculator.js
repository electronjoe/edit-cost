const fs=require('fs'),assert=require("assert"),vm=require('vm')
const source=fs.readFileSync(require('path').join(__dirname, 'Decision-Lab.html'),'utf8').split('<script>')[1].split('</script>')[0]
new vm.Script(source)
const solve=vm.runInNewContext(source.slice(0,source.indexOf('makeControls();'))+'solve')
const fixed={q:[16,16,16,16],fix:[false,false,false,false],modes:['sum','sum','max'],fee:1,sources:[{enabled:true,price:7,facts:3},{enabled:true,price:7,facts:12},{enabled:true,price:18,facts:6}]}
assert.equal(solve(fixed).best.total,15);assert.equal(solve(fixed).greedy.total,31);assert.equal(solve(fixed,true).best.total,3)
assert.equal(solve({...fixed,sources:[]}).best.total,31)
assert.equal(solve({...fixed,q:[1,1,1,1]}).best.total,1)
assert.equal(solve({...fixed,sources:[{enabled:true,price:0,facts:15}]}).best.total,1)
assert.equal(solve({...fixed,sources:[{enabled:true,price:2,facts:7},{enabled:true,price:2,facts:14}]}).best.total,5)
let seed = 739053, random=n=>(seed=(seed*48271)%2147483647)%n
function oracle(c) {
 const targs=c.q.reduce((a,n)=>a.flatMap(row=>Array.from({length:n},(_,x)=>[...row,x])),[[]])
 const memo=new Map()
 function report(x,y){
  const m=x.map((xi,i)=>xi===y[i]?'':String(i)+(c.fix[i]?'='+xi:'')+',')
  const join=(a,b,j)=>c.modes[j]==='sum'?(a||b):a+b
  return join(join(m[0],m[1],0),join(m[2],m[3],1),2)
 }
 function recurse(w){
   if(w.length===1)return c.fee
   let key=w.join('|')
   if(memo.has(key))return memo.get(key)
   let opt=Infinity
   function action(cost,obs){
     if(cost>=opt)return
     const parts=new Map()
     for(const x of w){
       let s=obs(x);if(s==='')continue
       if(!parts.has(s))parts.set(s,[])
       parts.get(s).push(x)
     }
     if([...parts.values()].some(sub=>sub.length===w.length))return
     let v=0
     for(const sub of parts.values()){v=Math.max(v,recurse(sub));if(cost+v>=opt)return}
     opt=cost+v
   }
   for(const a of c.sources)if(a.enabled)action(a.price,x=>'read'+x.filter((_,i)=>a.facts&(1<<i)).join(''))
   for(const y of targs)action(c.fee,x=>report(x,y))
   memo.set(key,opt)
   return opt
 }
 return recurse(targs)
}
for(let i=0;i<112;i++){
 const c={q:[2,2,2,i%5===0?3:2],fix:Array.from({length:4},()=>!!random(2)),modes:[1,2,4].map(mask=>i&mask?'sum':'max'),fee:1+random(4),sources:Array.from({length:3},()=>({enabled:!!random(5),price:random(8),facts:random(16)}))}
 assert.equal(solve(c).best.total,oracle(c),JSON.stringify(c))
}
console.log('All 112 independent minimax and 7 fixed cases pass')
