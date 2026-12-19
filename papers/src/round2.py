"""Render the archived round 2 report in the current directory. See papers/README.md."""
import os
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from pathlib import Path
import math, csv,io
import matplotlib as mpl
from matplotlib.textpath import TextPath
from matplotlib.path import Path as MP
mpl.rcParams['mathtext.fontset']='stix'
data_root = Path(__file__).resolve().parents[2] / 'datasets'
root = Path(os.environ.get('EDIT_COST_FONTS', '/usr/share/fonts/truetype'))

for tag,file in [('S','artifacts/ibm-plex-sans/IBMPlexSans_400Regular.ttf'),('B','artifacts/ibm-plex-sans/IBMPlexSans_700Bold.ttf'),('I','artifacts/ibm-plex-sans/IBMPlexSans_400Regular_Italic.ttf'),('H','noto/NotoSerif-Bold.ttf'),('D','dejavu/DejaVuSans.ttf')]:
 candidate = root / file
 if not candidate.is_file():
  candidate = root / Path(file).name
 if not candidate.is_file():
  raise FileNotFoundError(f'Missing {candidate.name}. Set EDIT_COST_FONTS as described in papers/README.md')
 pm.registerFont(TTFont(tag,str(candidate)))
pm.registerFontFamily('S',normal='S',bold='B',italic='I',boldItalic='B')
c=canvas.Canvas('Edit-Cost-Research-II.pdf',pagesize=(612,792))
c.setAuthor('OpenAI • Research for Scott Moeller');c.setTitle('The cost of a feature II | What a correct edit must rule out')
nav='#102D42';ink='#1B3548';teal='#006961';sea='#097B71';copper='#AB441F';slate='#4D6676';aqua='#E5F4F0';line='#C4D6DC';lt='#F0F5F7';white='#FFFFFF'
L=45;W=522;R=567;page=0
def txt(x,y,t,font='S',size=11,col=ink,align='left'):
 c.setFillColor(HexColor(col)); c.setFont(font,size); {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,792-y,t)
def bar(x,y,w,h,co):
 c.setFillColor(HexColor(co));c.rect(x,792-y-h,w,h,fill=1,stroke=0)
def rule(x,y,u,v,co=line,w=.65):
 c.setStrokeColor(HexColor(co));c.setLineWidth(w);c.line(x,792-y,u,792-v)
def body(t,x,y,w,z=11.1,lh=15.05,color=ink,font='S',draw=True):
 st=ParagraphStyle('t',fontName=font,fontSize=z,leading=lh,textColor=HexColor(color),splitLongWords=False)
 p=Paragraph(t,st)
 _,h=p.wrap(w,800)
 if draw:p.drawOn(c,x,792-y-h)
 return h
def gap(q=6):
 global y
 y+=q
def p(s,z=11.1,g=8,co=ink,lh=None):
 gap(body(s,L,y,W,z,lh or z*1.355,co)+g)
def note(s):
 p(s,9.25,7,slate,12.3)
def h(t):
 gap(3);txt(L,y+12,t,'B',13.25,teal);gap(19)
def box(s,col=aqua,z=11.1):
 global y
 gap(3);hh=body(s,L+14,y+10,W-28,z,z*1.36,ink,draw=False)
 bar(L,y,W,hh+20,col);bar(L,y,3,hh+20,teal if col==aqua else copper)
 body(s,L+14,y+9,W-28,z,z*1.36,ink);gap(hh+31)
def tab(header,rows,ww,align=(),fs=10.25,step=23,em=(),emc=teal):
 global y
 if sum(ww)!=W:raise RuntimeError((sum(ww),header))
 gap(2)
 for j,row in enumerate([header]+rows):
  bar(L,y,W,step,nav if j==0 else (aqua if j in em else (white if j%2 else lt)))
  x=L
  for i,(w,t) in enumerate(zip(ww,row)):
   t=str(t);face='B' if j==0 or j in em else 'S'
   size=fs-.35 if j==0 else fs
   while pm.stringWidth(t,face,size)>w-16:size-=.1
   if size<fs-1.35:print('table font',page,t,round(size,1))
   if i in align:txt(x+w-8,y+step/2+size*.35,t,face,size,white if j==0 else emc if j in em else ink,'right')
   else:txt(x+8,y+step/2+size*.35,t,face,size,white if j==0 else emc if j in em else ink)
   x+=w
  gap(step)
 rule(L,y,R,y);gap(10)
def eq(s,sz=16,pad=5):
 path=TextPath((0,0),'$'+s+'$',size=sz,usetex=False)
 b=path.get_extents();scale=min(1,(W-15)/b.width)
 if scale<.85:print('small eq',page,s,scale)
 c.saveState();c.translate(306-scale*(b.x0+b.x1)/2,792-y-pad-b.y1*scale);c.scale(scale,scale)
 d=c.beginPath();c.setFillColor(HexColor(nav))
 for a,k in path.iter_segments(curves=True,simplify=False):
  if k==MP.MOVETO:d.moveTo(*a);u,v=a
  elif k==MP.LINETO:d.lineTo(*a);u,v=a
  elif k==MP.CURVE3:
   x1,y1,x2,y2=a;d.curveTo((u+2*x1)/3,(v+2*y1)/3,(x2+2*x1)/3,(y2+2*y1)/3,x2,y2);u,v=x2,y2
  elif k==MP.CURVE4:d.curveTo(*a);u,v=a[-2:]
  elif k==MP.CLOSEPOLY:d.close()
 c.drawPath(d,fill=1,stroke=0,fillMode=1);c.restoreState()
 gap(pad*2+scale*b.height+4)
def begin(sec,title,lead):
 global page,y
 if page:finish()
 page+=1; y=53
 c.bookmarkPage(str(page));c.addOutlineEntry(title,str(page))
 bar(L,24,16,3,teal);txt(L+23,29,'THE COST OF A FEATURE     /     II','B',8.8,nav)
 txt(R,29,sec.upper(),'B',8.8,teal,'right');rule(L,39,R,39)
 ts=22.3
 while pm.stringWidth(title,'H',ts)>W:ts-=.2
 txt(L,y+20,title,'H',ts,nav);gap(31)
 p(lead,12.4,12,slate,16.25)
def finish():
 print('page',page,'end',round(y))
 rule(L,747,R,747);txt(L,765,'RESEARCH NOTE      /      19 DEC 2026','B',8.1,slate);txt(R,765,'SCOTT MOELLER      /      %02d'%page,'B',8.1,teal,'right')
 c.showPage()
def data(fn):
 return list(csv.DictReader(open(data_root / 'chain' / (fn+'.csv'))))
def highlight(no,head,msg):
 global y
 txt(L,y+16,no,'H',16,teal)
 txt(L+40,y+13,head,'B',12,nav);gap(18)
 gap(body(msg,L+40,y,W-40,10.95,14.8)+11)
begin('Findings','What a correct edit must rule out','A one-line change can require a search across a repository, a proof about many configurations, or both. These costs scale differently. Separating them changes the prediction.')
p('Imagine enabling a faster implementation only if every supported configuration still works. The patch is always one bit. Adding modules may bury the relevant contract in search results, create new ways the implementation could fail, or do neither.')
box('<b>The sharper hypothesis.</b> Verification can grow exponentially when a failure can hide behind a combination of many choices and no cheaper observation rules it out. The number of files alone puts no positive lower bound on the extra work.')
highlight('01','Finding the right file can get harder on an unchanged task','We kept real requests and their target files fixed and added source from other projects to the search index. Quadrupling the index moved the median target from rank 6 to 21 for features. For repairs the median stayed at 4.  /  p. 2')
highlight('02','Preserving old behavior is a separate hurdle','Of 262 recorded attempts that passed the new feature checks, 123 missed at least one preservation check. Across projects, a size-only exponential fit predicted spending poorly. Patch dispersion helped in hindsight.  /  pp. 3–4')
highlight('03','The mean can be exponential even when the median is polynomial','In a model with independently unresolved boundaries, rare long stretches dominate average work. Graph shape matters too. At the same low probability, a hub can give exponential cost while a graph of degree three has at most linear expected cost.  /  pp. 5–11')
highlight('04','The cheapest test suites can all miss the same real change','For one Python library, every minimum suite missed the differences in two historical releases. At one extra check per run, a rotating schedule gives an optimal 69-run guarantee across the entire input corpus.  /  pp. 12–13')
h('Why the first implementation feels different')
p('The first developer of a file format may choose how to encode an absent value. A later developer must find out which old readers treat absence as zero and which treat it as unknown. A trustworthy schema can settle that question in one lookup. Without it, the same code change may require checking many readers.',10.55)
h('How to read the evidence')
p('Lean proves conditional statements about explicit interfaces. The chain calculation also uses a separate probability argument. The software measurements are experiments and observational analyses. None estimates hours per equivalent feature for humans or establishes a universal growth curve.',10.75)
note('Prepared for Scott Moeller. The accompanying lab includes the previous Lean project, 16 additional proof modules, measured observations, schedules and replication scripts. See pp. 14–15 for usage and sources.')
begin('01    /    Controlled retrieval','Same request, larger search index','What if we could grow the workspace without changing a single requirement? We did that for the search step, holding both the original source tree and the request fixed.')
p('For 63 FeatBench features and 426 SWE-bench Verified issues with a mapped single-file reference patch, we ranked source files by overlap with the request [1–3]. We then doubled and quadrupled the index with randomly sampled files from other projects. The target path stayed fixed. This experiment used a search engine only.')
txt(L,y+9,'CHANCE THAT THE REFERENCE FILE RANKS IN THE FIRST FIVE','B',9,nav);gap(20)
for label,values,color in [('Features',[46.03,24.65,17.86],teal),('Repairs',[60.80,57.83,57.49],copper)]:
 for i,v in enumerate(values):
  if i==0:txt(L,y+11,label,'B',10.8,nav)
  txt(L+99,y+11,['1×','2×','4×'][i],'B',10.3,slate,'right')
  bar(L+113,y,339,12,lt);bar(L+113,y,v*3.39,12,color)
  txt(L+121+v*3.39,y+10.2,f'{v:.1f}%','B',10.1,color);gap(18)
 gap(4)
note('The pale track is 100%. Each task has 32 seeded draws with nested file sets. Percentages weight tasks equally. The 1× condition is the original index. The two panels contain different tasks and projects.')
tab(['Panel','Median rank, 1× / 2× / 4×','Mean at 1×','Mean at 4×','Worse at 4×'],[['Feature','6   /   14   /   21','17.13','47.09','89.2%'],['Repair','4   /   4   /   4','14.28','26.14','41.8%']],[86,156,90,90,100],(2,3,4))
p('<b>Where the increase came from.</b> For features at 4×, 34.41 foreign files ranked ahead on average. Recomputing term weights moved 4.45 home files out of the way on net. The mean rank rose by 29.96. Mean rank worsened in all 14 represented feature projects. Excluding Conan, the median rose from 3 to 10.')
h('What this isolates')
p('Among the 35 feature tasks outside Conan, top-five recall fell from 62.9% to 29.2% at 4×. A project filter applied before scoring exactly restores the original ranking. Because code in another project might actually be relevant, a filter needs a fallback in a real workspace.')
p('We scored distinct shared identifier-like terms by squared log inverse document frequency, using Python source text and paths. We broke ties by project and path. The foreign pool uses one largest observed snapshot per project, 8,905 files total, excluding the task’s own project when sampling.',10.6)
note('Rank counts consecutive results inspected through the reference file under a fixed scanning policy. Other files may suffice. These are changes to this ranker, with no identifying claim about agent tokens or causal differences between task types. Data and method details are in study/scripts/workspaces.py.')
begin('02    /    Feature development','Getting the new behavior right is only part of the job','The released FeatBench data let us separate the new behavior from the requirement to preserve existing behavior. We analyzed the published outcomes of four Trae-agent configurations [1].')
def statbox(x,w,num,word,sub,col):
 bar(x,y,w,77,lt);bar(x,y,w,2.3,col)
 txt(x+10,y+29,num,'H',20,col);txt(x+10,y+48,word,'B',10.4,nav);txt(x+10,y+63,sub,'S',9.2,slate)
statbox(L,166,'624','Recorded attempts','156 requests × 4 models',nav)
statbox(L+178,166,'262','Passed feature checks','42.0% of attempts',teal)
statbox(L+356,166,'139','Passed both sets','22.3% of attempts',teal)
gap(90)
p('Among the 262 feature passes, <b>123 missed a preservation check</b> (46.9%). Using only test IDs shared by all configurations yields the same counts on the 155 tasks with complete stage data. Excluding error and retest flags leaves 121 of 260. Removing Conan, the largest project, gives 51 of 170 (30.0%).')
p('A missed check can reflect the harness, test selection or execution environment. Some failures recur across all four configurations. We cannot attribute 123 regressions to the generated code.')
h('Spending by the size of the reference change')
tab(['Files in patch','Tasks','Lines changed','Median tokens','New passed','Both passed'],[
['1','63','10','1,126,145','141 / 252','78 / 252'],['2','42','18.5','1,529,066','65 / 168','27 / 168'],['3 or more','51','36','1,934,756','56 / 204','34 / 204']],[90,49,96,102,91,94],(1,2,3,4,5),10.1)
note('Lines changed are median additions plus deletions in the human reference patch. Token medians use 249, 165 and 199 reported attempts respectively. The 11 missing counts all belong to unsuccessful attempts.')
p('We averaged log tokens across the four configurations for each of 147 complete tasks. Within each project, we adjusted for the request’s word count and changed lines. Doubling the reference file count corresponded to <b>21.0% more tokens</b> (project bootstrap interval +7.4% to +32.5%).')
box('<b>The result depends on what counts as the same change.</b> Adding the number of separate diff regions, or hunks, reduces the estimate to +8.6% (−6.7% to +25.2%). Hunks can capture both extra work and the effect of dispersion itself.')
note('Models use log₂ files and log₂(1 + count) controls. Intervals are exploratory 95% percentiles from 6,000 draws of 25 projects. Three of four model-specific file slopes were positive. Replacing missing tokens with each model’s 5th or 95th percentile gave about +20% before adjusting for hunks. The sample is the pinned release, which differs in size from the paper. Token accounting varies by model.')
begin('03    /    Predictive checks','Repository size lost to a simple baseline','A useful effort model should work on an unseen project. We held out one entire project at a time, fit on the rest, and repeated until every task had an out-of-project prediction.')
p('Each outcome is a task mean across configurations. Features use log reported tokens. Repairs use log(1 + model calls) across 11 mini-SWE-agent configurations. The comparison includes failed attempts. Lower root mean square error is better within each column.')
tab(['Information supplied to the predictor','Features, 147','Repairs, 500'],[
['Training mean only','0.662','0.354'],['Size only, exponential form','0.687','0.346'],['Size only, power form','0.667','0.355'],['Size only, square-root term in log cost','0.667','0.350'],['Request word count','0.651','0.342'],['Request, size and top search result’s graph context','0.635','0.351'],['Request, size and rare-term coverage','0.655','0.337'],['Hindsight · request, files, changed lines and hunks','0.569','0.311'],['Hindsight · preceding row plus size, ranks and graph','0.578','0.298']],[314,103,105],(1,2),10.25,21.6,(8,9))
note('Exponential and power forms regress log spending on module count or log(1 + module count). Both full-sample size-only slopes are negative in both panels. The fits allow either sign. Lines of code give the same sign. Each task has equal weight. Equal-project weighting changes some rankings, including the advantage of graph context for features.')
h('A test within narrow changes')
p('Of 277 Verified repairs with one mapped file and one hunk, the 95 whose reference file ranked first averaged 42.0 calls with 86.8% acceptance. The 106 ranked sixth or lower averaged 49.8 with 77.2% acceptance. Within a shared source snapshot, adjusting for request length and changed lines, doubling rank was associated with 3.3% more calls plus one (interval +0.6% to +8.0%).')
p('The count of transitive dependents gave little additional evidence in this group. Across Verified and a separate 300-task multilingual panel, multiple files predicted 9.1% and 13.2% more calls plus one, respectively, after volume and length controls. Further adjusting for hunks reduced those estimates to 1.9% and 7.6%, with both intervals spanning zero.')
box('<b>Interpretation.</b> The benchmark records spending until termination. Hard tasks may stop early. Project mix, budget limits, familiarity and test quality can reverse an association. These data cannot identify the cost of the same feature as one repository grows.',lt,10.65)
note('Sources [1–4]. We reconstructed 153 feature base trees and 80 shared project/version trees for Verified. See p. 15 for mapping details. The multilingual check uses patch metadata only.')
begin('04    /    General theorem','How much evidence is enough?','A developer can often choose among several correct implementations. An editor can stop once the available evidence justifies one acceptable choice across the remaining possibilities.')
p('Represent uncertainty by a nonempty finite list of possible worlds. A world specifies the repository, its contracts and what replies an editor will see. Each query has a fixed nonnegative integer price and a deterministic reply. Every world has a set of acceptable patches. The editor knows the model and chooses queries adaptively. Computation between queries is free.')
h('A certificate that accounts for search')
p('Take any hypothetical table of answers, even one no world can produce. Its certificate is a set of queries and a patch that works in every world agreeing on those entries. If none agrees, the requirement is vacuous. Let C be the largest minimum certificate price over these tables. Let D be the optimal worst-case query cost for a solvable problem with m worlds.')
eq(r'C\ \leq\ D\ \leq\ C\,\lfloor\log_2 m\rfloor')
p('<b>Lower bound.</b> Prune branches that no real world can reach, so impossible replies terminate within budget. Run the strategy against the hypothetical answers. All matching worlds reach the same output, so the queries paid for constitute a certificate.')
p('<b>Upper bound.</b> For each question pick a most frequent answer among the remaining worlds. Check a certificate for this hypothetical table. If it agrees, emit the certified patch. Otherwise the first different answer retains at most half the worlds. Repeat. One remaining world requires no further queries.')
box('<b>Why impossible tables matter.</b> If exactly one of m files has the needed flag, every real case has a one-read witness. Against the all-zero table at least m − 1 files must be eliminated to infer the index. Short explanations after the fact can hide a long search.')
h('When adaptive discovery pays')
p('Suppose exactly one of m API versions is active. A threshold query about the version costs a units. A version-specific probe costs b and signals failure only for the active version if it is unsafe. For the same enable bit, the exact optimum over adaptive strategies is')
eq(r'\min_{j\geq0,\ j\in\mathbb{Z}}\left(aj + b\lceil m/2^j\rceil\right).',15)
p('With 1,024 versions and unit prices, 11 queries suffice and are necessary. Any fixed list needs 1,024 local checks because version queries alone cannot distinguish safety at any version.',10.8)
note('Lean • Evidence.necessary, prune, log_bound and Routing.weighted_iff. The certificate bound follows the decision-table and extended teaching dimension literature [6–8]. The formalization and application here make no priority claim.')
begin('05    /    Verification','The width of a possible failure','Return to one known good response table. A probe can be a test, a contract read, a batch analysis or a proof check. Its price can differ from the prices of other probes.')
p('Each alternative is a system that requires rejecting the change. A probe covers an alternative when its response differs from the reference. Follow any correct adaptive strategy on the reference. Its probes must cover every alternative, since an uncovered one would give the same replies. Conversely, scan any cover and reject at the first difference.')
box('<b>Exact characterization.</b> Optimal worst-case cost is the minimum price of a cover. This applies to overlapping checks and restricted inputs. It requires a known reference response for each probe. Version discovery on p. 5 shows why that condition matters.')
h('A graph model of dispersed obligations')
p('Let K binary choices form vertices. Each allowed interaction S is a subset of vertices. Every failure must be forced by a pattern on some S, regardless of choices outside S. Allow each such isolated failure as a possible world. Every full configuration is legal and a test returns one bit. Write W for the largest interaction size in a nonempty family.')
p('<b>Disjoint blocks.</b> The exact clean test cost is 2<super>W</super>. Any unseen setting of the largest block can hide a failure. Simultaneously cycle the settings of every block to achieve that lower bound. All K choices can matter even when W is two.')
p('<b>Overlapping interactions.</b> Write M for the number of required local patterns. A uniformly chosen configuration hits any specified pattern with probability at least 2<super>−W</super>. After t independent tests, the probability of any omission is at most M exp(−t / 2<super>W</super>). Hence a covering suite of the following size exists.')
eq(r'M=\sum_S 2^{|S|},\qquad 2^W\ \leq\ T^*\ \leq\ \lfloor 2^W\ln M\rfloor+1.')
p('With distinct subsets, M is at most 3<super>K</super>. If K grows at most linearly with repository size N, polynomial test cost is equivalent to W = O(log N). Cost is 2<super>Θ(N)</super> exactly when W = Θ(N). Intermediate growth remains possible. These implications depend on the stated family of faults and the available probes.')
h('An exact example with overlapping pairs')
p('For pairwise interactions, 32 fully connected flags need exactly eight tests, closing the previous 7–8 gap. The same answer holds for any interaction graph with chromatic number 19 through 35. A bipartite graph with an edge needs only four. Chromatic number is the fewest colors that keep adjacent flags distinct.',10.7)
note('Lean • Obligations.exact_iff, Blocks.widest, PairSharp.exact_thirty_two and SparsePairs.sharp_eight. The general overlap bound is the mathematical argument above. Related covering arrays and test reduction [9–10].')
begin('06    /    Stochastic growth','An exponential mean and a polynomial median','A chain gives a concrete way for a growing codebase to accumulate obligations. Its behavior depends on the lengths of uninterrupted stretches of uncertainty.')
p('Give each of N modules one binary choice. At each boundary, either a sound contract prevents a failure spanning it or the boundary remains open. Open stretches form the disjoint blocks on p. 6. Their locations are known before testing. Each of the N − 1 edges is independently open with probability p, where 0 &lt; p &lt; 1.')
def chain():
 global y
 gap(6)
 for j in range(12):
  x=L+9+j*42
  if j<11:rule(x+21,y+12,x+42,y+12,teal if j not in [2,7,9] else line,2.1)
  if j in [2,7,9]:bar(x+31,y-3,3,30,copper)
  bar(x,y,23,24,teal if 3<=j<=7 else nav)
  txt(x+11.5,y+15.5,str(j+1),'B',10,white,'center')
 txt(L+62,y+40,'3 choices','B',9,slate,'center')
 txt(L+230,y+40,'5 choices','B',9,teal,'center')
 txt(L+377,y+40,'2 choices','B',9,slate,'center')
 txt(L+461,y+40,'2 choices','B',9,slate,'center')
 gap(52)
chain()
note('In this example, the three orange contracts give block widths 3, 5, 2 and 2. The widest block sets the price at 32 tests. An import boundary alone supplies no such guarantee.')
p('Let L be one plus the longest run of open edges. The exact worst-case test count conditional on the chain is T = 2<super>L</super>. Now draw chains at random. Write α = ln 2 / ln(1/p). As N grows with p fixed, the following rates hold up to constants depending on p and the chosen quantile.')
tab(['Boundary regime','Any fixed interior quantile','Mean tests'],[['p < ½','N to the power α','N to the power α'],['p = ½','N','N squared'],['p > ½','N to the power α','(2p) to the power N']],[146,199,177],(),10.7,23,(3,))
h('Proof for the longest block')
p('For a length ℓ, count starts of at least ℓ modules. A start needs a preceding closed edge unless it is first, followed by ℓ − 1 open edges. If Z is that count, its mean is μ = p<super>ℓ−1</super>[1 + (N − ℓ)(1 − p)]. Starts fewer than ℓ positions apart are mutually exclusive. Others are independent. Thus Var(Z) ≤ μ. The second moment inequality and union bound give')
eq(r'\frac{\mu}{1+\mu}\ \leq\ \Pr(L\geq \ell)\ \leq\ \min\{1,(N-\ell+1)p^{\ell-1}\}.',15)
p('Moving ℓ a fixed number of steps either side of log base 1/p of N traps any fixed interior quantile. For the mean, sum 2<super>ℓ−1</super> times this tail over ℓ from 2 to N and add 2. Below ½, split at that logarithm and sum two geometric series. At ½, order N terms up to N/2 are each of order N. Above ½ the all-open case gives the lower bound. Reversing the upper sum leaves a constant multiple of (2p)<super>N</super>, since the series of (d + 1)/(2p)<super>d</super> converges.',10.55)
note('Mathematical derivation using Blocks.widest. The probability argument for the maximum is outside Lean. Longest-run exponential moments have direct precedent in Konstantopoulos, Liu and Yang [11]. Page 11 gives a separate Lean-checked expectation law for serial feedback.')
begin('07    /    Exact calculation','Why simulation can miss the mean','At 128 modules and a 75% open-edge probability, a typical chain needs 16,384 tests. The theoretical average exceeds 10²³. Both numbers describe the same model.')
def chart():
 global y
 gap(5)
 txt(L,y+8,'LOG₂ TEST COUNT    /    INDEPENDENT EDGES WITH p = 0.75','B',9.2,nav)
 gap(22)
 x0=L+30;xe=R-96
 xx=lambda n:x0+(n-8)*(xe-x0)/120
 yy=lambda h:y+150-150*h/80
 for i in [0,20,40,60,80]:
  rule(x0,yy(i),xe,yy(i));txt(x0-7,yy(i)+3,str(i),'S',9,slate,'right')
 rows=[r for r in data('chain_exact') if r['p']=='0.75' and 8<=int(r['N'])<=128]
 for r in rows:txt(xx(int(r['N'])),y+164,r['N'],'S',9,slate,'center')
 for key,co,label in [('log2mean',copper,'Mean'),('median_width',teal,'Median'),('fixed',slate,'Gap cap of 4')]:
  last=None
  for r in rows:
   pt=xx(int(r['N'])),yy(float(r[key]) if key!='fixed' else 4)
   if last:rule(*last,*pt,co,1.9)
   last=pt
   c.setFillColor(HexColor(co));c.circle(pt[0],792-pt[1],2.55,fill=1,stroke=0)
  txt(xe+9,pt[1]+3,label,'B',9.55,co)
 txt((x0+xe)/2,y+179,'Modules in chain','S',9,slate,'center');gap(191)
chart()
note('Each vertical step of 20 represents a factor of 1,048,576. The gray comparison is a deterministic upper bound for a different design with a checked boundary at least every four modules. Segments connect calculated points.')
tab(['Modules','Median tests','Exact mean, rounded','Simulated mean','Largest simulated L'],[
['32','512','1.294 million','1.090 million','32'],['64','2,048','558.4 billion','262.5 million','41'],['128','16,384','1.039 × 10²³','5.149 billion','46']],[65,90,132,113,122],(0,1,2,3,4),10.15,22)
p('At N = 128, widths of at least 127 occur with probability 2.26 × 10<super>−16</super>, yet account for 59.3% of expected test work. The 30,000 seeded histories here found the exact median but missed those chains. The experiment simulates widths and computes implied costs. It never executes that many tests.')
h('The average openness of the graph is insufficient')
p('Keep the marginal probability of an open edge at ¾. Close every fourth edge with a uniformly random phase. The widest block is at most four, hence T ≤ 16. Instead decide all edges using a single shared coin. Now three quarters of chains require 2<super>N</super> tests. The median is exponential. These constructions agree on every individual edge probability.')
note('Exact method • For p = a/b, let F(i) count length-i edge strings with weights a for open and b − a for closed, excluding runs of k opens. Start with b<super>i</super> for i &lt; k and b<super>k</super> − a<super>k</super> at k. For i &gt; k subtract (b − a)a<super>k</super> F(i − k − 1) from b F(i − 1) for the newly forbidden suffix. Then Pr(L ≤ k) = F at N − 1 divided by b to the power N − 1. All probabilities use integer counts before display rounding.')
begin('08    /    General graphs','The same risk on different graphs','Move from a chain to any simple undirected graph. Independently keep each edge open with probability p. Use the disjoint-block assumptions on p. 6 with the open connected components as blocks. After observing the cuts, the maximum component size W determines T = 2<super>W</super>.')
p('<b>One hub.</b> In an N-vertex star, the hub component has size one plus the number of open spokes. Every other vertex is isolated. Each spoke multiplies expected cost by (1 − p) + 2p. Thus E[T] = 2(1 + p)<super>N−1</super>, exponential for every fixed positive p. In any graph, considering a vertex of degree d alone gives the lower bound 2(1 + p)<super>d</super>.')
h('A sufficient condition for a linear upper bound')
p('Suppose maximum degree is at most Δ ≥ 1. Explore one component from its root. Initially there are at most Δ candidate edges. Discard edges to already seen vertices. Testing an unread edge consumes one slot. A closed edge adds nothing. An open edge reaches a fresh vertex, doubles the accumulated factor and adds at most Δ − 1 slots.')
eq(r'(1-p)+2p\,r^{\Delta-1}\leq r,\qquad r\geq1\quad\Longrightarrow\quad\mathbb{E}T\leq 2N r^{\Delta}.',16)
p('Assign k remaining slots potential r<super>k</super>. The inequality makes the expected potential times the accumulated factor nonincreasing in one step. Induct over the finite exploration, count the root with a factor of two, and bound the maximum over all roots by their sum. At Δ = 3, r = 3/2 works whenever p ≤ 1/7. This gives E[T] ≤ 6.75 N. The condition is sufficient and need not be sharp.')
h('A stress test on actual import graphs')
p('We used the 233 historical source trees from pp. 2–4, collapsed import direction and removed duplicate edges. This gave 60,775 module instances and 244,907 edges. For each tree we drew 257 open-edge sets with p = 1/7. Using the same draws, we closed all d edges at a highest-degree node or d uniformly sampled edges. We measured the reduction in W.')
tab(['Source trees','Trees','Hub reduction','Random reduction','Hub better'],[
['Feature bases','153','14.50','11.71','117 / 153'],['Verified groups','80','10.46','9.08','60 / 80'],['All','233','13.11','10.81','177 / 233']],[124,59,109,128,102],(1,2,3,4),10,20.7,(3,))
p('The hub policy also won in 26 of 36 projects after averaging within project. The other 10 are a warning against universal advice. The experiment holds the number of protected edges fixed. Their engineering costs may differ. The probability, independence and failure semantics are hypothetical. A Python import can be irrelevant to the edit.',10.35)
note('Lean • Frontier.moment, star and degree_three_bound check the weighted finite exploration recurrence. The graph reduction and expectation comparison are on paper. Table entries average reductions in width, or log₂ tests, over draws then trees. They are not measured reductions in developer effort.')
begin('09    /    Error messages','What a useful diagnostic is worth','Switch from verifying one bit to constructing a patch with several unknown choices. Even with exactly the same possible patches, the validator can change the growth law.')
p('The hidden target has eight independent blocks with 16 values each, equivalent to 32 unknown bits. Every combination is possible. One attempt submits a complete patch and receives the specified truthful reply. Count the final successful submission. Reporting and reasoning between attempts are free.')
tab(['Reply to an incorrect submission','Worst-case rule','Submissions'],[
['Reject, with no further information','Product of block sizes','4,294,967,296'],['Name one wrong block','1 + sum of (sizes − 1)','121'],['Name one block and give its correction','1 + nontrivial blocks','9'],['Name all wrong blocks','Largest block size','16'],['Give all corrections','At most two','2']],[247,165,110],(2,),10.45,24,(2,4))
p('<b>Why addition appears.</b> Naming one wrong block can eliminate a single proposed value there. An adversary can insist on progress no faster than that. Keeping the other guesses and dropping the rejected value attains the bound. Reporting the first wrong block in a fixed order has the same worst case.')
p('<b>Why a maximum appears.</b> When every wrong block is named, one proposal eliminates a value in every remaining block at once. A hardest block still needs its full search. In a nested validator, add failure counts across serial children, take the maximum across children reporting together, then add one success at the root.')
h('A prior changes typical work')
p('Suppose the most likely choice in each block has probability 0.95 and the remaining mass splits evenly. With independent targets and fixed first-error feedback, trying each block in decreasing probability order is optimal on average. The first proposal succeeds with probability 0.95<super>8</super> = 66.3%. The median is one submission and the mean is 4.2. The worst case is still 121.')
eq(r'\mathbb{E}[\text{attempts}]\ \geq\ 1+\sum_{\{x,y\}:\ d_H(x,y)=1}\min\{p_x,p_y\}.',15.8)
p('Here x and y differ in one block and count once as an unordered pair. With first-error feedback, the first reply distinguishing them must reject one proposal on that block. These charges do not double count a failure. The bound holds for correlated targets too. Coordinatewise nonincreasing weights on a downward-closed set attain it by ordered search.',10.65)
note('Lean • Diagnostics, Parallel, Hierarchy and Mean.weighted_lower / attainable. The opaque row follows by eliminating one whole patch per failure. The mean uses integer weights normalized to probabilities. All formulas assume consistent feedback and independent feasibility of the submitted choices where stated.')
begin('10    /    Design implications','When can architecture change the exponent?','Consider the same random chain with one hidden bit per module. Now the validator names the first wrong block without revealing the correct value. Let F count failures before success.')
p('For a realized chain with block lengths w, F is the sum of 2<super>w</super> − 1 across blocks. That quantity counts nonempty subsets lying inside a single block. Count singletons first. For endpoints g positions apart there are 2<super>g−1</super> possible interiors. Both endpoints lie in one block exactly when all g intervening edges are open.')
eq(r'\mathbb{E}F=N+\sum_{g=1}^{N-1}(N-g)\,2^{g-1}p^g.')
p('For independent edges with rational open probability p, Lean verifies the following finite inequalities after clearing denominators. Here N counts modules. Add one to F for a successful submission.')
eq(r'p<\frac{1}{2}:\quad N\leq\mathbb{E} F\leq N\,\frac{1-p}{1-2p}\qquad\qquad p=\frac{1}{2}:\quad\mathbb{E} F=\frac{N(N+3)}{4}',15.7)
eq(r'p>\frac{1}{2}:\quad (2p)^{N-1}\leq\mathbb{E} F\leq\frac{2p^2}{(2p-1)^2}(2p)^{N-1}.',15.7)
p('For p = ½ and N = 128, serial feedback therefore averages 4,193 submissions including success. This differs from the 3,829 mean probes for the one-bit problem at the same parameters. Those probes check different configurations in parallel across blocks.')
h('A deterministic intervention')
box('<b>Cap the longest stretch without a trusted boundary.</b> With width at most w, the one-bit test cost is at most 2<super>w</super>. Serial failures cost at most N(2<super>w</super> − 1)/w, since (2<super>s</super> − 1)/s increases for positive integer s. At N = 128 and w = 4 the bounds are 16 tests or 480 failures, respectively.')
h('Who pays for the contract?')
p('Let an interface summary cost B to reconstruct and stay valid until a known invalidation. Each request incurs a base fee plus a known extra price if the editor works without the summary. In one validity period, perfect foresight pays the smaller of B and the sum of the extra prices, on top of the fees.')
p('Rebuild just before the accumulated extra price would reach B. For positive integer B this costs at most 2 − 1/B times the optimum. The ratio is tight for deterministic policies even with unit extra prices. The guarantee adds across separately priced summaries. It assumes enough storage and sound invalidation.',10.65)
note('Lean • Chain.endpoint_identity, rank_step, power_step, rank_identity, subcritical, critical, exponential_floor, supercritical and Reuse.threshold_ratio / repository_bound. The summary threshold is the classical ski-rental strategy [12]. Establishing a sound contract and detecting invalidation remain engineering work.')
begin('11    /    Real code experiment','Every minimum suite had the same blind spot','We ran a compatibility experiment on Python’s packaging library [13]. Given an unknown implementation, enable it only if it agrees with version 25.0 on 163 upstream version-membership examples.')
p('A probe runs one input and compares its result with the reference. We made 241 single changes to syntax trees in specifiers.py and version.py. Of these, 124 agreed throughout the corpus and 37 returned an exception or non-Boolean on at least one input. The main experiment used the 80 that always returned Booleans and disagreed at least once.')
box('<b>Exactly 17 probes are necessary and sufficient.</b> A 17-input suite detects all 80 changes. There are also 17 changes whose sets of revealing inputs are pairwise disjoint. Every correct tester must touch all 17 sets on the clean path.')
p('Two exact counting methods found 16,281,216 different minimum suites. Five inputs appear in all of them and 80 appear in none. The 80 changes produce 55 distinct patterns, 22 inclusion-minimal. Greedy took 18 probes. Including exceptional results as discrepancies still gives an optimum of 17.')
h('A historical check using published versions')
tab(['Compared with 25.0','Differences among 163','Detected by 17-input optima'],[['20.9','8','Every suite'],['21.3','7','Every suite'],['22.0','2','No suite'],['23.2','1','No suite'],['24.2 and 26.0–26.4','0 each','No difference to detect']],[146,152,224],(),10.5,22)
p('<b>Why all the ties fail.</b> There is a packing of 17 disjoint obligations that excludes inputs 75 and 76. All 17 slots are occupied. Version 22.0 differs only on those two, and 23.2 differs only on 75. This also defeats adaptive testers with clean cost 17. Adding 75 is sufficient to cover all four differing releases and raises the exact optimum to 18.')
p('Input 75 asks whether version 2!1.0.0 matches the wildcard ==2!1.0.0.0.* with prereleases allowed. The reference returns true. The project records an epoch and component-count correction in its 24.0 release notes, item 683 [13].')
note('The historical corpus postdates the earlier releases. Their observations were held out of the original optimization. Selecting the extra input used hindsight. A difference may reflect a changed specification. On novel patterns held out by source module, minimum suites detected 49.0% versus 50.5% for uniform subsets of the same sizes.')
note('Lean • Measured.optimal, all_optimal_miss, adaptive_miss and augmented_optimal verify the finite witnesses. Python extracted the responses, counted ties and measured transfer. See [10, 14–15].')
begin('12    /    Repeated assurance','How to protect against an omitted case','A test budget recurs on every build. Use it to catch all modeled failures immediately and to exercise every input periodically, even inputs the model considers redundant.')
p('Suppose M probes cost one each and a build allows k. A packing is a group of r failure patterns with pairwise disjoint detecting sets. Let U be their union. Every build spends at least r slots inside U. Covering the remaining inputs over T builds therefore requires')
eq(r'T(k-r)\ \geq\ M-|U|.')
p('For the 80 modeled changes, a packing with r = 17 occupies 94 of 163 inputs. There are 69 outside it. At k = 18, at most one outside input fits per build. The accompanying 69-build schedule attains the lower bound. Every build still covers all 80 changes.')
box('<b>Why rotating the entire suite matters.</b> Keep the same 17 tests and rotate the remaining slot and you need 146 builds. Allow the 17 to vary as well and you need 69. Repeating the schedule covers all 163 inputs in any 69 consecutive builds.')
h('Shortest cycles for selected per-build budgets')
tab(['Budget','80 changes every build','Also require historical differences'],[
['17','Impossible','Impossible'],['18','69','Impossible'],['19','35','68'],['20','23','34'],['24','13','14'],['32','7','8'],['64','3','3'],['163','1','1']],[84,186,252],(),10.4,19.6,(2,))
p('If a new persistent discrepancy affects just one unknown corpus input, detection occurs by the end of one cycle. With a random starting phase, the worst-input probability of observing it on the next build is exactly 1/69 at k = 18. Every input appears at least once and some outside input can have probability at most 1/69 by averaging.')
p('For a transient defect or an input outside this corpus, that promise disappears. The schedule also needs revision when the allowed inputs or mandatory checks change. Running all 163 cheap checks may be the best engineering choice here. The calculation is useful when checks are expensive or scarce.',10.7)
note('Lean • Rotation.reserve and Calendar.minimum verify the bound and the 69-run witness. Python separately checks 38 matching schedules and packing certificates covering all budget bands for both columns. The rightmost column is a retrospective policy. Its 18 mandatory slots leave too little room at budget 18.')
begin('13    /    A protocol for real repositories','Make the hypothesis falsifiable','The next experiment should keep the requested behavior, accepted solutions and evaluator fixed while changing what an editor must discover. It should measure successes and failures under identical budgets.')
h('A paired experiment with three independent interventions')
tab(['Change one thing','Hold fixed','Record'],[
['Add unrelated source trees','Task, oracle and target files','First useful file, reads, tokens'],['Move a contract behind an index','Behavior and checked facts','Discovery and proof-check cost'],['Reveal one failure or all failures','Same test oracle and patches','Retries and cost per round']],[181,161,180],(),10.05,24)
p('Use isolated copies of each task and randomize the treatment order across fresh sessions. For human participants, counterbalance equivalent tasks to limit learning. For agents, hold the model, tools, sampling settings and context limits constant. Reserve untouched projects for final evaluation. Include a fixed-cost, correct project locator as a control for the search intervention.')
h('Measure the evidence directly')
p('For each feature, identify counterexamples that would require a different patch. Record which reads, tests and contracts distinguish each counterexample from the baseline. Price those queries in a consistent unit. A proposed suite is an upper bound. Pairwise disjoint detecting sets give a lower bound for unit prices. Record the cost to build and maintain this table separately.')
p('For a stochastic editor give alternatives weights. If each query detects weight at most d times its price, the clean rejection probability is at most α, and acceptance of each bad world is at most β, a finite randomized strategy must satisfy')
eq(r'd\,\mathbb{E}[\text{clean cost}]\ \geq\ (1-\alpha-\beta)\sum_i w_i.',15.6)
p('The result follows by charging the weight detected on each clean path, then averaging. It does not assume failures are independent. A sound summary that settles many cases cheaply can invalidate the old lower bound. Recompute it whenever the available tools change.')
h('What would weaken the case?')
p('If the larger workspace has little effect with the locator, much of the added effort was discovery. If a sound contract sharply reduces the evidence needed but leaves total spending unchanged, verification is unlikely to be the main bottleneck. If equivalent scoped tasks still slow down, investigate coordination, build costs and tool latency separately.')
note('Lean • Obligations.risk_iff and two_sided_lower. The protocol is a proposed follow-up. The completed paired intervention changes only retrieval. Report success at each budget, time and tokens through termination, and tail behavior. Do not discard failed runs or count a budget cutoff as time to success.')
begin('14    /    Audit trail','What was checked and where to look','The companion archive, Edit-Cost-Lab-II.zip, includes the numerical data and code to reproduce the analysis offline, plus scripts for rebuilding observations from public archives.')
h('Reproducing the results')
p('<b>Lean 4.19.0.</b> Run <b>python3 audit.py</b> at the project root. The clean build checked 388 named public theorems including supporting lemmas, 162 carried forward and 226 in 16 new modules. The audit found only propext, Classical.choice and Quot.sound. No solver or Python result is imported as an axiom.',10.7)
p('<b>Python.</b> Run <b>python3 run.py</b> with NumPy and pandas. It reconstructs tables from archived observations and checks the generated Lean instances. The benchmark runs were published by others. We ran the source-index interventions, packaging experiment, schedule optimization, simulations and secondary analyses. Extraction and statistical conclusions remain outside Lean.',10.7)
p('<b>Coverage.</b> The pinned feature snapshot contains 156 tasks from 25 projects versus 157 from 27 in the paper. All 156 use their own base revision, with 153 distinct revisions. Production Python paths covered the whole reference patch on 119 tasks. For Verified, we used the earliest task base per project and version, covering 492 of 500 patches across 80 trees. Version groups can differ from the true base. Searches use source tokens and paths. The source-root map was informed by project layouts and patch path prefixes.',10.5)
h('Primary data, methods and prior work')
def ref(num,items):
 global y
 x=L+27
 txt(L,y+9,'[%02d]'%num,'B',9,teal)
 for j,(t,url) in enumerate(items):
  if j:
   txt(x,y+9,'  /  ','S',9.4,slate);x+=16
  w=pm.stringWidth(t,'S',9.65)
  txt(x,y+9,t,'S',9.65,nav);c.linkURL(url,(x,792-y-12,x+w,792-y+2),relative=0,thickness=0);rule(x,y+11.4,x+w,y+11.4,line,.45);x+=w
 if x>R:print('overrun',num,x)
 gap(16.9)
ref(1,[('Chen et al. · FeatBench','https://arxiv.org/html/2509.22237v2'),('Pinned data and published evaluation results','https://github.com/THU-Agent/FeatBench/tree/8157fef1578ea61e76e651138a8faef5fb422f9d')])
ref(2,[('SWE-bench · Verified','https://www.swebench.com/verified.html'),('Multilingual and Appendix A','https://www.swebench.com/multilingual.html')])
ref(3,[('SWE-bench experiments · pinned per-instance submissions','https://github.com/SWE-bench/experiments/tree/40f164d5b8f1d249bf95a6df8b74b577fd8e519d/evaluation')])
ref(4,[('OpenAI · Audit of SWE-bench Verified, with limitations on contamination and test quality','https://openai.com/index/why-we-no-longer-evaluate-swe-bench-verified/')])
ref(5,[('Griswold · Program Restructuring as an Aid to Software Maintenance, §§1.4.2–1.4.3','https://cseweb.ucsd.edu/~wgg/Abstracts/gristhesis.pdf#page=21')])
ref(6,[('Ostonov and Moshkov · Decision tables with many-valued decisions, pp. 8 and 12','https://arxiv.org/pdf/2312.01116#page=12')])
ref(7,[('Hanneke · Thesis, extended teaching dimension, Definition 5.3','https://web.ics.purdue.edu/~hanneke/docs/thesis.pdf#page=138')])
ref(8,[('Javdani et al. · Near Optimal Bayesian Active Learning for Decision Making','https://proceedings.mlr.press/v33/javdani14.html')])
ref(9,[('Meagher and Stevens · Covering arrays on graphs','https://doi.org/10.1016/j.jctb.2005.03.005'),('Meagher · Thesis, Theorem 5.3.3','https://www.site.uottawa.ca/~lucia/grads/karen/KarenThesis.pdf')])
ref(10,[('Harrold, Gupta and Soffa · A methodology for controlling the size of a test suite','https://www.cs.virginia.edu/~soffa/Soffa_Pubs_all/Journals/Methodology.Harrold.1993.pdf')])
ref(11,[('Konstantopoulos, Liu and Yang · Longest success runs in Bernoulli trials','https://arxiv.org/abs/1507.02935')])
ref(12,[('University of Bonn · Algorithms and Uncertainty, lecture 1, ski rental','https://nerva.cs.uni-bonn.de/lib/exe/fetch.php/teaching/ss20/vl-aau/lecturenotes01.pdf')])
ref(13,[('PyPA · packaging 25.0 tests','https://github.com/pypa/packaging/blob/25.0/tests/test_specifiers.py'),('Changelog, item 683','https://packaging.pypa.io/en/stable/changelog.html'),('Release metadata','https://pypi.org/pypi/packaging/json')])
ref(14,[('Just et al. · Are Mutants a Valid Substitute for Real Faults in Software Testing?','https://homes.cs.washington.edu/~mernst/pubs/mutation-effectiveness-fse2014.pdf')])
ref(15,[('Shi et al. · Balancing Trade-Offs in Test-Suite Reduction','https://mir.cs.illinois.edu/marinov/publications/ShiETAL14ReductionEvolution.pdf')])
gap(6)
note('Griswold [5] anticipated the central distinction between the components changed and the ones a developer must check. The contribution here is a set of conditional models, formal proofs, interventions and measured cases. The archive gives source hashes, analysis choices and scope restrictions.')
finish();c.save()
