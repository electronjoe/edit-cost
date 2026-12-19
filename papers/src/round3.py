"""Render the archived round 3 report in the current directory. See papers/README.md."""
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
c=canvas.Canvas('Edit-Cost-Research-III.pdf',pagesize=(612,792))
c.setAuthor('OpenAI • Research for Scott Moeller');c.setTitle('The cost of a feature III | What to read and when to try')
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
 bar(L,24,16,3,teal);txt(L+23,29,'THE COST OF A FEATURE     /     III','B',8.8,nav)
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
begin('01    /    Findings','What to read and when to try','Why can one more feature become so expensive? The decisive question is which plausible versions of the existing contract still require different edits, and what it costs to tell them apart.')
p('Consider adding an optional field to a wire format. Writing the field may take a few lines. The hard part is deciding how older readers, cached data and retries should behave. An interface contract can settle several choices at once. A failed replay might identify the one old reader whose contract matters.')
box('<b>Working law.</b> Hold the requested behavior and the standard of correctness fixed. The minimum information cost is the price of the cheapest adaptive sequence of observations and attempts that guarantees an acceptable edit. The repository matters through the alternatives it leaves open, the observations it offers and what each failure distinguishes.')
highlight('01','A failed attempt can tell you which document to open','In one exact model with 100 locations and 101 possible values, reading only before the first attempt costs 102 actions in the worst case. Allow one targeted read after a diagnostic and the optimum is three. The same mechanism appears in a small executed program.  /  pp. 6, 14')
highlight('02','The overlap between two blind spots can change the growth law','Two tools can each miss 70% of the time. In a model with coupled requirements, independent misses give linear mean cost. Coincident misses give exponential mean cost. Large rare events account for most of that difference.  /  pp. 7–10')
highlight('03','A better first failure can convey the entire pattern','Across 16 selected feature tasks, 11 admitted a fixed order that encoded every observed failure set in one true failing test ID. A simpler heuristic also helped when calibrated on separate program behaviors.  /  pp. 11–14')
highlight('04','Finding some relevant code was common even in failed repairs','In 2,000 public runs, evidence of seeing some reference code before an inferred edit stayed near 95% across patch categories. Multi-file changes had much lower acceptance. The traces help distinguish discovery from completion.  /  pp. 2, 15')
box('<b>Scope.</b> These are conditional theorems, executed code experiments and secondary analyses. They do not establish a universal curve from repository size to elapsed time. A concrete prospective test appears on page 16.',lt,10.8)
begin('02    /    Agent traces','Seeing one relevant file is a weak signal','We matched four public agent configurations on all 500 SWE-bench Verified repairs across 12 repositories. The 2,000 runs cover 88,834 model calls and 1,357 benchmark acceptances. [1–2]')
p('For each human patch, a hunk is one contiguous change region with surrounding context. We searched visible tool results for two distinct old or context lines from the same hunk, both at least eight characters and one at least 16. A non-writing lookup had to name that file. We excluded echoes, heredocs and diff commands. The window ends at the first inferred write to a reference path, or at termination if none was detected.')
tab(['Reference patch','Runs','Any match','Accepted','Lag, turns'],[['One hunk','1,120','94.6%','78.5%','10'],['Several hunks, one file','596','97.1%','64.1%','12'],['Several files','284','95.8%','33.8%','17']],[208,65,85,82,82],(1,2,3,4),em=(3,))
note('Lag is the median from the first matching result to the first target write signature among runs with both. The match is retrospective. Visibility cannot establish comprehension, necessity or the exact moment of an edit.')
h('The distinction between some and all')
p('Of 280 multi-file attempts with eligible text in every file, 268 showed text from at least one file, 133 from every file and 100 from every eligible hunk. An alternative valid implementation could touch different files. Reference dispersion also tracks task difficulty.')
h('Is earlier exposure useful on the same issue?')
p('A strict match by action turn five occurred in 1,199 runs. Controlling for task and configuration, 251 tasks varied in this exposure. The association with a target edit by turn 15 was +15.1 percentage points [9.4, 19.5]. The geometric mean of one plus calls was 7.3% lower [2.2%, 13.2%]. Final acceptance differed by −2.4 points [−7.4, +5.6].')
p('These exploratory 95% percentile intervals resample whole projects 4,000 times. Twelve projects give limited precision. Early editing can shorten the exposure window. The models choose what to inspect. A spot check found named lookups in 20 of 20 strict positives and in eight of 20 negatives under a broader detector.')
box('<b>Feedback has limits.</b> Of 466 runs with a clear post-edit local pass, 109 missed final acceptance. A later target-edit signature followed 55 of 78 first interpretable failures and 107 of 425 passes. The other 1,497 runs lacked a classifiable first result. These comparisons are observational.',lt,10.6)
note('Public mini-SWE-agent runs for Claude Haiku 4.5 high, Gemini 3 Flash high, GPT-5.2 high and GPT-5 mini. Four non-submissions retained. See third/traces for matched IDs, definitions, regressions and caveats.')
begin('03    /    General model','Which uncertainty costs anything?','Suppose a repository can be in 1,000 states consistent with what you know. If one patch works in all of them, the optimal policy can submit it immediately. No state identification is necessary.')
p('Fix a feature request, an editor’s prior knowledge and a correctness relation. A world is a possible contract for the existing system. A patch may satisfy many worlds. The same world may admit many patches. Let S be the worlds consistent with the history. A read or trial a costs c(a). Each allowed nonterminal reply r leaves a subset S(a,r). A terminal success completes the work.')
eq(r'V(\varnothing)=0,\qquad V(S)=\min_{a\ \mathrm{progressing}}\left[c(a)+\max_r V(S_{a,r})\right]')
p('A progressing action has a legal outcome in each live world and strictly shrinks S on every nonterminal branch. The empty maximum is zero. If no plan works the cost is infinite. A known target still requires a successful submission. Replies may be adversarial among those permitted in one fixed world.')
h('Why this solves the finite problem')
p('For any guaranteed plan, an action that can return the entire current set has a continuation solving that same problem with no greater budget. Skip to that continuation. Repeating this pruning leaves a strict decrease on each continuing branch. At most |S| actions suffice whenever the task is solvable. Conversely attach a winning continuation to each possible response of the minimizing action. This proves both directions by induction.')
p('The Lean result <b>Bellman.exact</b> states the equivalent budget test with natural prices. Half or quarter units can be scaled to integers. A deterministic response table and a prior give a separate expected-cost recursion by weighting continuations by their probability. Worst-case and mean policies can differ.')
h('A unit of information is worth its effect on the decision')
p('A safe patch can make a high-entropy question worthless. Conversely, if each of q patches covers only its own world, a rejection that rules out just that patch forces q trials in the worst case. A balanced sequence of yes/no questions can instead identify one of q worlds in at most the ceiling of log₂ q reads, when those questions are available, followed by one submission.')
box('<b>Boundary of the result.</b> The action menu and reply rules here stay fixed. Planning, invention and test setup are free unless priced. Flaky observations, changing code and unavailable validators need an explicit extension. The recurrence builds on cost-sensitive learning and oracle-guided synthesis [7–9].',lt,10.7)
begin('04    /    Access prices','A price for each unresolved choice','A realistic validator can charge for the whole attempt while reporting only one mistake. When choices are independent, the total cost still decomposes exactly.')
p('Let each block have its own possible values, priced local questions and failure messages. Every combination is possible. Submitting a whole patch costs s. On a wrong patch, the validator may choose any wrong block and return any allowed local message for it. A correct patch succeeds. Define V<sub>i</sub> as the optimal cost in the local game in which each rejection costs s and the local success is free.')
eq(r'V_{\rm whole}=s+\sum_i V_i',19)
p('<b>Upper bound.</b> Request local reads as needed, then submit all current guesses together. Charge a rejection to the block it names. Each such step advances a valid local policy. One final success remains.')
p('<b>Lower bound.</b> Maintain a product of locally possible sets and a budget that is insufficient to solve each unresolved local problem. A read can be answered on a branch preserving the residual local lower bound. For a joint guess the adversary can choose one unresolved coordinate with a hard legal response. The other local lower bounds remain available. Induction yields the sum. Lean verifies the budget equivalence in <b>Hybrid.direct_sum</b>.')
h('What should an editor pay for a lookup?')
tab(['Local information for q > 1 values','Local worst-case charge'],[['Wrong block named, exact lookup costs R','min(R, s × (q − 1))'],['Failure gives correction, same lookup','min(R, s)'],['One summary at r, largest class k, plus lookup','min(R, r + s × (k − 1), s × (q − 1))']],[282,240],em=(3,),step=25)
p('The last row assumes a deterministic summary and otherwise uninformative local rejections. Before a blind guessing sequence, an adaptive read tree suffices. If a guess would have succeeded earlier it can be saved for the later enumeration. The largest surviving summary class sets the worst case. Perfect access simply caps any local optimum.')
box('<b>Example.</b> Each of eight independent blocks has 1,024 values. A summary costs 5 and splits them into 64 groups of 16. A full lookup costs 100 and a submission costs 2. The local charge is 5 + 2 × 15 = 35. The optimum is <b>282</b>, versus 802 to look up everything or 16,370 with only rejections.')
note('Lean results include Hybrid.short_opt, read_first, partition_opt and certified. A block can represent a configuration family spanning many files. Independence means every combination is feasible, without a probabilistic assumption.')
begin('05    /    Structure','Two unhelpful reads can be worth buying','Imagine reader and writer compatibility jobs that both run on every attempt. Each job stops at its first failure. A summary for either one alone leaves the other job just as expensive.')
p('Suppose independent contracts sit at the leaves of a tree of validators. For a leaf with q live choices, the number of failures still needed in the worst case is q − 1 under blind rejection or one if a failure gives the correct value and q exceeds one. A fully resolved leaf costs zero. Add the numbers for jobs reporting one wrong child. Take the maximum when every child reports in parallel. Call the root result H.')
p('Let P be a legal sequence of reads. A read can reveal several leaves, overlap earlier reads and require a navigation step. Fees, coverage and navigation depend on the path. Each read gives the exact selected values. Zero the revealed leaves before computing H. Then even fully adaptive policies have this optimum.')
eq(r'V=\min_P\{\mathrm{bill}(P)+s(1+H_{\rm unread}(P))\}',17)
p('For the upper bound, buy the winning sequence and run the remaining validators. The key lower bound is stronger than resistance for today’s most expensive job. One legal reply can preserve all but one unit of remaining difficulty <b>simultaneously for every future set of revealed leaves</b>. This property survives both tree operations. It rules out gains from interleaving in this setting. See <b>BundleTree.optimum</b>.')
tab(['Four 16-way choices, two per job','Read cost','Trials','Total'],[['No summaries','0','31','31'],['Either whole-job summary','7','31','38'],['Both summaries','14','1','15'],['Corrective messages, no reads','0','3','3']],[275,92,73,82],(1,2,3),em=(3,))
p('A policy that insists every new read immediately pay for itself can be arbitrarily bad. With two parallel ranks of 3K and unit prices, no reads cost 3K + 1, one costs 3K + 2, both cost 3. This is the family in <b>BundlePrices.myopic_gap</b>.')
box('<b>Substitutes or complements?</b> With additive costs, lowering every failure penalty can only reduce or preserve the saving from installing a fixed menu versus no access. Parallel jobs reverse this. Lowering ranks from (q, q) to (q, 1) raises the value of a unit-price read of job one from 0 to q − 2 for q ≥ 2. See <b>Value</b>.',lt,10.6)
note('Try this in Decision-Lab.html. Its default third document spans two jobs and costs 24. A one-time setup expense of 40 for corrective feedback pays back on the fourth identical task when the best prior cost was 15.')
begin('06    /    Timing','When the failure tells you where to read','An execution can reveal which of many interfaces matters. In that setting, a rule requiring all context gathering before the first attempt can waste an unbounded amount of effort.')
p('There are m files with q possible values each, and one unknown active file i. Every assignment of values and every choice of i is possible. A read of file j returns its value. A submission names a file and a value. It succeeds exactly when both are right. Each action costs one. A helpful rejection names i, even if only the value was wrong. A blind rejection says only that the submission failed.')
tab(['Policy for m, q ≥ 2','Exact worst case','m = 100, q = 101'],[['No reads, blind rejection','m × q','10,100'],['Read at any time, blind rejection','2m','200'],['Helpful rejection, no reads','q + 1','102'],['Helpful, all reads before first attempt','min(m + 2, q + 1)','102'],['Helpful, read at any time','3','3']],[247,137,138],(1,2),em=(5,),step=25)
h('Proof of the three central rows with access')
p('<b>Adaptive.</b> Try a patch. If it fails, read the named file and submit its value. Two actions cannot suffice. After a first read an adversary can choose a different active file. After a first submission it can name a different file with at least two possible values. One last action cannot handle both.')
p('<b>Read first.</b> Reading all files leaves up to two guesses, one to obtain the name and one to succeed. After a shorter read prefix, the first guess can be made uninformative about the active value by choosing an unread active file different from the guess, when possible. If the guess targets the sole unread file, simply force enumeration there. Any nonempty incomplete prefix then costs at least 1 + q. With no reads an adversary can force a wrong file and then q trials.')
p('<b>Blind.</b> For each active file consider two worlds, all zero or one only in that file. Answer zero to a read and reject a guess whenever consistent. Each such action eliminates at most one of the 2m worlds. The final submission still costs one. Scanning files and submitting their values attains 2m.')
box('<b>Practical implication.</b> A cheap, reversible first attempt can have value as a routing question. The model requires a diagnostic identifying the right location and a decisive read there. A generic stack trace need not satisfy either condition.')
note('Lean verifies Switch.adaptive_iff, staged_iff and blind_iff. The two rows without reads follow by enumerating pairs or values. The active file makes the global task nonseparable, unlike the validation tree on page 5.')
begin('07    /    Growth','What can make cost grow exponentially?','A large repository creates opportunities for unresolved obligations to interact. A chain model shows exactly when a rare combination of missing evidence and tightly coupled choices dominates the mean.')
p('Take N modules on a line. Independently keep each boundary unresolved with probability p, joining adjacent modules into blocks. A block of width w requires one of 2<super>w</super> configurations. Wrong submissions name one wrong block. The editor knows the block structure and which sources of help are available.')
p('At each vertex a lookup might resolve its whole block at unit price. A diagnostic might give the whole correction on failure. Let d be the probability that <b>both</b> are unavailable at one vertex. Availability pairs are independent across vertices and independent of the edges. Within the pair, dependence is unrestricted. Both forms of help are strong by design.')
h('Count only the combinations left blind')
p('Any help in a block caps its local cost at one. Without help the cost is 2<super>w</super> − 1. Let B(w) count maximal width-w blocks. The expectation is over random boundaries and availability, after taking the worst case over the compatible hidden values and allowed replies. One final success is included.')
eq(r'\mathbb{E}C_N=1+\sum_{w=1}^N\mathbb{E}B(w)\,[1+d^w(2^w-2)]')
p('A run spanning the entire line occurs with probability p<super>N−1</super>. For w below N, two possible starts touch an endpoint and require one closed edge. The remaining N − w − 1 starts require two. Each needs w − 1 open interior edges.')
eq(r'\mathbb{E}B(w)=p^{w-1}\,[2(1-p)+(N-w-1)(1-p)^2],\qquad w<N',15.4)
tab(['Fixed 0 < p < 1','Mean optimal charge','Reason'],[['2pd < 1','Linear','The geometric tail is summable'],['2pd = 1','Quadratic','Sum the possible starts over widths'],['2pd > 1','Exponential, base 2pd','The longest runs dominate']],[115,165,242],em=(2,))
p('For the lower bounds use the expected block count 1 + (N − 1)(1 − p), widths 2 through N/2 at equality, and the entire line above threshold. For the upper bounds sum (N − w + 1)(2pd)<super>w</super> up to constants, reversing the index above threshold. This derives all three orders.')
note('The parameter p describes unresolved coupling after applying the available contracts. Merely importing another file does not imply that a boundary is unresolved. Neither p nor d has been estimated from the agent logs.')
begin('08    /    Risk','Identical tool reliability, different growth','In this illustration both the lookup and the diagnostic miss 70% of the time at a vertex. With p = 0.9, the critical joint miss probability is 5/9. Changing only the dependence crosses that threshold.')
def graph():
 global y
 src=list(csv.DictReader(open(data_root / 'reliability' / 'exact.csv')))
 x0=L+30; x1=R-84;top=y+23;bot=top+143
 xx=lambda n:x0+(x1-x0)*(n-4)/124
 yy=lambda t:bot-(bot-top)*t/45
 txt(L,y+8,'LOG₂ OF EXACT MEAN COST','B',8.2,slate)
 for t in (0,10,20,30,40):
  rule(x0,yy(t),x1,yy(t));txt(x0-9,yy(t)+3,str(t),'S',8.7,slate,'right')
 for n in (4,16,32,64,128):
  txt(xx(n),bot+14,str(n),'S',8.7,slate,'center')
 txt((x0+x1)/2,bot+27,'Modules in chain','B',9,slate,'center')
 for key,name,color,off in [('shared','Shared misses',copper,4),('critical','Threshold',nav,-4),('independent','Independent',teal,7)]:
  pts=[(xx(int(o['modules'])),yy(float(o['log2mean']))) for o in src if o['coupling']==key and int(o['modules'])<=128]
  for (x0a,y0a),(x1a,y1a) in zip(pts,pts[1:]):rule(x0a,y0a,x1a,y1a,color,1.7)
  for X,Y in pts:
   c.setFillColor(HexColor(color));c.circle(X,792-Y,2.15,fill=1,stroke=0)
  txt(x1+7,Y+off,name,'B',9,color)
 y=bot+36
graph()
tab(['Within one module','d','2pd','32 modules','64 modules','128 modules'],[['Independent misses','0.49','0.882','7.77','13.07','23.66'],['At the threshold','5/9','1.000','17.18','43.31','129.71'],['Identical misses','0.70','1.260','3,470','5.65 million','15.0 trillion']],[146,47,55,85,90,99],(1,2,3,4,5),em=(1,))
h('Why an ordinary simulation can miss the effect')
p('At 128 modules, 50,000 simulated histories gave medians of 16 and 27 for independent and shared misses. The sample means were 22.22 and 2,045.85. In the shared case, even the largest draw, about 16.8 million, was far below the exact <i>mean</i>. The discrepancy reflects the weight of rare long blocks. The chart uses exact rational expectations.')
p('There is a useful bound on typical cost. A blind run of at least w sites requires w joint misses and w − 1 open edges. A union bound gives probability at most Nd(pd)<super>w−1</super>. For fixed pd below one, taking w of order log N bounds every blind width with high probability. On that event the total is at most 1 + N × 2<super>w</super>, polynomial even in the exponential-mean regime.')
box('<b>Measure common failure.</b> A global outage with probability 1% that disables both channels everywhere, with full help otherwise, retains 1% of the unassisted exponential term. Independence across locations matters as much as independence between tools.',lt,10.65)
note('third/reliability contains exact.csv, seeded simulations and exhaustive enumeration through six sites. Lines connect computed points. These prices are scenario values, with no conversion to developer hours.')
begin('09    /    General graphs','Where one more requirement lands','For a fixed feature, draw a graph on unresolved choices. Join choices that the available validator forces the editor to settle together. The graph can contain cycles and hubs. The relevant width is task-specific.')
p('First assume each component of width w admits all binary assignments, reports errors only at component level and can be solved independently of other components. One unit buys a whole submission. Let R be the price of exact access to a component, with infinity allowed. Define its local charge f(w) = min(R, 2<super>w</super> − 1). The total price is one plus the sum of f over components.')
h('A marginal cost formula')
p('Add one binary requirement. If it is isolated it adds one unit when R ≥ 1. If it joins existing components of widths w<sub>1</sub> through w<sub>k</sub> into one, the change in the optimal charge is exactly')
eq(r'\Delta=f\left(1+\sum_{j=1}^k w_j\right)-\sum_{j=1}^k f(w_j).')
p('All untouched components cancel. With no lookup, extending one width-w component costs 2<super>w</super> extra. A new bit joining two width-eight components costs 131,071 − 510 = <b>130,561</b> extra. With an exact lookup priced at 15 for every component, the same difference is <b>−15</b>. That counterintuitive saving requires a single lookup that now resolves the entire merged component. If the documents stay separate, use the paths on page 5.')
box('<b>Interpretation.</b> This is a difference between optimal budgets for two specifications. If the old choices are already known and reusable, condition on them first. Counting already settled facts as fresh uncertainty exaggerates maintenance costs.')
h('A distribution-free test for dangerous components')
p('Choose a uniformly random vertex after drawing any random graph on N choices. Let W be the width of its component and A indicate that this component lacks both forms of help. Assume unit-cost help when available, as on page 7. Dependencies between graph and help are allowed.')
eq(r'\frac{\mathbb{E}C_N-1}{N}=\mathbb{E}\left[\frac{1+A(2^W-2)}{W}\right]',16)
p('Each width-w component is sampled w times among the N possible vertices. Dividing by w removes that bias, proving the identity. A bounded right side is necessary and sufficient for at-most-linear mean cost. Even a rare blind component of width at least aN, present with probability at least 2<super>−bN</super> for constants 0 &lt; b &lt; a, forces exponential mean cost by its contribution alone.')
note('These are mathematical corollaries of the serial block law, derived here on paper. A static dependency edge alone cannot establish the required all-or-nothing feedback or independence of the resulting components.')
begin('10    /    Price sensitivity','How much is faster access worth?','A team can sometimes buy a decisive answer at a predictable cost. The gain from making that answer cheaper depends on how many unresolved components exceed the price threshold.')
p('Return to the random line with open probability p. Give every block an exact lookup priced at R, and keep unit-price submissions. Write R = 2<super>h</super> − 1 + t with integer 0 ≤ t &lt; 2<super>h</super>. Let D(j) be the expected number of blocks wider than j. For 0 ≤ j &lt; N, count possible starts followed by j open edges. Only the first start needs no closed predecessor. For j ≥ N set D(j) to zero.')
eq(r'D(j)=p^j[1+(N-j-1)(1-p)]\qquad (j<N)')
eq(r'\mathbb{E}C(R)=1+\sum_{j=0}^{h-1}2^jD(j)+tD(h),\qquad \mathbb{E}[C(R+1)-C(R)]=D(h)',14.4)
p('A block earns the successive charges 1, 2, 4 and so on while its width permits, stopping at the lookup price. This proves the formula by summing indicators. At p = 1/2, t = 0 and h ≤ N, it simplifies to 1 + h(2N + 3 − h)/4. <b>Capped.priced</b>, <b>interpolation</b>, <b>marginal</b> and <b>critical</b> verify the corresponding finite statements, including general submission prices.')
box('<b>Illustration.</b> At N = 128 and p = 0.9, no lookup gives mean charge 6.65 × 10<super>32</super>. With R = 15 it is 161.0688. Raising R to 16 adds 8.72613. A fixed cap guarantees at most 1 + NR on any graph in the block model. A polynomial cap gives a polynomial upper bound.')
h('What Lean checks in the two-channel growth result')
p('Let F<sub>N</sub>(u) be the expected sum of 2<super>w</super> − 1 for ordinary blocks at edge probability u. Let Z count the same charge only on blind blocks. Comparing a width-w run term by term leaves d and at most two closed-boundary factors. Thus')
eq(r'd\left(\frac{1-p}{1-pd}\right)^2 F_N(pd)\ \leq\ \mathbb{E}Z\ \leq\ d F_N(pd).',15)
p('For any reward g, factor out d. Let H and T be normalized expected rewards for the first block and remaining blocks. Initially H(g) = g(1), T(g) = 0. Prepending a site yields H′(g) = pd H(g shifted by one) + (1 − p)g(1) and T′(g) = T(g) + (1 − p)H(g). This conditioning argument is on paper. <b>Backup.sandwich</b> proves the scaled integer comparison of the recurrence with the earlier Boolean edge enumeration. Pages 7–8 derive the asymptotic and tail conclusions.',10.65)
begin('11    /    Feature experiment','Actual patches, controlled uncertainty','We ran 408 variants of 17 feature changes from Starlette, aiogram, xarray and Mesa. Keeping the new tests fixed lets us examine which incomplete implementations the tests can actually distinguish. [3]')
p('We chose locally runnable tasks with varied patch structure. Starting at each pinned base commit, we divided the human Python changes into at most five contiguous groups, respecting file boundaries. We ran every subset. We included named feature tests and up to 24 preservation test names from the designated files, expanding parameterized cases. We retained checks that passed on the full patch and were not skipped on the base. Preservation checks also had to pass on the base.')
p('Eight timeouts caused us to exclude all 32 variants of aiogram 1670. The remaining <b>16 tasks</b> cover 95 hunks, 376 variants and 1,311 within-task test instances. Eight collection failures received a separate label. Sixty-six subsets passed, including the full patches. Eleven tasks had multiple passing subsets. All 82 clean-process repeats of bases and passing variants agreed on test statuses and exit codes.')
h('What is simulated')
p('The full patch is already known to work. To create a decision problem, hide one orientation bit per group in a mask m. Submitting guess g returns the measured result for subset g XOR m. Every passing subset counts. The planner knows the table but not m. A perfect read reveals one hidden bit or all bits in one file. This is an artificial source of uncertainty on real test outcomes. It is far stronger than opening source text.')
tab(['Feedback after a unit-price trial','No reads','Group at 1','File at 1','File at ½'],[['Only rejection','9.000','3.813','2.438','1.719'],['First failure ID','7.125','3.750','2.438','1.719'],['All failing IDs','4.313','3.438','2.313','1.719']],[207,78,80,80,77],(1,2,3,4),em=(3,))
note('Entries are unweighted means of task-specific optimal worst-case costs, rounded to three decimals. The same tests always run. First ID uses feature cases first and then test-name order in each category. All ID and first ID channels preserve the separate collection-error label.')
h('A useful negative result')
p('Cheap file-level access eliminated the entire measured benefit of richer reports in this game. At price one, reports retained some value. Across 288 priced comparisons of the three main channels, allowing a read after a trial never strictly improved the optimum. The dramatic separation on page 6 needs a specific mechanism. Real failure tables do not automatically produce it.')
note('A second solver checked 624 costs across the feedback, price and timing variants. See third/landscapes for individual masks, repeated runs, solver assumptions and the optional procedure for executing upstream tests. Passing this subset is a limited behavioral criterion.')
begin('12    /    Diagnostic design','Can one failure encode the whole report?','Often a generic failure appears in many broken variants. A more specific test can separate them. The following criterion gives an exact answer for a known family of failure patterns.')
p('Treat each distinct nonempty failure set as one pattern. Exclude passes and keep collection errors on their own channel. We want a fixed test order for which different patterns always produce different first failed IDs. Decoding that single ID would then recover the entire known pattern.')
box('<b>Criterion.</b> Such an order exists if and only if every nonempty subfamily of patterns has some test that occurs in exactly one member of that subfamily. Lean verifies both directions in <b>Priority.criterion</b>.')
p('<b>Necessity.</b> Take the earliest test occurring anywhere in a subfamily. If it occurred twice, those two patterns would collide. <b>Sufficiency.</b> Put a uniquely occurring test next, record the pattern it identifies and remove that pattern. Repeat. If the process gets stuck, the remaining family certifies that every order must collide. This is a standard hypergraph peeling argument [10].')
p('For instance, {A, B}, {A}, {A, C} all fail A. Put B and C before A. Each first failure now identifies exactly one set. With {A, B}, {B, C}, {A, C} every first choice collides. A service allowed to see the full report first can still select A, B and C respectively.')
h('Change the displayed ID, leave test execution alone')
tab(['Display rule, no reads','Mean trials','Interpretation'],[['Most frequent failure first','7.875','Frequently hides distinctions'],['Feature first, then name','7.125','Baseline in this experiment'],['Uniform random fixed order','5.329','Exact average over permutations'],['Least frequent failure first','4.500','42 of 45 excess trials removed'],['Best fixed order','4.438','All distinct class orders evaluated'],['Complete failure set','4.313','Full information benchmark']],[188,92,242],(1,),em=(4,),step=20)
p('The criterion held on <b>11 of 16</b> tasks. A service selecting one true ID after observing all failures could separate 15 of 16 by bipartite matching. On aiogram 1594 five patterns shared just three IDs. The rare-first heuristic matched the best fixed cost on 15 tasks and the full-report cost on 13. Cost equality is weaker than being able to decode every pattern.')
note('This calibration uses the same variants being evaluated. Rarity counts failing variants per test. At most four distinct nonempty test incidence classes occurred per task. The bundled priority.py checks both kinds of witness and all 128 families on three IDs. Keep full logs for unseen patterns.')
begin('13    /    Held-out changes','A familiar failure can hide a new one','The exact criterion applies to a known family. If the next commit produces a new combination of failures, a familiar first test may give a confident but incorrect answer.')
p('We split the feature variants by each implementation group in turn. Learn the display order and decoder from variants omitting that group. Evaluate on variants containing it. Then swap sides. Excluding passes and collection errors leaves 302 distinct failing variants in 132 directed splits. Each variant appears once per group in its task, giving 1,460 correlated predictions. No planning model or hidden mask enters this test.')
h('Can a decoder reconstruct the report from one test ID?')
p('Return the failure set if the first ID pointed to just one distinct set in training. Otherwise defer. An unseen first ID also triggers deferral. The inventory is known. The rare-first rule puts never-failing tests first, breaking ties by our baseline order. The peeling rule appends unseen IDs and falls back to rare-first if no separating order exists in training.')
tab(['Order learned from training data','Exact','Wrong','Deferred'],[['Feature first, then name','437','44','979'],['Most frequent failure first','304','44','1,112'],['Least frequent failure first','971','109','380'],['Peel known patterns when possible','971','244','245']],[271,80,80,91],(1,2,3),em=(3,),step=23)
p('Only 1,080 of the 1,460 test patterns occurred in the corresponding training data. A fixed decoder cannot reconstruct a new set by retrieving an old one. Even the accurate-looking rare-first rule returned the wrong report in 109 of its 1,080 non-deferred predictions. Across tasks weighted equally, its exact, wrong and deferred rates were 65.0%, 7.6% and 27.5%.')
h('Give the sender a way to signal a new pattern')
p('The bundled <b>codec.py</b> builds a matching between distinct training patterns and true failing IDs. The sender sees the full result. If the pattern is in the matching, send its assigned ID. Otherwise send the full set with a separate tag. The receiver checks the codebook version. Injectivity makes decoding exact for the short form and the full form needs no inference.')
box('<b>Replay.</b> All 1,460 reports round-tripped exactly. Of those, 1,060 used the short form. Listed test IDs fell from 28,372 to 8,370, a 70.5% pooled reduction. Averaging the reduction separately for each task gives 44.0%.')
note('This is a count of transmitted IDs. It excludes tags, codebooks and version hashes. It measures neither token nor time savings. The compact report preserves the set of failed tests only. Keep detailed logs available. A generic dictionary could use arbitrary codes if the requirement to show a true failing test were dropped.')
begin('14    /    Transfer check','Does the reporting rule travel?','We tested the idea again on a different decision problem. During a migration, can an editor reproduce an existing behavior using examples or a comparison with the old implementation?')
p('We generated 2,941 single-site variants from the corrected versions of 31 QuixBugs Python programs with JSON cases [4–5]. Of 161 variants that matched the corrected behavior on retained upstream cases, 48 differed on fresh probes. Thirty-nine gave ordinary output differences and nine had an error or cutoff. The probes compare behavior. They cannot rule out multiple valid answers or invalid inputs.')
p('After resource cutoffs we retained 232 upstream and 1,879 fresh inputs. For the game, choose four to ten distinct type-compatible behavior rows per program, favoring near misses. Hide which row is the legacy target. The planner knows the 300 candidate rows across these games. A read gives one expected output. A submission compares a row against the target on all retained inputs.')
h('Set the order using different behaviors')
p('For 25 programs, 429 other distinct rows were available after excluding every active behavior. We ranked inputs by how rarely pairs of these other rows disagreed, placing rarer disagreements first. The planner still knows the active table. Only the ranking rule is being tested out of sample. Inputs and programs are shared.')
tab(['Report after a submission','All 31','25 calibratable'],[['Original input order','5.548','5.280'],['Uniform random order, 128 draws each','5.901','5.636'],['Rare first, calibrated on other rows','4.742','4.280'],['Rare first, calibrated on active rows','3.806','3.520'],['All mismatched input IDs','3.065','2.760']],[290,95,137],(1,2),em=(3,),step=21)
p('Global disjoint calibration improved 14 of 25 optima, tied 11 and worsened none. It removed 25 of 63 excess submissions, or <b>40%</b>. Using the submitted row to rank against the other behaviors removed 34 of 63. The six games without enough calibration rows retained original order. All figures are mean optimal worst-case trial counts with no reads.')
box('<b>A measured timing separation.</b> In next_palindrome, ten candidate behaviors on 69 inputs require four actions if all reads come first. Submit row zero instead. On failure the first mismatching input is 0, 4, 5 or 65. Reading its target output identifies the row within that group. A final submission makes three actions worst case. Lean certifies both optima on the compressed table.',aqua,10.6)
note('Python checks the Lean correspondence up to response relabeling. Interleaving helped in 15 of 992 priced comparisons across five programs. Half-price unrestricted reads erased the value of first-index feedback in the primary panel. At equal prices the combination beat both single interventions on seven programs.')
begin('15    /    External evidence','A gain in success can raise cost per fix','ORACLE-SWE reports what happened when agents received the location of a reference edit, a reproduction test package, or both. Its results supply an independent check on whether those signals can interact. [6]')
p('We transcribed the two panels with all four conditions from the published figures and table. Location L includes the file, enclosing scope and approximate region. Reproduction T provides runnable test information and reveals some requirements. Both together are C. Baseline B uses ordinary exploration. These experiments supply oracle information without charging for producing it.')
tab(['Panel','B','L','T','C','Interaction'],[['Verified, GPT-4o','23%','40%','56%','64.9%','−8.1 pp'],['Pro Python, GPT-5','20%','26%','54%','80.0%','+20.0 pp']],[179,54,54,54,66,115],(1,2,3,4,5),em=(2,),step=26)
note('Interaction is (C − T) − (L − B). Verified has 459 filtered tasks and Pro Python 220. The latter uses GPT-5 Thinking Medium. Different models and tasks preclude attributing the sign change to either factor alone. Printed rounding alone could move a contrast by about 1.55 percentage points.')
h('Charge for the unsuccessful attempts too')
p('On Pro Python the combination raised success from 54% to 80% relative to reproduction alone. Mean API expense rose from $0.56 to $0.90 per attempt. Dividing by the success fraction, the spend per resolution across the portfolio rose from <b>$1.04 to $1.13</b>. On Verified the same comparison went from $2.21 to $1.83. These ratios do not estimate the cost of retrying a particular issue.')
h('How many tasks actually needed both signals?')
p('Imagine a population with fixed randomness and four binary outcomes per unit. Let J be the fraction succeeding with C and failing with L and T separately. Normalize the four margins to fractions. The single-arm union can be as large as L + T, or as small as the larger arm. Filling that union with C successes first or last gives sharp bounds.')
eq(r'\max(0,C-L-T)\leq J\leq \min(C,1-\max(L,T)).')
p('The reported Pro Python margins treated as exact allow <b>0% to 46%</b>. If each intervention can only help every individual unit, the interval narrows to <b>20% to 26%</b>. The data do not establish that assumption. Even the large aggregate interaction is compatible with zero such units without it.')
box('<b>Identification matters.</b> The Lean file ArmBounds constructs every feasible integer overlap and also handles bounded harm. The intervals above express what rounded margins could allow in a hypothetical matched population. They are not statistical confidence intervals.',lt,10.5)
note('Source locations are ORACLE-SWE v2, Figure 4, Figures 8–9 and Table 4. The archive includes a source checker, the 24 transcribed cells and synthetic endpoint witnesses. We did not rerun those agents.')
begin('16    /    Research protocol','The test that would change my mind','To test marginal engineering effort, hold the feature specification fixed, change access and feedback independently, then charge for every attempt. This experiment is proposed. It has not yet been run.')
h('Build tasks with a known standard of correctness')
p('Select requests before seeing solutions. Freeze the base, acceptance tests and an independent preservation suite. Replay each feature with unrelated modules added or a contract moved behind a stable interface. Verify equivalence when the task should stay identical. In a separate arm, change how many compatibility choices truly interact.')
h('Randomize the information supplied')
tab(['Condition','What the editor can buy','What a failure reveals'],[['Baseline','Ordinary navigation','Pass or fail'],['Access','Also a curated contract lookup','Pass or fail'],['Feedback','Ordinary navigation','A calibrated failing example'],['Combined','Also a curated contract lookup','A calibrated failing example']],[98,212,212],step=23,em=(4,))
p('Match budgets, tasks and seeds across four fresh agent runs per block. Counterbalance distinct tasks across developers to avoid learning the answer. Fix tests and execution prices across display orders. Include original, random and full-report controls. Train the ranking only on older changes. Keep the evaluator hidden.')
h('Predeclare what counts as evidence')
p('Measure probability of independently validated success by budget, capped cost to success with failures charged the full budget, and portfolio spend per success. Record reading time, generation, testing, review, repair, index construction and maintenance. Report medians, high quantiles and a survival curve. Never infer an uncensored mean from timed-out runs alone.')
p('Estimate pre-edit features from prior contracts, candidate disagreements and historical access failures. Compare size-only, task-only and joint models on unseen repositories. Use project-level resampling and a pilot to set sample size against a prespecified economically relevant effect. Report both task-level heterogeneity and average interactions.')
box('<b>What would weaken the theory?</b> If independently measured resolution costs fail to improve held-out prediction, if diagnostics that distinguish more live alternatives fail to alter decisions at equal price, or if unrelated bulk drives a large persistent slowdown with access held fixed, revise the model. Attention, planning and coordination may dominate.',aqua,10.8)
note('Pilot priority.py on historical CI failures, then verify its decoder on later commits with complete logs.')
begin('17    /    Audit and sources','What is proved, measured and assumed','The package separates mathematical correctness from the empirical correspondence between a model and a codebase. The latter remains open to testing.')
p('<b>Formal verification.</b> A clean build with Lean 4.19.0 checked 193 new public theorem declarations in 12 modules, 581 across all three rounds. The audit found only propext, Quot.sound and Classical.choice. Counts include supporting lemmas. The general decision recurrence, direct sums, route result, timing separations, finite price formulas, recurrence comparison, reporting criterion and overlap bounds are machine-checked.')
p('<b>Other evidence.</b> The arbitrary-graph corollaries and probabilistic arguments are written derivations. Exact solvers checked the 624 feature costs and both objectives for 1,116 primary reconstruction games independently. A fresh offline run reproduced the saved outputs. The calculator passed 112 independent comparisons and seven fixed cases. Execution, data extraction and model fidelity remain outside Lean.')
p('<b>What this adds.</b> Learning with priced questions and counterexamples is well established [7–9]. Program repair studies already distinguish finding code from completing a fix and examine the role of runtime evidence [11–13]. This round connects those ideas to exact costs with overlapping reads, a threshold for joint misses and a directly checkable criterion for compressing failure reports. No claim of priority is needed.')
h('Primary material and related research')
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
ref(1,[('SWE-bench · Public Verified experiments, pinned release directories','https://github.com/SWE-bench/experiments/tree/40f164d5b8f1d249bf95a6df8b74b577fd8e519d/evaluation/verified')])
ref(2,[('OpenAI · SWE-bench Verified audit, evaluation quality and potential contamination','https://openai.com/index/why-we-no-longer-evaluate-swe-bench-verified/')])
ref(3,[('FeatBench · Feature implementation paper','https://arxiv.org/html/2509.22237v2'),('Tasks and patches at the pinned revision','https://github.com/THU-Agent/FeatBench/tree/8157fef1578ea61e76e651138a8faef5fb422f9d')])
ref(4,[('QuixBugs · Python programs, corrected versions and JSON cases','https://github.com/jkoppel/QuixBugs/tree/4257f44b0ff1181dedaedee6a447e133219fcebf')])
ref(5,[('Ye et al. · Empirical study of automatic program repair on QuixBugs','https://arxiv.org/abs/1805.03454')])
ref(6,[('Li et al. · ORACLE-SWE v2','https://arxiv.org/html/2604.07789v2'),('Single signals','https://arxiv.org/pdf/2604.07789v2#page=6'),('Costs','https://arxiv.org/pdf/2604.07789v2#page=13'),('Paired signals','https://arxiv.org/pdf/2604.07789v2#page=14')])
ref(7,[('Hanneke · The Cost Complexity of Interactive Learning','https://web.ics.purdue.edu/~hanneke/docs/2006/cost-complexity-working-notes.pdf')])
ref(8,[('Azad et al. · Greedy Algorithms for Decision Trees with Hypotheses','https://arxiv.org/pdf/2203.08848')])
ref(9,[('Jha and Seshia · A Theory of Formal Synthesis via Inductive Learning','https://arxiv.org/pdf/1505.03953')])
ref(10,[('Dietzfelbinger and Walzer · Dense peelable random uniform hypergraphs','https://doi.org/10.4230/LIPIcs.ESA.2019.38')])
ref(11,[('Coherence Collapse · Diagnosing why code agents fail after reaching the right code','https://arxiv.org/abs/2603.24631')])
ref(12,[('SWE-Explore · Benchmarking how coding agents explore repositories','https://arxiv.org/abs/2606.07297')])
ref(13,[('Show Me Why It’s Correct · Interactive runtime comparison in program repair','https://arxiv.org/abs/2503.00618')])
gap(9)
box('<b>Reproduction.</b> Open the lab archive and follow README.md. The bundled data support offline replay with Python, NumPy and pandas. Lean runs separately. Source reconstruction is optional. Decision-Lab.html runs locally and lets you vary the prices and feedback in the four-choice example.',lt,10.45)
finish();c.save()
