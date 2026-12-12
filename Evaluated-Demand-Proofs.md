# Evaluated demand families: mathematical supplements

Intermediate mathematical arguments underlying the evaluated families in the article. The exact numerical inputs and source programs are in the rectangle-computation evidence directories. Statements are restricted to their indicated ranges.


---

## 1. Uniform original integer lower for demand three
Write W=5 sum f-3mn=sum_v(Af(v)-3)+sum_v(5-|N[v]|)f(v) for literal open rectangles; both sums nonnegative. Clipping f at3 preserves feasibility. Reuse the exact sparse transition method of demand-two-demand-families-AREA-PERIMETER-20261207.md, not its q=2 coefficient. New depth h=7, profiles A,B,C in {0,1,2,3}^7. Let s_i=A_i+B_i+C_i+B_(i-1)+B_(i+1), omitted vertical weights zero. Require s_i>=3 for i<h; last row relaxed by a free actual interior neighbor. Charge w=B_1+sum_(i<h)(s_i-3)+max(0,s_h-3). Every actual strip column pays at least this, including when outside depth h lies in another charged region. State (A,B)->(B,C). Exact integer certificate D>=0, default0, max3, satisfies D(B,C)>=D(A,B)+1-w on EVERY legal transition. Thus sum w>=ell-3 on any path length ell; reversal not needed.

Verification exhausts every potentially failing transition without enumerating the entire 4^21 triple space. A default-source w>=1 transition automatic. Every zero-cost destination is generated precisely by B_1=0, V_i=B_i+B_(i-1)+B_(i+1)<=3, 0<=C_i<=3-V_i: choose A_i=3-V_i-C_i on hard rows and A_h=0. For a negative potential source D=d>0, only w<=d can violate. Enumerate minimum legal C on each hard row and nonnegative cost increments, allowing all last row choices; check literal sums and inequality. Producer uses suffix lower costs, independent replay uses explicit increments and direct geometry. 193128 zero destinations, 274064 nonzero states, D range1..3. Native frozen replay supplies actual count. Removing required seed falsifies inequality. Full legal domain is covered by the automatic cases and complete replay, not finite sample extrapolation.

Take four disjoint side receiver strips of depth7, excluding the four 7x7 corner blocks, lengths n-14,n-14,m-14,m-14 for m,n>=14. Missing-edge terms charged once and omitted corner/core waste nonnegative. Then W>=2(m+n)-68, and
 gamma_3(P_m square P_n)>=ceil((3mn+2m+2n-68)/5).
Take max with previous fractional/other bounds. This improves the old real profile leading lower for q=3 (which has perimeter coefficient 3(5-sqrt(5))/25 < 2/5). Applies to ALL dimensions >=14, no parity or phase premise. The half-plane mean1 is actually attained by an explicit period5 boundary repair (checked); it is the exact minimum mean of this depth7 relaxation. This does not imply matching global corners.

## 2. Adaptive original upper: choose three actual perfect-code phases independently
For (s,c) in {2,-2} x Z5, code 1[i+s j=c mod5] is a perfect demand-one pattern on the infinite plane: its five closed-cross residues are distinct. Superpose any three (repetition allowed), f_z>=0, every cross sum exactly3. This is the actual adaptive palette mechanism not a borrowed coefficient or assumption that independently chosen side phases can glue. One SINGLE global palette supplies all four sides. The previous all-demand U3 uses one orientation only.

For top/bottom exterior rows and left/right exterior columns, the missing-neighbor deficits form a known period5 vector d of total3. A period5 nonnegative integer boundary repair vector x satisfies x_(j-1)+x_j+x_(j+1)>=d_j. Complete 4^5 enumeration gives least mass k for each d; for side length L, use copies of x at indices -1..L inclusive and clamp centers at -1,L to endpoint0,L-1. Every retained side receiver gets at least its full missing-neighbor weight, including both independent missing contributions at a corner. Additional contributions to all other receivers harmless; literal integer global cover. For L=5l+r, repair mass exactly kl+sum_(j=-1..r)x_j. Each full five rows or columns of the bulk has mass3 per perpendicular site; the remaining r_m*r_n block determines the constant. Thus every selected palette and its four repair vectors gives
 U=(3mn+k_x n+k_y m+e)/5
with k_x=sum of top/bottom repair masses per period, k_y=sum left/right, and explicit constant e depending only on the two dimension residues and that common palette. All 220 multisets of three phases and exact 4^5 repair options searched; keep best constant per slope pair, not an independence relaxation. The JSON is a finite 25-residue upper table for EVERY m,n>=3. Each row has an actual literal construction and proof of period extension; the minimum over rows and old upper is valid.

## 3. Five entire infinite residue families with matching leading perimeter term
For residues (m mod5,n mod5)=(1,4),(2,4),(4,1),(4,2),(4,4) the palette table gives k_x=k_y=2 with e=8,4,8,4,6 respectively. Hence for all m,n>=14 in those five classes,
 ceil((3mn+2m+2n-68)/5)<=gamma_3<= (3mn+2m+2n+e)/5.
The width of these integer intervals is at most15 (because e<=8 and the upper is an integer). Exact area coefficient3/5 and perimeter coefficient2/5 with O(1) uncertainty, uniformly even when one dimension grows much faster than the other. On these classes the new upper improves the old anisotropic upper floor((3mn+2max+4min+6)/5) by a quantity growing linearly in min(m,n). Other residue classes often admit k pair (3,2) or (2,3), improving old slope pairs (4,2)/(2,4) in appropriate aspect ratios; table allows actual min, no claim of matching asymptotic for every residue pair. No negative statement about other global solutions or other palettes is needed.

This is actual all-size progress in an original demand family, not a claim of exact finite values. Earlier q2 exact theorem and joint high-demand coefficient are distinct and retained. The next finite exact obligation for these q3 classes is a bounded signed corner/strip correction, as in RECT2, but do not assume all cheaper candidates are periodic or all side potentials tight. All q>=4 and other q3 residue asymptotics stay active; no fixed q or width ladder.


---

## 1. Main original theorem
Set X=3mn+2(m+n). For every m,n>=22,
 gamma_3(P_m square P_n) >= ceil((X+4)/5).
For (m mod5,n mod5) in F={(1,4),(2,4),(4,1),(4,2),(4,4)}, equality holds on this entire domain. The prior literal upper table of the mixed-perimeter argument above gives U=(X+e)/5, e=8,4,8,4,6 respectively; these are exactly ceil((X+4)/5). This resolves FIVE infinite original families, not merely a bounded-size seed or a periodic subclass. In particular no enormous recurrence seed computation is needed. General RECTQ, twenty incompatible q3 classes, remaining narrower dimensions, other demands remain open. All previously proved families retained.

ORF baseline in the torus problem/CONTINUATION.md: L0=ceil((X-24)/5), U0=(X+e)/5, width6,5,6,5,6 respectively (the order is F as displayed above). New width0 for all five classes; 100% of each fixed baseline gap removed, not a percent of general RECTQ proof. Example26x29:470..476->476,27x29:488..493->493,104x104:6568..6574->6574.

## 2. Exact old certificates and signed original budget
Use the actual q3 potential D from the mixed-perimeter argument above, pinned compressed SHA256 2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03; raw SHA256 865606183214e5cb921e44f98eceff4690bcc634850d743548dc89e476ef3241. Nonnegative default0, max3, all valid transitions satisfy D(B,C)>=D(A,B)+1-w. Actual strip depth7, all original receiver excess counted, actual inward ghost. D reversed gives second valid inequality. Define r+=w-1-D(A,B)+D(B,C), r-=w-1-D(C,B)+D(B,A), E(A,B)=D(B,A)-D(A,B). r+,r- are nonnegative integers; r++r-=2(w-1)+E(A,B)-E(B,C). Absolute E<=3.

Clip weights to [0,3] without harming feasibility. Total W=5 mass-3mn = sum receiver excess + missing-neighbor weight. Partition original receiver charges into four 7x7 corner blocks, four side strips of depth7, and central core. Let W_i be corner waste, outward endpoint profile pairs A,B as last corner column and next column on each arm (or transposed). Let C_i=2 W_i-E_{i,1}-E_{i,2}. Telescope both r directions, with the far endpoint reflected: sum strip reduced charge = 2W_strip-2 length+E_left+E_right. Since total strip lengths 2(m+n)-56, exact identity
 2W=4(m+n)-112+sum_i C_i+sum all strip (r++r-)+2 sum core excess.
This counts actual physical resources only once.

## 3. Complete census of cheap base corners
For top-left R=[0,6]^2, X_R=R plus adjacent row7 and column7 length7, 63 weights. Closed-cross incidence A_R, c_u=number of receivers in R within the closed cross of u plus boundary missing-degree term on u in R. Exact rational dual with denominator 85:
189 118 111 105 110 170 85
118 7 91 99 40 51 85
111 91 57 90 125 79 85
105 96 96 54 91 85 85
113 37 122 94 70 85 85
170 57 76 85 85 85 85
85 85 85 85 85 85 85
For each of 63 variables rc_u=85 c_u-sum_{v receiving u}Y_v>=0. Sum Y=4473, 3(sum Y-49*85)=924. Exact identity for any original corner:
 85 W_i-924 = sum_R Y_v e_v + sum_{X_R} rc_u f_u,
all terms nonnegative integer. Therefore W_i>=11. W_i=11 has budget11 but only positive coefficients <=11 are6,7,9; no nonnegative integer combination equals11. Hence W_i>=12, also confirmed by census.

If C_i<30 then 2W_i<=29+6, hence W_i<=17. Enumerate ALL 4^7 possible first columns (outer missing column zero), charging rc of the assigned weights. For each column j=0..6 and each row i=0..6, iterate all next-column weights in [0,3] and, only at row6, all bottom ghost weights in [0,3]. Require literal receiver sum>=3; charge Y_i,j*excess plus rc of each newly assigned weight exactly once. Prune only when total budget exceeds 85*17-924=521. After j6 all 63 weights assigned, every corner receiver checked. Read literal E values of two endpoint pairs and retain C_i<30. Every possible strict initial corner is enumerated: no restriction to a particular phase, geometry, periodicity, or good strip.

## 4. Shared four-step corner extension (original-domain target)
At every corner use k=4 consecutive transitions on each adjacent actual side, and the k-by-k core square touching the corner. Define C'_i=C_i+sum of both arms' r++r- on these k centers+2 sum of actual core excess on the square. Claim C'_i>=30.
Since added charges nonnegative, need consider only 2834 strict base words. Exact extension starts at the two outward endpoint pairs (A,B),(P,Q), and empty core. At step t growing a t-by-t to (t+1)-by-(t+1) square, the new top and left arm centers are exactly the previously retained next profiles B,Q. New core first row/column endpoint values are their actual inward ghosts. They are shared physical weights, not independently selectable separately in arm and core proofs.
Given the current paid strip cost R and base C_i, cap=29-C_i-R. Enumerate new core row and column values in [0,3]. For every old boundary receiver except the bottom-right corner only one new neighbor remains; retain every value making its actual load >=3 and <=3+floor(cap/2). At the old bottom-right corner two new neighbors remain; enumerate all 16 pairs with the same condition. The new bottom-right weight is arbitrary in [0,3]. At empty start enumerate all four central weights. Any literal strict extension must survive these bounds because all other charges are nonnegative.
Compute actual cross sum at every core site from current square and arm center profiles. Missing inward future neighbors at last row/column are set to0 for this LOWER evaluation only. Interior sites fully determined must satisfy demand. Each core receiver excess is lower bounded by max(0,known load-3), since future weights nonnegative. Let ce=2 times sum of these lower bounds. Reject if ce>cap; otherwise use cap-ce for arm charges. This relaxation only enlarges possibilities; no assumption that missing ghosts can be chosen independently to yield an actual full cover.

For an actual arm (A,B) with given new core ghost g, compute known s_i=A_i+B_i+B_(i-1)+B_(i+1), exterior missing row zero, last row inward g. All next columns C satisfy C_i>=lo_i=max(0,3-s_i), C_i<=3. With base=B_0+sum(s_i+lo_i-3), w=base+sum(C_i-lo_i). The exact rsum identity and E_dst<=3 imply w<=1+floor((cap_arm-E_src+3)/2). Enumerate all rowwise nonnegative increments under this bound and check exact r+,r- and cap. Jointly combine both actual arms with the common core square; second cap subtracts first arm charge. Retain the full next states, actual core values and both arm center arrays, cumulative actual strip reduced charge. Repeat. No loss of a literal strict extension: at each depth we use only necessary inequalities, and any actual full strict extension has every partial lower cost <=29. All enumerations finite and complete.
Exact checked counts at depths 0,1,2,3,4: 2834,402,114,16,0. Thus no literal original extension with C'_i<30. This is a joint lower bound on actual corner+strip+core, not independent arm minima, nor a finite extrapolation of rectangle optimum. Native Rust enumerator + exact Python extension and literal corner checker PASS. The separate Linux C++ census and Python search previously obtained the same bank and counts. An initial native compiler failure ambiguous abs_diff type was corrected; no mathematical inference from failure.

## 5. All-size cancellation and exact original closure
For min(m,n)>=22=2*(7+4), all four charged corner extensions have disjoint receiver/strip terms: each side length >=8 accommodates the four transitions at each end, and core dimensions >=8 accommodate four disjoint 4x4 squares. Other original strip and core terms are nonnegative. Consequently
 2W >=4(m+n)-112+4*30=4(m+n)+8.
Thus 5 mass>=X+4. Take ceil. Prior actual upper table matches in the five stated residues (e arithmetic in replay); no assumptions on optimal pattern, clean run, period, or dimension cap. This finite joint proof supersedes the earlier large period recurrence as an exact sufficient proof on the five domains. The other20 retain both stronger universal lower and earlier asymptotic incompatibility; no exact coefficient asserted.


---

## 1. New original exact domain
Let X=3mn+2(m+n), s=min(m,n), l=max(m,n), and F residue pairs modulo5.
The exact formula gamma3=ceil((X+4)/5) now holds for:
- (2,4),(4,2): EVERY m,n>=14 (previous sufficient min>=18).
- (4,4): EVERY m,n>=19 (previous min>=20).
- (1,4),(4,1): EVERY m,n>=21 (previous min>=22).
These are sufficient thresholds, not claimed least. They include actual new infinite fixed-width residue families at 14 and17 for the first two residues,19 for (4,4),21 for (1,4)/(4,1). No count by arbitrary denominator of infinity. Existing exact smaller fixed rectangles retained. Other compatible narrow sizes remain open unless separately known.
Additional lower for any residues: if one dimension in {14,16,17}, other>=14, gamma3>=ceil(X/5). If one in {18,19}, other>=18, gamma3>=ceil((X+2)/5); if other>=22, gamma3>=ceil((X+3)/5). Also uniform asymmetric rectangular extensions in section2. Take max with all old lower, min with literal upper. At (1,4)/(4,1) with min19, max>=22 the one-unit gap persists. No claim exact lower for 20 incompatible general classes.

## 2. Asymmetric individual corner extension
Reuse exact signed original budget and proof the sharp five-family argument above. W=5 mass-3mn; four 7x7 corner charges C_i=2W_i-E_1-E_2, original total
2W=4(m+n)-112+sum C_i+sum all strip rsum+2 sum core excess.
All added terms nonnegative. Existing full bank of all C_i<30 has 2834 words, min26. Source pinned. For extension of height h and width w, charge h left-arm transitions and w top-arm transitions and twice actual core excess in common h by w rectangle. Start square h x h by existing exact joint kernel (banks h0..3 counts 2834,402,114,16), then add only one column at a time. For a new column enumerate each of its h actual weights in [0,3]; use known previous core cells, top and left actual arms, new column, compute every closed-cross known load. For all completed receivers (not last row nor last column) require >=3. Unknown future weights nonnegative, so 2 sum max(0,known load-3) is a valid lower for entire core excess. Set cap=29-C_i-paid reduced charges; reject if this core lower exceeds cap. New top arm exact next profile enumeration uses its actual inward ghost (new core first entry), with remaining cap after core lower. No core terms charged twice; core lower recomputed from scratch. At height0 ghost free, no core, future state only A,B and total charge (dedup safe). At positive height preserve full literal history, no extra dominance. Every actual strict extended corner appears among retained branches, including any with arbitrary values outside chosen rectangle. Complete native census:
h=1, w=3 -> lower28 (207 states below30, none below28).
h=2, w=4 -> lower29 (14 states below30, none below29).
h=3, w=4 -> lower30 (0 states).
For h=3, w=3 16 states, full extension4 kills all, as above. Longer tested h1,h2 up to w12 retain strict states; do not infer sharp global impossibility of better proofs.
Four extensions disjoint if m>=14+2h,n>=14+2w. If each charge>=c, then 2W>=4(m+n)-112+4c -> gamma3>=ceil((X-56+2c)/5). Thus (m>=16,n>=20) constant0, (m>=18,n>=22) constant2, (m>=20,n>=22) constant4; transpose. These already add original exact width17 (n>=24 residue4),19 (n>=24 residue4),21 (n>=24 residue4), respectively. 
Recorded exact output (rectangle-orf-q3-asymmetric-20261209), SHA 9528e35a1e437e52b857e54f5b12082e08e69bc447c8c55ce3a236a71869a851.

## 3. Complete paired end inequality, physical narrow strip
Fix m>=14, short-side gap ell=m-14. Charge BOTH left corners, all ell reduced strip transitions between them, first w horizontal strip transitions from each corner, and twice core excess in ell by w rectangle. Define paired charge H_L with these exact terms. Right end reflect. For n>=14+2w these two end charged regions disjoint in receiver/strip terms; sum identity gives 2W>=4(m+n)-112+H_L+H_R. If each >=t then gamma3>=ceil((X+t-56)/5). This includes ell=0 with adjacent corners and no central core. No condition on actual end patterns other than original feasibility.
To prove H_L>=t by contradiction:
- t56, any w>=0: both original corners C<30 because other C>=26, all other charges nonnegative.
- t58, ell>=4 and w>=2: opposite corner's disjoint 2x2 extension costs>=28; if first C>=30 then H_L>=58. Thus again both original C<30 in a strict counterexample.
- t59, ell>=4 and w>=4: opposite 2x4 extension costs>=29; same reasoning gives both C<30. Actual charged subregions contain both individual extensions with no shared paid terms. This is why a finite bank complete for C<30 suffices even for higher combined targets; no new larger census necessary.
Each corner word exposes four physical seven-cell profiles: horizontal (A,B) = col6,7, vertical (P,Q)=row6,7 in outward from corner direction. Exact bank 2804 distinct such four-tuples, 1404 vertical keys; same interfaces may keep min C without losing any actual strict counterexample, because all remaining tests and charges depend on these shared profiles, and using a smaller initial cost only enlarges possibilities. For top bank start cost C, retain all actual left arm next profiles with given g in [0,3] via exact arm function, subtract actual rsum from remaining cap=t-1-26-cost (other corner >=26). Each short-side center Q contributes col6=Q[6] and col7=g to initial core column pair X,Y. After ell transitions require bottom reflected corner reversed outward pair (Q_bottom,P_bottom) equal terminal (P,Q). In ell=0 this enforces both physically overlapping ghost rows, not independent gluing. Add bottom C. Preserve both horizontal profile pairs, X,Y, total paid cost (min over equal states). For ell>0 the initial physical core X,Y of length ell is known exactly.
Each horizontal advance of current state (A,B,a,b,X,Y) checks all core receivers in current column Y: known loads s_i=X_i+Y_i+Y_(i-1)+Y_(i+1), replace missing top/bottom terms by B[6],b[6] respectively. For every next Z_i>=max(0,3-s_i), Z_i<=3, charge 2 sum(s_i+Z_i-3); enumerate all nonnegative increments within remaining cap. Then top/bottom strip transition exact arm enumeration with their actual ghosts Y[0],Y[-1]. If ell=0, use b[6],B[6] respectively; no core cost. Charge both actual rsum, preserving both profile pairs and new core pair Y,Z. No loss of any actual strict counterexample because every required receiver checked and all caps use nonnegative original charges. Retain min paid cost for equal states, future depends exactly on current pairs; different past choices cannot affect later receiver constraints. A full literal actual end would trace a retained path (or lower-cost same states) at each depth. Empty bank at depth k implies empty at every later depth: any later actual path has a prefix. In t58/t59 this means actual w>=required_start AND w>=empty_depth; completeness uses total w>=required_start to justify both base C<30. The original script labeled early emptiness before required_start as SURVIVORS (reporting flaw); it did not retain any states. Analytic monotonicity corrects the interpretation; no new numerical run needed to propagate an empty set. Do not claim stronger t58/t59 for w<required_start.
Complete exact results:
m=14,t56: initial short-pair matches0 (w0).
m=16,t56: initial0.
m=17,t56: initial0.
m=18,t58: initial0, applies w>=2.
m=19,t58: initial19, next0, applies w>=2.
m=18,t59: initial5, next0, applies w>=4.
m=19,t59: initial126,next0, applies w>=4.
No cap in these cases. Largest intermediate short path bank405467; exact state matches, not a local UNSAT claim without physical bridge. Consequently the paired end lower claims in section1 apply. Combine with earlier exact literal palette U=(X+e)/5, e=(8,4,8,4,6) ordered (1,4),(2,4),(4,1),(4,2),(4,4). Residue arithmetic: X mod5 respectively2,1,2,1,4. For (2,4)/(4,2), ceil(X/5) already equals U; min14..17 possible new widths14/17; if min>=18 prior theorem. For (4,4) at min19, ceil((X+2)/5)=U; larger min prior. For (1,4) at min21 other>=24, asym h3w4 suffices; larger min prior. Exact formula as section1. No need assume any actual optimum periodic.
Native rectangle-orf-q3-paired-existing-20261209 output SHA 84b152858f5faaeb9d8a6241bcfe1fdadbf17ef909dd6c3432600887ba6f2890. Actual pinned q3 bank SHA920db3e90eaf8e420df5843daef8e3954f297980032219e1223ac9c0b3e90498, q3 potential SHA2a87d05544bbe4b9dafed6918d0bac132deb40480d9a0224b43adc87193f1f03. Sources programs/2026-12-09-rectangle-orf-q3-{asymmetric,paired-existing}.py. Native results PASS/INDEXED.


---

Let A be the closed-neighborhood matrix, gamma(q)=min 1^T f over integral f>=0 with Af>=q1, and rho be the fractional optimum at q=1. Choose rational strictly complementary optimal primal v and dual y (existence by LP strict complementarity and rationality). I={i:y_i>0}, J={j:v_j>0}={j:(A^T y)_j=1}. Hence Av=1 on I, Av>1 outside I. Write M=A[I,J], b=1. The subgroup {q in Z:q b belongs to M Z^J} is g Z for a positive g: clearing denominators of v provides a positive member. Smith normal form U M V=S gives g=lcm of denominators of (Ub)_i/S_ii over nonzero diagonal entries (remaining coordinates of Ub vanish). A signed integer solution M u=g b plus modular row certificates proves the value exactly. Any integral zero-gap cover must have q divisible by g, by complementary slackness. In particular g is a multiple of denominator(rho) and divides any feasible zero-gap demand.

Stronger exact eventual law. Put s=(Af-q1)_I, t=f_{J^c}, lambda_j=1-(A^T y)_j>0 outside J. Gap delta=gamma(q)-q rho is the minimum weighted cost y_I^T s+lambda^T t, subject to integral nonnegative f and active equation M f_J=q b+s-A[I,J^c]t. Rounding qv upward gives gap <=N=mn, so only finitely many nonnegative integer (s,t) of cost <=N need be considered, since all their coefficients are strictly positive. For each q residue r mod g, minimize this cost over those patterns for which the active equation has a SIGNED integral solution at q=r. At least one exists by rounding r v (also q=0). Signed solvability depends only on q mod g. Every actual optimal cover contributes such a pattern, giving a lower bound.

For sufficiency let d clear the denominators of v and w=d v_J. For every residue a mod d choose a minimizing pattern for r=a mod g and a signed integral solution z at q=a, obtained by integer lattice solving. Adding k w changes q to a+kd, maintains all active equations and fixed s,t, makes each coordinate in J nonnegative (w_j>0) and each inactive row slack nonnegative eventually (A[I^c,J]w-d1>0). Explicit ceilings give finite k for every residue, so max(a+kd) is an effective cutoff. The residue cost is attained thereafter. This gives exact eventual values of delta, not merely an upper bound on a possible period, and a finite exact prefix by integer optimization. Zero gap occurs eventually exactly at multiples of g. Any positive eventual period of delta must preserve those zeros, hence be a multiple of g. Therefore g is the LEAST eventual period. No assertion that this is a cheap uniform closed formula in m,n; the lattice/slack algorithm is exact for each fixed rectangle.

## Evaluated exact subfamilies
q>=3 throughout. Transposition also valid. Brackets mean indicator.
- 3x3: ceil(5q/2), g=2.
- 3x5: 4q, g=1.
- 4x8: 8q, g=1.
- 5x6: ceil(22q/3), g=3.
- 5x7: ceil(17q/2)+[q=2 mod 4], g=4.
- 5x9: ceil(32q/3)+[q=4], g=3.
- 6x6: ceil(35q/4)+[q=4 mod 8], g=8.
- 7x7: ceil(23q/2)+[q in {3,4,6,10,12,14,18,20,22,26,30,34,38,46}], g=2.

Lower bounds use exact LP dual, modular obstructions to zero gap, and the two finite exception UNSAT certificates. Upper bounds use literal seed vectors checked on the actual grid, propagated by addition of a zero-gap ray. For 5x9 q=3,5,6,7 give the needed tail residues using seeds at 2,3,7 and period 3, with q=4 separately exact 44. For 6x6 seeds 2..9 and period 8 cover the whole requested demand. For 7x7 even q=2..46 exact active-face RREF enumeration uses three free coordinates, exhaustive in [0,q] because clipping f to q preserves feasibility; verified positive gap witness where zero-gap infeasible. Odd q>=5 via seeds 5,7,9,11 and period 8. Even q>=48 via seeds 8,28,42,54 and period 8. q=3 optimum 36 by independently checked UNSAT at 35 and literal witness. At 5x9 q=4 optimum 44 by UNSAT at 43 and literal witness. The finite prefix exceptional set is not inferred from periodicity alone. 6x8: rho=56/5, g=15, full formula not evaluated.

Previous arbitrary optimal-vertex demand period 238 on 7x7 is replaced by exact least eventual period 2; 119-fold smaller period, not measured runtime. Denominator of rho alone is insufficient (5x7,6x6,6x8). This general classification extends the earlier cone period argument, not a claim that every rectangle's numeric formula has been evaluated.


---

## Theorem
Let gamma(q) be the minimum mass of a nonnegative integer function f on P6 x P8 with every actual closed-neighborhood sum >=q. Put r=q mod15 and
 b=(0,4,3,7,6,5,4,3,2,6,5,4,3,7,6).
Then
 gamma(q)=(56q+b_r)/5 + [q=8 or q=15].
This includes q=8 ->91 and q=15 ->169. The eventual gap period is exactly 15; no eventual extrapolation is used for the finite exceptions.

## Exact lower, finite reachability and original bridge
Reuse the rational optimal face in demand-families-LEAST-DEMAND-PERIOD-20261207.md (frozen prior certificate). Write A for the literal 48x48 closed-neighborhood matrix, y for five times the rational dual, sum(y)=56, A^T y<=5, and v for a feasible rational primal of mass 56/5. Both are checked exactly in the new producer. I=positive y rows, J=tight dual columns, K=remaining columns, each of I,J has44 elements. Define s=(Af-q1)_I and t=f_K. Every actual integer solution has s,t nonnegative integral and M f_J=q1+B(s,t), M=A[I,J], B=[Id,-A[I,K]]. The exact scaled gap is 5 mass(f)-56q=y_I^T s+(5-A^Ty)_K^T t, with all 48 coefficients 1 or2.

The four integer rows T in the new producer satisfy T M=0 in G=Z/2 x Z/30 x Z x Z (checked on every column, no Smith sufficiency needed). Hence every actual gap pattern must have group signature -q T1. The target signatures have period15 and are pairwise distinct for residues0..14. Starting at the zero element with cost0, add each of the48 signatures of TB at its cost1 or2. By induction on cost, every nonnegative integral slack pattern of cost<=7 appears at its exact cost and nothing else; order does not matter. Exact reachable counts at costs0..7 are 1,24,228,808,1770,3116,4846,6960. The first occurrence of each target is exactly the listed b_r. Since all b_r<=7 and nonnegative cost, every actual original cover has gap at least b_r (a relaxation lower, no false assumption that signed solvability implies feasibility). Matching literal covers below prove tightness except for the two finite demands.

## Exact finite exceptions
At q=8 and15, the only candidate costs at the lower are90 and168. Enumerate every multiset of columns at exact minimal gap and target signature: respectively2 and1 patterns. Solve the actual 44-equation system in f_J by exact rational row reduction; rank42, two free coordinates. Every minimum cover has f_j<=q: truncating any larger coordinate to q preserves every actual receiver and lowers mass. Therefore enumerate both free coordinates in [0,q] exhaustively; exact pivot solutions, integrality, active equations and all 48 original receiver equations checked. Counts: 162 and256 free assignments; four integral assignments each, no feasible cover. Mass is integer; hence each lower increases by one. Literal mass91 and169 covers attain these values.

## All demands, not sampled interpolation
The 32 stored literal seed covers are checked by physical cross sums, nonnegativity and exact mass. A zero-gap cover w at demand30 has mass336. Adding k*w raises demand by30k and mass by336k, preserving feasibility and the gap. For residues0..29 mod30, exact initial seeds are q=r for r=3..29 except8,15; also q=30,1,32,38,45 for residues0,1,2,8,15. Every omitted lower demand is below3 or one of the independently enumerated exceptions8,15. Therefore every q>=3 has a matching cover. Since b_r has exactly one zero per fifteen consecutive residues, the least eventual gap period is15. Transposition is literal graph isomorphism.


---

## 1. Analytic obstruction for every length, not a density subsequence
Let s_j be sum of the two outer weights, b_j middle weight, with zero ghosts at j=0,n+1. For a feasible nonnegative real or integer assignment define
u_j=s_(j-1)+s_j+s_(j+1)+2b_j-2q>=0,
v_j=b_(j-1)+b_j+b_(j+1)+s_j-q>=0.
The recurrence determines the next column from the preceding two, q and excesses. For every n>=17:
2b_17+1397b_2+567b_8 = -2q + sum_(j=1..16)(A_j u_j+B_j v_j).
A=(-612,144,-288,259,94,-15,-294,156,-82,44,-24,12,-6,4,-2,0).
B=(468,756,-115,-65,-338,215,153,220,-118,62,-32,18,-10,4,-2,2).
Proof: substitute definitions; each s_j coefficient vanishes except possible ghost s_0=0, b coefficients at 2,8,17 are 1397,567,2, other non-ghost coefficients zero; q coefficient vanishes. Independent integer direct expansion in native checker. Since max(A_j/2,B_j)=756 and weights/excess nonnegative, sum_(j<=16)(2u_j+v_j)>=q/378. Thus no perfect (all closed-cross loads exactly q) open assignment for ANY n>=17, q>0, even real, including q divisible by strip zero-gap divisor7. Mirror gives identical last16 bound; for n>=32 they are disjoint, total W=sum(2u+v)>=q/189. Exact weighted balance:
7 mass=5qn+W+2(s_1+s_n)+b_1+b_n.
Consequently gamma_q(3,n)>=ceil(5qn/7+q/2646) for n>=17, improved to ceil(5qn/7+q/1323) for n>=32 (integer W permits rounding each end separately). These are uniform necessary bounds, not asserted stronger than every earlier bound. Previous resonance obstruction at positive-density lengths is strengthened on this width. This is a finite boundary cost, NOT proof of a positive asymptotic slope gap or positive integrality gap.

## 2. Complete perfect branch, all n and q for width three
For 3<=n<=16 solve the two folded equalities with zero ghosts by exact rational elimination. The 2n by 2n system is nonsingular at all fourteen sizes; result JSON stores each coordinate. With q=1 nonnegativity holds iff n=4,5,14; denominators of their folded vectors respectively 3,2,9. The other lengths have a strictly negative coordinate. Independent elimination (not first-column recurrence) verified the entire finite complement; Section 1 covers all n>=17. Real perfect covers exist exactly at n=4,5,14; take equal outer rows. For integers, necessity of divisibility by the folded denominator follows by uniqueness. Sufficiency follows from existing width-three alternating odd-column lift: each consecutive triple has discrepancy at most1; its s sum is even when outer folded equality holds, so discrepancy is zero. Literal physical seeds checked at q=3,2,9 respectively. Hence for integer q>=1, perfect iff (n=4 and 3|q) OR (n=5 and 2|q) OR (n=14 and 9|q). Transpose allowed. Perfect covers are only a sufficient optimum route; no inference that nonperfect covers have strictly positive LP integrality gap.

## 3. Exact unrestricted optimum on 3x14 for every original demand
gamma_q(P3 square P14)=ceil(94q/9)+[q=6 or q=11], all integers q>=3.
For q=9 take folded s=(5,5,8,5,3,4,7,7,4,3,5,8,5,5), b=(4,0,0,1,3,2,0,0,2,3,1,0,0,4). Folded equalities hold; lift gives a literal perfect integral assignment of mass94. Scaling by 1/9 provides a fractional feasible dual as well as primal, since the original closed-neighborhood matrix is symmetric. Hence gamma_q>=ceil(94q/9).
Exact earlier seed values at q=3..10 respectively 32,42,53,64,74,84,94,105 (reuse demand-families-ALL-LENGTH-12-FAMILIES-20261208.md). New exact all-state folded DP at q11,15,20 gives respectively 116,157,209 with literal physical witnesses. Alternate suffix implementation matched every full transition, independent literal orthant checks, terminal zero ghost, clipping at q justified, exact reflection lift. q11 exceeds ceiling115 by1; q6 exceeds ceiling63 by1. q15 and q20 attain ceiling and start residues6 and2 respectively. Every residue modulo9 has a ceiling-attaining base in {3,4,5,7,8,9,10,15,20}. Adding k copies of the q9 perfect assignment preserves feasibility and adds94k; dual ceiling increases by precisely94k. These bases cover every q>=3 except q6 and q11, already exactly settled. No further demand computation on this rectangle is necessary. Least eventual additive demand period9 follows from reduced denominator94/9. Formula by transpose. Prior nine all-demand evaluated rectangles retained; this is a tenth. No extrapolation to other lengths or widths.


---

| m x n | rho | correction +1 |
|---|---|---|
|3x4|10/3|none|
|3x6|14/3|none|
|3x7|27/5|none|
|3x8|92/15|q=7 mod 15|
|3x9|48/7|q=7 mod 14|
|3x10|68/9|q=7 mod 9|
|3x11|33/4|q=4 mod 8|
|4x4|4|none|
|4x5|58/11|none|
|5x5|69/11|q=7 mod 11|
|5x12|14|q=1,2 mod 3|
|4x6|176/29|q=12,13,14 mod 29|
|4x7|214/31|q=21 mod 31|

Proof: A is literal closed-neighborhood matrix. Exact rational dual y>=0, A^T y<=1, rho=sum y, and feasible integer ray f_d of mass d*rho certify fractional slope and addition by demand d. I={i:y_i>0}, J={j:(A^T y)_j=1}, M=A[I,J]. Smith rows R annihilate M modulo their respective moduli, verified directly. For any feasible integer f put s=(Af-q1)_I>=0 and t=f[outside J]>=0. In G=product Z/mod, qb=sum_i(-R_i)s_i+sum_j R A[I,j]t_j, b=R1. With D=lcm denominators(y), exact identity D(sum f-q*rho)=sum_i D*y_i*s_i+sum_j D*(1-(A^T y)_j)*t_j. The finite Cayley graph uses those signatures and costs; repeated signatures keep their minimum cost. Potential p satisfies p(0)=0 and every directed edge inequality p(z+signature)<=p(z)+cost on the reachable subgroup. These exact integer inequalities prove the lower ceil(q*rho+p(qb)/D). Omitted nonmodular equations only relax the lower. d is divisible by order(b), so this lower adds d*rho after every d. For all representatives q=3..d+2, literal integral primal seeds of matching mass or frozen previously exact recurrence values establish upper. Add copies of f_d for all later demands. No MILP negative status used. The output contains dual, ray, modular rows, potentials and seed bank; first batch 11 exact rows, second 2 exact. Existing 10 all-demand families preserved, now 23 explicitly evaluated. RECT2 unchanged (already complete); arbitrary RECTQ width/length/demand remains OPEN.


---

## Proof and explicit completeness
Use exact prior fractional dual y, active I, tight J, integer zero-gap ray f_d, and modular quotient potential. For an original feasible f at the projected lower L(q), put s=(Af-q1)_I and t=f[outside J]. All variables are nonnegative integral. Exact dual mass identity fixes weighted cost B=D*(L(q)-q*rho), D clears denominators. Every positive weight is integral and strictly positive. Write M=A[I,J], b=1, actual active RHS q*b+sum(c_i z_i), with c_i=e_i for active slack and c_i=-A[I,j] for outside-support weight. The previous projection imposes sum(-R c_i)z_i= q R b modulo moduli, but not all zero Smith rows. Recover full integer normal form U M V=S, including exact zero-row equations, and require divisibility of every nonzero Smith coordinate. These are necessary and sufficient for signed integrality. Rank and original free-coordinate dimensions are checked; all these cases have at most two free physical coordinates.

Enumerate every nonnegative pattern z of exact cost B using suffix unbounded-cost representability, existing modular potential for the residual signature, and per-cost min/max bounds for exact left-null rows. Every prune is necessary: remaining cost must be achievable by suffix variables; every remaining word costs at least its modular potential; its free-row coefficients per unit cost lie between suffix extrema. No cap reached in any retained row. Empty signed pattern census rules out L(q) for every q in that residue: ray d shifts RHS by an integer image, so signed compatibility and B are invariant. A literal base witness of mass L(q)+1 plus f_d proves exact +1 forever. 15 newly excluded whole residues across 3x13,4x9,4x11,4x14,4x15,7x8.

For nonempty signed patterns, direct exact RREF on the original active equations reduces to <=2 original free coordinates in [0,q]. Enumerate all such integer choices, solve pivot equations rationally and check actual closed neighborhoods and bounds. Clipping any weight to q preserves feasibility; at mass L(q) clipping below L(q) would contradict its certified lower. Thus no missing solutions. For finite exceptions prove every smaller demand in its progression cannot attain L(q), and add d-ray to the literal base L(q)+1 witness. First matching literal L(q) seed gives the entire remaining tail. For 3x15 new first matching demands 56 (residue5),40 (residue6),48 (residue14),32 (residue15); finite exceptions exactly 4,5,6,7,14,15,22,23,31,39. For 5x13 q12 fails, q30 matches. For 7x8 q5 fails, q18 matches. Prior exact prefix q3 on 4x15 retained. Union of previous matching seeds and new proofs covers every representative q=3..d+2 and all successors; no demand interpolation.

Independent replay reconstructs exact physical A, rational dual, modular row annihilation, potential inequalities, and ray, using direct left nullspace rather than Smith and multiset enumeration (one chosen nonzero unit at a time), ordinary unbounded coin recurrence instead of bitset doubling, direct augmented RREF for finite exclusions, and literal seed checks. All 21 selected exception replays (including one already exact prefix DP exception) match; 1,306,639 independent enumeration nodes (sum from replay JSON; exact count may be recomputed). No numerical solver infeasibility used. Original DP witness stage supplied exact small-prefix values with full vector comparisons and literal physical witnesses, and modular-tightened MILP only proposed upper witnesses.


---

## 5x18
Use symmetric rational LP orbit compression (27 orbits, primal and dual checked on literal 90-vertex A). rho=62/3, rational dual denominator D=489, I positive dual rows, J tight columns, 84x86 M rank84. Literal q3 cover mass62 is zero-gap ray. For active excess s>=0 and outside-support weights t>=0, dual identity fixes cost B=D*(cap-q*rho), active RHS q*1+s-A[I,Jc]t. Integer matrix U from exact inverse of HNF basis has U*M divisible by d=16137 and 3*U*1 divisible by d. Therefore integer solutions at ceiling demand in each nonzero mod3 residue require one of all nonnegative cost patterns of budget B=163 or326, respectively. Complete exact multiset enumeration at q4/q5 gives 0 and3288 patterns; none satisfies modular membership. This proves +1 lower at every q in these residues, not just finite q. Literal seeds q2 mass43, q3 mass62, q4 mass84 (exact deficit frontier 71577 states and separately validated upper) cover all q>=3 by adding q3 ray. q1 exact23 not needed for this proof. Independent replay recomputed exact dual, original annihilator and entire pattern census (0,3288), validated three literal seeds. Period3 least eventual since fractional slope denominator3.

## 8x8
Symmetric exact orbit LP (10 orbits) yields positive dual y and literal integer ray f27 with Af27=27*1, mass400, positive weights. Original A invertible, X A=8721 I verified exactly. For column vectors f_j and rhs r_j=q1+e_j, e>=0, recurrence f_{j+1}=r_j-B f_j-f_{j-1} with B=I+path adjacency, zero ghosts. Define P0=0,P1=I,P_{j+1}=-B P_j-P_{j-1}. Last ghost condition P9 f1+sum P_(9-j) r_j=0. Smith transform of 8x8 P9 (not large 64x64) yields invariant factors 3,3,51,8721, finite group of 4002939 states. Explicit R in physical row-major order annihilates A modulo those factors, base b=R1 with 27b=0. Necessity for actual e: sum(-R_i)e_i=q b. Exact cost identity 27 mass-400q=sum(27y_i)e_i. Positive weights 1..13, each generator physical slack unit. Full integer potential d from Dial algorithm, d(0)=0, every one of 256188096 directed edges satisfies d(z+g_i)<=d(z)+w_i. Thus cap lower L(q)=(400q+d(qb))/27. Target costs q mod27:
[0,32,37,15,20,25,30,35,40,18,23,28,33,38,43,21,26,31,36,14,19,24,29,34,12,44,22].
Independent tensor translation replay checks every edge (not producer index arithmetic), original R*A, dual and literal ray. For each q=3..29, reconstruct candidate minimal-cost physical slack words by residual potential; along a shortest word every residual potential equals remaining budget. Exact inverse gives physical f. All representatives except3 attained at base; q3 first attainable at30. Independent complete multiset census at cost15 (no potential pruning) enumerates 122396 patterns, exactly4 satisfy modular condition, every signed inverse has a negative coordinate. Literal q3 mass46 verifies correction+1; q30 mass L(30) and 27-ray cover its remaining tail. All27 residue representatives have actual matching seeds and no unknown prefix. The displayed correction set is calculated directly from costs, not inferred from examples. Least eventual period27 by fractional denominator. No numeric infeasibility used.


---

## Theorem and original domain
For every m,n>=3 and every integer q>=0 the following finite bank, depending only on the rectangle, yields the exact integer closed-cross covering optimum, all exceptional attainment thresholds, and matching physical witnesses. No unknown finite-prefix optimum occurs in the formula. This strengthens demand-two-demand-families-CORNER-STRIP-PERIOD-20261207.md and demand-families-LEAST-DEMAND-PERIOD-20261207.md. It is a structural formula on the full domain, not an evaluated elementary law in both dimensions.

## Explicit rays and fundamental seeds
N=mn. A is the original symmetric closed-cross matrix. Clipping a feasible nonnegative integer vector f to q is safe: a receiver affected by clipping receives at least q from that source alone; otherwise its sum is unchanged. For q=0 the minimum is 0.

P={x in [0,1]^N : Ax>=1} is full-dimensional (the all-3/4 vector is strictly feasible for original rectangles). Compute its vertices by taking all N independent rows of [I;-I;A], with RHS [0;-1;1], solving by Cramer's rule, and retaining feasible vertices. For each v let d_v be its least positive denominator, r_v=(d_v,d_v*v). These primitive rays generate exactly the clipped feasible real cone K={(q,f): q>=0, 0<=f<=q, Af>=q*1}. At q=0 only zero occurs.

Compute rho=min_v sum(v), select an optimal ray r_*=(d,d*v_*), e.g. one of smallest optimal denominator. Write Q(z) for demand coordinate, M(z) for sum of the remaining coordinates, G(z)=M(z)-rho*Q(z)>=0 on K.

For every nonsingular square matrix R of N+1 distinct primitive ray columns put D=|det R|. Enumerate h in {0,...,D-1}^(N+1) with Rh=0 mod D. Then z=Rh/D is an integral feasible cone point. These are exactly the integer points of R[0,1)^(N+1): Cramer's rule gives coefficients with denominator dividing D. An equivalent smaller enumeration generates the residue group from columns of D*R^(-1) modulo D; the group has D elements by the index of the lattice R Z^(N+1). Take the union of these fundamental seeds.

For each seed z and every multiset of at most d-1 primitive rays, form a=z+sum(r_i). Record (Q(a),G(a)) with literal witness a. In each residue class modulo d retain the Pareto bank B_r: delete a pair dominated by a pair with no greater demand threshold and no greater gap, keeping one representative of exact duplicates. The thresholds increase and gaps strictly decrease within each bank.

## Exact formula, including finite exceptions
For every original q:
gamma_q(P_m square P_n)=rho*q + min { g : (t,g) in B_(q mod d), t<=q }.

Upper: for the minimizing literal seed a at t, add (q-t)/d copies of r_*. This is an integral clipped feasible cover of demand q and exactly the displayed mass.

Lower/completeness: take any clipped optimal (q,f). Convex Caratheodory applied to f/q expresses it using at most N+1 affinely independent vertices (q=0 trivial). Extend their independent rays to N+1 if necessary, with coefficient zero, since P is full-dimensional. Thus (q,f)=R lambda for nonnegative lambda. Subtract the integer parts of coefficients: the remaining integral z=R frac(lambda) is one of the fundamental seeds. Consider the multiset of integer ray copies. If it contains at least d copies, order any d of them and take their d+1 prefix sums of positive demands modulo d. Two are equal; their nonempty intervening block has total demand k*d for k>=1. Remove that block, replacing it by k copies of r_*. This preserves feasibility and demand, and never increases mass since all ray gaps are nonnegative. Keep the replacement copies separate; the original multiset strictly shrinks. Repeat until fewer than d original copies remain. The resulting cover is one of the bank seeds plus optimal-ray copies, so its mass is no larger than the original optimum. Pareto deletion cannot increase this minimum. Together with the upper argument this proves exact equality.

Every residue r=0,...,d-1 has a seed at t=r (apply the proof to an optimum at q=r). Therefore the displayed minimum never has an empty admissible set.

## Explicit period, cutoff, and exceptional thresholds
Let B=max_v d_v (the previous Hadamard bound B<=floor(sqrt(5^N)) applies to the selected independent active rows). Fundamental seed demand is <(N+1)B, extra multiset demand <=(d-1)B, hence every threshold is <(N+d)B. The bound is consistent with the earlier explicit period cutoff; unlike the earlier formula all finite-prefix constants here are constructed by determinants and bounded arithmetic, not left as gamma(q0).

Let terminal gap g_r=min{g:(t,g) in B_r}. Then eventually gamma_q=rho*q+g_(q mod d). The least eventual additive period is the smallest divisor of d preserving the terminal gap vector. For the selected period d, the last strict threshold t_r in each residue determines the last failure of gamma_(q+d)=gamma_q+rho*d at q=t_r-d if t_r>r. Thus its minimal nonnegative recurrence onset is max(0,1+max{t_r-d:t_r>r}), with onset zero for the empty set. These are exact finite computable quantities. No assumption of initial attainment of the terminal gap, positivity of a signed strip gap, or evaluation of a particular q-specific integer program is needed.
