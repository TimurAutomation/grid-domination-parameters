# Mathematical proof source

Intermediate lemmas; consult the final statement in the article for the full selected domain.

## Result
For an even torus of width m>=10 and length n>=6, if the actual signal set S contains both a full row and an empty row, the excess Delta=|T|-mn/8 satisfies
    17280 Delta >= 1235 m.
This is a conditional bound, not an unconditional bound for arbitrary covers. In particular Delta=1 is impossible at m>=14. Transposition is allowed.

Combine with the already derived no-full branch exclusion in torus-SPAN-PHASE-TENSION-20261210.md:
- a=9, n divisible by 4, n>=48: gamma_d(C_(2a) x C_n)>=an/4+2.
- a=7, n divisible by 4, n>=56: same lower bound.
Retain all prior a>=11 results. Matching literal constructions from torus-THREE-BLOCK-STRIP-SPLICE-20261206.md and torus-THREE-ADJACENT-SEAMS-20261209.md give new exact values:
18x48=110; 14x56=100; 14x60=107; 18x56=128; 18x60=137.
Second affine family is exact for every odd a>=3 except a=7. No assertion for the remaining 14x40 [71,72], nor for the general bivariate law.

## What was transferred

## Exact gauge and joint state
Use the frozen cut certificate torus-CUT-AFFINE-FIRST-EXACT-20261209.md and the phase argument torus-SPAN-PHASE-TENSION-20261210.md. S=N(B) union H_B; s(v) counts selected open neighbours. On an S-full or S-empty row the positive signals alternate with checkerboard parity, and a selected vertex cannot lie on the positive parity (its opposite-parity neighbours would be positive).
Align the star at (x,y) with the square at (x-1,y-1). The nonnegative star slack is 720 pop(central)-360+corner sum; the raw square charge is minus corner sum and is at least 20 times its inner cut edges. These two charges sum over all actual x,y to exactly 2880 Delta, by the frozen cancellation identity. Each anchor x carries all its y terms. Thus the anchor energies partition the gauge, without double counting.

A single anchor has four internal columns, six support rows, 20 internal bits and four possible exterior bits. The outer support rows use only the middle two columns. Its five-row state appends the sixth row; the parity bit flips. Enumerate all actual internal patterns, checking original domination at the four central receivers, evaluating the frozen charge and minimizing only over exterior bits not fixed by the state. In a group of k adjacent anchors retain a single common five-row word of width k+3. Every overlapping internal bit is identical. Known exterior bits are supplied from that same word; only genuinely unknown exterior bits are minimized. Both phase endpoints require the known signals on the common middle row to match the actual full/empty phase (unknown outside neighbours can only relax a missing positive signal), and selected bits must avoid the positive parity. Phase is shared, with the offset parity shift for each anchor.

Every physical group on a torus gives a closed state walk of length n, through BOTH simultaneous phase sets; its relaxation cost is at most its actual charge. The projected cost on a smaller contiguous subgroup is at most the corresponding portion of the larger charge. We do not assume that locally minimized exterior assignments fit together or that a relaxed closed walk is a physical cover. A relaxed obstruction therefore excludes every actual cover, regardless of n. The width restriction ensures distinct internal columns for k<=6.

## Complete finite reduction
Prior exact directed single-anchor phase cost is >=42, in either direction by phase relabeling. Hence a closed walk visiting both phases costs >=84, and a directed group transition costs >=42k.
Let M_j denote the already certified lower bound for j adjacent anchors, M_0=0. When testing a closed k-group of cost <=B, individual anchor i (0-based) costs <= b_i=B-M_i-M_(k-1-i), by the two disjoint complementary subgroups. On each projected single-anchor state z, exact nonnegative shortest distances from and to full/empty phase sets F,E must satisfy:
    dF_from(z)+dF_to(z)<=b_i;
    dE_from(z)+dE_to(z)<=b_i;
    min(dF_from(z)+dE_to(z),dE_from(z)+dF_to(z))+42<=b_i.
These hold by splitting a physical cyclic walk at z and its phase visits; the complementary phase arc costs at least 42. For an edge u->v of cost w use the corresponding from-distance at u, plus w, plus to-distance at v. Distances are exact Dijkstra distances, truncated only at the tested upper budget; missing distances cannot meet the inequalities.

Enumerate every common state from the admitted single-anchor states: extend a four-column five-row word by one physical column (32 choices) at each step, checking its overlapping projection, and retain every compatible word. Edges shift one row, append one row, flip parity, enforce the individual necessary edge constraints, and evaluate the sum of the joint anchor costs with known exterior bits. Repeat the phase-distance filter on the joint graph with budget B and complementary directed cost 42k. This is a necessary filter, not an inference from samples. Zero remaining states excludes all closed walks of cost <=B. Otherwise contract zero-cost SCCs (each internal connection is realizable by a zero-charge path), run shortest closed-walk search at every full-phase SCC with a flag for visiting an empty-phase SCC, and require return to the SAME root. An early exit is permitted only at an already proved lower bound. No length cap is imposed.

| k | budget B | individual caps | joint states | edges | filtered states | lower bound |
|---|---:|---|---:|---:|---:|---:|
|1|160|160|—|—|548|84 exact|
|2|320|236,236|4766|7972|156|268 exact|
|3|480|212,312,212|9244|13148|0|>=481|
|3|617|349,449,349|40492|102580|400|542 exact|
|4|822|280,470,470,280|82906|183818|364|774 exact|
|5|1028|254,402,492,402,254|208444|420260|168|988 exact|
|6|1234|246,376,424,424,376,246|637110|1153300|0|>=1235|

For the last row, the complementary charges are 988,858,810,810,858,988 respectively. Every six-anchor group containing both phases has integer charge >=1235. Sum over the m cyclic starts: each actual anchor term occurs exactly six times. Thus 6*2880 Delta>=1235m. This avoids any assumption that six divides m. At m=14, 17290>17280; at m=18 the contradiction is stronger. The 3-anchor bound alone already excludes Delta=1 at m>=16.

## Remaining 14x40
No-full branch remains: one planar component with no remote anchor, span l>=24, d+l<=36, C>=38; or one spanning component, possibly with a planar component. Earlier excluded branches are not reopened. The final direct joint SAT test has original receiver clauses, actual signal ORs, cardinality <=71, C<=72, 2O+X<=44 and the necessary geometry of each residual branch. Both planar and spanning calls ended UNKNOWN (exit124; 30-second/150000-conflict bounds). Neither is an exclusion, nor a witness. Initial pre-run shared-input binding was corrected; the two actual recorded executions are the only attempted solves. Do not retry the same SAT formulation as discovery. Next derive a complete joint geometric complement using actual cut/waste and shared witness budgets; retain general conditional phase theorem.  unchanged this pass.

