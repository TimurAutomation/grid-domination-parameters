# Exact torus widths five through eight

The proofs below use the original disjunctive domination predicate in the article. The five-column receiver tests use distinct vertices for the stated lengths. The finite computations are exact supporting arguments and are not extrapolations. The related literature is cited in the article.

## Width 5

For every n>=5, g(5,n)=(2n+d[n mod 15])/3, where d=[0,4,2,3,4,2,3,1,2,3,1,2,3,4,2].

### 1. Exact graph and lower potential
For m,n>=5, a set of distinct selected vertices is a disjunctive dominating set iff every receiver has clipped (3,2) signal at least2. Here each tower contributes2 at distance0 or1, 1 at distance2, zero farther. For C5 square Cn (n>=5), distance is sum of cyclic coordinate distances. Five nearby columns at offsets -2,-1,0,1,2 are distinct even at n=5. For column counts x_j, summing its five receiver signals gives the necessary exact inequality
  x_(j-2)+4 x_(j-1)+8 x_j+4 x_(j+1)+x_(j+2) >=10.
The coefficients are the per-tower sums over the receiver column. This is the source column inequality at m=5, alterrecordedly obtained directly from the clipped weights.

Construct the relaxed count graph on 6^4=1296 states (a,b,c,d), counts between 0 and5. For every tuple (a,b,c,d,e) satisfying the displayed inequality, include edge (a,b,c,d)->(b,c,d,e) of cost 3c-2. There are7687 edges. Every actual torus of length n induces a closed walk of length n, total cost s=3|T|-2n. The integer potential P computed by relaxation from a zero super-source satisfies P[v]<=P[u]+cost(u,v) for EVERY count edge (explicitly checked). Therefore all reduced edge costs cost+P[u]-P[v] are nonnegative integers. Potentials telescope on a closed walk, so s>=0 and gamma>=ceil(2n/3). This step alone is insufficient: it permits extra count sequences that cannot be realized by actual row masks. The two replay modes use different exact potential relaxation orders and the same final inequality check.

We only need to exclude s<d[r] for r=n mod15. Since all d[r]<=4, any such s is an integer 0..3. For each reduced count edge u->v of cost c<=3, retain it iff v can return to u with cost<=3-c. The program computes bounded shortest distances by exact nonnegative integer Dijkstra, exploring all outgoing affordable edges. Every edge of any closed walk of total cost<=3 satisfies this necessary test, because its remaining cyclic path is a return path with the remaining cost. This retains65 count edges; NO cheap real torus can be deleted by the relaxation.

### 2. Exact mask graph and zero-defect phases
A column mask M in0..31 represents exactly five bits, one per row. Lift each retained count edge to all five actual column masks with those counts. Include the transition (A,B,C,D)->(B,C,D,E) iff every receiver in the center column C has clipped signal>=2. Use the genuine cyclic row distance and the five column offsets, not quotient/Euclidean distance. The second mode independently derives the closed-form mask receiver sums and checks their equality with the distance tables for all masks/offsets. The resulting graph has4960 states and18380 edges. Edges inherit nonnegative count-reduced costs, telescoping along every closed walk. Any actual torus of slack<=3 gives such a closed walk; every closed mask walk of length>=5 corresponds to a valid torus word, by the four-mask overlap and all center tests.

In the zero-cost subgraph compute strongly connected components using complete forward finishing-order and reverse traversals (Kosaraju). Its only cyclic SCCs are four simple directed cycles of length15, 60 vertices in total. Every vertex of each such SCC has exactly one outgoing zero edge within the SCC. Thus every all-zero closed walk has length divisible by15. These 15-column phases are the exact zero-defect patterns, not merely convenient candidate lattices. Equality s=0 is possible iff n is a multiple of15. The critical set is invariant under row rotations/reflection: the verifier checks that both generating permutations map every edge to an equal-cost edge. There are six representatives of the critical vertices under row dihedral symmetry.

### 3. Complete obstruction for all nonzero slack below 4
A cheap closed walk either visits a critical vertex, or avoids them all.

A. Critical-rooted case: rotate the cyclic walk to start at a critical state u. For each of six row-dihedral representatives, start from (u,0,0) in the finite graph of (mask state, length mod15, accumulated reduced cost in0..3). Breadth-first traversal follows every edge that stays within the budget. It is exact reachability; every possible walk of slack<=3 is included because reduced costs are nonnegative. Returning to u with residue r and cost s is the necessary condition. The check explores308400 reachable triples across the six starts and computes the following minimum possible s, truncated at4 (4 means no feasible cost0..3):
  [0,4,2,3,4,2,3,1,2,3,1,2,3,4,2].
For r=0 the zero-length walk is allowed in the relaxation; this does not weaken any claimed lower. The actual nonzero 15-cycle gives the corresponding upper.

B. No critical vertex: delete all 60 critical vertices from the zero subgraph. Topological deletion verifies the remaining graph is acyclic, and its longest directed zero path has length5. In a closed walk avoiding critical vertices and of cost<=3, each positive edge costs at least1, so at most three such edges occur. Rotate to start with a positive edge. Each positive edge is followed by at most five zero edges until the next positive edge, including the final segment to the initial vertex. Hence the length is at most18. Exhaust every noncritical root with an outgoing positive edge to a noncritical vertex, using the checked row dihedral symmetry to reduce to265 roots. For each root initialize all such first edges, then iterate all successor states with total cost<=3 for lengths1..18. No visited-state heuristic omits paths, since each step stores the exact set of possible (state,cost) at that length. For actual n>=5 the only possible returned pairs are (5,2),(6,3),(8,2),(9,3),(12,3). Each satisfies s>=d[n mod15]. A zero-cost closed walk outside the critical set is impossible. Combining A and B proves s>=d[r] for all lengths, not merely tested n. If slack>=4 the lower is immediate because all d[r]<=4.

### 4. Matching constructions for every n>=5
The recorded exact evidence includes15 explicit feasible mask words, one of length n0=5+((r-5) mod15) for each residue r. Each has 3*popcount(word)-2*n0=d[r]. Each is checked directly by cyclic row AND cyclic column distances for every receiver. For each base word a cyclic rotation begins at a critical state. The evidence gives the corresponding length15 cycle word, cost10 towers, with exactly the same initial four-mask state. As two closed walks starting/ending at the same state can be concatenated, insert any number q>=0 of these 15-cycles before the base closed walk. Overlap of four consecutive masks is precisely the state identity, so all seam constraints remain true. The concatenated word has n=n0+15q and |T|=base_cost+10q. This proves matching upper for every n in every residue. The one-pump realization is additionally verified by true cyclic distances, a diagnostic of the concatenation lemma rather than its proof. For r=0 the word [0,1,2,0,8,16,0,2,4,0,16,1,0,4,8] supplies a concrete phase. The code rejects the empty-mask witness and the tempting 7n/10 lower (n=15 has10 towers); it proves the naive ceil(2n/3) formula false for n=13. Neither failed rival is retained as a theorem.

Thus Theorem 1 follows from the exact lower and matching constructive upper. All inputs are small integer states and weights; no solver's floating status or finite empirical periodicity is used in the proof. Two separate recorded runs reconstruct the finite graph, check all inequalities and reachability, agree on the residue law and the witnesses. They share the graph traversal code; this is algorithmic corroboration of geometry/potential, not fully independent formal or expert acceptance.

## Width 6

For every n>=5, g(6,n)=ceil(4n/5)+[n mod 10 in {1,5}].

### 1. Count relaxation, two-column compatibility, and exact potential

Represent each actual column by its six-bit mask, and its number of towers by x_j. For either central column, the exact clipped signal criterion is total >=2 at each of its six vertices, with weights2 at graph distance0 or1 and1 at distance2. Cyclic row distance, and offsets -2..2 in the column direction, give all contributing towers. For n>=5 these five columns are distinct. A six-column window covering two adjacent central columns may have repeated outer columns when n=5; treating them as independent is a relaxation, and every actual word still satisfies the tests.

Each central column implies the source count inequality x_(j-2)+4x_(j-1)+8x_j+4x_(j+1)+x_(j+2)>=12. Consider all 7^5 states of five consecutive counts 0..6. A six-tuple s=(a,b,c,d,e,f) induces edge u=(a,b,c,d,e) -> v=(b,c,d,e,f) with integer cost 5c-4, subject to both central count inequalities. For every actual torus, the cyclic sum of edge costs is 5|T|-4n.

The frozen integer potential P, length16807 and range[-12,0], is encoded in the certificate source. State index is sum_i s_i*7^i. The verifier visits every count tuple satisfying the two inequalities. The reduced cost 5c-4+P[u]-P[v] is nonnegative except for exactly nine tuples:
[[0, 1, 1, 0, 1, 3], [0, 2, 0, 1, 0, 2], [0, 2, 0, 1, 0, 3], [0, 2, 0, 1, 0, 4], [0, 2, 0, 1, 0, 5], [1, 2, 0, 0, 3, 0], [1, 2, 0, 1, 0, 2], [1, 2, 0, 1, 0, 3], [1, 2, 0, 1, 0, 4]]
For each of those nine tuples, enumerate EVERY six-column mask assignment with exactly these counts and check the actual signals of both central columns. All 38160 assignments fail. The two signal implementations (direct cyclic distance and derived mask formulas) agree; bitwise capped accumulation and scalar sums independently reject the assignments. Therefore no actual feasible torus contains an exceptional negative edge. Every real cyclic word has nonnegative reduced cost, and potential terms telescope. Thus 5|T|-4n>=0, giving ceil(4n/5). The numerical search that suggested P is not a premise; only its fully verified integer inequalities and the exhaustive exact exception check are used.

### 2. Equality and one-unit slack phases

All actual reduced costs are nonnegative integers. For a closed walk of total slack <=1 each edge has cost<=1 and admits a return path of cost at most 1 minus its cost. On the count graph retain only such edges, checked by exact bounded Dijkstra. This gives ten count edges; any real closed walk of slack<=1 survives. Lift those edges to all 75276 six-mask assignments with the required counts. Test both central columns exactly; independently compare bitwise and scalar predicates. The graph has 4980 mask states and 16302 edges. SCC reduction removes only states/edges unable to occur in a closed walk, leaving 2328 states and 8100 edges.

The zero-cost subgraph has exactly three cyclic SCCs, each a simple directed cycle of length10 (each member has exactly one outgoing zero edge within its SCC). Consequently every positive-length zero-cost closed walk has length divisible by10. If n=5 mod10, the lower ceil(4n/5)=4n/5 would have slack0 and is impossible.

A cost-one closed walk must contain exactly one edge of cost1. Rotate to start with that edge u->v. From state (v,1) check every reachable (mask state,length modulo10) along zero-cost edges, using exhaustive BFS. A return to (u,1) would mean a closed cost-one walk of length1 mod10. All 8052 cost-one edges and 8142 visited return states have been checked, without such a return. For n=1 mod10, the lower ceil(4n/5) has slack1 and is thus impossible. For these two residues, add one tower to the lower. All other residues need no additional obstruction.

### 3. Matching constructions for every length

The recorded exact evidence gives explicit cyclic masks for n=5 separately, and for each n=6..15. Each is directly checked using true cyclic row and column distances for EVERY receiver, and has exactly the theorem's tower count. The base n=5 has five towers. Every base of length6..15 has a cyclic rotation beginning at a state on a zero-cost critical 10-cycle. The proof log stores this rotated base and its pump word. The 10-cycle has eight towers, starts and ends at precisely the same five-mask state, and satisfies the actual two-central-column constraints.

For arbitrary n>=6 choose the representative n0 in {6,...,15} with n0 congruent to n modulo10 and n0<=n. (n0=n for 6..15.) Insert (n-n0)/10 copies of the corresponding zero-cost cycle in front of the base closed walk. State equality of five consecutive masks preserves every six-column test across seams, so the resulting cyclic word is feasible; each insertion increases n by10 and tower count by8. The verifier also directly checks a one-pump example for every base. The formula follows by matching the lower bound. This is not interpolation or an eventually periodic guess from small n.

## Width 7

For every n>=5, g(7,n)=n.

### 1. Physical column constraints and impossible count words
A column is a 7-bit mask A of selected vertices; x_j=|A_j|. For n>=5 all five columns at offsets -2..2 are distinct; lift periodically in the column direction. The clipped reception at row y is sum of min(2,max(0,3-distance)) over actual selected vertices, demand>=2, exactly the original disjunctive domination predicate. Summing over the seven receivers in a column gives the necessary count inequality
    x_(j-2)+4x_(j-1)+8x_j+4x_(j+1)+x_(j+2)>=14.
The coefficients are literal total contributions of one tower in the indicated column, with cyclic row distance on C7.

For five consecutive masks A,B,C,D,E, every receiver of C must be strong (selected or distance-one witness) or have two distinct weak witnesses. Given A,B,C,D, their signals leave either a receiver of signal0 (then no E can help enough), or a required bit set Q of receivers with signal1. E contributes precisely one to each same-row bit it contains, hence the extension is legal iff E contains Q. This is an exact physical window test. For a finite count word w of length l>=5, initialize all four-mask tuples with given counts. For each later count append every mask of that count that passes the central-column test; keep the last four masks. By induction the resulting set is exactly the projection of all compatible assignments, including all l-4 checked central columns. If empty, no original cover can contain the word, even across a periodic seam. The certificate records 178 forbidden words (83 of length6,91 length7,4 length8). Discovery used row-rotation symmetry; independent literal verifier starts with ALL tuples, no symmetry restriction, computes clipped signal by cyclic physical row distance in five-bit lanes (signal never overflows), and confirms all 178 are impossible. No completeness of the forbidden-word bank is needed: each forbidden word is rigorously necessary to avoid.

### 2. Finite automaton certificate, lower bound all n
The state catalogue consists of all 8^4 possible four-count suffixes and all longer proper prefixes of the forbidden words. There are exactly 4285 states. For a state s ending in a,b,c,d, append count e in 0..7 only when a+4b+8c+4d+e>=14 and no suffix of s+e is a forbidden word. New state is its longest suffix in the state catalogue. Give transition cost e-1.

Every actual cyclic feasible count word induces a closed walk of length n: at each phase take the longest catalogue suffix of its periodic history. If a new forbidden word or longer proper prefix ends at the new count, its preceding prefix (of length>=4) was a catalogue suffix before that count. Hence it is included in the old longest state and cannot be missed by the transition. Conversely the automaton is only a necessary relaxation, not claimed sufficient for physical coverage. Periodic histories are valid even for n=5..7 when longer forbidden words revisit a column: the physical lifted assignments still satisfy all five-column tests.

Frozen integer potential P on all states has range [-3,0]. Every one of 33702 allowed transitions s->t with appended count e satisfies
    e-1+P(s)-P(t)>=0.
All rows checked exactly, independent of discovery. Sum around the actual closed walk: potential cancels, leaving |T|-n>=0. This proves gamma_d>=n for every n>=5; no assumed monochromaticity, no upper cutoff on n. Preliminary one-column count relaxation had minimum mean10/11, and two-/three-column count relaxations admitted negative cycles at target1. Used actual impossible open-window count words and counterexample-guided suffix refinement instead of increasing the count-state length everywhere. The frozen bank suffices; no solver status or claimed minimality of bank is needed.

### 3. Exact upper for all lengths
Use exactly one selected vertex per column, row index in {0,...,6}. Explicit cyclic words for n=5,6,7,8 are respectively
  02514; 025204; 0246135; 02503514.
For n=9..17, respectively the following cyclic words:
  136240035
  1146240035
  14036240035
  104306240035
  1402526240035
  10436146240035
  114624036240035
  1043614036240035
  10430624036240035
Every n=9..17 word ends in the same four rows 0,0,3,5. Starting with that four-column state, append the listed row indices. Each transition covers every receiver in its middle column and returns to the identical state. Independent literal verifier checks every transition, including seams. For n>=9 write n=k+9t with unique k in 9..17, t>=0. Concatenate the length-k word and t copies of length9 word. This is a closed walk in the actual four-mask graph, so all original vertices are covered, including seam receivers, with exactly n towers. Thus gamma_d<=n for all n>=5. These are constructive certificates, not extrapolated search results. Combined with Section2, exact value proved.

## Width 8

For every n>=8, g(8,n)=n+[4 does not divide n]+[n mod 8=6]. The compatible and previously known bounds and constructions are credited to Qiao, Xia and Hong.

### 1. Integer count reduction
Index columns cyclically and let x_j be their selected cardinalities (0..8). Every original feasible configuration satisfies
 x_(j-2)+4 x_(j-1)+8 x_j+4 x_(j+1)+x_(j+2)>=16.
Proof: cap each tower signal at2 without changing demand2. For the middle column, a tower in columns distance0,1,2 contributes total 8,4,1 respectively across the8 receivers, and their sum must be at least16. Because n>=8 and width8, all radius-two offsets correspond to distinct torus vertices, no repeated same tower count. This is the source necessary inequality. Form all 9^4 count states (a,b,c,d), append e in0..8 if inequality holds, with cost c-1. The sum of costs around the exact n-cycle is |T|-n. Exact integer potential P on 6561 states satisfies c-1+P(u)-P(v)>=0 on all58633 edges (range -3..0); frozen in torus8-count-proof.json. It can be generated by integer difference constraint relaxation, but the complete inequality replay is the proof. Thus every closed walk has nonnegative integral reduced cost; potential telescopes. At equality all edges have reduced cost0. Only edges internal to a cyclic SCC of the zero graph can occur on a zero closed walk. Complete SCC enumeration leaves9 count states and11 edges. For budget1 there is exactly one reduced-cost-one edge u->v; all other edges form a zero path v->u. Enumerate every reduced-cost-one edge; discard iff u unreachable from v using only zero edges. For each surviving pair restrict zero paths to intersection of forward reach from v and backward reach from u. Union gives35 positive edges,146 total edges and80 possible count states. Every actual budget-one closed walk lies in this reduced graph. This is a necessary projection, not sufficient for geometric feasibility. Short count walks which do not give valid torus graphs remain a safe relaxation.

### 2. Exact original masks, not column-count guesses
For a state (A,B,C,D) of four 8-bit masks and appended E, validate the entire middle column C. Strong bits are C union row shifts C+-1 union B union D. Weak terms are A,E, shifts B+-1,D+-1,C+-2. A receiver must be strong or in at least two distinct weak terms. For all first-four-mask states, let once/twice denote at least one/two weak terms without E. The required appended bits are Q=full minus (strong union twice). If Q is not contained in once there is no extension; otherwise precisely masks E containing Q work. Enumerate every original mask having each count in the reduced graph, and every appended mask of required count containing Q. No valid original word omitted. The separate integer-lane signal calculation precomputes physical cyclic row distances for every mask and dx=2,1,0,1; sum clipped weights in disjoint five-bit lanes (total <=17 without E), independently test receiver sums0/1/2+. It agrees with required-bit calculation on508776 actual states in the equality graph and near-optimal zero/positive candidate graph. The original source column inequality is used only to prune, not replace these eight physical receiver constraints.

Every feasible n-column torus word induces closed walk of length n in the mask graph, and every such walk gives feasible word: all local windows validate every column and the wrap is exactly state overlap. Labeled columns not quotiented. For n>=8, no repeated-offset issue. Equality mask graph has14752 states,7988 edges. Its cyclic SCCs are exactly four simple cycles, given by mask words (rotations of length-four sliding state):
 [0,17,0,68], [0,34,0,136],
 [1,8,64,2,16,128,4,32], [1,32,4,128,16,2,64,8].
The exact SCC check verifies complete vertex sets and one outgoing internal edge per vertex. Every equality closed walk lies in one simple cycle. Therefore n must be divisible by4. In particular every incompatible n>=8 needs >=n+1 towers. This proof includes unrestricted mixed masks; no monochromaticity assumption. It gives a full classification of equality configurations at width8, not merely a density bound.

### 3. Exact obstruction at n=6 mod8 with one extra tower
A mask walk with |T|=n+1 has one reduced-cost-one edge and all other edges zero. Its count projection lies in the budget-one count graph. Consider whether it visits any of the24 cyclic zero states from Section2.
- If it visits a 4-cycle state, prepend the zero walk from representative (0,17,0,68) to that state and append the remaining edges of the same zero cycle, yielding a closed budget-one walk rooted at representative with length increased by4. Use cyclic re-rooting and row rotation to handle the other 4-cycle (verified row transformation of whole SCC). Thus n=2 mod4 would imply a return with reduced cost1, length residue2 mod4 at representative. Exact reachable-state BFS on (mask state, cumulative cost0/1, length mod4), using all budget-one count edges and exact mask tests, exhausts361066 states; returns cost1 residues{0,1,3}, not2.
- If it visits an 8-cycle state, same augmentation adds8, and row reflection/rotation carry both cycles to representative (1,8,64,2). Exact BFS with length mod8 exhausts317264 states; returns cost1 residues{0,1,2,4,5,7}, not6.
These are finite reachability obstructions for arbitrarily long paths, not tests of a finite sample of n. A closed walk through a cyclic state may also visit other SCCs, and this argument does not assume otherwise.
- If it visits no cyclic zero state, remove all24 from the exact zero-edge mask graph restricted to the budget-one count graph. All states lying on any zero cycle were already included in the equality graph because any zero closed count walk lies in a cyclic SCC. Thus the remainder must be acyclic; explicit topological enumeration confirms all279676 states and1345468 zero edges. For a closed budget-one walk of length >=2, the positive edge u->v must have u with incoming zero edge and v with outgoing zero edge. Enumerate all218170 such actual legal positive edges; no other edge can close with a nonempty zero return. For each v, compute zero-reachable vertices; if no candidate u reachable, reject. Otherwise use topological order to propagate exact bitsets of path lengths, starting with bit0 at v and shifting left by1 along every zero edge. Induction over the DAG proves the entire path-length set at every reachable u. Across all returns to u with its legal positive edge u->v, the complete closed length set is {2,3,4,5,6,7}, verified318 positive return edges on278 distinct starts. No lengths >=8. A single positive-edge self-loop has length1, irrelevant. Consequently for every n>=8 with n=6 mod8, |T|=n+1 impossible, and >=n+2 necessary. Short abstract walks are used only in exclusion; we make no torus-distance claims at n<5.

### 4. Matching upper for all residues
Known source construction: masks17 at columns y=0 mod4,68 at y=2 mod4,0 at odd y; for n=2 mod4 also add mask68 to column0. Source proof gives n towers for n=0 mod4, n+1 for odd, n+2 for n=2 mod4. It was independently checked by literal original cyclic distances on the actual finite receiver sets. It remains the upper for n=6 mod8.
For n=2 mod8, n>=10, use new word of length10
 W=[64,2,16,128,4,32,1,40,1,8],
 cardinality11, and zero-cost cycle
 Z=[64,2,16,128,4,32,1,8],
 cardinality8. Both start/end at identical four-mask state (1,8,64,2): last two masks1,8, first two64,2. Thus concatenate W and k copies of Z, preserving all validated five-column windows at seams. It gives a legal closed walk of length10+8k with11+8k towers, exactly n+1. Both base words checked by actual cyclic Manhattan distance, no reliance on a count-only solution. Every n=2 mod8 in scope has this form. Combined with lower this proves the formula. Negative empty pattern rejected; direct actual upper check for every n=8..80 passed, only diagnostics for source/pumping, not the proof of all n.
