# Mathematical proof source

Intermediate lemmas; consult the final statement in the article for the full selected domain.

## Theorem
For a in {7,9}, n divisible by4 and n>=64,
 gamma_d(C_(2a) square C_n) >= an/4+2.
Thus the earlier large-width unrestricted lower now has a new uniform small-width domain (a7,a9,n>=64). Compose the already literal common-seam construction at b=n/2=4a+2j, -4<=j<=4:
 gamma_d(C_(2a) square C_(8a+4j))=2a^2+aj+2
for a7,j=2,3,4 and a9,j=-2,-1,0,1,2,3,4. Ten new original exact endpoints:
14x64=114,14x68=121,14x72=128; 18x64=146,18x68=155,18x72=164,18x76=173,18x80=182,18x84=191,18x88=200.
Their previous intervals were [answer-1,answer] using prior integer rigidity and literal four-seam upper. Each new gap 1->0. For the source comparison interval [mn/8,2 ceil(m/4)ceil(n/4)] its width is n/4, so prior elimination 100(1-4/n)%, current100%, lower advances 400/n percentage points relative to source interval; upper unchanged this pass. This is a fixed identifiable source comparison, not a reset of existing ORF baselines or a percent of the infinite task. See exact JSON for all original intervals.

At the actual remaining second-affine sizes 14x40 and18x48 there are new necessary geometric exclusions but no numerical closure. In particular at both, the no-full-row branch with all components planar has a single actual component of cut>=38 in a minimum-cut hypothetical cheaper cover. At 18x48 the entire no-full-row spanning branch is excluded. No assumption that every minimum cover has the minimum-C representation.

## 1. Live original problem and adopted mechanisms
Take an actual original disjunctive dominating set T of Delta=|T|-mn/8=1, on width m=14 or18 and respective n>=40 or48 divisible4. The intended endpoint at n>=64 is a contradiction. Use the original area rigidity to rule out Delta=0; n>4(a+2) so monochromatic T is impossible by the exact ordinary-neighbor row lower. Select such an actual T minimizing the actual signal cut C, which is independent of chosen checkerboard color. From torus-CUT-AFFINE-FIRST-EXACT-20261209.md and torus-SMALL-WINDING-20261210.md:
 S=N(B) union H, H=B-color receivers with zero A adjacency;
 C=|boundary S|<=72, 4(U+E)+2X=C+16, sum actual translated nonnegative slack=2880-40C;
 w_i=4|B_i|-|H_i|, sum w_i+E=4.
Complement S by exchanging colors. C even. There is a pure physical y row (otherwise C>=2n>72); choose it empty. Each actual component of S union selected B has S part S_i=N(B_i) union H_i, containing actual witnesses for every H_i. Its cut is additive. If its projected x set omits a column, cut open its own plane chart. Plane bounding sides d,l>=3, C_i>=2(d+l), B_i strictly interior. Otherwise the component is spanning (no claim it is topologically winding); if no full S row, C_i>=2m+2l and l>=3.


## 2. New complete small-cut replacement or actual-budget exclusion
For every actual planar component with C_i<=36, the verified small-cut DP table of torus-CUT-AFFINE-FIRST-EXACT-20261209.md gives w_i>=1 and w_i<=4 implies k_i<=7 (k>=12 separately excluded by checkerboard area capacity). We now prove: if w_i<=4 and E<=4-w_i, the component either is impossible in the actual field or admits a cut-decreasing restoration. This test does not require the entire selected color to be connected.

Enumerate every nonempty B word with geometric waste 4k-|U_box(B)|<=4 in padded plane rectangles (d,18-d), d=3..9, both parity phases, via the exact prior Rust minimum-prefix row DP and all non-minimizing prefixes within cap. Every actual S chart fits after transpose. U_box=B union sites in the box with two distinct distance-two B witnesses; B strictly interior, all H contained therein. Restrict k<=7 by proven table. Enumerate EVERY H subset with h>=4k-4, literal C<=36, actual S union B connected. Canonicalize B,H jointly by D4 and translation; restore both transverse-axis orientations for torus callers (reflections are actual graph automorphisms here, unlike separately chosen mixed slack coefficients). 33907 B words,132349 retained raw B,H occurrences,1756 joint canonical types.

For each type, exact set-cover recurrence with candidate new centers restricted to N(B_i) checks if H_i can be covered by <=k_i additions. Each H_i has at least two neighbors there (old eligible-hole proof), so recurrence well-defined. 312 types admit context-preserving restoration; applies under projection on each actual chart, as in Section1. For all remaining types, use actual torus residues and chart-fit, compute F=N(H_i), A=N(B_i). Each B receiver in N(A) minus H_i must have a selected A neighbor outside F, because if a hole, it belongs to this same component. Each A receiver in F minus A must have two distinct selected A distance-two witnesses outside F: if adjacent to a selected B elsewhere then its edge to H_i would join those components. These obligations remain necessary without any separation between different components. Branch on every allowed option for one unmet obligation, accumulating distinct receiver union and integer overlap 4|P|-|N(P)| for the partial selected A set P, monotone and <=actual E. Prune only if missing options or overlap cap4-w_i exceeded; each step strictly adds a selected site. On each actual width14,18 (and 40 nonalias control), all2888 remaining oriented cases fail,2436 exact recursive nodes. No solver status used. Actual y halo lies in the S box expanded by4, length<=23 since d+l<=18,d>=3; therefore no y alias for respective n>=40/48. Keeping the same x residues proves the result for all those lengths, not a finite-length extrapolation.

Reuse the complete prior cut52, w_i<=1, E<=4-w_i bank of 202 classes (torus-SINGLE-COMPONENT-20261210.md). Re-evaluate the exact witness recursion on physical width14,18 with chart fit before reducing positions modulo periods. Width14:40 of404 orientations do not fit an actual chart, remaining364 all fail,3236 nodes. Width18: all404 fit and fail,3141 nodes. Actual prior bank has full halo span<=23; no y alias for n>=40/48. This eliminates every such component with C_i<=52 in these domains. No unchecked plane-to-torus identification.

## 3. Complete reduction of no-full-row geometry
If all components are planar, every C_i>=20 by minimum-cut restoration. At most3 components; at most one large C_i>36. If all small, each w_i>=1, hence E<=4-w_i and w_i<=4. Section2 contradicts minimal C (either impossible or strictly removable). If one large and at least two other components, C>=38+40>72. Thus only r1 or r2. For r2 let w_L be large waste, w_s>=1 small waste. If w_L<=1, then E<=4-w_L and C_L<=72-20=52, impossible by actual cut52 bank. If w_L>=2, w_s<=2, E<=4-w_s, so small component impossible/removable. Thus exactly one planar component with C>=38. This is an existence reduction on minimum-C cheaper covers; not a claim that all other non-minimal C covers are impossible.

If some component spans all x and no row of S is full, its l>=3 implies C_i>=2m+6. With any other component costing>=20, three components would cost>=2m+46>72 at m14/18. At most two total, and two spanning require C>=4m+12 (possible m14 only). Exhaustive cases and sum l_i bounds:
  one planar: R=1, C>=38, P=sum l_i<=C/2-3;
  one spanning: R=1, C>=2m+6, P<=C/2-m;
  one spanning and one planar: R=2, C>=2m+26, P<=C/2-m-3;
  two spanning: R=2, C>=4m+12, P<=C/2-2m.
Overlapping y projections are allowed. Mark their actual intervals; every row outside is pure empty, and there are at most R contiguous pure gaps. This gives a valid upper on the number of pure intervals; no independent placement of components.

## 4. New direct and low-cut winding exclusion
If both full and empty physical S rows occur, the cyclic list of pure rows has a positive even number t of changes of type. Each block between successive different-type pure rows costs c>=m, even: vertical transitions per x odd, horizontal even. Orient full->empty by complement if necessary, translate row0, and retain both checkerboard phases by normalizing only even x translations. For c=m there are no partial rows, c=m+2 one proper cyclic interval, c=m+4 either one row with four horizontal transitions or two nested interval rows (vertical count exactly m). These are COMPLETE at those costs, not a bounded arbitrary search. On the true endpoint rows and intervening partial rows, S determines positive/zero open-neighbor signal at each site. A known zero receiver forces its four neighboring tower bits absent; a positive receiver with zero possible neighboring towers is impossible, with one forces its unique tower. Leave all other bits unknown. Use frozen translated star/square conditional slack minima exactly as torus-ALL-ODD-HALF-ROUNDED-20261210.md: enforce actual star receiver constraints, nonnegative integer slack, minimize each term when <=12 free bits, otherwise0; sum each distinct actual term once. Only one known pure row at each endpoint, not independently imposed collars. Term x support injects at width14/18, y range fewer than22 origins. Any other type-change block costs>=m, so whole slack<=2880-40(c+m). Results:
 m=14, c=14/16/18: words1/26/1196, mandatory rejects0/2/570, remaining min slack4956/3128/1636, whole cap1760/1680/1600.
 m=18, c=18/20/22: words1/34/2618, mandatory rejects0/2/1014, remaining min slack6372/4656/2728, whole cap1440/1360/1280.
All fail. Hence c>=m+6 in every type-change block. This holds even with short pure runs or nearby interfaces; only one block charged against entire global slack. As 4(m+6)>72, t=2. A nonempty partial block between same-type pure rows has cut>=20: complement to empty endpoints and take its actual components, no planar<=18 by min C, a spanning one costs>=2m+6 as all rows inside partial. It has at least6 vertical cuts (some selected B inside and its three occupied columns, each empty at both ends). Its vertical and horizontal cuts belong to that block. Since 2(m+6)+40>72, there are s=0 or1 same-type blocks. The actual pure runs number R=2+s. All p partial rows have >=2 horizontal cuts, and vertical cuts>=2m+6s. Thus P=p<=C/2-m-3s, C>=2(m+6)+20s. Together with Section3 this covers all geometries.

## 5. Shared pure-band anchor bound and original implication
Use proven exact pure-overlap prices from torus-LOCAL-PRICE-ENDPOINT-20261210.md and torus-SMALL-WINDING-20261210.md: full physical y radius4 pure band price720 (24 terms); radius3 pure band price384 (20 terms). The original local supports lie in rotated radius <=5/2, hence physical x,y within radius5 (span<=11), so inject on widths14/18 and actual lengths. Term centers have physical y distance<=2 from anchor. Each actual receiver with same-color pure row has the appropriate chosen majority adjacency positive, minority towers absent. Thus these prices transfer unchanged whenever their respective pure bands are present, including full-type bands after complement, not when bands are shorter. No claim independent optimal local prices are jointly realizable.

In either geometry of Sections3–4, mark P rows (union of component y boxes, or all partial rows), leaving at most R pure runs. For h=4 or3 separately, mark h rows at each end of each run (entire run if too short). Outside these trims every receiver lies in a genuine h-pure-band. Among remaining actual overlap receivers choose a maximal set of anchors with circular y separation>=5 (use both appropriate colors according to run). Their priced term sets are disjoint in the SAME actual field; every other overlap outside trimmed rows lies within distance4 of an anchor. Thus number k_h<=floor((2880-40C)/price_h), and mark at most9 rows per anchor. Overlap between marked intervals only helps upper estimates. There are at most R+k_h remaining clean intervals, because each anchor's 9-row interval can increase the number of connected complementary intervals by at most one. On each clean interval choose the fixed majority color of its original pure run. Exact ordinary-neighbor row equation 2t_y+t_(y-1)+t_(y+1)=a holds there, with actual nonnegative integer tower row counts t. The odd-half-width zero-run lemma gives length<=a+1; no boundary assumption about neighboring partial rows. Hence
 n <= P+2h R+9k_h+(R+k_h)(a+1)
   <= P+(a+2h+1)R+(a+10)floor((2880-40C)/price_h).
Both independent anchor selections give bounds on the same n; take MIN, never add their prices.

All remaining arithmetic is finite C even <=72 and P<=the respective explicit cut bound. Exact maxima (not claims that maximal values are attainable):
 case | width14 | width18
 one planar |56|60
 one spanning |54|45
 spanning+planar |55|47
 two spanning |36|impossible
 two type changes, no same |61|63
 two type changes, one same |62|63
Therefore any hypothetical Delta1 minimum-C cover has n<=62 at width14, n<=63 at width18. Contradiction for n>=64 divisible4. Original unrestricted lower follows (Delta0 already excluded); compose literal k4 seams from torus-THREE-ADJACENT-SEAMS-20261209.md to obtain ten exact values. In particular no-full-row spanning cases excluded at 18x48, and two spanning at14x40. Smaller winding/one-planar cases remain; neither of the two second-affine endpoints is claimed solved. No automatic transfer to Delta>=2.

