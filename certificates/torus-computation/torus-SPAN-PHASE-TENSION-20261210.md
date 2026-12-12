# Mathematical proof source

Intermediate lemmas; consult the final statement in the article for the full selected domain.

## Original bridge: close all no-full-row cases at 18x48

Reuse [small-width pure-band theorem](torus-SMALL-WIDTH-DELTA1-PURE-BAND-20261210.md), [small winding](../../Torus-Seam-Proofs.md#cut-decreasing-restoration-and-winding-accounting), [remote overlap price](../../Torus-Seam-Proofs.md#local-prices-and-physical-gap-packing) and [cut certificate](../../Torus-Seam-Proofs.md#the-common-physical-cut-inequality). Write m=2a, a=7 or9, n divisible4, n>=4a+12. A hypothetical cheaper cover at the second affine endpoint has Delta=1. In a minimum-C representation with no full row, the all-planar branch has exactly one S-component C>=38, C<=72, S=N(B) union H, w=4|B|-|H|, E=4-w, at most one full-price remote anchor. Here B is the selected minority color, H its zero-majority-adjacency receivers. The box d by l has d+l<=C/2 and each side>=3. Each eligible hole is inside the NB extrema, so B has exact interior span; B is connected with steps of Manhattan length <=4, hence cannot have four successive empty interior rows between occupied endpoints.

With no remote anchor, all overlaps within distance4 in physical y of the box imply n<=l+8+(a+1). With one anchor and w>=2, E<=2, C<=54; the box, anchor row and at most one further overlap within four rows give n<=l+5+2(a+1). With one anchor and w<=1, previous cut52 theorem and C+18k<=72 force C=54. The narrow-price384 budget (total slack720) gives at most one anchor outside box padded3, so n<=l+15+2(a+1). The remote anchor lies outside the local mandatory-receiver footprint (rotated sup distance<=2 from B/H), thus local overlap allowance<=3-w. These bounds retain the physical torus caller, not independent defect prices.

Exact span-conditioned geometric waste DP: d=3..12, d+l<=36, both parities, first and last interior B rows occupied; no four consecutive empty rows. State last four masks, charge 4 per selected B minus one per eligible hole (B or >=2 distance-two B witnesses), flush three empty rows. Min-prefix DP and actual eligible-hole charges. 40 independent brute small-box checks. Results:
- a7 no anchor: l>=24, 56 width/length/phase cases, l<=30. Thus n<=46 in this branch.
- a9 no anchor: l>=30, only d6,l30 both phases.
- a7 one anchor w>=2: l>=19, 12 cases.
- a9 one anchor w>=2: l>=23, no cases.
Geometric minimum stays small even for long boxes on the tested finite range. E.g. d7 has waste 1 or2 at many lengths; length alone does not exclude cheap geometric words.

Exact residual census with actual B/H, connectivity and cut:
- a9 no-anchor d6,l30: 206 B words,206 H words, none with required C<=72.
- a7 one-anchor w>=2: padded d3..8,l=27-d, waste<=4; 1364032 B words,1064368 H words, no connected actual C<=54 candidate with span>=19.
- one anchor w<=1: C54, padded d3..13, l=27-d, both phases; 36480 B words,69012 H words,11 D4 types with span>=9. Actual orientation and torus caller filters: a7 n40 l>=9,11 orientations,20 recursion nodes; a9 n48 l>=13,12 orientations,32 nodes. No survivor at local overlap allowance 3-w. All DP compatible non-minimizing histories replayed; H subsets enumerated at required size, literal C and connectedness checked. Finite halo in y <=32 for C54, so larger n introduces no new alias; x period fixed. No-anchor a9 span30 halo<=38<48.

Therefore for a9,n>=48 divisible4 every hypothetical Delta1 minimum-C cover has both full and empty physical S rows: all-planar eliminated here, no-full spanning already eliminated by prior length ceiling47. For a7 all planar excluded n>=48; all no-full cases excluded n>=56 using prior spanning ceiling55. At 14x40 remaining no-anchor one-planar, one-spanning/spanning+planar and winding. At 18x48 only winding with exactly two type changes and at most one same-type block remains. Neither endpoint declared exact.

## Uniform phase tension; exact local obstruction insufficient

Let star and square certificate slacks S*,Q* be nonnegative and total 2880 Delta-40C. Add 20H* to each square (H* counts its four inner cut edges; sum H*=2C). Align star at x,y and square at x-1,y-1 (same center). Total nonnegative local cost exactly 2880 Delta. Internal strip width4 (x-1..x+2) has 20 internal star-support bits and four exterior bits (two at each of y,y+1), square entirely internal. Minimize exterior bits subject to the actual four central receiver constraints. Exact table of 1048576 internal words,943 impossible. State five four-bit rows plus parity, append next row. Multi-source Dijkstra from actual full-row signal restriction to empty-row restriction: exact minimum42, including stronger endpoint conditions (all known zero outer signals and correct row color). Source counts122880/30720, settled123035/31693.

Then retain the two shared exterior bits of the current row in the state so adjacent steps agree. Exact 24-bit table,16777216 entries,64000 impossible. Require all four actual inner endpoint signals and correct color on all six observed row bits. Sources57856, settled59873. Minimum STILL42. This is a complete negative for the proposed stronger single-anchor bound, not an actual global cheap torus.

For even m,n>=6 with t cyclic changes between full and empty physical S rows, each anchor x traverses t disjoint y intervals; parity retained, opposite direction equivalent by phase-bit exchange. Each interval costs>=42. Every star and aligned square counted once by anchor; all remaining terms nonnegative. Hence
    2880 Delta >= 42 m t,
    Delta >= 7 m t / 480.
For both pure types t>=2, Delta>=7m/240 (versus elementary cut-only m/36, 5% coefficient improvement in that comparison). This is conditional and need not be strongest earlier bound. For Delta1, m18 requires >80 per transition per anchor, m14 >720/7. Exact coherent strip42 cannot give either. Global consistency between horizontally overlapping strips / two closed interfaces is missing, not vertical state memory. Do not retry independently optimized single-anchor prices with unchanged premises.

