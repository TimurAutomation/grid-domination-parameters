# Exact Broadcast Densities and Integer-Demand Domination Bounds on Grid Graphs

Timur Bakhodirkhodzhaev — [ORCID](https://orcid.org/0009-0009-0068-8582). Manuscript version v2. 10 December 2026. [DOI](https://doi.org/10.5281/zenodo.25020020).

[Read the paper](Article.en.pdf) · [LaTeX source](Article.en.tex).

[Technical supplement (11 pages)](Technical-Supplement.en.pdf) · [Supplement LaTeX source](Technical-Supplement.en.tex).

The companion mathematical supplement provides the complete sparse corner-transfer table, the exact finite contradiction reconstruction and RUP additions, and further details of the analytic boundary and integer-demand arguments. It adds no new optimum claim.

## Abstract

We study two local covering problems on grid graphs. For binary (t,r) broadcasts on the truncated square tiling, we establish the unrestricted optimal densities 1/2, 1/8, 1/6, and 1/16 for parameter pairs (2,2), (3,1), (3,2), and (4,1), respectively. The lower bounds use square-cell obstructions, spatially cancelling corner inequalities, directed credits, and a capacitated Hall argument with four finite contradiction certificates. We also obtain an exact rectangular radius formula, clipped reception bounds, finite boundary transfers, and feasibility criteria for arbitrary positive strength and demand. Three previously proposed periodic constructions are verified explicitly.

For integer-weight domination on Cartesian products of paths, a boundary-corrected rational packing strengthens a published fractional lower bound and yields strict improvement after rounding on sufficiently large rectangles. For each fixed rectangle we prove an eventually affine law in the integer demand along every optimal fractional denominator. The two graph models are distinct; their common theme is the use of local reception constraints and boundary geometry to control covering mass. The results are accompanied by formal proofs and exact finite certificates.

**Keywords:** broadcast domination; truncated square tiling; integer domination; density; grid graphs; rational packing; formal verification.

**MSC2020:** 05C69 (primary); 05C12, 05C63, 05C72 (secondary).

## Main results

The first thirteen statements use the binary broadcast model on the truncated square tiling. The final two use nonnegative integer vertex weights on Cartesian products of paths. These are distinct covering models. Let N = 4mn + 2m + 2n and b = 2(m+n+2) in the first model. All claims below retain their exact graph and parameter hypotheses.

### 1. Exact port-graph distance

The distance between ports is given by the explicit signed-major-axis or alternating-axis formula, including the same-cell case. It applies to all vertices of the infinite port graph; the finite edge check is combined with an analytic reduction, not used as a radius sample.

[Read the lemma](Article.en.pdf#page=3).

### 2. Isometric rectangular retraction

The induced rectangular octagonal-face graph is isometric in the infinite graph for every positive pair of dimensions. Coordinate clamping and outward-port reversal define an edge-preserving retraction, allowing finite and infinite distances to be compared.

[Read the lemma](Article.en.pdf#page=3).

### 3. Exact rectangular radius

For 1 ≤ m ≤ n, A = ceil(n/2), B = ceil(m/2), the radius is 3A+B−(n mod 2) if A>B, and 4A plus the indicator that both dimensions are even otherwise. Transpose when m>n. A singleton broadcast exists exactly when t≥r+radius, for positive strength and demand.

[Read the theorem](Article.en.pdf#page=3).

### 4. All-radius ball cardinality

The radius-s ball has B_s = floor((4s²+4s+5)/3) vertices for every nonnegative integer s. The result is derived from the exact port metric and the coordination sequence.

[Read the lemma](Article.en.pdf#page=4).

### 5. Clipped reception bounds

For feasible positive parameters, the finite minimum is at least ceil(rN/K_G), which is at least ceil(rN/K). K is the exact clipped infinite capacity; it is attained as a finite maximum for sufficiently large rectangles. For t,r>1, the unrounded lower bound strictly improves the volume bound; integer strictness has the additional stated sufficient condition.

[Read the theorem](Article.en.pdf#page=5).

### 6. Finite feasibility and tower removal

For positive t,r, a finite broadcast exists exactly when all vertices selected meet the demand. If no tower is individually removable, all N towers are necessary. Otherwise, a maximal separated subset of removable towers gives the upper bound N−ceil(|L|/M), with the capacity lower bound retained.

[Read the theorem](Article.en.pdf#page=6).

### 7. Unrestricted infinite capacity

For positive t,r, the infinite graph is feasible exactly when r≤sum of B_s for s=0,…,t−1. Every feasible set has lower-limit density at least r/K, with no periodicity requirement. The volume lower bound for r=1 is exact at (2,1), with density 1/4.

[Read the theorem](Article.en.pdf#page=6).

### 8. Verified periodic upper constructions

The three source-proposed periodic constructions at (4,2), (4,3), and (4,4) have verified densities 9/80, 1/7, and 1/6. These are attributed upper witnesses, not new exact optimum claims.

[Read the theorem](Article.en.pdf#page=6).

### 9. Exact strength-two demand-two density

The unrestricted optimal density at (2,2) is 1/2. Every complete four-port cell requires at least two towers, and the opposite-port pattern attains the bound.

[Read the theorem](Article.en.pdf#page=7).

### 10. Exact strength-three demand-one density

The unrestricted optimal density at (3,1) is 1/8. The integer corner-charge inequalities yield a global lower bound for every feasible set, and the attributed periodic pattern attains it.

[Read the theorem](Article.en.pdf#page=7).

### 11. Exact strength-three demand-two density

The unrestricted optimal density at (3,2) is 1/6. Directed credits give a lower bound for all feasible sets, and the published period-six construction attains it.

[Read the theorem](Article.en.pdf#page=8).

### 12. Exact strength-four demand-one density

The unrestricted optimal density at (4,1) is 1/16. The capacitated Hall proof uses four exact finite contradiction certificates and a boundary periodization argument for arbitrary infinite covers. The known periodic construction attains the lower bound.

[Read the theorem](Article.en.pdf#page=9).

### 13. Finite rectangular upper bounds

For all m,n≥1, the upper bounds for (2,1), (3,1), (3,2), and (4,1) are respectively mn+m+n; min(floor((N+2b)/8),floor((m+1)(n+1)/2)); min(floor((N+2b)/6),mn+m+n); and min(floor((N+4b)/12),U(m,n),U(n,m)), where U(m,n)=(floor(n/2)+1)(ceil(m/2)+1). For mn>4 the (3,2) estimate is strictly smaller than mn+m+n. These are upper bounds, not general finite exact minima.

[Read the theorem](Article.en.pdf#page=11).

### 14. Two-axis rational packing bound

For the Cartesian product of paths with m,n≥3 and integer demand q≥0, the optimum is at least ceil(qL(m,n)), with L the explicit rational packing in the article. Its real improvement over the stated Hare fractional baseline exceeds 42/275 when both dimensions are at least 11; the integer demand-two ceilings are strictly ordered when both are at least 15. No exact all-rectangle optimum is asserted.

[Read the theorem](Article.en.pdf#page=12).

### 15. Eventual demand scaling

For each fixed Cartesian rectangle with m,n≥3, the fractional optimum is rational and attained. If an optimal fractional vector z has integral scaling dz and w=dρ, then the integer optimum at demand td equals tw for all nonnegative integer t; the optimum eventually increases by w after adding demand d. The threshold is existential and graph-dependent, not a uniform finite cutoff. General eventual quasi-polynomial behavior in parametric integer programming is known from [Shen (2018)](https://doi.org/10.1137/16M1102458); the direct argument here identifies an admissible period from any rational fractional optimum.

[Read the theorem](Article.en.pdf#page=14).

## Version 2

Added references to Hall and Shen and clarified the relationship to general parametric integer programming. Mathematical statements, proofs and formal verification inputs are unchanged.

## Reproducibility

- source-lock.json: SHA-256 for the 114 source modules in the dependency closure of the six solution entry points.

- proof-index.json: exact article section-to-theorem mapping.

- lean-toolchain, lakefile.toml, lake-manifest.json: pinned Lean and Mathlib dependencies. Use lake build in a supported Linux environment with these pinned dependencies installed. The library registers all 114 locked source modules as roots, including the six solution entry points; the isolated verification-fixtures directory contains statement oracles, deliberately altered statements and admitted-solution controls, not proofs.

- certificates/: exact metric premise checker, integer corner-charge table and four component-Hall RUP certificates. Run python certificates/verify-distance-formula.py as well. Run python certificates/verify-corner-charge.py and python certificates/verify-component-hall.py without external solver dependencies.

- Proof-Exports.zip contains the frozen challenge and solution exports for each packet, with their original hashes. The formal theorem statements and evidence are distinct from claims about novelty or peer review.

See the article for assumptions, limitations, and AI-assisted contribution disclosure. See LICENSING.md for rights.

## Independent comparison of the exported proofs

The six comparison configurations and twelve negative-control configurations, with their corresponding control exports, are in Verification-Replay.zip. Proof-Exports.zip retains the independently verified challenge and solution exports. The two archives do not require a fresh source build for export comparison. The comparison manifest lists the 19 checked theorem names and the three permitted axioms. The statement oracles deliberately contain admitted declarations and are not solutions.

With Python 3.11 or later, from a fresh extraction of this source archive run:

    python verify-comparator.py --check-only

This checks the delivered member inventory, both export archives, every comparator configuration and the full theorem index without loading proof objects. It is an integrity check, not a proof verdict or signature of authorship. Compare the outer archive SHA-256 with a separately trusted release record before relying on its contents.

To replay a packet, install the pinned Lean toolchain (4.36.0), its Lake Comparator, NanoDa and bubblewrap in a supported Linux environment. With the tools available on PATH, run for example:

    python verify-comparator.py --packet density-three-two

Use --all to check all six packets. The command uses the official Lake Comparator and does not disable its sandbox. Each packet must pass both Lean and NanoDa, reject the deliberately altered statement, and reject the admitted solution. The verified results and SHA-256 bindings are described in verification-replay.json; these are not a claim that every reader has executed the check.

A separate full build of the source library with the pinned Mathlib dependency uses lake build. Run the finite certificate checkers and source build in a separate working copy after integrity verification, since they may generate files. The source build and the exported-proof comparison are distinct operations.

## Rights and AI assistance

Copyright © 2026 by Timur Bakhodirkhodzhaev.

The copyright notice applies only to original contributions in which the named author holds copyright. Third-party materials retain their own rights and licenses.

Original manuscript: CC BY 4.0 to the extent rights are held; original software and Lean source: Apache-2.0. Third-party materials retain their own licenses.

This work was carried out with substantial assistance from GPT-6.2.

