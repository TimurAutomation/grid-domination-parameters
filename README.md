# Exact Densities and Domination Numbers on Grid Graphs

Timur Bakhodirkhodzhaev · [ORCID](https://orcid.org/0009-0009-0068-8582) · Manuscript revision: 13 December 2026 · 3.0.1 · [DOI](https://doi.org/10.5281/zenodo.25151798)

[Read the article (PDF)](reading-edition/Article.en.pdf) · [LaTeX source](reading-edition/Article.en.tex) · [Archived version DOI](https://doi.org/10.5281/zenodo.25151798)

Editorial reading copy: the mathematical text, references and evidence are unchanged; the DOI identifies the original archived files.

[Article](Article.en.pdf) · [LaTeX source](Article.en.tex) · [Mathematical supplement](Supplement.en.pdf) · [Supplement source](Supplement.en.tex) · [Exact evidence](certificates/README.md) · [Previous release](https://github.com/TimurAutomation/grid-domination-parameters/releases/tag/v3)

## Abstract

We study four local covering models on grid graphs. On the truncated square tiling we retain the exact unrestricted broadcast densities 1/2, 1/8, 1/6, and 1/16 for parameter pairs (2,2),(3,1),(3,2),(4,1), the rectangular radius formula and boundary estimates, and give a (3,3) construction of density 11/45. For exact-distance domination on the ordinary square grid we give the unrestricted distance-six value 5/101 by additive component compensation and finite exact checks. For disjunctive domination on Cartesian tori we derive a finite affine-residue formula and evaluate infinite families of widths and seam offsets. For integer-demand domination of path rectangles we give an active-face threshold law, an exact demand-two classification for both dimensions at least eleven, exact residue laws for 38 fixed rectangles at all demands at least three, and twelve all-length families. The general simultaneous dimension-and-demand classification and several unrestricted density questions remain open. The earlier broadcast and demand-bound results retain their machine-checked proof materials; the additional arguments use mathematical proofs and exact finite certificates.

## Scope

- Truncated square tiling: the earlier exact broadcast densities and bounds, with a new periodic upper construction of density 11/45 at strength and demand three.
- Exact-distance square grid: unrestricted distance-six density 5/101.
- Cartesian tori: exact finite affine-residue law and evaluated width, square, and seam families.
- Path rectangles: exact demand-two classification on its stated domain, active-face threshold law, 38 evaluated fixed pairs, twelve all-length families, five demand-three residue classes and signed boundary constructions.

The earlier results retain their separately verified formal source and export evidence. Additional statements are mathematical and computational arguments with their necessary exact finite evidence; no end-to-end machine verification is claimed for the additions. Neither an exact value for every distance or torus size nor a general joint integer-demand classification is claimed.

Original manuscript CC BY 4.0; original software Apache-2.0 to the extent rights are held. See licensing and third-party notices. This work was carried out with substantial assistance from GPT-6.2.

## Proof companion

The mathematical reductions and exact finite evidence are organized in [the proof and replay guide](certificates/Replay-Guide.md). The earlier formal proof sources remain in the preceding published version.

Identical numerical input banks are stored once. The stage preparation script restores all required paths in its scratch copy and verifies their SHA-256 digests. For manual replay of the entire companion, run python certificates/restore-data.py NEW_DIRECTORY from the distribution root; the original distribution remains unchanged. The manifest certificates/data-aliases.json lists the exact shared data.

## Independent questions and proofs

### Broadcast domination on the truncated square tiling

- [Exact (2,2) broadcast density on the truncated square tiling](Article.en.pdf#page=7)
- [Exact (3,1) broadcast density on the truncated square tiling](Article.en.pdf#page=8)
- [Exact (3,2) broadcast density on the truncated square tiling](Article.en.pdf#page=8)
- [Exact (4,1) broadcast density on the truncated square tiling](Article.en.pdf#page=10)
- [Upper bound for (3,3) broadcast density on the truncated square tiling](Article.en.pdf#page=13)
- [Periodic broadcast density bounds at strength four](Article.en.pdf#page=7)
- [Feasibility and density lower bounds for infinite truncated-square broadcasts](Article.en.pdf#page=6)
- [Exact radius of finite truncated-square grids](Article.en.pdf#page=4)
- [Broadcast domination upper bounds on finite truncated-square grids](Article.en.pdf#page=12)
- [Lower bounds for broadcast domination on finite truncated-square grids](Article.en.pdf#page=5)
- [Feasibility of broadcasts on finite truncated-square grids](Article.en.pdf#page=6)
- [Exact distance formula on the truncated square tiling](Article.en.pdf#page=3)
- [Isometric retraction onto truncated-square rectangles](Article.en.pdf#page=3)
- [Exact ball cardinalities on the truncated square tiling](Article.en.pdf#page=5)

### Exact-distance six domination on the square grid

- [Exact distance-six domination on the square grid](Article.en.pdf#page=14)

### Disjunctive domination on Cartesian tori

- [Exact disjunctive domination numbers of Cartesian tori](Article.en.pdf#page=17)
- [Affine-residue law for disjunctive domination on Cartesian tori](Article.en.pdf#page=16)

### Integer-demand domination on path rectangles

- [Exact integer 2-domination of large rectangular grids](Article.en.pdf#page=22)
- [Exact demand-three domination in five residue classes](Article.en.pdf#page=22)
- [Twelve exact fixed-width integer-demand families](Article.en.pdf#page=22)
- [Exact residue laws for 38 fixed rectangles](Article.en.pdf#page=22)
- [Eventual periodicity of integer-demand domination on rectangles](Article.en.pdf#page=20)
- [Exact threshold characterization of integer-demand domination on rectangles](Article.en.pdf#page=21)
- [Fractional and integer-demand lower bounds on rectangular grids](Article.en.pdf#page=19)
- [Integer-demand domination upper bounds on large rectangles](Article.en.pdf#page=23)

[Appendix A: periodic masks and witness distances](Supplement.en.pdf#page=11) · [Appendix B: exact residue and seed tables](Supplement.en.pdf#page=12) · [Exact evidence](certificates/README.md).

## Revision history

[Previous version v3](https://doi.org/10.5281/zenodo.25020020). This editorial revision groups the four scientific models, clarifies theorem titles, and moves detailed tables into the mathematical supplement. Mathematical results and proof data are unchanged.
