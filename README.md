# Exact Densities and Domination Numbers on Grid Graphs

Timur Bakhodirkhodzhaev · [ORCID](https://orcid.org/0009-0009-0068-8582) · [DOI](https://doi.org/10.5281/zenodo.25020020) · v3

[Article](Article.en.pdf) · [LaTeX source](Article.en.tex) · [Mathematical supplement](Supplement.en.pdf) · [Supplement source](Supplement.en.tex) · [Exact evidence](certificates/README.md) · [Previous release](https://github.com/TimurAutomation/grid-domination-parameters/releases/tag/v2)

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

The mathematical reductions and exact finite evidence are organized in [the proof and replay guide](certificates/Replay-Guide.md). The earlier formal proof sources remain in the preceding published version; the new computations are not claimed to be end-to-end formally verified.

Identical numerical input banks are stored once. The stage preparation script restores all required paths in its scratch copy and verifies their SHA-256 digests. For manual replay of the entire companion, run python certificates/restore-data.py NEW_DIRECTORY from the distribution root; the original distribution remains unchanged. The manifest certificates/data-aliases.json lists the exact shared data.
