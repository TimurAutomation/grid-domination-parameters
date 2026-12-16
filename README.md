# Exact Densities and Domination Numbers on Grid Graphs

Timur Bakhodirkhodzhaev · [ORCID](https://orcid.org/0009-0009-0068-8582) · Manuscript revision: 16 December 2026 · 3.0.3 · [DOI](https://doi.org/10.5281/zenodo.25299598) · [Published predecessor 3.0.2](https://doi.org/10.5281/zenodo.25259027)

[Article PDF](Article.en.pdf) · [Article source](Article.en.tex) · [Mathematical supplement](Supplement.en.pdf) · [Supplement source](Supplement.en.tex)

The current publication files are at the repository root; the reading-edition directory is retained as an earlier reading snapshot.

## Abstract

We study four local covering models on grid graphs. On the truncated square tiling we retain the exact unrestricted broadcast densities 1/2, 1/8, 1/6, and 1/16 for parameter pairs (2,2),(3,1),(3,2),(4,1), the rectangular radius formula and boundary estimates, and give a (3,3) construction of density 11/45. For exact-distance domination on the ordinary square grid we give the unrestricted distance-six value 5/101 by additive component compensation and finite exact checks. For disjunctive domination on Cartesian tori we derive a finite affine-residue formula and evaluate infinite families of widths and seam offsets. For integer-demand domination of path rectangles we give an active-face threshold law, an exact demand-two classification for both dimensions at least eleven, exact residue laws for 38 fixed rectangles at all demands at least three, and twelve all-length families. Exact corner repair and signed collars of arbitrary admissible depth give new upper constructions. The general simultaneous dimension-and-demand classification and several unrestricted density questions remain open. The earlier broadcast and demand-bound results retain their machine-checked proof materials; the additional arguments use mathematical proofs and exact finite certificates.

**Keywords:** broadcast domination, exact-distance domination, disjunctive domination, integer domination, grid graphs, density.

## Editorial changes in version 3.0.3

Added and distinguished the historical integer-domination framework and the separate exact strip results. The mathematical statements, proofs and checking programs are unchanged.

## Additions carried forward from version 3.0.2

Adds exact long-torus families, the width-fourteen lower bound, a fixed-demand perimeter correction, exact corner repair and signed collar upper families; the earlier proof archive is unchanged.

[Long-torus theorem and stated exact domain](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Article.en.pdf#page=24) · [Long-torus proof companion](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Supplement.en.pdf#page=15) · [Fixed-demand perimeter correction and joint repair](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Supplement.en.pdf#page=16). The [research reader](https://timurautomation.github.io/mathematical-proofs/grid-domination-parameters/) organizes the results by question.

[Exact corner and signed collar construction](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Article.en.pdf#page=25) and [complete analytic proof](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Supplement.en.pdf#page=17).

## Proof materials

[Build and replay instructions](REPRODUCIBILITY.md). [Exact corner and signed collar replays](signed-collar-proof/README.md).

- [Long-torus analytic annex](Long-Torus-Proof-Composition.md) and [restoration checker](cut-restoration.py).
- [Revised source and selected checks](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Grid-Domination-3.0.2-source-and-selected-checks.zip).
- [Exact small-gap and marked-path replay](https://github.com/TimurAutomation/grid-domination-parameters/releases/download/v3.0.2/Long-Torus-Small-Gap-and-Marked-Path-Replay.zip).
- [Version 3.0.1](https://doi.org/10.5281/zenodo.25151798) retains the earlier formal materials and frozen proof archive.

The current additions use mathematical arguments and exact finite certificates. For the analytic scope and replay conditions, see the mathematical supplement and annex. The general simultaneous dimension-and-demand classification and several unrestricted density questions remain open.

## Rights

Original manuscript and scientific text: CC BY 4.0. Original code: Apache-2.0. Third-party rights remain with their holders. See [licensing](LICENSING.md) and [third-party notices](THIRD-PARTY-NOTICES.md).

This work was carried out with substantial assistance from GPT-6.2.
