# Grid Domination: version 3.0.3
Build the two English manuscripts using latexmk -xelatex Article.en.tex Supplement.en.tex.
The argument for the long-torus additions is in Long-Torus-Proof-Composition.md.
Run python3 cut-restoration.py from this directory. From the long-torus directory run the programs in the annex
from their oneoff directory or with oneoff/ paths as shown. Python 3 and Rust are required.
The finite programs cover local sublemmas; the analytic argument gives their global scope.
The immediate predecessor is version 3.0.2, DOI 10.5281/zenodo.25259027. This editorial patch leaves the numerical claims and all proof code unchanged.

The earlier baseline archive belongs to version 3.0.1, DOI 10.5281/zenodo.25151798.
Run the zero-slack boundary checker with the other long-torus replays; see the proof composition for the graph argument.

The original-rectangle exact corner and signed collar checks are in signed-collar-proof/. Follow its README with standard-library Python 3.

For the width-fourteen companion bound, run python3 width-fourteen-bridge-check.py. The xelatex article and supplement, and prior long-torus certificates, specify the analytic reductions and scope.

The constructive two-column parity-interval restoration and gap-cut reduction are given in the long-torus composition and checked with python3 convex-restoration-and-window-check.py.
