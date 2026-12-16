# Signed collars on open rectangular grids

The companion supplement proves the exact five-receiver repair, class-specific additivity, the odd-depth integral collar family and the periodic impulse family. The data below support these analytic arguments and are not tests of unrestricted optimum.

Run from this directory with Python 3 (standard library only):
```sh
python3 check-exact-corner-and-phases.py
python3 check-common-corner-dual.py
python3 check-odd-depth-collars.py
python3 check-periodic-impulse-collars.py
```

The phase program rebuilds literal cross loads for 190 residue representatives and two extensions each. It compares with the supplied retained upper banks and the named exact arithmetic formulas from the supplement. Its results are pinned in `corner-and-envelope-results.json`. The additivity program checks all 465 common form witnesses and six shift controls per representative, using the supplied literal three-layer data. The odd-depth and impulse programs verify actual rectangles and the exact boundary calculations. Each envelope program reuses only the explicitly selected arithmetic definitions in the first script from this same supplied source directory; nothing is fetched. The method is constructive at each admissible period and does not infer a general optimum from a finite sample.
