# Isometric cycles in flip graphs of monotone paths

For any convex 3-polytope with $F$ facets and an edge-generic linear objective, the manuscript proves that the flip graph of all monotone paths contains an isometric cycle of length $F$. This determines the minimum possible flip-graph diameter for every prescribed number of vertices.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Cite this work](CITATION.bib)

SMC · 2026 · Preprint

## Main results

- For $N\ge 4$ vertices, the minimum diameter over convex 3-polytopes and generic linear objectives is $\lfloor(N+5)/4\rfloor$.
- The proof rules out shortcuts through noncoherent paths by using integral face chains on the polyhedral sphere.
- Prisms, wedges and the tetrahedron attain the bound.

**Original problem:** [Athanasiadis, De Loera and Zhang, *Enumerative problems for arborescences and monotone paths on polytope graphs*, Conjecture 6.1](https://doi.org/10.1002/jgt.22725).

Preprint; not yet peer reviewed.

## Lean supplement

[FlipChains.lean](lean/Proofs/FlipChains.lean) verifies constancy of closed face chains under the connected incidence hypotheses, the distance lower bound for a segment of distinct flips and the integer bounds for sharpness. The paper constructs the cycle geometrically by rotating the objective in a level plane.

The project uses Lean 4.29.0 and pins mathlib to commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

## Reproduce the example

[verify_diameters.py](examples/verify_diameters.py) enumerates every monotone path and every facet flip in the tetrahedron and in the prism and wedge examples built from polygons with 3 through 10 vertices. It checks all pairwise distances and the diameter formula.

From the repository root, using Python 3.10 or later:

```sh
python examples/verify_diameters.py
```

## Build the paper

The vector figure is included. Its Matplotlib source is [draw_fan.py](figures/draw_fan.py). Running `python figures/draw_fan.py` from the repository root regenerates it.

Build the PDF with [Tectonic](https://tectonic-typesetting.github.io/) from the repository root:

```sh
cd paper
tectonic main.tex
```

## Citation and contact

SMC. (2026). *Isometric cycles in flip graphs of monotone paths*. Preprint.

Citation metadata: [BibTeX](CITATION.bib) · [CFF](CITATION.cff).
If you build on this work, please cite the preprint. Questions, corrections and related results are welcome via GitHub Issues. If you find it useful, please star the repository.

This research was developed with AI assistance. The manuscript and supporting materials are provided for independent review.
