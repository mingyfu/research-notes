# Robust Bundling

Mingyang Fu, research note, December 2026.

- `robust_bundling.pdf`: the paper, with appendices.
- `code/`: Python scripts for the paper's figures and numerical checks. Run them from `code/` with Python 3, NumPy, SciPy, Matplotlib and fontTools; figures are written to `figures/` next to `code/`.
  - `figures.py`: Figures 1, 2 and 3, and the numbers they show.
  - `checks.py`: numerical checks of the formulas, constants and examples.
  - `check_overlap.py`: exact checks, in rational arithmetic, of the gains from sharing a good between bundles (Appendix C). It needs only the Python standard library.
  - `plot_style.py`: colours, fonts and axes of the figures.
