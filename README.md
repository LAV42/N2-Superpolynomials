# `N2-Superpolynomials` (Maple Library)

Maple research library for **$\mathcal{N}=2$ symmetric superpolynomials**, **$\mathcal{N}=2$ superpartitions**, and eigenfunctions (**$\mathcal{N}=2$ Jack superpolynomials**) of the $\mathcal{N}=2$ supersymmetric Calogero–Moser–Sutherland (CMS) model.

Companion codebase to:

1. **L. Alarie-Vézina, L. Lapointe, and P. Mathieu**, *$\mathcal{N}\ge 2$ symmetric superpolynomials*, J. Math. Phys. 58, 033503 (2017), [arXiv:1511.05002](https://arxiv.org/abs/1511.05002).
2. **L. Alarie-Vézina, L. Lapointe, and P. Mathieu**, *The $\mathcal{N}=2$ supersymmetric Calogero–Sutherland model and its eigenfunctions*, Adv. Theor. Math. Phys. 25, 535–589 (2021), [arXiv:1801.02421](https://arxiv.org/abs/1801.02421).

> **Need to run without Maple?** See the pure-Python / SymPy port in [`../superpoly/`](../superpoly/) (`superpoly.n2`), which implements $\mathcal{N}=2$ superpartitions, dominance orderings, classical bases, monomial products, Jack norms, CMS Dunkl/Cherednik operators, and loads & verifies all 16 precomputed `Jacks/*.txt` tables.

---

## Mathematical Conventions

An **$\mathcal{N}=2$ superpartition** is represented in Maple as a 4-tuple of lists:
```maple
Lambda := [Lambda_phitheta, Lambda_phi, Lambda_theta, Lambda_z]
```
corresponding to the four sectors of parts in $\mathbb{Q}(\alpha)[z_1,\dots,z_N;\phi_1,\dots,\phi_N;\theta_1,\dots,\theta_N]$:

| Slot | Maple Name | Symbol in Paper | Grassmann Factor | Parts Condition | Diagram Marker |
| :---: | --- | --- | --- | --- | --- |
| 1 | `spart[1]` | $\Lambda^{\phi\theta}$ (`pts`) | $\phi_i \theta_i$ (bosonic, degree 2) | Weakly decreasing, $\ge 0$ | `\yTC` (`"TC"`) |
| 2 | `spart[2]` | $\Lambda^{\phi}$ (`phis`) | $\phi_i$ (fermionic, degree 1) | Strictly decreasing, $\ge 0$ | `\yT` (`"T"`) |
| 3 | `spart[3]` | $\Lambda^{\theta}$ (`thetas`) | $\theta_i$ (fermionic, degree 1) | Strictly decreasing, $\ge 0$ | `\yC` (`"C"`) |
| 4 | `spart[4]` | $\Lambda^{s}$ (`zeds`) | $1$ (bosonic, degree 0) | Weakly decreasing, $> 0$ | box (`""`) |

A **sector** is the 4-tuple `[n, mbar, mubar, mbarbar]` where:
- `n` = total bosonic degree $|\Lambda| = \sum \Lambda_i$,
- `mbar` = $|\Lambda^\phi|$ (number of unpaired $\phi$ variables, $\bar{m}$),
- `mubar` = $|\Lambda^\theta|$ (number of unpaired $\theta$ variables, $\underline{m}$),
- `mbarbar` = $|\Lambda^{\phi\theta}|$ (number of $\phi\theta$ pairs, $\bar{\underline{m}}$).

The **star quatuor** `star_quatuor(spart, mode)` maps $\Lambda$ to 4 ordinary partitions $(\Lambda^{(0)}, \Lambda^{(1)}, \Lambda^{(2)}, \Lambda^{(3)})$ by successively converting circles/triangles into boxes according to `mode` (a permutation of `[1, 2, 3]` = `["TC", "T", "C"]`, default `[1, 2, 3]`). The $\mathcal{N}=2$ dominance order is the componentwise dominance order on this quatuor.

---

## Quick Start (Maple)

Requires Maple with the `Physics`, `ListTools`, `combinat`, `Threads`, and `GroupTheory` packages.

```maple
currentdir("/path/to/N2-Superpolynomials");
read "loadlib.mpl";

# Generate all N=2 superpartitions in sector (n=2, mbar=1, mubar=0, mbarbar=1)
sparts := genN2spart(2, 1, 0, 1);

# Compute N=2 Jack superpolynomials in that sector (in monomial basis m[...])
jacks := sJack_sector(2, 1, 0, 1);

# Compute the exact combinatorial norm of an N=2 Jack superpolynomial
Jack_norm([[1], [0], [], [1]]);
```

> **Fix applied in `loadlib.mpl`**: The original script unconditionally called `read "./lib/sBern_1.mpl"` and `read "./lib/bernsteinLAV.mpl"`, which were never committed to the public repository. `loadlib.mpl` now guards these with `FileTools:-Exists(...)` so startup succeeds cleanly.

---

## Precomputed $\mathcal{N}=2$ Jack Superpolynomials (`Jacks/`)

The `Jacks/` directory contains 16 plain-text Maple assignment tables (`P[Lambda] := ...` expanded in the monomial basis `m[...]`) indexed as `Jacks_<n>_<mbar>_<mubar>_<mbarbar>.txt`:

| File | Sector $(n, \bar{m}, \underline{m}, \bar{\underline{m}})$ |
| --- | --- |
| `Jacks_2_0_1_2.txt` | $(2, 0, 1, 2)$ |
| `Jacks_2_1_0_1.txt` | $(2, 1, 0, 1)$ |
| `Jacks_2_1_1_1.txt` | $(2, 1, 1, 1)$ |
| `Jacks_2_1_1_2.txt` | $(2, 1, 1, 2)$ |
| `Jacks_3_0_0_0.txt` | $(3, 0, 0, 0)$ (ordinary bosonic Jacks) |
| `Jacks_3_1_0_0.txt` | $(3, 1, 0, 0)$ ($\mathcal{N}=1$ sector) |
| `Jacks_3_2_1_0.txt` | $(3, 2, 1, 0)$ |
| `Jacks_3_2_1_1.txt` | $(3, 2, 1, 1)$ |
| `Jacks_3_2_1_2.txt` | $(3, 2, 1, 2)$ |
| `Jacks_4_2_1_0.txt` | $(4, 2, 1, 0)$ |
| `Jacks_4_2_1_1.txt` | $(4, 2, 1, 1)$ |
| `Jacks_4_2_2_1.txt` | $(4, 2, 2, 1)$ |
| `Jacks_4_2_2_2.txt` | $(4, 2, 2, 2)$ |
| `Jacks_5_1_0_1.txt` | $(5, 1, 0, 1)$ |
| `Jacks_5_1_0_2.txt` | $(5, 1, 0, 2)$ |
| `Jacks_5_1_1_1.txt` | $(5, 1, 1, 1)$ |

---

## Documentation

See [`docs/API_REFERENCE.md`](docs/API_REFERENCE.md) for a complete procedure-by-procedure catalog of all 6 modules in `lib/`.
