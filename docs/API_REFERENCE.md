# `N2-Superpolynomials` Maple API Reference

Complete index of the 6 Maple library files in `lib/`, grouped by responsibility.

---

## 1. `lib/sparts.mpl` — $\mathcal{N}=2$ Superpartitions, Dominance & Hooks (542 lines)

- **Validation & Sector Queries**:
  - `isSectorValid(n, mbar, mubar, mbarbar)` — checks $n \ge \binom{\bar{m}}{2} + \binom{\underline{m}}{2}$.
  - `isSpartValid(spart)` — validates 4-list format, non-negativity, strict decrease of $\Lambda^\phi$ and $\Lambda^\theta$.
  - `giveSpartSector(spart)` — returns `[n, mbar, mubar, mbarbar]`.
  - `ell(spart)` — total length (number of parts across all 4 components).
- **Generation & Sorting**:
  - `genN2spart(n, mbar, mubar, mbarbar, mode:=[1,2,3])` — generates all $\mathcal{N}=2$ superpartitions in a sector sorted by dominance.
  - `genN1spart(n, m)` — special case $\bar{m}=\bar{\underline{m}}=0$.
  - `genSpartDist(n, ell)` — distinct partitions of $n$ of length $\ell$ allowing $0$.
  - `spart_sort(sparts, mode)`, `super_pol_sort(expr, sym, sector, mode)`.
- **Notations & Quatuor**:
  - `switch_notation(spart, numbering, uniquenum, mode)` / `reverse_notation(spart)` — converts between 4-tuple and row-annotated diagram form `[[val, "TC"|"T"|"C"|"", tag], ...]`.
  - `lambda_box`, `lambda_phitheta`, `lambda_phitheta_phi`, `lambda_phitheta_phi_theta`, `lambda_circle(spart, circs)`.
  - `star_quatuor(spart, mode)` — returns the 4-tuple of ordinary partitions $(\Lambda^{(0)}, \Lambda^{(1)}, \Lambda^{(2)}, \Lambda^{(3)})$.
- **Orders & Hooks**:
  - `compare_dominance(part1, part2)`, `sCompareDominance(spart1, spart2, mode)`.
  - `compare_bruhat(comp1, comp2)` — Baker–Forrester (`q-alg/9612003`) composition order.
  - `sKeep_smaller_sparts`, `give_greatest_spart`, `give_smallest_spart`.
  - `arm_part`, `leg_part`, `co_arm_part`, `co_leg_part`, `conjugate_part`.
  - `Jack_norm(spart, mode)` — exact combinatorial formula for $\langle P_\Lambda, P_\Lambda \rangle_\alpha$ in $\mathcal{N}=2$.
  - `down_hook(spart, mode)` — lower hook product $h^{\downarrow}_\Lambda(\alpha)$.

## 2. `lib/types.mpl` — Maple Type Predicates (122 lines)

Registers custom Maple `type/...` predicates:
- `pN2spart`, `superindexed`, `superbase`.
- Variable types: `z_var`, `AC_phi`, `AC_theta`, `a_indet`, `b_indet`.
- Basis symbol types: `monomial_symbolic` (`m[...]`), `powersum_symbolic` (`p[...]`), `homogeneous_symbolic` (`h[...]`), `elementary_symbolic` (`e[...]`), `g_symbolic` (`g[...]`), `schur_symbolic` (`s[...]`), `schurEtoile_symbolic` (`sEt[...]`), `schurbar_symbolic` (`sbar[...]`), `schurbarEtoile_symbolic` (`sbarEt[...]`), `ep_symbolic` (`ep[...]`), `ph_symbolic` (`ph[...]`), `jack_symbolic` (`P[...]`).
- `super_whattype(expr)` — detects the active basis type of an expression.

## 3. `lib/operators.mpl` — Symmetry, Dunkl–Cherednik & Hecke Operators (374 lines)

- **Permutation & Superspace Exchange Operators**:
  - `Kzij(poly, i, j)` — swaps $z_i \leftrightarrow z_j$.
  - `kappa_ij(poly, i, j)` — swaps $(\phi_i,\theta_i) \leftrightarrow (\phi_j,\theta_j)$.
  - `Kscrypt_ij(poly, [i, j])` — diagonal exchange $\mathcal{K}_{ij} = K_{ij}\kappa_{ij}$.
  - `Ksigma_j(poly, sigma)`, `Kw(poly, forceVars)` — full superspace symmetrization.
  - `AntiSymetrize(poly, indices)`, `Var_Symmetrize(poly, indices)`.
- **Dunkl–Cherednik Operators**:
  - `Dunkl_i_n(i, n, poly, Nin, parameter:=beta)` — $n$-th power of the Cherednik–Dunkl operator $d_i$ with $\beta = 1/\alpha$.
- **Coxeter / Hecke Algebra & Non-Symmetric Macdonald Operators**:
  - `gen_coxeter_rep_of_SN(N)`, `restricted_coxeter_rep(n1, n2, N)`, `SNcheckCoxeter(...)`.
  - `opTi(i, expr_z, N)`, `inv_opTi`, `opT_sigma`, `tSymmetrize`, `tantiSymmetrize`, `tVandermonde`.
  - `opTaui(i, expr)` ($z_i \mapsto q z_i$), `var_omega`, `opYi(i, expr, N)` (Cherednik $Y_i$), `eigen_val_opYi(i, eta)`.

## 4. `lib/CMS.mpl` — $\mathcal{N}=2$ Supersymmetric Calogero–Sutherland Model (260 lines)

- `Hpoly(poly)` / `HcmsPolyM(expr_in_m)` — the $\mathcal{N}=2$ sCMS Hamiltonian in variables $(z_i, \phi_i, \theta_i)$ and in the monomial basis $m_\Lambda$:
  $$\mathcal{H}_{\text{sCMS}} = \sum_{i=1}^N (z_i \partial_{z_i})^2 + \beta \sum_{i<j} \left[ \frac{z_i + z_j}{z_i - z_j}(z_i \partial_{z_i} - z_j \partial_{z_j}) - \frac{2 z_i z_j}{(z_i - z_j)^2}(1 - \kappa_{ij}) \right].$$
- `H_n(n, poly)` / `mH_n(n, poly_in_m)` — higher commuting bosonic Hamiltonians $\sum_i d_i^n$.
- `project_var_sector(poly_z, var, sector)` — projects onto fixed Grassmann variable blocks `"pt"`, `"p"`, `"t"`.
- `Ibarbar_n`, `Ibar_n`, `Iubar_n`, `expI_n` — fermionic/mixed conserved charges lifting degeneracies of $\mathcal{H}_{\text{sCMS}}$ in $\mathcal{N}=2$.
- `VAP_I(spart, i, N)` — eigenvalue formula for the conserved charges $I_n$.

## 5. `lib/basis.mpl` — Symmetric Superfunction Bases, Conversions & Jack/Macdonald Construction (2104 lines)

- **Variable Expansions**: `m_in_z`, `p_in_z`, `z_to_m`, `z_to_p`, `m2n_expr`.
- **Monomial Product Algorithm** (Appendix B of `arXiv:1511.05002`): `spart_monomial_product`, `add_sparts_notated`, `give_coeff_sparts`, `two_monomial_product`, `expr_mono_prod`.
- **Classical Basis Conversions**: `e_en_m`, `e2m`, `m_en_e`, `m_en_h`, `one_p2m`, `transition_matrix_p2m`, `transition_matrix_m2p`, `p_to_m`, `m_to_p`, `LinBaseConvert`, `N1LinBaseConvert`, `get_h`, `N2m_to_h`.
- **Scalar Products & Automorphisms**: `zlambda`, `norm_p`, `scalar_prod_powersum`, `monomial_scalar_prod`, `qt_zLambda`, `qt_monomial_scalar_prod`, `N2omega_alpha_p_lambda`, `N2omega_m`, `N1omega_monomial`, `rho_on_expr`, `omega_on_expr`.
- **Jack Superpolynomials ($\mathcal{N}=2$)**:
  - `nsJack(comp, N)` — non-symmetric Jack polynomials via Dunkl operators.
  - `genSuperJack`, `gen2SuperJack`, `exp_fns_Jack` — symmetrization construction from non-symmetric Jacks (`arXiv:1801.02421`).
  - `sJack_sector`, `sJack_spart` — Gram–Schmidt construction over a sector for any ordering `mode`.
  - `check_norms`, `check_specialize`, `calc_specialize_E`, `specialize_E`, `m_expr_to_jacks`.
- **Macdonald & Super-Schur Utilities** ($\mathcal{N}=1$ & experimental $\mathcal{N}=2$): `nsMacdo`, `sMacdo_sector`, `sMacdo_spart`, `sMacdo_NS`, `sSchur_en_m`, `sSchurBar_en_m`, `sSchurEtoile_en_m`, `sSchurBarEtoile_en_m`, `SuperConjugate`, `BGamma_1_n`, `FGamma_n` (Bernstein operators!).

## 6. `lib/visual.mpl` — LaTeX Diagram & Expression Formatting (126 lines)

- `DiagLatex(spart, size)` — exports an $\mathcal{N}=2$ superpartition diagram using custom LaTeX macros (`\superY`, `\superYsmall`, `\yC`, `\yT`, `\yTC`).
- `SpartLatex(spart)` — formats `Lambda` as `{(\Lambda^{\phi\theta};\, \Lambda^{\phi};\, \Lambda^{\theta};\, \Lambda^s)}`.
- `superLatex(expr)` — writes sorted monomial expansions directly to LaTeX `gather*` blocks in `out.txt`.
