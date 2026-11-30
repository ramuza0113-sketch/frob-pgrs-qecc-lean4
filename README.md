# `frob-pgrs-qecc-lean4`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24674087.svg)](https://doi.org/10.5281/zenodo.24674087)

**Complete Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) Formal Verification of Explicit $s \times s$ Anti-Unitary NSC Matrices over $\mathbb{F}_{q^2}$ and Infinite Families of Multi-Block Frobenius-Twisted Projective GRS Quantum Stabilizer Codes**

- **Author**: Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan · ORCID: [`0009-0009-8292-5085`](https://orcid.org/0009-0009-8292-5085))
- **Preprint (Paper PDF `v1.0.1`)**: [`10.5281/zenodo.24679949`](https://doi.org/10.5281/zenodo.24679949) (Concept DOI: [`10.5281/zenodo.24674675`](https://doi.org/10.5281/zenodo.24674675))
- **Software Archive (Lean 4 `v1.0.0`)**: [`10.5281/zenodo.24674087`](https://doi.org/10.5281/zenodo.24674087) (Concept DOI: [`10.5281/zenodo.24674086`](https://doi.org/10.5281/zenodo.24674086))
- **Toolchain**: `leanprover/lean4:v4.35.0` · `mathlib4 @ v4.35.0` (`autoImplicit = false`)
- **Verification Status**: **3,854 lines** across 5 strictly decoupled modules · **0 `sorry`** · **0 custom axioms** · **0 compiler warnings**
- **License**: Apache-2.0

---

## Overview of Formalized Mathematical Results

Across **every prime power $q = p^e \ge 2$** (both odd and even characteristic, with zero modular or divisibility conditions):

1. **Constructive Resolution of Meng Cao's Open Problem 5.2(b) (2022/2024) & Jitman–Mankean's $s \ge 3$ Open Table (2017) (`Theorem A`)**:
   For every integer $2 \le s \le q$, we construct an explicit $s \times s$ Non-Singular-by-Columns (NSC) matrix $A_s \in \mathbb{F}_{q^2}^{s \times s}$ satisfying
   $$A_s A_s^\dagger = J_s \qquad \text{and} \qquad A_s^\dagger J_s A_s = I_s,$$
   where $J_s = (\delta_{i+j,\,s-1})_{0 \le i,j < s}$ is the $s \times s$ anti-identity matrix, via base-field Cauchy–Hankel Gram matrices and an $(s-1)$-step nilpotent sub-diagonal filtration on the lower unitriangular group $\mathcal{U}_s(\mathbb{F}_{q^2})$.
2. **Self-Contained NSC Matrix-Product Duality & Characteristic-Free Symplectic Stabilizer Reduction (`Nodes L7 & L8`)**:
   Without assuming external unformalized coding-theory bounds, we formalize the exact dimension $\sum_{u=1}^s m_u$, Hermitian self-orthogonality $C \subseteq C^{\perp_H}$, exact Hermitian dual decomposition, a self-contained pigeonhole proof of the dual minimum distance bound $d(C^{\perp_H}) \ge \min_{1 \le u \le s} (s + 1 - u)\, d(C_u^{\perp_H})$, and a characteristic-independent $\mathbb{F}_q$-basis $\{1, \vartheta\}$ reduction to pure $[[n, n - 2m, \ge d]]_q$ symplectic stabilizer codes.
3. **Exact Criterion & Closed-Form Multipliers for Frobenius-Twisted PGRS Pairs (`Theorem B`) and Four Explicit HSO Families (`Theorem C`)**:
   On $n_0 \in [2, q^2 + 1]$ distinct points $S \subseteq \mathrm{PG}(1, q^2)$, nowhere-zero multipliers $(\mathbf{u}, \mathbf{v})$ with $\mathrm{PGRS}_{m_a}(S^{(q)}, \mathbf{u}) \perp_H \mathrm{PGRS}_{m_b}(S, \mathbf{v})$ ($m_a, m_b \ge 1$, $m_a + m_b \le n_0$) exist **if and only if** $(n_0, m_a + m_b) \ne (q^2 + 1, q^2)$, with closed-form projective Cauchy–Lagrange scaling formulas in all valid cases, complemented by four closed-form Hermitian self-orthogonal $\mathrm{PGRS}$ families (**M1**–**M4**) for odd $s$.
4. **Master Infinite Family & Harmonic-Redundancy Even-Block Corollary (`Theorem D & Corollary 6.2`)**:
   Combining the decoupled Upper and Lower Layers yields explicit pure $q$-ary stabilizer codes
   $$\left[\!\left[\, s n_0,\;\; s n_0 - 2 \sum_{u=1}^s m_u,\;\; \ge \min_{1 \le u \le s} (s + 1 - u)(m_u + 1) \,\right]\!\right]_q$$
   for all prime powers $q = p^e \ge 2$ and all $2 \le s \le q$, instantiated concretely over `GaloisField p e`.

---

## Two-Layer Module Architecture & Theorem Correspondence

The codebase enforces a strict **acyclic two-layer module boundary**: the Upper Layer (`AntiUnitaryNSC.lean` and `MatrixProductQECC.lean`) has **zero dependency** on `FrobeniusPGRS.lean` and applies to arbitrary linear component codes over $\mathbb{F}_{q^2}$.

| Module | Lines | Paper / Blueprint Node | Principal Lean 4 Declarations |
| :--- | ---: | :--- | :--- |
| `FrobPgrsQecc/FieldLemmas.lean` | 556 | **Nodes L1, L2, L3** (Lemmas II.1–II.3) | `frob_frob`, `frob_eq_self_iff`, `exists_norm_eq_of_ne_zero`, `exists_trace_eq_one`, `euler_lagrange_coeff`, `proj_cauchy_lagrange_eq_zero` |
| `FrobPgrsQecc/AntiUnitaryNSC.lean` | 727 | **Nodes L4, L5, L6 & Theorem A** (Lemmas III.2–III.4, Theorem III.5) | `IsNSC`, `isNSC_scaledVandermonde`, `IsNSC.mul_left_of_isLowerUnitriangular`, `hankel_gram_unitriangular_and_symm`, `subdiag_step_correct`, `explicitAntiUnitaryNSC_spec`, `exists_antiUnitary_nsc` |
| `FrobPgrsQecc/MatrixProductQECC.lean` | 713 | **Nodes L7 & L8** (Theorems IV.1–IV.2) | `matrixProductCode`, `finrank_matrixProductCode`, `matrixProductCode_self_orthogonal`, `mem_hermDual_matrixProductCode_iff`, `matrixProductCode_dual_dist_bound`, `PureSymplecticStabilizerCode`, `hermitianToPureStabilizer` |
| `FrobPgrsQecc/FrobeniusPGRS.lean` | 1,398 | **Nodes L9, L10, Theorem B & Theorem C** (Lemmas V.2–V.3, Theorems V.4–V.5) | `pgrsCode`, `finrank_pgrsCode`, `pgrsCode_hermDual_dist`, `exists_rootFree_homog_iff`, `exists_frob_pgrs_orth_iff`, `exists_frob_pgrs_orth_scaling`, `hso_family_M1`, `hso_family_M2`, `hso_family_M3`, `hso_family_M4` |
| `FrobPgrsQecc/MainTheorem.lean` | 427 | **Master Theorem D & Corollary** (Theorem VI.1, Corollary VI.2) | `MiddleHSOFamily.exists_hso_scaling`, `master_multiBlock_frobenius_pgrs_qecc`, `even_block_harmonic_qecc`, `primePower_multiBlock_frobenius_pgrs_qecc` |
| `FrobPgrsQecc.lean` | 33 | Root library export | Re-exports all five modules |

---

## Reproducible Local Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`).

```bash
# 1. Fetch precompiled Mathlib v4.35.0 cache
lake exe cache get

# 2. Build all modules (verifies 0 errors and 0 warnings)
lake build

# 3. Audit kernel axioms for all 26 core theorems and definitions
lake env lean scripts/verify_axioms.lean
```

Every theorem and construction in `scripts/verify_axioms.lean` prints:
```text
'...' depends on axioms: [propext, Classical.choice, Quot.sound]
```
confirming complete absence of `sorryAx` and custom axioms.
