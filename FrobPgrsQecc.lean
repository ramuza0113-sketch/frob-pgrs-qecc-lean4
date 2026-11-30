module

public import FrobPgrsQecc.FieldLemmas
public import FrobPgrsQecc.AntiUnitaryNSC
public import FrobPgrsQecc.MatrixProductQECC
public import FrobPgrsQecc.FrobeniusPGRS
public import FrobPgrsQecc.MainTheorem

/-!
# `FrobPgrsQecc` — Root Library Export

Formal Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) proof of the general infinite family of multi-block
Frobenius-twisted projective GRS quantum error-correcting codes and explicit `s × s` anti-unitary
NSC matrices over `𝔽_{q^2}` across all prime powers `q = p^e ≥ 2`:

1. `FrobPgrsQecc.FieldLemmas`: Nodes **L1**–**L3** (Frobenius involution, norm surjectivity,
   characteristic-free trace-`1` element, affine & projective Cauchy–Lagrange vanishing).
2. `FrobPgrsQecc.AntiUnitaryNSC`: Nodes **L4**–**L6** and **Theorem A** (explicit `s × s` NSC
   matrices `A_s` with `A_s A_s† = J_s` for all `2 ≤ s ≤ q`, resolving Meng Cao's Open Problem
   5.2(b) and Jitman–Mankean's `s ≥ 3` open table; zero PGRS dependency).
3. `FrobPgrsQecc.MatrixProductQECC`: Nodes **L7**–**L8** (exact matrix-product dimension, Hermitian
   self-orthogonality, self-contained NSC dual distance bound, and pure `q`-ary symplectic
   stabilizer code reduction; zero PGRS dependency).
4. `FrobPgrsQecc.FrobeniusPGRS`: Nodes **L9**–**L10**, **Theorem B**, and **Theorem C** (MDS
   projective GRS codes, root-free homogeneous polynomials on `PG(1, q^2)`, iff criterion and
   closed-form Frobenius-pair orthogonality, and HSO families **M1**–**M4**).
5. `FrobPgrsQecc.MainTheorem`: **Master Theorem D**, **Even-Block Harmonic Corollary**, and
   concrete prime-power instantiation over `GaloisField p e`.
-/

@[expose] public section

end
