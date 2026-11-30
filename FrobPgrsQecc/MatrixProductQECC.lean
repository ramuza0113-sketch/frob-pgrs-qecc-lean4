module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import FrobPgrsQecc.AntiUnitaryNSC

/-!
# Upper Layer II: Anti-Unitary NSC Matrix-Product Duality & Stabilizer Reduction (Nodes L7, L8)

This module formalizes Section 4 of the Phase 2 Proof Blueprint **strictly decoupled from PGRS**
(importing only `Mathlib` and `FrobPgrsQecc.AntiUnitaryNSC`):

* **Node L7**: For any `s × s` Non-Singular-by-Columns (`IsNSC`) matrix `A ∈ Fqq^{s × s}`
  satisfying `A * A† = J_s` and `A† * J_s * A = I_s`, and any `Fqq`-linear component codes
  `C_0, ..., C_{s-1} ⊆ Fqq^{n₀}`:
  1. `finrank Fqq [C_{s-1}, ..., C_0] A = ∑_u finrank Fqq C_u`.
  2. If `C_u ≤ hermDual Fq (C_{u.rev})` for all `u`, then `C ≤ hermDual Fq C`.
  3. Exact Hermitian dual identity and self-contained pigeonhole proof of the dual minimum
     distance bound `wt(Z) ≥ min_u (s - u) d(C_u^{⊥_H})`.
* **Node L8**: Characteristic-independent Hermitian-to-symplectic stabilizer reduction producing
  a pure `[[n, n - 2m, ≥ d]]_q` symplectic stabilizer code over `Fq`.
-/

@[expose] public section

namespace FrobPgrsQecc

open Matrix Finset

/-! ## Section 1: Hamming Weight, Hermitian Inner Product, and Hermitian Dual -/

/-- Hamming weight `|{i : v i ≠ 0}|` of a finitely-indexed vector `v : ι → R`. -/
def hammingWt {R : Type*} [Zero R] [DecidableEq R] {ι : Type*} [Fintype ι] (v : ι → R) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

@[simp]
theorem hammingWt_zero {R : Type*} [Zero R] [DecidableEq R] {ι : Type*} [Fintype ι] :
    hammingWt (0 : ι → R) = 0 := by
  simp [hammingWt]

theorem hammingWt_pos_of_ne_zero {R : Type*} [Zero R] [DecidableEq R] {ι : Type*} [Fintype ι]
    {v : ι → R} (hv : v ≠ 0) : 1 ≤ hammingWt v := by
  have hex : ∃ i : ι, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem hammingWt_prod_eq_sum {R : Type*} [Zero R] [DecidableEq R]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (Z : ι₁ × ι₂ → R) :
    hammingWt Z = ∑ i : ι₁, hammingWt (fun j : ι₂ => Z (i, j)) := by
  simp only [hammingWt, Finset.card_filter]
  exact Fintype.sum_prod_type _

section HermitianInner

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]

/-- `q`-conjugate Hermitian inner product `⟨x, y⟩_H = ∑_i x_i (y_i)^q` on `ι → Fqq`. -/
def hermInner {ι : Type*} [Fintype ι] (x y : ι → Fqq) : Fqq :=
  ∑ i : ι, x i * frob Fq (y i)

@[simp]
theorem hermInner_zero_left {ι : Type*} [Fintype ι] (y : ι → Fqq) :
    hermInner Fq (0 : ι → Fqq) y = 0 := by
  simp [hermInner]

@[simp]
theorem hermInner_zero_right {ι : Type*} [Fintype ι] (x : ι → Fqq) :
    hermInner Fq x (0 : ι → Fqq) = 0 := by
  simp [hermInner]

theorem hermInner_add_left {ι : Type*} [Fintype ι] (x₁ x₂ y : ι → Fqq) :
    hermInner Fq (x₁ + x₂) y = hermInner Fq x₁ y + hermInner Fq x₂ y := by
  simp only [hermInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem hermInner_add_right {ι : Type*} [Fintype ι] (x y₁ y₂ : ι → Fqq) :
    hermInner Fq x (y₁ + y₂) = hermInner Fq x y₁ + hermInner Fq x y₂ := by
  simp only [hermInner, Pi.add_apply, frob_add, mul_add, Finset.sum_add_distrib]

theorem hermInner_smul_left {ι : Type*} [Fintype ι] (a : Fqq) (x y : ι → Fqq) :
    hermInner Fq (a • x) y = a * hermInner Fq x y := by
  simp only [hermInner, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem hermInner_smul_right {ι : Type*} [Fintype ι] (a : Fqq) (x y : ι → Fqq) :
    hermInner Fq x (a • y) = frob Fq a * hermInner Fq x y := by
  simp only [hermInner, Pi.smul_apply, smul_eq_mul, frob_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Hermitian dual code `C^{⊥_H} = { w ∈ Fqq^ι : ∀ c ∈ C, ⟨c, w⟩_H = 0 }`. -/
def hermDual {ι : Type*} [Fintype ι] (C : Submodule Fqq (ι → Fqq)) :
    Submodule Fqq (ι → Fqq) where
  carrier := { w | ∀ c ∈ C, hermInner Fq c w = 0 }
  zero_mem' := fun c _ => hermInner_zero_right Fq c
  add_mem' := fun {w₁ w₂} hw₁ hw₂ c hc => by
    rw [hermInner_add_right, hw₁ c hc, hw₂ c hc, add_zero]
  smul_mem' := fun a {w} hw c hc => by
    rw [hermInner_smul_right, hw c hc, mul_zero]

@[simp]
theorem mem_hermDual_iff {ι : Type*} [Fintype ι]
    {C : Submodule Fqq (ι → Fqq)} {w : ι → Fqq} :
    w ∈ hermDual Fq C ↔ ∀ c ∈ C, hermInner Fq c w = 0 :=
  Iff.rfl

variable {Fq} [Fintype Fqq]

theorem frob_hermInner (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {ι : Type*} [Fintype ι] (x y : ι → Fqq) :
    frob Fq (hermInner Fq x y) = hermInner Fq y x := by
  simp only [hermInner, map_sum (frob Fq), frob_mul, frob_frob hq2, mul_comm]

theorem hermInner_eq_zero_comm (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {ι : Type*} [Fintype ι] (x y : ι → Fqq) :
    hermInner Fq x y = 0 ↔ hermInner Fq y x = 0 := by
  constructor <;> intro h
  · rw [← frob_hermInner hq2 x y, h, frob_zero]
  · rw [← frob_hermInner hq2 y x, h, frob_zero]

theorem le_hermDual_symm (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {ι : Type*} [Fintype ι] {C₁ C₂ : Submodule Fqq (ι → Fqq)}
    (h : C₁ ≤ hermDual Fq C₂) : C₂ ≤ hermDual Fq C₁ := by
  intro c₂ hc₂ c₁ hc₁
  exact (hermInner_eq_zero_comm hq2 c₂ c₁).mp (h hc₁ c₂ hc₂)

end HermitianInner

/-! ## Section 2: Node L7 — Anti-Unitary NSC Matrix-Product Code Duality & Distance -/

section NodeL7

/-- Flatten an `n₀ × s` matrix into a vector indexed by `Fin n₀ × Fin s`. -/
def matToVec {R : Type*} {n₀ s : ℕ} (M : Matrix (Fin n₀) (Fin s) R) :
    Fin n₀ × Fin s → R :=
  fun p => M p.1 p.2

/-- Unflatten a vector indexed by `Fin n₀ × Fin s` into an `n₀ × s` matrix. -/
def vecToMat {R : Type*} {n₀ s : ℕ} (v : Fin n₀ × Fin s → R) :
    Matrix (Fin n₀) (Fin s) R :=
  Matrix.of fun j c => v (j, c)

@[simp]
theorem vecToMat_matToVec {R : Type*} {n₀ s : ℕ} (M : Matrix (Fin n₀) (Fin s) R) :
    vecToMat (matToVec M) = M := by
  ext j c
  rfl

@[simp]
theorem matToVec_vecToMat {R : Type*} {n₀ s : ℕ} (v : Fin n₀ × Fin s → R) :
    matToVec (vecToMat v) = v := by
  ext ⟨j, c⟩
  rfl

/-- Assemble an `s`-tuple of length-`n₀` column vectors in reversed block order
`[c_{s-1}, ..., c_0]` (`col_i = c (i.rev)`), matching `[c_s, c_{s-1}, ..., c_1]` in Blueprint
Lemma 4.1. -/
def revColMatrix {R : Type*} {n₀ s : ℕ} (c : Fin s → (Fin n₀ → R)) :
    Matrix (Fin n₀) (Fin s) R :=
  Matrix.of fun j i => c i.rev j

/-- Assemble an `s`-tuple of length-`n₀` column vectors in forward block order `[w_0, ..., w_{s-1}]`. -/
def fwdColMatrix {R : Type*} {n₀ s : ℕ} (w : Fin s → (Fin n₀ → R)) :
    Matrix (Fin n₀) (Fin s) R :=
  Matrix.of fun j i => w i j

/-- `Fqq`-linear encoding map `(c_0, ..., c_{s-1}) ↦ matToVec ([c_{s-1}, ..., c_0] * A)` from
`∀ u : Fin s, C u` into `Fin n₀ × Fin s → Fqq`. -/
def mpEncodeLinear {Fqq : Type*} [Field Fqq] {n₀ s : ℕ}
    (C : Fin s → Submodule Fqq (Fin n₀ → Fqq))
    (A : Matrix (Fin s) (Fin s) Fqq) :
    (∀ u : Fin s, C u) →ₗ[Fqq] (Fin n₀ × Fin s → Fqq) where
  toFun c := matToVec (revColMatrix (fun u => (c u).1) * A)
  map_add' c₁ c₂ := by
    ext ⟨j, k⟩
    simp only [matToVec, Matrix.mul_apply, revColMatrix, Matrix.of_apply, Pi.add_apply,
      Submodule.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext ⟨j, k⟩
    simp only [matToVec, Matrix.mul_apply, revColMatrix, Matrix.of_apply, Pi.smul_apply,
      Submodule.coe_smul_of_tower, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- The `s`-block matrix-product code `C = [C_{s-1}, ..., C_0] * A ⊆ Fqq^{n₀ × s}`. -/
def matrixProductCode {Fqq : Type*} [Field Fqq] {n₀ s : ℕ}
    (C : Fin s → Submodule Fqq (Fin n₀ → Fqq))
    (A : Matrix (Fin s) (Fin s) Fqq) :
    Submodule Fqq (Fin n₀ × Fin s → Fqq) :=
  LinearMap.range (mpEncodeLinear C A)

/-- **Node L7(1)**: If `A` is invertible (`∃ B, A * B = 1`), then
`finrank Fqq (matrixProductCode C A) = ∑ u : Fin s, finrank Fqq (C u)`. -/
theorem finrank_matrixProductCode {Fqq : Type*} [Field Fqq] {n₀ s : ℕ}
    (C : Fin s → Submodule Fqq (Fin n₀ → Fqq))
    {A B : Matrix (Fin s) (Fin s) Fqq} (hAB : A * B = 1) :
    Module.finrank Fqq (matrixProductCode C A) = ∑ u : Fin s, Module.finrank Fqq (C u) := by
  have hinj : Function.Injective (mpEncodeLinear C A) := by
    intro c₁ c₂ hEq
    have hmat : revColMatrix (fun u => (c₁ u).1) * A =
        revColMatrix (fun u => (c₂ u).1) * A := by
      rw [← vecToMat_matToVec (revColMatrix (fun u => (c₁ u).1) * A),
        ← vecToMat_matToVec (revColMatrix (fun u => (c₂ u).1) * A)]
      exact congr_arg vecToMat hEq
    have hmulB : (revColMatrix (fun u => (c₁ u).1) * A) * B =
        (revColMatrix (fun u => (c₂ u).1) * A) * B := congr_arg (· * B) hmat
    simp only [Matrix.mul_assoc, hAB, Matrix.mul_one] at hmulB
    ext u j
    have hij := congr_fun (congr_fun hmulB j) u.rev
    dsimp only [revColMatrix, Matrix.of_apply] at hij
    rwa [Fin.rev_rev] at hij
  let equiv : (∀ u : Fin s, C u) ≃ₗ[Fqq] matrixProductCode C A :=
    LinearEquiv.ofInjective (mpEncodeLinear C A) hinj
  rw [← equiv.finrank_eq, Module.finrank_pi_fintype]

section HermMP

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]

omit [Fintype Fqq] in
/-- **Node L7(2)**: Under `A * A† = J_s`, if `C_u ≤ (C_{u.rev})^{⊥_H}` for every `u : Fin s`,
then `matrixProductCode C A` is Hermitian self-orthogonal (`C ≤ C^{⊥_H}`). -/
theorem matrixProductCode_self_orthogonal
    {n₀ s : ℕ} {C : Fin s → Submodule Fqq (Fin n₀ → Fqq)}
    {A : Matrix (Fin s) (Fin s) Fqq}
    (hAA : A * hermAdj Fq A = flipMat Fqq s)
    (horth : ∀ u : Fin s, C u ≤ hermDual Fq (C u.rev)) :
    matrixProductCode C A ≤ hermDual Fq (matrixProductCode C A) := by
  rintro y ⟨c', rfl⟩ x ⟨c, rfl⟩
  let M_in := revColMatrix (fun u => (c u).1)
  let N_in := revColMatrix (fun u => (c' u).1)
  change hermInner Fq (matToVec (M_in * A)) (matToVec (N_in * A)) = 0
  have htrace : hermInner Fq (matToVec (M_in * A)) (matToVec (N_in * A)) =
      ∑ r : Fin s, hermInner Fq (fun j => M_in j r.rev) (fun j => N_in j r) := by
    simp only [hermInner, matToVec]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ j : Fin n₀,
        ∑ k : Fin s, (M_in * A) j k * frob Fq ((N_in * A) j k) =
          ∑ r : Fin s, M_in j r.rev * frob Fq (N_in j r) := by
      intro j
      calc ∑ k : Fin s, (M_in * A) j k * frob Fq ((N_in * A) j k)
          = ((M_in * A) * hermAdj Fq (N_in * A)) j j := by
            simp [Matrix.mul_apply]
        _ = (M_in * (A * hermAdj Fq A) * hermAdj Fq N_in) j j := by
            rw [hermAdj_mul]; simp only [Matrix.mul_assoc]
        _ = ((M_in * flipMat Fqq s) * hermAdj Fq N_in) j j := by
            rw [hAA]
        _ = ∑ r : Fin s, M_in j r.rev * frob Fq (N_in j r) := by
            rw [Matrix.mul_apply]
            simp only [mul_flipMat_apply, hermAdj_apply]
    simp_rw [hrow]
    exact Finset.sum_comm
  rw [htrace]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hcr : (c r).1 ∈ C r.rev.rev := by
    rw [Fin.rev_rev]
    exact (c r).2
  have hsub : hermInner Fq (c r).1 (c' r.rev).1 = 0 :=
    horth r.rev (c' r.rev).2 (c r).1 hcr
  have hM_col : (fun j => M_in j r.rev) = (c r).1 := by
    ext j
    dsimp only [M_in, revColMatrix]
    rw [Matrix.of_apply, Fin.rev_rev]
  have hN_col : (fun j => N_in j r) = (c' r.rev).1 := by
    ext j
    rfl
  rw [hM_col, hN_col]
  exact hsub

/-- **Node L7(3a)**: Exact characterization of `(matrixProductCode C A)^{⊥_H}` as
`{ [w_0, ..., w_{s-1}] A : w_u ∈ C_u^{⊥_H} }`. -/
theorem mem_hermDual_matrixProductCode_iff
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ s : ℕ} {C : Fin s → Submodule Fqq (Fin n₀ → Fqq)}
    {A : Matrix (Fin s) (Fin s) Fqq}
    (hleft : hermAdj Fq A * flipMat Fqq s * A = 1)
    (Z : Fin n₀ × Fin s → Fqq) :
    Z ∈ hermDual Fq (matrixProductCode C A) ↔
      ∃ w : Fin s → (Fin n₀ → Fqq),
        (∀ u : Fin s, w u ∈ hermDual Fq (C u)) ∧
        Z = matToVec (fwdColMatrix w * A) := by
  let Zmat := vecToMat Z
  let Wmat := Zmat * hermAdj Fq A * flipMat Fqq s
  let w₀ : Fin s → (Fin n₀ → Fqq) := fun u j => Wmat j u
  have hinner_decomp : ∀ c : ∀ u : Fin s, C u,
      hermInner Fq (mpEncodeLinear C A c) Z =
        ∑ u : Fin s, hermInner Fq (c u).1 (w₀ u) := by
    intro c
    let M_in := revColMatrix (fun u => (c u).1)
    change hermInner Fq (matToVec (M_in * A)) Z = _
    simp only [hermInner, matToVec]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ j : Fin n₀,
        ∑ k : Fin s, (M_in * A) j k * frob Fq (Z (j, k)) =
          ∑ u : Fin s, (c u).1 j * frob Fq (w₀ u j) := by
      intro j
      calc ∑ k : Fin s, (M_in * A) j k * frob Fq (Z (j, k))
          = ((M_in * A) * hermAdj Fq Zmat) j j := by
            simp [Matrix.mul_apply, Zmat, vecToMat]
        _ = (M_in * hermAdj Fq (Zmat * hermAdj Fq A)) j j := by
            rw [hermAdj_mul, hermAdj_hermAdj hq2, Matrix.mul_assoc]
        _ = ∑ i : Fin s, M_in j i * frob Fq ((Zmat * hermAdj Fq A) j i) := by
            simp [Matrix.mul_apply]
        _ = ∑ u : Fin s, M_in j u.rev * frob Fq ((Zmat * hermAdj Fq A) j u.rev) := by
            exact (Equiv.sum_comp (Equiv.ofBijective Fin.rev
              (Function.Involutive.bijective Fin.rev_rev))
              (fun i => M_in j i * frob Fq ((Zmat * hermAdj Fq A) j i))).symm
        _ = ∑ u : Fin s, (c u).1 j * frob Fq (w₀ u j) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [M_in, revColMatrix, w₀, Wmat]
            rw [Matrix.of_apply, Fin.rev_rev, mul_flipMat_apply]
    simp_rw [hrow]
    exact Finset.sum_comm
  constructor
  · intro hZ
    refine ⟨w₀, fun u x hx => ?_, ?_⟩
    · let c_single : ∀ v : Fin s, C v := fun v =>
        if hv : v = u then ⟨x, hv ▸ hx⟩ else 0
      have hzero := hZ (mpEncodeLinear C A c_single) ⟨c_single, rfl⟩
      rw [hinner_decomp c_single] at hzero
      rw [Finset.sum_eq_single u] at hzero
      · simpa [c_single] using hzero
      · intro v _ hvu
        simp [c_single, hvu]
      · intro hu_not
        exact (hu_not (Finset.mem_univ u)).elim
    · have hWA : Wmat * A = Zmat := by
        calc Wmat * A
            = Zmat * (hermAdj Fq A * flipMat Fqq s * A) := by
              simp only [Wmat, Matrix.mul_assoc]
          _ = Zmat := by
              rw [hleft, Matrix.mul_one]
      have hfw : fwdColMatrix w₀ = Wmat := by
        ext j u; rfl
      rw [hfw, hWA, matToVec_vecToMat]
  · rintro ⟨w, hw, rfl⟩
    have hw_eq : w = w₀ := by
      have hZmat : Zmat = fwdColMatrix w * A := vecToMat_matToVec _
      have hright : A * (hermAdj Fq A * flipMat Fqq s) = 1 :=
        mul_eq_one_comm.mpr (by simpa only [Matrix.mul_assoc] using hleft)
      have hW_eq : Wmat = fwdColMatrix w := by
        calc Wmat = (fwdColMatrix w * A) * (hermAdj Fq A * flipMat Fqq s) := by
              simp only [Wmat, hZmat, Matrix.mul_assoc]
          _ = fwdColMatrix w := by
              rw [Matrix.mul_assoc, hright, Matrix.mul_one]
      ext u j
      change w u j = Wmat j u
      rw [hW_eq]
      rfl
    rintro _ ⟨c, rfl⟩
    rw [hinner_decomp c, ← hw_eq]
    refine Finset.sum_eq_zero fun u _ => hw u (c u).1 (c u).2

/-- **Node L7(3b)**: Self-contained NSC dual minimum distance bound: every nonzero
`Z ∈ (matrixProductCode C A)^{⊥_H}` has Hamming weight at least `(s - u) * d_u^⊥` for some block
`u : Fin s` (and hence at least any lower bound `D` of `(s - u) * d_u^⊥`). -/
theorem matrixProductCode_dual_dist_bound [DecidableEq Fqq]
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ s : ℕ} {C : Fin s → Submodule Fqq (Fin n₀ → Fqq)}
    {A : Matrix (Fin s) (Fin s) Fqq}
    (hNSC : IsNSC A)
    (hleft : hermAdj Fq A * flipMat Fqq s * A = 1)
    {d_dual : Fin s → ℕ}
    (hd_dual : ∀ (u : Fin s) (w : Fin n₀ → Fqq),
      w ∈ hermDual Fq (C u) → w ≠ 0 → d_dual u ≤ hammingWt w)
    {D : ℕ} (hD : ∀ u : Fin s, D ≤ (s - (u : ℕ)) * d_dual u)
    {Z : Fin n₀ × Fin s → Fqq}
    (hZ_mem : Z ∈ hermDual Fq (matrixProductCode C A)) (hZ_ne : Z ≠ 0) :
    D ≤ hammingWt Z := by
  obtain ⟨w, hw_dual, hZ_eq⟩ := (mem_hermDual_matrixProductCode_iff hq2 hleft Z).mp hZ_mem
  let S_nz : Finset (Fin s) := Finset.univ.filter fun u => w u ≠ 0
  have hS_ne : S_nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw_zero : fwdColMatrix w = 0 := by
      ext j u
      have hu_not : u ∉ S_nz := by rw [hemp]; exact Finset.notMem_empty u
      have hwu : w u = 0 := by
        by_contra hne
        exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
      simp [fwdColMatrix, hwu]
    apply hZ_ne
    rw [hZ_eq, hw_zero, Matrix.zero_mul]
    ext ⟨j, c⟩
    rfl
  let t_idx : Fin s := S_nz.max' hS_ne
  have ht_mem : t_idx ∈ S_nz := Finset.max'_mem S_nz hS_ne
  have hwt_ne : w t_idx ≠ 0 := (Finset.mem_filter.mp ht_mem).2
  let t : ℕ := (t_idx : ℕ) + 1
  have ht_le_s : t ≤ s := t_idx.isLt
  have hw_above_zero : ∀ u : Fin s, t ≤ (u : ℕ) → w u = 0 := by
    intro u hu
    by_contra hne
    have hu_mem : u ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
    have hle : u ≤ t_idx := Finset.le_max' S_nz u hu_mem
    have hle_nat : (u : ℕ) ≤ (t_idx : ℕ) := hle
    omega
  have hrow_wt : ∀ j : Fin n₀, w t_idx j ≠ 0 →
      s - (t_idx : ℕ) ≤ hammingWt (fun c : Fin s => Z (j, c)) := by
    intro j hw_tj
    let y : Fin t → Fqq := fun r => w (Fin.castLE ht_le_s r) j
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hlast : y ⟨(t_idx : ℕ), Nat.lt_succ_self _⟩ = 0 := congr_fun hy0 _
      have heq : Fin.castLE ht_le_s ⟨(t_idx : ℕ), Nat.lt_succ_self _⟩ = t_idx := Fin.ext rfl
      dsimp only [y] at hlast
      rw [heq] at hlast
      exact hw_tj hlast
    have hZ_row : ∀ c : Fin s, Z (j, c) = ∑ r : Fin t, y r * A (Fin.castLE ht_le_s r) c := by
      intro c
      rw [hZ_eq]
      simp only [matToVec, Matrix.mul_apply, fwdColMatrix, Matrix.of_apply]
      let emb : Fin t ↪ Fin s := Fin.castLEEmb ht_le_s
      have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin s)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        rfl
      · intro u _ hu_not
        have htu : t ≤ (u : ℕ) := by
          by_contra hlt
          exact hu_not (Finset.mem_map.mpr ⟨⟨u.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hw_above_zero u htu, Pi.zero_apply, zero_mul]
    let Z₀ : Finset (Fin s) := Finset.univ.filter fun c => Z (j, c) = 0
    have hZ₀_lt : Z₀.card < t := by
      by_contra hge
      have hle : t ≤ Z₀.card := not_lt.mp hge
      obtain ⟨K_col, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hle
      let e : Fin t ≃ K_col :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hK_card])
      let col : Fin t → Fin s := fun v => (e v).1
      have hcol_inj : Function.Injective col :=
        Subtype.val_injective.comp e.injective
      have hvecMul : Matrix.vecMul y (A.submatrix (Fin.castLE ht_le_s) col) = 0 := by
        ext v
        simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
        rw [← hZ_row (col v)]
        have hmem_Z₀ : col v ∈ Z₀ := hK_sub (e v).2
        exact (Finset.mem_filter.mp hmem_Z₀).2
      have hdet_ne : (A.submatrix (Fin.castLE ht_le_s) col).det ≠ 0 :=
        IsUnit.ne_zero (hNSC t ht_le_s col hcol_inj)
      exact hy_ne (Matrix.eq_zero_of_vecMul_eq_zero hdet_ne hvecMul)
    have hpart : (Finset.univ.filter fun c : Fin s => Z (j, c) ≠ 0).card + Z₀.card = s := by
      simp only [Z₀, Finset.card_filter, ← Finset.sum_add_distrib]
      have hsum1 : ∑ c : Fin s,
          ((if Z (j, c) ≠ 0 then 1 else 0) + (if Z (j, c) = 0 then 1 else 0)) =
          ∑ _c : Fin s, 1 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : Z (j, c) = 0 <;> simp [hc]
      rw [hsum1]
      simp
    change s - (t_idx : ℕ) ≤ (Finset.univ.filter fun c : Fin s => Z (j, c) ≠ 0).card
    omega
  let supp_wt : Finset (Fin n₀) := Finset.univ.filter fun j => w t_idx j ≠ 0
  have hwt_total : hammingWt Z ≥ (s - (t_idx : ℕ)) * hammingWt (w t_idx) := by
    rw [hammingWt_prod_eq_sum]
    calc ∑ j : Fin n₀, hammingWt (fun c : Fin s => Z (j, c))
        ≥ ∑ j ∈ supp_wt, hammingWt (fun c : Fin s => Z (j, c)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≥ ∑ _j ∈ supp_wt, (s - (t_idx : ℕ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact hrow_wt j (Finset.mem_filter.mp hj).2
      _ = supp_wt.card * (s - (t_idx : ℕ)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (s - (t_idx : ℕ)) * hammingWt (w t_idx) := by
          rw [mul_comm]; rfl
  have hd_le : d_dual t_idx ≤ hammingWt (w t_idx) :=
    hd_dual t_idx (w t_idx) (hw_dual t_idx) hwt_ne
  exact (hD t_idx).trans ((Nat.mul_le_mul_left _ hd_le).trans hwt_total)

end HermMP

end NodeL7

/-! ## Section 3: Node L8 — Pure `q`-ary Symplectic Stabilizer Code Reduction -/

section NodeL8

/-- Standard `Fq`-symplectic inner product `ω_s((x, z), (x', z')) = ∑_j (x_j z'_j - z_j x'_j)`
on `(ι → Fq) × (ι → Fq)`. -/
def sympForm {Fq : Type*} [Ring Fq] {ι : Type*} [Fintype ι]
    (u v : (ι → Fq) × (ι → Fq)) : Fq :=
  ∑ j : ι, (u.1 j * v.2 j - u.2 j * v.1 j)

/-- Symplectic weight `wt_s(x, z) = |{j : (x_j, z_j) ≠ (0, 0)}|`. -/
def sympWt {Fq : Type*} [Zero Fq] [DecidableEq Fq] {ι : Type*} [Fintype ι]
    (u : (ι → Fq) × (ι → Fq)) : ℕ :=
  (Finset.univ.filter fun j : ι => u.1 j ≠ 0 ∨ u.2 j ≠ 0).card

/-- Symplectic orthogonal complement `S^{⊥_s} = { v ∈ Fq^{2n} : ∀ u ∈ S, ω_s(u, v) = 0 }`. -/
def sympDual {Fq : Type*} [Field Fq] {ι : Type*} [Fintype ι]
    (S : Submodule Fq ((ι → Fq) × (ι → Fq))) :
    Submodule Fq ((ι → Fq) × (ι → Fq)) where
  carrier := { v | ∀ u ∈ S, sympForm u v = 0 }
  zero_mem' := fun u _ => by simp [sympForm]
  add_mem' := fun {v₁ v₂} hv₁ hv₂ u hu => by
    have hadd : sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
      simp only [sympForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hadd, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' := fun a {v} hv u hu => by
    have hsmul : sympForm u (a • v) = a * sympForm u v := by
      simp only [sympForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsmul, hv u hu, mul_zero]

/-- Mathematical specification of a **pure `[[n, k, ≥ d]]_q` symplectic quantum stabilizer code**
over `Fq` on coordinate set `ι` (`#ι = n`): an `Fq`-linear isotropic subspace `S ⊆ Fq^{2n}` of
dimension `r_S = n - k` (`r_S + k = n`) such that every nonzero vector in `S^{⊥_s}` has symplectic
weight at least `d`. -/
structure PureSymplecticStabilizerCode (Fq : Type*) [Field Fq] [DecidableEq Fq]
    (ι : Type*) [Fintype ι] (n k d : ℕ) where
  card_eq : Fintype.card ι = n
  isotropicSubspace : Submodule Fq ((ι → Fq) × (ι → Fq))
  self_orthogonal : isotropicSubspace ≤ sympDual isotropicSubspace
  finrank_add_k : Module.finrank Fq isotropicSubspace + k = n
  pure_min_distance : ∀ v ∈ sympDual isotropicSubspace, v ≠ 0 → d ≤ sympWt v

section SymplecticReduction

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]

/-- `Fq`-linear synthesis map `(x, z) ↦ x + z θ` from `Fq × Fq` to `Fqq`. -/
def pairToExt (θ : Fqq) : (Fq × Fq) →ₗ[Fq] Fqq where
  toFun p := algebraMap Fq Fqq p.1 + algebraMap Fq Fqq p.2 * θ
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' a p := by
    change algebraMap Fq Fqq (a * p.1) + algebraMap Fq Fqq (a * p.2) * θ =
      a • (algebraMap Fq Fqq p.1 + algebraMap Fq Fqq p.2 * θ)
    rw [Algebra.smul_def, map_mul, map_mul]
    ring

/-- Coordinatewise `Fq`-linear synthesis map `(x, z) ↦ x + z θ` from `(ι → Fq) × (ι → Fq)`
to `ι → Fqq`. -/
def vecDecode {ι : Type*} (θ : Fqq) : ((ι → Fq) × (ι → Fq)) →ₗ[Fq] (ι → Fqq) where
  toFun u j := pairToExt (Fq := Fq) θ (u.1 j, u.2 j)
  map_add' u₁ u₂ := by
    ext j
    exact (pairToExt (Fq := Fq) θ).map_add (u₁.1 j, u₁.2 j) (u₂.1 j, u₂.2 j)
  map_smul' a u := by
    ext j
    exact (pairToExt (Fq := Fq) θ).map_smul a (u.1 j, u.2 j)

/-- Exact characteristic-independent identity (Blueprint Eq. (4)):
`(θ^q - θ) * ω_s(u, v) = ⟨vecDecode θ u, vecDecode θ v⟩_H - ⟨vecDecode θ v, vecDecode θ u⟩_H`. -/
theorem frob_sub_mul_sympForm {ι : Type*} [Fintype ι] (θ : Fqq)
    (u v : (ι → Fq) × (ι → Fq)) :
    (frob Fq θ - θ) * algebraMap Fq Fqq (sympForm u v) =
      hermInner Fq (vecDecode (Fq := Fq) θ u) (vecDecode (Fq := Fq) θ v) -
        hermInner Fq (vecDecode (Fq := Fq) θ v) (vecDecode (Fq := Fq) θ u) := by
  simp only [sympForm, hermInner, vecDecode, pairToExt, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sub, map_mul, frob_add, frob_algebraMap]
  ring

variable [Fintype Fqq]

theorem pairToExt_bijective (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {θ : Fqq} (hθ : θ ∉ Set.range (algebraMap Fq Fqq)) :
    Function.Bijective (pairToExt (Fq := Fq) θ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ hEq
    have hsub : pairToExt (Fq := Fq) θ (p₁ - p₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    simp only [pairToExt, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub] at hsub
    have hz0 : p₁.2 - p₂.2 = 0 := by
      by_contra hzne
      apply hθ
      have hz_map : algebraMap Fq Fqq (p₁.2 - p₂.2) ≠ 0 :=
        (map_ne_zero (algebraMap Fq Fqq)).mpr hzne
      have hmul_eq : algebraMap Fq Fqq (p₁.2 - p₂.2) * θ =
          -algebraMap Fq Fqq (p₁.1 - p₂.1) := by
        calc algebraMap Fq Fqq (p₁.2 - p₂.2) * θ
            = (algebraMap Fq Fqq (p₁.1 - p₂.1) + algebraMap Fq Fqq (p₁.2 - p₂.2) * θ) -
                algebraMap Fq Fqq (p₁.1 - p₂.1) := by ring
          _ = 0 - algebraMap Fq Fqq (p₁.1 - p₂.1) := by rw [hsub]
          _ = -algebraMap Fq Fqq (p₁.1 - p₂.1) := by ring
      refine ⟨(p₁.2 - p₂.2)⁻¹ * (-(p₁.1 - p₂.1)), ?_⟩
      rw [map_mul, map_inv₀, map_neg, ← hmul_eq, ← mul_assoc, inv_mul_cancel₀ hz_map, one_mul]
    have hx0 : p₁.1 - p₂.1 = 0 := by
      rw [hz0, map_zero, zero_mul, add_zero] at hsub
      exact (map_eq_zero (algebraMap Fq Fqq)).mp hsub
    exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hz0)
  · rw [Fintype.card_prod, hq2, sq]

/-- Coordinatewise `Fq`-linear isomorphism `(ι → Fq) × (ι → Fq) ≃ₗ[Fq] (ι → Fqq)` induced by
the `Fq`-basis `{1, θ}` of `Fqq`. -/
noncomputable def sympVecEquiv {ι : Type*} (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {θ : Fqq} (hθ : θ ∉ Set.range (algebraMap Fq Fqq)) :
    ((ι → Fq) × (ι → Fq)) ≃ₗ[Fq] (ι → Fqq) :=
  LinearEquiv.ofBijective (vecDecode (Fq := Fq) θ) <| by
    have hbij := pairToExt_bijective hq2 hθ
    let pe := Equiv.ofBijective _ hbij
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ hEq
      have hj : ∀ j : ι, (u₁.1 j, u₁.2 j) = (u₂.1 j, u₂.2 j) := fun j =>
        hbij.1 (congr_fun hEq j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (hj j)).1)
        (funext fun j => (Prod.mk.inj (hj j)).2)
    · intro α
      refine ⟨(fun j => (pe.symm (α j)).1, fun j => (pe.symm (α j)).2), ?_⟩
      ext j
      change pe (pe.symm (α j)) = α j
      exact pe.apply_symm_apply (α j)

/-- **Node L8**: Every `Fqq`-linear Hermitian self-orthogonal code `C ⊆ Fqq^ι` (`#ι = n`,
`finrank Fqq C = m`, `2m ≤ n`) whose Hermitian dual has minimum Hamming weight `≥ d` induces a
**pure `[[n, n - 2m, ≥ d]]_q` symplectic quantum stabilizer code** over `Fq`. -/
noncomputable def hermitianToPureStabilizer [DecidableEq Fq] [DecidableEq Fqq]
    {ι : Type*} [Fintype ι]
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n m d : ℕ} (hcard_ι : Fintype.card ι = n)
    (C : Submodule Fqq (ι → Fqq))
    (hm : Module.finrank Fqq C = m)
    (h2m : 2 * m ≤ n)
    (hHSO : C ≤ hermDual Fq C)
    (hd : ∀ β ∈ hermDual Fq C, β ≠ 0 → d ≤ hammingWt β) :
    PureSymplecticStabilizerCode Fq ι n (n - 2 * m) d := by
  let θ := (exists_not_mem_base (Fq := Fq) (Fqq := Fqq) hq2).choose
  have hθ_spec := (exists_not_mem_base (Fq := Fq) (Fqq := Fqq) hq2).choose_spec
  have hθ_not : θ ∉ Set.range (algebraMap Fq Fqq) := hθ_spec.1
  have hθ_frob_ne : frob Fq θ - θ ≠ 0 := sub_ne_zero.mpr hθ_spec.2
  let e := sympVecEquiv (ι := ι) hq2 hθ_not
  let C_S : Submodule Fq ((ι → Fq) × (ι → Fq)) :=
    Submodule.map e.symm.toLinearMap (C.restrictScalars Fq)
  have hdecode_symm : ∀ α : ι → Fqq, vecDecode (Fq := Fq) θ (e.symm α) = α :=
    fun α => e.apply_symm_apply α
  have hwt_preserve : ∀ u : (ι → Fq) × (ι → Fq),
      sympWt u = hammingWt (vecDecode (Fq := Fq) θ u) := by
    intro u
    simp only [sympWt, hammingWt]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hinj := (pairToExt_bijective hq2 hθ_not).1
    constructor
    · intro hor hzero
      have h00 : pairToExt (Fq := Fq) θ (0, 0) = 0 := map_zero _
      have heq_p : (u.1 j, u.2 j) = (0, 0) := hinj (hzero.trans h00.symm)
      rcases hor with h1 | h2
      · exact h1 (Prod.mk.inj heq_p).1
      · exact h2 (Prod.mk.inj heq_p).2
    · intro hne
      by_contra hboth
      push Not at hboth
      apply hne
      change pairToExt (Fq := Fq) θ (u.1 j, u.2 j) = 0
      rw [hboth.1, hboth.2]
      exact map_zero _
  refine
    { card_eq := hcard_ι
      isotropicSubspace := C_S
      self_orthogonal := ?_
      finrank_add_k := ?_
      pure_min_distance := ?_ }
  · rintro v ⟨β, hβ, rfl⟩ u ⟨α, hα, rfl⟩
    have hα' : α ∈ C := hα
    have hβ' : β ∈ C := hβ
    have h1 : hermInner Fq α β = 0 := hHSO hβ' α hα'
    have h2 : hermInner Fq β α = 0 := hHSO hα' β hβ'
    have hid := frob_sub_mul_sympForm (Fq := Fq) θ (e.symm α) (e.symm β)
    rw [hdecode_symm α, hdecode_symm β, h1, h2, sub_self] at hid
    rcases mul_eq_zero.mp hid with hbad | hmap0
    · exact (hθ_frob_ne hbad).elim
    · exact (map_eq_zero (algebraMap Fq Fqq)).mp hmap0
  · have hfin_CS : Module.finrank Fq C_S = 2 * m := by
      have hmap_eq : Module.finrank Fq C_S = Module.finrank Fq (C.restrictScalars Fq) :=
        LinearEquiv.finrank_map_eq e.symm (C.restrictScalars Fq)
      have htower : Module.finrank Fq C = 2 * m := by
        rw [← Module.finrank_mul_finrank Fq Fqq C, finrank_eq_two_of_card_sq hq2, hm]
      rw [hmap_eq]
      exact htower
    rw [hfin_CS]
    omega
  · intro v hv hv_ne
    let β : ι → Fqq := vecDecode (Fq := Fq) θ v
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      apply hv_ne
      exact e.injective (hβ0.trans (map_zero e).symm)
    have hβ_dual : β ∈ hermDual Fq C := by
      intro α hα
      have hsymp1 : sympForm (e.symm α) v = 0 := hv (e.symm α) ⟨α, hα, rfl⟩
      have hsymp2 : sympForm (e.symm (θ • α)) v = 0 :=
        hv (e.symm (θ • α)) ⟨θ • α, C.smul_mem θ hα, rfl⟩
      have hid1 := frob_sub_mul_sympForm (Fq := Fq) θ (e.symm α) v
      rw [hdecode_symm α, hsymp1, map_zero, mul_zero] at hid1
      have h_eq : hermInner Fq β α = hermInner Fq α β := (sub_eq_zero.mp hid1.symm).symm
      have hid2 := frob_sub_mul_sympForm (Fq := Fq) θ (e.symm (θ • α)) v
      rw [hdecode_symm (θ • α), hsymp2, map_zero, mul_zero,
        hermInner_smul_left, hermInner_smul_right, h_eq] at hid2
      have hprod : (θ - frob Fq θ) * hermInner Fq α β = 0 := by
        calc (θ - frob Fq θ) * hermInner Fq α β
            = θ * hermInner Fq α β - frob Fq θ * hermInner Fq α β := by ring
          _ = 0 := hid2.symm
      have hθ_ne' : θ - frob Fq θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_spec.2)
      exact (mul_eq_zero.mp hprod).resolve_left hθ_ne'
    rw [hwt_preserve v]
    exact hd β hβ_dual hβ_ne

end SymplecticReduction

end NodeL8

end FrobPgrsQecc

end
