module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NoncommRing
public import FrobPgrsQecc.FieldLemmas

/-!
# Upper Layer I: Explicit `s × s` Anti-Unitary NSC Matrices over `𝔽_{q^2}` (Nodes L4, L5, L6, Thm A)

This module formalizes Section 3 of the Phase 2 Proof Blueprint **strictly decoupled from PGRS**,
resolving Meng Cao's Open Problem 5.2(b) (2022/2024) and the `s ≥ 3` open table of Jitman–Mankean
(2017) across all prime powers `q ≥ 2` and all integers `2 ≤ s ≤ q`:

* **Def. 3.1**: Non-Singular-by-Columns (`IsNSC`) matrices, lower unitriangular matrices
  (`IsLowerUnitriangular`), the `s × s` anti-identity matrix (`flipMat`), Hermitian adjoint
  (`hermAdj`), and anti-transpose conjugate involution (`antiConj`).
* **Node L4**: Column-scaled Vandermonde matrices are `IsNSC`, and left multiplication by any
  lower unitriangular matrix preserves `IsNSC`.
* **Node L5**: Base-field Cauchy–Vandermonde Gram matrix `H₀ = A₀ A₀†` satisfies
  `IsLowerUnitriangular (H₀ * flipMat)` and `antiConj (H₀ * flipMat) = H₀ * flipMat`.
* **Node L6**: Single sub-diagonal nilpotent elimination step increases `HasSubDiagDepth` from
  `d` to `d + 1` while preserving `IsLowerUnitriangular` and `antiConj`-invariance.
* **Theorem A**: Explicit construction of `A_s ∈ 𝔽_{q^2}^{s × s}` for every `2 ≤ s ≤ q` such that
  `IsNSC A_s`, `A_s * hermAdj Fq A_s = flipMat Fqq s`, and `hermAdj Fq A_s * flipMat Fqq s * A_s = 1`.
-/

@[expose] public section

namespace FrobPgrsQecc

open Matrix Finset

/-! ## Section 1: Core Definitions (NSC, Lower Unitriangular, Flip, Hermitian Adjoint, `ι`) -/

/-- A square matrix `A ∈ K^{s × s}` is **Non-Singular by Columns (NSC)** if for every `t ≤ s`
and every `t` pairwise distinct column indices `col : Fin t → Fin s`, the top-`t` rows on those
`t` columns form an invertible `t × t` matrix over `K`. -/
def IsNSC {K : Type*} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) : Prop :=
  ∀ (t : ℕ) (ht : t ≤ s) (col : Fin t → Fin s),
    Function.Injective col →
    IsUnit (A.submatrix (Fin.castLE ht) col).det

/-- An `s × s` matrix `L` is **lower unitriangular** (`L ∈ 𝓤_s(R)`) if `L_{i,i} = 1` for all `i`
and `L_{i,j} = 0` whenever `i < j`. -/
def IsLowerUnitriangular {R : Type*} [Zero R] [One R] {s : ℕ}
    (L : Matrix (Fin s) (Fin s) R) : Prop :=
  (∀ i : Fin s, L i i = 1) ∧ (∀ i j : Fin s, i < j → L i j = 0)

theorem isLowerUnitriangular_one {R : Type*} [Zero R] [One R] {s : ℕ} :
    IsLowerUnitriangular (1 : Matrix (Fin s) (Fin s) R) := by
  refine ⟨fun i => by simp, fun i j hij => Matrix.one_apply_ne hij.ne⟩

theorem IsLowerUnitriangular.isLowerTriangular {R : Type*} [Zero R] [One R] {s : ℕ}
    {L : Matrix (Fin s) (Fin s) R} (hL : IsLowerUnitriangular L) :
    L.IsLowerTriangular :=
  fun _ _ hij => hL.2 _ _ hij

theorem IsLowerUnitriangular.det_eq_one {R : Type*} [CommRing R] {s : ℕ}
    {L : Matrix (Fin s) (Fin s) R} (hL : IsLowerUnitriangular L) :
    L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L hL.isLowerTriangular]
  exact Finset.prod_eq_one fun i _ => hL.1 i

theorem IsLowerUnitriangular.mul {R : Type*} [Semiring R] {s : ℕ}
    {L₁ L₂ : Matrix (Fin s) (Fin s) R}
    (h₁ : IsLowerUnitriangular L₁) (h₂ : IsLowerUnitriangular L₂) :
    IsLowerUnitriangular (L₁ * L₂) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h₁.1 i, h₂.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [h₂.2 k i hlt, mul_zero]
      · rw [h₁.2 i k hgt, zero_mul]
    · intro hi_not
      exact (hi_not (Finset.mem_univ i)).elim
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i < k
    · rw [h₁.2 i k hik, zero_mul]
    · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
      rw [h₂.2 k j hkj, mul_zero]

/-- The `s × s` anti-identity (flip) matrix `J_s`, with `(J_s)_{i,j} = 1` iff `j = i.rev`
(i.e. `i + j = s - 1`). -/
def flipMat (R : Type*) [Zero R] [One R] (s : ℕ) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun i j => if j = i.rev then 1 else 0

@[simp]
theorem flipMat_apply {R : Type*} [Zero R] [One R] {s : ℕ} (i j : Fin s) :
    flipMat R s i j = if j = i.rev then 1 else 0 :=
  rfl

@[simp]
theorem mul_flipMat_apply {R : Type*} [Semiring R] {m : Type*} {s : ℕ}
    (M : Matrix m (Fin s) R) (i : m) (j : Fin s) :
    (M * flipMat R s) i j = M i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [Fin.rev_rev]
  · intro k _ hkj
    have hne : j ≠ k.rev := fun hEq => hkj (by rw [hEq, Fin.rev_rev])
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

@[simp]
theorem flipMat_mul_apply {R : Type*} [Semiring R] {n : Type*} {s : ℕ}
    (M : Matrix (Fin s) n R) (i : Fin s) (j : n) :
    (flipMat R s * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

@[simp]
theorem flipMat_mul_flipMat (R : Type*) [Semiring R] (s : ℕ) :
    flipMat R s * flipMat R s = 1 := by
  ext i j
  rw [flipMat_mul_apply, flipMat_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [Fin.rev_rev]
  · simp [Fin.rev_rev, hij, hij.symm]

section HermAndAntiConj

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]

/-- Hermitian conjugate transpose `M†` (`(M†)_{i,j} = (M_{j,i})^q`) over `Fqq / Fq`. -/
def hermAdj {m n : Type*} (M : Matrix m n Fqq) : Matrix n m Fqq :=
  Matrix.of fun i j => frob Fq (M j i)

@[simp]
theorem hermAdj_apply {m n : Type*} (M : Matrix m n Fqq) (i : n) (j : m) :
    hermAdj Fq M i j = frob Fq (M j i) :=
  rfl

theorem hermAdj_add {m n : Type*} (A B : Matrix m n Fqq) :
    hermAdj Fq (A + B) = hermAdj Fq A + hermAdj Fq B := by
  ext i j
  simp [frob_add]

theorem hermAdj_sub {m n : Type*} (A B : Matrix m n Fqq) :
    hermAdj Fq (A - B) = hermAdj Fq A - hermAdj Fq B := by
  ext i j
  simp [frob_sub]

@[simp]
theorem hermAdj_zero {m n : Type*} :
    hermAdj Fq (0 : Matrix m n Fqq) = 0 := by
  ext i j
  simp

@[simp]
theorem hermAdj_one {n : Type*} [DecidableEq n] :
    hermAdj Fq (1 : Matrix n n Fqq) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]

theorem hermAdj_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n Fqq) (B : Matrix n p Fqq) :
    hermAdj Fq (A * B) = hermAdj Fq B * hermAdj Fq A := by
  ext i j
  simp only [hermAdj_apply, Matrix.mul_apply, map_sum (frob Fq)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frob_mul, mul_comm]

@[simp]
theorem hermAdj_flipMat (s : ℕ) :
    hermAdj Fq (flipMat Fqq s) = flipMat Fqq s := by
  ext i j
  simp only [hermAdj_apply, flipMat_apply]
  by_cases h : j = i.rev
  · subst h
    simp [Fin.rev_rev]
  · have h2 : i ≠ j.rev := fun hEq => h (by rw [hEq, Fin.rev_rev])
    simp [h, h2]

/-- Anti-transpose conjugate involution `ι(X) = J_s X† J_s` on `𝔽_{q^2}^{s × s}`. -/
def antiConj {s : ℕ} (X : Matrix (Fin s) (Fin s) Fqq) : Matrix (Fin s) (Fin s) Fqq :=
  flipMat Fqq s * hermAdj Fq X * flipMat Fqq s

@[simp]
theorem antiConj_apply {s : ℕ} (X : Matrix (Fin s) (Fin s) Fqq) (i j : Fin s) :
    antiConj Fq X i j = frob Fq (X j.rev i.rev) := by
  simp [antiConj]

theorem antiConj_one (s : ℕ) :
    antiConj Fq (1 : Matrix (Fin s) (Fin s) Fqq) = 1 := by
  simp [antiConj]

theorem antiConj_add {s : ℕ} (X Y : Matrix (Fin s) (Fin s) Fqq) :
    antiConj Fq (X + Y) = antiConj Fq X + antiConj Fq Y := by
  ext i j
  simp [frob_add]

theorem antiConj_sub {s : ℕ} (X Y : Matrix (Fin s) (Fin s) Fqq) :
    antiConj Fq (X - Y) = antiConj Fq X - antiConj Fq Y := by
  ext i j
  simp [frob_sub]

/-- **Node L5(1a)**: `ι(X Y) = ι(Y) ι(X)`. -/
theorem antiConj_mul {s : ℕ} (X Y : Matrix (Fin s) (Fin s) Fqq) :
    antiConj Fq (X * Y) = antiConj Fq Y * antiConj Fq X := by
  calc antiConj Fq (X * Y)
      = flipMat Fqq s * (hermAdj Fq Y * hermAdj Fq X) * flipMat Fqq s := by
        rw [antiConj, hermAdj_mul]
    _ = (flipMat Fqq s * hermAdj Fq Y) * 1 * (hermAdj Fq X * flipMat Fqq s) := by
        simp [Matrix.mul_assoc]
    _ = (flipMat Fqq s * hermAdj Fq Y) * (flipMat Fqq s * flipMat Fqq s) *
          (hermAdj Fq X * flipMat Fqq s) := by
        rw [flipMat_mul_flipMat]
    _ = antiConj Fq Y * antiConj Fq X := by
        simp only [antiConj, Matrix.mul_assoc]

/-- **Node L5(1c)**: `𝓤_s(𝔽_{q^2})` is invariant under `antiConj`. -/
theorem IsLowerUnitriangular.antiConj {s : ℕ} {X : Matrix (Fin s) (Fin s) Fqq}
    (hX : IsLowerUnitriangular X) :
    IsLowerUnitriangular (FrobPgrsQecc.antiConj Fq X) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [antiConj_apply, hX.1 i.rev, frob_one]
  · rw [antiConj_apply, hX.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij), frob_zero]

variable {Fq} [Fintype Fqq]

theorem hermAdj_hermAdj (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {m n : Type*} (M : Matrix m n Fqq) :
    hermAdj Fq (hermAdj Fq M) = M := by
  ext i j
  simp [frob_frob hq2]

/-- **Node L5(1b)**: `ι(ι(X)) = X`. -/
theorem antiConj_antiConj (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {s : ℕ} (X : Matrix (Fin s) (Fin s) Fqq) :
    antiConj Fq (antiConj Fq X) = X := by
  ext i j
  simp [frob_frob hq2, Fin.rev_rev]

end HermAndAntiConj

/-! ## Section 2: Node L4 — Scaled Vandermonde NSC Property and Unitriangular Invariance -/

/-- Column-scaled Vandermonde matrix `A^{(0)}_{i,c} = η_c ω_c^i` (`0 ≤ i, c < s`). -/
def scaledVandermonde {K : Type*} [CommRing K] {s : ℕ} (ω η : Fin s → K) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i c => η c * (ω c) ^ (i : ℕ)

@[simp]
theorem scaledVandermonde_apply {K : Type*} [CommRing K] {s : ℕ}
    (ω η : Fin s → K) (i c : Fin s) :
    scaledVandermonde ω η i c = η c * (ω c) ^ (i : ℕ) :=
  rfl

/-- **Node L4(1)**: `scaledVandermonde ω η` is `IsNSC` whenever `ω` is injective and `η` is
nowhere zero over a field `K`. -/
theorem isNSC_scaledVandermonde {K : Type*} [Field K] {s : ℕ}
    {ω η : Fin s → K} (hω : Function.Injective ω) (hη : ∀ c, η c ≠ 0) :
    IsNSC (scaledVandermonde ω η) := by
  intro t ht col hcol
  have hsub : (scaledVandermonde ω η).submatrix (Fin.castLE ht) col =
      (Matrix.vandermonde (ω ∘ col))ᵀ * Matrix.diagonal (η ∘ col) := by
    ext i u
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  rw [hsub, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  rw [isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ ?_
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr (hω.comp hcol)
  · exact Finset.prod_ne_zero_iff.mpr fun u _ => hη (col u)

/-- **Node L4(2)**: Left multiplication by any lower unitriangular matrix preserves `IsNSC`. -/
theorem IsNSC.mul_left_of_isLowerUnitriangular {K : Type*} [CommRing K] {s : ℕ}
    {L A : Matrix (Fin s) (Fin s) K}
    (hL : IsLowerUnitriangular L) (hA : IsNSC A) :
    IsNSC (L * A) := by
  intro t ht col hcol
  let emb : Fin t ↪ Fin s := Fin.castLEEmb ht
  have hsub_mul : (L * A).submatrix (Fin.castLE ht) col =
      L.submatrix (Fin.castLE ht) (Fin.castLE ht) * A.submatrix (Fin.castLE ht) col := by
    ext i u
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    have hsubset : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin s)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsubset]
    · rw [Finset.sum_map]
      rfl
    · intro k _ hk_not
      have htk : t ≤ (k : ℕ) := by
        by_contra hlt
        apply hk_not
        exact Finset.mem_map.mpr ⟨⟨k.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hik : Fin.castLE ht i < k := by
        change (i : ℕ) < (k : ℕ)
        exact lt_of_lt_of_le i.isLt htk
      rw [hL.2 _ _ hik, zero_mul]
  have hL_sub : IsLowerUnitriangular (L.submatrix (Fin.castLE ht) (Fin.castLE ht)) := by
    refine ⟨fun i => hL.1 (Fin.castLE ht i), fun i j hij => ?_⟩
    exact hL.2 (Fin.castLE ht i) (Fin.castLE ht j) (by exact hij)
  rw [hsub_mul, Matrix.det_mul, hL_sub.det_eq_one, one_mul]
  exact hA t ht col hcol

/-! ## Section 3: Node L5 — Base-Field Cauchy–Hankel Gram Matrix and `ι`-Symmetry -/

section NodeL5

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]

/-- **Node L5(2)**: Given `1 ≤ s`, pairwise distinct nodes `ω : Fin s → Fq`, and norm preimages
`η : Fin s → Fqq` with `η_c * frob(η_c) = nodalWeight ω c`, the Cauchy–Hankel matrix
`M₀ := (A₀ * A₀†) * J_s` is lower unitriangular and fixed by `antiConj`. -/
theorem hankel_gram_unitriangular_and_symm {s : ℕ} (hs : 1 ≤ s)
    {ω : Fin s → Fq} (hω : Function.Injective ω)
    {η : Fin s → Fqq}
    (hη : ∀ c : Fin s,
      η c * frob Fq (η c) =
        algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ ω c))
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    let A₀ := scaledVandermonde (fun c => algebraMap Fq Fqq (ω c)) η
    let M₀ := (A₀ * hermAdj Fq A₀) * flipMat Fqq s
    IsLowerUnitriangular M₀ ∧ antiConj Fq M₀ = M₀ := by
  intro A₀ M₀
  have hH₀_entry : ∀ i j : Fin s,
      (A₀ * hermAdj Fq A₀) i j =
        algebraMap Fq Fqq
          (∑ c : Fin s, Lagrange.nodalWeight Finset.univ ω c * (ω c) ^ ((i : ℕ) + (j : ℕ))) := by
    intro i j
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [A₀, scaledVandermonde_apply, hermAdj_apply, frob_mul, frob_pow, frob_algebraMap]
    have hmul : η c * (algebraMap Fq Fqq (ω c)) ^ (i : ℕ) *
        (frob Fq (η c) * (algebraMap Fq Fqq (ω c)) ^ (j : ℕ)) =
        (η c * frob Fq (η c)) * ((algebraMap Fq Fqq (ω c)) ^ ((i : ℕ) + (j : ℕ))) := by
      rw [pow_add]
      ring
    rw [hmul, hη c, map_mul, map_pow]
  have hω_injOn : Set.InjOn ω (Finset.univ : Finset (Fin s)) := hω.injOn
  have hcard_univ : (Finset.univ : Finset (Fin s)).card = s := Finset.card_fin s
  have hlu : IsLowerUnitriangular M₀ := by
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · dsimp only [M₀]
      rw [mul_flipMat_apply, hH₀_entry]
      have hexp : (i : ℕ) + (i.rev : ℕ) = (Finset.univ : Finset (Fin s)).card - 1 := by
        rw [hcard_univ, Fin.val_rev]
        omega
      rw [hexp, euler_lagrange_pow_top hω_injOn (by omega), map_one]
    · dsimp only [M₀]
      rw [mul_flipMat_apply, hH₀_entry]
      have hlt : ((i : ℕ) + (k.rev : ℕ)) + 1 < (Finset.univ : Finset (Fin s)).card := by
        rw [hcard_univ, Fin.val_rev]
        have hik_nat : (i : ℕ) < (k : ℕ) := hik
        have hk_lt : (k : ℕ) < s := k.isLt
        omega
      rw [euler_lagrange_pow_eq_zero hω_injOn hlt, map_zero]
  have hsym : antiConj Fq M₀ = M₀ := by
    have hH₀_herm : hermAdj Fq (A₀ * hermAdj Fq A₀) = A₀ * hermAdj Fq A₀ := by
      rw [hermAdj_mul, hermAdj_hermAdj hq2]
    calc antiConj Fq M₀
        = flipMat Fqq s * hermAdj Fq ((A₀ * hermAdj Fq A₀) * flipMat Fqq s) * flipMat Fqq s := rfl
      _ = flipMat Fqq s * (flipMat Fqq s * (A₀ * hermAdj Fq A₀)) * flipMat Fqq s := by
          rw [hermAdj_mul, hermAdj_flipMat, hH₀_herm]
      _ = (flipMat Fqq s * flipMat Fqq s) * (A₀ * hermAdj Fq A₀) * flipMat Fqq s := by
          simp only [Matrix.mul_assoc]
      _ = M₀ := by
          rw [flipMat_mul_flipMat, Matrix.one_mul]
  exact ⟨hlu, hsym⟩

end NodeL5

/-! ## Section 4: Node L6 — Sub-Diagonal Nilpotent Elimination Step -/

/-- `HasSubDiagDepth M d` holds if every strict lower-triangular entry `(i, j)` (`j < i`) at
band distance `i - j < d` vanishes. -/
def HasSubDiagDepth {R : Type*} [Zero R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) (d : ℕ) : Prop :=
  ∀ i j : Fin s, j < i → (i : ℕ) - (j : ℕ) < d → M i j = 0

theorem hasSubDiagDepth_one {R : Type*} [Zero R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) : HasSubDiagDepth M 1 := by
  intro i j hji hlt
  have hji_nat : (j : ℕ) < (i : ℕ) := hji
  omega

theorem eq_one_of_hasSubDiagDepth_self {R : Type*} [Zero R] [One R] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) R}
    (hlu : IsLowerUnitriangular M) (hdep : HasSubDiagDepth M s) :
    M = 1 := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hlu.2 i j hij, Matrix.one_apply_ne hij.ne]
  · rw [hlu.1 i, Matrix.one_apply_eq]
  · have hlt : (i : ℕ) - (j : ℕ) < s := by
      have hi : (i : ℕ) < s := i.isLt
      omega
    rw [hdep i j hji hlt, Matrix.one_apply_ne hji.ne']

/-- Nilpotent band-`d` extraction matrix `E_d` from Lemma 3.4 (Node L6). -/
def elimBand {R : Type*} [Ring R] (θ₀ : R) {s : ℕ} (d : ℕ)
    (M : Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + d = (i : ℕ) then
      if s < (i : ℕ) + (j : ℕ) + 1 then M i j
      else if (i : ℕ) + (j : ℕ) + 1 = s then θ₀ * M i j
      else 0
    else 0

/-- Single lower-unitriangular elimination factor `L_d = I_s - E_d`. -/
def elimFactor {R : Type*} [Ring R] (θ₀ : R) {s : ℕ} (d : ℕ)
    (M : Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin s) R :=
  1 - elimBand θ₀ d M

private theorem strictBand_mul {R : Type*} [Semiring R] {s a b : ℕ}
    {X Y : Matrix (Fin s) (Fin s) R}
    (hX : ∀ u v : Fin s, X u v ≠ 0 → (v : ℕ) + a ≤ (u : ℕ))
    (hY : ∀ u v : Fin s, Y u v ≠ 0 → (v : ℕ) + b ≤ (u : ℕ)) :
    ∀ u v : Fin s, (X * Y) u v ≠ 0 → (v : ℕ) + (a + b) ≤ (u : ℕ) := by
  intro u v hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨k, -, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hXk : X u k ≠ 0 := left_ne_zero_of_mul hk_ne
  have hYk : Y k v ≠ 0 := right_ne_zero_of_mul hk_ne
  have h1 := hX u k hXk
  have h2 := hY k v hYk
  omega

section NodeL6

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]

/-- **Node L6**: One sub-diagonal nilpotent elimination step `M' = L_d M ι(L_d)` preserves
`IsLowerUnitriangular` and `antiConj`-symmetry while increasing `HasSubDiagDepth` from `d`
to `d + 1`. -/
theorem subdiag_step_correct (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {θ₀ : Fqq} (hθ₀ : θ₀ + frob Fq θ₀ = 1)
    {s d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin s) (Fin s) Fqq}
    (hM_lu : IsLowerUnitriangular M)
    (hM_sym : antiConj Fq M = M)
    (hM_dep : HasSubDiagDepth M d) :
    let L := elimFactor θ₀ d M
    let M' := L * M * antiConj Fq L
    IsLowerUnitriangular L ∧
      IsLowerUnitriangular M' ∧
      antiConj Fq M' = M' ∧
      HasSubDiagDepth M' (d + 1) := by
  intro L M'
  let E := elimBand θ₀ d M
  let F := antiConj Fq E
  let R := M - 1
  have hE_band : ∀ u v : Fin s, E u v ≠ 0 → (v : ℕ) + d ≤ (u : ℕ) := by
    intro u v huv
    simp only [E, elimBand, Matrix.of_apply] at huv
    by_cases hEq : (v : ℕ) + d = (u : ℕ)
    · omega
    · simp [hEq] at huv
  have hF_band : ∀ u v : Fin s, F u v ≠ 0 → (v : ℕ) + d ≤ (u : ℕ) := by
    intro u v huv
    simp only [F, antiConj_apply] at huv
    have hE_ne : E v.rev u.rev ≠ 0 := fun h0 => huv (by rw [h0, frob_zero])
    have hrev := hE_band v.rev u.rev hE_ne
    rw [Fin.val_rev, Fin.val_rev] at hrev
    have hu : (u : ℕ) < s := u.isLt
    have hv : (v : ℕ) < s := v.isLt
    omega
  have hR_band : ∀ u v : Fin s, R u v ≠ 0 → (v : ℕ) + d ≤ (u : ℕ) := by
    intro u v huv
    simp only [R, Matrix.sub_apply] at huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · rw [hM_lu.2 u v hlt, Matrix.one_apply_ne hlt.ne, sub_zero] at huv
      exact (huv rfl).elim
    · rw [hM_lu.1 u, Matrix.one_apply_eq, sub_self] at huv
      exact (huv rfl).elim
    · rw [Matrix.one_apply_ne hgt.ne', sub_zero] at huv
      by_contra hnot
      have hdiff : (u : ℕ) - (v : ℕ) < d := by omega
      exact huv (hM_dep u v hgt hdiff)
  have hL_lu : IsLowerUnitriangular L := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hE0 : E i i = 0 := by
        by_contra hne
        have hb := hE_band i i hne
        omega
      simp [L, elimFactor, E, hE0]
    · have hE0 : E i j = 0 := by
        by_contra hne
        have hb := hE_band i j hne
        have hij_nat : (i : ℕ) < (j : ℕ) := hij
        omega
      simp [L, elimFactor, E, hE0, Matrix.one_apply_ne hij.ne]
  have hM'_lu : IsLowerUnitriangular M' :=
    (hL_lu.mul hM_lu).mul (hL_lu.antiConj Fq)
  have hM'_sym : antiConj Fq M' = M' := by
    calc antiConj Fq M'
        = antiConj Fq (L * M * antiConj Fq L) := rfl
      _ = antiConj Fq (antiConj Fq L) * antiConj Fq (L * M) := antiConj_mul Fq (L * M) _
      _ = L * (antiConj Fq M * antiConj Fq L) := by
          rw [antiConj_antiConj hq2, antiConj_mul]
      _ = M' := by
          rw [hM_sym, ← Matrix.mul_assoc]
  have hM'_dep : HasSubDiagDepth M' (d + 1) := by
    intro i j hji hlt
    have hL_eq : L = 1 - E := rfl
    have hFL_eq : antiConj Fq L = 1 - F := by
      rw [hL_eq, antiConj_sub, antiConj_one]
    have hM_eq : M = 1 + R := by
      simp [R]
    have hexpand : M' = 1 + R - E - F - E * R - R * F + E * F + E * R * F := by
      change L * M * antiConj Fq L = _
      rw [hFL_eq, hL_eq, hM_eq]
      noncomm_ring
    have h2d_lt : ¬((j : ℕ) + (d + d) ≤ (i : ℕ)) := by
      have hji_nat : (j : ℕ) < (i : ℕ) := hji
      omega
    have hER_0 : (E * R) i j = 0 := by
      by_contra hne
      exact h2d_lt (strictBand_mul hE_band hR_band i j hne)
    have hRF_0 : (R * F) i j = 0 := by
      by_contra hne
      exact h2d_lt (strictBand_mul hR_band hF_band i j hne)
    have hEF_0 : (E * F) i j = 0 := by
      by_contra hne
      exact h2d_lt (strictBand_mul hE_band hF_band i j hne)
    have hERF_0 : (E * R * F) i j = 0 := by
      by_contra hne
      have h3 := strictBand_mul (strictBand_mul hE_band hR_band) hF_band i j hne
      omega
    have h1_0 : (1 : Matrix (Fin s) (Fin s) Fqq) i j = 0 := Matrix.one_apply_ne hji.ne'
    have hR_ij : R i j = M i j := by
      simp [R, h1_0]
    have hM'_ij : M' i j = M i j - E i j - F i j := by
      rw [hexpand]
      simp [h1_0, hR_ij, hER_0, hRF_0, hEF_0, hERF_0]
    rw [hM'_ij]
    have hji_nat : (j : ℕ) < (i : ℕ) := hji
    by_cases hband : (j : ℕ) + d = (i : ℕ)
    · have hrev_band : (i.rev : ℕ) + d = (j.rev : ℕ) := by
        rw [Fin.val_rev, Fin.val_rev]
        have hi_lt : (i : ℕ) < s := i.isLt
        have hv_lt : (j : ℕ) < s := j.isLt
        omega
      have hsum_rev : ((j.rev : ℕ) + (i.rev : ℕ) + 1) + ((i : ℕ) + (j : ℕ) + 1) = 2 * s := by
        rw [Fin.val_rev, Fin.val_rev]
        have hi_lt : (i : ℕ) < s := i.isLt
        have hv_lt : (j : ℕ) < s := j.isLt
        omega
      rcases lt_trichotomy s ((i : ℕ) + (j : ℕ) + 1) with hgt_s | heq_s | hlt_s
      · have hE_ij : E i j = M i j := by
          simp only [E, elimBand, Matrix.of_apply, hband, hgt_s, ↓reduceIte]
        have hnot1 : ¬(s < (j.rev : ℕ) + (i.rev : ℕ) + 1) := by omega
        have hnot2 : ¬((j.rev : ℕ) + (i.rev : ℕ) + 1 = s) := by omega
        have hF_ij : F i j = 0 := by
          simp only [F, antiConj_apply, E, elimBand, Matrix.of_apply, hrev_band, hnot1, hnot2,
            ↓reduceIte, frob_zero]
        rw [hE_ij, hF_ij, sub_self, sub_zero]
      · have heq_s' : (i : ℕ) + (j : ℕ) + 1 = s := heq_s.symm
        have hE_ij : E i j = θ₀ * M i j := by
          simp only [E, elimBand, Matrix.of_apply, hband, heq_s', lt_irrefl s, ↓reduceIte]
        have hj_rev : j.rev = i := by
          ext; rw [Fin.val_rev]; omega
        have hi_rev : i.rev = j := by
          ext; rw [Fin.val_rev]; omega
        have hM_fixed : frob Fq (M i j) = M i j := by
          have hsym_ij := congr_fun (congr_fun hM_sym i) j
          rw [antiConj_apply, hj_rev, hi_rev] at hsym_ij
          exact hsym_ij
        have hF_ij : F i j = frob Fq θ₀ * M i j := by
          simp only [F, antiConj_apply, hj_rev, hi_rev, hE_ij, frob_mul, hM_fixed]
        rw [hE_ij, hF_ij]
        calc M i j - θ₀ * M i j - frob Fq θ₀ * M i j
            = (1 - (θ₀ + frob Fq θ₀)) * M i j := by ring
          _ = 0 := by rw [hθ₀, sub_self, zero_mul]
      · have hnot1 : ¬(s < (i : ℕ) + (j : ℕ) + 1) := by omega
        have hnot2 : ¬((i : ℕ) + (j : ℕ) + 1 = s) := by omega
        have hE_ij : E i j = 0 := by
          simp only [E, elimBand, Matrix.of_apply, hband, hnot1, hnot2, ↓reduceIte]
        have hrev_gt : s < (j.rev : ℕ) + (i.rev : ℕ) + 1 := by omega
        have hE_rev : E j.rev i.rev = M j.rev i.rev := by
          simp only [E, elimBand, Matrix.of_apply, hrev_band, hrev_gt, ↓reduceIte]
        have hF_ij : F i j = M i j := by
          have hsym_ij := congr_fun (congr_fun hM_sym i) j
          rw [antiConj_apply] at hsym_ij
          simp only [F, antiConj_apply, hE_rev, hsym_ij]
        rw [hE_ij, hF_ij, sub_zero, sub_self]
    · have hlt_d : (i : ℕ) - (j : ℕ) < d := by omega
      have hM0 : M i j = 0 := hM_dep i j hji hlt_d
      have hE0 : E i j = 0 := by
        by_contra hne
        have hb := hE_band i j hne
        omega
      have hF0 : F i j = 0 := by
        by_contra hne
        have hb := hF_band i j hne
        omega
      rw [hM0, hE0, hF0, sub_zero, sub_zero]
  exact ⟨hL_lu, hM'_lu, hM'_sym, hM'_dep⟩

end NodeL6

/-! ## Section 5: Theorem A — Explicit `s × s` Anti-Unitary NSC Matrices (`2 ≤ s ≤ q`) -/

section TheoremA

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]

/-- Recursive sub-diagonal nilpotent filtration accumulating `(L^{(k)}, M^{(k)})` for `k ≥ 0`. -/
def nilpotentFiltration (Fq : Type*) [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]
    (θ₀ : Fqq) {s : ℕ} (M₀ : Matrix (Fin s) (Fin s) Fqq) :
    ℕ → Matrix (Fin s) (Fin s) Fqq × Matrix (Fin s) (Fin s) Fqq
  | 0 => (1, M₀)
  | k + 1 =>
      let prev := nilpotentFiltration Fq θ₀ M₀ k
      let Lk := elimFactor θ₀ (k + 1) prev.2
      (Lk * prev.1, Lk * prev.2 * antiConj Fq Lk)

/-- Explicit `s × s` anti-unitary NSC matrix `A_s = L^{(s-1)} A^{(0)}` constructed from
evaluation nodes `ω`, norm preimages `η`, and trace-`1` element `θ₀`. -/
def explicitAntiUnitaryNSC (Fq : Type*) [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]
    {s : ℕ} (ω : Fin s → Fq) (η : Fin s → Fqq) (θ₀ : Fqq) :
    Matrix (Fin s) (Fin s) Fqq :=
  let A₀ := scaledVandermonde (fun c => algebraMap Fq Fqq (ω c)) η
  let M₀ := (A₀ * hermAdj Fq A₀) * flipMat Fqq s
  let L := (nilpotentFiltration Fq θ₀ M₀ (s - 1)).1
  L * A₀

/-- **Theorem A (Explicit Formula Version)**: Given distinct `ω : Fin s → Fq` (`2 ≤ s`), norm
preimages `η`, and trace-`1` element `θ₀`, `explicitAntiUnitaryNSC Fq ω η θ₀` is `IsNSC` and
satisfies `A * A† = J_s` and `A† * J_s * A = I_s`. -/
theorem explicitAntiUnitaryNSC_spec
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {s : ℕ} (hs : 2 ≤ s)
    {ω : Fin s → Fq} (hω : Function.Injective ω)
    {η : Fin s → Fqq}
    (hη_ne : ∀ c : Fin s, η c ≠ 0)
    (hη_norm : ∀ c : Fin s,
      η c * frob Fq (η c) =
        algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ ω c))
    {θ₀ : Fqq} (hθ₀ : θ₀ + frob Fq θ₀ = 1) :
    let A := explicitAntiUnitaryNSC Fq ω η θ₀
    IsNSC A ∧ A * hermAdj Fq A = flipMat Fqq s ∧ hermAdj Fq A * flipMat Fqq s * A = 1 := by
  intro A
  let A₀ := scaledVandermonde (fun c => algebraMap Fq Fqq (ω c)) η
  let M₀ := (A₀ * hermAdj Fq A₀) * flipMat Fqq s
  obtain ⟨hM₀_lu, hM₀_sym⟩ :=
    hankel_gram_unitriangular_and_symm (by omega) hω hη_norm hq2
  have hfilt : ∀ k : ℕ,
      let st := nilpotentFiltration Fq θ₀ M₀ k
      IsLowerUnitriangular st.1 ∧
        IsLowerUnitriangular st.2 ∧
        antiConj Fq st.2 = st.2 ∧
        st.2 = st.1 * M₀ * antiConj Fq st.1 ∧
        HasSubDiagDepth st.2 (k + 1) := by
    intro k
    induction k with
    | zero =>
        refine ⟨isLowerUnitriangular_one, hM₀_lu, hM₀_sym, ?_, hasSubDiagDepth_one M₀⟩
        simp [nilpotentFiltration, antiConj_one]
    | succ k ih =>
        rcases ih with ⟨hL_lu, hM_lu, hM_sym, hM_rel, hM_dep⟩
        obtain ⟨hLk_lu, hM'_lu, hM'_sym, hM'_dep⟩ :=
          subdiag_step_correct hq2 hθ₀ (by omega) hM_lu hM_sym hM_dep
        refine ⟨hLk_lu.mul hL_lu, hM'_lu, hM'_sym, ?_, hM'_dep⟩
        dsimp only [nilpotentFiltration]
        rw [hM_rel, antiConj_mul]
        simp only [Matrix.mul_assoc]
  rcases hfilt (s - 1) with ⟨hL_lu, hMs_lu, -, hMs_rel, hMs_dep⟩
  have hdepth_s : HasSubDiagDepth (nilpotentFiltration Fq θ₀ M₀ (s - 1)).2 s := by
    have hsk : (s - 1) + 1 = s := by omega
    rwa [hsk] at hMs_dep
  have hMs_one : (nilpotentFiltration Fq θ₀ M₀ (s - 1)).2 = 1 :=
    eq_one_of_hasSubDiagDepth_self hMs_lu hdepth_s
  have hω_ext : Function.Injective (fun c : Fin s => algebraMap Fq Fqq (ω c)) :=
    (algebraMap Fq Fqq).injective.comp hω
  have hA₀_nsc : IsNSC A₀ := isNSC_scaledVandermonde hω_ext hη_ne
  have hA_nsc : IsNSC A := hA₀_nsc.mul_left_of_isLowerUnitriangular hL_lu
  let L := (nilpotentFiltration Fq θ₀ M₀ (s - 1)).1
  have hAA_adj : A * hermAdj Fq A = flipMat Fqq s := by
    have h1 : L * M₀ * antiConj Fq L = 1 := by
      rw [← hMs_rel, hMs_one]
    have h2 : (L * M₀ * antiConj Fq L) * flipMat Fqq s = flipMat Fqq s := by
      rw [h1, Matrix.one_mul]
    have h3 : (L * M₀ * antiConj Fq L) * flipMat Fqq s = A * hermAdj Fq A := by
      change (L * ((A₀ * hermAdj Fq A₀) * flipMat Fqq s) *
          (flipMat Fqq s * hermAdj Fq L * flipMat Fqq s)) * flipMat Fqq s =
          (L * A₀) * hermAdj Fq (L * A₀)
      rw [hermAdj_mul]
      simp only [Matrix.mul_assoc]
      have hff : ∀ X : Matrix (Fin s) (Fin s) Fqq,
          flipMat Fqq s * (flipMat Fqq s * X) = X := fun X => by
        rw [← Matrix.mul_assoc, flipMat_mul_flipMat, Matrix.one_mul]
      rw [hff, flipMat_mul_flipMat, Matrix.mul_one]
    rw [← h3, h2]
  have hleft_inv : hermAdj Fq A * flipMat Fqq s * A = 1 := by
    have hright_inv : A * (hermAdj Fq A * flipMat Fqq s) = 1 := by
      rw [← Matrix.mul_assoc, hAA_adj, flipMat_mul_flipMat]
    exact mul_eq_one_comm.mp hright_inv
  exact ⟨hA_nsc, hAA_adj, hleft_inv⟩

/-- **Theorem A (Solution to Meng Cao's Open Problem 5.2(b) & Jitman–Mankean `s ≥ 3`)**:
For every quadratic finite-field extension `Fqq / Fq` (`#Fqq = (#Fq)^2`) and every integer
`2 ≤ s ≤ #Fq`, there exists an explicit `s × s` Non-Singular-by-Columns matrix `A ∈ Fqq^{s × s}`
satisfying `A * A† = J_s` and `A† * J_s * A = I_s`. -/
theorem exists_antiUnitary_nsc
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {s : ℕ} (hs2 : 2 ≤ s) (hsq : s ≤ Fintype.card Fq) :
    ∃ A : Matrix (Fin s) (Fin s) Fqq,
      IsNSC A ∧ A * hermAdj Fq A = flipMat Fqq s ∧ hermAdj Fq A * flipMat Fqq s * A = 1 := by
  let ω : Fin s → Fq := fun c => (Fintype.equivFin Fq).symm (Fin.castLE hsq c)
  have hω : Function.Injective ω :=
    (Fintype.equivFin Fq).symm.injective.comp (Fin.castLE_injective hsq)
  have hw_ne : ∀ c : Fin s, Lagrange.nodalWeight Finset.univ ω c ≠ 0 := fun c =>
    Lagrange.nodalWeight_ne_zero hω.injOn (Finset.mem_univ c)
  choose η hη_ne hη_norm using fun c : Fin s => exists_norm_eq_of_ne_zero hq2 (hw_ne c)
  obtain ⟨θ₀, hθ₀⟩ := exists_trace_eq_one hq2
  refine ⟨explicitAntiUnitaryNSC Fq ω η θ₀, ?_⟩
  exact explicitAntiUnitaryNSC_spec hq2 hs2 hω hη_ne hη_norm hθ₀

end TheoremA

end FrobPgrsQecc

end
