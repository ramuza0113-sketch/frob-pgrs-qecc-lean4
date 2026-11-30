module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Foundational Finite-Field and Projective Cauchy–Lagrange Lemmas (Nodes L1, L2, L3)

This module formalizes Section 2 of the Phase 2 Proof Blueprint:
* **Node L1**: Frobenius involution `x ↦ x ^ q` on a quadratic finite-field extension `Fqq / Fq`
  (`#Fqq = (#Fq)^2`), fixed-field characterization `x ^ q = x ↔ x ∈ range (algebraMap Fq Fqq)`,
  surjectivity of the relative norm `η * frob Fq η = algebraMap Fq Fqq w` (`η ^ (q + 1) = w`),
  and existence of a trace-`1` element `θ₀ + frob Fq θ₀ = 1` across all characteristics (odd and
  even), together with a concrete `GaloisField` constructor for every prime power `q = p ^ e ≥ 2`.
* **Node L2**: Affine Euler–Lagrange vanishing and leading-coefficient identity.
* **Node L3**: Canonical representatives of `PG(1, K)`, homogeneous polynomial evaluation, and
  the projective Cauchy–Lagrange vanishing identity.
-/

@[expose] public section

namespace FrobPgrsQecc

open scoped Polynomial
open Polynomial Finset

/-! ## Section 1: Concrete Prime-Power Quadratic Extension Witness (`GaloisField`) -/

/-- Base finite field `𝔽_{p^e}` for prime `p` and exponent `e ≥ 1`. -/
abbrev BaseGF (p e : ℕ) [Fact p.Prime] : Type := GaloisField p e

/-- Quadratic finite-field extension `𝔽_{p^{2e}}` over `BaseGF p e = 𝔽_{p^e}`. -/
abbrev QuadGF (p e : ℕ) [Fact p.Prime] [NeZero e] : Type :=
  FiniteField.Extension (BaseGF p e) p 2

noncomputable instance instFintypeBaseGF (p e : ℕ) [Fact p.Prime] : Fintype (BaseGF p e) :=
  Fintype.ofFinite (BaseGF p e)

noncomputable instance instFintypeQuadGF (p e : ℕ) [Fact p.Prime] [NeZero e] :
    Fintype (QuadGF p e) :=
  Fintype.ofFinite (QuadGF p e)

theorem card_baseGF (p e : ℕ) [Fact p.Prime] [NeZero e] :
    Fintype.card (BaseGF p e) = p ^ e :=
  Fintype.card_eq_nat_card.trans (GaloisField.card p e (NeZero.ne e))

theorem card_quadGF_eq_sq (p e : ℕ) [Fact p.Prime] [NeZero e] :
    Fintype.card (QuadGF p e) = Fintype.card (BaseGF p e) ^ 2 := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  exact FiniteField.natCard_extension (BaseGF p e) p 2

/-! ## Section 2: Node L1 — Frobenius Involution, Norm Surjectivity, and Trace-1 Element -/

section NodeL1

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]

/-- The `q`-power Frobenius `Fq`-algebra endomorphism `x ↦ x ^ (#Fq)` on `Fqq`. -/
def frob : Fqq →ₐ[Fq] Fqq :=
  FiniteField.frobeniusAlgHom Fq Fqq

theorem frob_apply (x : Fqq) : frob Fq x = x ^ Fintype.card Fq :=
  rfl

@[simp]
theorem frob_algebraMap (a : Fq) : frob Fq (algebraMap Fq Fqq a) = algebraMap Fq Fqq a :=
  (frob Fq).commutes a

@[simp]
theorem frob_zero : frob Fq (0 : Fqq) = 0 :=
  map_zero (frob Fq)

@[simp]
theorem frob_one : frob Fq (1 : Fqq) = 1 :=
  map_one (frob Fq)

theorem frob_add (x y : Fqq) : frob Fq (x + y) = frob Fq x + frob Fq y :=
  map_add (frob Fq) x y

theorem frob_sub (x y : Fqq) : frob Fq (x - y) = frob Fq x - frob Fq y :=
  map_sub (frob Fq) x y

theorem frob_neg (x : Fqq) : frob Fq (-x) = -frob Fq x :=
  map_neg (frob Fq) x

theorem frob_mul (x y : Fqq) : frob Fq (x * y) = frob Fq x * frob Fq y :=
  map_mul (frob Fq) x y

theorem frob_pow (x : Fqq) (n : ℕ) : frob Fq (x ^ n) = (frob Fq x) ^ n :=
  map_pow (frob Fq) x n

theorem frob_inv (x : Fqq) : frob Fq x⁻¹ = (frob Fq x)⁻¹ :=
  map_inv₀ (frob Fq).toRingHom x

theorem mul_frob_eq_pow (x : Fqq) : x * frob Fq x = x ^ (Fintype.card Fq + 1) := by
  rw [frob_apply, pow_succ']

variable {Fq} [Fintype Fqq]

/-- In a quadratic finite-field extension `#Fqq = (#Fq)^2`, the vector-space dimension is `2`. -/
theorem finrank_eq_two_of_card_sq (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    Module.finrank Fq Fqq = 2 := by
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := Fq))
  dsimp only
  rw [← Module.card_eq_pow_finrank, hq2]

/-- **Node L1(1a)**: `frob Fq` is an involution (`frob (frob x) = x`) when `#Fqq = (#Fq)^2`. -/
@[simp]
theorem frob_frob (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) (x : Fqq) :
    frob Fq (frob Fq x) = x := by
  rw [frob_apply, frob_apply, ← pow_mul, ← sq, ← hq2, FiniteField.pow_card]

theorem frob_involutive (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    Function.Involutive (frob Fq : Fqq → Fqq) :=
  frob_frob hq2

theorem frob_injective (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    Function.Injective (frob Fq : Fqq → Fqq) :=
  (frob_involutive hq2).injective

theorem frob_bijective (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    Function.Bijective (frob Fq : Fqq → Fqq) :=
  (frob_involutive hq2).bijective

omit [Fintype Fqq] in
/-- **Node L1(1b)**: Fixed-field characterization: `frob Fq x = x` iff `x` lies in `Fq`. -/
theorem frob_eq_self_iff :
    ∀ x : Fqq, frob Fq x = x ↔ x ∈ Set.range (algebraMap Fq Fqq) := by
  classical
  intro x
  constructor
  · intro hx
    by_contra hx_not
    let S : Finset Fqq := Finset.univ.image (algebraMap Fq Fqq)
    have hxS : x ∉ S := by
      simpa [S, Finset.mem_image] using hx_not
    have hcardS : S.card = Fintype.card Fq := by
      rw [Finset.card_image_of_injective _ (algebraMap Fq Fqq).injective, Finset.card_univ]
    let P : Fqq[X] := X ^ Fintype.card Fq - X
    have hP_ne : P ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero Fqq (Fintype.one_lt_card (α := Fq))
    have hP_deg : P.natDegree = Fintype.card Fq :=
      FiniteField.X_pow_card_sub_X_natDegree_eq Fqq (Fintype.one_lt_card (α := Fq))
    have hroots : insert x S ⊆ P.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact hx
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hzS
        exact frob_algebraMap Fq a
    have hle : (insert x S).card ≤ P.natDegree := by
      calc (insert x S).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_insert_of_notMem hxS, hcardS, hP_deg] at hle
    omega
  · rintro ⟨a, rfl⟩
    exact frob_algebraMap Fq a

/-- **Node L1(1c)**: The relative norm `x * frob Fq x` lies in `Fq`. -/
theorem mul_frob_mem_range (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) (x : Fqq) :
    x * frob Fq x ∈ Set.range (algebraMap Fq Fqq) := by
  rw [← frob_eq_self_iff]
  rw [frob_mul, frob_frob hq2, mul_comm]

/-- **Node L1(1d)**: The relative trace `x + frob Fq x` lies in `Fq`. -/
theorem add_frob_mem_range (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) (x : Fqq) :
    x + frob Fq x ∈ Set.range (algebraMap Fq Fqq) := by
  rw [← frob_eq_self_iff]
  rw [frob_add, frob_frob hq2, add_comm]

/-- Existence of an element `θ ∈ Fqq \ Fq` (with `frob Fq θ ≠ θ`). -/
theorem exists_not_mem_base (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    ∃ θ : Fqq, θ ∉ Set.range (algebraMap Fq Fqq) ∧ frob Fq θ ≠ θ := by
  classical
  let S : Finset Fqq := Finset.univ.image (algebraMap Fq Fqq)
  have hq_gt : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hcardS : S.card < (Finset.univ : Finset Fqq).card := by
    rw [Finset.card_image_of_injective _ (algebraMap Fq Fqq).injective,
      Finset.card_univ, Finset.card_univ, hq2, sq]
    nlinarith
  obtain ⟨θ, -, hθS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardS
  have hnot : θ ∉ Set.range (algebraMap Fq Fqq) := by
    intro hmem
    exact hθS (by simpa [S, Finset.mem_image] using hmem)
  exact ⟨θ, hnot, fun hfix => hnot ((frob_eq_self_iff θ).mp hfix)⟩

/-- **Node L1(2)**: Surjectivity of the relative norm `η ↦ η * frob Fq η = η ^ (q + 1)` onto `Fqˣ`. -/
theorem exists_norm_eq_of_ne_zero (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {w : Fq} (hw : w ≠ 0) :
    ∃ η : Fqq, η ≠ 0 ∧ η * frob Fq η = algebraMap Fq Fqq w := by
  classical
  let q := Fintype.card Fq
  have hq_gt : 1 < q := Fintype.one_lt_card
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fqqˣ)
  have hord_ζ : orderOf ζ = (q - 1) * (q + 1) := by
    have hcard_units : Fintype.card Fqqˣ = q ^ 2 - 1 := by
      rw [Fintype.card_units, hq2]
    have h1 : orderOf ζ = Fintype.card Fqqˣ := by
      rw [← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hζ
    rw [h1, hcard_units]
    have hsq : q ^ 2 - 1 = q ^ 2 - 1 ^ 2 := by simp
    rw [hsq, Nat.sq_sub_sq, mul_comm]
  let ζ₀ : Fqqˣ := ζ ^ (q + 1)
  have hord_ζ₀ : orderOf ζ₀ = q - 1 := by
    change orderOf (ζ ^ (q + 1)) = q - 1
    rw [orderOf_pow' ζ (by omega), hord_ζ]
    have hgcd : Nat.gcd ((q - 1) * (q + 1)) (q + 1) = q + 1 :=
      Nat.gcd_eq_right ⟨q - 1, mul_comm _ _⟩
    rw [hgcd]
    exact Nat.mul_div_cancel _ (by omega)
  let imgPow : Finset Fqq :=
    Finset.univ.image (fun i : Fin (q - 1) => (((ζ₀ ^ (i : ℕ) : Fqqˣ) : Fqq)))
  have hinj_pow : Function.Injective (fun i : Fin (q - 1) => (((ζ₀ ^ (i : ℕ) : Fqqˣ) : Fqq))) := by
    intro i j hij
    have hu : ζ₀ ^ (i : ℕ) = ζ₀ ^ (j : ℕ) := Units.ext hij
    have hi : (i : ℕ) < orderOf ζ₀ := by rw [hord_ζ₀]; exact i.isLt
    have hj : (j : ℕ) < orderOf ζ₀ := by rw [hord_ζ₀]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hu)
  have hcard_imgPow : imgPow.card = q - 1 := by
    rw [Finset.card_image_of_injective _ hinj_pow, Finset.card_fin]
  let baseUnits : Finset Fqq := (Finset.univ.erase (0 : Fq)).image (algebraMap Fq Fqq)
  have hcard_baseUnits : baseUnits.card = q - 1 := by
    rw [Finset.card_image_of_injective _ (algebraMap Fq Fqq).injective,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hsub : imgPow ⊆ baseUnits := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    have hmem_range : (((ζ₀ ^ (i : ℕ) : Fqqˣ) : Fqq)) ∈ Set.range (algebraMap Fq Fqq) := by
      have heq : (((ζ₀ ^ (i : ℕ) : Fqqˣ) : Fqq)) =
          (((ζ ^ (i : ℕ) : Fqqˣ) : Fqq)) * frob Fq (((ζ ^ (i : ℕ) : Fqqˣ) : Fqq)) := by
        rw [mul_frob_eq_pow]
        simp only [ζ₀, Units.val_pow_eq_pow_val]
        rw [← pow_mul, ← pow_mul, mul_comm (q + 1) (i : ℕ)]
      rw [heq]
      exact mul_frob_mem_range hq2 _
    obtain ⟨a, ha⟩ := hmem_range
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at ha
      exact Units.ne_zero (ζ₀ ^ (i : ℕ)) ha.symm
    exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, ha⟩
  have heq_sets : imgPow = baseUnits :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_imgPow, hcard_baseUnits])
  have hw_mem : algebraMap Fq Fqq w ∈ imgPow := by
    rw [heq_sets]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hw_mem
  refine ⟨((ζ ^ (i : ℕ) : Fqqˣ) : Fqq), Units.ne_zero _, ?_⟩
  rw [mul_frob_eq_pow, ← hi]
  simp only [ζ₀, Units.val_pow_eq_pow_val]
  rw [← pow_mul, ← pow_mul, mul_comm (q + 1) (i : ℕ)]

/-- **Node L1(3)**: Existence of a trace-`1` element `θ₀ + frob Fq θ₀ = 1` in all characteristics. -/
theorem exists_trace_eq_one (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    ∃ θ₀ : Fqq, θ₀ + frob Fq θ₀ = 1 := by
  by_cases h2 : (2 : Fqq) = 0
  · obtain ⟨θ, -, hθ_ne⟩ := exists_not_mem_base hq2
    have hsum_ne : θ + frob Fq θ ≠ 0 := by
      intro hzero
      apply hθ_ne
      have hdouble : θ + θ = 0 := by
        calc θ + θ = (1 + 1) * θ := by ring
          _ = (2 : Fqq) * θ := by norm_num
          _ = 0 := by rw [h2, zero_mul]
      calc frob Fq θ = (θ + frob Fq θ) - θ := by ring
        _ = 0 - θ := by rw [hzero]
        _ = (θ + θ) - θ := by rw [hdouble]
        _ = θ := by ring
    refine ⟨θ * (θ + frob Fq θ)⁻¹, ?_⟩
    have hfrob_sum : frob Fq (θ + frob Fq θ) = θ + frob Fq θ := by
      rw [frob_add, frob_frob hq2, add_comm]
    rw [frob_mul, frob_inv, hfrob_sum, ← add_mul]
    exact mul_inv_cancel₀ hsum_ne
  · refine ⟨(2 : Fqq)⁻¹, ?_⟩
    have hfrob2 : frob Fq (2 : Fqq) = 2 := by
      have h11 : (2 : Fqq) = 1 + 1 := by norm_num
      rw [h11, frob_add, frob_one]
    rw [frob_inv, hfrob2]
    have htwo : (2 : Fqq)⁻¹ + (2 : Fqq)⁻¹ = (2 : Fqq) * (2 : Fqq)⁻¹ := by ring
    rw [htwo]
    exact mul_inv_cancel₀ h2

end NodeL1

/-! ## Section 3: Node L2 — Affine Euler–Lagrange Coefficient Identity -/

section NodeL2

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- **Node L2**: Affine Euler–Lagrange identity over any `Finset` of distinct evaluation nodes:
for `1 ≤ s.card` and `f.natDegree ≤ s.card - 1`,
`∑ j ∈ s, nodalWeight s v j * f.eval (v j) = f.coeff (s.card - 1)`. -/
theorem euler_lagrange_coeff {s : Finset ι} {v : ι → K}
    (hvs : Set.InjOn v s) (hs : 1 ≤ s.card) {f : K[X]} (hf : f.natDegree ≤ s.card - 1) :
    ∑ j ∈ s, Lagrange.nodalWeight s v j * f.eval (v j) = f.coeff (s.card - 1) := by
  have hdeg : f.degree < s.card := by
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe s.card
    · rw [Polynomial.degree_eq_natDegree hf0]
      have hlt : f.natDegree < s.card := by omega
      exact WithBot.coe_lt_coe.mpr hlt
  rw [Lagrange.coeff_eq_sum hvs hdeg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Lagrange.nodalWeight, div_eq_mul_inv, Finset.prod_inv_distrib, mul_comm]

/-- Vanishing power-sum case of **Node L2**: `∑ j ∈ s, w_j (v j)^t = 0` for `t + 1 < s.card`. -/
theorem euler_lagrange_pow_eq_zero {s : Finset ι} {v : ι → K}
    (hvs : Set.InjOn v s) {t : ℕ} (ht : t + 1 < s.card) :
    ∑ j ∈ s, Lagrange.nodalWeight s v j * (v j) ^ t = 0 := by
  have hs : 1 ≤ s.card := by omega
  have hdeg : (X ^ t : K[X]).natDegree ≤ s.card - 1 := by
    rw [Polynomial.natDegree_X_pow]
    omega
  have h := euler_lagrange_coeff hvs hs hdeg
  have hne : s.card - 1 ≠ t := by omega
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, hne, ↓reduceIte] at h
  exact h

/-- Top-degree power-sum case of **Node L2**: `∑ j ∈ s, w_j (v j)^(s.card - 1) = 1`. -/
theorem euler_lagrange_pow_top {s : Finset ι} {v : ι → K}
    (hvs : Set.InjOn v s) (hs : 1 ≤ s.card) :
    ∑ j ∈ s, Lagrange.nodalWeight s v j * (v j) ^ (s.card - 1) = 1 := by
  have hdeg : (X ^ (s.card - 1) : K[X]).natDegree ≤ s.card - 1 := by
    rw [Polynomial.natDegree_X_pow]
  have h := euler_lagrange_coeff hvs hs hdeg
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, ↓reduceIte] at h
  exact h

end NodeL2

/-! ## Section 4: Node L3 — Canonical `PG(1, K)` Representatives and Projective Cauchy–Lagrange -/

section NodeL3

/-- Canonical projective point predicate on `K × K`: `PG_can(1, K) = {(x, 1) : x ∈ K} ∪ {(1, 0)}`. -/
def IsPG1Can {K : Type*} [Zero K] [One K] (P : K × K) : Prop :=
  P.2 = 1 ∨ P = (1, 0)

theorem isPG1Can_affine {K : Type*} [Zero K] [One K] (x : K) : IsPG1Can (x, (1 : K)) :=
  Or.inl rfl

theorem isPG1Can_infty {K : Type*} [Zero K] [One K] : IsPG1Can ((1 : K), (0 : K)) :=
  Or.inr rfl

theorem isPG1Can_eq_affine_of_ne_infty {K : Type*} [Zero K] [One K] {P : K × K}
    (hP : IsPG1Can P) (hne : P ≠ (1, 0)) : P = (P.1, 1) := by
  rcases hP with h2 | rfl
  · exact Prod.ext rfl h2
  · exact absurd rfl hne

/-- Bilinear determinant `det((x, y), (u, v)) = x v - y u` on `K × K`. -/
def pgDet {K : Type*} [Ring K] (P Q : K × K) : K :=
  P.1 * Q.2 - P.2 * Q.1

@[simp]
theorem pgDet_affine_affine {K : Type*} [Ring K] (x u : K) :
    pgDet (x, 1) (u, 1) = x - u := by
  simp [pgDet]

@[simp]
theorem pgDet_affine_infty {K : Type*} [Ring K] (x : K) :
    pgDet (x, 1) (1, 0) = -1 := by
  simp [pgDet]

@[simp]
theorem pgDet_infty_affine {K : Type*} [Ring K] (u : K) :
    pgDet (1, 0) (u, 1) = 1 := by
  simp [pgDet]

theorem pgDet_ne_zero {K : Type*} [Field K] {P Q : K × K}
    (hP : IsPG1Can P) (hQ : IsPG1Can Q) (hne : P ≠ Q) : pgDet P Q ≠ 0 := by
  rcases hP with hP2 | rfl <;> rcases hQ with hQ2 | rfl
  · have hPQ1 : P.1 ≠ Q.1 := fun h1 => hne (Prod.ext h1 (hP2.trans hQ2.symm))
    have hP' : P = (P.1, 1) := Prod.ext rfl hP2
    have hQ' : Q = (Q.1, 1) := Prod.ext rfl hQ2
    rw [hP', hQ', pgDet_affine_affine]
    exact sub_ne_zero.mpr hPQ1
  · have hP' : P = (P.1, 1) := Prod.ext rfl hP2
    rw [hP', pgDet_affine_infty]
    exact neg_ne_zero.mpr one_ne_zero
  · have hQ' : Q = (Q.1, 1) := Prod.ext rfl hQ2
    rw [hQ', pgDet_infty_affine]
    exact one_ne_zero
  · exact absurd rfl hne

/-- Projective Cauchy–Lagrange weight `ω_j = ∏_{i ∈ s \ {j}} det(P_j, P_i)⁻¹`. -/
def projWeight {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → K × K) (j : ι) : K :=
  ∏ i ∈ s.erase j, (pgDet (P j) (P i))⁻¹

theorem projWeight_ne_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {P : ι → K × K} (hcan : ∀ j ∈ s, IsPG1Can (P j))
    (hinj : Set.InjOn P s) {j : ι} (hj : j ∈ s) :
    projWeight s P j ≠ 0 := by
  rw [projWeight]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
  exact inv_ne_zero (pgDet_ne_zero (hcan j hj) (hcan i his) fun hEq => hij (hinj his hj hEq.symm))

/-- Homogeneous degree-`d` evaluation of `G(X, Y) = ∑_{k=0}^d G.coeff(k) X^k Y^{d-k}` at `P = (x, y)`. -/
def homogEval {K : Type*} [Semiring K] (d : ℕ) (G : K[X]) (P : K × K) : K :=
  ∑ k ∈ Finset.range (d + 1), G.coeff k * P.1 ^ k * P.2 ^ (d - k)

theorem homogEval_affine {K : Type*} [Semiring K] {d : ℕ} {G : K[X]}
    (hG : G.natDegree ≤ d) (x : K) :
    homogEval d G (x, 1) = G.eval x := by
  rw [homogEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

theorem homogEval_infty {K : Type*} [Semiring K] (d : ℕ) (G : K[X]) :
    homogEval d G (1, 0) = G.coeff d := by
  rw [homogEval, Finset.sum_eq_single d]
  · simp
  · intro k hk hne
    have hlt : k < d := by
      have hk_le : k < d + 1 := Finset.mem_range.mp hk
      omega
    have hpow : (0 : K) ^ (d - k) = 0 := zero_pow (by omega)
    simp [hpow]
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

/-- Monomial special case of `homogEval`: `homogEval d (X ^ k) (x, y) = x ^ k * y ^ (d - k)` (`k ≤ d`). -/
theorem homogEval_X_pow {K : Type*} [Semiring K] {d k : ℕ} (hk : k ≤ d) (P : K × K) :
    homogEval d (X ^ k : K[X]) P = P.1 ^ k * P.2 ^ (d - k) := by
  rw [homogEval, Finset.sum_eq_single k]
  · simp
  · intro r _ hr
    simp only [Polynomial.coeff_X_pow, hr, ↓reduceIte, zero_mul]
  · intro hk_not
    exact absurd (Finset.mem_range.mpr (by omega)) hk_not

/-- Multiplicativity of `homogEval` on canonical projective points `P ∈ PG_can(1, K)`. -/
theorem homogEval_mul_of_isPG1Can {K : Type*} [CommRing K]
    {d₁ d₂ : ℕ} {G₁ G₂ : K[X]} (h₁ : G₁.natDegree ≤ d₁) (h₂ : G₂.natDegree ≤ d₂)
    {P : K × K} (hP : IsPG1Can P) :
    homogEval (d₁ + d₂) (G₁ * G₂) P = homogEval d₁ G₁ P * homogEval d₂ G₂ P := by
  rcases hP with hP2 | rfl
  · have hP' : P = (P.1, 1) := Prod.ext rfl hP2
    have h12 : (G₁ * G₂).natDegree ≤ d₁ + d₂ :=
      (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h₁ h₂)
    rw [hP', homogEval_affine h12, homogEval_affine h₁, homogEval_affine h₂, Polynomial.eval_mul]
  · rw [homogEval_infty, homogEval_infty, homogEval_infty, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d₁, d₂)]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : d₁ < ab.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₁.trans_lt ha), zero_mul]
      · have hb : d₂ < ab.2 := by
          have hne1 : ab.1 ≠ d₁ := fun hEq1 => hne (Prod.ext hEq1 (by omega))
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₂.trans_lt hb), mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-- **Node L3**: Projective Cauchy–Lagrange vanishing identity on any `n₀ ≥ 2` distinct canonical
points of `PG(1, K)`. -/
theorem proj_cauchy_lagrange_eq_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {P : ι → K × K} (hs : 2 ≤ s.card)
    (hcan : ∀ j ∈ s, IsPG1Can (P j)) (hinj : Set.InjOn P s)
    {G : K[X]} (hG : G.natDegree ≤ s.card - 2) :
    ∑ j ∈ s, projWeight s P j * homogEval (s.card - 2) G (P j) = 0 := by
  classical
  by_cases hinf : ∃ j_inf ∈ s, P j_inf = (1, 0)
  · obtain ⟨j_inf, hj_inf, hPj_inf⟩ := hinf
    let s' : Finset ι := s.erase j_inf
    let v : ι → K := fun i => (P i).1
    have hs'_card : s'.card = s.card - 1 := Finset.card_erase_of_mem hj_inf
    have hs'_pos : 1 ≤ s'.card := by omega
    have hP_aff : ∀ j ∈ s', P j = (v j, 1) := by
      intro j hj
      obtain ⟨hne_idx, hjs⟩ := Finset.mem_erase.mp hj
      have hne_pt : P j ≠ (1, 0) := by
        rw [← hPj_inf]
        exact fun hEq => hne_idx (hinj hjs hj_inf hEq)
      exact isPG1Can_eq_affine_of_ne_infty (hcan j hjs) hne_pt
    have hvs' : Set.InjOn v s' := by
      intro i hi j hj hij
      have hPi : P i = (v i, 1) := hP_aff i hi
      have hPj : P j = (v j, 1) := hP_aff j hj
      exact hinj (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) (by rw [hPi, hPj, hij])
    have hw_j_inf : projWeight s P j_inf = 1 := by
      rw [projWeight]
      refine Finset.prod_eq_one fun i hi => ?_
      rw [hPj_inf, hP_aff i hi, pgDet_infty_affine, inv_one]
    have hw_aff : ∀ j ∈ s', projWeight s P j = -Lagrange.nodalWeight s' v j := by
      intro j hj
      obtain ⟨hj_ne, hjs⟩ := Finset.mem_erase.mp hj
      have herase : s.erase j = insert j_inf (s'.erase j) := by
        ext i
        simp only [s', Finset.mem_erase, Finset.mem_insert]
        by_cases hEq : i = j_inf
        · subst hEq
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hj_ne.symm, hj_inf⟩⟩
        · simp [hEq]
      have hj_inf_not : j_inf ∉ s'.erase j := by
        simp [s']
      rw [projWeight, herase, Finset.prod_insert hj_inf_not]
      rw [hP_aff j hj, hPj_inf, pgDet_affine_infty, inv_neg, inv_one, neg_one_mul]
      congr 1
      rw [Lagrange.nodalWeight]
      refine Finset.prod_congr rfl fun i hi => ?_
      have his' : i ∈ s' := Finset.mem_of_mem_erase hi
      rw [hP_aff i his', pgDet_affine_affine]
    rw [← Finset.add_sum_erase _ _ hj_inf]
    change projWeight s P j_inf * homogEval (s.card - 2) G (P j_inf) +
        ∑ j ∈ s', projWeight s P j * homogEval (s.card - 2) G (P j) = 0
    rw [hw_j_inf, hPj_inf, one_mul, homogEval_infty]
    have hsum_s' : ∑ j ∈ s', projWeight s P j * homogEval (s.card - 2) G (P j) =
        -(∑ j ∈ s', Lagrange.nodalWeight s' v j * G.eval (v j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hw_aff j hj, hP_aff j hj, homogEval_affine hG, neg_mul]
    rw [hsum_s']
    have hG_s' : G.natDegree ≤ s'.card - 1 := by omega
    rw [euler_lagrange_coeff hvs' hs'_pos hG_s']
    have hidx : s'.card - 1 = s.card - 2 := by omega
    rw [hidx, add_neg_cancel]
  · push Not at hinf
    let v : ι → K := fun i => (P i).1
    have hP_aff : ∀ j ∈ s, P j = (v j, 1) := fun j hj =>
      isPG1Can_eq_affine_of_ne_infty (hcan j hj) (hinf j hj)
    have hvs : Set.InjOn v s := by
      intro i hi j hj hij
      exact hinj hi hj (by rw [hP_aff i hi, hP_aff j hj, hij])
    have hcongr : ∑ j ∈ s, projWeight s P j * homogEval (s.card - 2) G (P j) =
        ∑ j ∈ s, Lagrange.nodalWeight s v j * G.eval (v j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hP_aff j hj, homogEval_affine hG]
      congr 1
      rw [projWeight, Lagrange.nodalWeight]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hP_aff j hj, hP_aff i (Finset.mem_of_mem_erase hi), pgDet_affine_affine]
    rw [hcongr]
    have hs1 : 1 ≤ s.card := by omega
    have hG1 : G.natDegree ≤ s.card - 1 := by omega
    rw [euler_lagrange_coeff hvs hs1 hG1]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end NodeL3

end FrobPgrsQecc

end
