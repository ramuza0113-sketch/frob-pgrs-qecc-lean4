module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Field
public import FrobPgrsQecc.FieldLemmas
public import FrobPgrsQecc.MatrixProductQECC

/-!
# Lower Layer: Frobenius-Twisted Projective GRS Components (Nodes L9, L10, Thm B, Thm C)

This module formalizes Section 5 of the Phase 2 Proof Blueprint:
* **Def. 5.1 & Node L9**: Projective Generalized Reed–Solomon (`pgrsCode`) evaluation codes on
  `PG_can(1, Fqq)`, Frobenius-twisted point loci `S^{(q)}`, exact dimension `m`, and dual minimum
  Hamming distance `≥ m + 1` via `Matrix.det_projVandermonde`.
* **Node L10**: Exact criterion (`δ ≠ 1`) and explicit construction of homogeneous polynomials
  `F_δ(X, Y) ∈ Fqq[X, Y]` of total degree `δ` vanishing nowhere on `PG(1, q^2)`.
* **Theorem B**: Exact necessary and sufficient condition `(n₀, m_a + m_b) ≠ (q^2 + 1, q^2)` and
  explicit closed-form scaling vectors `(u, v)` for Hermitian orthogonality
  `PGRS_{m_a}(S^{(q)}, u) ⊥_H PGRS_{m_b}(S, v)`.
* **Theorem C**: Four explicit closed-form Hermitian self-orthogonal PGRS scaling families
  (**Families M1, M2, M3, M4**).
-/

@[expose] public section

namespace FrobPgrsQecc

open scoped Polynomial
open Polynomial Matrix Finset

/-! ## Section 1: Finite-Field Power Sums & Canonical `PG(1, Fqq)` Cardinality Helpers -/

section Helpers

/-- Power sum `∑ x : K, x ^ m` over a finite field `K` of cardinality `Q` for `m < 2 * (Q - 1)`:
equals `-1` when `m = Q - 1`, and `0` otherwise. -/
theorem sum_pow_lt_two_mul_card_sub_one {K : Type*} [Field K] [Fintype K]
    {m : ℕ} (hm : m < 2 * (Fintype.card K - 1)) :
    (∑ x : K, x ^ m) = if m = Fintype.card K - 1 then -1 else 0 := by
  classical
  have hQ_gt : 1 < Fintype.card K := Fintype.one_lt_card
  rcases lt_trichotomy m (Fintype.card K - 1) with hlt | rfl | hgt
  · have hne : m ≠ Fintype.card K - 1 := hlt.ne
    simp only [hne, ↓reduceIte]
    exact FiniteField.sum_pow_lt_card_sub_one K m hlt
  · simp only [↓reduceIte]
    have hm0 : Fintype.card K - 1 ≠ 0 := by omega
    let emb : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
    have hmap : Finset.univ.map emb = Finset.univ.erase (0 : K) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ Units.ne_zero u, trivial⟩,
        fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_pow hm0, zero_add,
      ← hmap, Finset.sum_map]
    simpa [emb] using FiniteField.sum_pow_units K (Fintype.card K - 1)
  · have hne : m ≠ Fintype.card K - 1 := hgt.ne'
    simp only [hne, ↓reduceIte]
    have hm0 : m ≠ 0 := by omega
    have hndvd : ¬(Fintype.card K - 1 ∣ m) := by
      rintro ⟨k, rfl⟩
      rcases k with _ | _ | k
      · omega
      · omega
      · have hpos : 1 ≤ Fintype.card K - 1 := by omega
        nlinarith
    let emb : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
    have hmap : Finset.univ.map emb = Finset.univ.erase (0 : K) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ Units.ne_zero u, trivial⟩,
        fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_pow hm0, zero_add,
      ← hmap, Finset.sum_map]
    have hunits := FiniteField.sum_pow_units K m
    simp only [hndvd, ↓reduceIte] at hunits
    simpa [emb] using hunits

/-- The finite set of all canonical projective points of `PG(1, K)` (`# = #K + 1`). -/
def pg1CanFinset (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (K × K) :=
  insert (1, 0) (Finset.univ.image fun x : K => (x, (1 : K)))

theorem mem_pg1CanFinset_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K] {P : K × K} :
    P ∈ pg1CanFinset K ↔ IsPG1Can P := by
  simp only [pg1CanFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    IsPG1Can]
  constructor
  · rintro (rfl | ⟨x, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (h2 | rfl)
    · exact Or.inr ⟨P.1, Prod.ext rfl h2.symm⟩
    · exact Or.inl rfl

theorem card_pg1CanFinset (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (pg1CanFinset K).card = Fintype.card K + 1 := by
  have hnot : ((1 : K), (0 : K)) ∉ Finset.univ.image (fun x : K => (x, (1 : K))) := by
    simp
  rw [pg1CanFinset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
    Finset.card_univ, add_comm]

theorem card_le_of_pg1Can_injective {K : Type*} [Field K] [Fintype K] {n₀ : ℕ}
    {S : Fin n₀ → K × K} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S) :
    n₀ ≤ Fintype.card K + 1 := by
  classical
  have hsub : Finset.univ.image S ⊆ pg1CanFinset K := by
    intro P hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hP
    exact mem_pg1CanFinset_iff.mpr (hcan j)
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin, card_pg1CanFinset] at hle

theorem image_eq_pg1CanFinset_of_card_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n₀ : ℕ} {S : Fin n₀ → K × K}
    (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (hn₀ : n₀ = Fintype.card K + 1) :
    Finset.univ.image S = pg1CanFinset K := by
  apply Finset.eq_of_subset_of_card_le
  · intro P hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hP
    exact mem_pg1CanFinset_iff.mpr (hcan j)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, card_pg1CanFinset, hn₀]

end Helpers

/-! ## Section 2: Def. 5.1 & Node L9 — Projective GRS Codes, MDS Dimension & Dual Distance -/

section NodeL9

/-- Componentwise Frobenius twist `S^{(q)}_j = (x_j^q, y_j^q)` on `Fin n₀ → Fqq × Fqq`. -/
def frobLocus (Fq : Type*) [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]
    {n₀ : ℕ} (S : Fin n₀ → Fqq × Fqq) : Fin n₀ → Fqq × Fqq :=
  fun j => (frob Fq (S j).1, frob Fq (S j).2)

/-- **Node L9(1a)**: `frobLocus` preserves canonical projective points `PG_can(1, Fqq)`. -/
theorem frobLocus_isPG1Can {Fq : Type*} [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq]
    {n₀ : ℕ} {S : Fin n₀ → Fqq × Fqq} (hcan : ∀ j, IsPG1Can (S j)) :
    ∀ j, IsPG1Can (frobLocus Fq S j) := by
  intro j
  rcases hcan j with h2 | hinf
  · left
    dsimp only [frobLocus]
    rw [h2, frob_one]
  · right
    dsimp only [frobLocus]
    rw [hinf, frob_one, frob_zero]

/-- **Node L9(1b)**: `frobLocus` preserves pairwise distinctness on `PG_can(1, Fqq)`. -/
theorem frobLocus_injective {Fq : Type*} [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ : ℕ} {S : Fin n₀ → Fqq × Fqq} (hinj : Function.Injective S) :
    Function.Injective (frobLocus Fq S) := by
  intro i j hij
  have h1 := frob_injective hq2 (Prod.mk.inj hij).1
  have h2 := frob_injective hq2 (Prod.mk.inj hij).2
  exact hinj (Prod.ext h1 h2)

/-- `K`-linear evaluation map `(c_0, ..., c_{m-1}) ↦ (v_j ∑_{a=0}^{m-1} c_a x_j^a y_j^{m-1-a})_j`
defining `PGRS_m(S, v)`. -/
def pgrsEncode {K : Type*} [Field K] (m : ℕ) {n₀ : ℕ}
    (S : Fin n₀ → K × K) (v : Fin n₀ → K) :
    (Fin m → K) →ₗ[K] (Fin n₀ → K) where
  toFun c j := v j * ∑ a : Fin m, c a * (S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)
  map_add' c₁ c₂ := by
    ext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  map_smul' r c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    rw [← Finset.mul_sum]
    ring_nf
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

/-- Projective Generalized Reed–Solomon code `PGRS_m(S, v) ⊆ K^{n₀}`. -/
def pgrsCode {K : Type*} [Field K] (m : ℕ) {n₀ : ℕ}
    (S : Fin n₀ → K × K) (v : Fin n₀ → K) :
    Submodule K (Fin n₀ → K) :=
  LinearMap.range (pgrsEncode m S v)

/-- Every `m × m` column submatrix of the generator matrix of `PGRS_m(S, v)` on distinct points
of `PG_can(1, K)` with nowhere-zero multipliers `v` has nonzero determinant. -/
theorem det_pgrsSubmatrix_ne_zero {K : Type*} [Field K] {m n₀ : ℕ}
    {S : Fin n₀ → K × K} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    {v : Fin n₀ → K} (hv : ∀ j, v j ≠ 0)
    {col : Fin m → Fin n₀} (hcol : Function.Injective col) :
    (Matrix.of fun (a u : Fin m) =>
      v (col u) * ((S (col u)).1 ^ (a : ℕ) * (S (col u)).2 ^ (a.rev : ℕ))).det ≠ 0 := by
  let x : Fin m → K := fun u => (S (col u)).1
  let y : Fin m → K := fun u => (S (col u)).2
  have hmat : (Matrix.of fun (a u : Fin m) =>
      v (col u) * ((S (col u)).1 ^ (a : ℕ) * (S (col u)).2 ^ (a.rev : ℕ))) =
      (Matrix.projVandermonde x y)ᵀ * Matrix.diagonal (v ∘ col) := by
    ext a u
    simp [Matrix.projVandermonde_apply, Matrix.mul_apply, Matrix.diagonal_apply, x, y, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_projVandermonde, Matrix.det_diagonal]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    have hPne : S (col j) ≠ S (col i) := fun hEq => hij (hcol (hinj hEq)).symm
    have hdet_ij := pgDet_ne_zero (hcan (col j)) (hcan (col i)) hPne
    have heq_det : x j * y i - x i * y j = pgDet (S (col j)) (S (col i)) := by
      dsimp only [x, y, pgDet]
      ring
    rwa [heq_det]
  · exact Finset.prod_ne_zero_iff.mpr fun u _ => hv (col u)

/-- **Node L9(2a)**: For every `0 ≤ m ≤ n₀`, `finrank K (pgrsCode m S v) = m`. -/
theorem finrank_pgrsCode {K : Type*} [Field K] {m n₀ : ℕ} (hm : m ≤ n₀)
    {S : Fin n₀ → K × K} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    {v : Fin n₀ → K} (hv : ∀ j, v j ≠ 0) :
    Module.finrank K (pgrsCode m S v) = m := by
  let col : Fin m → Fin n₀ := Fin.castLE hm
  have hcol : Function.Injective col := Fin.castLE_injective hm
  let Gsub : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun a u => v (col u) * ((S (col u)).1 ^ (a : ℕ) * (S (col u)).2 ^ (a.rev : ℕ))
  have hdet : Gsub.det ≠ 0 := det_pgrsSubmatrix_ne_zero hcan hinj hv hcol
  have hinj_enc : Function.Injective (pgrsEncode m S v) := by
    intro c₁ c₂ hEq
    have hsub : pgrsEncode m S v (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hvec : Matrix.vecMul (c₁ - c₂) Gsub = 0 := by
      ext u
      have hu := congr_fun hsub (col u)
      simp only [pgrsEncode, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        Finset.mul_sum] at hu
      simp only [Matrix.vecMul, dotProduct, Gsub, Matrix.of_apply, Pi.zero_apply]
      rw [← hu]
      refine Finset.sum_congr rfl fun a _ => by ring
    exact sub_eq_zero.mp (Matrix.eq_zero_of_vecMul_eq_zero hdet hvec)
  let equiv : (Fin m → K) ≃ₗ[K] pgrsCode m S v :=
    LinearEquiv.ofInjective (pgrsEncode m S v) hinj_enc
  rw [← equiv.finrank_eq, Module.finrank_fin_fun]

/-- **Node L9(2b)**: MDS Hermitian dual distance bound: for `0 ≤ m ≤ n₀`, every nonzero
`w ∈ (pgrsCode m S v)^{⊥_H}` satisfies `m + 1 ≤ hammingWt w`. -/
theorem pgrsCode_hermDual_dist {Fq : Type*} [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Algebra Fq Fqq] [DecidableEq Fqq]
    {m n₀ : ℕ} (hm : m ≤ n₀)
    {S : Fin n₀ → Fqq × Fqq} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    {v : Fin n₀ → Fqq} (hv : ∀ j, v j ≠ 0)
    {w : Fin n₀ → Fqq} (hw_mem : w ∈ hermDual Fq (pgrsCode m S v)) (hw_ne : w ≠ 0) :
    m + 1 ≤ hammingWt w := by
  by_contra hlt
  have hle : hammingWt w ≤ m := by omega
  let supp : Finset (Fin n₀) := Finset.univ.filter fun j => w j ≠ 0
  have hsupp_le : supp.card ≤ m := hle
  have hrem : m - supp.card ≤ (Finset.univ \ supp).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hrem
  let K_col : Finset (Fin n₀) := supp ∪ extra
  have hdisj : Disjoint supp extra :=
    Finset.disjoint_left.mpr fun j hj_s hj_e => (Finset.mem_sdiff.mp (hextra_sub hj_e)).2 hj_s
  have hK_card : K_col.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hextra_card]
    omega
  have hsupp_sub : supp ⊆ K_col := Finset.subset_union_left
  let e : Fin m ≃ K_col :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hK_card])
  let col : Fin m → Fin n₀ := fun u => (e u).1
  have hcol : Function.Injective col := Subtype.val_injective.comp e.injective
  let Gsub : Matrix (Fin m) (Fin m) Fqq :=
    Matrix.of fun a u => v (col u) * ((S (col u)).1 ^ (a : ℕ) * (S (col u)).2 ^ (a.rev : ℕ))
  let z : Fin m → Fqq := fun u => frob Fq (w (col u))
  have hz_ne : z ≠ 0 := by
    have hpos := hammingWt_pos_of_ne_zero hw_ne
    obtain ⟨j₀, hj₀⟩ : supp.Nonempty := Finset.card_pos.mp hpos
    let u₀ : Fin m := e.symm ⟨j₀, hsupp_sub hj₀⟩
    intro hz0
    have hu₀ : z u₀ = 0 := congr_fun hz0 u₀
    have hcol_u₀ : col u₀ = j₀ := by
      change (e (e.symm ⟨j₀, hsupp_sub hj₀⟩)).1 = j₀
      rw [e.apply_symm_apply]
    dsimp only [z] at hu₀
    rw [hcol_u₀] at hu₀
    have hw_j₀ : w j₀ = 0 := (map_eq_zero (frob Fq)).mp hu₀
    exact (Finset.mem_filter.mp hj₀).2 hw_j₀
  have hmulVec : Matrix.mulVec Gsub z = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Gsub, Matrix.of_apply, z, Pi.zero_apply]
    let c_a : Fin m → Fqq := Pi.single a 1
    have horth := hw_mem (pgrsEncode m S v c_a) ⟨c_a, rfl⟩
    have heval : ∀ j : Fin n₀,
        pgrsEncode m S v c_a j = v j * ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) := by
      intro j
      simp only [pgrsEncode, LinearMap.coe_mk, AddHom.coe_mk, c_a]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [Pi.single_eq_of_ne hba]
      · intro ha_not
        exact (ha_not (Finset.mem_univ a)).elim
    simp only [hermInner, heval] at horth
    let emb_col : Fin m ↪ Fin n₀ := ⟨col, hcol⟩
    have hmap_sum : (∑ u : Fin m,
          v (col u) * ((S (col u)).1 ^ (a : ℕ) * (S (col u)).2 ^ (a.rev : ℕ)) *
            frob Fq (w (col u))) =
        ∑ j ∈ Finset.univ.map emb_col,
          v j * ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) * frob Fq (w j) :=
      (Finset.sum_map Finset.univ emb_col
        (fun j => v j * ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) * frob Fq (w j))).symm
    rw [hmap_sum, ← horth]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
    have hj_not_K : j ∉ K_col := by
      intro hjK
      exact hj_not (Finset.mem_map.mpr ⟨e.symm ⟨j, hjK⟩, Finset.mem_univ _, by
        simp [emb_col, col]⟩)
    have hj_not_supp : j ∉ supp := fun hjs => hj_not_K (hsupp_sub hjs)
    have hwj0 : w j = 0 := by
      by_contra hne
      exact hj_not_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [hwj0, frob_zero, mul_zero]
  exact hz_ne (Matrix.eq_zero_of_mulVec_eq_zero (det_pgrsSubmatrix_ne_zero hcan hinj hv hcol) hmulVec)

end NodeL9

/-! ## Section 3: Node L10 — Root-Free Homogeneous Polynomials on `PG(1, q^2)` -/

section NodeL10

/-- **Node L10**: Over any finite field `Fqq`, there exists a homogeneous polynomial of total
degree `δ` vanishing nowhere on `PG_can(1, Fqq)` **if and only if** `δ ≠ 1`. -/
theorem exists_rootFree_homog_iff {Fqq : Type*} [Field Fqq] [Fintype Fqq] (δ : ℕ) :
    (∃ F : Fqq[X], F.natDegree ≤ δ ∧ ∀ P : Fqq × Fqq, IsPG1Can P → homogEval δ F P ≠ 0) ↔
      δ ≠ 1 := by
  constructor
  · rintro ⟨F, hdeg, hrootFree⟩ rfl
    have ha : F.coeff 1 ≠ 0 := by
      simpa [homogEval_infty] using hrootFree (1, 0) isPG1Can_infty
    let x₀ : Fqq := -F.coeff 0 * (F.coeff 1)⁻¹
    have hx₀ : homogEval 1 F (x₀, 1) = 0 := by
      rw [homogEval_affine hdeg]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, x₀]
      calc F.coeff 0 + F.coeff 1 * (-F.coeff 0 * (F.coeff 1)⁻¹)
          = F.coeff 0 - F.coeff 0 * (F.coeff 1 * (F.coeff 1)⁻¹) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ ha, mul_one, sub_self]
    exact hrootFree (x₀, 1) (isPG1Can_affine x₀) hx₀
  · intro hδ_ne1
    rcases eq_or_ne δ 0 with rfl | hδ_pos
    · refine ⟨1, by simp, fun P hP => ?_⟩
      rcases hP with h2 | rfl
      · have hP' : P = (P.1, 1) := Prod.ext rfl h2
        rw [hP', homogEval_affine (by simp)]
        simp
      · rw [homogEval_infty]
        simp
    · classical
      have hδ2 : 2 ≤ δ := by omega
      obtain ⟨p, hp⟩ := CharP.exists Fqq
      have : Fact p.Prime := ⟨CharP.char_is_prime Fqq p⟩
      have : NeZero δ := ⟨hδ_pos⟩
      let E := FiniteField.Extension Fqq p δ
      let _ : Fintype E := Fintype.ofFinite E
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
      have hint : IsIntegral Fqq (ζ : E) := Algebra.IsIntegral.isIntegral (ζ : E)
      let F : Fqq[X] := minpoly Fqq (ζ : E)
      have hF_irr : Irreducible F := minpoly.irreducible hint
      have hF_monic : F.Monic := minpoly.monic hint
      let d := F.natDegree
      have hd_pos : 1 ≤ d := Irreducible.natDegree_pos hF_irr
      have hq_gt : 1 < Nat.card Fqq := Finite.one_lt_card
      have hd_eq : d = δ := by
        have hdvd1 : F ∣ X ^ (Nat.card Fqq) ^ d - X :=
          hF_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
        have haeval1 : Polynomial.aeval (ζ : E) (X ^ (Nat.card Fqq) ^ d - X : Fqq[X]) = 0 := by
          rcases hdvd1 with ⟨Q, hQ⟩
          rw [hQ, map_mul, minpoly.aeval Fqq (ζ : E), zero_mul]
        simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at haeval1
        have hqd_pos : 1 ≤ (Nat.card Fqq) ^ d := Nat.one_le_pow d _ (by omega)
        have hunit_pow : ζ ^ ((Nat.card Fqq) ^ d - 1) = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          apply mul_right_cancel₀ (Units.ne_zero ζ)
          rw [← pow_succ, one_mul]
          have hsucc : (Nat.card Fqq) ^ d - 1 + 1 = (Nat.card Fqq) ^ d := by omega
          rw [hsucc]
          exact haeval1
        have hord_ζ : orderOf ζ = (Nat.card Fqq) ^ δ - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
            Fintype.card_units, ← Nat.card_eq_fintype_card,
            FiniteField.natCard_extension Fqq p δ]
        have hdvd_ord : (Nat.card Fqq) ^ δ - 1 ∣ (Nat.card Fqq) ^ d - 1 := by
          rw [← hord_ζ]
          exact orderOf_dvd_of_pow_eq_one hunit_pow
        have hqd_gt1 : 0 < (Nat.card Fqq) ^ d - 1 := by
          have hgt : 1 < (Nat.card Fqq) ^ d := Nat.one_lt_pow (by omega) hq_gt
          omega
        have hle1 : δ ≤ d := by
          have hpow_le : (Nat.card Fqq) ^ δ ≤ (Nat.card Fqq) ^ d := by
            have hdvd_le := Nat.le_of_dvd hqd_gt1 hdvd_ord
            omega
          exact (Nat.pow_le_pow_iff_right hq_gt).mp hpow_le
        have haeval2 : Polynomial.aeval (ζ : E) (X ^ (Nat.card Fqq) ^ δ - X : Fqq[X]) = 0 := by
          simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
          rw [← FiniteField.natCard_extension Fqq p δ, ← Fintype.card_eq_nat_card]
          exact FiniteField.pow_card (ζ : E)
        have hdvd2 : F ∣ X ^ (Nat.card Fqq) ^ δ - X := minpoly.dvd Fqq (ζ : E) haeval2
        have hdvd_deg : d ∣ δ := hF_irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd2
        have hle2 : d ≤ δ := Nat.le_of_dvd (by omega) hdvd_deg
        omega
      refine ⟨F, hd_eq.le, fun P hP => ?_⟩
      rcases hP with h2 | rfl
      · have hP' : P = (P.1, 1) := Prod.ext rfl h2
        rw [hP', homogEval_affine hd_eq.le]
        intro hroot
        have hdvd_lin : X - C P.1 ∣ F := Polynomial.dvd_iff_isRoot.mpr hroot
        rcases hdvd_lin with ⟨G, hFG⟩
        rcases hF_irr.isUnit_or_isUnit hFG with hu1 | hu2
        · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
          rw [Polynomial.natDegree_X_sub_C] at hdeg1
          omega
        · have hdegG := Polynomial.natDegree_eq_zero_of_isUnit hu2
          have hG_ne : G ≠ 0 := IsUnit.ne_zero hu2
          have hdegF : F.natDegree = 1 := by
            rw [hFG, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero P.1) hG_ne,
              Polynomial.natDegree_X_sub_C, hdegG]
          change d = 1 at hdegF
          omega
      · rw [homogEval_infty, ← hd_eq]
        change F.leadingCoeff ≠ 0
        rw [hF_monic.leadingCoeff]
        exact one_ne_zero

end NodeL10

/-! ## Section 4: Theorem B — Frobenius-Twisted PGRS Orthogonality & Exact Criterion -/

section TheoremB

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]

/-- Collapsed polynomial-sum criterion (Blueprint Eq. (5)) for Hermitian orthogonality
`PGRS_{m_a}(S^{(q)}, u) ⊥_H PGRS_{m_b}(S, v)` (`m_a, m_b ≥ 1`). -/
theorem pgrs_frob_orth_iff_collapsed_sum
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ m_a m_b : ℕ} (hma : 1 ≤ m_a) (hmb : 1 ≤ m_b)
    (S : Fin n₀ → Fqq × Fqq) (u v : Fin n₀ → Fqq) :
    pgrsCode m_b S v ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) u) ↔
      ∀ s_deg : ℕ, s_deg ≤ m_a + m_b - 2 →
        ∑ j : Fin n₀, (frob Fq (u j) * v j) *
          homogEval (m_a + m_b - 2) (X ^ s_deg) (S j) = 0 := by
  have hbasis_inner : ∀ (α : Fin m_a) (β : Fin m_b),
      hermInner Fq
        (pgrsEncode m_a (frobLocus Fq S) u (Pi.single α 1))
        (pgrsEncode m_b S v (Pi.single β 1)) =
      frob Fq (∑ j : Fin n₀, (frob Fq (u j) * v j) *
        homogEval (m_a + m_b - 2) (X ^ ((α : ℕ) + (β : ℕ))) (S j)) := by
    intro α β
    have he1 : ∀ j : Fin n₀,
        pgrsEncode m_a (frobLocus Fq S) u (Pi.single α 1) j =
          u j * (frob Fq (S j).1 ^ (α : ℕ) * frob Fq (S j).2 ^ (α.rev : ℕ)) := by
      intro j
      simp only [pgrsEncode, frobLocus, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      rw [Finset.sum_eq_single α]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hnot; exact (hnot (Finset.mem_univ α)).elim
    have he2 : ∀ j : Fin n₀,
        pgrsEncode m_b S v (Pi.single β 1) j =
          v j * ((S j).1 ^ (β : ℕ) * (S j).2 ^ (β.rev : ℕ)) := by
      intro j
      simp only [pgrsEncode, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      rw [Finset.sum_eq_single β]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hnot; exact (hnot (Finset.mem_univ β)).elim
    simp only [hermInner, he1, he2, map_sum (frob Fq)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle_deg : (α : ℕ) + (β : ℕ) ≤ m_a + m_b - 2 := by
      have hα := α.isLt; have hβ := β.isLt; omega
    have hrev_sum : (α.rev : ℕ) + (β.rev : ℕ) = (m_a + m_b - 2) - ((α : ℕ) + (β : ℕ)) := by
      rw [Fin.val_rev, Fin.val_rev]
      have hα := α.isLt; have hβ := β.isLt; omega
    rw [homogEval_X_pow hle_deg]
    simp only [frob_mul, frob_pow, frob_frob hq2, pow_add, ← hrev_sum]
    ring
  constructor
  · intro horth s_deg hs_deg
    let α_nat : ℕ := min s_deg (m_a - 1)
    let β_nat : ℕ := s_deg - α_nat
    have hα_lt : α_nat < m_a := by omega
    have hβ_lt : β_nat < m_b := by omega
    have hsum_eq : α_nat + β_nat = s_deg := by omega
    let α : Fin m_a := ⟨α_nat, hα_lt⟩
    let β : Fin m_b := ⟨β_nat, hβ_lt⟩
    have hzero := horth ⟨Pi.single β 1, rfl⟩
      (pgrsEncode m_a (frobLocus Fq S) u (Pi.single α 1)) ⟨Pi.single α 1, rfl⟩
    rw [hbasis_inner α β] at hzero
    have hsum0 := (map_eq_zero (frob Fq)).mp hzero
    simpa [α, β, hsum_eq] using hsum0
  · intro hvanish
    rintro y ⟨c_b, rfl⟩ x ⟨c_a, rfl⟩
    have hc_a_eq : c_a = ∑ α : Fin m_a, c_a α • Pi.single α 1 := by
      ext α'
      simp [Finset.sum_apply, Pi.single_apply]
    have hc_b_eq : c_b = ∑ β : Fin m_b, c_b β • Pi.single β 1 := by
      ext β'
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin_a : pgrsEncode m_a (frobLocus Fq S) u c_a =
        ∑ α : Fin m_a, c_a α • pgrsEncode m_a (frobLocus Fq S) u (Pi.single α 1) := by
      conv_lhs => rw [hc_a_eq]
      rw [map_sum]
      simp only [map_smul]
    have hlin_b : pgrsEncode m_b S v c_b =
        ∑ β : Fin m_b, c_b β • pgrsEncode m_b S v (Pi.single β 1) := by
      conv_lhs => rw [hc_b_eq]
      rw [map_sum]
      simp only [map_smul]
    rw [hlin_a, hlin_b]
    have hsum_left : ∀ (f : Fin m_a → (Fin n₀ → Fqq)) (z : Fin n₀ → Fqq),
        hermInner Fq (∑ α : Fin m_a, f α) z = ∑ α : Fin m_a, hermInner Fq (f α) z := by
      intro f z
      simp only [hermInner, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hsum_right : ∀ (z : Fin n₀ → Fqq) (g : Fin m_b → (Fin n₀ → Fqq)),
        hermInner Fq z (∑ β : Fin m_b, g β) = ∑ β : Fin m_b, hermInner Fq z (g β) := by
      intro z g
      simp only [hermInner, Finset.sum_apply, map_sum (frob Fq), Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_left]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [hermInner_smul_left, hsum_right]
    suffices h0 : ∑ β : Fin m_b, hermInner Fq
        (pgrsEncode m_a (frobLocus Fq S) u (Pi.single α 1))
        (c_b β • pgrsEncode m_b S v (Pi.single β 1)) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [hermInner_smul_right, hbasis_inner α β]
    have hle_deg : (α : ℕ) + (β : ℕ) ≤ m_a + m_b - 2 := by
      have hα := α.isLt; have hβ := β.isLt; omega
    rw [hvanish _ hle_deg, frob_zero, mul_zero]

omit [Fintype Fqq] in
/-- **Theorem B(1) (Degenerate Dimension Case)**: When `m_a = 0` or `m_b = 0`, all-ones multipliers
give `PGRS_{m_a}(S^{(q)}, 1) ⊥_H PGRS_{m_b}(S, 1)`. -/
theorem pgrs_frob_orth_of_zero {n₀ m_a m_b : ℕ}
    (h0 : m_a = 0 ∨ m_b = 0) (S : Fin n₀ → Fqq × Fqq) :
    pgrsCode m_b S 1 ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) 1) := by
  rcases h0 with rfl | rfl
  · rintro y - x ⟨c_a, rfl⟩
    have hx0 : pgrsEncode 0 (frobLocus Fq S) 1 c_a = 0 := by
      ext j; simp [pgrsEncode]
    rw [hx0, hermInner_zero_left]
  · rintro y ⟨c_b, rfl⟩ x -
    have hy0 : pgrsEncode 0 S 1 c_b = 0 := by
      ext j; simp [pgrsEncode]
    rw [hy0, hermInner_zero_right]

/-- **Theorem B(3) (Sufficiency & Constructive Scaling Vector)**: Whenever `2 ≤ n₀`, `m_a + m_b ≤ n₀`,
and `(n₀, m_a + m_b) ≠ (#Fqq + 1, #Fqq)`, setting `v = 1` admits an explicit nowhere-zero scaling
vector `u : Fin n₀ → Fqq` such that `PGRS_{m_a}(S^{(q)}, u) ⊥_H PGRS_{m_b}(S, 1)`. -/
theorem exists_frob_pgrs_orth_scaling
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ m_a m_b : ℕ} (hn₀ : 2 ≤ n₀)
    {S : Fin n₀ → Fqq × Fqq} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (hm_sum : m_a + m_b ≤ n₀)
    (hnot_exc : ¬(n₀ = Fintype.card Fqq + 1 ∧ m_a + m_b = Fintype.card Fqq)) :
    ∃ u : Fin n₀ → Fqq,
      (∀ j, u j ≠ 0) ∧
      pgrsCode m_b S 1 ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) u) ∧
      pgrsCode m_a (frobLocus Fq S) u ≤ hermDual Fq (pgrsCode m_b S 1) := by
  classical
  have hsymm : ∀ u : Fin n₀ → Fqq,
      pgrsCode m_b S 1 ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) u) →
        pgrsCode m_a (frobLocus Fq S) u ≤ hermDual Fq (pgrsCode m_b S 1) :=
    fun u h => le_hermDual_symm hq2 h
  by_cases h0 : m_a = 0 ∨ m_b = 0
  · refine ⟨1, fun _ => one_ne_zero, pgrs_frob_orth_of_zero h0 S,
      hsymm 1 (pgrs_frob_orth_of_zero h0 S)⟩
  push Not at h0
  rcases h0 with ⟨hma0, hmb0⟩
  have hma1 : 1 ≤ m_a := by omega
  have hmb1 : 1 ≤ m_b := by omega
  let δ : ℕ := n₀ - (m_a + m_b)
  have hn₀_le : n₀ ≤ Fintype.card Fqq + 1 := card_le_of_pg1Can_injective hcan hinj
  -- Unified homogeneous polynomial helper whenever a degree-`δ` polynomial nonvanishing on `S` exists
  have h_from_poly : (∃ H : Fqq[X], H.natDegree ≤ δ ∧ ∀ j : Fin n₀, homogEval δ H (S j) ≠ 0) →
      ∃ u : Fin n₀ → Fqq, (∀ j, u j ≠ 0) ∧
        pgrsCode m_b S 1 ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) u) := by
    rintro ⟨H, hH_deg, hH_nz⟩
    let z : Fin n₀ → Fqq := fun j => homogEval δ H (S j) * projWeight Finset.univ S j
    let u : Fin n₀ → Fqq := fun j => frob Fq (z j)
    have hz_ne : ∀ j : Fin n₀, z j ≠ 0 := fun j =>
      mul_ne_zero (hH_nz j) (projWeight_ne_zero (fun i _ => hcan i) hinj.injOn (Finset.mem_univ j))
    have hu_ne : ∀ j : Fin n₀, u j ≠ 0 := fun j =>
      fun h0 => hz_ne j ((map_eq_zero (frob Fq)).mp h0)
    refine ⟨u, hu_ne, (pgrs_frob_orth_iff_collapsed_sum hq2 hma1 hmb1 S u 1).mpr ?_⟩
    intro s_deg hs_deg
    have hcongr : ∑ j : Fin n₀, (frob Fq (u j) * (1 : Fin n₀ → Fqq) j) *
          homogEval (m_a + m_b - 2) (X ^ s_deg) (S j) =
        ∑ j ∈ (Finset.univ : Finset (Fin n₀)),
          projWeight Finset.univ S j * homogEval (n₀ - 2) (H * X ^ s_deg) (S j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfrob_u : frob Fq (u j) * (1 : Fin n₀ → Fqq) j = z j := by
        simp [u, frob_frob hq2]
      rw [hfrob_u]
      dsimp only [z]
      have hd_add : δ + (m_a + m_b - 2) = n₀ - 2 := by omega
      have hX_deg : (X ^ s_deg : Fqq[X]).natDegree ≤ m_a + m_b - 2 := by
        rw [Polynomial.natDegree_X_pow]; exact hs_deg
      have hmul_hom := homogEval_mul_of_isPG1Can hH_deg hX_deg (hcan j)
      rw [hd_add] at hmul_hom
      rw [hmul_hom]
      ring
    rw [hcongr]
    have hcard_u : (Finset.univ : Finset (Fin n₀)).card = n₀ := Finset.card_fin n₀
    have hdeg_prod : (H * X ^ s_deg).natDegree ≤ (Finset.univ : Finset (Fin n₀)).card - 2 := by
      rw [hcard_u]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    have hcauchy := proj_cauchy_lagrange_eq_zero
      (s := (Finset.univ : Finset (Fin n₀))) (P := S)
      (by rw [hcard_u]; exact hn₀) (fun j _ => hcan j) hinj.injOn hdeg_prod
    simpa [hcard_u] using hcauchy
  rcases eq_or_lt_of_le hn₀_le with hn₀_top | hn₀_lt
  · -- Case `n₀ = q^2 + 1`: `m_a + m_b ≠ q^2`, hence `δ ≠ 1`, apply Node L10
    have hδ_ne1 : δ ≠ 1 := by
      intro hδ1
      apply hnot_exc
      exact ⟨hn₀_top, by omega⟩
    obtain ⟨F, hF_deg, hF_nz⟩ := (exists_rootFree_homog_iff (Fqq := Fqq) δ).mpr hδ_ne1
    obtain ⟨u, hu_ne, horth⟩ := h_from_poly ⟨F, hF_deg, fun j => hF_nz (S j) (hcan j)⟩
    exact ⟨u, hu_ne, horth, hsymm u horth⟩
  · -- Case `n₀ ≤ q^2`: either `S = Fqq × {1}` (`u = 1`) or there is an affine point `(γ, 1) ∉ S`
    by_cases hfull_aff : n₀ = Fintype.card Fqq ∧ ∀ j : Fin n₀, S j ≠ (1, 0)
    · -- Subcase `S = Fqq × {1}`: all-ones `u = 1` works directly!
      rcases hfull_aff with ⟨hn₀_q2, hno_inf⟩
      have horth1 : pgrsCode m_b S 1 ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) 1) := by
        rw [pgrs_frob_orth_iff_collapsed_sum hq2 hma1 hmb1 S 1 1]
        intro s_deg hs_deg
        let fstS : Fin n₀ → Fqq := fun j => (S j).1
        have hS_aff : ∀ j : Fin n₀, S j = (fstS j, 1) := fun j =>
          isPG1Can_eq_affine_of_ne_infty (hcan j) (hno_inf j)
        have hfst_inj : Function.Injective fstS := fun i j hij =>
          hinj (by rw [hS_aff i, hS_aff j, hij])
        have hbij : Function.Bijective fstS :=
          (Fintype.bijective_iff_injective_and_card fstS).mpr
            ⟨hfst_inj, by rw [Fintype.card_fin, hn₀_q2]⟩
        have hcongr : ∑ j : Fin n₀,
              (frob Fq ((1 : Fin n₀ → Fqq) j) * (1 : Fin n₀ → Fqq) j) *
                homogEval (m_a + m_b - 2) (X ^ s_deg) (S j) =
            ∑ j : Fin n₀, (fstS j) ^ s_deg := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hS_aff j, homogEval_X_pow hs_deg]
          simp
        rw [hcongr]
        have heq_sum : (∑ j : Fin n₀, (fstS j) ^ s_deg) = ∑ x : Fqq, x ^ s_deg :=
          Equiv.sum_comp (Equiv.ofBijective fstS hbij) (fun x : Fqq => x ^ s_deg)
        rw [heq_sum]
        exact FiniteField.sum_pow_lt_card_sub_one Fqq s_deg (by omega)
      exact ⟨1, fun _ => one_ne_zero, horth1, hsymm 1 horth1⟩
    · -- Subcase: an affine point `(γ, 1)` is missing from `S`!
      have hex_missing_aff : ∃ γ : Fqq, ∀ j : Fin n₀, S j ≠ (γ, 1) := by
        by_contra hall_present
        push Not at hall_present
        choose idx hidx using hall_present
        have hidx_inj : Function.Injective idx := fun x y hxy => by
          have hx := hidx x
          rw [hxy, hidx y] at hx
          exact (Prod.mk.inj hx).1.symm
        have hle_card : Fintype.card Fqq ≤ n₀ := by
          have := Fintype.card_le_of_injective idx hidx_inj
          simpa using this
        have hn₀_eq : n₀ = Fintype.card Fqq := by omega
        have hbij_idx : Function.Bijective idx :=
          (Fintype.bijective_iff_injective_and_card idx).mpr
            ⟨hidx_inj, by rw [Fintype.card_fin, hn₀_eq]⟩
        apply hfull_aff
        refine ⟨hn₀_eq, fun j hj_inf => ?_⟩
        obtain ⟨x, rfl⟩ := hbij_idx.2 j
        rw [hidx x] at hj_inf
        exact one_ne_zero (Prod.mk.inj hj_inf).2
      obtain ⟨γ, hγ⟩ := hex_missing_aff
      let H : Fqq[X] := (X - C γ) ^ δ
      have hH_monic : H.Monic := (Polynomial.monic_X_sub_C γ).pow δ
      have hH_deg : H.natDegree = δ := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hH_nz : ∀ j : Fin n₀, homogEval δ H (S j) ≠ 0 := by
        intro j
        rcases hcan j with h2 | hinf
        · have hSj : S j = ((S j).1, 1) := Prod.ext rfl h2
          rw [hSj, homogEval_affine hH_deg.le]
          simp only [H, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          refine pow_ne_zero δ (sub_ne_zero.mpr ?_)
          intro hEq
          exact hγ j (by rw [hSj, hEq])
        · rw [hinf, homogEval_infty, ← hH_deg]
          change H.leadingCoeff ≠ 0
          rw [hH_monic.leadingCoeff]
          exact one_ne_zero
      obtain ⟨u, hu_ne, horth⟩ := h_from_poly ⟨H, hH_deg.le, hH_nz⟩
      exact ⟨u, hu_ne, horth, hsymm u horth⟩

/-- **Theorem B(2) (Exact Necessary & Sufficient Criterion)**: For `1 ≤ m_a`, `1 ≤ m_b`,
`m_a + m_b ≤ n₀`, and `2 ≤ n₀`, nowhere-zero scaling vectors `u, v` with
`PGRS_{m_a}(S^{(q)}, u) ⊥_H PGRS_{m_b}(S, v)` exist **if and only if**
`(n₀, m_a + m_b) ≠ (#Fqq + 1, #Fqq)`. -/
theorem exists_frob_pgrs_orth_iff
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ m_a m_b : ℕ} (hn₀ : 2 ≤ n₀) (hma : 1 ≤ m_a) (hmb : 1 ≤ m_b)
    {S : Fin n₀ → Fqq × Fqq} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (hm_sum : m_a + m_b ≤ n₀) :
    (∃ u v : Fin n₀ → Fqq,
      (∀ j, u j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      pgrsCode m_b S v ≤ hermDual Fq (pgrsCode m_a (frobLocus Fq S) u)) ↔
    ¬(n₀ = Fintype.card Fqq + 1 ∧ m_a + m_b = Fintype.card Fqq) := by
  classical
  constructor
  · rintro ⟨u, v, hu_ne, hv_ne, horth⟩ ⟨hn₀_eq, hsum_eq⟩
    let q2 := Fintype.card Fqq
    have hq_gt : 1 < Fintype.card Fq := Fintype.one_lt_card
    have hq2_ge4 : 4 ≤ q2 := by
      change 4 ≤ Fintype.card Fqq
      rw [hq2]
      nlinarith
    have hcollapsed := (pgrs_frob_orth_iff_collapsed_sum hq2 hma hmb S u v).mp horth
    let z : Fin n₀ → Fqq := fun j => frob Fq (u j) * v j
    have hz_ne : ∀ j : Fin n₀, z j ≠ 0 := fun j =>
      mul_ne_zero (fun h0 => hu_ne j ((map_eq_zero (frob Fq)).mp h0)) (hv_ne j)
    have himg : Finset.univ.image S = pg1CanFinset Fqq :=
      image_eq_pg1CanFinset_of_card_eq hcan hinj hn₀_eq
    have hex_pt : ∀ P : Fqq × Fqq, IsPG1Can P → ∃ j : Fin n₀, S j = P := by
      intro P hP
      have hmem : P ∈ Finset.univ.image S := by
        rw [himg]
        exact mem_pg1CanFinset_iff.mpr hP
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, hj⟩
    obtain ⟨j_inf, hj_inf⟩ := hex_pt (1, 0) isPG1Can_infty
    choose idx_aff hidx_aff using fun x : Fqq => hex_pt (x, 1) (isPG1Can_affine x)
    have hidx_inj : Function.Injective idx_aff := fun x y hxy => by
      have hx := hidx_aff x
      rw [hxy, hidx_aff y] at hx
      exact (Prod.mk.inj hx).1.symm
    have hnot_inf : ∀ x : Fqq, idx_aff x ≠ j_inf := fun x hEq => by
      have hx := hidx_aff x
      rw [hEq, hj_inf] at hx
      exact one_ne_zero (Prod.mk.inj hx).2.symm
    have huniv_part : (Finset.univ : Finset (Fin n₀)) =
        insert j_inf (Finset.univ.image idx_aff) := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hj_not : j_inf ∉ Finset.univ.image idx_aff := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨x, hx⟩
        exact hnot_inf x hx
      rw [Finset.card_insert_of_notMem hj_not,
        Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, hn₀_eq]
    let g : Fqq → Fqq := fun x => z (idx_aff x)
    let Pg : Fqq[X] := Lagrange.interpolate Finset.univ id g
    have hPg_eval : ∀ x : Fqq, Pg.eval x = g x := fun x =>
      Lagrange.eval_interpolate_at_node g Function.injective_id.injOn (Finset.mem_univ x)
    have hPg_deg : Pg.natDegree ≤ q2 - 1 := by
      have hdeg :=
        Lagrange.degree_interpolate_le (s := (Finset.univ : Finset Fqq)) g Function.injective_id.injOn
      rw [Finset.card_univ] at hdeg
      exact Polynomial.natDegree_le_of_degree_le hdeg
    have hmoment : ∀ s_deg : ℕ, s_deg ≤ q2 - 2 →
        (∑ x : Fqq, g x * x ^ s_deg) = -Pg.coeff (q2 - 1 - s_deg) := by
      intro s_deg hs_deg
      have hexp : ∀ x : Fqq, g x * x ^ s_deg =
          ∑ t ∈ Finset.range q2, Pg.coeff t * x ^ (t + s_deg) := by
        intro x
        rw [← hPg_eval x, Polynomial.eval_eq_sum_range' (by omega : Pg.natDegree < q2),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, ← pow_add]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hterm : ∀ t ∈ Finset.range q2,
          (∑ x : Fqq, Pg.coeff t * x ^ (t + s_deg)) =
            Pg.coeff t * (if t + s_deg = q2 - 1 then -1 else 0) := by
        intro t ht
        rw [← Finset.mul_sum]
        congr 1
        have hlt_2q : t + s_deg < 2 * (q2 - 1) := by
          have ht_lt : t < q2 := Finset.mem_range.mp ht
          omega
        exact sum_pow_lt_two_mul_card_sub_one hlt_2q
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (q2 - 1 - s_deg)]
      · have hts : (q2 - 1 - s_deg) + s_deg = q2 - 1 := by omega
        simp [hts]
      · intro t ht hne
        have hts_ne : t + s_deg ≠ q2 - 1 := by
          have ht_lt : t < q2 := Finset.mem_range.mp ht
          omega
        simp [hts_ne]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hsum_split : ∀ s_deg : ℕ, s_deg ≤ q2 - 2 →
        z j_inf * homogEval (q2 - 2) (X ^ s_deg) (1, 0) +
          ∑ x : Fqq, g x * x ^ s_deg = 0 := by
      intro s_deg hs_deg
      have h0 := hcollapsed s_deg (by omega)
      have hdeg_eq : m_a + m_b - 2 = q2 - 2 := by omega
      rw [hdeg_eq] at h0
      change ∑ j ∈ (Finset.univ : Finset (Fin n₀)),
        z j * homogEval (q2 - 2) (X ^ s_deg) (S j) = 0 at h0
      have hj_not : j_inf ∉ Finset.univ.image idx_aff := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨x, hx⟩
        exact hnot_inf x hx
      rw [huniv_part, Finset.sum_insert hj_not, hj_inf,
        Finset.sum_image (fun x _ y _ hxy => hidx_inj hxy)] at h0
      have h_aff_eq : (∑ x : Fqq, z (idx_aff x) * homogEval (q2 - 2) (X ^ s_deg) (S (idx_aff x))) =
          ∑ x : Fqq, g x * x ^ s_deg := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hidx_aff x, homogEval_X_pow hs_deg]
        simp [g]
      rw [h_aff_eq] at h0
      exact h0
    have hcoeff_high : ∀ t : ℕ, 2 ≤ t → t < q2 → Pg.coeff t = 0 := by
      intro t ht2 ht_lt
      let s_deg : ℕ := q2 - 1 - t
      have hs_le : s_deg ≤ q2 - 2 := by omega
      have hs_ne : q2 - 2 ≠ s_deg := by omega
      have hsplit := hsum_split s_deg hs_le
      simp only [homogEval_infty, Polynomial.coeff_X_pow, hs_ne, ↓reduceIte,
        mul_zero, zero_add, hmoment s_deg hs_le] at hsplit
      have hidx_t : q2 - 1 - s_deg = t := by omega
      rw [hidx_t] at hsplit
      exact neg_eq_zero.mp hsplit
    have hcoeff1_ne : Pg.coeff 1 ≠ 0 := by
      have hsplit := hsum_split (q2 - 2) le_rfl
      have hidx1 : q2 - 1 - (q2 - 2) = 1 := by omega
      simp only [homogEval_infty, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        hmoment (q2 - 2) le_rfl, hidx1] at hsplit
      have heq1 : Pg.coeff 1 = z j_inf := by
        calc Pg.coeff 1 = z j_inf - (z j_inf + -Pg.coeff 1) := by ring
          _ = z j_inf - 0 := by rw [hsplit]
          _ = z j_inf := sub_zero _
      rw [heq1]
      exact hz_ne j_inf
    let x₀ : Fqq := -Pg.coeff 0 * (Pg.coeff 1)⁻¹
    have hg_x₀ : g x₀ = 0 := by
      rw [← hPg_eval x₀, Polynomial.eval_eq_sum_range' (by omega : Pg.natDegree < q2)]
      have hsplit2 : Finset.range q2 = insert 0 (insert 1 ((Finset.range q2).filter (2 ≤ ·))) := by
        ext t
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
        omega
      rw [hsplit2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have htail0 : ∑ t ∈ (Finset.range q2).filter (2 ≤ ·), Pg.coeff t * x₀ ^ t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        obtain ⟨ht_r, ht2⟩ := Finset.mem_filter.mp ht
        rw [hcoeff_high t ht2 (Finset.mem_range.mp ht_r), zero_mul]
      rw [htail0, add_zero, pow_zero, mul_one, pow_one]
      dsimp only [x₀]
      calc Pg.coeff 0 + Pg.coeff 1 * (-Pg.coeff 0 * (Pg.coeff 1)⁻¹)
          = Pg.coeff 0 - Pg.coeff 0 * (Pg.coeff 1 * (Pg.coeff 1)⁻¹) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hcoeff1_ne, mul_one, sub_self]
    exact hz_ne (idx_aff x₀) hg_x₀
  · intro hnot_exc
    obtain ⟨u, hu_ne, horth, -⟩ :=
      exists_frob_pgrs_orth_scaling hq2 hn₀ hcan hinj hm_sum hnot_exc
    exact ⟨u, 1, hu_ne, fun _ => one_ne_zero, horth⟩

end TheoremB

/-! ## Section 5: Theorem C — Four Explicit Hermitian Self-Orthogonal PGRS Families (M1–M4) -/

section TheoremC

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]

omit [Fintype Fqq] in
/-- Basis Gram-vanishing sufficient condition for Hermitian self-orthogonality of `pgrsCode m S v`. -/
theorem pgrsCode_self_orthogonal_of_gram_zero
    {m n₀ : ℕ} {S : Fin n₀ → Fqq × Fqq} {v : Fin n₀ → Fqq}
    (hgram : ∀ a b : Fin m,
      ∑ j : Fin n₀, (v j * frob Fq (v j)) *
        ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
        (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ)) = 0) :
    pgrsCode m S v ≤ hermDual Fq (pgrsCode m S v) := by
  rintro y ⟨c_b, rfl⟩ x ⟨c_a, rfl⟩
  simp only [hermInner, pgrsEncode, LinearMap.coe_mk, AddHom.coe_mk]
  have hexpand : ∀ j : Fin n₀,
      (v j * ∑ a : Fin m, c_a a * (S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
        frob Fq (v j * ∑ b : Fin m, c_b b * (S j).1 ^ (b : ℕ) * (S j).2 ^ (b.rev : ℕ)) =
      ∑ a : Fin m, ∑ b : Fin m, c_a a * frob Fq (c_b b) *
        ((v j * frob Fq (v j)) *
          ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
          (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ))) := by
    intro j
    rw [frob_mul, map_sum (frob Fq : Fqq →ₐ[Fq] Fqq),
      Finset.mul_sum (a := v j), Finset.mul_sum (a := frob Fq (v j)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [frob_mul, frob_mul, frob_pow, frob_pow]
    ring
  simp_rw [hexpand]
  have hswap_outer : (∑ j : Fin n₀, ∑ a : Fin m, ∑ b : Fin m, c_a a * frob Fq (c_b b) *
        ((v j * frob Fq (v j)) *
          ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
          (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ)))) =
      ∑ a : Fin m, ∑ b : Fin m, c_a a * frob Fq (c_b b) *
        (∑ j : Fin n₀, (v j * frob Fq (v j)) *
          ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
          (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap_outer]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [hgram a b, mul_zero]

/-- **Theorem C(1) — Family M1 (Full Affine Plane `n₀ = q^2`, `0 ≤ m ≤ q - 1`, `v = 1`)**:
On `S = {(x, 1) : x ∈ Fqq}`, `pgrsCode m S 1` is Hermitian self-orthogonal. -/
theorem hso_family_M1
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ m : ℕ} {S : Fin n₀ → Fqq × Fqq}
    (hn₀ : n₀ = Fintype.card Fqq)
    (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (hno_inf : ∀ j, S j ≠ (1, 0))
    (hm : m ≤ Fintype.card Fq - 1) :
    pgrsCode m S 1 ≤ hermDual Fq (pgrsCode m S 1) := by
  apply pgrsCode_self_orthogonal_of_gram_zero
  intro a b
  let fstS : Fin n₀ → Fqq := fun j => (S j).1
  have hS_aff : ∀ j : Fin n₀, S j = (fstS j, 1) := fun j =>
    isPG1Can_eq_affine_of_ne_infty (hcan j) (hno_inf j)
  have hfst_inj : Function.Injective fstS := fun i j hij =>
    hinj (by rw [hS_aff i, hS_aff j, hij])
  have hbij : Function.Bijective fstS :=
    (Fintype.bijective_iff_injective_and_card fstS).mpr
      ⟨hfst_inj, by rw [Fintype.card_fin, hn₀]⟩
  let q := Fintype.card Fq
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hcongr : (∑ j : Fin n₀, ((1 : Fin n₀ → Fqq) j * frob Fq ((1 : Fin n₀ → Fqq) j)) *
        ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
        (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ))) =
      ∑ j : Fin n₀, (fstS j) ^ ((a : ℕ) + q * (b : ℕ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (S j).2 = 1 := (Prod.mk.inj (hS_aff j)).2
    rw [h2]
    simp only [Pi.one_apply, one_mul, one_pow, mul_one, frob_apply, ← pow_mul, ← pow_add]
    rfl
  have heq_sum : (∑ j : Fin n₀, (fstS j) ^ ((a : ℕ) + q * (b : ℕ))) =
      ∑ x : Fqq, x ^ ((a : ℕ) + q * (b : ℕ)) :=
    Equiv.sum_comp (Equiv.ofBijective fstS hbij) (fun x : Fqq => x ^ ((a : ℕ) + q * (b : ℕ)))
  rw [hcongr, heq_sum]
  apply FiniteField.sum_pow_lt_card_sub_one Fqq
  have hq2' : Fintype.card Fqq = q ^ 2 := hq2
  rw [hq2']
  have ha : (a : ℕ) < m := a.isLt
  have hb : (b : ℕ) < m := b.isLt
  have hm' : m ≤ q - 1 := hm
  have ha2 : (a : ℕ) + 2 ≤ q := by omega
  have hb2 : (b : ℕ) + 2 ≤ q := by omega
  have hstrict : ((a : ℕ) + q * (b : ℕ)) + 1 < q ^ 2 := by nlinarith
  omega

/-- **Theorem C(2) — Family M2 (Additive `Fq`-Coset Unions `n₀ = τ q`, `2 ≤ τ ≤ q`)**:
For `θ ∈ Fqq \ Fq`, distinct `β : Fin τ → Fq`, and norm preimages `η_t^{q+1} = nodalWeight β t`,
`pgrsCode m S v` is Hermitian self-orthogonal for `m ≤ min(q - 1, ⌊(q + τ - 1)/2⌋)`. -/
theorem hso_family_M2
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {τ m : ℕ} (hτ : 2 ≤ τ)
    {θ : Fqq} (hθ : θ ∉ Set.range (algebraMap Fq Fqq))
    {β : Fin τ → Fq} (hβ : Function.Injective β)
    {η : Fin τ → Fqq} (hη_ne : ∀ t, η t ≠ 0)
    (hη_norm : ∀ t : Fin τ,
      η t * frob Fq (η t) = algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ β t))
    (hm_q : m ≤ Fintype.card Fq - 1)
    (hm_2 : 2 * m ≤ Fintype.card Fq + τ - 1) :
    let e := finProdFinEquiv (m := τ) (n := Fintype.card Fq)
    let x_enum := (Fintype.equivFin Fq).symm
    let S : Fin (τ * Fintype.card Fq) → Fqq × Fqq := fun j =>
      let p := e.symm j
      (algebraMap Fq Fqq (x_enum p.2) + algebraMap Fq Fqq (β p.1) * θ, 1)
    let v : Fin (τ * Fintype.card Fq) → Fqq := fun j => η (e.symm j).1
    (∀ j, IsPG1Can (S j)) ∧ Function.Injective S ∧ (∀ j, v j ≠ 0) ∧
      pgrsCode m S v ≤ hermDual Fq (pgrsCode m S v) := by
  intro e x_enum S v
  have hcan : ∀ j, IsPG1Can (S j) := fun _ => Or.inl rfl
  have hv_ne : ∀ j, v j ≠ 0 := fun j => hη_ne (e.symm j).1
  have hinj_pair := (pairToExt_bijective (Fq := Fq) (Fqq := Fqq) hq2 hθ).1
  have hinj : Function.Injective S := by
    intro i j hij
    have h1 : pairToExt (Fq := Fq) θ (x_enum (e.symm i).2, β (e.symm i).1) =
        pairToExt (Fq := Fq) θ (x_enum (e.symm j).2, β (e.symm j).1) := (Prod.mk.inj hij).1
    have hp := Prod.mk.inj (hinj_pair h1)
    have ht : (e.symm i).1 = (e.symm j).1 := hβ hp.2
    have hx : (e.symm i).2 = (e.symm j).2 := x_enum.injective hp.1
    exact e.symm.injective (Prod.ext ht hx)
  refine ⟨hcan, hinj, hv_ne, pgrsCode_self_orthogonal_of_gram_zero ?_⟩
  intro a b
  let q := Fintype.card Fq
  have hq_gt : 1 < q := Fintype.one_lt_card
  -- Reindex `Fin (τ * q)` along `e : Fin τ × Fin q ≃ Fin (τ * q)` and `x_enum : Fin q ≃ Fq`
  have hreindex : (∑ j : Fin (τ * q), (v j * frob Fq (v j)) *
        ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
        (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ))) =
      ∑ t : Fin τ, ∑ x : Fq,
        algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ β t) *
          (algebraMap Fq Fqq x + algebraMap Fq Fqq (β t) * θ) ^ (a : ℕ) *
          (algebraMap Fq Fqq x + algebraMap Fq Fqq (β t) * frob Fq θ) ^ (b : ℕ) := by
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp x_enum.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S, v, e.symm_apply_apply, x_enum, Equiv.symm_symm, Equiv.symm_apply_apply,
      one_pow, mul_one, frob_one, hη_norm, frob_add, frob_mul, frob_algebraMap]
  rw [hreindex]
  -- Binomial expansion of `(x + β_t θ)^a` and `(x + β_t θ^q)^b`
  have hexpand_tx : ∀ (t : Fin τ) (x : Fq),
      algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ β t) *
        (algebraMap Fq Fqq x + algebraMap Fq Fqq (β t) * θ) ^ (a : ℕ) *
        (algebraMap Fq Fqq x + algebraMap Fq Fqq (β t) * frob Fq θ) ^ (b : ℕ) =
      ∑ u ∈ Finset.range ((a : ℕ) + 1), ∑ w ∈ Finset.range ((b : ℕ) + 1),
        (((a : ℕ).choose u : Fqq) * ((b : ℕ).choose w : Fqq) *
          θ ^ ((a : ℕ) - u) * (frob Fq θ) ^ ((b : ℕ) - w)) *
          algebraMap Fq Fqq
            (Lagrange.nodalWeight Finset.univ β t * (β t) ^ (((a : ℕ) - u) + ((b : ℕ) - w)) *
              x ^ (u + w)) := by
    intro t x
    have hmul_sums : ∀ (c : Fqq) (f : ℕ → Fqq) (g : ℕ → Fqq),
        c * (∑ u ∈ Finset.range ((a : ℕ) + 1), f u) * (∑ w ∈ Finset.range ((b : ℕ) + 1), g w) =
          ∑ u ∈ Finset.range ((a : ℕ) + 1), ∑ w ∈ Finset.range ((b : ℕ) + 1), c * f u * g w := by
      intro c f g
      rw [Finset.mul_sum (a := c), Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    rw [add_pow, add_pow, hmul_sums]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [mul_pow, pow_add, map_mul, map_pow]
    ring
  simp_rw [hexpand_tx]
  have hswap1 : ∀ t : Fin τ,
      (∑ x : Fq, ∑ u ∈ Finset.range ((a : ℕ) + 1), ∑ w ∈ Finset.range ((b : ℕ) + 1),
        (((a : ℕ).choose u : Fqq) * ((b : ℕ).choose w : Fqq) *
          θ ^ ((a : ℕ) - u) * (frob Fq θ) ^ ((b : ℕ) - w)) *
          algebraMap Fq Fqq
            (Lagrange.nodalWeight Finset.univ β t * (β t) ^ (((a : ℕ) - u) + ((b : ℕ) - w)) *
              x ^ (u + w))) =
      ∑ u ∈ Finset.range ((a : ℕ) + 1), ∑ w ∈ Finset.range ((b : ℕ) + 1),
        (((a : ℕ).choose u : Fqq) * ((b : ℕ).choose w : Fqq) *
          θ ^ ((a : ℕ) - u) * (frob Fq θ) ^ ((b : ℕ) - w)) *
          algebraMap Fq Fqq
            (Lagrange.nodalWeight Finset.univ β t * (β t) ^ (((a : ℕ) - u) + ((b : ℕ) - w)) *
              ∑ x : Fq, x ^ (u + w)) := by
    intro t
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum]
  simp_rw [hswap1]
  have hswap2 : (∑ t : Fin τ, ∑ u ∈ Finset.range ((a : ℕ) + 1), ∑ w ∈ Finset.range ((b : ℕ) + 1),
        (((a : ℕ).choose u : Fqq) * ((b : ℕ).choose w : Fqq) *
          θ ^ ((a : ℕ) - u) * (frob Fq θ) ^ ((b : ℕ) - w)) *
          algebraMap Fq Fqq
            (Lagrange.nodalWeight Finset.univ β t * (β t) ^ (((a : ℕ) - u) + ((b : ℕ) - w)) *
              ∑ x : Fq, x ^ (u + w))) =
      ∑ u ∈ Finset.range ((a : ℕ) + 1), ∑ w ∈ Finset.range ((b : ℕ) + 1),
        (((a : ℕ).choose u : Fqq) * ((b : ℕ).choose w : Fqq) *
          θ ^ ((a : ℕ) - u) * (frob Fq θ) ^ ((b : ℕ) - w)) *
          algebraMap Fq Fqq
            ((∑ t : Fin τ, Lagrange.nodalWeight Finset.univ β t *
                (β t) ^ (((a : ℕ) - u) + ((b : ℕ) - w))) *
              ∑ x : Fq, x ^ (u + w)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
  rw [hswap2]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => ?_
  have hu_le : u ≤ (a : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hw_le : w ≤ (b : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have ha_lt : (a : ℕ) < m := a.isLt
  have hb_lt : (b : ℕ) < m := b.isLt
  have huw_lt : u + w < 2 * (Fintype.card Fq - 1) := by omega
  have hinner0 : (∑ t : Fin τ,
      Lagrange.nodalWeight Finset.univ β t * (β t) ^ (((a : ℕ) - u) + ((b : ℕ) - w))) *
        (∑ x : Fq, x ^ (u + w)) = 0 := by
    rw [sum_pow_lt_two_mul_card_sub_one huw_lt]
    by_cases huw_eq : u + w = Fintype.card Fq - 1
    · have hβ_deg : (((a : ℕ) - u) + ((b : ℕ) - w)) + 1 <
          (Finset.univ : Finset (Fin τ)).card := by
        rw [Finset.card_fin]
        omega
      rw [euler_lagrange_pow_eq_zero hβ.injOn hβ_deg, zero_mul]
    · simp only [huw_eq, ↓reduceIte, mul_zero]
  rw [hinner0, map_zero, mul_zero]

omit [Algebra Fq Fqq] in
/-- Explicit generator `ξ₀ ∈ Fqqˣ` of the norm-`1` circle `U_{q+1}` of order `q + 1`. -/
theorem exists_norm_one_generator (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2) :
    ∃ ξ₀ : Fqq, ξ₀ ≠ 0 ∧
      ξ₀ ^ (Fintype.card Fq + 1) = 1 ∧
      Function.Injective (fun k : Fin (Fintype.card Fq + 1) => ξ₀ ^ (k : ℕ)) := by
  classical
  let q := Fintype.card Fq
  have hq_gt : 1 < q := Fintype.one_lt_card
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fqqˣ)
  have hord_ζ : orderOf ζ = (q - 1) * (q + 1) := by
    have hcard_u : Fintype.card Fqqˣ = q ^ 2 - 1 := by rw [Fintype.card_units, hq2]
    have h1 : orderOf ζ = Fintype.card Fqqˣ := by
      rw [← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hζ
    rw [h1, hcard_u]
    have hsq : q ^ 2 - 1 = q ^ 2 - 1 ^ 2 := by simp
    rw [hsq, Nat.sq_sub_sq, mul_comm]
  let u₀ : Fqqˣ := ζ ^ (q - 1)
  have hord_u₀ : orderOf u₀ = q + 1 := by
    change orderOf (ζ ^ (q - 1)) = q + 1
    rw [orderOf_pow' ζ (by omega), hord_ζ]
    have hgcd : Nat.gcd ((q - 1) * (q + 1)) (q - 1) = q - 1 :=
      Nat.gcd_eq_right ⟨q + 1, rfl⟩
    rw [hgcd]
    exact Nat.mul_div_cancel_left (q + 1) (by omega)
  refine ⟨(u₀ : Fqq), Units.ne_zero u₀, ?_, ?_⟩
  · have hu_pow : u₀ ^ (q + 1) = 1 := by
      rw [← hord_u₀, pow_orderOf_eq_one]
    exact congr_arg Units.val hu_pow
  · intro i j hij
    have hu_eq : u₀ ^ (i : ℕ) = u₀ ^ (j : ℕ) := Units.ext hij
    have hi : (i : ℕ) < orderOf u₀ := by rw [hord_u₀]; exact i.isLt
    have hj : (j : ℕ) < orderOf u₀ := by rw [hord_u₀]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hu_eq)

omit [Fintype Fqq] in
/-- **Theorem C(3) — Family M3 (Norm-Circle Multiplicative Unions `n₀ = τ(q + 1)`,
`2 ≤ τ ≤ q - 1`, `0 ≤ m ≤ τ - 1`)**:
On `S = ⊔_t { (z_t ξ₀^k, 1) : 0 ≤ k ≤ q }` with `z_t^{q+1} = γ_t` and `η_t^{q+1} = nodalWeight γ t`,
`pgrsCode m S v` is Hermitian self-orthogonal. -/
theorem hso_family_M3
    {τ m : ℕ} (hτ_lo : 2 ≤ τ) (hτ_hi : τ ≤ Fintype.card Fq - 1)
    {ξ₀ : Fqq} (_hξ_ne : ξ₀ ≠ 0)
    (hξ_pow : ξ₀ ^ (Fintype.card Fq + 1) = 1)
    (hξ_inj : Function.Injective (fun k : Fin (Fintype.card Fq + 1) => ξ₀ ^ (k : ℕ)))
    {γ : Fin τ → Fq} (hγ_inj : Function.Injective γ)
    {z η : Fin τ → Fqq}
    (hz_ne : ∀ t, z t ≠ 0)
    (hz_norm : ∀ t, z t * frob Fq (z t) = algebraMap Fq Fqq (γ t))
    (hη_ne : ∀ t, η t ≠ 0)
    (hη_norm : ∀ t,
      η t * frob Fq (η t) = algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ γ t))
    (hm : m ≤ τ - 1) :
    let q := Fintype.card Fq
    let e := finProdFinEquiv (m := τ) (n := q + 1)
    let S : Fin (τ * (q + 1)) → Fqq × Fqq := fun j =>
      let p := e.symm j
      (z p.1 * ξ₀ ^ (p.2 : ℕ), 1)
    let v : Fin (τ * (q + 1)) → Fqq := fun j => η (e.symm j).1
    (∀ j, IsPG1Can (S j)) ∧ Function.Injective S ∧ (∀ j, v j ≠ 0) ∧
      pgrsCode m S v ≤ hermDual Fq (pgrsCode m S v) := by
  intro q e S v
  have hcan : ∀ j, IsPG1Can (S j) := fun _ => Or.inl rfl
  have hv_ne : ∀ j, v j ≠ 0 := fun j => hη_ne (e.symm j).1
  have hξ_norm1 : ξ₀ * frob Fq ξ₀ = 1 := by
    rw [mul_frob_eq_pow, hξ_pow]
  have hinj : Function.Injective S := by
    intro i j hij
    have h1 : z (e.symm i).1 * ξ₀ ^ ((e.symm i).2 : ℕ) =
        z (e.symm j).1 * ξ₀ ^ ((e.symm j).2 : ℕ) := (Prod.mk.inj hij).1
    have hnorm_eq : (z (e.symm i).1 * ξ₀ ^ ((e.symm i).2 : ℕ)) *
          frob Fq (z (e.symm i).1 * ξ₀ ^ ((e.symm i).2 : ℕ)) =
        (z (e.symm j).1 * ξ₀ ^ ((e.symm j).2 : ℕ)) *
          frob Fq (z (e.symm j).1 * ξ₀ ^ ((e.symm j).2 : ℕ)) := by
      rw [h1]
    have hsimp_norm : ∀ (t : Fin τ) (k : Fin (q + 1)),
        (z t * ξ₀ ^ (k : ℕ)) * frob Fq (z t * ξ₀ ^ (k : ℕ)) = algebraMap Fq Fqq (γ t) := by
      intro t k
      calc (z t * ξ₀ ^ (k : ℕ)) * frob Fq (z t * ξ₀ ^ (k : ℕ))
          = (z t * frob Fq (z t)) * (ξ₀ * frob Fq ξ₀) ^ (k : ℕ) := by
            rw [frob_mul, frob_pow, mul_pow]
            ring
        _ = algebraMap Fq Fqq (γ t) := by
            rw [hz_norm t, hξ_norm1, one_pow, mul_one]
    rw [hsimp_norm, hsimp_norm] at hnorm_eq
    have ht : (e.symm i).1 = (e.symm j).1 := hγ_inj ((algebraMap Fq Fqq).injective hnorm_eq)
    rw [ht] at h1
    have hk_pow : ξ₀ ^ ((e.symm i).2 : ℕ) = ξ₀ ^ ((e.symm j).2 : ℕ) :=
      mul_left_cancel₀ (hz_ne _) h1
    have hk : (e.symm i).2 = (e.symm j).2 := hξ_inj hk_pow
    exact e.symm.injective (Prod.ext ht hk)
  refine ⟨hcan, hinj, hv_ne, pgrsCode_self_orthogonal_of_gram_zero ?_⟩
  intro a b
  have hreindex : (∑ j : Fin (τ * (q + 1)), (v j * frob Fq (v j)) *
        ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
        (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ))) =
      (∑ t : Fin τ, algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ γ t) *
        (z t) ^ (a : ℕ) * (frob Fq (z t)) ^ (b : ℕ)) *
      (∑ k : Fin (q + 1),
        (ξ₀ ^ (a : ℕ) * (frob Fq ξ₀) ^ (b : ℕ)) ^ (k : ℕ)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [S, v, e.symm_apply_apply, one_pow, mul_one, frob_one, hη_norm,
      frob_mul, frob_pow, mul_pow]
    rw [← pow_mul, ← pow_mul, mul_comm (k : ℕ) (a : ℕ), mul_comm (k : ℕ) (b : ℕ),
      pow_mul, pow_mul]
    ring
  rw [hreindex]
  have ha_lt : (a : ℕ) < m := a.isLt
  have hb_lt : (b : ℕ) < m := b.isLt
  -- Geometric series vanishing helper on the `(q+1)`-st roots of unity
  have hgeom_zero : ∀ {r : Fqq}, r ^ (q + 1) = 1 → r ≠ 1 →
      (∑ k : Fin (q + 1), r ^ (k : ℕ)) = 0 := by
    intro r hr_pow hr_ne1
    rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k) (q + 1)]
    have hgeom_id : ∀ n : ℕ, (∑ k ∈ Finset.range n, r ^ k) * (r - 1) = r ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
          ring
    have hmul : (∑ k ∈ Finset.range (q + 1), r ^ k) * (r - 1) = 0 := by
      rw [hgeom_id (q + 1), hr_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne1)
  rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
  · -- Case `a < b`: `ξ₀^a * (frob ξ₀)^b = (frob ξ₀)^(b - a)`
    let d : ℕ := (b : ℕ) - (a : ℕ)
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < q + 1 := by omega
    have hr_eq : ξ₀ ^ (a : ℕ) * (frob Fq ξ₀) ^ (b : ℕ) = (frob Fq ξ₀) ^ d := by
      have hb_split : (b : ℕ) = (a : ℕ) + d := by omega
      calc ξ₀ ^ (a : ℕ) * (frob Fq ξ₀) ^ (b : ℕ)
          = (ξ₀ * frob Fq ξ₀) ^ (a : ℕ) * (frob Fq ξ₀) ^ d := by
            rw [hb_split, pow_add, mul_pow]; ring
        _ = (frob Fq ξ₀) ^ d := by rw [hξ_norm1, one_pow, one_mul]
    have hr_pow : ((frob Fq ξ₀) ^ d) ^ (q + 1) = 1 := by
      rw [← frob_pow, ← frob_pow, ← pow_mul, mul_comm d (q + 1), pow_mul, hξ_pow, one_pow, frob_one]
    have hr_ne1 : (frob Fq ξ₀) ^ d ≠ 1 := by
      intro h1
      have h0_pow : (ξ₀ ^ d - 1) ^ Fintype.card Fq = 0 := by
        rw [← frob_apply, frob_sub, frob_pow, frob_one, h1, sub_self]
      have hξ1 : ξ₀ ^ d = 1 :=
        sub_eq_zero.mp (pow_eq_zero_iff Fintype.card_ne_zero |>.mp h0_pow)
      have h0 : (⟨d, hd_lt⟩ : Fin (q + 1)) = ⟨0, by omega⟩ := hξ_inj (by simpa using hξ1)
      have hd0 : d = 0 := Fin.mk.inj h0
      omega
    rw [hr_eq, hgeom_zero hr_pow hr_ne1, mul_zero]
  · -- Case `a = b`: `z_t^a * frob(z_t)^a = γ_t^a`, vanishes by Euler–Lagrange on `γ`
    have ht_zero : (∑ t : Fin τ, algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ γ t) *
        (z t) ^ (a : ℕ) * (frob Fq (z t)) ^ (b : ℕ)) = 0 := by
      rw [← heq]
      have hcongr_t : (∑ t : Fin τ, algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ γ t) *
            (z t) ^ (a : ℕ) * (frob Fq (z t)) ^ (a : ℕ)) =
          algebraMap Fq Fqq
            (∑ t : Fin τ, Lagrange.nodalWeight Finset.univ γ t * (γ t) ^ (a : ℕ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hza : (z t) ^ (a : ℕ) * (frob Fq (z t)) ^ (a : ℕ) =
            (z t * frob Fq (z t)) ^ (a : ℕ) := (mul_pow _ _ _).symm
        rw [mul_assoc, hza, hz_norm t, map_mul, map_pow]
      rw [hcongr_t]
      have hdeg_a : (a : ℕ) + 1 < (Finset.univ : Finset (Fin τ)).card := by
        rw [Finset.card_fin]; omega
      rw [euler_lagrange_pow_eq_zero hγ_inj.injOn hdeg_a, map_zero]
    rw [ht_zero, zero_mul]
  · -- Case `b < a`: `ξ₀^a * (frob ξ₀)^b = ξ₀^(a - b)`
    let d : ℕ := (a : ℕ) - (b : ℕ)
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < q + 1 := by omega
    have hr_eq : ξ₀ ^ (a : ℕ) * (frob Fq ξ₀) ^ (b : ℕ) = ξ₀ ^ d := by
      have ha_split : (a : ℕ) = (b : ℕ) + d := by omega
      calc ξ₀ ^ (a : ℕ) * (frob Fq ξ₀) ^ (b : ℕ)
          = (ξ₀ * frob Fq ξ₀) ^ (b : ℕ) * ξ₀ ^ d := by
            rw [ha_split, pow_add, mul_pow]; ring
        _ = ξ₀ ^ d := by rw [hξ_norm1, one_pow, one_mul]
    have hr_pow : (ξ₀ ^ d) ^ (q + 1) = 1 := by
      rw [← pow_mul, mul_comm d (q + 1), pow_mul, hξ_pow, one_pow]
    have hr_ne1 : ξ₀ ^ d ≠ 1 := by
      intro h1
      have h0 : (⟨d, hd_lt⟩ : Fin (q + 1)) = ⟨0, by omega⟩ := hξ_inj (by simpa using h1)
      have hd0 : d = 0 := Fin.mk.inj h0
      omega
    rw [hr_eq, hgeom_zero hr_pow hr_ne1, mul_zero]

/-- **Theorem C(4) — Family M4 (Full Projective Line at Critical Dimension `n₀ = q^2 + 1`,
`m = q`, `v = 1`)**:
On `S = PG_can(1, Fqq)`, `pgrsCode q S 1` is Hermitian self-orthogonal. -/
theorem hso_family_M4
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ : ℕ} {S : Fin n₀ → Fqq × Fqq}
    (hn₀ : n₀ = Fintype.card Fqq + 1)
    (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S) :
    pgrsCode (Fintype.card Fq) S 1 ≤ hermDual Fq (pgrsCode (Fintype.card Fq) S 1) := by
  classical
  apply pgrsCode_self_orthogonal_of_gram_zero
  intro a b
  let q := Fintype.card Fq
  let q2 := Fintype.card Fqq
  have hq2' : q2 = q ^ 2 := hq2
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq2_ge4 : 4 ≤ q2 := by nlinarith
  have himg : Finset.univ.image S = pg1CanFinset Fqq :=
    image_eq_pg1CanFinset_of_card_eq hcan hinj hn₀
  have hex_pt : ∀ P : Fqq × Fqq, IsPG1Can P → ∃ j : Fin n₀, S j = P := by
    intro P hP
    have hmem : P ∈ Finset.univ.image S := by rw [himg]; exact mem_pg1CanFinset_iff.mpr hP
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj⟩
  obtain ⟨j_inf, hj_inf⟩ := hex_pt (1, 0) isPG1Can_infty
  choose idx_aff hidx_aff using fun x : Fqq => hex_pt (x, 1) (isPG1Can_affine x)
  have hidx_inj : Function.Injective idx_aff := fun x y hxy => by
    have hx := hidx_aff x; rw [hxy, hidx_aff y] at hx; exact (Prod.mk.inj hx).1.symm
  have hnot_inf : ∀ x : Fqq, idx_aff x ≠ j_inf := fun x hEq => by
    have hx := hidx_aff x; rw [hEq, hj_inf] at hx; exact one_ne_zero (Prod.mk.inj hx).2.symm
  have hj_not_img : j_inf ∉ Finset.univ.image idx_aff := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨x, hx⟩; exact hnot_inf x hx
  have huniv_part : (Finset.univ : Finset (Fin n₀)) =
      insert j_inf (Finset.univ.image idx_aff) := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hj_not_img,
      Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, hn₀]
  change ∑ j ∈ (Finset.univ : Finset (Fin n₀)),
      ((1 : Fin n₀ → Fqq) j * frob Fq ((1 : Fin n₀ → Fqq) j)) *
        ((S j).1 ^ (a : ℕ) * (S j).2 ^ (a.rev : ℕ)) *
        (frob Fq (S j).1 ^ (b : ℕ) * frob Fq (S j).2 ^ (b.rev : ℕ)) = 0
  rw [huniv_part, Finset.sum_insert hj_not_img,
    Finset.sum_image (fun x _ y _ hxy => hidx_inj hxy)]
  have h_inf_term : ((1 : Fin n₀ → Fqq) j_inf * frob Fq ((1 : Fin n₀ → Fqq) j_inf)) *
      ((S j_inf).1 ^ (a : ℕ) * (S j_inf).2 ^ (a.rev : ℕ)) *
      (frob Fq (S j_inf).1 ^ (b : ℕ) * frob Fq (S j_inf).2 ^ (b.rev : ℕ)) =
      (0 : Fqq) ^ ((a.rev : ℕ) + (b.rev : ℕ)) := by
    rw [hj_inf]
    simp [pow_add]
  have h_aff_sum : (∑ x : Fqq,
      ((1 : Fin n₀ → Fqq) (idx_aff x) * frob Fq ((1 : Fin n₀ → Fqq) (idx_aff x))) *
        ((S (idx_aff x)).1 ^ (a : ℕ) * (S (idx_aff x)).2 ^ (a.rev : ℕ)) *
        (frob Fq (S (idx_aff x)).1 ^ (b : ℕ) * frob Fq (S (idx_aff x)).2 ^ (b.rev : ℕ))) =
      ∑ x : Fqq, x ^ ((a : ℕ) + q * (b : ℕ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hidx_aff x]
    simp only [Pi.one_apply, one_mul, one_pow, mul_one, frob_apply, ← pow_mul, ← pow_add]
    rfl
  rw [h_inf_term, h_aff_sum]
  let q1 : ℕ := q - 1
  have hq_eq : q = q1 + 1 := by omega
  have hq2_q1 : q2 = (q1 + 1) ^ 2 := by rw [hq2', hq_eq]
  have ha_le : (a : ℕ) ≤ q1 := by have := a.isLt; omega
  have hb_le : (b : ℕ) ≤ q1 := by have := b.isLt; omega
  have htop_ident : q1 + (q1 + 1) * q1 + 1 = q2 := by
    rw [hq2_q1]
    ring
  by_cases htop : (a : ℕ) = q1 ∧ (b : ℕ) = q1
  · rcases htop with ⟨ha_top, hb_top⟩
    have hrev0 : (a.rev : ℕ) + (b.rev : ℕ) = 0 := by
      rw [Fin.val_rev, Fin.val_rev, ha_top, hb_top]
      omega
    have hexp_top : (a : ℕ) + q * (b : ℕ) = Fintype.card Fqq - 1 := by
      change (a : ℕ) + q * (b : ℕ) = q2 - 1
      rw [ha_top, hb_top, hq_eq]
      omega
    rw [hrev0, pow_zero, hexp_top,
      sum_pow_lt_two_mul_card_sub_one (by change q2 - 1 < 2 * (q2 - 1); omega)]
    simp only [↓reduceIte, add_neg_cancel]
  · have hrev_pos : (a.rev : ℕ) + (b.rev : ℕ) ≠ 0 := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    have hexp_lt : (a : ℕ) + q * (b : ℕ) < Fintype.card Fqq - 1 := by
      change (a : ℕ) + q * (b : ℕ) < q2 - 1
      have hstrict : ((a : ℕ) + (q1 + 1) * (b : ℕ)) + 1 < q2 := by
        rw [hq2_q1]
        by_cases ha_eq : (a : ℕ) = q1
        · have hb_lt1 : (b : ℕ) + 1 ≤ q1 := by omega
          nlinarith
        · have ha_lt1 : (a : ℕ) + 1 ≤ q1 := by omega
          nlinarith
      rw [hq_eq]
      omega
    rw [zero_pow hrev_pos, FiniteField.sum_pow_lt_card_sub_one Fqq _ hexp_lt, add_zero]

end TheoremC

end FrobPgrsQecc

end
