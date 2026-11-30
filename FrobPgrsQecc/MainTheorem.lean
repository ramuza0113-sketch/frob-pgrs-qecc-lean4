module

public import FrobPgrsQecc.AntiUnitaryNSC
public import FrobPgrsQecc.MatrixProductQECC
public import FrobPgrsQecc.FrobeniusPGRS

/-!
# Master Synthesis: Multi-Block Frobenius-Twisted PGRS Pure Quantum Codes (Theorem D & Corollary)

This module formalizes Section 6 of the Phase 2 Proof Blueprint, uniting the decoupled Upper Layer
(`AntiUnitaryNSC` + `MatrixProductQECC`) with the Lower Layer (`FrobeniusPGRS`) across arbitrary
prime powers `q = p^e ≥ 2`:

* **`MiddleHSOFamily`**: Unified algebraic witness packaging the four closed-form Hermitian
  self-orthogonal middle-block PGRS families (**M1**–**M4**) from Theorem C.
* **Theorem D (`master_multiBlock_frobenius_pgrs_qecc`)**: Explicit `s`-block pure `q`-ary
  symplectic stabilizer code family
  `[[s n₀, s n₀ - 2 ∑_{u=0}^{s-1} m_u, ≥ min_{0 ≤ u < s} (s - u)(m_u + 1)]]_q`
  for all prime powers `q ≥ 2` and all `2 ≤ s ≤ q`.
* **Corollary 6.2 (`even_block_harmonic_qecc`)**: Unconditional `2r`-block harmonic-redundancy
  subfamily `[[2r n₀, 2r n₀ - 2 ∑_{u=0}^{2r-1} (⌈d/(2r - u)⌉ - 1), ≥ d]]_q`.
* **Concrete Prime-Power Instantiation (`primePower_multiBlock_frobenius_pgrs_qecc`)**:
  Instantiation over `BaseGF p e = 𝔽_{p^e}` and `QuadGF p e = 𝔽_{p^{2e}}` for every prime `p`
  and integer `e ≥ 1`.
-/

@[expose] public section

namespace FrobPgrsQecc

open Matrix Finset

/-! ## Section 1: Ceiling-Division Arithmetic Helper -/

/-- Ceiling division `⌈a / b⌉ = (a + b - 1) / b` on natural numbers. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

theorem ceilDiv_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ ceilDiv a b := by
  rw [ceilDiv, Nat.le_div_iff_mul_le hb]
  omega

theorem mul_ceilDiv_ge {a b : ℕ} (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  dsimp only [ceilDiv]
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

theorem ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  simp [ceilDiv]

theorem ceilDiv_le_half_succ {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b) :
    ceilDiv d b ≤ (d + 1) / 2 := by
  let k : ℕ := (d + 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hd_le_2k : d ≤ 2 * k := by omega
  have h2k_le_bk : 2 * k ≤ b * k := Nat.mul_le_mul_right k hb
  have hlt_plus : d + b < (k + 1) * b + 1 := by nlinarith
  have hlt_mul : d + b - 1 < (k + 1) * b := by omega
  have hdiv_lt : (d + b - 1) / b < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_mul
  change (d + b - 1) / b ≤ k
  omega

/-! ## Section 2: Unified Middle-Block HSO Witness Packaging Theorem C (Families M1–M4) -/

/-- Explicit witness that `(S, m_mid)` belongs to one of the four closed-form Hermitian
self-orthogonal PGRS families (**M1**–**M4**) of Theorem C. -/
inductive MiddleHSOFamily (Fq : Type*) [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq] :
    {n₀ : ℕ} → (Fin n₀ → Fqq × Fqq) → ℕ → Prop
  | M1 {n₀ m : ℕ} {S : Fin n₀ → Fqq × Fqq}
      (hn₀ : n₀ = Fintype.card Fqq)
      (hcan : ∀ j, IsPG1Can (S j))
      (hinj : Function.Injective S)
      (hno_inf : ∀ j, S j ≠ (1, 0))
      (hm : m ≤ Fintype.card Fq - 1) :
      MiddleHSOFamily Fq S m
  | M2 {τ m : ℕ} (hτ : 2 ≤ τ)
      {θ : Fqq} (hθ : θ ∉ Set.range (algebraMap Fq Fqq))
      {β : Fin τ → Fq} (hβ : Function.Injective β)
      {η : Fin τ → Fqq} (hη_ne : ∀ t, η t ≠ 0)
      (hη_norm : ∀ t : Fin τ,
        η t * frob Fq (η t) = algebraMap Fq Fqq (Lagrange.nodalWeight Finset.univ β t))
      (hm_q : m ≤ Fintype.card Fq - 1)
      (hm_2 : 2 * m ≤ Fintype.card Fq + τ - 1) :
      MiddleHSOFamily Fq
        (fun j : Fin (τ * Fintype.card Fq) =>
          let p := (finProdFinEquiv (m := τ) (n := Fintype.card Fq)).symm j
          (algebraMap Fq Fqq ((Fintype.equivFin Fq).symm p.2) + algebraMap Fq Fqq (β p.1) * θ, 1))
        m
  | M3 {τ m : ℕ} (hτ_lo : 2 ≤ τ) (hτ_hi : τ ≤ Fintype.card Fq - 1)
      {ξ₀ : Fqq} (hξ_ne : ξ₀ ≠ 0)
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
      MiddleHSOFamily Fq
        (fun j : Fin (τ * (Fintype.card Fq + 1)) =>
          let p := (finProdFinEquiv (m := τ) (n := Fintype.card Fq + 1)).symm j
          (z p.1 * ξ₀ ^ (p.2 : ℕ), 1))
        m
  | M4 {n₀ : ℕ} {S : Fin n₀ → Fqq × Fqq}
      (hn₀ : n₀ = Fintype.card Fqq + 1)
      (hcan : ∀ j, IsPG1Can (S j))
      (hinj : Function.Injective S) :
      MiddleHSOFamily Fq S (Fintype.card Fq)

/-- Every `MiddleHSOFamily` (**M1**–**M4**) satisfies `2 * m_mid ≤ n₀` and yields a nowhere-zero
scaling vector `v_mid` with `PGRS_{m_mid}(S, v_mid)` Hermitian self-orthogonal. -/
theorem MiddleHSOFamily.exists_hso_scaling
    {Fq : Type*} [Field Fq] [Fintype Fq]
    {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq]
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {n₀ m_mid : ℕ} {S : Fin n₀ → Fqq × Fqq}
    (hfam : MiddleHSOFamily Fq S m_mid) :
    2 * m_mid ≤ n₀ ∧
      ∃ v_mid : Fin n₀ → Fqq, (∀ j, v_mid j ≠ 0) ∧
        pgrsCode m_mid S v_mid ≤ hermDual Fq (pgrsCode m_mid S v_mid) := by
  have hq_gt : 1 < Fintype.card Fq := Fintype.one_lt_card
  cases hfam with
  | M1 hn₀ hcan hinj hno_inf hm =>
      have hm1 : m_mid + 1 ≤ Fintype.card Fq := by omega
      refine ⟨by rw [hn₀, hq2]; nlinarith, 1, fun _ => one_ne_zero, ?_⟩
      exact hso_family_M1 hq2 hn₀ hcan hinj hno_inf hm
  | @M2 τ _ hτ θ hθ β hβ η hη_ne hη_norm hm_q hm_2 =>
      have hle : 2 * m_mid ≤ τ * Fintype.card Fq := by
        have hτq : 2 * Fintype.card Fq ≤ τ * Fintype.card Fq := Nat.mul_le_mul_right _ hτ
        have hτ_le_q : τ ≤ Fintype.card Fq := by
          have := Fintype.card_le_of_injective β hβ
          simpa using this
        omega
      obtain ⟨-, -, hv_ne, hhso⟩ :=
        hso_family_M2 hq2 hτ hθ hβ hη_ne hη_norm hm_q hm_2
      exact ⟨hle, _, hv_ne, hhso⟩
  | @M3 τ _ hτ_lo hτ_hi ξ₀ hξ_ne hξ_pow hξ_inj γ hγ_inj z η hz_ne hz_norm hη_ne hη_norm hm =>
      have hm1 : m_mid + 1 ≤ τ := by omega
      have hle : 2 * m_mid ≤ τ * (Fintype.card Fq + 1) := by nlinarith
      obtain ⟨-, -, hv_ne, hhso⟩ :=
        hso_family_M3 hτ_lo hτ_hi hξ_ne hξ_pow hξ_inj hγ_inj hz_ne hz_norm hη_ne hη_norm hm
      exact ⟨hle, _, hv_ne, hhso⟩
  | M4 hn₀ hcan hinj =>
      refine ⟨by rw [hn₀, hq2]; nlinarith, 1, fun _ => one_ne_zero, ?_⟩
      exact hso_family_M4 hq2 hn₀ hcan hinj

/-! ## Section 3: Master Theorem D — Multi-Block Frobenius-Twisted PGRS Pure Quantum Codes -/

section MasterTheoremD

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
variable {Fqq : Type*} [Field Fqq] [Fintype Fqq] [Algebra Fq Fqq] [DecidableEq Fqq]

/-- **Master Theorem D (Blueprint Theorem 6.1)**:
For every quadratic finite-field extension `Fqq / Fq` (`#Fqq = (#Fq)^2`), every block count
`2 ≤ s ≤ #Fq`, every locus size `2 ≤ n₀` of pairwise distinct canonical points
`S : Fin n₀ → PG_can(1, Fqq)`, and every dimension tuple `m : Fin s → ℕ` satisfying:
1. For each outer pair `u < u.rev`: `m u + m u.rev ≤ n₀` and
   `(n₀, m u + m u.rev) ≠ (#Fqq + 1, #Fqq)`,
2. If `s` is odd (`u.rev = u` at the middle block): `2 * m u ≤ n₀` and `(S, m u)` admits a
   nowhere-zero HSO PGRS scaling vector (e.g. any `MiddleHSOFamily` **M1**–**M4**),

there is an explicit `s`-block Frobenius-twisted PGRS matrix-product code yielding a **pure
`[[s n₀, s n₀ - 2 ∑_u m_u, ≥ D]]_q` symplectic quantum stabilizer code** for every `D` bounded
above by `min_{0 ≤ u < s} (s - u)(m_u + 1)`. -/
noncomputable def master_multiBlock_frobenius_pgrs_qecc
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {s n₀ : ℕ} (hs2 : 2 ≤ s) (hsq : s ≤ Fintype.card Fq) (hn₀ : 2 ≤ n₀)
    {S : Fin n₀ → Fqq × Fqq} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (m : Fin s → ℕ)
    (hpair_le : ∀ u : Fin s, u < u.rev → m u + m u.rev ≤ n₀)
    (hpair_exc : ∀ u : Fin s, u < u.rev →
      ¬(n₀ = Fintype.card Fqq + 1 ∧ m u + m u.rev = Fintype.card Fqq))
    (hmid : ∀ u : Fin s, u.rev = u →
      2 * m u ≤ n₀ ∧
        ∃ v_mid : Fin n₀ → Fqq, (∀ j, v_mid j ≠ 0) ∧
          pgrsCode (m u) S v_mid ≤ hermDual Fq (pgrsCode (m u) S v_mid))
    {D : ℕ} (hD : ∀ u : Fin s, D ≤ (s - (u : ℕ)) * (m u + 1)) :
    PureSymplecticStabilizerCode Fq (Fin n₀ × Fin s)
      (s * n₀) (s * n₀ - 2 * ∑ u : Fin s, m u) D := by
  -- 1. Extract outer-pair Frobenius-twisted scaling vectors from Theorem B(3)
  have hex_outer : ∀ u : Fin s, u < u.rev →
      ∃ u_sc : Fin n₀ → Fqq, (∀ j, u_sc j ≠ 0) ∧
        pgrsCode (m u) S 1 ≤ hermDual Fq (pgrsCode (m u.rev) (frobLocus Fq S) u_sc) ∧
        pgrsCode (m u.rev) (frobLocus Fq S) u_sc ≤ hermDual Fq (pgrsCode (m u) S 1) := by
    intro u hu
    have hsum_comm : m u.rev + m u ≤ n₀ := by
      have := hpair_le u hu; omega
    have hexc_comm : ¬(n₀ = Fintype.card Fqq + 1 ∧ m u.rev + m u = Fintype.card Fqq) := by
      intro hbad
      exact hpair_exc u hu ⟨hbad.1, by omega⟩
    exact exists_frob_pgrs_orth_scaling hq2 hn₀ hcan hinj hsum_comm hexc_comm
  -- 2. Assemble the `s` component PGRS codes `C : Fin s → Submodule Fqq (Fin n₀ → Fqq)`
  let u_outer : Fin s → (Fin n₀ → Fqq) := fun u =>
    if h : u < u.rev then (hex_outer u h).choose else 1
  let v_mid_fn : Fin s → (Fin n₀ → Fqq) := fun u =>
    if h : u.rev = u then (hmid u h).2.choose else 1
  have hu_outer_spec : ∀ u : Fin s, (hu : u < u.rev) →
      (∀ j, u_outer u j ≠ 0) ∧
        pgrsCode (m u) S 1 ≤ hermDual Fq (pgrsCode (m u.rev) (frobLocus Fq S) (u_outer u)) ∧
        pgrsCode (m u.rev) (frobLocus Fq S) (u_outer u) ≤ hermDual Fq (pgrsCode (m u) S 1) := by
    intro u hu
    have heq_u : u_outer u = (hex_outer u hu).choose := by
      simp only [u_outer, hu, ↓reduceDIte]
    rw [heq_u]
    exact (hex_outer u hu).choose_spec
  have hv_mid_spec : ∀ u : Fin s, (hu : u.rev = u) →
      (∀ j, v_mid_fn u j ≠ 0) ∧
        pgrsCode (m u) S (v_mid_fn u) ≤ hermDual Fq (pgrsCode (m u) S (v_mid_fn u)) := by
    intro u hu
    have heq_v : v_mid_fn u = (hmid u hu).2.choose := by
      simp only [v_mid_fn, hu, ↓reduceDIte]
    rw [heq_v]
    exact (hmid u hu).2.choose_spec
  let C : Fin s → Submodule Fqq (Fin n₀ → Fqq) := fun u =>
    if u < u.rev then
      pgrsCode (m u) S 1
    else if u.rev = u then
      pgrsCode (m u) S (v_mid_fn u)
    else
      pgrsCode (m u) (frobLocus Fq S) (u_outer u.rev)
  -- 3. Verify `m u + m u.rev ≤ n₀` uniformly across all `u : Fin s`
  have hpair_all : ∀ u : Fin s, m u + m u.rev ≤ n₀ := by
    intro u
    rcases lt_trichotomy u u.rev with hlt | heq | hgt
    · exact hpair_le u hlt
    · have hm2 := (hmid u heq.symm).1
      rw [← heq]
      omega
    · have hlt_rev : u.rev < u.rev.rev := by rwa [Fin.rev_rev]
      have h := hpair_le u.rev hlt_rev
      rw [Fin.rev_rev] at h
      omega
  have hm_le_n₀ : ∀ u : Fin s, m u ≤ n₀ := fun u => by
    have := hpair_all u; omega
  -- 4. Verify component finrank, dual distance, and pairwise Hermitian orthogonality
  have hC_finrank : ∀ u : Fin s, Module.finrank Fqq (C u) = m u := by
    intro u
    rcases lt_trichotomy u u.rev with hlt | heq | hgt
    · have hCu : C u = pgrsCode (m u) S 1 := by simp only [C, hlt, ↓reduceIte]
      rw [hCu]
      exact finrank_pgrsCode (hm_le_n₀ u) hcan hinj (fun _ => one_ne_zero)
    · have heq' : u.rev = u := heq.symm
      have hCu : C u = pgrsCode (m u) S (v_mid_fn u) := by
        simp only [C, heq', lt_irrefl u, ↓reduceIte]
      rw [hCu]
      exact finrank_pgrsCode (hm_le_n₀ u) hcan hinj (hv_mid_spec u heq').1
    · have hlt_rev : u.rev < u.rev.rev := by rwa [Fin.rev_rev]
      have hnot_lt : ¬(u < u.rev) := not_lt.mpr hgt.le
      have hnot_eq : ¬(u.rev = u) := hgt.ne
      have hCu : C u = pgrsCode (m u) (frobLocus Fq S) (u_outer u.rev) := by
        simp only [C, hnot_lt, hnot_eq, ↓reduceIte]
      rw [hCu]
      exact finrank_pgrsCode (hm_le_n₀ u) (frobLocus_isPG1Can hcan)
        (frobLocus_injective hq2 hinj) (hu_outer_spec u.rev hlt_rev).1
  have hC_dual_dist : ∀ (u : Fin s) (w : Fin n₀ → Fqq),
      w ∈ hermDual Fq (C u) → w ≠ 0 → m u + 1 ≤ hammingWt w := by
    intro u w hw_mem hw_ne
    rcases lt_trichotomy u u.rev with hlt | heq | hgt
    · have hCu : C u = pgrsCode (m u) S 1 := by simp only [C, hlt, ↓reduceIte]
      rw [hCu] at hw_mem
      exact pgrsCode_hermDual_dist (hm_le_n₀ u) hcan hinj (fun _ => one_ne_zero) hw_mem hw_ne
    · have heq' : u.rev = u := heq.symm
      have hCu : C u = pgrsCode (m u) S (v_mid_fn u) := by
        simp only [C, heq', lt_irrefl u, ↓reduceIte]
      rw [hCu] at hw_mem
      exact pgrsCode_hermDual_dist (hm_le_n₀ u) hcan hinj (hv_mid_spec u heq').1 hw_mem hw_ne
    · have hlt_rev : u.rev < u.rev.rev := by rwa [Fin.rev_rev]
      have hnot_lt : ¬(u < u.rev) := not_lt.mpr hgt.le
      have hnot_eq : ¬(u.rev = u) := hgt.ne
      have hCu : C u = pgrsCode (m u) (frobLocus Fq S) (u_outer u.rev) := by
        simp only [C, hnot_lt, hnot_eq, ↓reduceIte]
      rw [hCu] at hw_mem
      exact pgrsCode_hermDual_dist (hm_le_n₀ u) (frobLocus_isPG1Can hcan)
        (frobLocus_injective hq2 hinj) (hu_outer_spec u.rev hlt_rev).1 hw_mem hw_ne
  have hC_orth : ∀ u : Fin s, C u ≤ hermDual Fq (C u.rev) := by
    intro u
    rcases lt_trichotomy u u.rev with hlt | heq | hgt
    · -- `u < u.rev`: `C u = PGRS(S, 1)` and `C u.rev = PGRS(S^(q), u_outer u)`
      have hCu : C u = pgrsCode (m u) S 1 := by simp only [C, hlt, ↓reduceIte]
      have hCurev : C u.rev = pgrsCode (m u.rev) (frobLocus Fq S) (u_outer u) := by
        simp only [C, Fin.rev_rev, not_lt.mpr hlt.le, hlt.ne, ↓reduceIte]
      rw [hCu, hCurev]
      exact (hu_outer_spec u hlt).2.1
    · -- `u = u.rev`: middle block
      have heq' : u.rev = u := heq.symm
      have hCu : C u = pgrsCode (m u) S (v_mid_fn u) := by
        simp only [C, heq', lt_irrefl u, ↓reduceIte]
      rw [heq', hCu]
      exact (hv_mid_spec u heq').2
    · -- `u.rev < u`: `C u = PGRS(S^(q), u_outer u.rev)` and `C u.rev = PGRS(S, 1)`
      have hlt_rev : u.rev < u.rev.rev := by rwa [Fin.rev_rev]
      have hnot_lt : ¬(u < u.rev) := not_lt.mpr hgt.le
      have hnot_eq : ¬(u.rev = u) := hgt.ne
      have hCu : C u = pgrsCode (m u) (frobLocus Fq S) (u_outer u.rev) := by
        simp only [C, hnot_lt, hnot_eq, ↓reduceIte]
      have hCurev : C u.rev = pgrsCode (m u.rev) S 1 := by
        simp only [C, hlt_rev, ↓reduceIte]
      rw [hCu, hCurev]
      have hspec := (hu_outer_spec u.rev hlt_rev).2.2
      simpa [Fin.rev_rev] using hspec
  -- 5. Obtain explicit `s × s` Anti-Unitary NSC matrix `A` from Theorem A
  have hexA := exists_antiUnitary_nsc (Fq := Fq) (Fqq := Fqq) hq2 hs2 hsq
  let A := hexA.choose
  have hA_nsc : IsNSC A := hexA.choose_spec.1
  have hA_anti : A * hermAdj Fq A = flipMat Fqq s := hexA.choose_spec.2.1
  have hA_left : hermAdj Fq A * flipMat Fqq s * A = 1 := hexA.choose_spec.2.2
  have hA_right : A * (hermAdj Fq A * flipMat Fqq s) = 1 :=
    mul_eq_one_comm.mpr (by simpa only [Matrix.mul_assoc] using hA_left)
  -- 6. Apply Upper-Layer Matrix-Product Duality & Stabilizer Reduction (Nodes L7 & L8)
  let C_mp := matrixProductCode C A
  have hmp_finrank : Module.finrank Fqq C_mp = ∑ u : Fin s, m u := by
    rw [finrank_matrixProductCode C hA_right]
    exact Finset.sum_congr rfl fun u _ => hC_finrank u
  have hmp_hso : C_mp ≤ hermDual Fq C_mp :=
    matrixProductCode_self_orthogonal hA_anti hC_orth
  have hmp_dist : ∀ Z ∈ hermDual Fq C_mp, Z ≠ 0 → D ≤ hammingWt Z := fun Z hZ hZ_ne =>
    matrixProductCode_dual_dist_bound hq2 hA_nsc hA_left hC_dual_dist hD hZ hZ_ne
  have h2sum_le : 2 * ∑ u : Fin s, m u ≤ s * n₀ := by
    have hrev_sum : (∑ u : Fin s, m u.rev) = ∑ u : Fin s, m u :=
      Equiv.sum_comp (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_rev)) m
    calc 2 * ∑ u : Fin s, m u
        = (∑ u : Fin s, m u) + (∑ u : Fin s, m u.rev) := by rw [hrev_sum, two_mul]
      _ = ∑ u : Fin s, (m u + m u.rev) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _u : Fin s, n₀ := Finset.sum_le_sum fun u _ => hpair_all u
      _ = s * n₀ := by simp
  have hcard_prod : Fintype.card (Fin n₀ × Fin s) = s * n₀ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact hermitianToPureStabilizer hq2 hcard_prod C_mp hmp_finrank h2sum_le hmp_hso hmp_dist

/-- **Corollary 6.2 (Harmonic-Redundancy Unconditional Even-Block Subfamily)**:
For every `1 ≤ r` with `2r ≤ #Fq`, every `2 ≤ n₀`, and every target distance `d ≥ 2` satisfying
`⌈d / (2r)⌉ + d - 2 ≤ n₀` (and avoiding the single `(q^2 + 1, q^2)` geometric exception),
Theorem D yields an explicit pure stabilizer code with parameters
`[[2r n₀, 2r n₀ - 2 ∑_{u=0}^{2r-1} (⌈d / (2r - u)⌉ - 1), ≥ d]]_q`. -/
noncomputable def even_block_harmonic_qecc
    (hq2 : Fintype.card Fqq = Fintype.card Fq ^ 2)
    {r n₀ d : ℕ} (hr_pos : 1 ≤ r) (h2r_q : 2 * r ≤ Fintype.card Fq)
    (hn₀ : 2 ≤ n₀) (hd : 2 ≤ d)
    {S : Fin n₀ → Fqq × Fqq} (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (h_budget : ceilDiv d (2 * r) + d - 2 ≤ n₀)
    (h_not_exc : ∀ u : Fin (2 * r), u < u.rev →
      ¬(n₀ = Fintype.card Fqq + 1 ∧
        (ceilDiv d (2 * r - (u : ℕ)) - 1) + (ceilDiv d (2 * r - (u.rev : ℕ)) - 1) =
          Fintype.card Fqq)) :
    PureSymplecticStabilizerCode Fq (Fin n₀ × Fin (2 * r))
      ((2 * r) * n₀)
      ((2 * r) * n₀ - 2 * ∑ u : Fin (2 * r), (ceilDiv d (2 * r - (u : ℕ)) - 1))
      d := by
  let s := 2 * r
  let m : Fin s → ℕ := fun u => ceilDiv d (s - (u : ℕ)) - 1
  have hs2 : 2 ≤ s := by omega
  have hno_mid : ∀ u : Fin s, u.rev ≠ u := by
    intro u hEq
    have hval : (u.rev : ℕ) = (u : ℕ) := congr_arg Fin.val hEq
    rw [Fin.val_rev] at hval
    have hu_lt : (u : ℕ) < 2 * r := u.isLt
    omega
  refine master_multiBlock_frobenius_pgrs_qecc hq2 hs2 h2r_q hn₀ hcan hinj m ?_ h_not_exc
    (fun u hu => (hno_mid u hu).elim) ?_
  · intro u hu
    have hu_lt_rev : (u : ℕ) < (u.rev : ℕ) := hu
    rw [Fin.val_rev] at hu_lt_rev
    rcases eq_or_ne (u : ℕ) 0 with hu0 | hu_pos
    · have h1 : s - (u : ℕ) = 2 * r := by omega
      have h2 : s - (u.rev : ℕ) = 1 := by rw [Fin.val_rev]; omega
      dsimp only [m]
      rw [h1, h2, ceilDiv_one]
      have hc_pos : 1 ≤ ceilDiv d (2 * r) := ceilDiv_pos (by omega) (by omega)
      omega
    · have hb1 : 2 ≤ s - (u : ℕ) := by omega
      have hb2 : 2 ≤ s - (u.rev : ℕ) := by rw [Fin.val_rev]; omega
      have hle1 : ceilDiv d (s - (u : ℕ)) ≤ (d + 1) / 2 := ceilDiv_le_half_succ hd hb1
      have hle2 : ceilDiv d (s - (u.rev : ℕ)) ≤ (d + 1) / 2 := ceilDiv_le_half_succ hd hb2
      have hc1_pos : 1 ≤ ceilDiv d (s - (u : ℕ)) := ceilDiv_pos (by omega) (by omega)
      have hc2_pos : 1 ≤ ceilDiv d (s - (u.rev : ℕ)) := ceilDiv_pos (by omega) (by omega)
      have hc2r_pos : 1 ≤ ceilDiv d (2 * r) := ceilDiv_pos (by omega) (by omega)
      dsimp only [m]
      omega
  · intro u
    have hb_pos : 1 ≤ s - (u : ℕ) := by have := u.isLt; omega
    have hc_pos : 1 ≤ ceilDiv d (s - (u : ℕ)) := ceilDiv_pos (by omega) hb_pos
    have hsucc : m u + 1 = ceilDiv d (s - (u : ℕ)) := by dsimp only [m]; omega
    rw [hsucc]
    exact mul_ceilDiv_ge hb_pos

end MasterTheoremD

/-! ## Section 4: Concrete Prime-Power Instantiation over `𝔽_{p^e}` (`p` Prime, `e ≥ 1`) -/

/-- Concrete prime-power instantiation of **Master Theorem D** over `BaseGF p e = 𝔽_{p^e}` and
`QuadGF p e = 𝔽_{p^{2e}}` for arbitrary prime `p` and exponent `e ≥ 1`. -/
noncomputable def primePower_multiBlock_frobenius_pgrs_qecc
    (p e : ℕ) [Fact p.Prime] [NeZero e]
    {s n₀ : ℕ} (hs2 : 2 ≤ s) (hsq : s ≤ p ^ e) (hn₀ : 2 ≤ n₀)
    {S : Fin n₀ → QuadGF p e × QuadGF p e}
    (hcan : ∀ j, IsPG1Can (S j)) (hinj : Function.Injective S)
    (m : Fin s → ℕ)
    (hpair_le : ∀ u : Fin s, u < u.rev → m u + m u.rev ≤ n₀)
    (hpair_exc : ∀ u : Fin s, u < u.rev →
      ¬(n₀ = (p ^ e) ^ 2 + 1 ∧ m u + m u.rev = (p ^ e) ^ 2))
    (hmid : ∀ u : Fin s, u.rev = u →
      2 * m u ≤ n₀ ∧
        ∃ v_mid : Fin n₀ → QuadGF p e, (∀ j, v_mid j ≠ 0) ∧
          pgrsCode (m u) S v_mid ≤ hermDual (BaseGF p e) (pgrsCode (m u) S v_mid))
    {D : ℕ} (hD : ∀ u : Fin s, D ≤ (s - (u : ℕ)) * (m u + 1)) :
    letI := Classical.decEq (BaseGF p e)
    PureSymplecticStabilizerCode (BaseGF p e) (Fin n₀ × Fin s)
      (s * n₀) (s * n₀ - 2 * ∑ u : Fin s, m u) D := by
  classical
  have hcard_q : Fintype.card (BaseGF p e) = p ^ e := card_baseGF p e
  have hq2 : Fintype.card (QuadGF p e) = Fintype.card (BaseGF p e) ^ 2 := card_quadGF_eq_sq p e
  have hsq' : s ≤ Fintype.card (BaseGF p e) := by rwa [hcard_q]
  have hpair_exc' : ∀ u : Fin s, u < u.rev →
      ¬(n₀ = Fintype.card (QuadGF p e) + 1 ∧ m u + m u.rev = Fintype.card (QuadGF p e)) := by
    rw [hq2, hcard_q]
    exact hpair_exc
  exact master_multiBlock_frobenius_pgrs_qecc hq2 hs2 hsq' hn₀ hcan hinj m hpair_le hpair_exc'
    hmid hD

end FrobPgrsQecc

end
