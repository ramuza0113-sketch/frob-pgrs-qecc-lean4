import FrobPgrsQecc

/-!
# Automated Kernel Axiom Verification Script

Run via:
```bash
lake env lean scripts/verify_axioms.lean
```
Every declaration below must depend solely on Lean's three standard foundational axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom `axiom`s.
-/

-- Nodes L1–L3 (`FrobPgrsQecc.FieldLemmas`)
#print axioms FrobPgrsQecc.frob_frob
#print axioms FrobPgrsQecc.frob_eq_self_iff
#print axioms FrobPgrsQecc.exists_norm_eq_of_ne_zero
#print axioms FrobPgrsQecc.exists_trace_eq_one
#print axioms FrobPgrsQecc.euler_lagrange_coeff
#print axioms FrobPgrsQecc.proj_cauchy_lagrange_eq_zero

-- Nodes L4–L6 & Theorem A (`FrobPgrsQecc.AntiUnitaryNSC`)
#print axioms FrobPgrsQecc.isNSC_scaledVandermonde
#print axioms FrobPgrsQecc.IsNSC.mul_left_of_isLowerUnitriangular
#print axioms FrobPgrsQecc.hankel_gram_unitriangular_and_symm
#print axioms FrobPgrsQecc.subdiag_step_correct
#print axioms FrobPgrsQecc.explicitAntiUnitaryNSC_spec
#print axioms FrobPgrsQecc.exists_antiUnitary_nsc

-- Nodes L7–L8 (`FrobPgrsQecc.MatrixProductQECC`)
#print axioms FrobPgrsQecc.finrank_matrixProductCode
#print axioms FrobPgrsQecc.matrixProductCode_self_orthogonal
#print axioms FrobPgrsQecc.mem_hermDual_matrixProductCode_iff
#print axioms FrobPgrsQecc.matrixProductCode_dual_dist_bound
#print axioms FrobPgrsQecc.hermitianToPureStabilizer

-- Nodes L9–L10, Theorem B, & Theorem C (`FrobPgrsQecc.FrobeniusPGRS`)
#print axioms FrobPgrsQecc.finrank_pgrsCode
#print axioms FrobPgrsQecc.pgrsCode_hermDual_dist
#print axioms FrobPgrsQecc.exists_rootFree_homog_iff
#print axioms FrobPgrsQecc.exists_frob_pgrs_orth_iff
#print axioms FrobPgrsQecc.exists_frob_pgrs_orth_scaling
#print axioms FrobPgrsQecc.hso_family_M1
#print axioms FrobPgrsQecc.hso_family_M2
#print axioms FrobPgrsQecc.hso_family_M3
#print axioms FrobPgrsQecc.hso_family_M4

-- Master Theorem D & Corollary (`FrobPgrsQecc.MainTheorem`)
#print axioms FrobPgrsQecc.MiddleHSOFamily.exists_hso_scaling
#print axioms FrobPgrsQecc.master_multiBlock_frobenius_pgrs_qecc
#print axioms FrobPgrsQecc.even_block_harmonic_qecc
#print axioms FrobPgrsQecc.primePower_multiBlock_frobenius_pgrs_qecc
