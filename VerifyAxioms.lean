/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Axiom audit module (`VerifyAxioms.lean`): prints exact kernel axiom footprint of
all 23 crown theorems and all 10 adversarial/non-vacuity controls. Every output
must lie strictly within `[propext, Classical.choice, Quot.sound]` (zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

import Solution

-- Pillar 1: Kneser Addition Theorem on All Finite Abelian Groups
#print axioms Frontier85.Solution.crown_p01_kneser_finite_abelian
#print axioms Frontier85.Solution.crown_p01_cauchy_davenport_prime
#print axioms Frontier85.Solution.crown_p01_freiman_three_halves

-- Pillar 2: Karam (Z/4Z)^n Exponential Bound, Exact r_4((Z/4Z)^4) = 128, & Fiber Rigidity
#print axioms Frontier85.Solution.crown_p02_karam_z4_exponential
#print axioms Frontier85.Solution.crown_p02_r4_z4_4_exact_128
#print axioms Frontier85.Solution.crown_p02_r4_z4_4_extremal_rigidity

-- Pillar 3: All-Prime Ellenberg-Gijswijt & Tricolored Sum-Free
#print axioms Frontier85.Solution.crown_p03_tricolored_sumfree_all_prime
#print axioms Frontier85.Solution.crown_p03_ellenberg_gijswijt_all_prime
#print axioms Frontier85.Solution.crown_p03_ellenberg_gijswijt_uniform_exponential
#print axioms Frontier85.Solution.crown_p03_sharp_f3_f5_f7

-- Pillar 4: Croot-Sisask L^(2m) Almost-Periodicity & Kelley-Meka Energy Bridge
#print axioms Frontier85.Solution.crown_p04_croot_sisask_almost_periodicity_L2m
#print axioms Frontier85.Solution.crown_p04_kelley_meka_L2m_energy_bridge

-- Pillar 5: All-Tier Rankin Infinite Horizon & Tier-8/Tier-9 (k = 3..512)
#print axioms Frontier85.Solution.crown_p05_all_tier_infinite_horizon_rankin
#print axioms Frontier85.Solution.crown_p05_tier8_and_tier9_384_lengths
#print axioms Frontier85.Solution.crown_p05_halfspace_D64_D128

-- Pillar 6: Exact c_2(Z/8Z) = 26, 3D Witness 42, & Paley-Sarkozy 449..557
#print axioms Frontier85.Solution.crown_p06_exact_c2_z8_eq_26
#print axioms Frontier85.Solution.crown_p06_corners3d_z4_witness_42
#print axioms Frontier85.Solution.crown_p06_paley_sarkozy_449_to_557_exact

-- Pillar 7: Infinite D=4/D=8 Shannon Families, C_69..C_85 Records, & Fermat-Euler
#print axioms Frontier85.Solution.crown_p07_shannon_c4t1_d4_all_t
#print axioms Frontier85.Solution.crown_p07_shannon_c16j13_d8_infinite_family
#print axioms Frontier85.Solution.crown_p07_shannon_d8_records_c69_to_c85
#print axioms Frontier85.Solution.crown_p07_coprime_three_squares_ap_dvd_24
#print axioms Frontier85.Solution.crown_p07_no_four_squares_in_ap_fermat_euler

-- 10 Pure-Kernel Non-Vacuity & Adversarial Negative Controls
#print axioms Frontier85.AdversarialControls.neg01_kneser_stabilizer_needed_in_z4
#print axioms Frontier85.AdversarialControls.neg02_r4_z4_4_no_129
#print axioms Frontier85.AdversarialControls.neg03_z4_4_no_heavy_fiber_at_128
#print axioms Frontier85.AdversarialControls.neg04_eg_f3_n2_capset_and_line_refuted
#print axioms Frontier85.AdversarialControls.neg05_croot_sisask_nonvacuous_z5
#print axioms Frontier85.AdversarialControls.neg06_c2_z8_27_impossible
#print axioms Frontier85.AdversarialControls.neg07_paley_557_12_impossible
#print axioms Frontier85.AdversarialControls.neg08_paley_509_10_impossible
#print axioms Frontier85.AdversarialControls.neg09_three_squares_ap_nonvacuous_1_5_7
#print axioms Frontier85.AdversarialControls.neg10_shannon_c16j13_j1_concrete_c29
