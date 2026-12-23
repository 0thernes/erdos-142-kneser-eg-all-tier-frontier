/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-style solution module (`Solution.lean`) discharging all 23 crown targets
from `Challenge.lean` with exact matching signatures, zero `sorry`, zero `admit`,
zero `native_decide`, zero Mathlib, plus 10 pure-kernel non-vacuity and
adversarial negative-control theorems.
-/

import Frontier85

open Frontier85.QRat
open Frontier85.Kneser
open Frontier85.P02
open Frontier85.P03
open Frontier85.P04
open Frontier85.P05
open Frontier85.P06
open Frontier85.P07

namespace Frontier85.Solution

/-! ### Exact Discharges of All 23 Crown Targets (`Challenge.lean`) -/

theorem crown_p01_kneser_finite_abelian {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool)
    (hA : nonempty A) (hB : nonempty B) :
    card (sumset G A B) + card (stab G (sumset G A B)) ≥
      card (sumset G A (stab G (sumset G A B))) +
      card (sumset G B (stab G (sumset G A B))) :=
  kneser_finite_abelian G A B hA hB

theorem crown_p01_cauchy_davenport_prime (p : Nat) (hp : Frontier85.Kneser.IsPrimeNat p)
    (A B : Fin p → Bool) (hA : nonempty A) (hB : nonempty B) :
    card (sumset (zmodGroup p (by have := hp.1; omega)) A B) ≥ min p (card A + card B - 1) :=
  cauchy_davenport_prime p hp A B hA hB

theorem crown_p01_freiman_three_halves {N : Nat} (G : FinAbGroup N)
    (A : Fin N → Bool) (hA : nonempty A)
    (hdbl : 2 * card (sumset G A A) < 3 * card A) :
    2 * card (stab G (sumset G A A)) > card A ∧
    card (sumset G A A) = card (sumset G A (stab G (sumset G A A))) :=
  freiman_three_halves_finite_abelian G A hA hdbl

theorem crown_p02_karam_z4_exponential (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → Fin (2 ^ n) → Bool) (hA : Proper4APFreeZ4 n A) :
    175 ^ n * cardZ4 A ≤ 3 * 696 ^ n :=
  karam_z4_sharper_exponential n hn A hA

theorem crown_p02_r4_z4_4_exact_128 :
    (∃ A : Fin 16 → Fin 16 → Bool, Proper4APFreeZ4 4 A ∧ cardZ4 (n := 4) A = 128) ∧
    (∀ A : Fin 16 → Fin 16 → Bool, Proper4APFreeZ4 4 A → cardZ4 (n := 4) A ≤ 128) :=
  r4_z4_4_exact_128

theorem crown_p02_r4_z4_4_extremal_rigidity (A : Fin 16 → Fin 16 → Bool)
    (hA : Proper4APFreeZ4 4 A) (hcard : cardZ4 (n := 4) A = 128) :
    ∀ u : Fin 16, card (A u) = 8 :=
  r4_z4_4_extremal_rigidity A hA hcard

theorem crown_p03_tricolored_sumfree_all_prime {p n m a b c : Nat} (hp : IsPrimeP p)
    (x y z : Fin m → Fin (p ^ n))
    (hdiag : ∀ i j k : Fin m,
      (∀ coord : Fin n, (a * unpackBase p (x i).val coord.val + b * unpackBase p (y j).val coord.val +
        c * unpackBase p (z k).val coord.val) % p = 0) ↔ (i = j ∧ j = k)) :
    m ≤ 3 * countDigitSumLe p n ((p - 1) * n / 3) :=
  tricolored_sumfree_all_prime hp x y z hdiag

theorem crown_p03_ellenberg_gijswijt_all_prime {p n a b c : Nat} (hp : IsPrimeP p)
    (hsum0 : (a + b + c) % p = 0) (A : Fin (p ^ n) → Bool) (hA : EqFreeFp p n a b c A) :
    card A ≤ 3 * countDigitSumLe p n ((p - 1) * n / 3) :=
  ellenberg_gijswijt_all_prime hp hsum0 A hA

theorem crown_p03_ellenberg_gijswijt_uniform_exponential {p n a b c : Nat}
    (hp : IsPrimeP p) (hp3 : 3 ≤ p) (hsum0 : (a + b + c) % p = 0)
    (A : Fin (p ^ n) → Bool) (hA : EqFreeFp p n a b c A) :
    78732 ^ n * card A ^ 3 ≤ 27 * 75449 ^ n * p ^ (3 * n) :=
  ellenberg_gijswijt_uniform_exponential hp hp3 hsum0 A hA

theorem crown_p03_sharp_f3_f5_f7 :
    (∀ {n : Nat} (A : Fin (3 ^ n) → Bool), EqFreeFp 3 n 1 1 1 A → 1000 ^ n * card A ≤ 3 * 2756 ^ n) ∧
    (∀ {n : Nat} (A : Fin (5 ^ n) → Bool), EqFreeFp 5 n 1 1 3 A → 1000 ^ n * card A ≤ 3 * 4487 ^ n) ∧
    (∀ {n : Nat} (A : Fin (7 ^ n) → Bool), EqFreeFp 7 n 1 1 5 A → 1000 ^ n * card A ≤ 3 * 6224 ^ n) :=
  ⟨fun A hA => capset_f3_2756 A hA, fun A hA => eg_f5_4487 A hA, fun A hA => eg_f7_6224 A hA⟩

theorem crown_p04_croot_sisask_almost_periodicity_L2m {N : Nat} (G : FinAbGroup N)
    (A S : Fin N → Bool) (hA : 1 ≤ card A) (hS : 1 ≤ card S)
    (f : Fin N → Int) (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ X : Fin N → Bool,
      (∀ s : Fin N, X s = true → S s = true) ∧
      card A ^ k * card S ≤ 2 * card (sumset G A S) ^ k * card X ∧
      ∀ s₁ s₂ : Fin N, X s₁ = true → X s₂ = true →
        Frontier85.P04.intSum (List.finRange N) (fun x =>
          ((k : Int) * convSet G A f (G.sub x (G.sub s₁ s₂)) - (k : Int) * convSet G A f x) ^ (2 * m)) ≤
        ((2 * (4 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) : Nat) : Int) * lpNormPow f m :=
  croot_sisask_almost_periodicity_L2m G A S hA hS f m k hm hk

theorem crown_p04_kelley_meka_L2m_energy_bridge {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (m : Nat) (hm : 1 ≤ m) :
    (((card A * card B) ^ (2 * m) : Nat) : Int) ≤
    ((card (sumset G A B) ^ (2 * m - 1) : Nat) : Int) *
      Frontier85.P04.intSum (List.finRange N) (fun x => (convSet G A (indInt B) x) ^ (2 * m)) :=
  kelley_meka_L2m_energy_bridge G A B m hm

theorem crown_p05_all_tier_infinite_horizon_rankin (n : Nat) (hn : 6 ≤ n) :
    (ourTierPowHi n (ofNat 1) <ᵣ frac 11810413 1024000000 *ᵣ ofNat (classicTierPow n)) ∧
    (ofNat 86 *ᵣ ourTierPowHi n (ofNat 1) <ᵣ ofNat (classicTierPow n)) ∧
    (ofNat 173 *ᵣ ourTierPowHi n (frac 1 2) <ᵣ ofNat (classicTierPow n)) :=
  all_tier_infinite_horizon_rankin_domination n hn

theorem crown_p05_tier8_and_tier9_384_lengths :
    (ourTierPowHi 8 (ofNat 1) <ᵣ pow (frac 518133 10000) 8) ∧
    (ourTierPowHi 8 (frac 1 2) <ᵣ pow (frac 475130 10000) 8) ∧
    (ourTierPowHi 9 (ofNat 1) <ᵣ pow (frac 877052 10000) 9) ∧
    (ourTierPowHi 9 (frac 1 2) <ᵣ pow (frac 812041 10000) 9) ∧
    (126 + 128 + 256 = 510 ∧ 3 + 510 - 1 = 512) :=
  tier8_and_tier9_384_lengths_certified

theorem crown_p05_halfspace_D64_D128 :
    3 ^ 32 = 1853020188851841 ∧
    (3 ^ 32 - 1) / 2 = 926510094425920 ∧
    1 + 2 * 926510094425920 = 3 ^ 32 ∧
    3 ^ 64 = 3433683820292512484657849089281 ∧
    (3 ^ 64 - 1) / 2 = 1716841910146256242328924544640 ∧
    1 + 2 * 1716841910146256242328924544640 = 3 ^ 64 :=
  halfspace_D64_D128_specializations

theorem crown_p06_exact_c2_z8_eq_26 :
    (IsCornerFreeZ8 witC2Z8 ∧ countN witC2Z8 64 = 26) ∧
    (∀ A : Nat → Bool, IsCornerFreeZ8 A → countN A 64 ≤ 26) :=
  exact_c2_z8_eq_26

theorem crown_p06_corners3d_z4_witness_42 :
    Is3DCornerFreeZ4 witC3Z4 ∧ countN witC3Z4 64 = 42 :=
  corners3d_z4_witness_42

theorem crown_p06_paley_sarkozy_449_to_557_exact :
    ((IsSqDiffFree 449 [0, 3, 6, 27, 33, 136, 267, 319, 422] ∧
      ∀ A, IsSqDiffFree 449 A → A.length ≤ 9)) ∧
    ((IsSqDiffFree 457 [0, 5, 10, 40, 45, 111, 177, 182, 212, 217, 222] ∧
      ∀ A, IsSqDiffFree 457 A → A.length ≤ 11)) ∧
    ((IsSqDiffFree 461 [0, 2, 10, 42, 44, 52, 220, 228, 230, 285, 434] ∧
      ∀ A, IsSqDiffFree 461 A → A.length ≤ 11)) ∧
    ((IsSqDiffFree 509 [0, 2, 10, 12, 52, 60, 194, 252, 254] ∧
      ∀ A, IsSqDiffFree 509 A → A.length ≤ 9)) ∧
    ((IsSqDiffFree 521 [0, 3, 6, 30, 152, 187, 193, 247, 334] ∧
      ∀ A, IsSqDiffFree 521 A → A.length ≤ 9)) ∧
    ((IsSqDiffFree 541 [0, 2, 8, 10, 99, 160, 193, 210, 280, 341, 393] ∧
      ∀ A, IsSqDiffFree 541 A → A.length ≤ 11)) ∧
    ((IsSqDiffFree 557 [0, 2, 5, 13, 58, 147, 204, 224, 349, 370, 512] ∧
      ∀ A, IsSqDiffFree 557 A → A.length ≤ 11)) :=
  paley_sarkozy_449_to_557_exact

theorem crown_p07_shannon_c4t1_d4_all_t (t : Nat) (ht : 4 ≤ t) :
    HasCycleStrongPowIndep (4 * t + 1) 4 ((t * t + t / 4) * (4 * t + 1) ^ 2) ∧
    (t * (4 * t + 1)) ^ 2 < (t * t + t / 4) * (4 * t + 1) ^ 2 :=
  shannon_c4t1_d4_all_t_infinite_family t ht

theorem crown_p07_shannon_c16j13_d8_infinite_family (j : Nat) (hj : 1 ≤ j) :
    let n := 16 * j + 13
    let m := (4 * j + 3) ^ 2 + j
    let M := m ^ 2 + 12 * j ^ 2 + 18 * j + 6
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧ (m * n ^ 2) ^ 2 < M * n ^ 4 :=
  shannon_c16j13_d8_infinite_family j hj

theorem crown_p07_shannon_d8_records_c69_to_c85 :
    (HasCycleStrongPowIndep 65 4 1098500 ∧ 32374217375832 ^ 4 ≤ 1098500 * (10 ^ 12) ^ 4) ∧
    (HasCycleStrongPowIndep 69 8 1947604370562 ∧ 34370637906392 ^ 8 ≤ 1947604370562 * (10 ^ 12) ^ 8) ∧
    (HasCycleStrongPowIndep 73 8 3059853671268 ∧ 36367427545004 ^ 8 ≤ 3059853671268 * (10 ^ 12) ^ 8) ∧
    (HasCycleStrongPowIndep 77 8 4692860667418 ∧ 38364514579427 ^ 8 ≤ 4692860667418 * (10 ^ 12) ^ 8) ∧
    (HasCycleStrongPowIndep 85 8 10389333791875 ∧ 42371463282478 ^ 8 ≤ 10389333791875 * (10 ^ 12) ^ 8) :=
  shannon_d8_records_c69_c73_c77_c85

theorem crown_p07_coprime_three_squares_ap_dvd_24 {a b c : Nat}
    (hab : a < b) (hap : a * a + c * c = 2 * (b * b)) (hcop : Nat.gcd a b = 1) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ 24 ∣ (b * b - a * a) :=
  coprime_three_squares_ap_step_dvd_24 hab hap hcop

theorem crown_p07_no_four_squares_in_ap_fermat_euler {a b c d : Nat}
    (hab : a < b) (h1 : a * a + c * c = 2 * (b * b)) (h2 : b * b + d * d = 2 * (c * c)) :
    False :=
  no_four_squares_in_ap_fermat_euler hab h1 h2

end Frontier85.Solution

/-! ### 10 Pure-Kernel Non-Vacuity Witnesses & Adversarial Negative Controls -/

namespace Frontier85.AdversarialControls

/-- **NC01 (Kneser Stabilizer Indispensability):**
    In `ℤ/4ℤ`, `A = {0, 2}` satisfies `|A + A| = 2 < 2|A| - 1 = 3`, proving that Cauchy–Davenport's
    `min(N, |A|+|B|-1)` FAILS on composite moduli and Kneser's stabilizer term `|H| = 2` is sharp! -/
theorem neg01_kneser_stabilizer_needed_in_z4 :
    let G := zmodGroup 4 (by decide)
    let A : Fin 4 → Bool := fun x => decide (x.val = 0 ∨ x.val = 2)
    card A = 2 ∧ card (sumset G A A) = 2 ∧ card (stab G (sumset G A A)) = 2 ∧
    card (sumset G A A) < card A + card A - 1 := by
  decide +kernel

/-- **NC02 (`r₄((ℤ/4ℤ)⁴) = 128` Sharpness — No `129`-Point Subset Exists):** -/
theorem neg02_r4_z4_4_no_129 :
    ¬ ∃ A : Fin 16 → Fin 16 → Bool, Proper4APFreeZ4 4 A ∧ cardZ4 (n := 4) A = 129 := by
  rintro ⟨A, hA, hcard⟩
  have hle := r4_z4_4_upper_128 A hA
  omega

/-- **NC03 (`r₄((ℤ/4ℤ)⁴)` Extremal Rigidity — No Heavy Fiber at Size `128`):** -/
theorem neg03_z4_4_no_heavy_fiber_at_128 :
    ¬ ∃ (A : Fin 16 → Fin 16 → Bool) (u : Fin 16),
      Proper4APFreeZ4 4 A ∧ cardZ4 (n := 4) A = 128 ∧ 9 ≤ card (A u) := by
  rintro ⟨A, u, hA, hcard, h9⟩
  have hu := r4_z4_4_extremal_rigidity A hA hcard u
  omega

/-- **NC04 (`EqFreeFp` Non-Vacuity & Violation Control in `𝔽₃²`):**
    The 4-point capset `{(0,0), (0,1), (1,0), (1,1)}` IS `EqFreeFp 3 2 1 1 1`, while the line
    `{(0,0), (1,0), (2,0)}` is REFUTED as NOT `EqFreeFp 3 2 1 1 1`! -/
theorem neg04_eg_f3_n2_capset_and_line_refuted :
    let cap4 : Fin 9 → Bool := fun x => decide (x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 4)
    let line3 : Fin 9 → Bool := fun x => decide (x.val = 0 ∨ x.val = 1 ∨ x.val = 2)
    (card cap4 = 4 ∧ EqFreeFp 3 2 1 1 1 cap4) ∧ ¬ EqFreeFp 3 2 1 1 1 line3 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro x y z hx hy hz hsum
    have hcases : ∀ a b c : Fin 9,
        (a.val = 0 ∨ a.val = 1 ∨ a.val = 3 ∨ a.val = 4) →
        (b.val = 0 ∨ b.val = 1 ∨ b.val = 3 ∨ b.val = 4) →
        (c.val = 0 ∨ c.val = 1 ∨ c.val = 3 ∨ c.val = 4) →
        (∀ i : Fin 2, (1 * unpackBase 3 a.val i.val + 1 * unpackBase 3 b.val i.val +
          1 * unpackBase 3 c.val i.val) % 3 = 0) →
        a = b ∧ b = c := by
      decide
    exact hcases x y z (of_decide_eq_true hx) (of_decide_eq_true hy) (of_decide_eq_true hz) hsum
  · intro hfree
    have h012 := hfree ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (by decide) (by decide)
    exact absurd (congrArg Fin.val h012.1) (by decide)

/-- **NC05 (Croot–Sisask `L^{2m}` Non-Vacuity on `ℤ/5ℤ`):** -/
theorem neg05_croot_sisask_nonvacuous_z5 :
    let G := zmodGroup 5 (by decide)
    let A : Fin 5 → Bool := fun x => decide (x.val = 0 ∨ x.val = 1)
    let S : Fin 5 → Bool := fun x => decide (x.val = 0 ∨ x.val = 2)
    ∃ X : Fin 5 → Bool,
      (∀ s : Fin 5, X s = true → S s = true) ∧
      card A ^ 1 * card S ≤ 2 * card (sumset G A S) ^ 1 * card X := by
  let G := zmodGroup 5 (by decide)
  let A : Fin 5 → Bool := fun x => decide (x.val = 0 ∨ x.val = 1)
  let S : Fin 5 → Bool := fun x => decide (x.val = 0 ∨ x.val = 2)
  rcases croot_sisask_almost_periodicity_L2m G A S (by decide) (by decide) (fun _ => 1) 1 1 (by decide) (by decide) with
    ⟨X, hsub, hcard, _⟩
  exact ⟨X, hsub, hcard⟩

/-- **NC06 (Exact Sharpness `c₂(ℤ/8ℤ) = 26` — No `27`-Point 2D Corner-Free Subset Exists):** -/
theorem neg06_c2_z8_27_impossible :
    ¬ ∃ A : Nat → Bool, IsCornerFreeZ8 A ∧ countN A 64 = 27 := by
  rintro ⟨A, hcf, h27⟩
  have hle := exact_c2_z8_eq_26.2 A hcf
  omega

/-- **NC07 (Exact Sharpness `α(P_557) = 11` — No `12`-Point Square-Difference-Free Set in `ℤ/557ℤ`):** -/
theorem neg07_paley_557_12_impossible :
    ¬ ∃ A : List Nat, IsSqDiffFree 557 A ∧ A.length = 12 := by
  rintro ⟨A, hsf, h12⟩
  have hle := paley_557_exact.2 A hsf
  omega

/-- **NC08 (Exact Sharpness `α(P_509) = 9` — No `10`-Point Square-Difference-Free Set in `ℤ/509ℤ`):** -/
theorem neg08_paley_509_10_impossible :
    ¬ ∃ A : List Nat, IsSqDiffFree 509 A ∧ A.length = 10 := by
  rintro ⟨A, hsf, h10⟩
  have hle := paley_509_exact.2 A hsf
  omega

/-- **NC09 (Sharpness of Fermat–Euler at `k = 4` — Coprime 3-AP of Squares `(1², 5², 7²)` EXISTS with `24 ∣ 24`):** -/
theorem neg09_three_squares_ap_nonvacuous_1_5_7 :
    1 < 5 ∧ 1 * 1 + 7 * 7 = 2 * (5 * 5) ∧ Nat.gcd 1 5 = 1 ∧ 24 ∣ (5 * 5 - 1 * 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact (coprime_three_squares_ap_step_dvd_24 (a := 1) (b := 5) (c := 7) (by decide) (by decide) (by decide)).2.2.2

/-- **NC10 (Concrete `j = 1` Realization of Infinite `D = 8` Family `C_{29}^{⊠8}` Strictly Beating `D = 4²`):** -/
theorem neg10_shannon_c16j13_j1_concrete_c29 :
    HasCycleStrongPowIndep 29 8 1793664616 ∧ 1768202500 < 1793664616 := by
  have h := shannon_c16j13_d8_infinite_family 1 (by decide)
  dsimp only at h
  have h1 : 16 * 1 + 13 = 29 := by decide
  have h2 : (((4 * 1 + 3) ^ 2 + 1) ^ 2 + 12 * 1 ^ 2 + 18 * 1 + 6) * (16 * 1 + 13) ^ 4 = 1793664616 := by decide
  have h3 : (((4 * 1 + 3) ^ 2 + 1) * (16 * 1 + 13) ^ 2) ^ 2 = 1768202500 := by decide
  rw [h2, h3, h1] at h
  exact h

end Frontier85.AdversarialControls
