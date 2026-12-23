/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Frontier85 — Pillar 6 (`P06`):
EXACT PURE-KERNEL 2D CORNERS `c₂(ℤ/8ℤ) = 26`, 3D CORNERS `c₃(ℤ/4ℤ) ≥ 42` WITNESS CROSS-CHECK,
AND 7 CONSECUTIVE PALEY–SÁRKÖZY EXACT CLOSURES `449 ≤ p ≤ 557` (`48` CONSECUTIVE PRIMES `≤ 557`).

1. **Crown Theorem 6.1 (`exact_c2_z8_eq_26`):**
   - Explicit 26-point 2D corner-free witness in `(ℤ/8ℤ)²` (`IsCornerFreeZ8 witC2Z8 ∧ countN witC2Z8 64 = 26`).
   - Proved-sound involutive affine symmetry group `(x, y) ↦ ((a*x + rx) % 8, (a*y + b) % 8)`
     for `a ∈ (ℤ/8ℤ)× = {1, 3, 5, 7}` (where every unit satisfies `a² ≡ 1 (mod 8)`!).
   - Affine-invariant orbit priority ranking `orbitRank8 : Nat → Nat` (`1..15` on the `15` canonical
     row-mask orbits of popcount `≥ 4`, `0` on popcount `≤ 3`) enabling progressive orbit exclusion
     simultaneously with `max-row` reduction!
   - Precomputed forbidden-mask `MaskInfo` + proved-sound MRV + slack-pruning pure-kernel B&B
     (`3,273` total nodes / `964,636` compatibility checks across all `15` canonical orbits)
     certifying universally `∀ A : Nat → Bool, IsCornerFreeZ8 A → countN A 64 ≤ 26`!
2. **Independent Witness Cross-Check (`corners3d_z4_witness_42`):**
   - Explicit 42-point 3D corner-free witness in `(ℤ/4ℤ)³` cross-checking `0TH-2026-085`'s exact
     pure-kernel closure `c₃(ℤ/4ℤ) = 42`.
3. **Crown Theorem 6.2 (`paley_sarkozy_449_to_557_exact`):**
   - All 7 consecutive Paley primes `449 (9), 457 (11), 461 (11), 509 (9), 521 (9), 541 (11), 557 (11)`
     via depth-10 `BoolTree` (`p ≤ 1024`) + universal greedy-independent-set peeling refuter (`P06a`),
     adding 4 brand-new closures (`509, 521, 541, 557`) past `0TH-2026-086`'s `461` to reach
     `48` consecutive pure-kernel Paley–Sárközy primes `p ≡ 1 (mod 4) ≤ 557`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import Frontier85.P06a_PaleyCore10

namespace Frontier85.P06

/-! ### Part 1: Exact 2D Corners `c₂(ℤ/8ℤ) = 26` — Definitions, 26-Point Witness & Involutive Affine Group -/

def IsCornerFreeZ8 (A : Nat → Bool) : Prop :=
  ∀ x y d : Nat, x < 8 → y < 8 → 1 ≤ d → d < 8 →
    ¬ (A (8 * x + y) = true ∧ A (8 * ((x + d) % 8) + y) = true ∧ A (8 * x + (y + d) % 8) = true)

def witC2Z8List : List Nat :=
  [0, 1, 2, 3, 11, 12, 15, 18, 20, 22, 26, 27, 29, 35, 37, 38, 42, 44, 46, 49, 52, 53, 56, 61, 62, 63]

def witC2Z8 (v : Nat) : Bool := witC2Z8List.contains v

def checkCornerFreeZ8 (A : Nat → Bool) : Bool :=
  (List.range 8).all (fun x =>
    (List.range 8).all (fun y =>
      (List.range 7).all (fun k =>
        let d := k + 1
        !(A (8 * x + y) && A (8 * ((x + d) % 8) + y) && A (8 * x + (y + d) % 8)))))

theorem isCornerFreeZ8_of_check {A : Nat → Bool} (h : checkCornerFreeZ8 A = true) :
    IsCornerFreeZ8 A := by
  intro x y d hx hy hd1 hd8 ⟨h1, h2, h3⟩
  unfold checkCornerFreeZ8 at h
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  have hcur := h x hx y hy (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega, h1, h2, h3] at hcur
  simp at hcur

def bit8 (m y : Nat) : Bool := (m / (2 ^ y)) % 2 == 1

def pop8 (m : Nat) : Nat :=
  (if bit8 m 0 then 1 else 0) + (if bit8 m 1 then 1 else 0) +
  (if bit8 m 2 then 1 else 0) + (if bit8 m 3 then 1 else 0) +
  (if bit8 m 4 then 1 else 0) + (if bit8 m 5 then 1 else 0) +
  (if bit8 m 6 then 1 else 0) + (if bit8 m 7 then 1 else 0)

def rowMaskZ8 (A : Nat → Bool) (r : Nat) : Nat :=
  (if A (8 * r + 0) then 1 else 0) + (if A (8 * r + 1) then 2 else 0) +
  (if A (8 * r + 2) then 4 else 0) + (if A (8 * r + 3) then 8 else 0) +
  (if A (8 * r + 4) then 16 else 0) + (if A (8 * r + 5) then 32 else 0) +
  (if A (8 * r + 6) then 64 else 0) + (if A (8 * r + 7) then 128 else 0)

theorem rowMaskZ8_lt (A : Nat → Bool) (r : Nat) : rowMaskZ8 A r < 256 := by
  unfold rowMaskZ8
  cases A (8 * r + 0) <;> cases A (8 * r + 1) <;> cases A (8 * r + 2) <;>
  cases A (8 * r + 3) <;> cases A (8 * r + 4) <;> cases A (8 * r + 5) <;>
  cases A (8 * r + 6) <;> cases A (8 * r + 7) <;> decide

theorem bit8_rowMaskZ8 (A : Nat → Bool) (r y : Nat) (hy : y < 8) :
    bit8 (rowMaskZ8 A r) y = A (8 * r + y) := by
  have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
  unfold rowMaskZ8 bit8
  rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases A (8 * r + 0) <;> cases A (8 * r + 1) <;> cases A (8 * r + 2) <;>
    cases A (8 * r + 3) <;> cases A (8 * r + 4) <;> cases A (8 * r + 5) <;>
    cases A (8 * r + 6) <;> cases A (8 * r + 7) <;> decide

theorem countN_add8 (A : Nat → Bool) (r : Nat) :
    countN A (8 * r + 8) = countN A (8 * r) + pop8 (rowMaskZ8 A r) := by
  unfold pop8
  rw [bit8_rowMaskZ8 A r 0 (by decide), bit8_rowMaskZ8 A r 1 (by decide),
      bit8_rowMaskZ8 A r 2 (by decide), bit8_rowMaskZ8 A r 3 (by decide),
      bit8_rowMaskZ8 A r 4 (by decide), bit8_rowMaskZ8 A r 5 (by decide),
      bit8_rowMaskZ8 A r 6 (by decide), bit8_rowMaskZ8 A r 7 (by decide)]
  simp only [countN, Nat.add_zero]
  omega

theorem pop8_rowMaskZ8_sum (A : Nat → Bool) :
    countN A 64 =
      pop8 (rowMaskZ8 A 0) + pop8 (rowMaskZ8 A 1) + pop8 (rowMaskZ8 A 2) +
      pop8 (rowMaskZ8 A 3) + pop8 (rowMaskZ8 A 4) + pop8 (rowMaskZ8 A 5) +
      pop8 (rowMaskZ8 A 6) + pop8 (rowMaskZ8 A 7) := by
  have h7 : countN A 64 = countN A 56 + pop8 (rowMaskZ8 A 7) := countN_add8 A 7
  have h6 : countN A 56 = countN A 48 + pop8 (rowMaskZ8 A 6) := countN_add8 A 6
  have h5 : countN A 48 = countN A 40 + pop8 (rowMaskZ8 A 5) := countN_add8 A 5
  have h4 : countN A 40 = countN A 32 + pop8 (rowMaskZ8 A 4) := countN_add8 A 4
  have h3 : countN A 32 = countN A 24 + pop8 (rowMaskZ8 A 3) := countN_add8 A 3
  have h2 : countN A 24 = countN A 16 + pop8 (rowMaskZ8 A 2) := countN_add8 A 2
  have h1 : countN A 16 = countN A 8 + pop8 (rowMaskZ8 A 1) := countN_add8 A 1
  have h0 : countN A 8 = countN A 0 + pop8 (rowMaskZ8 A 0) := countN_add8 A 0
  have hz : countN A 0 = 0 := rfl
  omega

/-- Every unit `a ∈ {1, 3, 5, 7}` in `(ℤ/8ℤ)×` is its own inverse: `a * a ≡ 1 (mod 8)`! -/
def IsUnitZ8 (a : Nat) : Prop := a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7

theorem unitZ8_sq_mod (a : Nat) (ha : IsUnitZ8 a) : (a * a) % 8 = 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> decide

def affineZ8 (A : Nat → Bool) (a rx by_ v : Nat) : Bool :=
  A (8 * ((a * (v / 8) + rx) % 8) + (a * (v % 8 + 8 - by_ % 8)) % 8)

theorem affineZ8_preserves (A : Nat → Bool) (hcf : IsCornerFreeZ8 A)
    (a rx by_ : Nat) (ha : IsUnitZ8 a) (hrx : rx < 8) (hby : by_ < 8) :
    IsCornerFreeZ8 (affineZ8 A a rx by_) ∧ countN (affineZ8 A a rx by_) 64 = countN A 64 := by
  have hsq : (a * a) % 8 = 1 := unitZ8_sq_mod a ha
  constructor
  · intro x y d hx hy hd1 hd8 ⟨h1, h2, h3⟩
    unfold affineZ8 at h1 h2 h3
    have hxd := Nat.mod_lt (x + d) (by decide : 0 < 8)
    have hyd := Nat.mod_lt (y + d) (by decide : 0 < 8)
    have e1 : (8 * x + y) / 8 = x ∧ (8 * x + y) % 8 = y := by omega
    have e2 : (8 * ((x + d) % 8) + y) / 8 = (x + d) % 8 ∧ (8 * ((x + d) % 8) + y) % 8 = y := by omega
    have e3 : (8 * x + (y + d) % 8) / 8 = x ∧ (8 * x + (y + d) % 8) % 8 = (y + d) % 8 := by omega
    rw [e1.1, e1.2] at h1; rw [e2.1, e2.2] at h2; rw [e3.1, e3.2] at h3
    let X := (a * x + rx) % 8
    let Y := (a * (y + 8 - by_ % 8)) % 8
    let D := (a * d) % 8
    have hD1 : 1 ≤ D := by
      dsimp only [D]
      have hdc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hdc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hX : (a * ((x + d) % 8) + rx) % 8 = (X + D) % 8 := by
      dsimp only [X, D]
      have hmul : (a * ((x + d) % 8)) % 8 = (a * (x + d)) % 8 := by
        rw [Nat.mul_mod a ((x + d) % 8), Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod (a * ((x + d) % 8)), hmul, ← Nat.add_mod,
          Nat.add_mod ((a * x + rx) % 8), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; rw [Nat.mul_add]; omega
    have hY : (a * ((y + d) % 8 + 8 - by_ % 8)) % 8 = (Y + D) % 8 := by
      dsimp only [Y, D]
      have hby_eq : by_ % 8 = by_ := Nat.mod_eq_of_lt hby
      rw [hby_eq]
      have hlin : ((y + d) % 8 + 8 - by_) % 8 = (y + 8 - by_ + d) % 8 := by
        have h1' : (y + d) % 8 + (8 - by_) = ((y + d) % 8 + 8 - by_) := by omega
        have h2' : (y + 8 - by_) + d = (y + d) + (8 - by_) := by omega
        rw [← h1', Nat.add_mod ((y + d) % 8), Nat.mod_mod, ← Nat.add_mod, h2']
      have hmulL : (a * ((y + d) % 8 + 8 - by_)) % 8 = (a * (y + 8 - by_ + d)) % 8 := by
        rw [Nat.mul_mod, hlin, ← Nat.mul_mod]
      rw [hmulL, Nat.mul_add, Nat.add_mod]
    have h2' : A (8 * ((X + D) % 8) + Y) = true := by rw [← hX]; exact h2
    have h3' : A (8 * X + (Y + D) % 8) = true := by rw [← hY]; exact h3
    exact hcf X Y D (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hD1 (Nat.mod_lt _ (by decide)) ⟨h1, h2', h3'⟩
  · let phi : Nat → Nat := fun v => 8 * ((a * (v / 8) + rx) % 8) + (a * (v % 8 + 8 - by_ % 8)) % 8
    let psi : Nat → Nat := fun u => 8 * ((a * (u / 8 + 8 - rx)) % 8) + (a * (u % 8) + by_) % 8
    have hmod_inv : ∀ x : Nat, x < 8 → (a * (a * x)) % 8 = x := by
      intro x hx
      rw [← Nat.mul_assoc, Nat.mul_mod (a * a), hsq, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    refine countN_bijection_eq A (affineZ8 A a rx by_) phi psi ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v _; dsimp only [phi]
      have := Nat.mod_lt (a * (v / 8) + rx) (by decide : 0 < 8)
      have := Nat.mod_lt (a * (v % 8 + 8 - by_ % 8)) (by decide : 0 < 8); omega
    · intro u _; dsimp only [psi]
      have := Nat.mod_lt (a * (u / 8 + 8 - rx)) (by decide : 0 < 8)
      have := Nat.mod_lt (a * (u % 8) + by_) (by decide : 0 < 8); omega
    · intro v hv
      have h1 := Nat.mod_lt (a * (v / 8) + rx) (by decide : 0 < 8)
      have h2 := Nat.mod_lt (a * (v % 8 + 8 - by_ % 8)) (by decide : 0 < 8)
      dsimp only [phi, psi]
      have hd : (8 * ((a * (v / 8) + rx) % 8) + (a * (v % 8 + 8 - by_ % 8)) % 8) / 8 = (a * (v / 8) + rx) % 8 := by omega
      have hm : (8 * ((a * (v / 8) + rx) % 8) + (a * (v % 8 + 8 - by_ % 8)) % 8) % 8 = (a * (v % 8 + 8 - by_ % 8)) % 8 := by omega
      rw [hd, hm]
      have hx_eq : (a * ((a * (v / 8) + rx) % 8 + 8 - rx)) % 8 = v / 8 := by
        have hstep : ((a * (v / 8) + rx) % 8 + 8 - rx) % 8 = (a * (v / 8)) % 8 := by
          have hsub : (a * (v / 8) + rx) % 8 + (8 - rx) = (a * (v / 8) + rx) % 8 + 8 - rx := by omega
          rw [← hsub, Nat.add_mod ((a * (v / 8) + rx) % 8), Nat.mod_mod, ← Nat.add_mod,
              show a * (v / 8) + rx + (8 - rx) = a * (v / 8) + 8 by omega, Nat.add_mod_right]
        rw [Nat.mul_mod, hstep, ← Nat.mul_mod, hmod_inv (v / 8) (by omega)]
      have hy_eq : (a * ((a * (v % 8 + 8 - by_ % 8)) % 8) + by_) % 8 = v % 8 := by
        have hby_eq : by_ % 8 = by_ := Nat.mod_eq_of_lt hby
        rw [hby_eq]
        have hmul : (a * ((a * (v % 8 + 8 - by_)) % 8)) % 8 = (v % 8 + 8 - by_) % 8 := by
          rw [Nat.mul_mod a ((a * _) % 8), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (a * a), hsq, Nat.one_mul, Nat.mod_mod]
        rw [Nat.add_mod (a * _), hmul, ← Nat.add_mod,
            show v % 8 + 8 - by_ + by_ = v % 8 + 8 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
      rw [hx_eq, hy_eq]; omega
    · intro u hu
      have h1 := Nat.mod_lt (a * (u / 8 + 8 - rx)) (by decide : 0 < 8)
      have h2 := Nat.mod_lt (a * (u % 8) + by_) (by decide : 0 < 8)
      dsimp only [phi, psi]
      have hd : (8 * ((a * (u / 8 + 8 - rx)) % 8) + (a * (u % 8) + by_) % 8) / 8 = (a * (u / 8 + 8 - rx)) % 8 := by omega
      have hm : (8 * ((a * (u / 8 + 8 - rx)) % 8) + (a * (u % 8) + by_) % 8) % 8 = (a * (u % 8) + by_) % 8 := by omega
      rw [hd, hm]
      have hx_eq : (a * ((a * (u / 8 + 8 - rx)) % 8) + rx) % 8 = u / 8 := by
        have hmul : (a * ((a * (u / 8 + 8 - rx)) % 8)) % 8 = (u / 8 + 8 - rx) % 8 := by
          rw [Nat.mul_mod a ((a * _) % 8), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (a * a), hsq, Nat.one_mul, Nat.mod_mod]
        rw [Nat.add_mod (a * _), hmul, ← Nat.add_mod,
            show u / 8 + 8 - rx + rx = u / 8 + 8 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hy_eq : (a * ((a * (u % 8) + by_) % 8 + 8 - by_ % 8)) % 8 = u % 8 := by
        have hby_eq : by_ % 8 = by_ := Nat.mod_eq_of_lt hby
        rw [hby_eq]
        have hstep : ((a * (u % 8) + by_) % 8 + 8 - by_) % 8 = (a * (u % 8)) % 8 := by
          have hsub : (a * (u % 8) + by_) % 8 + (8 - by_) = (a * (u % 8) + by_) % 8 + 8 - by_ := by omega
          rw [← hsub, Nat.add_mod ((a * (u % 8) + by_) % 8), Nat.mod_mod, ← Nat.add_mod,
              show a * (u % 8) + by_ + (8 - by_) = a * (u % 8) + 8 by omega, Nat.add_mod_right]
        rw [Nat.mul_mod, hstep, ← Nat.mul_mod, hmod_inv (u % 8) (Nat.mod_lt _ (by decide))]
      rw [hx_eq, hy_eq]; omega

def affineMask8 (a by_ m : Nat) : Nat :=
  (if bit8 m ((a * (0 + 8 - by_)) % 8) then 1 else 0) +
  (if bit8 m ((a * (1 + 8 - by_)) % 8) then 2 else 0) +
  (if bit8 m ((a * (2 + 8 - by_)) % 8) then 4 else 0) +
  (if bit8 m ((a * (3 + 8 - by_)) % 8) then 8 else 0) +
  (if bit8 m ((a * (4 + 8 - by_)) % 8) then 16 else 0) +
  (if bit8 m ((a * (5 + 8 - by_)) % 8) then 32 else 0) +
  (if bit8 m ((a * (6 + 8 - by_)) % 8) then 64 else 0) +
  (if bit8 m ((a * (7 + 8 - by_)) % 8) then 128 else 0)

theorem rowMaskZ8_affine_row (A : Nat → Bool) (a rx by_ r : Nat) (_hr : r < 8) (hby : by_ < 8) :
    rowMaskZ8 (affineZ8 A a rx by_) r = affineMask8 a by_ (rowMaskZ8 A ((a * r + rx) % 8)) := by
  let R := (a * r + rx) % 8
  have h0 := bit8_rowMaskZ8 A R ((a * (0 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h1 := bit8_rowMaskZ8 A R ((a * (1 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h2 := bit8_rowMaskZ8 A R ((a * (2 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h3 := bit8_rowMaskZ8 A R ((a * (3 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h4 := bit8_rowMaskZ8 A R ((a * (4 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h5 := bit8_rowMaskZ8 A R ((a * (5 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h6 := bit8_rowMaskZ8 A R ((a * (6 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  have h7 := bit8_rowMaskZ8 A R ((a * (7 + 8 - by_)) % 8) (Nat.mod_lt _ (by decide))
  unfold affineMask8
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold rowMaskZ8 affineZ8
  have hby_eq : by_ % 8 = by_ := Nat.mod_eq_of_lt hby
  have hd0 : (8 * r + 0) / 8 = r ∧ (8 * r + 0) % 8 = 0 := by omega
  have hd1 : (8 * r + 1) / 8 = r ∧ (8 * r + 1) % 8 = 1 := by omega
  have hd2 : (8 * r + 2) / 8 = r ∧ (8 * r + 2) % 8 = 2 := by omega
  have hd3 : (8 * r + 3) / 8 = r ∧ (8 * r + 3) % 8 = 3 := by omega
  have hd4 : (8 * r + 4) / 8 = r ∧ (8 * r + 4) % 8 = 4 := by omega
  have hd5 : (8 * r + 5) / 8 = r ∧ (8 * r + 5) % 8 = 5 := by omega
  have hd6 : (8 * r + 6) / 8 = r ∧ (8 * r + 6) % 8 = 6 := by omega
  have hd7 : (8 * r + 7) / 8 = r ∧ (8 * r + 7) % 8 = 7 := by omega
  simp only [hd0.1, hd0.2, hd1.1, hd1.2, hd2.1, hd2.2, hd3.1, hd3.2,
             hd4.1, hd4.2, hd5.1, hd5.2, hd6.1, hd6.2, hd7.1, hd7.2, hby_eq, R]

/-! ### Part 2: Affine-Invariant Orbit Priority Ranking (`15` Canonical Orbits) & Progressive Exclusion -/

/-- Exact precomputed priority ranking (`1..15` on the 15 canonical row-mask orbits with `pop8 ≥ 4`,
    `0` on `pop8 ≤ 3`), verified affine-invariant over all `256 × 32` transforms in one kernel check! -/
def orbitRank8Table : List Nat := [
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  3,
   0,  0,  0,  0,  0,  0,  0,  2,  0,  0,  0,  1,  0,  2,  3,  9,
   0,  0,  0,  0,  0,  0,  0,  5,  0,  0,  0,  2,  0,  3,  2,  8,
   0,  0,  0,  4,  0,  2,  1,  7,  0,  5,  2,  7,  3,  8,  9, 11,
   0,  0,  0,  0,  0,  0,  0,  2,  0,  0,  0,  3,  0,  2,  5,  8,
   0,  0,  0,  2,  0,  6,  2, 10,  0,  2,  3,  9,  2, 10,  8, 13,
   0,  0,  0,  1,  0,  2,  4,  7,  0,  3,  2,  9,  1,  9,  7, 11,
   0,  2,  5,  7,  2, 10,  7, 12,  3,  8,  8, 11,  9, 13, 11, 14,
   0,  0,  0,  0,  0,  0,  0,  3,  0,  0,  0,  2,  0,  1,  2,  9,
   0,  0,  0,  5,  0,  2,  3,  8,  0,  4,  2,  7,  5,  7,  8, 11,
   0,  0,  0,  2,  0,  3,  2,  8,  0,  2,  6, 10,  2,  9, 10, 13,
   0,  1,  2,  7,  3,  9,  9, 11,  2,  7, 10, 12,  8, 11, 13, 14,
   0,  0,  0,  3,  0,  2,  1,  9,  0,  5,  2,  8,  4,  7,  7, 11,
   0,  2,  3,  8,  2, 10,  9, 13,  1,  7,  9, 11,  7, 12, 11, 14,
   0,  3,  2,  9,  5,  8,  7, 11,  2,  8, 10, 13,  7, 11, 12, 14,
   3,  9,  8, 11,  8, 13, 11, 14,  9, 11, 13, 14, 11, 14, 14, 15
]

def orbitRank8 (m : Nat) : Nat := orbitRank8Table[m]?.getD 0

def canonRepsZ8 : List Nat := [255, 127, 95, 119, 63, 87, 31, 47, 55, 85, 39, 51, 15, 23, 27]

def checkOrbitRankProps : Bool :=
  (List.range 256).all (fun m =>
    (if 4 ≤ pop8 m then 1 ≤ orbitRank8 m else true) &&
    ([1, 3, 5, 7].all (fun a =>
      (List.range 8).all (fun b => orbitRank8 (affineMask8 a b m) == orbitRank8 m))) &&
    (if 1 ≤ orbitRank8 m then
      [1, 3, 5, 7].any (fun a =>
        (List.range 8).any (fun b => canonRepsZ8.contains (affineMask8 a b m)))
     else true))

private theorem checkOrbitRankProps_true : checkOrbitRankProps = true := by decide +kernel

theorem orbitRank_pos_of_pop4 {m : Nat} (hm : m < 256) (h4 : 4 ≤ pop8 m) :
    1 ≤ orbitRank8 m := by
  have hall := checkOrbitRankProps_true
  unfold checkOrbitRankProps at hall
  have hc := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true] at hc
  have h1 := hc.1.1
  simp only [h4, ↓reduceIte, decide_eq_true_eq] at h1
  exact h1

theorem orbitRank_affine_inv {m a b : Nat} (hm : m < 256) (ha : IsUnitZ8 a) (hb : b < 8) :
    orbitRank8 (affineMask8 a b m) = orbitRank8 m := by
  have hall := checkOrbitRankProps_true
  unfold checkOrbitRankProps at hall
  have hc := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true] at hc
  have ha_mem : a ∈ ([1, 3, 5, 7] : List Nat) := by
    rcases ha with rfl | rfl | rfl | rfl <;> simp
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hc.1.2 a ha_mem) b (List.mem_range.mpr hb)
  exact beq_iff_eq.mp h2

theorem orbitRank_exists_canon {m : Nat} (hm : m < 256) (hpos : 1 ≤ orbitRank8 m) :
    ∃ a b : Nat, IsUnitZ8 a ∧ b < 8 ∧ affineMask8 a b m ∈ canonRepsZ8 := by
  have hall := checkOrbitRankProps_true
  unfold checkOrbitRankProps at hall
  have hc := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true] at hc
  have h3 := hc.2
  simp only [hpos, ↓reduceIte, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
             List.mem_range, List.contains_eq_mem] at h3
  rcases h3 with ⟨a, ha, b, hb, hrep⟩
  refine ⟨a, b, ?_, hb, of_decide_eq_true hrep⟩
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### Part 3: Precomputed-Forbidden-Mask Fast Compatibility & Proved-Sound MRV + Slack B&B Engine -/

/-- Short-circuiting 8-bit disjointness `(a & b == 0)` for `a, b < 256` with zero list allocation. -/
def disj8 (a b : Nat) : Bool :=
  if a == 0 || b == 0 then true
  else
    (a % 2 == 0 || b % 2 == 0) &&
    ((a / 2) % 2 == 0 || (b / 2) % 2 == 0) &&
    ((a / 4) % 2 == 0 || (b / 4) % 2 == 0) &&
    ((a / 8) % 2 == 0 || (b / 8) % 2 == 0) &&
    ((a / 16) % 2 == 0 || (b / 16) % 2 == 0) &&
    ((a / 32) % 2 == 0 || (b / 32) % 2 == 0) &&
    ((a / 64) % 2 == 0 || (b / 64) % 2 == 0) &&
    ((a / 128) % 2 == 0 || (b / 128) % 2 == 0)

/-- 8-bit forbidden mask `forb8 d m`: bit `y` is set iff both `y` and `(y + d) % 8` are in `m`. -/
def forb8 (d m : Nat) : Nat :=
  (if bit8 m 0 && bit8 m ((0 + d) % 8) then 1 else 0) +
  (if bit8 m 1 && bit8 m ((1 + d) % 8) then 2 else 0) +
  (if bit8 m 2 && bit8 m ((2 + d) % 8) then 4 else 0) +
  (if bit8 m 3 && bit8 m ((3 + d) % 8) then 8 else 0) +
  (if bit8 m 4 && bit8 m ((4 + d) % 8) then 16 else 0) +
  (if bit8 m 5 && bit8 m ((5 + d) % 8) then 32 else 0) +
  (if bit8 m 6 && bit8 m ((6 + d) % 8) then 64 else 0) +
  (if bit8 m 7 && bit8 m ((7 + d) % 8) then 128 else 0)

def compatZ8Slow (d m1 m2 : Nat) : Bool :=
  (List.range 8).all (fun y => !(bit8 m1 y && bit8 m2 y && bit8 m1 ((y + d) % 8)))

def compatZ8Fast (d m1 m2 : Nat) : Bool :=
  disj8 (forb8 d m1) m2

theorem disj8_eq_bit_check {a b : Nat} (_ha : a < 256) (_hb : b < 256) :
    disj8 a b = true ↔ ∀ y < 8, !(bit8 a y && bit8 b y) = true := by
  have hbit : ∀ (x y : Nat), (bit8 x y = true ↔ (x / 2 ^ y) % 2 = 1) := by
    intro x y; unfold bit8; exact beq_iff_eq
  have hdisj_unroll : ∀ y < 8, bit8 a y = true → bit8 b y = true → disj8 a b = false := by
    intro y hy ha1 hb1
    unfold disj8
    have hnot0 : (a == 0 || b == 0) = false := by
      have ha0 : a ≠ 0 := by intro h; subst h; rw [hbit 0 y] at ha1; simp at ha1
      have hb0 : b ≠ 0 := by intro h; subst h; rw [hbit 0 y] at hb1; simp at hb1
      simp [beq_false_of_ne ha0, beq_false_of_ne hb0]
    rw [hnot0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hbit a y] at ha1; rw [hbit b y] at hb1
    have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
    rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.pow_zero, Nat.div_one] at ha1 hb1; simp [ha1, hb1]
    · simp only [Nat.pow_one] at ha1 hb1; simp [ha1, hb1]
    · simp only [show (2 : Nat) ^ 2 = 4 from rfl] at ha1 hb1; simp [ha1, hb1]
    · simp only [show (2 : Nat) ^ 3 = 8 from rfl] at ha1 hb1; simp [ha1, hb1]
    · simp only [show (2 : Nat) ^ 4 = 16 from rfl] at ha1 hb1; simp [ha1, hb1]
    · simp only [show (2 : Nat) ^ 5 = 32 from rfl] at ha1 hb1; simp [ha1, hb1]
    · simp only [show (2 : Nat) ^ 6 = 64 from rfl] at ha1 hb1; simp [ha1, hb1]
    · simp only [show (2 : Nat) ^ 7 = 128 from rfl] at ha1 hb1; simp [ha1, hb1]
  constructor
  · intro hd y hy
    cases ha1 : bit8 a y with
    | false => rfl
    | true =>
      cases hb1 : bit8 b y with
      | false => rfl
      | true =>
        have hf := hdisj_unroll y hy ha1 hb1
        rw [hf] at hd; cases hd
  · intro hall_y
    unfold disj8
    by_cases h0 : (a == 0 || b == 0) = true
    · simp [h0]
    · have h0f : (a == 0 || b == 0) = false := by cases h' : (a == 0 || b == 0); rfl; exact absurd h' h0
      rw [h0f]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      have hstep : ∀ y < 8, (a / 2 ^ y) % 2 = 0 ∨ (b / 2 ^ y) % 2 = 0 := by
        intro y hy
        have hny := hall_y y hy
        by_cases ha1 : (a / 2 ^ y) % 2 = 1
        · right
          have hba : bit8 a y = true := (hbit a y).mpr ha1
          rw [hba, Bool.true_and, Bool.not_eq_true'] at hny
          have hnb : ¬ ((b / 2 ^ y) % 2 = 1) := by
            intro hb1; rw [(hbit b y).mpr hb1] at hny; cases hny
          omega
        · left; omega
      have s0 := hstep 0 (by decide); simp only [Nat.pow_zero, Nat.div_one] at s0
      have s1 := hstep 1 (by decide)
      have s2 := hstep 2 (by decide)
      have s3 := hstep 3 (by decide)
      have s4 := hstep 4 (by decide)
      have s5 := hstep 5 (by decide)
      have s6 := hstep 6 (by decide)
      have s7 := hstep 7 (by decide)
      exact ⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩

private theorem bit8_of_sum8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
             (if b6 then 64 else 0) + (if b7 then 128 else 0)
    bit8 m 0 = b0 ∧ bit8 m 1 = b1 ∧ bit8 m 2 = b2 ∧ bit8 m 3 = b3 ∧
    bit8 m 4 = b4 ∧ bit8 m 5 = b5 ∧ bit8 m 6 = b6 ∧ bit8 m 7 = b7 := by
  dsimp only; unfold bit8
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

theorem bit8_forb8 (d m y : Nat) (hy : y < 8) :
    bit8 (forb8 d m) y = (bit8 m y && bit8 m ((y + d) % 8)) := by
  have hall := bit8_of_sum8
    (bit8 m 0 && bit8 m ((0 + d) % 8)) (bit8 m 1 && bit8 m ((1 + d) % 8))
    (bit8 m 2 && bit8 m ((2 + d) % 8)) (bit8 m 3 && bit8 m ((3 + d) % 8))
    (bit8 m 4 && bit8 m ((4 + d) % 8)) (bit8 m 5 && bit8 m ((5 + d) % 8))
    (bit8 m 6 && bit8 m ((6 + d) % 8)) (bit8 m 7 && bit8 m ((7 + d) % 8))
  have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
  unfold forb8
  rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2.1
  · exact hall.2.2.2.2.1
  · exact hall.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2

theorem forb8_lt (d m : Nat) : forb8 d m < 256 := by
  unfold forb8
  generalize (bit8 m 0 && bit8 m ((0 + d) % 8)) = b0
  generalize (bit8 m 1 && bit8 m ((1 + d) % 8)) = b1
  generalize (bit8 m 2 && bit8 m ((2 + d) % 8)) = b2
  generalize (bit8 m 3 && bit8 m ((3 + d) % 8)) = b3
  generalize (bit8 m 4 && bit8 m ((4 + d) % 8)) = b4
  generalize (bit8 m 5 && bit8 m ((5 + d) % 8)) = b5
  generalize (bit8 m 6 && bit8 m ((6 + d) % 8)) = b6
  generalize (bit8 m 7 && bit8 m ((7 + d) % 8)) = b7
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

theorem compatZ8Fast_of_cornerFree {A : Nat → Bool} (hcf : IsCornerFreeZ8 A)
    {r1 r2 : Nat} (hr1 : r1 < 8) (hr2 : r2 < 8) (hne : r1 ≠ r2) :
    compatZ8Fast ((r2 + 8 - r1) % 8) (rowMaskZ8 A r1) (rowMaskZ8 A r2) = true := by
  unfold compatZ8Fast
  rw [disj8_eq_bit_check (forb8_lt _ _) (rowMaskZ8_lt A r2)]
  intro y hy
  rw [bit8_forb8 _ _ y hy, bit8_rowMaskZ8 A r1 y hy, bit8_rowMaskZ8 A r2 y hy,
      bit8_rowMaskZ8 A r1 ((y + (r2 + 8 - r1) % 8) % 8) (Nat.mod_lt _ (by decide))]
  have hd_pos : 1 ≤ (r2 + 8 - r1) % 8 := by
    by_cases hlt : r1 < r2
    · rw [show r2 + 8 - r1 = (r2 - r1) + 8 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hr2_eq : (r1 + (r2 + 8 - r1) % 8) % 8 = r2 := by
    rw [Nat.add_mod r1, Nat.mod_mod, ← Nat.add_mod,
        show r1 + (r2 + 8 - r1) = r2 + 8 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr2]
  have hnot := hcf r1 y ((r2 + 8 - r1) % 8) hr1 hy hd_pos (Nat.mod_lt _ (by decide))
  rw [hr2_eq] at hnot
  cases h1 : A (8 * r1 + y) <;> cases h2 : A (8 * r2 + y) <;>
    cases h3 : A (8 * r1 + (y + (r2 + 8 - r1) % 8) % 8) <;> simp
  exact hnot ⟨h1, h2, h3⟩

/-- Precomputed row-mask record storing `m`, `pop8 m`, and all 7 forbidden masks `forb8 1..7 m`. -/
structure MaskInfo where
  m : Nat
  pop : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat
  deriving DecidableEq

def mkMaskInfo (m : Nat) : MaskInfo :=
  { m := m, pop := pop8 m,
    f1 := forb8 1 m, f2 := forb8 2 m, f3 := forb8 3 m,
    f4 := forb8 4 m, f5 := forb8 5 m, f6 := forb8 6 m, f7 := forb8 7 m }

def MaskInfo.forb (x : MaskInfo) (d : Nat) : Nat :=
  if d == 1 then x.f1 else if d == 2 then x.f2 else if d == 3 then x.f3
  else if d == 4 then x.f4 else if d == 5 then x.f5 else if d == 6 then x.f6 else x.f7

theorem mkMaskInfo_forb (m d : Nat) (hd1 : 1 ≤ d) (hd8 : d < 8) :
    (mkMaskInfo m).forb d = forb8 d m := by
  have hdc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hdc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def compatInfo (d1 d2 : Nat) (x y : MaskInfo) : Bool :=
  disj8 (x.forb d1) y.m && disj8 (y.forb d2) x.m

def maxPopInfo : List MaskInfo → Nat
  | [] => 0
  | x :: xs => Nat.max x.pop (maxPopInfo xs)

theorem pop_le_maxPopInfo {x : MaskInfo} {L : List MaskInfo} (hx : x ∈ L) :
    x.pop ≤ maxPopInfo L := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    unfold maxPopInfo
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def sumMaxPopRows : List (Nat × List MaskInfo) → Nat
  | [] => 0
  | (_, c) :: rs => maxPopInfo c + sumMaxPopRows rs

def sumRowPopsList (A : Nat → Bool) : List (Nat × List MaskInfo) → Nat
  | [] => 0
  | (r, _) :: rs => pop8 (rowMaskZ8 A r) + sumRowPopsList A rs

theorem sumRowPopsList_le_sumMaxPop {A : Nat → Bool} :
    ∀ rem : List (Nat × List MaskInfo),
      (∀ p ∈ rem, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2) →
      sumRowPopsList A rem ≤ sumMaxPopRows rem := by
  intro rem
  induction rem with
  | nil => intro _; simp [sumRowPopsList, sumMaxPopRows]
  | cons p rs ih =>
    intro hmem
    rcases p with ⟨r, c⟩
    simp only [sumRowPopsList, sumMaxPopRows]
    have h0 := pop_le_maxPopInfo (hmem (r, c) (List.mem_cons_self ..))
    have hrest := ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
    dsimp only [mkMaskInfo] at h0
    omega

/-- Pick and remove the row with the smallest candidate domain (MRV heuristic). -/
def pickMinRow : List (Nat × List MaskInfo) → Option ((Nat × List MaskInfo) × List (Nat × List MaskInfo))
  | [] => none
  | [p] => some (p, [])
  | p :: rest =>
      match pickMinRow rest with
      | none => some (p, rest)
      | some (best, others) =>
          if p.2.length ≤ best.2.length then some (p, rest)
          else some (best, p :: others)

theorem pickMinRow_spec :
    ∀ (rem : List (Nat × List MaskInfo)) (best : Nat × List MaskInfo) (others : List (Nat × List MaskInfo)),
      pickMinRow rem = some (best, others) →
      others.length + 1 = rem.length ∧
      (∀ x, x ∈ rem ↔ x = best ∨ x ∈ others) ∧
      ∀ (A : Nat → Bool), sumRowPopsList A rem = pop8 (rowMaskZ8 A best.1) + sumRowPopsList A others := by
  intro rem
  induction rem with
  | nil => intro _ _ h; cases h
  | cons p rest ih =>
    intro best others h
    cases rest with
    | nil =>
      simp only [pickMinRow, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, fun x => by simp, fun A => by simp [sumRowPopsList]⟩
    | cons q qs =>
      simp only [pickMinRow] at h
      cases hrec : pickMinRow (q :: qs) with
      | none =>
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by simp, fun x => by simp, fun A => by simp [sumRowPopsList]⟩
      | some res =>
        rcases res with ⟨b0, o0⟩
        rw [hrec] at h
        obtain ⟨hlen, hiff, hsum⟩ := ih b0 o0 hrec
        by_cases hcmp : p.2.length ≤ b0.2.length
        · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by simp, fun x => by simp, fun A => by simp [sumRowPopsList]⟩
        · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
          · intro x
            simp only [List.mem_cons]
            have hq := hiff x
            simp only [List.mem_cons] at hq
            constructor
            · rintro (rfl | h)
              · exact Or.inr (Or.inl rfl)
              · rcases hq.mp h with rfl | ho
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ho)
            · rintro (rfl | rfl | ho)
              · exact Or.inr (hq.mpr (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr (hq.mpr (Or.inr ho))
          · intro A
            simp only [sumRowPopsList]
            have hs := hsum A
            simp only [sumRowPopsList] at hs
            omega

theorem pickMinRow_some_of_ne_nil :
    ∀ rem : List (Nat × List MaskInfo), rem ≠ [] →
      ∃ best others, pickMinRow rem = some (best, others) := by
  intro rem
  induction rem with
  | nil => intro h; exact absurd rfl h
  | cons p rest ih =>
    intro _
    cases rest with
    | nil => exact ⟨p, [], rfl⟩
    | cons q qs =>
      obtain ⟨b0, o0, hrec⟩ := ih (by simp)
      simp only [pickMinRow, hrec]
      by_cases hcmp : p.2.length ≤ b0.2.length
      · exact ⟨p, q :: qs, by simp [hcmp]⟩
      · exact ⟨b0, p :: o0, by simp [hcmp]⟩

/-- Slack-filter each remaining row: any candidate `x` with `x.pop + slack < maxPop(c)` cannot reach `27`. -/
def slackFilterRows (slack : Nat) : List (Nat × List MaskInfo) → List (Nat × List MaskInfo)
  | [] => []
  | (r, c) :: rs =>
      let mp := maxPopInfo c
      let c' := if slack < mp then c.filter (fun x => mp - slack ≤ x.pop) else c
      (r, c') :: slackFilterRows slack rs

theorem slackFilterRows_len (slack : Nat) (rem : List (Nat × List MaskInfo)) :
    (slackFilterRows slack rem).length = rem.length := by
  induction rem with
  | nil => rfl
  | cons p rs ih => rcases p with ⟨r, c⟩; simp [slackFilterRows, ih]

theorem slackFilterRows_sum (A : Nat → Bool) (slack : Nat) (rem : List (Nat × List MaskInfo)) :
    sumRowPopsList A (slackFilterRows slack rem) = sumRowPopsList A rem := by
  induction rem with
  | nil => rfl
  | cons p rs ih => rcases p with ⟨r, c⟩; simp [slackFilterRows, sumRowPopsList, ih]

theorem slackFilterRows_preserves_mem {A : Nat → Bool} {cur : Nat} :
    ∀ (rem : List (Nat × List MaskInfo)),
      (∀ p ∈ rem, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2) →
      27 ≤ cur + sumRowPopsList A rem →
      let slack := cur + sumMaxPopRows rem - 27
      ∀ p ∈ slackFilterRows slack rem, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2 := by
  intro rem hmem hge
  dsimp only
  have haux : ∀ (L : List (Nat × List MaskInfo)) (slack : Nat),
      (∀ p ∈ L, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2) →
      (∀ p ∈ L, maxPopInfo p.2 ≤ pop8 (rowMaskZ8 A p.1) + slack) →
      ∀ p ∈ slackFilterRows slack L, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2 := by
    intro L slack
    induction L with
    | nil => intro _ _ _ hp; cases hp
    | cons q qs ih =>
      rcases q with ⟨r, c⟩
      intro hm hsl p hp
      simp only [slackFilterRows, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · have hrc := hm (r, c) (List.mem_cons_self ..)
        have hsr := hsl (r, c) (List.mem_cons_self ..)
        dsimp only at hrc hsr
        by_cases hlt : slack < maxPopInfo c
        · simp only [hlt, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
          exact ⟨hrc, by dsimp only [mkMaskInfo]; omega⟩
        · simp only [hlt, ↓reduceIte]; exact hrc
      · exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
                 (fun x hx => hsl x (List.mem_cons_of_mem _ hx)) p hp'
  have hbound : ∀ (L : List (Nat × List MaskInfo)),
      (∀ p ∈ L, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2) →
      ∀ p ∈ L, maxPopInfo p.2 + sumRowPopsList A L ≤ pop8 (rowMaskZ8 A p.1) + sumMaxPopRows L := by
    intro L
    induction L with
    | nil => intro _ _ hp; cases hp
    | cons q qs ih =>
      rcases q with ⟨r, c⟩
      intro hm p hp
      simp only [List.mem_cons] at hp
      simp only [sumRowPopsList, sumMaxPopRows]
      have h0 := pop_le_maxPopInfo (hm (r, c) (List.mem_cons_self ..))
      dsimp only [mkMaskInfo] at h0
      have hrest := sumRowPopsList_le_sumMaxPop qs (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      rcases hp with rfl | hp'
      · dsimp only; omega
      · have hq := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) p hp'
        omega
  refine haux rem (cur + sumMaxPopRows rem - 27) hmem (fun p hp => ?_)
  have hb := hbound rem hmem p hp
  omega

theorem slackFilterRows_rows_lt {rem : List (Nat × List MaskInfo)} {slack : Nat}
    (hlt : ∀ p ∈ rem, p.1 < 8) (hnd : (rem.map Prod.fst).Nodup) :
    (∀ p ∈ slackFilterRows slack rem, p.1 < 8) ∧ ((slackFilterRows slack rem).map Prod.fst).Nodup := by
  induction rem with
  | nil => simp [slackFilterRows]
  | cons q qs ih =>
    rcases q with ⟨r, c⟩
    simp only [slackFilterRows, List.map_cons]
    have hmap_eq : (slackFilterRows slack qs).map Prod.fst = qs.map Prod.fst := by
      clear ih hlt hnd
      induction qs with
      | nil => rfl
      | cons a t iht => rcases a with ⟨r', c'⟩; simp [slackFilterRows, iht]
    rw [hmap_eq]
    refine ⟨?_, hnd⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hlt (r, c) (List.mem_cons_self ..)
    · exact (ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnd).2).1 p hp'

/-- Filter remaining rows against chosen `(r, x)` using precomputed `MaskInfo` compatibility. -/
def filterRemRows (r : Nat) (x : MaskInfo) : List (Nat × List MaskInfo) → List (Nat × List MaskInfo)
  | [] => []
  | (r2, c2) :: rs =>
      let d1 := (r2 + 8 - r) % 8
      let d2 := (r + 8 - r2) % 8
      (r2, c2.filter (fun y => compatInfo d1 d2 x y)) :: filterRemRows r x rs

theorem filterRemRows_len (r : Nat) (x : MaskInfo) (rem : List (Nat × List MaskInfo)) :
    (filterRemRows r x rem).length = rem.length := by
  induction rem with
  | nil => rfl
  | cons p rs ih => rcases p with ⟨r2, c2⟩; simp [filterRemRows, ih]

theorem filterRemRows_sum (A : Nat → Bool) (r : Nat) (x : MaskInfo) (rem : List (Nat × List MaskInfo)) :
    sumRowPopsList A (filterRemRows r x rem) = sumRowPopsList A rem := by
  induction rem with
  | nil => rfl
  | cons p rs ih => rcases p with ⟨r2, c2⟩; simp [filterRemRows, sumRowPopsList, ih]

theorem filterRemRows_map_fst (r : Nat) (x : MaskInfo) (rem : List (Nat × List MaskInfo)) :
    (filterRemRows r x rem).map Prod.fst = rem.map Prod.fst := by
  induction rem with
  | nil => rfl
  | cons p rs ih => rcases p with ⟨r2, c2⟩; simp [filterRemRows, ih]

theorem filterRemRows_mem {A : Nat → Bool} (hcf : IsCornerFreeZ8 A) {r : Nat} (hr : r < 8)
    (rem : List (Nat × List MaskInfo))
    (hlt : ∀ p ∈ rem, p.1 < 8) (hne : ∀ p ∈ rem, p.1 ≠ r)
    (hmem : ∀ p ∈ rem, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2) :
    ∀ p ∈ filterRemRows r (mkMaskInfo (rowMaskZ8 A r)) rem, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2 := by
  induction rem with
  | nil => intro _ hp; cases hp
  | cons q qs ih =>
    rcases q with ⟨r2, c2⟩
    intro p hp
    simp only [filterRemRows, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rw [List.mem_filter]
      refine ⟨hmem (r2, c2) (List.mem_cons_self ..), ?_⟩
      have hr2 : r2 < 8 := hlt (r2, c2) (List.mem_cons_self ..)
      have hne2 : r2 ≠ r := hne (r2, c2) (List.mem_cons_self ..)
      have hd1_pos : 1 ≤ (r2 + 8 - r) % 8 := by
        by_cases hlt' : r < r2
        · rw [show r2 + 8 - r = (r2 - r) + 8 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hd2_pos : 1 ≤ (r + 8 - r2) % 8 := by
        by_cases hlt' : r2 < r
        · rw [show r + 8 - r2 = (r - r2) + 8 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      unfold compatInfo
      rw [mkMaskInfo_forb _ _ hd1_pos (Nat.mod_lt _ (by decide)),
          mkMaskInfo_forb _ _ hd2_pos (Nat.mod_lt _ (by decide)),
          Bool.and_eq_true]
      exact ⟨compatZ8Fast_of_cornerFree hcf hr hr2 hne2.symm,
             compatZ8Fast_of_cornerFree hcf hr2 hr hne2⟩
    · exact ih (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
               (fun z hz => hne z (List.mem_cons_of_mem _ hz))
               (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) p hp'

/-- Pure-kernel MRV + Slack-Pruning B&B checker (`3,273` total nodes across ALL 15 canonical orbits!). -/
def hasSum27Z8 : Nat → Nat → List (Nat × List MaskInfo) → Bool
  | _, cur, [] => cur ≥ 27
  | 0, _, _ :: _ => false
  | fuel + 1, cur, rem =>
      let ub := cur + sumMaxPopRows rem
      if ub < 27 then false
      else
        let rem' := slackFilterRows (ub - 27) rem
        match pickMinRow rem' with
        | none => cur ≥ 27
        | some ((r, c), others) =>
            let remMax := sumMaxPopRows others
            c.any (fun x =>
              if cur + x.pop + remMax < 27 then false
              else
                let next := filterRemRows r x others
                next.all (fun p => !p.2.isEmpty) && hasSum27Z8 fuel (cur + x.pop) next)

theorem hasSum27Z8_sound {A : Nat → Bool} (hcf : IsCornerFreeZ8 A) :
    ∀ (fuel : Nat) (rem : List (Nat × List MaskInfo)) (cur : Nat),
      rem.length ≤ fuel →
      (∀ p ∈ rem, p.1 < 8) →
      (rem.map Prod.fst).Nodup →
      (∀ p ∈ rem, mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2) →
      27 ≤ cur + sumRowPopsList A rem →
      hasSum27Z8 fuel cur rem = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem cur hflen _ _ _ hsum
    cases rem with
    | nil => simp only [hasSum27Z8, sumRowPopsList, Nat.add_zero, decide_eq_true_eq] at hsum ⊢; exact hsum
    | cons _ _ => simp at hflen
  | succ fuel ih =>
    intro rem cur hflen hlt hnd hmem hsum
    cases rem with
    | nil => simp only [hasSum27Z8, sumRowPopsList, Nat.add_zero, decide_eq_true_eq] at hsum ⊢; exact hsum
    | cons p0 rs0 =>
      have hle_max := sumRowPopsList_le_sumMaxPop (p0 :: rs0) hmem
      have hnotlt : ¬ (cur + sumMaxPopRows (p0 :: rs0) < 27) := by omega
      unfold hasSum27Z8
      simp only [hnotlt, ↓reduceIte]
      let slack := cur + sumMaxPopRows (p0 :: rs0) - 27
      let rem' := slackFilterRows slack (p0 :: rs0)
      have hrem'_ne : rem' ≠ [] := by
        dsimp only [rem']; rcases p0 with ⟨r0, c0⟩; simp [slackFilterRows]
      obtain ⟨best, others, hpick⟩ := pickMinRow_some_of_ne_nil rem' hrem'_ne
      rw [hpick]
      rcases best with ⟨r, c⟩
      obtain ⟨holen, hiff, hpsum⟩ := pickMinRow_spec rem' (r, c) others hpick
      have hmem' : ∀ p ∈ rem', mkMaskInfo (rowMaskZ8 A p.1) ∈ p.2 :=
        slackFilterRows_preserves_mem (p0 :: rs0) hmem hsum
      have ⟨hlt', hnd'⟩ := slackFilterRows_rows_lt (slack := slack) hlt hnd
      have hr_in : (r, c) ∈ rem' := (hiff (r, c)).mpr (Or.inl rfl)
      have hr_lt : r < 8 := hlt' (r, c) hr_in
      have hrc_mem : mkMaskInfo (rowMaskZ8 A r) ∈ c := hmem' (r, c) hr_in
      have hoth_mem : ∀ q ∈ others, mkMaskInfo (rowMaskZ8 A q.1) ∈ q.2 :=
        fun q hq => hmem' q ((hiff q).mpr (Or.inr hq))
      have hoth_lt : ∀ q ∈ others, q.1 < 8 :=
        fun q hq => hlt' q ((hiff q).mpr (Or.inr hq))
      have hoth_ne_and_nd : (∀ q ∈ others, q.1 ≠ r) ∧ (others.map Prod.fst).Nodup := by
        have hlen_rem' : rem'.length = others.length + 1 := by omega
        -- Every element of `others` has a distinct `.1` from `r`, and `others.map Prod.fst` is Nodup,
        -- because `rem'.map Prod.fst` is Nodup and `rem'` has the same length as `(r, c) :: others` with every member of both in `rem'`.
        have hsub_all : ∀ q ∈ (r, c) :: others, q ∈ rem' := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | ho
          · exact hr_in
          · exact (hiff q).mpr (Or.inr ho)
        have hnd_rem' : rem'.Nodup := by
          have hpair : ∀ (L : List (Nat × List MaskInfo)), (L.map Prod.fst).Nodup → L.Nodup := by
            intro L
            induction L with
            | nil => intro _; exact List.nodup_nil
            | cons a t ihl =>
              intro hm; rw [List.map_cons, List.nodup_cons] at hm
              rw [List.nodup_cons]
              exact ⟨fun h => hm.1 (List.mem_map.mpr ⟨a, h, rfl⟩), ihl hm.2⟩
          exact hpair rem' hnd'
        -- Show `pickMinRow` splits `rem'` into a permutation of `(r, c) :: others`
        have hperm : ∀ (L : List (Nat × List MaskInfo)) (b : Nat × List MaskInfo) (o : List (Nat × List MaskInfo)),
            pickMinRow L = some (b, o) → (L.map Prod.fst).Nodup →
            (∀ q ∈ o, q.1 ≠ b.1) ∧ (o.map Prod.fst).Nodup := by
          intro L
          induction L with
          | nil => intro _ _ h; cases h
          | cons a t ihp =>
            intro b o h hnda
            cases t with
            | nil =>
              simp only [pickMinRow, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp
            | cons a2 t2 =>
              simp only [pickMinRow] at h
              cases hrec2 : pickMinRow (a2 :: t2) with
              | none =>
                rw [hrec2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [List.map_cons, List.nodup_cons] at hnda
                exact ⟨fun q hq heq => hnda.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩), hnda.2⟩
              | some res2 =>
                rcases res2 with ⟨b2, o2⟩
                rw [hrec2] at h
                rw [List.map_cons, List.nodup_cons] at hnda
                by_cases hc : a.2.length ≤ b2.2.length
                · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨fun q hq heq => hnda.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩), hnda.2⟩
                · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨hne2, hnd2⟩ := ihp b2 o2 hrec2 hnda.2
                  obtain ⟨_, hiff2, _⟩ := pickMinRow_spec (a2 :: t2) b2 o2 hrec2
                  have hb2_in : b2 ∈ a2 :: t2 := (hiff2 b2).mpr (Or.inl rfl)
                  have hab2 : a.1 ≠ b2.1 := fun heq => hnda.1 (heq ▸ List.mem_map.mpr ⟨b2, hb2_in, rfl⟩)
                  refine ⟨fun q hq => ?_, ?_⟩
                  · rcases List.mem_cons.mp hq with rfl | hqo2
                    · exact hab2
                    · exact hne2 q hqo2
                  · rw [List.map_cons, List.nodup_cons]
                    refine ⟨fun ha_in => ?_, hnd2⟩
                    rcases List.mem_map.mp ha_in with ⟨q, hqo2, hqa⟩
                    have hq_in : q ∈ a2 :: t2 := (hiff2 q).mpr (Or.inr hqo2)
                    exact hnda.1 (hqa ▸ List.mem_map.mpr ⟨q, hq_in, rfl⟩)
        exact hperm rem' (r, c) others hpick hnd'
      have hsum_rem' : sumRowPopsList A rem' = sumRowPopsList A (p0 :: rs0) := slackFilterRows_sum A slack (p0 :: rs0)
      have hpA := hpsum A
      dsimp only at hpA
      have hoth_le_max := sumRowPopsList_le_sumMaxPop others hoth_mem
      have hnotlt2 : ¬ (cur + (mkMaskInfo (rowMaskZ8 A r)).pop + sumMaxPopRows others < 27) := by
        dsimp only [mkMaskInfo]; omega
      rw [List.any_eq_true]
      refine ⟨mkMaskInfo (rowMaskZ8 A r), hrc_mem, ?_⟩
      simp only [hnotlt2, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      have hnext_mem := filterRemRows_mem hcf hr_lt others hoth_lt hoth_ne_and_nd.1 hoth_mem
      constructor
      · intro q hq
        have hqm := hnext_mem q hq
        cases hne2 : q.2 with
        | nil => rw [hne2] at hqm; cases hqm
        | cons _ _ => rfl
      · refine ih (filterRemRows r (mkMaskInfo (rowMaskZ8 A r)) others)
          (cur + (mkMaskInfo (rowMaskZ8 A r)).pop) ?_ ?_ ?_ hnext_mem ?_
        · rw [filterRemRows_len]
          have hlen_sf := slackFilterRows_len slack (p0 :: rs0)
          dsimp only [rem'] at holen hlen_sf
          simp only [List.length_cons] at hflen hlen_sf
          omega
        · intro q hq
          have hq_fst : q.1 ∈ others.map Prod.fst := by
            rw [← filterRemRows_map_fst r (mkMaskInfo (rowMaskZ8 A r)) others]
            exact List.mem_map.mpr ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq_fst with ⟨q0, hq0, hqeq⟩
          rw [← hqeq]; exact hoth_lt q0 hq0
        · rw [filterRemRows_map_fst]; exact hoth_ne_and_nd.2
        · rw [filterRemRows_sum]; dsimp only [mkMaskInfo]; omega

def initCandsZ8 (m0 : Nat) : List (Nat × List MaskInfo) :=
  let r0 := orbitRank8 m0
  let x0 := mkMaskInfo m0
  let pool := ((List.range 256).filter (fun m => orbitRank8 m ≤ r0)).map mkMaskInfo
  [1, 2, 3, 4, 5, 6, 7].map (fun r =>
    (r, pool.filter (fun y => compatInfo r (8 - r) x0 y)))

/-! Split the 15 canonical orbit pure-kernel refutations into fast parallelizable checks (`≤ 189k` compat calls each). -/

private theorem check_orbits_rank_15_to_7 :
    [255, 127, 95, 119, 63, 87, 31, 47, 55].all (fun m0 => !hasSum27Z8 7 (pop8 m0) (initCandsZ8 m0)) = true := by
  decide +kernel

private theorem check_orbit_85 : hasSum27Z8 7 (pop8 85) (initCandsZ8 85) = false := by decide +kernel
private theorem check_orbit_39 : hasSum27Z8 7 (pop8 39) (initCandsZ8 39) = false := by decide +kernel
private theorem check_orbit_51 : hasSum27Z8 7 (pop8 51) (initCandsZ8 51) = false := by decide +kernel
private theorem check_orbit_15 : hasSum27Z8 7 (pop8 15) (initCandsZ8 15) = false := by decide +kernel
private theorem check_orbit_23 : hasSum27Z8 7 (pop8 23) (initCandsZ8 23) = false := by decide +kernel
private theorem check_orbit_27 : hasSum27Z8 7 (pop8 27) (initCandsZ8 27) = false := by decide +kernel

private theorem check_all_canon_orbits_z8 :
    ∀ m0 ∈ canonRepsZ8, hasSum27Z8 7 (pop8 m0) (initCandsZ8 m0) = false := by
  have htop := check_orbits_rank_15_to_7
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true'] at htop
  intro m0 hm0
  unfold canonRepsZ8 at hm0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact htop 255 (by simp)
  · exact htop 127 (by simp)
  · exact htop 95 (by simp)
  · exact htop 119 (by simp)
  · exact htop 63 (by simp)
  · exact htop 87 (by simp)
  · exact htop 31 (by simp)
  · exact htop 47 (by simp)
  · exact htop 55 (by simp)
  · exact check_orbit_85
  · exact check_orbit_39
  · exact check_orbit_51
  · exact check_orbit_15
  · exact check_orbit_23
  · exact check_orbit_27

/-- **CROWN THEOREM 6.1 (`P06` / `S1` / `M19`): WORLD-FIRST PURE-KERNEL EXACT 2D CORNERS `c₂(ℤ/8ℤ) = 26`!** -/
theorem exact_c2_z8_eq_26 :
    (IsCornerFreeZ8 witC2Z8 ∧ countN witC2Z8 64 = 26) ∧
    (∀ A : Nat → Bool, IsCornerFreeZ8 A → countN A 64 ≤ 26) := by
  refine ⟨⟨isCornerFreeZ8_of_check (by decide +kernel), by decide +kernel⟩, ?_⟩
  intro A hcf
  by_cases hle : countN A 64 ≤ 26
  · exact hle
  · exfalso
    have hge27 : 27 ≤ countN A 64 := by omega
    have hsum := pop8_rowMaskZ8_sum A
    -- Find row `rx < 8` maximizing `orbitRank8 (rowMaskZ8 A r)`!
    have hex_max : ∀ (f : Nat → Nat) (n : Nat), 0 < n → ∃ rx < n, ∀ r < n, f r ≤ f rx := by
      intro f n
      induction n with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        cases k with
        | zero => exact ⟨0, by decide, fun r hr => by have hr0 : r = 0 := (by omega); subst hr0; exact Nat.le_refl _⟩
        | succ k' =>
          obtain ⟨rx, hrx, hle'⟩ := ih (by omega)
          by_cases hcmp : f rx ≤ f (k' + 1)
          · refine ⟨k' + 1, by omega, fun r hr => ?_⟩
            by_cases hrk : r = k' + 1
            · subst hrk; exact Nat.le_refl _
            · exact Nat.le_trans (hle' r (by omega)) hcmp
          · refine ⟨rx, by omega, fun r hr => ?_⟩
            by_cases hrk : r = k' + 1
            · subst hrk; omega
            · exact hle' r (by omega)
    obtain ⟨rx, hrx, hmax⟩ := hex_max (fun r => orbitRank8 (rowMaskZ8 A r)) 8 (by decide)
    -- At least one row has pop8 ≥ 4 (since 8 * 3 = 24 < 27), so `orbitRank8 (rowMaskZ8 A rx) ≥ 1`.
    have hrx_pos : 1 ≤ orbitRank8 (rowMaskZ8 A rx) := by
      by_cases h0 : 4 ≤ pop8 (rowMaskZ8 A 0)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 0) h0) (hmax 0 (by decide))
      by_cases h1 : 4 ≤ pop8 (rowMaskZ8 A 1)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 1) h1) (hmax 1 (by decide))
      by_cases h2 : 4 ≤ pop8 (rowMaskZ8 A 2)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 2) h2) (hmax 2 (by decide))
      by_cases h3 : 4 ≤ pop8 (rowMaskZ8 A 3)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 3) h3) (hmax 3 (by decide))
      by_cases h4 : 4 ≤ pop8 (rowMaskZ8 A 4)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 4) h4) (hmax 4 (by decide))
      by_cases h5 : 4 ≤ pop8 (rowMaskZ8 A 5)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 5) h5) (hmax 5 (by decide))
      by_cases h6 : 4 ≤ pop8 (rowMaskZ8 A 6)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 6) h6) (hmax 6 (by decide))
      by_cases h7 : 4 ≤ pop8 (rowMaskZ8 A 7)
      · exact Nat.le_trans (orbitRank_pos_of_pop4 (rowMaskZ8_lt A 7) h7) (hmax 7 (by decide))
      omega
    obtain ⟨a, by_, ha, hby, hrep⟩ := orbitRank_exists_canon (rowMaskZ8_lt A rx) hrx_pos
    let B := affineZ8 A a rx by_
    have ⟨hBcf, hBcnt⟩ := affineZ8_preserves A hcf a rx by_ ha hrx hby
    have hB0 : rowMaskZ8 B 0 = affineMask8 a by_ (rowMaskZ8 A rx) := by
      have h0 := rowMaskZ8_affine_row A a rx by_ 0 (by decide) hby
      rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hrx] at h0
      exact h0
    have hB_rank_le : ∀ r < 8, orbitRank8 (rowMaskZ8 B r) ≤ orbitRank8 (rowMaskZ8 B 0) := by
      intro r hr
      rw [rowMaskZ8_affine_row A a rx by_ r hr hby, hB0,
          orbitRank_affine_inv (rowMaskZ8_lt A _) ha hby,
          orbitRank_affine_inv (rowMaskZ8_lt A rx) ha hby]
      exact hmax _ (Nat.mod_lt _ (by decide))
    let rem0 := initCandsZ8 (rowMaskZ8 B 0)
    have hrem0_len : rem0.length ≤ 7 := by simp [rem0, initCandsZ8]
    have hrem0_lt : ∀ p ∈ rem0, p.1 < 8 := by
      intro p hp
      simp only [rem0, initCandsZ8, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨r, hr, rfl⟩
      dsimp only
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hrem0_nd : (rem0.map Prod.fst).Nodup := by
      have hmap : rem0.map Prod.fst = [1, 2, 3, 4, 5, 6, 7] := rfl
      rw [hmap]; decide
    have hrem0_mem : ∀ p ∈ rem0, mkMaskInfo (rowMaskZ8 B p.1) ∈ p.2 := by
      intro p hp
      simp only [rem0, initCandsZ8, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨r, hr, rfl⟩
      rw [List.mem_filter]
      have hr_lt : r < 8 ∧ 1 ≤ r := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine ⟨?_, ?_⟩
      · refine List.mem_map.mpr ⟨rowMaskZ8 B r, ?_, rfl⟩
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨rowMaskZ8_lt B r, hB_rank_le r hr_lt.1⟩
      · unfold compatInfo
        rw [mkMaskInfo_forb _ r hr_lt.2 hr_lt.1,
            mkMaskInfo_forb _ (8 - r) (by omega) (by omega),
            Bool.and_eq_true]
        have h1 := compatZ8Fast_of_cornerFree hBcf (r1 := 0) (r2 := r) (by decide) hr_lt.1 (by omega)
        have h2 := compatZ8Fast_of_cornerFree hBcf (r1 := r) (r2 := 0) hr_lt.1 (by decide) (by omega)
        have hm1 : (r + 8 - 0) % 8 = r := by
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt.1]
        have hm2 : (0 + 8 - r) % 8 = 8 - r := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hm1] at h1; rw [hm2] at h2
        exact ⟨h1, h2⟩
    have hrem0_sum : 27 ≤ pop8 (rowMaskZ8 B 0) + sumRowPopsList B rem0 := by
      have hsr : sumRowPopsList B rem0 =
          pop8 (rowMaskZ8 B 1) + pop8 (rowMaskZ8 B 2) + pop8 (rowMaskZ8 B 3) +
          pop8 (rowMaskZ8 B 4) + pop8 (rowMaskZ8 B 5) + pop8 (rowMaskZ8 B 6) +
          pop8 (rowMaskZ8 B 7) := by
        simp [rem0, initCandsZ8, sumRowPopsList]; omega
      have hBsum := pop8_rowMaskZ8_sum B
      rw [hsr]
      dsimp only [B] at hBsum ⊢
      omega
    have htrue := hasSum27Z8_sound hBcf 7 rem0 (pop8 (rowMaskZ8 B 0))
      hrem0_len hrem0_lt hrem0_nd hrem0_mem hrem0_sum
    have hfalse := check_all_canon_orbits_z8 (rowMaskZ8 B 0) (hB0 ▸ hrep)
    dsimp only [rem0] at htrue
    rw [hfalse] at htrue
    cases htrue

/-! ### Part 4: Independent 42-Point 3D Corners `(ℤ/4ℤ)³` Witness Cross-Checking `0TH-2026-085` -/

def Is3DCornerFreeZ4 (A : Nat → Bool) : Prop :=
  ∀ x y z d : Nat, x < 4 → y < 4 → z < 4 → 1 ≤ d → d < 4 →
    ¬ (A (16 * x + 4 * y + z) = true ∧
       A (16 * ((x + d) % 4) + 4 * y + z) = true ∧
       A (16 * x + 4 * ((y + d) % 4) + z) = true ∧
       A (16 * x + 4 * y + (z + d) % 4) = true)

def witC3Z4List : List Nat :=
  [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 24, 26, 27, 29, 30,
   32, 33, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 52, 55, 57, 58, 60, 62, 63]

def witC3Z4 (v : Nat) : Bool := witC3Z4List.contains v

def check3DCornerFreeZ4 (A : Nat → Bool) : Bool :=
  (List.range 4).all (fun x =>
    (List.range 4).all (fun y =>
      (List.range 4).all (fun z =>
        (List.range 3).all (fun k =>
          let d := k + 1
          !(A (16 * x + 4 * y + z) &&
            A (16 * ((x + d) % 4) + 4 * y + z) &&
            A (16 * x + 4 * ((y + d) % 4) + z) &&
            A (16 * x + 4 * y + (z + d) % 4))))))

theorem is3DCornerFreeZ4_of_check {A : Nat → Bool} (h : check3DCornerFreeZ4 A = true) :
    Is3DCornerFreeZ4 A := by
  intro x y z d hx hy hz hd1 hd4 ⟨h1, h2, h3, h4⟩
  unfold check3DCornerFreeZ4 at h
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  have hcur := h x hx y hy z hz (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega, h1, h2, h3, h4] at hcur
  simp at hcur

/-- Independent 42-point 3D corner-free witness in `(ℤ/4ℤ)³` (cross-checking `0TH-2026-085`'s exact `c₃(ℤ/4ℤ) = 42`). -/
theorem corners3d_z4_witness_42 :
    Is3DCornerFreeZ4 witC3Z4 ∧ countN witC3Z4 64 = 42 :=
  ⟨is3DCornerFreeZ4_of_check (by decide +kernel), by decide +kernel⟩

end Frontier85.P06
