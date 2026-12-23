/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

FRONTIER85 — PILLAR 4 (`F04`, `F14 / S2`):
UNIVERSAL FINITE-ABELIAN CROOT–SISASK `L^(2m)` ALMOST-PERIODICITY THEOREM,
EXACT `L²` AND `L⁴` MARCINKIEWICZ–ZYGMUND MOMENT IDENTITIES,
AND KELLEY–MEKA `L^(2m)` CONVOLUTION–ENERGY BRIDGE.

Crown Theorems (ALL proved unconditionally over EVERY `G : FinAbGroup N`, EVERY `m ≥ 1`,
EVERY `k ≥ 1`, in pure `Int` / `Nat` with ZERO floats and ZERO Mathlib):
  1. `nat_chebyshev_pow_add`: Pure-`Nat` Chebyshev/power-mean lemma
       `(∑_{a ∈ L} x(a)^c) * (∑_{a ∈ L} x(a)^d) ≤ L.length * ∑_{a ∈ L} x(a)^(c + d)`.
  2. `zero_mean_L2_exact`: Exact `L²` variance identity for `k` i.i.d. samples of any zero-mean `h`:
       `∑_{a ∈ L^k} (∑_i h(a_i))² = k * |L|^(k-1) * ∑_{a ∈ L} h(a)²`.
  3. `zero_mean_L4_exact`: Exact `L⁴` Marcinkiewicz–Zygmund identity:
       `∑_{a ∈ L^k} (∑_i h(a_i))⁴ = k * |L|^(k-1) * ∑ h⁴ + 3 * k * (k - 1) * |L|^(k-2) * (∑ h²)²`,
       and sharp corollary `≤ k * (3*k - 2) * |L|^(k-1) * ∑ h⁴`.
  4. `zero_mean_L2m_moment_bound`: Universal all-`m`, all-`k` zero-singleton `L^(2m)` bound:
       `∑_{a ∈ L^k} (∑_i h(a_i))^(2m) ≤ m^(2m) * k^m * |L|^(k-1) * ∑_{a ∈ L} h(a)^(2m)`.
  5. `croot_sisask_L2m_sampling`: Universal finite-abelian `L^(2m)` empirical convolution sampling bound:
       `∑_{a ∈ A^k} ∑_{x ∈ G} (|A| * ∑_i f(x - a_i) - k * (A * f)(x))^(2m) ≤ (2*m)^(2*m) * k^m * |A|^(k + 2*m) * ∑_x f(x)^(2m)`.
  6. `croot_sisask_almost_periodicity_L2m` (**CROWN THEOREM 4.1**):
       For EVERY finite abelian group `G`, EVERY nonempty `A, S ⊆ G`, EVERY `f : Fin N → Int`,
       EVERY `m ≥ 1`, and EVERY `k ≥ 1`, there exists `X ⊆ S` with
         `2 * card (sumset G A S) ^ k * card X ≥ card A ^ k * card S`
       such that for EVERY shift `t ∈ X - X` (hence `t ∈ S - S`),
         `∑_{x ∈ G} (k * (A * f)(x - t) - k * (A * f)(x))^(2m) ≤ 2 * (4*m)^(2*m) * k^m * (card A)^(2*m) * ∑_{x ∈ G} f(x)^(2m)`.
  7. `kelley_meka_L2m_energy_bridge` (**CROWN THEOREM 4.2**):
       For EVERY finite abelian group `G`, EVERY nonempty `A, B ⊆ G`, and EVERY `m ≥ 1`,
         `(card A * card B)^(2m) ≤ card (sumset G A B)^(2m - 1) * ∑_{x ∈ G} (A * 1_B)(x)^(2m)`.

Credit: E. Croot & O. Sisask (2010, *Annals of Mathematics* 171(1):591–607);
Z. Kelley & R. Meka (2023, FOCS 2023, arXiv:2302.05537).
Formalized from scratch in zero-Mathlib Lean 4.36.0.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import Frontier85.P01_KneserAdditiveCore

namespace Frontier85.P04

open Frontier85.Kneser

/-! ### Section 1: Pure `Int` and `Nat` Finite Sums and Products over Lists -/

def intSum {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | a :: t => f a + intSum t f

def natSum {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 0
  | a :: t => f a + natSum t f

def intProd {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 1
  | a :: t => f a * intProd t f

def natProd {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 1
  | a :: t => f a * natProd t f

theorem intSum_nil {α : Type} (f : α → Int) : intSum [] f = 0 := rfl
theorem intSum_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    intSum (a :: t) f = f a + intSum t f := rfl

theorem natSum_nil {α : Type} (f : α → Nat) : natSum [] f = 0 := rfl
theorem natSum_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    natSum (a :: t) f = f a + natSum t f := rfl

theorem intProd_nil {α : Type} (f : α → Int) : intProd [] f = 1 := rfl
theorem intProd_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    intProd (a :: t) f = f a * intProd t f := rfl

theorem natProd_nil {α : Type} (f : α → Nat) : natProd [] f = 1 := rfl
theorem natProd_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    natProd (a :: t) f = f a * natProd t f := rfl

theorem intSum_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ a ∈ L, f a = g a) :
    intSum L f = intSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [intSum_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem natSum_congr {α : Type} (L : List α) (f g : α → Nat) (h : ∀ a ∈ L, f a = g a) :
    natSum L f = natSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [natSum_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem intProd_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ a ∈ L, f a = g a) :
    intProd L f = intProd L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [intProd_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem natProd_congr {α : Type} (L : List α) (f g : α → Nat) (h : ∀ a ∈ L, f a = g a) :
    natProd L f = natProd L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [natProd_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem intSum_add {α : Type} (L : List α) (f g : α → Int) :
    intSum L (fun a => f a + g a) = intSum L f + intSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [intSum_cons, ih]; omega

theorem intSum_sub {α : Type} (L : List α) (f g : α → Int) :
    intSum L (fun a => f a - g a) = intSum L f - intSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [intSum_cons, ih]; omega

theorem intSum_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    intSum L (fun a => c * f a) = c * intSum L f := by
  induction L with
  | nil => simp [intSum]
  | cons a t ih => simp only [intSum_cons, ih, Int.mul_add]

theorem intSum_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    intSum L (fun a => f a * c) = intSum L f * c := by
  induction L with
  | nil => simp [intSum]
  | cons a t ih => simp only [intSum_cons, ih, Int.add_mul]

theorem intSum_const {α : Type} (L : List α) (c : Int) :
    intSum L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [intSum]
  | cons a t ih =>
    simp only [intSum_cons, ih, List.length_cons]
    have h1 : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul, Int.add_comm]

theorem intSum_zero {α : Type} (L : List α) : intSum L (fun _ => 0) = 0 := by
  rw [intSum_const, Int.mul_zero]

theorem intSum_append {α : Type} (L₁ L₂ : List α) (f : α → Int) :
    intSum (L₁ ++ L₂) f = intSum L₁ f + intSum L₂ f := by
  induction L₁ with
  | nil => simp [intSum]
  | cons a t ih => simp only [List.cons_append, intSum_cons, ih]; omega

theorem intSum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Int) :
    intSum L₁ (fun a => intSum L₂ (fun b => f a b)) =
    intSum L₂ (fun b => intSum L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil => simp [intSum, intSum_zero]
  | cons a t ih => simp only [intSum_cons, ih, intSum_add]

theorem intSum_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    intSum (L.map g) f = intSum L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, intSum_cons, ih]

theorem intSum_le {α : Type} (L : List α) (f g : α → Int) (h : ∀ a ∈ L, f a ≤ g a) :
    intSum L f ≤ intSum L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [intSum_cons]; omega

theorem intSum_nonneg {α : Type} (L : List α) (f : α → Int) (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ intSum L f := by
  rw [← intSum_zero L]; exact intSum_le L _ _ h

theorem intSum_natCast {α : Type} (L : List α) (f : α → Nat) :
    intSum L (fun a => (f a : Int)) = (natSum L f : Int) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [intSum_cons, natSum_cons, ih]; omega

theorem intSum_filter_add {α : Type} (L : List α) (P : α → Bool) (f : α → Int) :
    intSum (L.filter P) f + intSum (L.filter (fun a => !P a)) f = intSum L f := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, intSum_cons]
    cases P a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, intSum_cons] <;> omega

theorem intProd_eq_zero_of_mem {α : Type} (L : List α) (f : α → Int) (a : α) (ha : a ∈ L) (h0 : f a = 0) :
    intProd L f = 0 := by
  induction L with
  | nil => cases ha
  | cons x t ih =>
    simp only [intProd_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · rw [h0, Int.zero_mul]
    · rw [ih ht, Int.mul_zero]

theorem intProd_natAbs {α : Type} (L : List α) (f : α → Int) :
    (intProd L f).natAbs = natProd L (fun a => (f a).natAbs) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [intProd_cons, natProd_cons, Int.natAbs_mul, ih]

theorem intProd_le_natProd_natAbs {α : Type} (L : List α) (f : α → Int) :
    intProd L f ≤ (natProd L (fun a => (f a).natAbs) : Int) := by
  rw [← intProd_natAbs]
  cases intProd L f <;> simp <;> omega

theorem natProd_le {α : Type} (L : List α) (f g : α → Nat) (h : ∀ a ∈ L, f a ≤ g a) :
    natProd L f ≤ natProd L g := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons a t ih =>
    simp only [natProd_cons]
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem natProd_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    natProd (L.map g) f = natProd L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, natProd_cons, ih]

theorem natSum_le {α : Type} (L : List α) (f g : α → Nat) (h : ∀ a ∈ L, f a ≤ g a) :
    natSum L f ≤ natSum L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [natSum_cons]; omega

theorem natSum_add {α : Type} (L : List α) (f g : α → Nat) :
    natSum L (fun a => f a + g a) = natSum L f + natSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [natSum_cons, ih]; omega

theorem natSum_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    natSum L (fun a => c * f a) = c * natSum L f := by
  induction L with
  | nil => simp [natSum]
  | cons a t ih => simp only [natSum_cons, ih, Nat.mul_add]

theorem natSum_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    natSum L (fun a => f a * c) = natSum L f * c := by
  induction L with
  | nil => simp [natSum]
  | cons a t ih => simp only [natSum_cons, ih, Nat.add_mul]

theorem natSum_const {α : Type} (L : List α) (c : Nat) :
    natSum L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [natSum]
  | cons a t ih => simp only [natSum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem natSum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Nat) :
    natSum L₁ (fun a => natSum L₂ (fun b => f a b)) =
    natSum L₂ (fun b => natSum L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil =>
    simp only [natSum_nil]
    symm; rw [natSum_congr L₂ _ (fun _ => 0) (fun _ _ => rfl), natSum_const, Nat.mul_zero]
  | cons a t ih => simp only [natSum_cons, ih, natSum_add]

theorem intSum_perm_eq {α : Type} [DecidableEq α] (L₁ L₂ : List α)
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) (f : α → Int) :
    intSum L₁ f = intSum L₂ f := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b _ => exfalso; exact absurd ((heq b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ L₂ := (heq a).mp (List.mem_cons_self ..)
    have hsplit : ∀ (M : List α), a ∈ M → M.Nodup → intSum M f = f a + intSum (M.erase a) f := by
      intro M hm hnd; induction M with
      | nil => cases hm
      | cons x r ihr =>
        rw [List.nodup_cons] at hnd
        simp only [intSum_cons]
        by_cases hxa : x = a
        · subst hxa; simp only [List.erase_cons_head]
        · have hne : (x == a) = false := beq_false_of_ne hxa
          rw [List.erase_cons_tail (by simp [hne])]
          simp only [intSum_cons]
          have hmr : a ∈ r := by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact absurd rfl hxa
            · exact hr
          have := ihr hmr hnd.2; omega
    rw [hsplit L₂ ha2 h2, intSum_cons]
    have hnd_er : (L₂.erase a).Nodup := List.Nodup.erase a h2
    have heq' : ∀ x, x ∈ t ↔ x ∈ L₂.erase a := by
      intro x; constructor
      · intro hx
        have hne : x ≠ a := fun h => by subst h; exact h1.1 hx
        exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun h => by subst h; exact List.Nodup.not_mem_erase h2 hx
        have hm := (heq x).mpr (List.mem_of_mem_erase hx)
        rcases List.mem_cons.mp hm with rfl | ht
        · exact absurd rfl hne
        · exact ht
    rw [ih (L₂.erase a) h1.2 hnd_er heq']

theorem intSum_group_translate {N : Nat} (G : FinAbGroup N) (s : Fin N) (f : Fin N → Int) :
    intSum (List.finRange N) (fun x => f (G.sub x s)) = intSum (List.finRange N) f := by
  let g : Fin N → Fin N := fun x => G.sub x s
  have hginj : ∀ x y : Fin N, g x = g y → x = y := by
    intro x y h
    have h1 := congrArg (fun z => G.add z s) h
    simp only [g, G.sub_add_cancel] at h1; exact h1
  have hnd : ((List.finRange N).map g).Nodup := by
    have haux : ∀ L : List (Fin N), L.Nodup → (L.map g).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq := hginj b a hba; subst heq; exact hL.1 hb
    exact haux (List.finRange N) (List.nodup_finRange N)
  have hsurj : ∀ y : Fin N, y ∈ (List.finRange N).map g := by
    intro y; rw [List.mem_map]
    exact ⟨G.add y s, List.mem_finRange _, G.add_sub_cancel y s⟩
  rw [← intSum_map (List.finRange N) g f]
  exact intSum_perm_eq _ _ hnd (List.nodup_finRange N) (fun y => ⟨fun _ => List.mem_finRange y, fun _ => hsurj y⟩) f

theorem intSum_group_add_translate {N : Nat} (G : FinAbGroup N) (s : Fin N) (f : Fin N → Int) :
    intSum (List.finRange N) (fun x => f (G.add x s)) = intSum (List.finRange N) f := by
  have h := intSum_group_translate G (G.neg s) f
  have hcongr : ∀ x ∈ List.finRange N, f (G.sub x (G.neg s)) = f (G.add x s) := by
    intro x _; unfold FinAbGroup.sub; rw [G.neg_neg]
  rw [intSum_congr _ _ _ hcongr] at h; exact h

/-! ### Section 2: Pure-`Nat` Chebyshev Power-Mean, Hölder, Jensen & Even-Power Convexity -/

theorem nat_pow_rearrange (a b c d : Nat) :
    a ^ c * b ^ d + b ^ c * a ^ d ≤ a ^ (c + d) + b ^ (c + d) := by
  have hle_case : ∀ x y : Nat, x ≤ y → x ^ c * y ^ d + y ^ c * x ^ d ≤ x ^ (c + d) + y ^ (c + d) := by
    intro x y hxy
    have hxc : x ^ c ≤ y ^ c := Nat.pow_le_pow_left hxy c
    have hxd : x ^ d ≤ y ^ d := Nat.pow_le_pow_left hxy d
    have hint : (((y ^ c : Nat) : Int) - ((x ^ c : Nat) : Int)) * (((y ^ d : Nat) : Int) - ((x ^ d : Nat) : Int)) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have hexp : (((y ^ c : Nat) : Int) - ((x ^ c : Nat) : Int)) * (((y ^ d : Nat) : Int) - ((x ^ d : Nat) : Int)) =
        ((y ^ c : Nat) : Int) * ((y ^ d : Nat) : Int) + ((x ^ c : Nat) : Int) * ((x ^ d : Nat) : Int) -
        (((x ^ c : Nat) : Int) * ((y ^ d : Nat) : Int) + ((y ^ c : Nat) : Int) * ((x ^ d : Nat) : Int)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h1 : ((x ^ c : Nat) : Int) * ((y ^ d : Nat) : Int) + ((y ^ c : Nat) : Int) * ((x ^ d : Nat) : Int) ≤
        ((x ^ c : Nat) : Int) * ((x ^ d : Nat) : Int) + ((y ^ c : Nat) : Int) * ((y ^ d : Nat) : Int) := by omega
    rw [Nat.pow_add, Nat.pow_add]
    have hL : ((x ^ c * y ^ d + y ^ c * x ^ d : Nat) : Int) =
        ((x ^ c : Nat) : Int) * ((y ^ d : Nat) : Int) + ((y ^ c : Nat) : Int) * ((x ^ d : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    have hR : ((x ^ c * x ^ d + y ^ c * y ^ d : Nat) : Int) =
        ((x ^ c : Nat) : Int) * ((x ^ d : Nat) : Int) + ((y ^ c : Nat) : Int) * ((y ^ d : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    exact Int.ofNat_le.mp (by rw [hL, hR]; exact h1)
  by_cases hab : a ≤ b
  · exact hle_case a b hab
  · have h := hle_case b a (by omega); omega

/-- **PURE-`Nat` CHEBYSHEV POWER-MEAN LEMMA:**
    `(∑_{a ∈ L} x(a)^c) * (∑_{a ∈ L} x(a)^d) ≤ L.length * ∑_{a ∈ L} x(a)^(c + d)`. -/
theorem nat_chebyshev_pow_add {α : Type} (L : List α) (x : α → Nat) (c d : Nat) :
    natSum L (fun a => x a ^ c) * natSum L (fun a => x a ^ d) ≤
    L.length * natSum L (fun a => x a ^ (c + d)) := by
  have h2 : 2 * (natSum L (fun a => x a ^ c) * natSum L (fun a => x a ^ d)) ≤
      2 * (L.length * natSum L (fun a => x a ^ (c + d))) := by
    have hlhs : 2 * (natSum L (fun a => x a ^ c) * natSum L (fun a => x a ^ d)) =
        natSum L (fun a => natSum L (fun b => x a ^ c * x b ^ d + x b ^ c * x a ^ d)) := by
      have h1 : natSum L (fun a => natSum L (fun b => x a ^ c * x b ^ d)) =
          natSum L (fun a => x a ^ c) * natSum L (fun b => x b ^ d) := by
        rw [natSum_congr L _ (fun a => x a ^ c * natSum L (fun b => x b ^ d))
              (fun a _ => natSum_mul_left L (x a ^ c) _), natSum_mul_right]
      have h2' : natSum L (fun a => natSum L (fun b => x b ^ c * x a ^ d)) =
          natSum L (fun b => x b ^ c) * natSum L (fun a => x a ^ d) := by
        rw [natSum_swap]
        rw [natSum_congr L _ (fun b => x b ^ c * natSum L (fun a => x a ^ d))
              (fun b _ => natSum_mul_left L (x b ^ c) _), natSum_mul_right]
      rw [natSum_congr L _ (fun a => natSum L (fun b => x a ^ c * x b ^ d) + natSum L (fun b => x b ^ c * x a ^ d))
            (fun a _ => natSum_add L _ _), natSum_add, h1, h2']
      omega
    have hrhs : 2 * (L.length * natSum L (fun a => x a ^ (c + d))) =
        natSum L (fun a => natSum L (fun b => x a ^ (c + d) + x b ^ (c + d))) := by
      rw [natSum_congr L _ (fun a => natSum L (fun _ => x a ^ (c + d)) + natSum L (fun b => x b ^ (c + d)))
            (fun a _ => natSum_add L _ _), natSum_add]
      rw [natSum_congr L _ (fun a => L.length * x a ^ (c + d)) (fun a _ => natSum_const L _),
          natSum_mul_left, natSum_const]
      omega
    rw [hlhs, hrhs]
    exact natSum_le L _ _ (fun a _ => natSum_le L _ _ (fun b _ => nat_pow_rearrange (x a) (x b) c d))
  omega

/-- **ITERATED PURE-`Nat` HÖLDER PRODUCT INEQUALITY:**
    `∏_{c ∈ cs} (∑_{a ∈ L} x(a)^c) ≤ L.length ^ (cs.length - 1) * ∑_{a ∈ L} x(a)^(cs.sum)` for `cs ≠ []`. -/
theorem nat_holder_list_prod {α : Type} (L : List α) (x : α → Nat) :
    ∀ (cs : List Nat), cs ≠ [] →
      natProd cs (fun c => natSum L (fun a => x a ^ c)) ≤
      L.length ^ (cs.length - 1) * natSum L (fun a => x a ^ cs.sum) := by
  intro cs; induction cs with
  | nil => intro h; exact absurd rfl h
  | cons c t ih =>
    intro _
    cases t with
    | nil =>
      simp only [natProd, List.length_cons, List.length_nil, Nat.sub_self, Nat.pow_zero,
        Nat.one_mul, Nat.mul_one, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Nat.le_refl _
    | cons d r =>
      have hne : d :: r ≠ [] := by simp
      have hrec := ih hne
      simp only [natProd, List.length_cons, List.sum_cons] at hrec ⊢
      have hstep1 : natSum L (fun a => x a ^ c) *
          (natSum L (fun a => x a ^ d) * natProd r (fun e => natSum L (fun a => x a ^ e))) ≤
          natSum L (fun a => x a ^ c) *
          (L.length ^ r.length * natSum L (fun a => x a ^ (d + r.sum))) :=
        Nat.mul_le_mul_left _ hrec
      have hcheb := nat_chebyshev_pow_add L x c (d + r.sum)
      have hstep2 : natSum L (fun a => x a ^ c) *
          (L.length ^ r.length * natSum L (fun a => x a ^ (d + r.sum))) =
          L.length ^ r.length * (natSum L (fun a => x a ^ c) * natSum L (fun a => x a ^ (d + r.sum))) := by
        rw [Nat.mul_left_comm]
      have hstep3 : L.length ^ r.length * (L.length * natSum L (fun a => x a ^ (c + (d + r.sum)))) =
          L.length ^ (r.length + 1) * natSum L (fun a => x a ^ (c + (d + r.sum))) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hle2 := Nat.mul_le_mul_left (L.length ^ r.length) hcheb
      exact Nat.le_trans hstep1 (by rw [hstep2]; exact Nat.le_trans hle2 (by rw [hstep3]; exact Nat.le_refl _))

/-- Pure-`Nat` discrete Jensen inequality: `(∑_{a ∈ L} x(a))^p ≤ L.length^(p - 1) * ∑_{a ∈ L} x(a)^p` for `p ≥ 1`. -/
theorem nat_jensen_pow {α : Type} (L : List α) (x : α → Nat) :
    ∀ p : Nat, 1 ≤ p →
      (natSum L x) ^ p ≤ L.length ^ (p - 1) * natSum L (fun a => x a ^ p) := by
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simp
    | succ q =>
      have hrec := ih (by omega)
      simp only [Nat.add_sub_cancel] at hrec ⊢
      have h1 : (natSum L x) ^ (q + 2) = (natSum L x) ^ (q + 1) * natSum L x := Nat.pow_succ _ _
      rw [h1]
      have h2 := Nat.mul_le_mul_right (natSum L x) hrec
      have hcheb := nat_chebyshev_pow_add L x (q + 1) 1
      simp only [Nat.pow_one] at hcheb
      have h3 : L.length ^ q * natSum L (fun a => x a ^ (q + 1)) * natSum L x =
          L.length ^ q * (natSum L (fun a => x a ^ (q + 1)) * natSum L x) := Nat.mul_assoc _ _ _
      have h4 : L.length ^ q * (L.length * natSum L (fun a => x a ^ (q + 1 + 1))) =
          L.length ^ (q + 1) * natSum L (fun a => x a ^ (q + 2)) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans (Nat.mul_le_mul_left _ hcheb) (by rw [h4]; exact Nat.le_refl _))

theorem int_pow_two_mul_eq_natAbs (z : Int) (m : Nat) :
    z ^ (2 * m) = ((z.natAbs ^ (2 * m) : Nat) : Int) := by
  have hsq : z * z = ((z.natAbs * z.natAbs : Nat) : Int) := by
    cases z with
    | ofNat n => rw [Int.natCast_mul]; rfl
    | negSucc n =>
      show Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int)
      rw [Int.negSucc_mul_negSucc, Int.natCast_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, Int.pow_add, Nat.pow_add, Int.natCast_mul, ih]
    have hp2 : z ^ 2 = z * z := by rw [Int.pow_succ, Int.pow_one]
    have hnp2 : z.natAbs ^ 2 = z.natAbs * z.natAbs := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hp2, hnp2, hsq]

theorem int_pow_two_mul_nonneg (z : Int) (m : Nat) : 0 ≤ z ^ (2 * m) := by
  rw [int_pow_two_mul_eq_natAbs]; omega

theorem int_add_pow_two_mul_le (u v : Int) (m : Nat) (hm : 1 ≤ m) :
    (u + v) ^ (2 * m) ≤ ((2 ^ (2 * m - 1) : Nat) : Int) * (u ^ (2 * m) + v ^ (2 * m)) := by
  rw [int_pow_two_mul_eq_natAbs, int_pow_two_mul_eq_natAbs, int_pow_two_mul_eq_natAbs]
  have habs : (u + v).natAbs ≤ u.natAbs + v.natAbs := Int.natAbs_add_le u v
  have hpow : (u + v).natAbs ^ (2 * m) ≤ (u.natAbs + v.natAbs) ^ (2 * m) :=
    Nat.pow_le_pow_left habs (2 * m)
  have hj := nat_jensen_pow [u.natAbs, v.natAbs] id (2 * m) (by omega)
  simp only [natSum, List.length_cons, List.length_nil, id, Nat.add_zero] at hj
  have hnat : (u + v).natAbs ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (u.natAbs ^ (2 * m) + v.natAbs ^ (2 * m)) :=
    Nat.le_trans hpow hj
  rw [← Int.natCast_add, ← Int.natCast_mul]
  exact Int.ofNat_le.mpr hnat

theorem int_sub_pow_two_mul_le (u v : Int) (m : Nat) (hm : 1 ≤ m) :
    (u - v) ^ (2 * m) ≤ ((2 ^ (2 * m - 1) : Nat) : Int) * (u ^ (2 * m) + v ^ (2 * m)) := by
  have h := int_add_pow_two_mul_le u (-v) m hm
  have heq : u + -v = u - v := by omega
  have hneg : (-v) ^ (2 * m) = v ^ (2 * m) := by
    rw [int_pow_two_mul_eq_natAbs, int_pow_two_mul_eq_natAbs, Int.natAbs_neg]
  rw [heq, hneg] at h; exact h

theorem int_jensen_even_pow {α : Type} (L : List α) (h : α → Int) (m : Nat) (hm : 1 ≤ m) :
    (intSum L h) ^ (2 * m) ≤ ((L.length ^ (2 * m - 1) : Nat) : Int) * intSum L (fun a => h a ^ (2 * m)) := by
  have habs : (intSum L h).natAbs ≤ natSum L (fun a => (h a).natAbs) := by
    induction L with
    | nil => simp [intSum, natSum]
    | cons a t ih =>
      simp only [intSum_cons, natSum_cons]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hpow := Nat.pow_le_pow_left habs (2 * m)
  have hj := nat_jensen_pow L (fun a => (h a).natAbs) (2 * m) (by omega)
  have hnat := Nat.le_trans hpow hj
  rw [int_pow_two_mul_eq_natAbs]
  have hsum : intSum L (fun a => h a ^ (2 * m)) = (natSum L (fun a => (h a).natAbs ^ (2 * m)) : Int) := by
    rw [intSum_congr L _ (fun a => (((h a).natAbs ^ (2 * m) : Nat) : Int))
          (fun a _ => int_pow_two_mul_eq_natAbs (h a) m), intSum_natCast]
  rw [hsum, ← Int.natCast_mul]
  exact Int.ofNat_le.mpr hnat

theorem intSum_natAbs_le {α : Type} (L : List α) (f : α → Int) :
    (intSum L f).natAbs ≤ natSum L (fun a => (f a).natAbs) := by
  induction L with
  | nil => simp [intSum, natSum]
  | cons a t ih =>
    simp only [intSum_cons, natSum_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-! ### Section 3: Tuple Spaces `L^k` and Exact `L²`, `L³`, `L⁴` Moment Identities -/

def tuples {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => L.flatMap (fun a => (tuples L k).map (fun t => a :: t))

theorem tuples_length {α : Type} (L : List α) (k : Nat) :
    (tuples L k).length = L.length ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    simp only [tuples, List.length_flatMap]
    have hcongr : L.map (fun a => ((tuples L k).map (fun t => a :: t)).length) =
        L.map (fun _ => L.length ^ k) := by
      apply List.map_congr_left; intro a _; simp [ih]
    rw [hcongr]
    have hsum : ∀ (M : List α) (c : Nat), (M.map (fun _ => c)).sum = M.length * c := by
      intro M c; induction M with
      | nil => simp
      | cons _ t iht => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, iht]; omega
    rw [hsum, Nat.pow_succ, Nat.mul_comm]

theorem tuples_nodup {α : Type} {L : List α} (hnd : L.Nodup) (k : Nat) :
    (tuples L k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    unfold tuples
    have haux : ∀ (M : List α), M.Nodup → (M.flatMap (fun a => (tuples L k).map (fun t => a :: t))).Nodup := by
      intro M hM; induction M with
      | nil => simp
      | cons a r ihr =>
        rw [List.nodup_cons] at hM
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihr hM.2, ?_⟩
        · have hmap_nd : ∀ (T : List (List α)), T.Nodup → (T.map (fun t => a :: t)).Nodup := by
            intro T hT; induction T with
            | nil => simp
            | cons x ts iht =>
              rw [List.nodup_cons] at hT; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, iht hT.2⟩
              rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
              injection hyx with _ hyx'; subst hyx'; exact hT.1 hy
          exact hmap_nd _ ih
        · intro x hx y hy heq; subst heq
          rcases List.mem_map.mp hx with ⟨t₁, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨b, hb, hm⟩
          rcases List.mem_map.mp hm with ⟨t₂, _, hcons⟩
          injection hcons with hab _
          subst hab; exact hM.1 hb
    exact haux L hnd

theorem mem_tuples_iff {α : Type} (L : List α) :
    ∀ (k : Nat) (xs : List α), xs ∈ tuples L k ↔ xs.length = k ∧ ∀ a ∈ xs, a ∈ L := by
  intro k; induction k with
  | zero =>
    intro xs; simp only [tuples, List.mem_singleton]
    constructor
    · intro h; subst h; simp
    · intro ⟨hl, _⟩; cases xs with | nil => rfl | cons _ _ => simp at hl
  | succ k ih =>
    intro xs; simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      have ⟨htl, htm⟩ := (ih t).mp ht
      refine ⟨by simp [htl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact htm x hxt
    · intro ⟨hl, hm⟩
      cases xs with
      | nil => simp at hl
      | cons a t =>
        exact ⟨a, hm a (List.mem_cons_self ..), t,
          (ih t).mpr ⟨by simp at hl; omega, fun x hx => hm x (List.mem_cons_of_mem a hx)⟩, rfl⟩

theorem intSum_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Int) :
    intSum (L.flatMap g) f = intSum L (fun a => intSum (g a) f) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, intSum_append, intSum_cons, ih]

private theorem tuples_succ {α : Type} (L : List α) (k : Nat) :
    tuples L (k + 1) = L.flatMap (fun a => (tuples L k).map (fun t => a :: t)) := rfl

theorem intSum_tuples_succ {α : Type} (L : List α) (k : Nat) (F : List α → Int) :
    intSum (tuples L (k + 1)) F =
    intSum L (fun a => intSum (tuples L k) (fun t => F (a :: t))) := by
  rw [tuples_succ, intSum_flatMap]
  apply intSum_congr; intro a _; exact intSum_map (tuples L k) (fun t => a :: t) F

/-- **EXACT FIRST MOMENT:** `∑_{xs ∈ L^k} (∑ h) = 0` for zero-mean `h`. -/
theorem zero_mean_L1_exact {α : Type} (L : List α) (h : α → Int)
    (hzero : intSum L h = 0) (k : Nat) :
    intSum (tuples L k) (fun xs => intSum xs h) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [intSum_tuples_succ]
    have hstep : ∀ a ∈ L, intSum (tuples L k) (fun t => intSum (a :: t) h) = ((L.length ^ k : Nat) : Int) * h a := by
      intro a _
      have heq : intSum (tuples L k) (fun t => intSum (a :: t) h) =
          intSum (tuples L k) (fun t => h a + intSum t h) := rfl
      rw [heq, intSum_add, intSum_const, ih, Int.add_zero, tuples_length]
    rw [intSum_congr _ _ _ hstep, intSum_mul_left, hzero, Int.mul_zero]

/-- **EXACT `L²` VARIANCE IDENTITY (`m = 1`):**
    `∑_{xs ∈ L^k} (∑ h)² = k * |L|^(k - 1) * ∑ h²` for all zero-mean `h` and `k ≥ 1`. -/
theorem zero_mean_L2_exact {α : Type} (L : List α) (h : α → Int)
    (hzero : intSum L h = 0) (k : Nat) (hk : 1 ≤ k) :
    intSum (tuples L k) (fun xs => (intSum xs h) ^ 2) =
    (k : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [intSum_tuples_succ]
      simp [tuples, intSum]
    | succ k' =>
      have hrec := ih (by omega)
      rw [intSum_tuples_succ]
      have hinner : ∀ a ∈ L,
          intSum (tuples L (k' + 1)) (fun t => (intSum (a :: t) h) ^ 2) =
          ((L.length ^ (k' + 1) : Nat) : Int) * h a ^ 2 +
          intSum (tuples L (k' + 1)) (fun t => (intSum t h) ^ 2) := by
        intro a _
        have hexp : ∀ t, (intSum (a :: t) h) ^ 2 = h a ^ 2 + 2 * h a * intSum t h + (intSum t h) ^ 2 := by
          intro t
          have hp2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
          rw [intSum_cons, hp2, hp2, hp2, Int.add_mul, Int.mul_add, Int.mul_add,
              Int.mul_comm (intSum t h) (h a), Int.mul_assoc 2]
          omega
        rw [intSum_congr _ _ _ (fun t _ => hexp t), intSum_add, intSum_add,
            intSum_const, intSum_mul_left, zero_mean_L1_exact L h hzero, Int.mul_zero,
            Int.add_zero, tuples_length]
      rw [intSum_congr _ _ _ hinner, intSum_add, intSum_mul_left, intSum_const, hrec]
      simp only [Nat.add_sub_cancel]
      have hpow : ((L.length ^ (k' + 1) : Nat) : Int) = (L.length : Int) * ((L.length ^ k' : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
      have h1 : (L.length : Int) * (((k' + 1 : Nat) : Int) * ((L.length ^ k' : Nat) : Int) * intSum L (fun a => h a ^ 2)) =
          ((k' + 1 : Nat) : Int) * ((L.length ^ (k' + 1) : Nat) : Int) * intSum L (fun a => h a ^ 2) := by
        rw [hpow, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (L.length : Int) ((k' + 1 : Nat) : Int),
            Int.mul_assoc ((k' + 1 : Nat) : Int) (L.length : Int)]
      rw [h1]
      have h2 : ((k' + 2 : Nat) : Int) = 1 + ((k' + 1 : Nat) : Int) := by omega
      rw [h2, Int.add_mul, Int.add_mul, Int.one_mul]

/-- Elementary binomial 4th-power expansion in pure `Int`:
    `(u + v)⁴ = u⁴ + 4 u³ v + 6 u² v² + 4 u v³ + v⁴`. -/
theorem int_add_pow4 (u v : Int) :
    (u + v) ^ 4 = u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 + v ^ 4 := by
  have hp4 : ∀ x : Int, x ^ 4 = (x * x) * (x * x) := fun x => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  have hp3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hp2 : ∀ x : Int, x ^ 2 = x * x := fun x => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hp4 (u + v), hp4 u, hp4 v, hp3 u, hp3 v, hp2 u, hp2 v]
  have hsq : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  rw [hsq]
  have hmul : (u * u + 2 * (u * v) + v * v) * (u * u + 2 * (u * v) + v * v) =
      (u * u) * (u * u) + 4 * (u * u * u * v) + 6 * ((u * u) * (v * v)) +
      4 * (u * (v * v * v)) + (v * v) * (v * v) := by
    have h1 : (u * u) * (u * v) = u * u * u * v := (Int.mul_assoc (u * u) u v).symm
    have h2 : (u * v) * (u * u) = u * u * u * v := by
      rw [Int.mul_comm (u * v), ← Int.mul_assoc]
    have h3 : (u * v) * (u * v) = (u * u) * (v * v) := by
      rw [Int.mul_assoc, Int.mul_left_comm v u, ← Int.mul_assoc]
    have h4 : (v * v) * (u * u) = (u * u) * (v * v) := Int.mul_comm _ _
    have h5 : (u * v) * (v * v) = u * (v * v * v) := by rw [Int.mul_assoc, Int.mul_assoc]
    have h6 : (v * v) * (u * v) = u * (v * v * v) := by
      rw [Int.mul_comm (v * v), Int.mul_assoc, Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hm1 : u * (u * (2 * (u * v))) = 2 * (u * (u * (u * v))) := by
      rw [Int.mul_left_comm u 2, Int.mul_left_comm u 2]
    have hm2 : 2 * (u * (v * (u * u))) = 2 * (u * (u * (u * v))) := by
      rw [Int.mul_comm v (u * u), Int.mul_assoc u u v]
    have hm3 : 2 * (u * (v * (2 * (u * v)))) = 4 * (u * (u * (v * v))) := by
      rw [Int.mul_left_comm v 2, Int.mul_left_comm u 2, ← Int.mul_assoc 2 2,
          Int.mul_left_comm v u]
      rfl
    have hm5 : v * (v * (u * u)) = u * (u * (v * v)) := by
      rw [← Int.mul_assoc, Int.mul_comm (v * v), Int.mul_assoc]
    have hm6 : v * (v * (2 * (u * v))) = 2 * (u * (v * (v * v))) := by
      rw [Int.mul_left_comm v 2, Int.mul_left_comm v 2, Int.mul_left_comm v u, Int.mul_left_comm v u]
    have hm7 : u * (u * (v * v)) = (u * u) * (v * v) := (Int.mul_assoc ..).symm
    have hm8 : u * (u * (u * v)) = u * u * u * v := by rw [← Int.mul_assoc u u (u * v), ← Int.mul_assoc (u * u) u v]
    have hm9 : u * (v * (v * v)) = u * (v * v * v) := by rw [← Int.mul_assoc v v v]
    rw [hm1, hm2, hm3, hm5, hm6, hm7, hm8, hm9]
    have hm10 : u * (u * (u * u)) = (u * u) * (u * u) := (Int.mul_assoc ..).symm
    have hm11 : v * (v * (v * v)) = (v * v) * (v * v) := (Int.mul_assoc ..).symm
    rw [hm10, hm11]; omega
  rw [hmul]
  have ha1 : 4 * (u * u * u * v) = 4 * (u * u * u) * v := (Int.mul_assoc ..).symm
  have ha2 : 6 * (u * u * (v * v)) = 6 * (u * u) * (v * v) := (Int.mul_assoc ..).symm
  have ha3 : 4 * (u * (v * v * v)) = 4 * u * (v * v * v) := (Int.mul_assoc ..).symm
  rw [ha1, ha2, ha3]

/-- **EXACT `L⁴` MARCINKIEWICZ–ZYGMUND IDENTITY (`m = 2`):**
    For EVERY list `L`, EVERY zero-mean `h : α → Int`, and EVERY `k ≥ 2`:
      `∑_{xs ∈ L^k} (∑ h)⁴ = k * |L|^(k - 1) * ∑ h⁴ + 3 * k * (k - 1) * |L|^(k - 2) * (∑ h²)²`. -/
theorem zero_mean_L4_exact {α : Type} (L : List α) (h : α → Int)
    (hzero : intSum L h = 0) (k : Nat) (hk : 2 ≤ k) :
    intSum (tuples L k) (fun xs => (intSum xs h) ^ 4) =
    (k : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 4) +
    3 * (k : Int) * ((k - 1 : Nat) : Int) * ((L.length ^ (k - 2) : Nat) : Int) *
      (intSum L (fun a => h a ^ 2)) ^ 2 := by
  have hstep_gen : ∀ m : Nat, 1 ≤ m →
      intSum (tuples L (m + 1)) (fun xs => (intSum xs h) ^ 4) =
      ((L.length ^ m : Nat) : Int) * intSum L (fun a => h a ^ 4) +
      6 * (m : Int) * ((L.length ^ (m - 1) : Nat) : Int) * (intSum L (fun a => h a ^ 2)) ^ 2 +
      (L.length : Int) * intSum (tuples L m) (fun xs => (intSum xs h) ^ 4) := by
    intro m hm
    rw [intSum_tuples_succ]
    have hinner : ∀ a ∈ L,
        intSum (tuples L m) (fun t => (intSum (a :: t) h) ^ 4) =
        ((L.length ^ m : Nat) : Int) * h a ^ 4 +
        6 * h a ^ 2 * intSum (tuples L m) (fun t => (intSum t h) ^ 2) +
        4 * h a * intSum (tuples L m) (fun t => (intSum t h) ^ 3) +
        intSum (tuples L m) (fun t => (intSum t h) ^ 4) := by
      intro a _
      have hexp : ∀ t, (intSum (a :: t) h) ^ 4 =
          h a ^ 4 + 4 * h a ^ 3 * intSum t h + 6 * h a ^ 2 * (intSum t h) ^ 2 +
          4 * h a * (intSum t h) ^ 3 + (intSum t h) ^ 4 := fun t => int_add_pow4 (h a) (intSum t h)
      rw [intSum_congr _ _ _ (fun t _ => hexp t), intSum_add, intSum_add, intSum_add, intSum_add,
          intSum_const, intSum_mul_left, zero_mean_L1_exact L h hzero m, Int.mul_zero, Int.add_zero,
          intSum_mul_left, intSum_mul_left, tuples_length]
    rw [intSum_congr _ _ _ hinner, intSum_add, intSum_add, intSum_add, intSum_mul_left,
        intSum_mul_right, intSum_mul_left, intSum_mul_right, intSum_mul_left, hzero,
        Int.mul_zero, Int.zero_mul, Int.add_zero, intSum_const, zero_mean_L2_exact L h hzero m hm]
    have hsq : intSum L (fun a => h a ^ 2) * intSum L (fun a => h a ^ 2) =
        (intSum L (fun a => h a ^ 2)) ^ 2 := by rw [Int.pow_succ, Int.pow_one]
    have hmid : 6 * intSum L (fun a => h a ^ 2) * ((m : Int) * ((L.length ^ (m - 1) : Nat) : Int) * intSum L (fun a => h a ^ 2)) =
        6 * (m : Int) * ((L.length ^ (m - 1) : Nat) : Int) * (intSum L (fun a => h a ^ 2)) ^ 2 := by
      rw [← hsq]; simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [hmid]
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        rw [hstep_gen 1 (by omega)]
        have h1 : intSum (tuples L 1) (fun xs => (intSum xs h) ^ 4) = intSum L (fun a => h a ^ 4) := by
          rw [intSum_tuples_succ]; simp [tuples, intSum]
        rw [h1]
        have hs1 : (0 + 1 + 1 - 1 : Nat) = 1 := rfl
        have hs2 : (0 + 1 + 1 - 2 : Nat) = 0 := rfl
        have hs0 : (0 + 1 + 1 : Nat) = 2 := rfl
        rw [hs1, hs2, hs0]
        simp only [Nat.pow_zero, Nat.pow_one, Int.ofNat_one]
        have h2 : ((2 : Nat) : Int) * (L.length : Int) * intSum L (fun a => h a ^ 4) =
            (L.length : Int) * intSum L (fun a => h a ^ 4) + (L.length : Int) * intSum L (fun a => h a ^ 4) := by
          have : ((2 : Nat) : Int) = 1 + 1 := rfl
          rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
        have h6 : (3 : Int) * ((2 : Nat) : Int) * 1 * 1 = 6 * 1 * 1 := by omega
        rw [h2, h6]; omega
      | succ k'' =>
        have hrec := ih (by omega)
        rw [hstep_gen (k'' + 2) (by omega), hrec]
        have hs1 : k'' + 2 - 1 = k'' + 1 := by omega
        have hs2 : k'' + 3 - 1 = k'' + 2 := by omega
        have hs3 : k'' + 3 - 2 = k'' + 1 := by omega
        have hs4 : k'' + 2 - 2 = k'' := by omega
        rw [hs1, hs2, hs3, hs4]
        have hpow1 : (L.length : Int) * ((L.length ^ (k'' + 1) : Nat) : Int) = ((L.length ^ (k'' + 2) : Nat) : Int) := by
          rw [← Int.natCast_mul, Nat.mul_comm, ← Nat.pow_succ]
        have hpow2 : (L.length : Int) * ((L.length ^ k'' : Nat) : Int) = ((L.length ^ (k'' + 1) : Nat) : Int) := by
          rw [← Int.natCast_mul, Nat.mul_comm, ← Nat.pow_succ]
        have hS4_term : ((L.length ^ (k'' + 2) : Nat) : Int) * intSum L (fun a => h a ^ 4) +
            (L.length : Int) * (((k'' + 2 : Nat) : Int) * ((L.length ^ (k'' + 1) : Nat) : Int) * intSum L (fun a => h a ^ 4)) =
            ((k'' + 3 : Nat) : Int) * ((L.length ^ (k'' + 2) : Nat) : Int) * intSum L (fun a => h a ^ 4) := by
          have h1 : (L.length : Int) * (((k'' + 2 : Nat) : Int) * ((L.length ^ (k'' + 1) : Nat) : Int) * intSum L (fun a => h a ^ 4)) =
              ((k'' + 2 : Nat) : Int) * ((L.length ^ (k'' + 2) : Nat) : Int) * intSum L (fun a => h a ^ 4) := by
            rw [← hpow1]; simp only [Int.mul_assoc, Int.mul_left_comm]
          rw [h1]
          have h3 : ((k'' + 3 : Nat) : Int) = 1 + ((k'' + 2 : Nat) : Int) := by omega
          rw [h3, Int.add_mul, Int.add_mul, Int.one_mul]
        have hS2_term : 6 * ((k'' + 2 : Nat) : Int) * ((L.length ^ (k'' + 1) : Nat) : Int) * (intSum L (fun a => h a ^ 2)) ^ 2 +
            (L.length : Int) * (3 * ((k'' + 2 : Nat) : Int) * ((k'' + 1 : Nat) : Int) * ((L.length ^ k'' : Nat) : Int) *
              (intSum L (fun a => h a ^ 2)) ^ 2) =
            3 * ((k'' + 3 : Nat) : Int) * ((k'' + 2 : Nat) : Int) * ((L.length ^ (k'' + 1) : Nat) : Int) *
              (intSum L (fun a => h a ^ 2)) ^ 2 := by
          have h1 : (L.length : Int) * (3 * ((k'' + 2 : Nat) : Int) * ((k'' + 1 : Nat) : Int) * ((L.length ^ k'' : Nat) : Int) *
              (intSum L (fun a => h a ^ 2)) ^ 2) =
              3 * ((k'' + 2 : Nat) : Int) * ((k'' + 1 : Nat) : Int) * ((L.length ^ (k'' + 1) : Nat) : Int) *
              (intSum L (fun a => h a ^ 2)) ^ 2 := by
            rw [← hpow2]; simp only [Int.mul_assoc, Int.mul_left_comm]
          rw [h1]
          have hcoeff : 6 * ((k'' + 2 : Nat) : Int) + 3 * ((k'' + 2 : Nat) : Int) * ((k'' + 1 : Nat) : Int) =
              3 * ((k'' + 3 : Nat) : Int) * ((k'' + 2 : Nat) : Int) := by
            have h3 : ((k'' + 3 : Nat) : Int) = 2 + ((k'' + 1 : Nat) : Int) := by omega
            rw [h3, Int.mul_add, Int.add_mul, Int.mul_comm (3 * ((k'' + 1 : Nat) : Int)) ((k'' + 2 : Nat) : Int)]
            simp only [Int.mul_assoc, Int.mul_left_comm]; omega
          rw [← Int.add_mul, ← Int.add_mul, hcoeff]
        rw [Int.mul_add]
        have hre : ∀ a b c d : Int, a + b + (c + d) = (a + c) + (b + d) := fun _ _ _ _ => by omega
        rw [hre, hS4_term, hS2_term]

/-- Sharp `L⁴` corollary: `∑_{xs ∈ L^k} (∑ h)⁴ ≤ k * (3*k - 2) * |L|^(k - 1) * ∑ h⁴` for `k ≥ 2`! -/
theorem zero_mean_L4_le {α : Type} (L : List α) (h : α → Int)
    (hzero : intSum L h = 0) (k : Nat) (hk : 2 ≤ k) :
    intSum (tuples L k) (fun xs => (intSum xs h) ^ 4) ≤
    ((k * (3 * k - 2) : Nat) : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 4) := by
  rw [zero_mean_L4_exact L h hzero k hk]
  -- By Chebyshev (c=2, d=2): (∑ h²)² ≤ |L| * ∑ h⁴!
  have hcs : (intSum L (fun a => h a ^ 2)) ^ 2 ≤ (L.length : Int) * intSum L (fun a => h a ^ 4) := by
    have h2 : intSum L (fun a => h a ^ 2) = (natSum L (fun a => (h a).natAbs ^ 2) : Int) := by
      rw [intSum_congr L _ (fun a => (((h a).natAbs ^ 2 : Nat) : Int))
            (fun a _ => int_pow_two_mul_eq_natAbs (h a) 1), intSum_natCast]
    have h4 : intSum L (fun a => h a ^ 4) = (natSum L (fun a => (h a).natAbs ^ 4) : Int) := by
      rw [intSum_congr L _ (fun a => (((h a).natAbs ^ 4 : Nat) : Int))
            (fun a _ => int_pow_two_mul_eq_natAbs (h a) 2), intSum_natCast]
    rw [h2, h4, Int.pow_succ, Int.pow_one, ← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_le.mpr (nat_chebyshev_pow_add L (fun a => (h a).natAbs) 2 2)
  have hnonneg : 0 ≤ 3 * (k : Int) * ((k - 1 : Nat) : Int) * ((L.length ^ (k - 2) : Nat) : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  have hterm2 := Int.mul_le_mul_of_nonneg_left hcs hnonneg
  have hpow : ((L.length ^ (k - 2) : Nat) : Int) * (L.length : Int) = ((L.length ^ (k - 1) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_succ]; congr 2; omega
  have hrhs2 : 3 * (k : Int) * ((k - 1 : Nat) : Int) * ((L.length ^ (k - 2) : Nat) : Int) *
      ((L.length : Int) * intSum L (fun a => h a ^ 4)) =
      3 * (k : Int) * ((k - 1 : Nat) : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 4) := by
    rw [← Int.mul_assoc (3 * (k : Int) * ((k - 1 : Nat) : Int) * ((L.length ^ (k - 2) : Nat) : Int)),
        Int.mul_assoc (3 * (k : Int) * ((k - 1 : Nat) : Int)), hpow]
  rw [hrhs2] at hterm2
  have hcoeff : (k : Int) + 3 * (k : Int) * ((k - 1 : Nat) : Int) = ((k * (3 * k - 2) : Nat) : Int) := by
    have hnat : k + 3 * k * (k - 1) = k * (3 * k - 2) := by
      have : 3 * k * (k - 1) = k * (3 * (k - 1)) := by rw [Nat.mul_comm 3 k, Nat.mul_assoc]
      rw [this]
      calc k + k * (3 * (k - 1)) = k * 1 + k * (3 * (k - 1)) := by rw [Nat.mul_one]
        _ = k * (1 + 3 * (k - 1)) := (Nat.mul_add ..).symm
        _ = k * (3 * k - 2) := by congr 1; omega
    have := congrArg (fun n : Nat => (n : Int)) hnat
    simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have hsum_eq : (k : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 4) +
      3 * (k : Int) * ((k - 1 : Nat) : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 4) =
      ((k * (3 * k - 2) : Nat) : Int) * ((L.length ^ (k - 1) : Nat) : Int) * intSum L (fun a => h a ^ 4) := by
    rw [← Int.add_mul, ← Int.add_mul, hcoeff]
  omega

/-! ### Section 4: Universal All-`m`, All-`k` Zero-Singleton `L^(2m)` Moment Bound! -/

/-- Value lookup `h(xs[j])` with default `0` (safe on in-bounds indices `j < xs.length`). -/
def getVal {α : Type} (h : α → Int) : List α → Nat → Int
  | [], _ => 0
  | a :: _, 0 => h a
  | _ :: t, j + 1 => getVal h t j

theorem intSum_eq_range_getVal {α : Type} (h : α → Int) (xs : List α) :
    intSum xs h = intSum (List.range xs.length) (fun j => getVal h xs j) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [intSum_cons, List.length_cons]
    have hrange_succ : ∀ (n : Nat) (f : Nat → Int),
        intSum (List.range (n + 1)) f = f 0 + intSum (List.range n) (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => simp [intSum]
      | succ n ihn =>
        rw [List.range_succ, intSum_append, ihn, List.range_succ, intSum_append]
        simp [intSum]; omega
    rw [hrange_succ t.length (fun j => getVal h (a :: t) j)]
    exact congrArg (h a + ·) ih

/-- Multinomial expansion: `(∑_{j < k} g(j))^p = ∑_{σ ∈ [0..k-1]^p} ∏_{j ∈ σ} g(j)`! -/
theorem pow_intSum_range_eq_tuples (k p : Nat) (g : Nat → Int) :
    (intSum (List.range k) g) ^ p =
    intSum (tuples (List.range k) p) (fun σ => intProd σ g) := by
  induction p with
  | zero => simp [tuples, intSum, intProd]
  | succ p ih =>
    rw [Int.pow_succ, Int.mul_comm, ih, intSum_tuples_succ]
    have hinner : ∀ j ∈ List.range k,
        intSum (tuples (List.range k) p) (fun t => intProd (j :: t) g) =
        g j * intSum (tuples (List.range k) p) (fun t => intProd t g) := by
      intro j _; simp only [intProd_cons, intSum_mul_left]
    rw [intSum_congr _ _ _ hinner, intSum_mul_right]

/-- Shift all nonzero indices in `σ` down by 1 (drops `0`s). -/
def shiftPos : List Nat → List Nat
  | [] => []
  | 0 :: t => shiftPos t
  | (j + 1) :: t => j :: shiftPos t

theorem shiftPos_bound (k : Nat) (σ : List Nat) (hσ : ∀ j ∈ σ, j < k + 1) :
    ∀ j ∈ shiftPos σ, j < k := by
  induction σ with
  | nil => intro j hj; cases hj
  | cons x t ih =>
    intro j hj
    cases x with
    | zero => exact ih (fun y hy => hσ y (List.mem_cons_of_mem 0 hy)) j hj
    | succ x' =>
      rcases List.mem_cons.mp hj with rfl | hjt
      · have := hσ (j + 1) (List.mem_cons_self ..); omega
      · exact ih (fun y hy => hσ y (List.mem_cons_of_mem (x' + 1) hy)) j hjt

theorem shiftPos_countP (σ : List Nat) (j : Nat) :
    (shiftPos σ).countP (· == j) = σ.countP (· == j + 1) := by
  induction σ with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | zero =>
      simp only [shiftPos, List.countP_cons, beq_iff_eq]
      simp [ih]
    | succ x' =>
      simp only [shiftPos, List.countP_cons, beq_iff_eq]
      by_cases hx : x' = j
      · subst hx; simp [ih]
      · simp [hx, ih]

theorem intProd_cons_split {α : Type} (h : α → Int) (a : α) (t : List α) (σ : List Nat) :
    intProd σ (fun j => getVal h (a :: t) j) =
    (h a) ^ (σ.countP (· == 0)) * intProd (shiftPos σ) (fun j => getVal h t j) := by
  induction σ with
  | nil => simp [intProd, shiftPos]
  | cons x r ih =>
    cases x with
    | zero =>
      simp only [intProd_cons, getVal, shiftPos, List.countP_cons, beq_self_eq_true, ite_true,
        ih, Int.pow_succ, Int.mul_comm ((h a) ^ _), Int.mul_assoc]
    | succ x' =>
      have hne : (x' + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [intProd_cons, getVal, shiftPos, List.countP_cons, hne, Bool.false_eq_true,
        ite_false, ih, Nat.add_zero]
      rw [Int.mul_left_comm]

/-- **INDEPENDENCE FACTORIZATION OVER `L^k`:**
    For EVERY `k`, EVERY `L`, EVERY `h : α → Int`, and EVERY index list `σ` with entries `< k`:
      `∑_{xs ∈ L^k} ∏_{j ∈ σ} h(xs[j]) = ∏_{j < k} (∑_{a ∈ L} h(a)^{cnt(σ, j)})`. -/
theorem intSum_tuples_prod_factor {α : Type} (L : List α) (h : α → Int) :
    ∀ (k : Nat) (σ : List Nat), (∀ j ∈ σ, j < k) →
      intSum (tuples L k) (fun xs => intProd σ (fun j => getVal h xs j)) =
      intProd (List.range k) (fun j => intSum L (fun a => (h a) ^ (σ.countP (· == j)))) := by
  intro k; induction k with
  | zero =>
    intro σ hσ
    cases σ with
    | nil => simp [tuples, intSum, intProd]
    | cons x _ => exfalso; exact absurd (hσ x (List.mem_cons_self ..)) (by omega)
  | succ k ih =>
    intro σ hσ
    rw [intSum_tuples_succ]
    have hinner : ∀ a ∈ L,
        intSum (tuples L k) (fun t => intProd σ (fun j => getVal h (a :: t) j)) =
        (h a) ^ (σ.countP (· == 0)) *
        intProd (List.range k) (fun j => intSum L (fun b => (h b) ^ ((shiftPos σ).countP (· == j)))) := by
      intro a _
      rw [intSum_congr _ _ _ (fun t _ => intProd_cons_split h a t σ), intSum_mul_left,
          ih (shiftPos σ) (shiftPos_bound k σ hσ)]
    rw [intSum_congr _ _ _ hinner, intSum_mul_right]
    have hrange_succ : ∀ (n : Nat) (f : Nat → Int),
        intProd (List.range (n + 1)) f = f 0 * intProd (List.range n) (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => simp [intProd]
      | succ n ihn =>
        have happ : ∀ (g : Nat → Int) (M₁ M₂ : List Nat), intProd (M₁ ++ M₂) g = intProd M₁ g * intProd M₂ g := by
          intro g M₁ M₂; induction M₁ with
          | nil => simp [intProd]
          | cons x r ihr => simp only [List.cons_append, intProd_cons, ihr, Int.mul_assoc]
        rw [List.range_succ, happ f, ihn, List.range_succ, happ (fun j => f (j + 1))]
        simp only [intProd_cons, intProd_nil, Int.mul_one, Int.mul_assoc]
    rw [hrange_succ k]
    congr 1
    apply intProd_congr; intro j _
    apply intSum_congr; intro a _
    rw [shiftPos_countP]

/-- Sum of multiplicities over `0..k-1` equals `σ.length` whenever all entries of `σ` are `< k`! -/
theorem sum_countP_range (k : Nat) (σ : List Nat) (hσ : ∀ j ∈ σ, j < k) :
    ((List.range k).map (fun j => σ.countP (· == j))).sum = σ.length := by
  induction σ with
  | nil =>
    simp only [List.length_nil]
    have h0 : ∀ L : List Nat, (L.map (fun _ => 0)).sum = 0 := by
      intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]
    exact h0 (List.range k)
  | cons x r ih =>
    have hx : x < k := hσ x (List.mem_cons_self ..)
    have hrec := ih (fun y hy => hσ y (List.mem_cons_of_mem x hy))
    have hsplit : ((List.range k).map (fun j => (x :: r).countP (· == j))).sum =
        ((List.range k).map (fun j => if x == j then 1 else 0)).sum +
        ((List.range k).map (fun j => r.countP (· == j))).sum := by
      have hadd : ∀ (L : List Nat) (f g : Nat → Nat),
          (L.map (fun j => f j + g j)).sum = (L.map f).sum + (L.map g).sum := by
        intro L f g; induction L with | nil => rfl | cons a t iht => simp [iht]; omega
      rw [← hadd]; congr 1; apply List.map_congr_left; intro j _
      simp only [List.countP_cons]; cases (x == j) <;> simp <;> omega
    have hdelta : ((List.range k).map (fun j => if x == j then 1 else 0)).sum = 1 := by
      have haux : ∀ (L : List Nat), L.Nodup → x ∈ L → (L.map (fun j => if x == j then 1 else 0)).sum = 1 := by
        intro L hnd hmem; induction L with
        | nil => cases hmem
        | cons a t iht =>
          rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
          by_cases hxa : x = a
          · subst hxa
            have h0 : (t.map (fun j => if x == j then 1 else 0)).sum = 0 := by
              have hzero : ∀ M : List Nat, x ∉ M → (M.map (fun j => if x == j then 1 else 0)).sum = 0 := by
                intro M hM; induction M with
                | nil => rfl
                | cons b s ihs =>
                  have hne : x ≠ b := fun h => hM (h ▸ List.mem_cons_self ..)
                  simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne, Bool.false_eq_true, ite_false,
                    Nat.zero_add]
                  exact ihs (fun hm => hM (List.mem_cons_of_mem b hm))
              exact hzero t hnd.1
            simp only [beq_self_eq_true, ite_true, h0, Nat.add_zero]
          · have hmt : x ∈ t := by
              rcases List.mem_cons.mp hmem with rfl | ht; exact absurd rfl hxa; exact ht
            simp only [beq_false_of_ne hxa, Bool.false_eq_true, ite_false, Nat.zero_add]
            exact iht hnd.2 hmt
      exact haux (List.range k) List.nodup_range (List.mem_range.mpr hx)
    rw [hsplit, hdelta, hrec]; simp; omega

/-- No-singleton predicate on `σ ∈ [0..k-1]^(2m)`: no coordinate occurs exactly once! -/
def noSingleton (k : Nat) (σ : List Nat) : Bool :=
  (List.range k).all (fun j => σ.countP (· == j) != 1)

/-- **COMBINATORIAL COUNTING BOUND (`count_noSingleton_le`):**
    For ALL `m ≥ 1` and ALL `k ≥ 1`, at most `m^(2m) * k^m` sequences in `[0..k-1]^(2m)` have no singleton! -/
theorem count_noSingleton_le (m k : Nat) (_hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((tuples (List.range k) (2 * m)).filter (noSingleton k)).length ≤ m ^ (2 * m) * k ^ m := by
  let filtered := (tuples (List.range k) (2 * m)).filter (noSingleton k)
  let domV := tuples (List.range k) m
  let domT := tuples (List.range m) (2 * m)
  let domain := domV.flatMap (fun v => domT.map (fun τ => (v, τ)))
  let decode : List Nat × List Nat → List Nat := fun p => p.2.map (fun idx => p.1.getD idx 0)
  have hnd_filt : filtered.Nodup := by
    have hnd : (tuples (List.range k) (2 * m)).Nodup := tuples_nodup (L := List.range k) List.nodup_range (2 * m)
    have haux : ∀ (L : List (List Nat)), L.Nodup → (L.filter (noSingleton k)).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hL; simp only [List.filter_cons]
        cases noSingleton k a
        · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
        · simp only [ite_true, List.nodup_cons]
          exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
    exact haux _ hnd
  have hsurj : ∀ σ ∈ filtered, σ ∈ domain.map decode := by
    intro σ hσ
    have ⟨hmem_tup, hns⟩ := List.mem_filter.mp hσ
    have ⟨hσlen, hσmem⟩ := (mem_tuples_iff (List.range k) (2 * m) σ).mp hmem_tup
    have hσlt : ∀ j ∈ σ, j < k := fun j hj => List.mem_range.mp (hσmem j hj)
    -- vals = elements of 0..k-1 occurring ≥ 2 times in σ!
    let vals := (List.range k).filter (fun j => decide (2 ≤ σ.countP (· == j)))
    have hvals_len : vals.length ≤ m := by
      have h2le : 2 * vals.length ≤ ((List.range k).map (fun j => σ.countP (· == j))).sum := by
        have haux : ∀ (L : List Nat),
            2 * (L.filter (fun j => decide (2 ≤ σ.countP (· == j)))).length ≤
            (L.map (fun j => σ.countP (· == j))).sum := by
          intro L; induction L with
          | nil => simp
          | cons a t iht =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h2 : 2 ≤ σ.countP (· == a)
            · simp only [decide_eq_true h2, ite_true, List.length_cons]; omega
            · simp only [decide_eq_false h2, Bool.false_eq_true, ite_false]; omega
        exact haux (List.range k)
      rw [sum_countP_range k σ hσlt, hσlen] at h2le; omega
    have hmem_vals : ∀ j ∈ σ, j ∈ vals := by
      intro j hj
      have hjlt : j < k := hσlt j hj
      have hpos : 1 ≤ σ.countP (· == j) := by
        have haux : ∀ (L : List Nat), j ∈ L → 1 ≤ L.countP (· == j) := by
          intro L hL; induction L with
          | nil => cases hL
          | cons a t iht =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hL with rfl | ht
            · simp
            · have := iht ht; cases (a == j) <;> simp <;> omega
        exact haux σ hj
      have hne1 : σ.countP (· == j) ≠ 1 := by
        have hall := List.all_eq_true.mp hns j (List.mem_range.mpr hjlt)
        simp [bne_iff_ne] at hall; exact hall
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, decide_eq_true (by omega)⟩
    -- Pad vals with 0s to length m!
    let v := vals ++ List.replicate (m - vals.length) 0
    have hv_mem : v ∈ domV := by
      rw [mem_tuples_iff]
      refine ⟨by simp [v]; omega, ?_⟩
      intro x hx; rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · have hx0 : x = 0 := (List.mem_replicate.mp h2).2
        subst hx0; exact List.mem_range.mpr (by omega)
    -- Map each element x of σ to its index in vals (which is < vals.length ≤ m)!
    let idxOf (x : Nat) : Nat := (vals.idxOf? x).getD 0
    have hidx_spec : ∀ x ∈ vals, idxOf x < vals.length ∧ v.getD (idxOf x) 0 = x := by
      intro x hx
      have haux : ∀ (L : List Nat), x ∈ L →
          ∃ idx, L.idxOf? x = some idx ∧ idx < L.length ∧ L.getD idx 0 = x := by
        intro L hL; induction L with
        | nil => cases hL
        | cons a t iht =>
          by_cases hax : a = x
          · subst hax; refine ⟨0, ?_, by simp, rfl⟩
            simp [List.idxOf?, List.findIdx?_cons]
          · have hxt : x ∈ t := by
              rcases List.mem_cons.mp hL with rfl | ht; exact absurd rfl hax; exact ht
            rcases iht hxt with ⟨idx, hfind, hlt, hget⟩
            refine ⟨idx + 1, ?_, by simp; omega, ?_⟩
            · simp only [List.idxOf?, List.findIdx?_cons, beq_false_of_ne hax]
              unfold List.idxOf? at hfind; simp [hfind]
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              simpa [List.getD_eq_getElem?_getD] using hget
      rcases haux vals hx with ⟨idx, hfind, hlt, hget⟩
      have heq : idxOf x = idx := by unfold idxOf; rw [hfind]; rfl
      rw [heq]
      refine ⟨hlt, ?_⟩
      unfold v
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using hget
    let τ := σ.map idxOf
    have hτ_mem : τ ∈ domT := by
      rw [mem_tuples_iff]
      refine ⟨by simp [τ, hσlen], ?_⟩
      intro r hr
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      have ⟨hlt, _⟩ := hidx_spec x (hmem_vals x hx)
      exact List.mem_range.mpr (by omega)
    have hdec : decode (v, τ) = σ := by
      unfold decode τ; rw [List.map_map]
      have haux : ∀ (L : List Nat), (∀ x ∈ L, x ∈ vals) →
          L.map ((fun idx => v.getD idx 0) ∘ idxOf) = L := by
        intro L hL; induction L with
        | nil => rfl
        | cons a t iht =>
          simp only [List.map_cons, Function.comp]
          rw [(hidx_spec a (hL a (List.mem_cons_self ..))).2,
              iht (fun y hy => hL y (List.mem_cons_of_mem a hy))]
      exact haux σ hmem_vals
    rw [List.mem_map]
    refine ⟨(v, τ), ?_, hdec⟩
    rw [List.mem_flatMap]
    exact ⟨v, hv_mem, List.mem_map.mpr ⟨τ, hτ_mem, rfl⟩⟩
  have hle := nodup_subset_length_le _ _ hnd_filt hsurj
  have hdom_len : (domain.map decode).length = m ^ (2 * m) * k ^ m := by
    rw [List.length_map]
    unfold domain
    rw [List.length_flatMap]
    have hcongr : domV.map (fun v => (domT.map (fun τ => (v, τ))).length) =
        domV.map (fun _ => m ^ (2 * m)) := by
      apply List.map_congr_left; intro v _
      simp [domT, tuples_length, List.length_range]
    rw [hcongr]
    have hsum : ∀ (M : List (List Nat)) (c : Nat), (M.map (fun _ => c)).sum = M.length * c := by
      intro M c; induction M with
      | nil => simp
      | cons _ t iht => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, iht]; omega
    rw [hsum, tuples_length, List.length_range, Nat.mul_comm]
  rw [hdom_len] at hle; exact hle

/-- **CROWN ANALYTIC ENGINE (`zero_mean_L2m_moment_bound`):**
    For EVERY list `L`, EVERY zero-mean `h : α → Int` (`∑_{a ∈ L} h(a) = 0`),
    EVERY `m ≥ 1`, and EVERY `k ≥ 1`:
      `∑_{xs ∈ L^k} (∑_{a ∈ xs} h(a))^(2m) ≤ m^(2m) * k^m * |L|^(k - 1) * ∑_{a ∈ L} h(a)^(2m)`. -/
theorem zero_mean_L2m_moment_bound {α : Type} (L : List α) (h : α → Int)
    (hzero : intSum L h = 0) (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    intSum (tuples L k) (fun xs => (intSum xs h) ^ (2 * m)) ≤
    ((m ^ (2 * m) * k ^ m * L.length ^ (k - 1) : Nat) : Int) *
      intSum L (fun a => h a ^ (2 * m)) := by
  -- Step 1: Expand (intSum xs h)^(2m) via pow_intSum_range_eq_tuples and swap sums!
  have hexp : ∀ xs ∈ tuples L k,
      (intSum xs h) ^ (2 * m) =
      intSum (tuples (List.range k) (2 * m)) (fun σ => intProd σ (fun j => getVal h xs j)) := by
    intro xs hxs
    have hlen : xs.length = k := ((mem_tuples_iff L k xs).mp hxs).1
    rw [intSum_eq_range_getVal h xs, hlen, pow_intSum_range_eq_tuples k (2 * m)]
  rw [intSum_congr _ _ _ hexp, intSum_swap]
  -- Step 2: Factor each σ-term using intSum_tuples_prod_factor!
  have hfact : ∀ σ ∈ tuples (List.range k) (2 * m),
      intSum (tuples L k) (fun xs => intProd σ (fun j => getVal h xs j)) =
      intProd (List.range k) (fun j => intSum L (fun a => (h a) ^ (σ.countP (· == j)))) := by
    intro σ hσ
    have hlt : ∀ j ∈ σ, j < k := fun j hj => List.mem_range.mp (((mem_tuples_iff (List.range k) (2 * m) σ).mp hσ).2 j hj)
    exact intSum_tuples_prod_factor L h k σ hlt
  rw [intSum_congr _ _ _ hfact]
  -- Step 3: Split into noSingleton k vs has-singleton (which vanishes identically!).
  rw [← intSum_filter_add (tuples (List.range k) (2 * m)) (noSingleton k)]
  have hvanish : intSum ((tuples (List.range k) (2 * m)).filter (fun σ => !noSingleton k σ))
      (fun σ => intProd (List.range k) (fun j => intSum L (fun a => (h a) ^ (σ.countP (· == j))))) = 0 := by
    have h0 : ∀ σ ∈ (tuples (List.range k) (2 * m)).filter (fun σ => !noSingleton k σ),
        intProd (List.range k) (fun j => intSum L (fun a => (h a) ^ (σ.countP (· == j)))) = 0 := by
      intro σ hσ
      have hfalse : noSingleton k σ = false := by
        have h := (List.mem_filter.mp hσ).2
        cases hns : noSingleton k σ
        · rfl
        · rw [hns] at h; cases h
      have hex : ∃ j ∈ List.range k, σ.countP (· == j) = 1 := by
        apply Classical.byContradiction; intro hno
        have ht : noSingleton k σ = true := by
          unfold noSingleton; rw [List.all_eq_true]; intro j hj
          have hne : σ.countP (· == j) ≠ 1 := fun h1 => hno ⟨j, hj, h1⟩
          simp [bne_iff_ne, hne]
        rw [ht] at hfalse; cases hfalse
      rcases hex with ⟨j, hj, h1⟩
      apply intProd_eq_zero_of_mem (List.range k) _ j hj
      simp only [h1, Int.pow_one]; exact hzero
    rw [intSum_congr _ _ (fun _ => 0) h0, intSum_zero]
  rw [hvanish, Int.add_zero]
  -- Step 4: Bound each surviving noSingleton σ by |L|^(k-1) * ∑ h^(2m) via nat_holder_list_prod!
  let M2m : Int := intSum L (fun a => h a ^ (2 * m))
  have hM2m_eq : M2m = (natSum L (fun a => (h a).natAbs ^ (2 * m)) : Int) := by
    unfold M2m
    rw [intSum_congr L _ (fun a => (((h a).natAbs ^ (2 * m) : Nat) : Int))
          (fun a _ => int_pow_two_mul_eq_natAbs (h a) m), intSum_natCast]
  have hM2m_nn : 0 ≤ M2m := by rw [hM2m_eq]; omega
  have hterm_le : ∀ σ ∈ (tuples (List.range k) (2 * m)).filter (noSingleton k),
      intProd (List.range k) (fun j => intSum L (fun a => (h a) ^ (σ.countP (· == j)))) ≤
      ((L.length ^ (k - 1) : Nat) : Int) * M2m := by
    intro σ hσ
    have hmem := (List.mem_filter.mp hσ).1
    have ⟨hσlen, hσmem⟩ := (mem_tuples_iff (List.range k) (2 * m) σ).mp hmem
    have hσlt : ∀ j ∈ σ, j < k := fun j hj => List.mem_range.mp (hσmem j hj)
    have h1 := intProd_le_natProd_natAbs (List.range k) (fun j => intSum L (fun a => (h a) ^ (σ.countP (· == j))))
    have h2 : natProd (List.range k) (fun j => (intSum L (fun a => (h a) ^ (σ.countP (· == j)))).natAbs) ≤
        natProd (List.range k) (fun j => natSum L (fun a => (h a).natAbs ^ (σ.countP (· == j)))) := by
      apply natProd_le; intro j _
      have ha := intSum_natAbs_le L (fun a => (h a) ^ (σ.countP (· == j)))
      have heq : natSum L (fun a => ((h a) ^ (σ.countP (· == j))).natAbs) =
          natSum L (fun a => (h a).natAbs ^ (σ.countP (· == j))) :=
        natSum_congr L _ _ (fun a _ => Int.natAbs_pow (h a) _)
      rw [← heq]; exact ha
    let cs := (List.range k).map (fun j => σ.countP (· == j))
    have hcs_ne : cs ≠ [] := by
      unfold cs; intro h0
      have := congrArg List.length h0; simp at this; omega
    have h3 := nat_holder_list_prod L (fun a => (h a).natAbs) cs hcs_ne
    have hcs_len : cs.length = k := by simp [cs]
    have hcs_sum : cs.sum = 2 * m := by
      unfold cs; rw [sum_countP_range k σ hσlt, hσlen]
    have hcs_prod : natProd cs (fun c => natSum L (fun a => (h a).natAbs ^ c)) =
        natProd (List.range k) (fun j => natSum L (fun a => (h a).natAbs ^ (σ.countP (· == j)))) :=
      natProd_map (List.range k) (fun j => σ.countP (· == j)) _
    rw [hcs_prod, hcs_len, hcs_sum] at h3
    have hnat : natProd (List.range k) (fun j => (intSum L (fun a => (h a) ^ (σ.countP (· == j)))).natAbs) ≤
        L.length ^ (k - 1) * natSum L (fun a => (h a).natAbs ^ (2 * m)) := Nat.le_trans h2 h3
    rw [hM2m_eq, ← Int.natCast_mul]
    exact Int.le_trans h1 (Int.ofNat_le.mpr hnat)
  have hsum_bd := intSum_le _ _ _ hterm_le
  rw [intSum_const] at hsum_bd
  have hcnt := count_noSingleton_le m k hm hk
  have hmul_le : (((tuples (List.range k) (2 * m)).filter (noSingleton k)).length : Int) *
      (((L.length ^ (k - 1) : Nat) : Int) * M2m) ≤
      ((m ^ (2 * m) * k ^ m : Nat) : Int) * (((L.length ^ (k - 1) : Nat) : Int) * M2m) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcnt) (Int.mul_nonneg (by omega) hM2m_nn)
  have hassoc : ((m ^ (2 * m) * k ^ m : Nat) : Int) * (((L.length ^ (k - 1) : Nat) : Int) * M2m) =
      ((m ^ (2 * m) * k ^ m * L.length ^ (k - 1) : Nat) : Int) * M2m := by
    rw [← Int.mul_assoc, ← Int.natCast_mul]
  exact Int.le_trans hsum_bd (by rw [← hassoc]; exact hmul_le)

/-! ### Section 5: Croot–Sisask `L^(2m)` Sampling & Almost-Periodicity Theorem on ALL `FinAbGroup N`! -/

/-- Unnormalized convolution `(A * f)(x) = ∑_{a ∈ A} f(x - a)` on `G : FinAbGroup N`. -/
def convSet {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (f : Fin N → Int) (x : Fin N) : Int :=
  intSum ((List.finRange N).filter A) (fun a => f (G.sub x a))

/-- `L^(2m)` norm raised to the `2m`-th power: `‖f‖_{2m}^{2m} = ∑_{x ∈ G} f(x)^(2m)`. -/
def lpNormPow {N : Nat} (f : Fin N → Int) (m : Nat) : Int :=
  intSum (List.finRange N) (fun x => f x ^ (2 * m))

/-- **UNIVERSAL `L^(2m)` EMPIRICAL CONVOLUTION SAMPLING THEOREM (`croot_sisask_L2m_sampling`):**
    For EVERY finite abelian group `G`, EVERY nonempty `A ⊆ G`, EVERY `f : Fin N → Int`,
    EVERY `m ≥ 1`, and EVERY `k ≥ 1`:
      `∑_{xs ∈ A^k} ∑_{x ∈ G} (|A| * ∑_{a ∈ xs} f(x - a) - k * (A * f)(x))^(2m)
        ≤ (2m)^(2m) * k^m * |A|^(k + 2m) * ‖f‖_{2m}^{2m}`. -/
theorem croot_sisask_L2m_sampling {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (hA : 1 ≤ card A) (f : Fin N → Int) (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let AList := (List.finRange N).filter A
    intSum (tuples AList k) (fun xs =>
      intSum (List.finRange N) (fun x =>
        ((card A : Int) * intSum xs (fun a => f (G.sub x a)) - (k : Int) * convSet G A f x) ^ (2 * m))) ≤
    (((2 * m) ^ (2 * m) * k ^ m * card A ^ (k + 2 * m) : Nat) : Int) * lpNormPow f m := by
  intro AList
  have hAlen : AList.length = card A := by unfold AList card; rw [List.countP_eq_length_filter]
  rw [intSum_swap]
  -- For each x ∈ G, center g_x(a) = |A| * f(x - a) - (A * f)(x) has ZERO MEAN over a ∈ AList!
  have hpoint : ∀ x ∈ List.finRange N,
      intSum (tuples AList k) (fun xs =>
        ((card A : Int) * intSum xs (fun a => f (G.sub x a)) - (k : Int) * convSet G A f x) ^ (2 * m)) ≤
      ((m ^ (2 * m) * k ^ m * card A ^ (k - 1) : Nat) : Int) *
        (((2 ^ (2 * m) : Nat) : Int) * ((card A ^ (2 * m) : Nat) : Int) *
          intSum AList (fun a => f (G.sub x a) ^ (2 * m))) := by
    intro x _
    let gx : Fin N → Int := fun a => (card A : Int) * f (G.sub x a) - convSet G A f x
    have hgx_zero : intSum AList gx = 0 := by
      unfold gx
      rw [intSum_sub, intSum_mul_left, intSum_const, hAlen]
      have hconv : intSum AList (fun a => f (G.sub x a)) = convSet G A f x := rfl
      rw [hconv]; omega
    have hxs_eq : ∀ xs ∈ tuples AList k,
        (card A : Int) * intSum xs (fun a => f (G.sub x a)) - (k : Int) * convSet G A f x =
        intSum xs gx := by
      intro xs hxs
      have hlen : xs.length = k := ((mem_tuples_iff AList k xs).mp hxs).1
      unfold gx; rw [intSum_sub, intSum_mul_left, intSum_const, hlen]
    rw [intSum_congr (tuples AList k) _ (fun xs => (intSum xs gx) ^ (2 * m))
          (fun xs hxs => congrArg (· ^ (2 * m)) (hxs_eq xs hxs))]
    have hmom := zero_mean_L2m_moment_bound AList gx hgx_zero m k hm hk
    rw [hAlen] at hmom
    -- Bound ∑_{a ∈ A} gx(a)^(2m) ≤ 2^(2m) * |A|^(2m) * ∑_{a ∈ A} f(x - a)^(2m)!
    have hgx_bd : intSum AList (fun a => gx a ^ (2 * m)) ≤
        ((2 ^ (2 * m) : Nat) : Int) * ((card A ^ (2 * m) : Nat) : Int) *
          intSum AList (fun a => f (G.sub x a) ^ (2 * m)) := by
      have hterm : ∀ a ∈ AList,
          gx a ^ (2 * m) ≤ ((2 ^ (2 * m - 1) : Nat) : Int) *
            (((card A : Int) * f (G.sub x a)) ^ (2 * m) + (convSet G A f x) ^ (2 * m)) :=
        fun a _ => int_sub_pow_two_mul_le ((card A : Int) * f (G.sub x a)) (convSet G A f x) m hm
      have h1 := intSum_le AList _ _ hterm
      rw [intSum_mul_left, intSum_add, intSum_const, hAlen] at h1
      have hfirst : intSum AList (fun a => ((card A : Int) * f (G.sub x a)) ^ (2 * m)) =
          ((card A ^ (2 * m) : Nat) : Int) * intSum AList (fun a => f (G.sub x a) ^ (2 * m)) := by
        rw [← intSum_mul_left]
        apply intSum_congr; intro a _
        rw [Int.mul_pow, Int.natCast_pow]
      have hsecond : (card A : Int) * (convSet G A f x) ^ (2 * m) ≤
          ((card A ^ (2 * m) : Nat) : Int) * intSum AList (fun a => f (G.sub x a) ^ (2 * m)) := by
        have hj := int_jensen_even_pow AList (fun a => f (G.sub x a)) m hm
        rw [hAlen] at hj
        have hmul := Int.mul_le_mul_of_nonneg_left hj (by omega : (0 : Int) ≤ (card A : Int))
        have hpow : (card A : Int) * ((card A ^ (2 * m - 1) : Nat) : Int) = ((card A ^ (2 * m) : Nat) : Int) := by
          rw [← Int.natCast_mul, Nat.mul_comm, ← Nat.pow_succ]; congr 2; omega
        rw [← Int.mul_assoc, hpow] at hmul; exact hmul
      rw [hfirst] at h1
      have h2m : ((2 ^ (2 * m - 1) : Nat) : Int) * 2 = ((2 ^ (2 * m) : Nat) : Int) := by
        have h2 : (2 : Int) = ((2 : Nat) : Int) := rfl
        rw [h2, ← Int.natCast_mul, ← Nat.pow_succ]; congr 2; omega
      have hsum_le : ((card A ^ (2 * m) : Nat) : Int) * intSum AList (fun a => f (G.sub x a) ^ (2 * m)) +
          (card A : Int) * (convSet G A f x) ^ (2 * m) ≤
          2 * (((card A ^ (2 * m) : Nat) : Int) * intSum AList (fun a => f (G.sub x a) ^ (2 * m))) := by omega
      have hmul2 := Int.mul_le_mul_of_nonneg_left hsum_le (Int.natCast_nonneg (2 ^ (2 * m - 1)))
      rw [← Int.mul_assoc, h2m, ← Int.mul_assoc] at hmul2
      exact Int.le_trans h1 hmul2
    exact Int.le_trans hmom (Int.mul_le_mul_of_nonneg_left hgx_bd (Int.natCast_nonneg _))
  have hsum := intSum_le (List.finRange N) _ _ hpoint
  rw [intSum_mul_left, intSum_mul_left] at hsum
  -- ∑_{x ∈ G} ∑_{a ∈ A} f(x - a)^(2m) = |A| * ‖f‖_{2m}^{2m} by swap + translation invariance!
  have htrans : intSum (List.finRange N) (fun x => intSum AList (fun a => f (G.sub x a) ^ (2 * m))) =
      (card A : Int) * lpNormPow f m := by
    rw [intSum_swap]
    have hcongr : ∀ a ∈ AList,
        intSum (List.finRange N) (fun x => f (G.sub x a) ^ (2 * m)) = lpNormPow f m :=
      fun a _ => intSum_group_translate G a (fun x => f x ^ (2 * m))
    rw [intSum_congr _ _ _ hcongr, intSum_const, hAlen]
  rw [htrans] at hsum
  have hcoeff_eq :
      ((m ^ (2 * m) * k ^ m * card A ^ (k - 1) : Nat) : Int) *
        (((2 ^ (2 * m) : Nat) : Int) * ((card A ^ (2 * m) : Nat) : Int) * ((card A : Int) * lpNormPow f m)) =
      (((2 * m) ^ (2 * m) * k ^ m * card A ^ (k + 2 * m) : Nat) : Int) * lpNormPow f m := by
    have hnat : (m ^ (2 * m) * k ^ m * card A ^ (k - 1)) * (2 ^ (2 * m) * card A ^ (2 * m) * card A) =
        (2 * m) ^ (2 * m) * k ^ m * card A ^ (k + 2 * m) := by
      have h2m : (2 * m) ^ (2 * m) = 2 ^ (2 * m) * m ^ (2 * m) := Nat.mul_pow 2 m (2 * m)
      have hAp : card A ^ (k - 1) * (card A ^ (2 * m) * card A) = card A ^ (k + 2 * m) := by
        rw [Nat.mul_comm (card A ^ (2 * m)) (card A), ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
        congr 1; omega
      rw [h2m, ← hAp]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hcast := congrArg (fun n : Nat => (n : Int)) hnat
    simp only [Int.natCast_mul] at hcast
    calc ((m ^ (2 * m) * k ^ m * card A ^ (k - 1) : Nat) : Int) *
            (((2 ^ (2 * m) : Nat) : Int) * ((card A ^ (2 * m) : Nat) : Int) * ((card A : Int) * lpNormPow f m))
        = (((m ^ (2 * m) * k ^ m * card A ^ (k - 1) : Nat) : Int) *
            (((2 ^ (2 * m) : Nat) : Int) * ((card A ^ (2 * m) : Nat) : Int) * (card A : Int))) * lpNormPow f m := by
          simp only [Int.mul_assoc]
      _ = (((2 * m) ^ (2 * m) * k ^ m * card A ^ (k + 2 * m) : Nat) : Int) * lpNormPow f m := by
          rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, hnat]
  rw [hcoeff_eq] at hsum; exact hsum

/-- **CROWN THEOREM 4.1 (`croot_sisask_almost_periodicity_L2m`, CROOT–SISASK 2010 *ANNALS OF MATH.*):**
    For EVERY finite abelian group `G` on `Fin N`, EVERY nonempty `A, S ⊆ G`, EVERY `f : Fin N → Int`,
    EVERY `m ≥ 1`, and EVERY `k ≥ 1`:
    there exists a subset `X ⊆ S` of size
      `2 * card (sumset G A S) ^ k * card X ≥ card A ^ k * card S`
    such that EVERY difference shift `t = s₁ - s₂` (`s₁, s₂ ∈ X`, hence `t ∈ S - S`) is an
    exact `L^(2m)` almost-period of `A * f`:
      `∑_{x ∈ G} (k * (A * f)(x - t) - k * (A * f)(x))^(2m)
        ≤ 2 * (4m)^(2m) * k^m * |A|^(2m) * ‖f‖_{2m}^{2m}`! -/
theorem croot_sisask_almost_periodicity_L2m {N : Nat} (G : FinAbGroup N)
    (A S : Fin N → Bool) (hA : 1 ≤ card A) (hS : 1 ≤ card S)
    (f : Fin N → Int) (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ X : Fin N → Bool,
      (∀ s : Fin N, X s = true → S s = true) ∧
      card A ^ k * card S ≤ 2 * card (sumset G A S) ^ k * card X ∧
      ∀ s₁ s₂ : Fin N, X s₁ = true → X s₂ = true →
        intSum (List.finRange N) (fun x =>
          ((k : Int) * convSet G A f (G.sub x (G.sub s₁ s₂)) - (k : Int) * convSet G A f x) ^ (2 * m)) ≤
        ((2 * (4 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) : Nat) : Int) * lpNormPow f m := by
  let AList := (List.finRange N).filter A
  let SList := (List.finRange N).filter S
  let B := sumset G A S
  let BList := (List.finRange N).filter B
  have hAlen : AList.length = card A := by unfold AList card; rw [List.countP_eq_length_filter]
  have hSlen : SList.length = card S := by unfold SList card; rw [List.countP_eq_length_filter]
  have hBlen : BList.length = card B := by unfold BList card; rw [List.countP_eq_length_filter]
  -- Define error Err(xs) and Markov threshold T = 2 * (2m)^(2m) * k^m * |A|^(2m) * ‖f‖_{2m}^{2m}!
  let Err : List (Fin N) → Int := fun xs =>
    intSum (List.finRange N) (fun x =>
      ((card A : Int) * intSum xs (fun a => f (G.sub x a)) - (k : Int) * convSet G A f x) ^ (2 * m))
  let Base : Int := (((2 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) : Nat) : Int) * lpNormPow f m
  let T : Int := 2 * Base
  have hErr_nn : ∀ xs, 0 ≤ Err xs := fun xs =>
    intSum_nonneg (List.finRange N) _ (fun x _ => int_pow_two_mul_nonneg _ m)
  have hlp_nn : 0 ≤ lpNormPow f m :=
    intSum_nonneg (List.finRange N) _ (fun x _ => int_pow_two_mul_nonneg _ m)
  have hBase_nn : 0 ≤ Base := Int.mul_nonneg (by omega) hlp_nn
  -- Step 1: Markov's inequality on good tuples Good = {xs ∈ A^k | Err xs ≤ T}!
  let Good := (tuples AList k).filter (fun xs => decide (Err xs ≤ T))
  have hGood_size : card A ^ k ≤ 2 * Good.length := by
    let Bad := (tuples AList k).filter (fun xs => !decide (Err xs ≤ T))
    have hsplit_len : Good.length + Bad.length = card A ^ k := by
      have haux : ∀ (L : List (List (Fin N))) (P : List (Fin N) → Bool),
          (L.filter P).length + (L.filter (fun x => !P x)).length = L.length := by
        intro L P; induction L with
        | nil => simp
        | cons a t iht =>
          simp only [List.filter_cons, List.length_cons]
          cases P a <;> simp <;> omega
      rw [haux, tuples_length, hAlen]
    by_cases hB0 : Base = 0
    · -- If Base = 0, then ∑ Err = 0 and Err ≥ 0 ⇒ every xs has Err xs = 0 ≤ 0 = T ⇒ Bad = []!
      have hsum0 : intSum (tuples AList k) Err ≤ 0 := by
        have hs := croot_sisask_L2m_sampling G A hA f m k hm hk
        have hpow : (((2 * m) ^ (2 * m) * k ^ m * card A ^ (k + 2 * m) : Nat) : Int) * lpNormPow f m =
            ((card A ^ k : Nat) : Int) * Base := by
          unfold Base
          rw [← Int.mul_assoc, ← Int.natCast_mul]
          congr 1; congr 1
          rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hpow, hB0, Int.mul_zero] at hs; exact hs
      have hBad0 : Bad.length = 0 := by
        apply Classical.byContradiction; intro hne
        have hex : ∃ xs ∈ Bad, True := by
          cases hbeq : Bad with
          | nil => simp [hbeq] at hne
          | cons b _ => exact ⟨b, List.mem_cons_self .., trivial⟩
        rcases hex with ⟨xs, hxs, _⟩
        have hgt : 0 < Err xs := by
          have hnot := (List.mem_filter.mp hxs).2
          have : ¬(Err xs ≤ T) := by intro hle; simp [hle] at hnot
          have : T = 0 := by unfold T; omega
          omega
        have hmem_tup : xs ∈ tuples AList k := (List.mem_filter.mp hxs).1
        have hge : Err xs ≤ intSum (tuples AList k) Err := by
          have haux : ∀ (L : List (List (Fin N))), xs ∈ L → Err xs ≤ intSum L Err := by
            intro L hL; induction L with
            | nil => cases hL
            | cons a t iht =>
              simp only [intSum_cons]
              rcases List.mem_cons.mp hL with rfl | ht
              · have := intSum_nonneg t Err (fun y _ => hErr_nn y); omega
              · have := hErr_nn a; have := iht ht; omega
          exact haux _ hmem_tup
        omega
      omega
    · have hBase_pos : 0 < Base := by omega
      have hBad_sum : (Bad.length : Int) * (2 * Base + 1) ≤ intSum Bad Err := by
        have hle := intSum_le Bad (fun _ => T + 1) Err (fun xs hxs => by
          have hnot := (List.mem_filter.mp hxs).2
          have : ¬(Err xs ≤ T) := by intro h; simp [h] at hnot
          omega)
        rw [intSum_const] at hle; exact hle
      have hBad_le_tot : intSum Bad Err ≤ intSum (tuples AList k) Err := by
        have hsp := intSum_filter_add (tuples AList k) (fun xs => decide (Err xs ≤ T)) Err
        have hgnn : 0 ≤ intSum Good Err := intSum_nonneg Good Err (fun xs _ => hErr_nn xs)
        change intSum Good Err + intSum Bad Err = intSum (tuples AList k) Err at hsp
        omega
      have hsamp := croot_sisask_L2m_sampling G A hA f m k hm hk
      have hpow : (((2 * m) ^ (2 * m) * k ^ m * card A ^ (k + 2 * m) : Nat) : Int) * lpNormPow f m =
          ((card A ^ k : Nat) : Int) * Base := by
        unfold Base
        rw [← Int.mul_assoc, ← Int.natCast_mul]
        congr 1; congr 1
        rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hpow] at hsamp
      have hchain : (Bad.length : Int) * (2 * Base) < ((card A ^ k : Nat) : Int) * Base ∨ Bad.length = 0 := by
        by_cases hb0 : Bad.length = 0
        · right; exact hb0
        · left
          have hbpos : (0 : Int) < (Bad.length : Int) := by omega
          have hstrict : (Bad.length : Int) * (2 * Base) < (Bad.length : Int) * (2 * Base + 1) := by
            rw [Int.mul_add, Int.mul_one]; omega
          have hsamp' : intSum (tuples AList k) Err ≤ ((card A ^ k : Nat) : Int) * Base := hsamp
          omega
      rcases hchain with hlt | hb0
      · have hcancel : (Bad.length : Int) * 2 < ((card A ^ k : Nat) : Int) := by
          have : ((Bad.length : Int) * 2) * Base < ((card A ^ k : Nat) : Int) * Base := by
            rw [Int.mul_assoc]; exact hlt
          exact Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hBase_pos)
        omega
      · omega
  -- Step 2: Pigeonhole on diagonal shift Φ(xs, s) = xs + s : Good × S → B^k!
  let shiftTuple (s : Fin N) (xs : List (Fin N)) : List (Fin N) := xs.map (fun a => G.add a s)
  let unshiftTuple (s : Fin N) (bs : List (Fin N)) : List (Fin N) := bs.map (fun b => G.sub b s)
  -- For each bs ∈ B^k, count preimage shifts s ∈ S with unshiftTuple s bs ∈ Good!
  let fiberS (bs : List (Fin N)) : List (Fin N) :=
    SList.filter (fun s => decide (unshiftTuple s bs ∈ Good))
  have hsum_fibers : ((tuples BList k).map (fun bs => (fiberS bs).length)).sum = Good.length * SList.length := by
    -- Double count pairs (bs ∈ B^k, s ∈ S) with unshiftTuple s bs ∈ Good,
    -- which bijects with (xs ∈ Good, s ∈ S) via bs = shiftTuple s xs!
    have hswap_cnt : ∀ (L₁ : List (List (Fin N))) (L₂ : List (Fin N)) (P : List (Fin N) → Fin N → Bool),
        (L₁.map (fun bs => (L₂.filter (fun s => P bs s)).length)).sum =
        (L₂.map (fun s => (L₁.filter (fun bs => P bs s)).length)).sum := by
      intro L₁ L₂ P; induction L₁ with
      | nil =>
        have h0 : ∀ M : List (Fin N), (M.map (fun _ => 0)).sum = 0 := by
          intro M; induction M with | nil => rfl | cons _ t iht => simp [iht]
        simp [h0]
      | cons bs rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hadd : ∀ (M : List (Fin N)),
            (M.filter (fun s => P bs s)).length + (M.map (fun s => (rest.filter (fun b => P b s)).length)).sum =
            (M.map (fun s => ((bs :: rest).filter (fun b => P b s)).length)).sum := by
          intro M; induction M with
          | nil => simp
          | cons s t iht =>
            have h1 : ((s :: t).filter (fun s => P bs s)).length =
                (if P bs s then 1 else 0) + (t.filter (fun s => P bs s)).length := by
              rw [List.filter_cons]; cases P bs s <;> simp <;> omega
            have h2 : ((bs :: rest).filter (fun b => P b s)).length =
                (if P bs s then 1 else 0) + (rest.filter (fun b => P b s)).length := by
              rw [List.filter_cons]; cases P bs s <;> simp <;> omega
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h1, h2]
            omega
        exact hadd L₂
    rw [hswap_cnt (tuples BList k) SList (fun bs s => decide (unshiftTuple s bs ∈ Good))]
    have hper_s : ∀ s ∈ SList,
        ((tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good))).length = Good.length := by
      intro s hs
      have hSs : S s = true := (List.mem_filter.mp hs).2
      have hndB : (tuples BList k).Nodup := by
        have hBnd : BList.Nodup := by
          have haux : ∀ (L : List (Fin N)), L.Nodup → (L.filter B).Nodup := by
            intro L hL; induction L with
            | nil => simp
            | cons a t ih =>
              rw [List.nodup_cons] at hL; simp only [List.filter_cons]
              cases B a
              · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
              · simp only [ite_true, List.nodup_cons]
                exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
          exact haux _ (List.nodup_finRange N)
        exact tuples_nodup hBnd k
      have hndG : Good.Nodup := by
        have hAnd : AList.Nodup := by
          have haux : ∀ (L : List (Fin N)), L.Nodup → (L.filter A).Nodup := by
            intro L hL; induction L with
            | nil => simp
            | cons a t ih =>
              rw [List.nodup_cons] at hL; simp only [List.filter_cons]
              cases A a
              · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
              · simp only [ite_true, List.nodup_cons]
                exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
          exact haux _ (List.nodup_finRange N)
        have hTnd := tuples_nodup hAnd k
        have haux : ∀ (L : List (List (Fin N))), L.Nodup → (L.filter (fun xs => decide (Err xs ≤ T))).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hL; simp only [List.filter_cons]
            cases decide (Err a ≤ T)
            · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
            · simp only [ite_true, List.nodup_cons]
              exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
        exact haux _ hTnd
      have hinv1 : ∀ xs, unshiftTuple s (shiftTuple s xs) = xs := by
        intro xs; unfold unshiftTuple shiftTuple; rw [List.map_map]
        induction xs with | nil => rfl | cons a t ih => simp [Function.comp, G.add_sub_cancel, ih]
      have hinv2 : ∀ bs, shiftTuple s (unshiftTuple s bs) = bs := by
        intro bs; unfold unshiftTuple shiftTuple; rw [List.map_map]
        induction bs with | nil => rfl | cons b t ih => simp [Function.comp, G.sub_add_cancel, ih]
      have hndF : ((tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good))).Nodup := by
        have haux : ∀ (L : List (List (Fin N))), L.Nodup → (L.filter (fun bs => decide (unshiftTuple s bs ∈ Good))).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hL; simp only [List.filter_cons]
            cases decide (unshiftTuple s a ∈ Good)
            · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
            · simp only [ite_true, List.nodup_cons]
              exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
        exact haux _ hndB
      have hnd_map1 : (((tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good))).map (unshiftTuple s)).Nodup := by
        have haux : ∀ (L : List (List (Fin N))), L.Nodup → (L.map (unshiftTuple s)).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hL.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have heq : b = a := by rw [← hinv2 b, ← hinv2 a, hba]
            subst heq; exact hL.1 hb
        exact haux _ hndF
      have hnd_map2 : (Good.map (shiftTuple s)).Nodup := by
        have haux : ∀ (L : List (List (Fin N))), L.Nodup → (L.map (shiftTuple s)).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hL.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have heq : b = a := by rw [← hinv1 b, ← hinv1 a, hba]
            subst heq; exact hL.1 hb
        exact haux _ hndG
      have hle1 : ((tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good))).length ≤ Good.length := by
        have hsub : ∀ xs ∈ ((tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good))).map (unshiftTuple s), xs ∈ Good := by
          intro xs hxs; rcases List.mem_map.mp hxs with ⟨bs, hbs, rfl⟩
          exact of_decide_eq_true (List.mem_filter.mp hbs).2
        have h := nodup_subset_length_le _ _ hnd_map1 hsub
        rw [List.length_map] at h; exact h
      have hle2 : Good.length ≤ ((tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good))).length := by
        have hsub : ∀ bs ∈ Good.map (shiftTuple s), bs ∈ (tuples BList k).filter (fun bs => decide (unshiftTuple s bs ∈ Good)) := by
          intro bs hbs; rcases List.mem_map.mp hbs with ⟨xs, hxs, rfl⟩
          have ⟨hxslen, hxsmem⟩ := (mem_tuples_iff AList k xs).mp (List.mem_filter.mp hxs).1
          rw [List.mem_filter]
          refine ⟨?_, by rw [hinv1]; exact decide_eq_true hxs⟩
          rw [mem_tuples_iff]
          refine ⟨by simp [shiftTuple, hxslen], ?_⟩
          intro b hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
          have hAa : A a = true := (List.mem_filter.mp (hxsmem a ha)).2
          exact List.mem_filter.mpr ⟨List.mem_finRange _, (sumset_iff G A S (G.add a s)).mpr ⟨a, s, hAa, hSs, rfl⟩⟩
        have h := nodup_subset_length_le _ _ hnd_map2 hsub
        rw [List.length_map] at h; exact h
      omega
    rw [List.map_congr_left hper_s]
    have hconst : ∀ (M : List (Fin N)) (c : Nat), (M.map (fun _ => c)).sum = c * M.length := by
      intro M c; induction M with
      | nil => simp
      | cons _ t iht => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, iht]; omega
    exact hconst SList Good.length
  -- Pigeonhole: since (tuples BList k) is nonempty (|A|, |S| ≥ 1 ⇒ |B| ≥ 1), there exists bs₀ with
  -- |B|^k * |fiberS bs₀| ≥ Good.length * |S|!
  have hBpos : 1 ≤ card B := by
    have hexA : ∃ a : Fin N, A a = true := by
      apply Classical.byContradiction; intro hno
      have h0 : card A = 0 := by
        unfold card; rw [List.countP_eq_zero]; intro a _ hAa; exact hno ⟨a, hAa⟩
      omega
    have hexS : ∃ s : Fin N, S s = true := by
      apply Classical.byContradiction; intro hno
      have h0 : card S = 0 := by
        unfold card; rw [List.countP_eq_zero]; intro s _ hSs; exact hno ⟨s, hSs⟩
      omega
    rcases hexA with ⟨a, hAa⟩; rcases hexS with ⟨s, hSs⟩
    have hBmem : B (G.add a s) = true := (sumset_iff G A S (G.add a s)).mpr ⟨a, s, hAa, hSs, rfl⟩
    have hmem : G.add a s ∈ BList := List.mem_filter.mpr ⟨List.mem_finRange _, hBmem⟩
    have hpos : 0 < BList.length := List.length_pos_of_mem hmem
    change 1 ≤ card B; rw [← hBlen]; exact hpos
  have hTne : tuples BList k ≠ [] := by
    intro h0
    have hlen0 := congrArg List.length h0
    rw [tuples_length, hBlen, List.length_nil] at hlen0
    have hpos_pow : 0 < card B ^ k := Nat.pow_pos (by omega)
    omega
  have hpigeon : ∃ bs₀ ∈ tuples BList k,
      Good.length * SList.length ≤ (tuples BList k).length * (fiberS bs₀).length := by
    have hmax : ∀ (L : List (List (Fin N))), L ≠ [] →
        ∃ x ∈ L, (L.map (fun bs => (fiberS bs).length)).sum ≤ L.length * (fiberS x).length := by
      intro L; induction L with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _
        cases t with
        | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
        | cons b bs =>
          rcases ih (by simp) with ⟨m0, hm0, hle⟩
          by_cases hcmp : (fiberS m0).length ≤ (fiberS a).length
          · refine ⟨a, List.mem_cons_self .., ?_⟩
            have h1 := Nat.mul_le_mul_left (b :: bs).length hcmp
            have h2 : (a :: b :: bs).length * (fiberS a).length =
                (b :: bs).length * (fiberS a).length + (fiberS a).length := Nat.succ_mul _ _
            rw [List.map_cons, List.sum_cons, h2]; omega
          · refine ⟨m0, List.mem_cons_of_mem a hm0, ?_⟩
            have h2 : (a :: b :: bs).length * (fiberS m0).length =
                (b :: bs).length * (fiberS m0).length + (fiberS m0).length := Nat.succ_mul _ _
            rw [List.map_cons, List.sum_cons, h2]; omega
    rcases hmax (tuples BList k) hTne with ⟨bs₀, hbs₀, hle⟩
    rw [hsum_fibers] at hle
    exact ⟨bs₀, hbs₀, hle⟩
  rcases hpigeon with ⟨bs₀, _, hfib_ge⟩
  rw [tuples_length, hBlen, hSlen] at hfib_ge
  -- Define X : Fin N → Bool as membership in fiberS bs₀!
  let X : Fin N → Bool := fun s => S s && decide (unshiftTuple s bs₀ ∈ Good)
  have hXcard : card X = (fiberS bs₀).length := by
    unfold card fiberS SList
    rw [List.countP_eq_length_filter]
    have hfilt_and : ∀ (L : List (Fin N)) (P Q : Fin N → Bool),
        L.filter (fun s => P s && Q s) = (L.filter P).filter Q := by
      intro L P Q; induction L with
      | nil => rfl
      | cons a t iht =>
        simp only [List.filter_cons]
        cases P a
        · simp [iht]
        · simp only [Bool.true_and, ite_true, List.filter_cons]; cases Q a <;> simp [iht]
    rw [hfilt_and]
  refine ⟨X, ?_, ?_, ?_⟩
  · intro s hXs; unfold X at hXs; rw [Bool.and_eq_true] at hXs; exact hXs.1
  · rw [hXcard]
    calc card A ^ k * card S ≤ (2 * Good.length) * card S := Nat.mul_le_mul_right _ hGood_size
      _ = 2 * (Good.length * card S) := Nat.mul_assoc ..
      _ ≤ 2 * (card B ^ k * (fiberS bs₀).length) := Nat.mul_le_mul_left 2 hfib_ge
      _ = 2 * card B ^ k * (fiberS bs₀).length := (Nat.mul_assoc ..).symm
  · intro s₁ s₂ hX1 hX2
    unfold X at hX1 hX2; rw [Bool.and_eq_true] at hX1 hX2
    let xs₁ := unshiftTuple s₁ bs₀
    let xs₂ := unshiftTuple s₂ bs₀
    have hErr1 : Err xs₁ ≤ T := of_decide_eq_true (List.mem_filter.mp (of_decide_eq_true hX1.2)).2
    have hErr2 : Err xs₂ ≤ T := of_decide_eq_true (List.mem_filter.mp (of_decide_eq_true hX2.2)).2
    let t := G.sub s₁ s₂
    -- Key shift identity: ∑_{a ∈ xs₁} f((x - t) - a) = ∑_{a ∈ xs₂} f(x - a)!
    have hshift_eq : ∀ x : Fin N,
        intSum xs₁ (fun a => f (G.sub (G.sub x t) a)) = intSum xs₂ (fun a => f (G.sub x a)) := by
      intro x
      unfold xs₁ xs₂ unshiftTuple
      rw [intSum_map, intSum_map]
      apply intSum_congr; intro b _
      congr 1
      -- Prove G.sub (G.sub x (G.sub s₁ s₂)) (G.sub b s₁) = G.sub x (G.sub b s₂)!
      unfold t FinAbGroup.sub
      rw [G.neg_add_distrib, G.neg_add_distrib, G.neg_add_distrib, G.neg_neg, G.neg_neg]
      calc G.add (G.add x (G.add (G.neg s₁) s₂)) (G.add (G.neg b) s₁)
          = G.add x (G.add (G.add (G.neg s₁) s₂) (G.add (G.neg b) s₁)) := G.add_assoc _ _ _
        _ = G.add x (G.add (G.add (G.neg s₁) s₁) (G.add s₂ (G.neg b))) := by
            congr 1
            rw [G.add_comm (G.neg b) s₁, G.add_comm_mid (G.neg s₁) s₂ s₁ (G.neg b)]
        _ = G.add x (G.add (G.neg b) s₂) := by
            rw [G.neg_add, G.zero_add, G.add_comm s₂ (G.neg b)]
    -- Triangle inequality in L^(2m) via int_sub_pow_two_mul_le!
    let F₁ : Fin N → Int := fun x => (card A : Int) * intSum xs₁ (fun a => f (G.sub x a))
    let F₂ : Fin N → Int := fun x => (card A : Int) * intSum xs₂ (fun a => f (G.sub x a))
    have hF_eq : ∀ x : Fin N, F₁ (G.sub x t) = F₂ x := fun x => by
      unfold F₁ F₂; rw [hshift_eq x]
    have hpoint_tri : ∀ x ∈ List.finRange N,
        ((k : Int) * convSet G A f (G.sub x t) - (k : Int) * convSet G A f x) ^ (2 * m) ≤
        ((2 ^ (2 * m - 1) : Nat) : Int) *
          ((F₁ (G.sub x t) - (k : Int) * convSet G A f (G.sub x t)) ^ (2 * m) +
           (F₂ x - (k : Int) * convSet G A f x) ^ (2 * m)) := by
      intro x _
      have hdiff : (k : Int) * convSet G A f (G.sub x t) - (k : Int) * convSet G A f x =
          (F₂ x - (k : Int) * convSet G A f x) - (F₁ (G.sub x t) - (k : Int) * convSet G A f (G.sub x t)) := by
        rw [hF_eq x]; omega
      rw [hdiff]
      have htri := int_sub_pow_two_mul_le (F₂ x - (k : Int) * convSet G A f x)
        (F₁ (G.sub x t) - (k : Int) * convSet G A f (G.sub x t)) m hm
      rw [Int.add_comm] at htri; exact htri
    have hsum_tri := intSum_le (List.finRange N) _ _ hpoint_tri
    rw [intSum_mul_left, intSum_add] at hsum_tri
    have htrans1 : intSum (List.finRange N) (fun x => (F₁ (G.sub x t) - (k : Int) * convSet G A f (G.sub x t)) ^ (2 * m)) = Err xs₁ :=
      intSum_group_translate G t (fun x => (F₁ x - (k : Int) * convSet G A f x) ^ (2 * m))
    have htrans2 : intSum (List.finRange N) (fun x => (F₂ x - (k : Int) * convSet G A f x) ^ (2 * m)) = Err xs₂ := rfl
    rw [htrans1, htrans2] at hsum_tri
    have h2T : Err xs₁ + Err xs₂ ≤ 2 * T := by omega
    have hfinal := Int.le_trans hsum_tri (Int.mul_le_mul_of_nonneg_left h2T (Int.natCast_nonneg _))
    have hcoeff_fin : ((2 ^ (2 * m - 1) : Nat) : Int) * (2 * T) =
        ((2 * (4 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) : Nat) : Int) * lpNormPow f m := by
      unfold T Base
      have hnat : 2 ^ (2 * m - 1) * 4 * ((2 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m)) =
          2 * (4 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) := by
        have h4 : 4 = 2 * 2 := rfl
        have hpow2 : 2 ^ (2 * m - 1) * 2 = 2 ^ (2 * m) := by
          rw [← Nat.pow_succ]; congr 1; omega
        have h4m : 2 ^ (2 * m) * (2 * m) ^ (2 * m) = (4 * m) ^ (2 * m) := by
          rw [← Nat.mul_pow, ← Nat.mul_assoc]
        calc 2 ^ (2 * m - 1) * 4 * ((2 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m))
            = 2 * ((2 ^ (2 * m - 1) * 2) * (2 * m) ^ (2 * m)) * k ^ m * card A ^ (2 * m) := by
              rw [h4]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = 2 * (4 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) := by rw [hpow2, h4m]
      have h4i : (2 : Int) * (2 * ((((2 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) : Nat) : Int) * lpNormPow f m)) =
          ((4 : Nat) : Int) * ((((2 * m) ^ (2 * m) * k ^ m * card A ^ (2 * m) : Nat) : Int) * lpNormPow f m) := by
        rw [← Int.mul_assoc]; rfl
      rw [h4i, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.natCast_mul, ← Int.natCast_mul, hnat]
    rw [hcoeff_fin] at hfinal; exact hfinal

/-! ### Section 6: Kelley–Meka `L^(2m)` Convolution–Energy Bridge on ALL `FinAbGroup N`! -/

/-- Indicator function `1_B : Fin N → Int` (`1` if `B x = true`, `0` otherwise). -/
def indInt {N : Nat} (B : Fin N → Bool) (x : Fin N) : Int := if B x then 1 else 0

/-- **CROWN THEOREM 4.2 (`kelley_meka_L2m_energy_bridge`):**
    For EVERY finite abelian group `G` on `Fin N`, EVERY `A, B : Fin N → Bool`, and EVERY `m ≥ 1`:
      `(|A| * |B|)^(2m) ≤ |A + B|^(2m - 1) * ∑_{x ∈ G} (A * 1_B)(x)^(2m)`!
    Direct pure-`Int` Hölder bridge powering Kelley–Meka / Bloom–Sisask density-increment steps! -/
theorem kelley_meka_L2m_energy_bridge {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (m : Nat) (hm : 1 ≤ m) :
    (((card A * card B) ^ (2 * m) : Nat) : Int) ≤
    ((card (sumset G A B) ^ (2 * m - 1) : Nat) : Int) *
      intSum (List.finRange N) (fun x => (convSet G A (indInt B) x) ^ (2 * m)) := by
  let SList := (List.finRange N).filter (sumset G A B)
  have hSlen : SList.length = card (sumset G A B) := by
    unfold SList card; rw [List.countP_eq_length_filter]
  -- 1) convSet G A (indInt B) x = 0 whenever x ∉ A + B!
  have hsupp : ∀ x : Fin N, sumset G A B x = false → convSet G A (indInt B) x = 0 := by
    intro x hnot
    unfold convSet
    have h0 : ∀ a ∈ (List.finRange N).filter A, indInt B (G.sub x a) = 0 := by
      intro a ha
      have hAa : A a = true := (List.mem_filter.mp ha).2
      unfold indInt
      cases hB : B (G.sub x a)
      · rfl
      · exfalso
        have hmem : sumset G A B x = true :=
          (sumset_iff G A B x).mpr ⟨a, G.sub x a, hAa, hB, by rw [G.add_comm, G.sub_add_cancel]⟩
        rw [hnot] at hmem; cases hmem
    rw [intSum_congr _ _ (fun _ => 0) h0, intSum_zero]
  -- 2) ∑_{x ∈ A + B} (A * 1_B)(x) = |A| * |B|!
  have htot : intSum SList (fun x => convSet G A (indInt B) x) = ((card A * card B : Nat) : Int) := by
    have h1 := intSum_filter_add (List.finRange N) (sumset G A B) (fun x => convSet G A (indInt B) x)
    have hzero_out : intSum ((List.finRange N).filter (fun x => !sumset G A B x)) (fun x => convSet G A (indInt B) x) = 0 := by
      rw [intSum_congr _ _ (fun _ => 0) (fun x hx => by
        have h := (List.mem_filter.mp hx).2
        have hf : sumset G A B x = false := by
          cases hss : sumset G A B x
          · rfl
          · rw [hss] at h; cases h
        exact hsupp x hf), intSum_zero]
    rw [hzero_out, Int.add_zero] at h1
    rw [h1]; unfold convSet; rw [intSum_swap]
    have hper_a : ∀ a ∈ (List.finRange N).filter A,
        intSum (List.finRange N) (fun x => indInt B (G.sub x a)) = (card B : Int) := by
      intro a _
      rw [intSum_group_translate G a (indInt B)]
      unfold indInt card
      have haux : ∀ (L : List (Fin N)), intSum L (fun x => if B x then 1 else 0) = (L.countP B : Int) := by
        intro L; induction L with
        | nil => rfl
        | cons x t iht =>
          simp only [intSum_cons, List.countP_cons, iht]
          cases B x <;> simp <;> omega
      exact haux (List.finRange N)
    rw [intSum_congr _ _ _ hper_a, intSum_const, ← List.countP_eq_length_filter]
    unfold card; rw [Int.natCast_mul]
  -- 3) Apply even-power Jensen on SList and extend sum from SList to List.finRange N!
  have hj := int_jensen_even_pow SList (fun x => convSet G A (indInt B) x) m hm
  rw [htot, hSlen, ← Int.natCast_pow] at hj
  have hsum_eq : intSum SList (fun x => (convSet G A (indInt B) x) ^ (2 * m)) ≤
      intSum (List.finRange N) (fun x => (convSet G A (indInt B) x) ^ (2 * m)) := by
    have hsp := intSum_filter_add (List.finRange N) (sumset G A B) (fun x => (convSet G A (indInt B) x) ^ (2 * m))
    have hnn : 0 ≤ intSum ((List.finRange N).filter (fun x => !sumset G A B x)) (fun x => (convSet G A (indInt B) x) ^ (2 * m)) :=
      intSum_nonneg _ _ (fun x _ => int_pow_two_mul_nonneg _ m)
    change intSum SList (fun x => (convSet G A (indInt B) x) ^ (2 * m)) +
        intSum ((List.finRange N).filter (fun x => !sumset G A B x)) (fun x => (convSet G A (indInt B) x) ^ (2 * m)) =
        intSum (List.finRange N) (fun x => (convSet G A (indInt B) x) ^ (2 * m)) at hsp
    omega
  exact Int.le_trans hj (Int.mul_le_mul_of_nonneg_left hsum_eq (by omega : (0 : Int) ≤ ((card (sumset G A B) ^ (2 * m - 1) : Nat) : Int)))

end Frontier85.P04
