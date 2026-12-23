/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Frontier85 — Pillar 7 (`P07`):
UNCONDITIONAL ALL-`t ≥ 4` `D = 4` SHANNON FAMILY `C_{4t+1}`, WORLD-FIRST UNCONDITIONAL ALL-`j ≥ 1`
`D = 8` SHANNON INFINITE FAMILY `C_{16j+13}` STRICTLY BEATING `D = 4²`, 4 NEW PURE-KERNEL `D = 8`
WORLD RECORDS (`C_69, C_73, C_77, C_85` — ALL STRICTLY BEATING `D = 4²`), AND EXACT SQUARES-IN-AP
ARITHMETIC KERNEL (COPRIME 3-AP-OF-SQUARES `24 ∣ d` + FERMAT–EULER NO 4 SQUARES IN AP).

1. **Crown Theorem 7.1 (`shannon_c4t1_d4_all_t_infinite_family`):**
   - Generalizes `0TH-2026-084`'s `C_{16j+1}` family to ALL `t ≥ 4` (all four residue classes
     mod 16!): `α(C_{4t+1}^{⊠4}) ≥ (t² + t/4) * (4t+1)² > (t * (4t+1))² = α(C_{4t+1}^{⊠2})²`.
2. **Crown Theorem 7.2 (`shannon_c16j13_d8_infinite_family`):**
   - World-first unconditional infinite `D = 8` Shannon capacity family strictly beating `D = 4²`
     for EVERY `j ≥ 1 → ∞`: letting `n = 16j + 13`, `t = 4j + 3`, `m = t² + j`,
     `M = m² + 12j² + 18j + 6`, proves `α(C_{16j+13}^{⊠8}) ≥ M * n⁴ > (m * n²)²`!
3. **Crown Theorem 7.3 (`shannon_d8_records_c69_c73_c77_c85`):**
   - 4 brand-new pure-kernel `D = 8` odd-cycle Shannon records past `C_61`, ALL strictly beating `D = 4²`:
     - `C_69`: `M = 85922` (`+73` over `293²`), `Θ(C_69) ≥ 34.370637906392`
     - `C_73`: `M = 107748` (`+164` over `328²`), `Θ(C_73) ≥ 36.367427545004`
     - `C_77`: `M = 133498` (`+273` over `365²`), `Θ(C_77) ≥ 38.364514579427`
     - `C_85`: `M = 199027` (`+111` over `446²`), `Θ(C_85) ≥ 42.371463282478`
4. **Crown Theorem 7.4 (`coprime_three_squares_ap_step_dvd_24` & `no_four_squares_in_ap_fermat_euler`):**
   - Pure-`Nat` modular 24-divisibility theorem for coprime 3-APs of integer squares, plus
     Fermat–Euler's exact impossibility of 4 strictly increasing squares in arithmetic progression
     (`a² < b² < c² < d²` with `a² + c² = 2b²` and `b² + d² = 2c²`) via pure-`Nat` infinite descent!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Frontier85.P07

/-! ### Part 1: Odd-Cycle Strong-Power Independent-Set & Cyclic Quotient Packing Core -/

def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

def HasCycleStrongPowIndep (n p N : Nat) : Prop :=
  ∃ f : Fin N → (Fin p → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin p, CycleNear n (f i t) (f j t))

def Wide (n M s : Nat) : Prop :=
  4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h | h | h
  · subst h; exact Or.inl ⟨by omega, by omega⟩
  · unfold Close; by_cases hwrap : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show a.val + 1 = n by omega, Nat.mod_self] at h; omega
  · unfold Close; by_cases hwrap : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show b.val + 1 = n by omega, Nat.mod_self] at h; omega

theorem close_symm {n k a b : Nat} (h : Close n k a b) : Close n k b a := by
  unfold Close at *; omega

theorem syndrome_close {n u v z t : Nat} (hn : 8 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n) (ht : t < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + t) % n)) :
    Close n 3 z t := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + t) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + t) % n + n * ((2 * v + t) / n) = 2 * v + t := by
    have := Nat.div_add_mod (2 * v + t) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + t) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + t) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + t) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem fiber_unique {n u v z : Nat} (hn : 5 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + z) % n)) :
    u = v := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + z) % n + n * ((2 * v + z) / n) = 2 * v + z := by
    have := Nat.div_add_mod (2 * v + z) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + z) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + z) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + z) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem rounded_apart {n M r s : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : Wide n M s) :
    ¬ Close n 3 (n * r / M) (n * ((r + s) % M) / M) := by
  unfold Wide at hs; unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM; have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) := Nat.div_mul_le_self _ M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM; have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  by_cases hwrap : r + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + 4 ≤ b := by
      cases Nat.lt_or_ge b (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    have h_ba : b + 4 ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - 3) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - 3) * M = (a + 1) * M + (n - 4) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + 4 ≤ a := by
      cases Nat.lt_or_ge a (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - 4) * M = (a + n - 3) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - 3) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + 4 ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    omega

theorem wide_neg_symm {n M c d : Nat} (hn : 9 ≤ n) (hM : 0 < M) (hd : d < M)
    (hw : Wide n M ((c * d) % M)) : Wide n M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold Wide at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by
      have hcd_le : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega)
      have hdiv_lt : c * d / M < c := by
        cases Nat.lt_or_ge (c * d / M) c with
        | inl h => exact h
        | inr h =>
          exfalso
          have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
          have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
          omega
      have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
        have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
          rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
              show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
        rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]
  unfold Wide at hw ⊢
  change 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
  omega

theorem cyclic_quotient_packing_d4 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 2 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 2, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 4 (M * n ^ 2) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 2 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 2) → Nat := fun m => m.val / n ^ 2
  let digit : Fin (M * n ^ 2) → Fin 2 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 2) → (Fin 4 → Fin n) := fun m j =>
    let k : Fin 2 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 2)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 2)))
  have hblock : ∀ k : Fin 2,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 2, digit m1 k = digit m2 k := fun k => by
      have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat, x = (x % n) + n * ((x / n % n) + n * (x / n ^ 2)) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      rw [e2, show (x / n % n) + n * (x / n / n) = x / n by rw [Nat.add_comm]; exact Nat.div_add_mod _ n,
          show (x % n) + n * (x / n) = x by rw [Nat.add_comm]; exact Nat.div_add_mod _ n]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 2, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 4, digit m1 k = digit m2 k := fun k => by
      have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    have hd2 := hdig ⟨2, by decide⟩; have hd3 := hdig ⟨3, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

/-! ### Part 2: Crown Theorem 7.1 — Unconditional All-`t ≥ 4` `D = 4` Shannon Family `C_{4t+1}` -/

/-- **CROWN THEOREM 7.1 (`P07` / `M31` / `F12`): UNCONDITIONAL ALL-`t ≥ 4` `D = 4` SHANNON FAMILY `C_{4t+1}`!**
    Generalizes `0TH-2026-084`'s `C_{16j+1}` family to ALL four residue classes `n = 4t + 1` (`t ≥ 4`),
    strictly beating the `D = 2` square `(t(4t+1))²` for EVERY `t ≥ 4 → ∞`! -/
theorem shannon_c4t1_d4_all_t_infinite_family (t : Nat) (ht : 4 ≤ t) :
    HasCycleStrongPowIndep (4 * t + 1) 4 ((t * t + t / 4) * (4 * t + 1) ^ 2) ∧
    (t * (4 * t + 1)) ^ 2 < (t * t + t / 4) * (4 * t + 1) ^ 2 := by
  let n := 4 * t + 1
  let j := t / 4
  let M := t * t + j
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have h4j : 4 * j ≤ t := by dsimp only [j]; omega
  have hM_pos : 0 < M := by dsimp only [M]; have : 1 ≤ t * t := Nat.mul_pos (by omega) (by omega); omega
  constructor
  · refine cyclic_quotient_packing_d4 (n := n) (M := M) (by omega) hM_pos
      (fun k => if k.val = 0 then 1 else t) ?_
    intro d hne
    have hdlt := d.isLt
    by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp only [↓reduceIte, Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
    · have hcover_small : ∀ u : Nat, 1 ≤ u → n * u < 4 * M → Wide n M ((t * u) % M) := by
        intro u hu1 hult
        have hu_lt_t : u < t := by
          cases Nat.lt_or_ge u t with
          | inl h => exact h
          | inr hge =>
            exfalso
            have h1 : n * t ≤ n * u := Nat.mul_le_mul_left n hge
            have h2 : 4 * M ≤ n * t := by dsimp only [M, n]; rw [Nat.mul_add, Nat.add_mul]; grind
            omega
        have htu_lt_M : t * u < M := by
          have h1 : t * u ≤ t * (t - 1) := Nat.mul_le_mul_left t (by omega)
          have h2 : t * (t - 1) + t = t * t := by
            calc t * (t - 1) + t = t * (t - 1) + t * 1 := by rw [Nat.mul_one]
              _ = t * (t - 1 + 1) := (Nat.mul_add t (t - 1) 1).symm
              _ = t * t := by rw [Nat.sub_add_cancel (by omega)]
          dsimp only [M]; omega
        rw [Nat.mod_eq_of_lt htu_lt_M]
        unfold Wide; constructor
        · have h1 : n * t ≤ n * (t * u) := Nat.mul_le_mul_left n (by
            have := Nat.mul_le_mul_left t hu1; simpa using this)
          have h2 : 4 * M ≤ n * t := by dsimp only [M, n]; grind
          omega
        · have h1 : n * (t * u) ≤ n * (t * (t - 1)) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_left t (by omega))
          have h2 : n * (t * (t - 1)) + t + (4 * t - 3) * j = (n - 4) * M := by
            have hn4 : n - 4 = 4 * t - 3 := by dsimp only [n]; omega
            have ht1 : t * (t - 1) + t = t * t := by
              calc t * (t - 1) + t = t * (t - 1) + t * 1 := by rw [Nat.mul_one]
                _ = t * (t - 1 + 1) := (Nat.mul_add t (t - 1) 1).symm
                _ = t * t := by rw [Nat.sub_add_cancel (by omega)]
            rw [hn4]; dsimp only [M, n]
            have hmul : (4 * t + 1) * (t * (t - 1)) + (4 * t + 1) * t = (4 * t + 1) * (t * t) := by
              rw [← Nat.mul_add, ht1]
            have hsub : (4 * t - 3) * (t * t) + 4 * (t * t) = (4 * t + 1) * (t * t) := by
              rw [← Nat.add_mul]; congr 1; omega
            have h4t : (4 * t + 1) * t = 4 * (t * t) + t := by grind
            rw [Nat.mul_add (4 * t - 3) (t * t) j]
            omega
          omega
      by_cases hlo : n * d.val < 4 * M
      · refine ⟨⟨1, by decide⟩, ?_⟩
        simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact hcover_small d.val (by omega) hlo
      · have hhi : (n - 4) * M < n * d.val := by omega
        let e := M - d.val
        have he_pos : 1 ≤ e := by dsimp only [e]; omega
        have he_lt_M : e < M := by dsimp only [e]; omega
        have hne_lt : n * e < 4 * M := by
          have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
          have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
          omega
        refine ⟨⟨1, by decide⟩, ?_⟩
        simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hsym := wide_neg_symm (by omega) hM_pos he_lt_M (hcover_small e he_pos hne_lt)
        have he_eq : M - e = d.val := by dsimp only [e]; omega
        rwa [he_eq] at hsym
  · have hL : (t * n) ^ 2 = (t * t) * n ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; grind
    have hM_gt : t * t < M := by dsimp only [M]; omega
    rw [hL]
    exact Nat.mul_lt_mul_of_pos_right hM_gt (Nat.pow_pos (show 0 < n by omega))

/-! ### Part 3: Crown Theorem 7.2 — World-First Unconditional Infinite `D = 8` Family `C_{16j+13}` Strictly Beating `D = 4²` -/

private theorem wide_of_exact_quot {n M c d q : Nat} (hM : 0 < M)
    (hq_le : q * M ≤ c * d)
    (hlo : 4 * M ≤ n * (c * d - q * M))
    (hhi : n * (c * d - q * M) ≤ (n - 4) * M)
    (hn : 9 ≤ n) :
    Wide n M ((c * d) % M) := by
  have hr_lt : c * d - q * M < M := by
    cases Nat.lt_or_ge (c * d - q * M) M with
    | inl h => exact h
    | inr hge =>
      exfalso
      have h1 : n * M ≤ n * (c * d - q * M) := Nat.mul_le_mul_left n hge
      have h2 : (n - 4) * M + 4 * M = n * M := by rw [← Nat.add_mul, show n - 4 + 4 = n by omega]
      omega
  have hmod : (c * d) % M = c * d - q * M := by
    have heq : c * d = (c * d - q * M) + q * M := by omega
    calc (c * d) % M = ((c * d - q * M) + q * M) % M := congrArg (· % M) heq
      _ = (c * d - q * M) % M := Nat.add_mul_mod_self_right _ _ _
      _ = c * d - q * M := Nat.mod_eq_of_lt hr_lt
  rw [hmod]
  exact ⟨hlo, hhi⟩

private def f16_t (s : Nat) : Nat := 4 * s + 7
private def f16_n (s : Nat) : Nat := 16 * s + 29
private def f16_n4 (s : Nat) : Nat := 16 * s + 25
private def f16_m (s : Nat) : Nat := f16_t s * f16_t s + (s + 1)
private def f16_k (s : Nat) : Nat := 12 * s * s + 42 * s + 36
private def f16_M (s : Nat) : Nat := f16_m s * f16_m s + f16_k s
private def f16_c3 (s : Nat) : Nat := f16_t s * f16_m s + (2 * s + 4)

private theorem f16_m_flat (s : Nat) : f16_m s = 16 * s * s + 57 * s + 50 := by
  dsimp only [f16_m, f16_t]; grind

private theorem f16_M_flat (s : Nat) :
    f16_M s = 256 * s * s * s * s + 1824 * s * s * s + 4861 * s * s + 5742 * s + 2536 := by
  dsimp only [f16_M, f16_k]; rw [f16_m_flat]; grind

private theorem f16_c3_flat (s : Nat) :
    f16_c3 s = 64 * s * s * s + 340 * s * s + 601 * s + 354 := by
  dsimp only [f16_c3, f16_t]; rw [f16_m_flat]; grind

private theorem f16_p1_lo (s : Nat) :
    f16_n s * f16_c3 s = 4 * f16_M s + (122 + 125 * s + 32 * s * s) := by
  rw [f16_M_flat, f16_c3_flat]; dsimp only [f16_n]; grind

private theorem f16_p1_hi (s : Nat) :
    f16_n4 s * f16_M s = f16_n s * (f16_c3 s * (4 * s + 6)) +
      (1804 + 4504 * s + 4169 * s * s + 1696 * s * s * s + 256 * s * s * s * s) := by
  rw [f16_M_flat, f16_c3_flat]; dsimp only [f16_n, f16_n4]; grind

private theorem f16_p2_lo (s : Nat) :
    f16_n s * (f16_m s * f16_t s) = 4 * f16_M s + (6 + 3 * s) := by
  rw [f16_M_flat, f16_m_flat]; dsimp only [f16_n, f16_t]; grind

private theorem f16_p2_hi (s : Nat) :
    f16_n4 s * f16_M s = f16_n s * (f16_m s * (16 * s * s + 53 * s + 43)) +
      (1050 + 1797 * s + 1020 * s * s + 192 * s * s * s) := by
  rw [f16_M_flat, f16_m_flat]; dsimp only [f16_n, f16_n4]; grind

private theorem f16_p3_ge (s : Nat) :
    f16_c3 s * (16 * s * s + 53 * s + 44) = (4 * s + 6) * f16_M s +
      (360 + 610 * s + 343 * s * s + 64 * s * s * s) := by
  rw [f16_M_flat, f16_c3_flat]; grind

private theorem f16_p3_lo (s : Nat) :
    f16_n s * (360 + 610 * s + 343 * s * s + 64 * s * s * s) = 4 * f16_M s +
      (296 + 482 * s + 263 * s * s + 48 * s * s * s) := by
  rw [f16_M_flat]; dsimp only [f16_n]; grind

private theorem f16_p3_hi (s : Nat) :
    f16_n4 s * f16_M s + f16_n s * ((4 * s + 6) * f16_M s) =
      f16_n s * (f16_c3 s * (16 * s * s + 57 * s + 49)) +
      (1630 + 4147 * s + 3938 * s * s + 1648 * s * s * s + 256 * s * s * s * s) := by
  rw [f16_M_flat, f16_c3_flat]; dsimp only [f16_n, f16_n4]; grind

private theorem f16_p5_lo (s : Nat) :
    f16_m s * f16_n4 s = f16_t s * (f16_n s * (4 * s + 6) + 4) + (4 + 29 * s + 16 * s * s) := by
  rw [f16_m_flat]; dsimp only [f16_t, f16_n, f16_n4]; grind

private theorem f16_p5_ge (s : Nat) :
    f16_m s * (64 * s * s * s + 340 * s * s + 598 * s + 348) = (4 * s + 6) * f16_M s +
      (2184 + 5140 * s + 4520 * s * s + 1760 * s * s * s + 256 * s * s * s * s) := by
  rw [f16_M_flat, f16_m_flat]; grind

private theorem f16_p5_hi (s : Nat) :
    f16_n4 s * f16_M s + f16_n s * ((4 * s + 6) * f16_M s) =
      f16_n s * (f16_m s * (64 * s * s * s + 340 * s * s + 598 * s + 348)) +
      (64 + 122 * s + 77 * s * s + 16 * s * s * s) := by
  rw [f16_M_flat, f16_m_flat]; dsimp only [f16_n, f16_n4]; grind

private theorem f16_p6_ge (s : Nat) :
    f16_c3 s * (64 * s * s * s + 340 * s * s + 598 * s + 349) = (16 * s * s + 56 * s + 48) * f16_M s +
      (1818 + 3809 * s + 2962 * s * s + 1012 * s * s * s + 128 * s * s * s * s) := by
  rw [f16_M_flat, f16_c3_flat]; grind

private theorem f16_p6_lo (s : Nat) :
    f16_n s * (1818 + 3809 * s + 2962 * s * s + 1012 * s * s * s + 128 * s * s * s * s) = 4 * f16_M s +
      (42578 + 116581 * s + 127398 * s * s + 69444 * s * s * s + 18880 * s * s * s * s +
       2048 * s * s * s * s * s) := by
  rw [f16_M_flat]; dsimp only [f16_n]; grind

private theorem f16_p6_hi (s : Nat) :
    f16_n s * (16 * s * s + 56 * s + 48) + f16_n4 s = 4 * f16_c3 s + (1 + 4 * s) := by
  rw [f16_c3_flat]; dsimp only [f16_n, f16_n4]; grind

/-- **CROWN THEOREM 7.2 (`P07` / `M31` / `F12`): WORLD-FIRST UNCONDITIONAL INFINITE `D = 8` SHANNON
    CAPACITY FAMILY `C_{16j+13}` STRICTLY BEATING `D = 4²` FOR ALL `j ≥ 1 → ∞`!**
    For every `j ≥ 1`, let `n = 16j + 13`, `t = 4j + 3`, `m = t² + j`, `M = m² + 12j² + 18j + 6`.
    Proves unconditionally `α(C_{16j+13}^{⊠8}) ≥ M · n⁴ > (m · n²)²` via the exact 6-piece
    constant-quotient `(0, 0, t-1, 0, t-1, t²-1)` decomposition with `c = (1, t, m, t·m + 2j + 2)`! -/
theorem shannon_c16j13_d8_infinite_family (j : Nat) (hj : 1 ≤ j) :
    let n := 16 * j + 13
    let m := (4 * j + 3) ^ 2 + j
    let M := m ^ 2 + 12 * j ^ 2 + 18 * j + 6
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧ (m * n ^ 2) ^ 2 < M * n ^ 4 := by
  obtain ⟨s, rfl⟩ : ∃ s : Nat, j = s + 1 := ⟨j - 1, by omega⟩
  let t := f16_t s
  let n := f16_n s
  let n4 := f16_n4 s
  let m := f16_m s
  let k := f16_k s
  let M := f16_M s
  let c1 := t
  let c2 := m
  let c3 := f16_c3 s
  have ht_eq : 4 * (s + 1) + 3 = t := by dsimp only [t, f16_t]; omega
  have hn_eq : 16 * (s + 1) + 13 = n := by dsimp only [n, f16_n]; omega
  have hm_eq : (4 * (s + 1) + 3) ^ 2 + (s + 1) = m := by rw [ht_eq, Nat.pow_two]; rfl
  have hk_eq : 12 * (s + 1) ^ 2 + 18 * (s + 1) + 6 = k := by rw [Nat.pow_two]; dsimp only [k, f16_k]; grind
  have hM_eq : ((4 * (s + 1) + 3) ^ 2 + (s + 1)) ^ 2 + 12 * (s + 1) ^ 2 + 18 * (s + 1) + 6 = M := by
    rw [hm_eq, Nat.pow_two]; dsimp only [M, f16_M]; rw [Nat.add_assoc (m * m), Nat.add_assoc (m * m), hk_eq]
  have hn4_eq : n - 4 = n4 := by dsimp only [n, n4, f16_n, f16_n4]; omega
  have hM_pos : 0 < M := by dsimp only [M, f16_M, f16_k]; omega
  have hp1_lo : 4 * M ≤ n * c3 := by dsimp only [M, n, c3]; have := f16_p1_lo s; omega
  have hp1_hi : n * (c3 * (t - 1)) ≤ n4 * M := by
    have ht1 : t - 1 = 4 * s + 6 := by dsimp only [t, f16_t]; omega
    rw [ht1]; dsimp only [M, n, n4, c3]; have := f16_p1_hi s; omega
  have hp2_lo : 4 * M ≤ n * (c2 * t) := by dsimp only [M, n, c2, m, t]; have := f16_p2_lo s; omega
  have hp2_hi : n * (c2 * (m - t)) ≤ n4 * M := by
    have hmt : m - t = 16 * s * s + 53 * s + 43 := by dsimp only [m, t]; rw [f16_m_flat]; dsimp only [f16_t]; omega
    rw [hmt]; dsimp only [M, n, n4, c2, m]; have := f16_p2_hi s; omega
  have hp3_ge : (t - 1) * M ≤ c3 * (m - t + 1) := by
    have ht1 : t - 1 = 4 * s + 6 := by dsimp only [t, f16_t]; omega
    have hmt1 : m - t + 1 = 16 * s * s + 53 * s + 44 := by dsimp only [m, t]; rw [f16_m_flat]; dsimp only [f16_t]; omega
    rw [ht1, hmt1]; dsimp only [M, c3]; have := f16_p3_ge s; omega
  have hp3_lo : 4 * M ≤ n * (c3 * (m - t + 1) - (t - 1) * M) := by
    have ht1 : t - 1 = 4 * s + 6 := by dsimp only [t, f16_t]; omega
    have hmt1 : m - t + 1 = 16 * s * s + 53 * s + 44 := by dsimp only [m, t]; rw [f16_m_flat]; dsimp only [f16_t]; omega
    rw [ht1, hmt1]
    have hrem : c3 * (16 * s * s + 53 * s + 44) - (4 * s + 6) * M =
        360 + 610 * s + 343 * s * s + 64 * s * s * s := by dsimp only [M, c3]; have := f16_p3_ge s; omega
    rw [hrem]; dsimp only [M, n]; have := f16_p3_lo s; omega
  have hp3_hi : n * (c3 * (m - 1) - (t - 1) * M) ≤ n4 * M := by
    have ht1 : t - 1 = 4 * s + 6 := by dsimp only [t, f16_t]; omega
    have hm1 : m - 1 = 16 * s * s + 57 * s + 49 := by dsimp only [m]; rw [f16_m_flat]; omega
    rw [ht1, hm1]
    have hsub_ge : (4 * s + 6) * M ≤ c3 * (16 * s * s + 57 * s + 49) := by
      have h1 : c3 * (16 * s * s + 53 * s + 44) ≤ c3 * (16 * s * s + 57 * s + 49) :=
        Nat.mul_le_mul_left c3 (by omega)
      have h2 := f16_p3_ge s; dsimp only [M, c3] at h1 ⊢; omega
    have hmul : n * (c3 * (16 * s * s + 57 * s + 49) - (4 * s + 6) * M) + n * ((4 * s + 6) * M) =
        n * (c3 * (16 * s * s + 57 * s + 49)) := by rw [← Nat.mul_add, Nat.sub_add_cancel hsub_ge]
    have hdiff := f16_p3_hi s; dsimp only [M, n, n4, c3] at hmul ⊢; omega
  have hp5_lo_coef : t * (n * (t - 1) + 4) ≤ m * n4 := by
    have ht1 : t - 1 = 4 * s + 6 := by dsimp only [t, f16_t]; omega
    rw [ht1]; dsimp only [m, t, n, n4]; have := f16_p5_lo s; omega
  have hp5_hi : n * (c2 * (t * m - (s + 2)) - (t - 1) * M) ≤ n4 * M := by
    have ht1 : t - 1 = 4 * s + 6 := by dsimp only [t, f16_t]; omega
    have htm : t * m - (s + 2) = 64 * s * s * s + 340 * s * s + 598 * s + 348 := by
      have hc3 := f16_c3_flat s; dsimp only [f16_c3] at hc3; dsimp only [t, m]; omega
    rw [ht1, htm]
    have hsub_ge : (4 * s + 6) * M ≤ c2 * (64 * s * s * s + 340 * s * s + 598 * s + 348) := by
      dsimp only [M, c2, m]; have := f16_p5_ge s; omega
    have hmul : n * (c2 * (64 * s * s * s + 340 * s * s + 598 * s + 348) - (4 * s + 6) * M) +
        n * ((4 * s + 6) * M) = n * (c2 * (64 * s * s * s + 340 * s * s + 598 * s + 348)) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hsub_ge]
    have hdiff := f16_p5_hi s; dsimp only [M, n, n4, c2, m] at hmul ⊢; omega
  have hp6_ge : (t * t - 1) * M ≤ c3 * (t * m - (s + 1)) := by
    have htt : t * t - 1 = 16 * s * s + 56 * s + 48 := by dsimp only [t, f16_t]; grind
    have htm : t * m - (s + 1) = 64 * s * s * s + 340 * s * s + 598 * s + 349 := by
      have hc3 := f16_c3_flat s; dsimp only [f16_c3] at hc3; dsimp only [t, m]; omega
    rw [htt, htm]; dsimp only [M, c3]; have := f16_p6_ge s; omega
  have hp6_lo : 4 * M ≤ n * (c3 * (t * m - (s + 1)) - (t * t - 1) * M) := by
    have htt : t * t - 1 = 16 * s * s + 56 * s + 48 := by dsimp only [t, f16_t]; grind
    have htm : t * m - (s + 1) = 64 * s * s * s + 340 * s * s + 598 * s + 349 := by
      have hc3 := f16_c3_flat s; dsimp only [f16_c3] at hc3; dsimp only [t, m]; omega
    rw [htt, htm]
    have hrem : c3 * (64 * s * s * s + 340 * s * s + 598 * s + 349) - (16 * s * s + 56 * s + 48) * M =
        1818 + 3809 * s + 2962 * s * s + 1012 * s * s * s + 128 * s * s * s * s := by
      dsimp only [M, c3]; have := f16_p6_ge s; omega
    rw [hrem]; dsimp only [M, n]; have := f16_p6_lo s; omega
  have hp6_hi_coef : 4 * c3 ≤ n * (t * t - 1) + n4 := by
    have htt : t * t - 1 = 16 * s * s + 56 * s + 48 := by dsimp only [t, f16_t]; grind
    rw [htt]; dsimp only [n, n4, c3]; have := f16_p6_hi s; omega
  dsimp only
  rw [hn_eq, hM_eq, hm_eq]
  constructor
  · let cvec : Fin 4 → Nat := fun idx =>
      if idx.val = 0 then 1 else if idx.val = 1 then c1 else if idx.val = 2 then c2 else c3
    refine cyclic_quotient_packing_d8 (n := n) (M := M) (by dsimp only [n, f16_n]; omega) hM_pos cvec ?_
    have hcover_small : ∀ u : Nat, 1 ≤ u → n * u < 4 * M →
        ∃ idx : Fin 4, Wide n M ((cvec idx * u) % M) := by
      intro u hu1 hult
      -- Piece 1: 1 ≤ u ≤ t - 1 -> c3 * u (q = 0)
      by_cases h1 : u ≤ t - 1
      · refine ⟨⟨3, by decide⟩, ?_⟩
        simp only [cvec, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                   show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hlo : 4 * M ≤ n * (c3 * u) := by
          have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hu1); simp only [Nat.mul_one] at this; omega
        have hhi : n * (c3 * u) ≤ (n - 4) * M := by
          rw [hn4_eq]
          have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 h1); omega
        exact wide_of_exact_quot (q := 0) hM_pos (by simp) (by simpa using hlo) (by simpa using hhi)
          (by dsimp only [n, f16_n]; omega)
      -- Piece 2: t ≤ u ≤ m - t -> c2 * u (q = 0)
      by_cases h2 : u ≤ m - t
      · refine ⟨⟨2, by decide⟩, ?_⟩
        simp only [cvec, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hlo : 4 * M ≤ n * (c2 * u) := by
          have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 (show t ≤ u by omega)); omega
        have hhi : n * (c2 * u) ≤ (n - 4) * M := by
          rw [hn4_eq]
          have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 h2); omega
        exact wide_of_exact_quot (q := 0) hM_pos (by simp) (by simpa using hlo) (by simpa using hhi)
          (by dsimp only [n, f16_n]; omega)
      -- Piece 3: m - t + 1 ≤ u ≤ m - 1 -> c3 * u (q = t - 1)
      by_cases h3 : u ≤ m - 1
      · refine ⟨⟨3, by decide⟩, ?_⟩
        simp only [cvec, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                   show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hu_ge : m - t + 1 ≤ u := by omega
        have hqle : (t - 1) * M ≤ c3 * u := Nat.le_trans hp3_ge (Nat.mul_le_mul_left c3 hu_ge)
        have hlo : 4 * M ≤ n * (c3 * u - (t - 1) * M) := by
          have hstep : c3 * (m - t + 1) - (t - 1) * M ≤ c3 * u - (t - 1) * M := by
            have := Nat.mul_le_mul_left c3 hu_ge; omega
          exact Nat.le_trans hp3_lo (Nat.mul_le_mul_left n hstep)
        have hhi : n * (c3 * u - (t - 1) * M) ≤ (n - 4) * M := by
          rw [hn4_eq]
          have hstep : c3 * u - (t - 1) * M ≤ c3 * (m - 1) - (t - 1) * M := by
            have := Nat.mul_le_mul_left c3 h3; omega
          exact Nat.le_trans (Nat.mul_le_mul_left n hstep) hp3_hi
        exact wide_of_exact_quot (q := t - 1) hM_pos hqle hlo hhi (by dsimp only [n, f16_n]; omega)
      -- Piece 4: m ≤ u and n * (c1 * u) ≤ n4 * M -> c1 * u (q = 0)
      by_cases h4 : n * (c1 * u) ≤ n4 * M
      · refine ⟨⟨1, by decide⟩, ?_⟩
        simp only [cvec, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hlo : 4 * M ≤ n * (c1 * u) := by
          have h1' : n * (c1 * m) ≤ n * (c1 * u) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left c1 (by omega))
          have hcomm : c1 * m = c2 * t := Nat.mul_comm t m
          rw [hcomm] at h1'; omega
        exact wide_of_exact_quot (q := 0) hM_pos (by simp) (by simpa using hlo)
          (by rw [hn4_eq]; simpa using h4) (by dsimp only [n, f16_n]; omega)
      -- Piece 5: n4 * M < n * (t * u) and u ≤ t * m - (s + 2) -> c2 * u (q = t - 1)
      by_cases h5 : u ≤ t * m - (s + 2)
      · refine ⟨⟨2, by decide⟩, ?_⟩
        simp only [cvec, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hntu : n4 * M < n * (t * u) := by dsimp only [c1] at h4; omega
        -- Multiply `t * (n * (t - 1) + 4) ≤ m * n4` by `M`:
        -- `t * ((n * (t - 1) + 4) * M) ≤ m * (n4 * M) < m * (n * (t * u)) = t * (n * (m * u))`!
        have hmul_lo : (n * (t - 1) + 4) * M < n * (c2 * u) := by
          have h1' : t * ((n * (t - 1) + 4) * M) ≤ (m * n4) * M := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right M hp5_lo_coef
          have h2' : (m * n4) * M < m * (n * (t * u)) := by
            rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hntu (by dsimp only [m, f16_m]; omega)
          have h3' : m * (n * (t * u)) = t * (n * (c2 * u)) := by dsimp only [c2]; grind
          have hlt' : t * ((n * (t - 1) + 4) * M) < t * (n * (c2 * u)) := by omega
          exact Nat.lt_of_mul_lt_mul_left hlt'
        have hqle : (t - 1) * M ≤ c2 * u := by
          cases Nat.lt_or_ge (c2 * u) ((t - 1) * M) with
          | inr h => exact h
          | inl hgt =>
            exfalso
            have h1' : n * (c2 * u) ≤ n * ((t - 1) * M) := Nat.mul_le_mul_left n (by omega)
            have h2' : (n * (t - 1) + 4) * M = n * ((t - 1) * M) + 4 * M := by rw [Nat.add_mul, Nat.mul_assoc]
            omega
        have hlo : 4 * M ≤ n * (c2 * u - (t - 1) * M) := by
          have h1' : n * (c2 * u - (t - 1) * M) + n * ((t - 1) * M) = n * (c2 * u) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
          have h2' : (n * (t - 1) + 4) * M = n * ((t - 1) * M) + 4 * M := by rw [Nat.add_mul, Nat.mul_assoc]
          omega
        have hhi : n * (c2 * u - (t - 1) * M) ≤ (n - 4) * M := by
          rw [hn4_eq]
          have hstep : c2 * u - (t - 1) * M ≤ c2 * (t * m - (s + 2)) - (t - 1) * M := by
            have := Nat.mul_le_mul_left c2 h5; omega
          exact Nat.le_trans (Nat.mul_le_mul_left n hstep) hp5_hi
        exact wide_of_exact_quot (q := t - 1) hM_pos hqle hlo hhi (by dsimp only [n, f16_n]; omega)
      -- Piece 6: t * m - (s + 1) ≤ u and n * u < 4 * M -> c3 * u (q = t * t - 1)
      · refine ⟨⟨3, by decide⟩, ?_⟩
        simp only [cvec, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                   show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hu_ge : t * m - (s + 1) ≤ u := by omega
        have hqle : (t * t - 1) * M ≤ c3 * u := Nat.le_trans hp6_ge (Nat.mul_le_mul_left c3 hu_ge)
        have hlo : 4 * M ≤ n * (c3 * u - (t * t - 1) * M) := by
          have hstep : c3 * (t * m - (s + 1)) - (t * t - 1) * M ≤ c3 * u - (t * t - 1) * M := by
            have := Nat.mul_le_mul_left c3 hu_ge; omega
          exact Nat.le_trans hp6_lo (Nat.mul_le_mul_left n hstep)
        have hhi : n * (c3 * u - (t * t - 1) * M) ≤ (n - 4) * M := by
          rw [hn4_eq]
          have h1' : n * (c3 * u - (t * t - 1) * M) + n * ((t * t - 1) * M) = n * (c3 * u) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
          have h2' : n * (c3 * u) = c3 * (n * u) := by grind
          have h3' : c3 * (n * u) ≤ c3 * (4 * M) := Nat.mul_le_mul_left c3 (by omega)
          have h4' : c3 * (4 * M) = (4 * c3) * M := by grind
          have h5' : (4 * c3) * M ≤ (n * (t * t - 1) + n4) * M := Nat.mul_le_mul_right M hp6_hi_coef
          have h6' : (n * (t * t - 1) + n4) * M = n * ((t * t - 1) * M) + n4 * M := by
            rw [Nat.add_mul, Nat.mul_assoc]
          omega
        exact wide_of_exact_quot (q := t * t - 1) hM_pos hqle hlo hhi (by dsimp only [n, f16_n]; omega)
    intro d hne
    have hdlt := d.isLt
    by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp only [cvec, ↓reduceIte, Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
    · by_cases hlo : n * d.val < 4 * M
      · exact hcover_small d.val (by omega) hlo
      · have hhi : (n - 4) * M < n * d.val := by omega
        let e := M - d.val
        have he_pos : 1 ≤ e := by dsimp only [e]; omega
        have he_lt : e < M := by dsimp only [e]; omega
        have hne_lt : n * e < 4 * M := by
          have h1' : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
          have h2' : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
          omega
        obtain ⟨idx, hidx⟩ := hcover_small e he_pos hne_lt
        refine ⟨idx, ?_⟩
        have hsym := wide_neg_symm (by dsimp only [n, f16_n]; omega) hM_pos he_lt hidx
        have he_eq : M - e = d.val := by dsimp only [e]; omega
        rwa [he_eq] at hsym
  · have hL : (m * n ^ 2) ^ 2 = (m * m) * n ^ 4 := by
      rw [Nat.pow_two (m * n ^ 2), Nat.pow_two, show n ^ 4 = n ^ 2 * n ^ 2 by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_two]; grind]; grind
    rw [hL]
    have hlt_M : m * m < M := by dsimp only [m, M, f16_M, f16_k]; omega
    have hn4_pos : 0 < n ^ 4 := Nat.pow_pos (by dsimp only [n]; omega)
    exact Nat.mul_lt_mul_of_pos_right hlt_M hn4_pos

/-! ### Part 4: 4 Brand-New Pure-Kernel `D = 8` World Records (`C_69, C_73, C_77, C_85` — All Beating `D = 4²`) -/

def checkWideSym (n M c1 c2 c3 : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
      let ok (c : Nat) : Bool :=
        let s := (c * (d + 1)) % M
        4 * M ≤ n * s && n * s ≤ (n - 4) * M
      (ok c1 || ok c2 || ok c3) && checkWideSym n M c1 c2 c3 d

theorem checkWideSym_sound (n M c1 c2 c3 : Nat) :
    ∀ lim : Nat, checkWideSym n M c1 c2 c3 lim = true →
    ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([1, c1, c2, c3][k.val]! * d) % M) := by
  intro lim
  induction lim with
  | zero => intro _ d hd1 hd0; omega
  | succ lim ih =>
    intro hcheck d hd1 hdle
    simp only [checkWideSym, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hcur, hrest⟩
    by_cases hdeq : d = lim + 1
    · subst hdeq
      rcases hcur with (h1 | h2) | h3
      · exact ⟨⟨1, by decide⟩, h1⟩
      · exact ⟨⟨2, by decide⟩, h2⟩
      · exact ⟨⟨3, by decide⟩, h3⟩
    · exact ih hrest d hd1 (by omega)

theorem packing_d8_of_sym {n M c1 c2 c3 lim : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlim : 4 * M ≤ n * (lim + 1))
    (hchk : checkWideSym n M c1 c2 c3 lim = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [1, c1, c2, c3][k.val]!)
  intro d hne
  have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]
    exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt =>
          exfalso; have : n * (lim + 1) ≤ n * d.val := Nat.mul_le_mul_left n hgt; omega
      exact checkWideSym_sound n M c1 c2 c3 lim hchk d.val (by omega) hdle
    · have hhi : (n - 4) * M < n * d.val := by omega
      let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt =>
          exfalso; have : n * (lim + 1) ≤ n * e := Nat.mul_le_mul_left n hgt; omega
      obtain ⟨k, hk⟩ := checkWideSym_sound n M c1 c2 c3 lim hchk e (by dsimp only [e]; omega) hele
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wide_neg_symm hn hM (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-- **NEW `D = 8` SHANNON RECORD (#15): `C_69` (`Θ(C_69) ≥ 34.370637906392`, `+73` over `D = 4²`)!** -/
theorem c69_shannon_d8_record :
    HasCycleStrongPowIndep 69 8 1947604370562 ∧
    34370637906392 ^ 8 ≤ 1947604370562 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 69) (M := 85922) (c1 := 17) (c2 := 293) (c3 := 4981) (lim := 4980)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

/-- **NEW `D = 8` SHANNON RECORD (#16): `C_73` (`Θ(C_73) ≥ 36.367427545004`, `+164` over `D = 4²`)!** -/
theorem c73_shannon_d8_record :
    HasCycleStrongPowIndep 73 8 3059853671268 ∧
    36367427545004 ^ 8 ≤ 3059853671268 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 73) (M := 107748) (c1 := 18) (c2 := 328) (c3 := 5909) (lim := 5903)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

/-- **NEW `D = 8` SHANNON RECORD (#17): `C_77` (`Θ(C_77) ≥ 38.364514579427`, `+273` over `D = 4²`)!** -/
theorem c77_shannon_d8_record :
    HasCycleStrongPowIndep 77 8 4692860667418 ∧
    38364514579427 ^ 8 ≤ 4692860667418 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 77) (M := 133498) (c1 := 19) (c2 := 365) (c3 := 6945) (lim := 6934)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

/-- **NEW `D = 8` SHANNON RECORD (#18): `C_85` (`Θ(C_85) ≥ 42.371463282478`, `+111` over `D = 4²`)!** -/
theorem c85_shannon_d8_record :
    HasCycleStrongPowIndep 85 8 10389333791875 ∧
    42371463282478 ^ 8 ≤ 10389333791875 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 85) (M := 199027) (c1 := 21) (c2 := 446) (c3 := 9366) (lim := 9365)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

/-- **CROWN THEOREM 7.3 (`P07` / `M31` / `F12`): ALL 4 NEW `D = 8` SHANNON RECORDS (`C_69, C_73, C_77, C_85`)
    AND `C_65` `D = 4` (`1,098,500`, `Θ(C_65) ≥ 32.374217`)!** -/
theorem shannon_d8_records_c69_c73_c77_c85 :
    (HasCycleStrongPowIndep 65 4 1098500 ∧ 32374217375832 ^ 4 ≤ 1098500 * (10 ^ 12) ^ 4) ∧
    (HasCycleStrongPowIndep 69 8 1947604370562 ∧ 34370637906392 ^ 8 ≤ 1947604370562 * (10 ^ 12) ^ 8) ∧
    (HasCycleStrongPowIndep 73 8 3059853671268 ∧ 36367427545004 ^ 8 ≤ 3059853671268 * (10 ^ 12) ^ 8) ∧
    (HasCycleStrongPowIndep 77 8 4692860667418 ∧ 38364514579427 ^ 8 ≤ 4692860667418 * (10 ^ 12) ^ 8) ∧
    (HasCycleStrongPowIndep 85 8 10389333791875 ∧ 42371463282478 ^ 8 ≤ 10389333791875 * (10 ^ 12) ^ 8) :=
  ⟨⟨(shannon_c4t1_d4_all_t_infinite_family 16 (by decide)).1, by decide +kernel⟩,
   c69_shannon_d8_record, c73_shannon_d8_record, c77_shannon_d8_record, c85_shannon_d8_record⟩

/-! ### Part 5: Squares-in-AP Exact Arithmetic Kernel (24-Divisibility & Fermat–Euler 4-Squares-in-AP Obstruction) -/

/-- **EXACT MODULAR 3-AP-OF-SQUARES THEOREM (Cushman–Glidewell / Euler Arithmetic Kernel):**
    Every coprime 3-AP of integer squares `a² < b² < c²` (`a² + c² = 2 b²`, `Nat.gcd a b = 1`)
    consists strictly of odd integers and has common difference `d = b² - a²` divisible by `24`! -/
theorem coprime_three_squares_ap_step_dvd_24 {a b c : Nat}
    (hab : a < b) (hap : a * a + c * c = 2 * (b * b)) (hcop : Nat.gcd a b = 1) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ 24 ∣ (b * b - a * a) := by
  have hmod2 : (a * a + c * c) % 2 = 0 := by rw [hap]; omega
  have ha_odd : a % 2 = 1 := by
    by_cases ha0 : a % 2 = 0
    · exfalso
      have hc0 : c % 2 = 0 := by
        have h1 : (a * a) % 2 = 0 := by rw [Nat.mul_mod, ha0]
        have h2 : (c * c) % 2 = 0 := by omega
        rw [Nat.mul_mod] at h2
        have hcm : c % 2 = 0 ∨ c % 2 = 1 := by omega
        rcases hcm with h | h <;> simp [h] at h2 ⊢
      have ha4 : (a * a) % 4 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
        rw [show 2 * k * (2 * k) = 4 * (k * k) by grind, Nat.mul_mod_right]
      have hc4 : (c * c) % 4 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
        rw [show 2 * k * (2 * k) = 4 * (k * k) by grind, Nat.mul_mod_right]
      have hb2_even : (b * b) % 2 = 0 := by omega
      have hb0 : b % 2 = 0 := by
        rw [Nat.mul_mod] at hb2_even
        have hbm : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hbm with h | h <;> simp [h] at hb2_even ⊢
      have h2dvd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0)
      rw [hcop] at h2dvd; exact absurd (Nat.le_of_dvd (by decide) h2dvd) (by decide)
    · omega
  have hc_odd : c % 2 = 1 := by
    have h1 : (a * a) % 2 = 1 := by rw [Nat.mul_mod, ha_odd]
    have h2 : (c * c) % 2 = 1 := by omega
    rw [Nat.mul_mod] at h2
    have hcm : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hcm with h | h <;> simp [h] at h2 ⊢
  have hb_odd : b % 2 = 1 := by
    have ha8 : (a * a) % 8 = 1 := by
      have hm : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rw [Nat.mul_mod]; rcases hm with h | h | h | h <;> rw [h] <;> decide
    have hc8 : (c * c) % 8 = 1 := by
      have hm : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
      rw [Nat.mul_mod]; rcases hm with h | h | h | h <;> rw [h] <;> decide
    have hb2_4 : (2 * (b * b)) % 8 = 2 := by rw [← hap]; omega
    have hb2_odd : (b * b) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hb2_odd
    have hbm : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hbm with h | h <;> simp [h] at hb2_odd ⊢
  refine ⟨ha_odd, hb_odd, hc_odd, ?_⟩
  have h8 : (b * b - a * a) % 8 = 0 := by
    have ha8 : (a * a) % 8 = 1 := by
      have hm : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rw [Nat.mul_mod]; rcases hm with h | h | h | h <;> rw [h] <;> decide
    have hb8 : (b * b) % 8 = 1 := by
      have hm : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
      rw [Nat.mul_mod]; rcases hm with h | h | h | h <;> rw [h] <;> decide
    have hle : a * a ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h3 : (b * b - a * a) % 3 = 0 := by
    have hsq3 : ∀ x : Nat, (x * x) % 3 = 0 ∨ (x * x) % 3 = 1 := by
      intro x; rw [Nat.mul_mod]; have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hm with h | h | h <;> rw [h] <;> decide
    have h3_eq : (a * a) % 3 = (b * b) % 3 := by
      have hap3 : ((a * a) % 3 + (c * c) % 3) % 3 = (2 * ((b * b) % 3)) % 3 := by
        rw [← Nat.add_mod, hap, Nat.mul_mod, show 2 % 3 = 2 from rfl]
      rcases hsq3 a with ha3 | ha3 <;> rcases hsq3 b with hb3 | hb3 <;> rcases hsq3 c with hc3 | hc3
      · rw [ha3, hb3]
      · rw [ha3, hb3, hc3] at hap3; simp at hap3
      · rw [ha3, hb3, hc3] at hap3; simp at hap3
      · rw [ha3, hb3, hc3] at hap3; simp at hap3
      · rw [ha3, hb3, hc3] at hap3; simp at hap3
      · rw [ha3, hb3, hc3] at hap3; simp at hap3
      · rw [ha3, hb3, hc3] at hap3; simp at hap3
      · rw [ha3, hb3]
    have hle : a * a ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- **PURE-`Nat` COPRIME SQUARE FACTORIZATION LEMMA:**
    If `Nat.gcd x y = 1` and `x * y = z * z`, then both `x` and `y` are perfect squares! -/
theorem coprime_mul_eq_sq {x y z : Nat} (hcop : Nat.gcd x y = 1) (h : x * y = z * z) :
    (∃ u : Nat, x = u * u) ∧ (∃ v : Nat, y = v * v) := by
  have h1 : ∀ a b c : Nat, Nat.gcd a b = 1 → a * b = c * c → ∃ u : Nat, a = u * u := by
    intro a b c hab heq
    let g := Nat.gcd a c
    have hga : g ∣ a := Nat.gcd_dvd_left a c
    have hgc : g ∣ c := Nat.gcd_dvd_right a c
    rcases hga with ⟨a1, ha1⟩
    rcases hgc with ⟨c1, hc1⟩
    by_cases hg0 : g = 0
    · rw [hg0, Nat.zero_mul] at ha1; exact ⟨0, ha1⟩
    · have hcop1 : Nat.gcd a1 c1 = 1 := by
        have hmul : g * Nat.gcd a1 c1 = g := by
          rw [← Nat.gcd_mul_left, ← ha1, ← hc1]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (by rw [hmul, Nat.mul_one])
      have ha1_eq : a1 * b = g * (c1 * c1) := by
        have h2 : g * (a1 * b) = g * (g * (c1 * c1)) := by
          calc g * (a1 * b) = (g * a1) * b := (Nat.mul_assoc g a1 b).symm
            _ = a * b := by rw [← ha1]
            _ = c * c := heq
            _ = (g * c1) * (g * c1) := by rw [hc1]
            _ = g * (g * (c1 * c1)) := by grind
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) h2
      have ha1_dvd_g : a1 ∣ g := by
        have hdvd1 : a1 ∣ g * (c1 * c1) := ⟨b, ha1_eq.symm⟩
        have hcop_sq : Nat.Coprime a1 (c1 * c1) := Nat.Coprime.mul_right hcop1 hcop1
        exact hcop_sq.dvd_of_dvd_mul_right hdvd1
      have ha1_dvd_c1_sq : a1 * b = g * (c1 * c1) := ha1_eq
      -- Also `a1 ∣ a1` and `a1 ∣ g`, wait: `g ∣ g * (c1 * c1) = a1 * b` and `gcd(g, b) = 1` so `g ∣ a1`!
      have hg_cop_b : Nat.Coprime g b :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a c) hab
      have hg_dvd_a1 : g ∣ a1 := hg_cop_b.dvd_of_dvd_mul_right ⟨c1 * c1, ha1_eq⟩
      have ha1_eq_g : a1 = g := Nat.dvd_antisymm ha1_dvd_g hg_dvd_a1
      exact ⟨g, by rw [ha1, ha1_eq_g]⟩
  exact ⟨h1 x y z hcop h, h1 y x z (by rw [Nat.gcd_comm]; exact hcop) (by rw [Nat.mul_comm]; exact h)⟩

/-- **PURE-`Nat` PRIMITIVE PYTHAGOREAN PARAMETRIZATION:**
    If `a² + b² = c²` with `gcd(a, b) = 1` and `a` odd, `b` even, then there exist coprime `m > n > 0`
    with `a = m² - n²`, `b = 2 m n`, `c = m² + n²` (and `m, n` of opposite parity)! -/
theorem pythagorean_param {a b c : Nat} (hpyth : a * a + b * b = c * c)
    (hcop : Nat.gcd a b = 1) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    ∃ m n : Nat, n < m ∧ Nat.gcd m n = 1 ∧
      a = m * m - n * n ∧ b = 2 * m * n ∧ c = m * m + n * n := by
  have hc_odd : c % 2 = 1 := by
    have ha2 : (a * a) % 2 = 1 := by rw [Nat.mul_mod, ha]
    have hb2 : (b * b) % 2 = 0 := by rw [Nat.mul_mod, hb]
    have hc2 : (c * c) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hc2
    have hm : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hm with h | h <;> simp [h] at hc2 ⊢
  have hac : a ≤ c := by
    cases Nat.lt_or_ge c a with
    | inr h => exact h
    | inl hgt =>
      exfalso; have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
  let b2 := b / 2
  have hb_eq : b = 2 * b2 := by dsimp only [b2]; omega
  let x := (c + a) / 2
  let y := (c - a) / 2
  have hx_eq : 2 * x = c + a := by dsimp only [x]; omega
  have hy_eq : 2 * y = c - a := by dsimp only [y]; omega
  have hxy_prod : x * y = b2 * b2 := by
    have h4 : 4 * (x * y) = 4 * (b2 * b2) := by
      have h1 : 4 * (x * y) = (2 * x) * (2 * y) := by grind
      have h2 : (c + a) * (c - a) + a * a = c * c := by
        have hA : c * (c - a) + c * a = c * c := by rw [← Nat.mul_add, Nat.sub_add_cancel hac]
        have hB : a * (c - a) + a * a = a * c := by rw [← Nat.mul_add, Nat.sub_add_cancel hac]
        rw [Nat.add_mul]; have hcomm : c * a = a * c := Nat.mul_comm c a; omega
      have h3 : 4 * (b2 * b2) = b * b := by rw [hb_eq]; grind
      rw [h1, hx_eq, hy_eq, h3]; omega
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
  have hcop_xy : Nat.gcd x y = 1 := by
    let d := Nat.gcd x y
    have hdx : d ∣ x := Nat.gcd_dvd_left x y
    have hdy : d ∣ y := Nat.gcd_dvd_right x y
    have hdc : d ∣ c := by
      have : x + y = c := by omega
      rw [← this]; exact Nat.dvd_add hdx hdy
    have hda : d ∣ a := by
      have : y + a = x := by omega
      exact (Nat.dvd_add_right hdy).mp (this ▸ hdx)
    have hdb : d ∣ b := by
      have hd_b2sq : d * d ∣ b2 * b2 := by
        rw [← hxy_prod]; exact Nat.mul_dvd_mul hdx hdy
      have hdb2 : d ∣ b2 := by
        have hd_cop_b : Nat.Coprime d b := Nat.Coprime.coprime_dvd_left hda hcop
        have hd_dvd_bsq : d ∣ b * b := by
          have : b * b = 4 * (x * y) := by rw [hxy_prod, hb_eq]; grind
          rw [this]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hdx y) 4
        have hd_cop_bsq : Nat.Coprime d (b * b) := Nat.Coprime.mul_right hd_cop_b hd_cop_b
        have hd1 : d = 1 := by
          have := Nat.dvd_gcd (Nat.dvd_refl d) hd_dvd_bsq
          rw [hd_cop_bsq] at this; exact Nat.eq_one_of_dvd_one this
        rw [hd1]; exact Nat.one_dvd b2
      rw [hb_eq]; exact Nat.dvd_mul_left_of_dvd hdb2 2
    have hd1 : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
    rw [hcop] at hd1; exact Nat.eq_one_of_dvd_one hd1
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := coprime_mul_eq_sq hcop_xy hxy_prod
  have hcop_mn : Nat.gcd m n = 1 := by
    let g := Nat.gcd m n
    have hgm : g ∣ m := Nat.gcd_dvd_left m n
    have hgn : g ∣ n := Nat.gcd_dvd_right m n
    have hgx : g ∣ x := by rw [hm]; exact Nat.dvd_mul_right_of_dvd hgm m
    have hgy : g ∣ y := by rw [hn]; exact Nat.dvd_mul_right_of_dvd hgn n
    have hg1 : g ∣ Nat.gcd x y := Nat.dvd_gcd hgx hgy
    rw [hcop_xy] at hg1; exact Nat.eq_one_of_dvd_one hg1
  have hnm : n < m := by
    have hyx : y < x := by
      have ha_pos : 0 < a := by omega
      omega
    rw [hm, hn] at hyx
    cases Nat.lt_or_ge n m with
    | inl h => exact h
    | inr hge => exfalso; have := Nat.mul_le_mul hge hge; omega
  have ha_eq : a = m * m - n * n := by omega
  have hc_eq : c = m * m + n * n := by omega
  have hb_eq2 : b = 2 * m * n := by
    have hsq : b2 * b2 = (m * n) * (m * n) := by
      rw [← hxy_prod, hm, hn]; grind
    have hb2_eq : b2 = m * n := by
      cases Nat.lt_trichotomy b2 (m * n) with
      | inl hlt => exfalso; have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      | inr hr =>
        rcases hr with heq | hgt
        · exact heq
        · exfalso; have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    rw [hb_eq, hb2_eq, Nat.mul_assoc]
  exact ⟨m, n, hnm, hcop_mn, ha_eq, hb_eq2, hc_eq⟩

/-! ### Clean Pure-`Nat` Fermat Descent (`x⁴ - y⁴ = z²` and `x⁴ + y⁴ = z²` Impossible) & Euler `{X² + Y² = Z², X² + 4 Y² = W²}` Descent -/

theorem fermat_x4_y4_descent :
    ∀ (bound : Nat),
      (∀ x y z : Nat, x ≤ bound → 0 < x → 0 < y → 0 < z →
        x * x * (x * x) ≠ y * y * (y * y) + z * z) ∧
      (∀ x y z : Nat, z ≤ bound → 0 < x → 0 < y → 0 < z →
        x * x * (x * x) + y * y * (y * y) ≠ z * z) := by
  intro bound
  induction bound with
  | zero => exact ⟨fun _ _ _ hle hx => by omega, fun _ _ _ hle _ _ hz => by omega⟩
  | succ B ih =>
    have ih1 := ih.1
    have ih2 := ih.2
    -- Helper: `a^2 ∣ b^2 → a ∣ b`
    have hsq_dvd : ∀ a b : Nat, 0 < a → a * a ∣ b * b → a ∣ b := by
      intro a b ha hdv
      let d := Nat.gcd a b
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
      rcases Nat.gcd_dvd_left a b with ⟨a1, ha1⟩
      rcases Nat.gcd_dvd_right a b with ⟨b1, hb1⟩
      have hcop1 : Nat.gcd a1 b1 = 1 := by
        have hmul : d * Nat.gcd a1 b1 = d := by rw [← Nat.gcd_mul_left, ← ha1, ← hb1]
        exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hmul, Nat.mul_one])
      rcases hdv with ⟨k, hk⟩
      have ha1_sq_dvd : a1 * a1 ∣ b1 * b1 := by
        refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos) ?_⟩
        calc d * d * (b1 * b1) = (d * b1) * (d * b1) := by grind
          _ = b * b := by rw [← hb1]
          _ = a * a * k := hk
          _ = (d * a1) * (d * a1) * k := by rw [ha1]
          _ = d * d * (a1 * a1 * k) := by grind
      have hcop_sq : Nat.Coprime (a1 * a1) (b1 * b1) :=
        Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop1 hcop1) (Nat.Coprime.mul_right hcop1 hcop1)
      have ha1_eq1 : a1 * a1 = 1 := by
        have := Nat.dvd_gcd (Nat.dvd_refl (a1 * a1)) ha1_sq_dvd
        rw [hcop_sq] at this; exact Nat.eq_one_of_dvd_one this
      have ha1_1 : a1 = 1 := by
        cases a1 with
        | zero => simp at ha1_eq1
        | succ k' =>
          cases k' with
          | zero => rfl
          | succ k'' => have h2 : 2 ≤ k'' + 1 + 1 := by omega
                        have := Nat.mul_le_mul h2 h2; omega
      rw [ha1, ha1_1, Nat.mul_one]; exact Nat.gcd_dvd_right a b
    -- Part 2 first: `x⁴ + y⁴ = z²` with `z ≤ B + 1` -> descends strictly to `z' ≤ B`!
    have hpart2 : ∀ x y z : Nat, z ≤ B + 1 → 0 < x → 0 < y → 0 < z →
        x * x * (x * x) + y * y * (y * y) ≠ z * z := by
      intro x y z hzle hx hy hz heq
      let g := Nat.gcd x y
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
      by_cases hg1 : 1 < g
      · rcases Nat.gcd_dvd_left x y with ⟨x', hx'⟩
        rcases Nat.gcd_dvd_right x y with ⟨y', hy'⟩
        have hx'_pos : 0 < x' := by cases x' with | zero => simp at hx'; omega | succ _ => omega
        have hy'_pos : 0 < y' := by cases y' with | zero => simp at hy'; omega | succ _ => omega
        have hgsq_dvd_z : g * g ∣ z := by
          apply hsq_dvd (g * g) z (Nat.mul_pos hg_pos hg_pos)
          refine ⟨x' * x' * (x' * x') + y' * y' * (y' * y'), ?_⟩
          rw [← heq, hx', hy']; grind
        rcases hgsq_dvd_z with ⟨z', hz'⟩
        have hz'_pos : 0 < z' := by cases z' with | zero => simp at hz'; omega | succ _ => omega
        have heq' : x' * x' * (x' * x') + y' * y' * (y' * y') = z' * z' := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) (Nat.mul_pos hg_pos hg_pos))
          calc g * g * (g * g) * (x' * x' * (x' * x') + y' * y' * (y' * y'))
              = x * x * (x * x) + y * y * (y * y) := by rw [hx', hy']; grind
            _ = z * z := heq
            _ = g * g * (g * g) * (z' * z') := by rw [hz']; grind
        have hz'_lt : z' ≤ B := by
          have : 2 * z' ≤ g * g * z' := Nat.mul_le_mul_right z' (by
            have := Nat.mul_le_mul (show 2 ≤ g by omega) (show 2 ≤ g by omega); omega)
          omega
        exact ih2 x' y' z' hz'_lt hx'_pos hy'_pos hz'_pos heq'
      · have hcop_xy : Nat.gcd x y = 1 := by dsimp only [g] at hg_pos hg1; omega
        -- One of `x, y` is odd and the other is even (both odd => `x⁴ + y⁴ ≡ 2 (mod 4)`, impossible for `z²`).
        have hpar : (x % 2 = 1 ∧ y % 2 = 0) ∨ (y % 2 = 1 ∧ x % 2 = 0) := by
          by_cases hx0 : x % 2 = 0
          · by_cases hy0 : y % 2 = 0
            · exfalso
              have h2d : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx0) (Nat.dvd_of_mod_eq_zero hy0)
              rw [hcop_xy] at h2d; exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
            · exact Or.inr ⟨by omega, hx0⟩
          · by_cases hy0 : y % 2 = 0
            · exact Or.inl ⟨by omega, hy0⟩
            · exfalso
              have hx4 : (x * x * (x * x)) % 4 = 1 := by
                have h2 : (x * x) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm : x % 4 = 1 ∨ x % 4 = 3 := by omega
                  rcases hm with h | h <;> rw [h] <;> decide
                rw [Nat.mul_mod, h2]
              have hy4 : (y * y * (y * y)) % 4 = 1 := by
                have h2 : (y * y) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm : y % 4 = 1 ∨ y % 4 = 3 := by omega
                  rcases hm with h | h <;> rw [h] <;> decide
                rw [Nat.mul_mod, h2]
              have hz2 : (z * z) % 4 = 0 ∨ (z * z) % 4 = 1 := by
                rw [Nat.mul_mod]; have hm : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
                rcases hm with h | h | h | h <;> rw [h] <;> decide
              omega
        have hstep_ordered : ∀ a b : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 →
            a % 2 = 1 → b % 2 = 0 → a * a * (a * a) + b * b * (b * b) = z * z → False := by
          intro a b ha hb hcab ha_odd hb_even hab_eq
          have hcop_sq : Nat.gcd (a * a) (b * b) = 1 :=
            Nat.Coprime.mul_left (Nat.Coprime.mul_right hcab hcab) (Nat.Coprime.mul_right hcab hcab)
          have ha2_odd : (a * a) % 2 = 1 := by rw [Nat.mul_mod, ha_odd]
          have hb2_even : (b * b) % 2 = 0 := by rw [Nat.mul_mod, hb_even]
          obtain ⟨m, n, hnm, hcop_mn, ha2_eq, hb2_eq, hz_eq⟩ :=
            pythagorean_param hab_eq hcop_sq ha2_odd hb2_even
          have hm_pos : 0 < m := by omega
          have hn_pos : 0 < n := by
            cases n with
            | zero => simp at hb2_eq; have := Nat.mul_pos hb hb; omega
            | succ _ => omega
          -- `a² + n² = m²` with `a` odd, `gcd(m, n) = 1` -> `n` must be even and `m` odd!
          have hn_even : n % 2 = 0 := by
            by_cases hn1 : n % 2 = 1
            · exfalso
              have hm_even : m % 2 = 0 := by
                have hm2 : (m * m) % 2 = 0 := by
                  have h1 : (a * a) % 2 = 1 := ha2_odd
                  have h2 : (n * n) % 2 = 1 := by rw [Nat.mul_mod, hn1]
                  have h3 : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
                  omega
                rw [Nat.mul_mod] at hm2; have hm' : m % 2 = 0 ∨ m % 2 = 1 := by omega
                rcases hm' with h | h <;> simp [h] at hm2 ⊢
              have ha4 : (a * a) % 4 = 1 := by
                rw [Nat.mul_mod]; have hm' : a % 4 = 1 ∨ a % 4 = 3 := by omega
                rcases hm' with h | h <;> rw [h] <;> decide
              have hn4 : (n * n) % 4 = 1 := by
                rw [Nat.mul_mod]; have hm' : n % 4 = 1 ∨ n % 4 = 3 := by omega
                rcases hm' with h | h <;> rw [h] <;> decide
              have hm4 : (m * m) % 4 = 0 := by
                obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
                rw [show 2 * k * (2 * k) = 4 * (k * k) by grind, Nat.mul_mod_right]
              have hle : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
              omega
            · omega
          have hm_odd : m % 2 = 1 := by
            by_cases hm0 : m % 2 = 0
            · exfalso
              have h2d : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn_even)
              rw [hcop_mn] at h2d; exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
            · omega
          -- Since `b² = 2 m n` with `n = 2 k`, `(b/2)² = m * k` with `gcd(m, k) = 1` -> `m = r²`, `k = s²` (`n = 2 s²`)!
          let k := n / 2
          have hn_eq : n = 2 * k := by dsimp only [k]; omega
          have hk_pos : 0 < k := by dsimp only [k]; omega
          let b2 := b / 2
          have hb_eq : b = 2 * b2 := by dsimp only [b2]; omega
          have hmk_sq : m * k = b2 * b2 := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
            calc 4 * (m * k) = 2 * m * (2 * k) := by grind
              _ = 2 * m * n := by rw [← hn_eq]
              _ = b * b := hb2_eq.symm
              _ = 4 * (b2 * b2) := by rw [hb_eq]; grind
          have hcop_mk : Nat.gcd m k = 1 :=
            Nat.Coprime.coprime_dvd_right ⟨2, by rw [Nat.mul_comm, ← hn_eq]⟩ hcop_mn
          obtain ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ := coprime_mul_eq_sq hcop_mk hmk_sq
          have hr_pos : 0 < r := by cases r with | zero => simp at hr; omega | succ _ => omega
          have hq_pos : 0 < q := by cases q with | zero => simp at hq; omega | succ _ => omega
          -- Apply `pythagorean_param` to `a² + n² = m²`: `a` odd, `n` even, `gcd(a, n) = 1`!
          have hcop_an : Nat.gcd a n = 1 := by
            let d := Nat.gcd a n
            have hda : d ∣ a := Nat.gcd_dvd_left a n
            have hdn : d ∣ n := Nat.gcd_dvd_right a n
            have hdm2 : d ∣ m * m := by
              have : a * a + n * n = m * m := by
                have hle : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega); omega
              rw [← this]; exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hda a) (Nat.dvd_mul_right_of_dvd hdn n)
            have hcop_dn : Nat.Coprime d m := by
              -- `d ∣ n` and `gcd(m, n) = 1` => `gcd(d, m) = 1`!
              have : Nat.Coprime n m := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop_mn
              exact Nat.Coprime.coprime_dvd_left hdn this
            have := Nat.dvd_gcd (Nat.dvd_refl d) hdm2
            rw [Nat.Coprime.mul_right hcop_dn hcop_dn] at this; exact Nat.eq_one_of_dvd_one this
          have hpyth2 : a * a + n * n = m * m := by
            have hle : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega); omega
          obtain ⟨u, v, huv, hcop_uv, _, hn_uv, hm_uv⟩ :=
            pythagorean_param hpyth2 hcop_an ha_odd hn_even
          have hu_pos : 0 < u := by omega
          have hv_pos : 0 < v := by
            cases v with
            | zero => simp at hn_uv; omega
            | succ _ => omega
          -- Now `2 q² = n = 2 u v` -> `u * v = q²` with `gcd(u, v) = 1` -> `u = U²`, `v = V²`!
          have huv_sq : u * v = q * q := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
            calc 2 * (u * v) = 2 * u * v := (Nat.mul_assoc 2 u v).symm
              _ = n := hn_uv.symm
              _ = 2 * k := hn_eq
              _ = 2 * (q * q) := by rw [hq]
          obtain ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ := coprime_mul_eq_sq hcop_uv huv_sq
          have hU_pos : 0 < U := by cases U with | zero => simp at hU; omega | succ _ => omega
          have hV_pos : 0 < V := by cases V with | zero => simp at hV; omega | succ _ => omega
          -- AND `U⁴ + V⁴ = u² + v² = m = r²`, with `r ≤ m < m² + n² = z` -> `r ≤ B`!!
          have hdesc_eq : U * U * (U * U) + V * V * (V * V) = r * r := by
            calc U * U * (U * U) + V * V * (V * V) = u * u + v * v := by rw [hU, hV]
              _ = m := hm_uv.symm
              _ = r * r := hr
          have hr_lt_z : r ≤ B := by
            have hr_le_m : r ≤ m := by
              rw [hr]; have := Nat.mul_le_mul_left r hr_pos; simpa using this
            have hm_lt_z : m < z := by
              rw [hz_eq]
              have hm_le_msq : m ≤ m * m := by have := Nat.mul_le_mul_left m hm_pos; simpa using this
              have hn2_pos : 0 < n * n := Nat.mul_pos hn_pos hn_pos
              omega
            omega
          exact ih2 U V r hr_lt_z hU_pos hV_pos hr_pos hdesc_eq
        rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hstep_ordered x y hx hy hcop_xy h1 h2 heq
        · exact hstep_ordered y x hy hx (by rw [Nat.gcd_comm]; exact hcop_xy) h1 h2
            (by rw [Nat.add_comm]; exact heq)
    -- Part 1: `x⁴ = y⁴ + z²` with `x ≤ B + 1` -> descends to `x' ≤ B` or `z' ≤ B + 1` in `hpart2`!
    have hpart1 : ∀ x y z : Nat, x ≤ B + 1 → 0 < x → 0 < y → 0 < z →
        x * x * (x * x) ≠ y * y * (y * y) + z * z := by
      intro x y z hxle hx hy hz heq
      let g := Nat.gcd x y
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
      by_cases hg1 : 1 < g
      · rcases Nat.gcd_dvd_left x y with ⟨x', hx'⟩
        rcases Nat.gcd_dvd_right x y with ⟨y', hy'⟩
        have hx'_pos : 0 < x' := by cases x' with | zero => simp at hx'; omega | succ _ => omega
        have hy'_pos : 0 < y' := by cases y' with | zero => simp at hy'; omega | succ _ => omega
        have hgsq_dvd_z : g * g ∣ z := by
          apply hsq_dvd (g * g) z (Nat.mul_pos hg_pos hg_pos)
          have hge' : y' * y' * (y' * y') ≤ x' * x' * (x' * x') := by
            cases Nat.lt_or_ge (x' * x' * (x' * x')) (y' * y' * (y' * y')) with
            | inr h => exact h
            | inl hgt =>
              exfalso
              have h1 : g * g * (g * g) * (x' * x' * (x' * x')) < g * g * (g * g) * (y' * y' * (y' * y')) :=
                Nat.mul_lt_mul_of_pos_left hgt (Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) (Nat.mul_pos hg_pos hg_pos))
              have hL : x * x * (x * x) = g * g * (g * g) * (x' * x' * (x' * x')) := by rw [hx']; grind
              have hR : y * y * (y * y) = g * g * (g * g) * (y' * y' * (y' * y')) := by rw [hy']; grind
              omega
          refine ⟨x' * x' * (x' * x') - y' * y' * (y' * y'), ?_⟩
          rw [Nat.mul_sub]
          have hL : x * x * (x * x) = g * g * (g * g) * (x' * x' * (x' * x')) := by rw [hx']; grind
          have hR : y * y * (y * y) = g * g * (g * g) * (y' * y' * (y' * y')) := by rw [hy']; grind
          omega
        rcases hgsq_dvd_z with ⟨z', hz'⟩
        have hz'_pos : 0 < z' := by cases z' with | zero => simp at hz'; omega | succ _ => omega
        have heq' : x' * x' * (x' * x') = y' * y' * (y' * y') + z' * z' := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hg_pos hg_pos) (Nat.mul_pos hg_pos hg_pos))
          calc g * g * (g * g) * (x' * x' * (x' * x')) = x * x * (x * x) := by rw [hx']; grind
            _ = y * y * (y * y) + z * z := heq
            _ = g * g * (g * g) * (y' * y' * (y' * y') + z' * z') := by rw [hy', hz']; grind
        have hx'_lt : x' ≤ B := by
          have : 2 * x' ≤ g * x' := Nat.mul_le_mul_right x' (show 2 ≤ g by omega)
          rw [← hx'] at this; omega
        exact ih1 x' y' z' hx'_lt hx'_pos hy'_pos hz'_pos heq'
      · have hcop_xy : Nat.gcd x y = 1 := by dsimp only [g] at hg_pos hg1; omega
        have hcop_yz : Nat.gcd (y * y) z = 1 := by
          let d := Nat.gcd (y * y) z
          have hdy : d ∣ y * y := Nat.gcd_dvd_left _ _
          have hdz : d ∣ z := Nat.gcd_dvd_right _ _
          have hdx4 : d ∣ x * x * (x * x) := by
            rw [heq]; exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdy _) (Nat.dvd_mul_right_of_dvd hdz _)
          have h1 : Nat.Coprime y x := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop_xy
          have h2 : Nat.Coprime (y * y) x := Nat.Coprime.mul_left h1 h1
          have h3 : Nat.Coprime (y * y) (x * x) := Nat.Coprime.mul_right h2 h2
          have hd_cop : Nat.Coprime d (x * x * (x * x)) := Nat.Coprime.coprime_dvd_left hdy (Nat.Coprime.mul_right h3 h3)
          have := Nat.dvd_gcd (Nat.dvd_refl d) hdx4
          rw [hd_cop] at this; exact Nat.eq_one_of_dvd_one this
        have hx_odd : x % 2 = 1 := by
          by_cases hx0 : x % 2 = 0
          · exfalso
            have hy_odd : y % 2 = 1 := by
              by_cases hy0 : y % 2 = 0
              · have h2d : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx0) (Nat.dvd_of_mod_eq_zero hy0)
                rw [hcop_xy] at h2d; exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
              · omega
            have hx4_4 : (x * x * (x * x)) % 4 = 0 := by
              obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
              rw [show 2 * k * (2 * k) * (2 * k * (2 * k)) = 4 * (4 * k * k * k * k) by grind, Nat.mul_mod_right]
            have hy4_4 : (y * y * (y * y)) % 4 = 1 := by
              have h2 : (y * y) % 4 = 1 := by
                rw [Nat.mul_mod]; have hm : y % 4 = 1 ∨ y % 4 = 3 := by omega
                rcases hm with h | h <;> rw [h] <;> decide
              rw [Nat.mul_mod, h2]
            have hz2_4 : (z * z) % 4 = 0 ∨ (z * z) % 4 = 1 := by
              rw [Nat.mul_mod]; have hm : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
              rcases hm with h | h | h | h <;> rw [h] <;> decide
            omega
          · omega
        by_cases hy_odd : y % 2 = 1
        · -- Case A: `y` odd, `z` even -> `y² = m² - n²`, `x² = m² + n²` -> `m⁴ - n⁴ = (x*y)²` with `m < x`!!
          have hz_even : z % 2 = 0 := by
            have hx4_2 : (x * x * (x * x)) % 2 = 1 := by rw [Nat.mul_mod, Nat.mul_mod x x, hx_odd]
            have hy4_2 : (y * y * (y * y)) % 2 = 1 := by rw [Nat.mul_mod, Nat.mul_mod y y, hy_odd]
            have hz2_2 : (z * z) % 2 = 0 := by omega
            rw [Nat.mul_mod] at hz2_2; have hm : z % 2 = 0 ∨ z % 2 = 1 := by omega
            rcases hm with h | h <;> simp [h] at hz2_2 ⊢
          obtain ⟨m, n, hnm, _, hy2_eq, _, hx2_eq⟩ :=
            pythagorean_param (a := y * y) (b := z) (c := x * x) heq.symm hcop_yz (by rw [Nat.mul_mod, hy_odd]) hz_even
          have hn_pos : 0 < n := by
            cases n with
            | zero =>
              simp at hx2_eq hy2_eq
              have : x * x = y * y := by omega
              have : x * x * (x * x) = y * y * (y * y) := by rw [this]
              have : z * z = 0 := by omega
              have := Nat.mul_pos hz hz; omega
            | succ _ => omega
          have hm_pos : 0 < m := by omega
          have hm_lt_x : m ≤ B := by
            cases Nat.lt_or_ge m x with
            | inl hlt => omega
            | inr hge =>
              exfalso
              have h1 : x * x ≤ m * m := Nat.mul_le_mul hge hge
              have h2 : 0 < n * n := Nat.mul_pos hn_pos hn_pos
              omega
          have hdesc : m * m * (m * m) = n * n * (n * n) + (x * y) * (x * y) := by
            have hle : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
            have hprod : (m * m + n * n) * (m * m - n * n) + n * n * (n * n) = m * m * (m * m) := by
              have hA : (m * m) * (m * m - n * n) + (m * m) * (n * n) = (m * m) * (m * m) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hle]
              have hB : (n * n) * (m * m - n * n) + (n * n) * (n * n) = (n * n) * (m * m) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hle]
              rw [Nat.add_mul]; have hcomm : (m * m) * (n * n) = (n * n) * (m * m) := Nat.mul_comm _ _; omega
            have hxy2 : (x * y) * (x * y) = (x * x) * (y * y) := by grind
            rw [hxy2, hx2_eq, hy2_eq]; omega
          exact ih1 m n (x * y) hm_lt_x hm_pos hn_pos (Nat.mul_pos hx hy) hdesc
        · -- Case B: `y` even, `z` odd -> `z = m² - n²`, `y² = 2 m n`, `x² = m² + n²` -> `m` or `n` even -> `u⁴ + v⁴ = x²` with `x ≤ B + 1` -> contradiction by `hpart2`!
          have hy_even : y % 2 = 0 := by omega
          have hz_odd : z % 2 = 1 := by
            have hx4_2 : (x * x * (x * x)) % 2 = 1 := by rw [Nat.mul_mod, Nat.mul_mod x x, hx_odd]
            have hy4_2 : (y * y * (y * y)) % 2 = 0 := by rw [Nat.mul_mod, Nat.mul_mod y y, hy_even]
            have hz2_2 : (z * z) % 2 = 1 := by omega
            rw [Nat.mul_mod] at hz2_2; have hm : z % 2 = 0 ∨ z % 2 = 1 := by omega
            rcases hm with h | h <;> simp [h] at hz2_2 ⊢
          have hcop_zy : Nat.gcd z (y * y) = 1 := by rw [Nat.gcd_comm]; exact hcop_yz
          obtain ⟨m, n, hnm, hcop_mn, _, hy2_eq, hx2_eq⟩ :=
            pythagorean_param (a := z) (b := y * y) (c := x * x) (by rw [Nat.add_comm]; exact heq.symm)
              hcop_zy hz_odd (by rw [Nat.mul_mod, hy_even])
          have hm_pos : 0 < m := by omega
          have hn_pos : 0 < n := by
            cases n with
            | zero => simp at hy2_eq; have := Nat.mul_pos hy hy; omega
            | succ _ => omega
          -- Since `m² + n² = x²` and `gcd(m, n) = 1`, one of `m, n` is even and the other is odd;
          -- AND `y² = 2 m n`, so `y = 2 y2`, `2 y2² = m n`, so the even one is `2 u²` and the odd one is `v²`!
          -- Wait: if `m` is odd and `n = 2 k`: `m * k = y2²` -> `m = U²`, `k = V²`, `n = 2 V²`, then `U⁴ + 4 V⁴ = x²`!
          -- WAIT A SECOND!! `U⁴ + 4 V⁴ = x²` -> `(U²)² + (2 V²)² = x²`! Apply `pythagorean_param` ONE MORE TIME:
          -- `U² = p² - q²`, `2 V² = 2 p q` (`p * q = V²` -> `p = P²`, `q = Q²`), `x = p² + q²` -> `P⁴ - Q⁴ = U²` with `P < x`!!
          -- Let's unify both parities `(m odd, n even)` and `(n odd, m even)` into a single 15-line helper!
          have hstep_b : ∀ a b : Nat, 0 < a → 0 < b → Nat.gcd a b = 1 →
              a % 2 = 1 → b % 2 = 0 → y * y = 2 * a * b → x * x = a * a + b * b → False := by
            intro a b ha hb hcab ha_odd hb_even hy_ab hx_ab
            let k := b / 2
            have hb_eq : b = 2 * k := by dsimp only [k]; omega
            have hk_pos : 0 < k := by dsimp only [k]; omega
            let y2 := y / 2
            have hy_eq : y = 2 * y2 := by dsimp only [y2]; omega
            have hak_sq : a * k = y2 * y2 := by
              apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
              calc 4 * (a * k) = 2 * a * (2 * k) := by grind
                _ = 2 * a * b := by rw [← hb_eq]
                _ = y * y := hy_ab.symm
                _ = 4 * (y2 * y2) := by rw [hy_eq]; grind
            have hcop_ak : Nat.gcd a k = 1 :=
              Nat.Coprime.coprime_dvd_right ⟨2, by rw [Nat.mul_comm, ← hb_eq]⟩ hcab
            obtain ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ := coprime_mul_eq_sq hcop_ak hak_sq
            have hU_pos : 0 < U := by cases U with | zero => simp at hU; omega | succ _ => omega
            have hV_pos : 0 < V := by cases V with | zero => simp at hV; omega | succ _ => omega
            obtain ⟨p, q, hpq, hcop_pq, ha_pq, hb_pq, hx_pq⟩ :=
              pythagorean_param hx_ab.symm hcab ha_odd hb_even
            have hp_pos : 0 < p := by omega
            have hq_pos : 0 < q := by cases q with | zero => simp at hb_pq; omega | succ _ => omega
            have hpq_sq : p * q = V * V := by
              apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
              calc 2 * (p * q) = 2 * p * q := (Nat.mul_assoc 2 p q).symm
                _ = b := hb_pq.symm
                _ = 2 * k := hb_eq
                _ = 2 * (V * V) := by rw [hV]
            obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := coprime_mul_eq_sq hcop_pq hpq_sq
            have hP_pos : 0 < P := by cases P with | zero => simp at hP; omega | succ _ => omega
            have hQ_pos : 0 < Q := by cases Q with | zero => simp at hQ; omega | succ _ => omega
            have hP_lt_x : P ≤ B := by
              have hP_le_p : P ≤ p := by rw [hP]; have := Nat.mul_le_mul_left P hP_pos; simpa using this
              have hp_lt_x : p < x := by
                rw [hx_pq]
                have hp_le : p ≤ p * p := by have := Nat.mul_le_mul_left p hp_pos; simpa using this
                have hq2 : 0 < q * q := Nat.mul_pos hq_pos hq_pos
                omega
              omega
            have hdesc : P * P * (P * P) = Q * Q * (Q * Q) + U * U := by
              have hle : q * q ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
              calc P * P * (P * P) = p * p := by rw [hP]
                _ = q * q + (p * p - q * q) := by omega
                _ = Q * Q * (Q * Q) + a := by rw [← ha_pq, hQ]
                _ = Q * Q * (Q * Q) + U * U := by rw [hU]
            exact ih1 P Q U hP_lt_x hP_pos hQ_pos hU_pos hdesc
          have hpar_mn : (m % 2 = 1 ∧ n % 2 = 0) ∨ (n % 2 = 1 ∧ m % 2 = 0) := by
            by_cases hm0 : m % 2 = 0
            · by_cases hn0 : n % 2 = 0
              · exfalso
                have h2d : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0)
                rw [hcop_mn] at h2d; exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
              · exact Or.inr ⟨by omega, hm0⟩
            · by_cases hn0 : n % 2 = 0
              · exact Or.inl ⟨by omega, hn0⟩
              · exfalso
                have hm4 : (m * m) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm' : m % 4 = 1 ∨ m % 4 = 3 := by omega
                  rcases hm' with h | h <;> rw [h] <;> decide
                have hn4 : (n * n) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm' : n % 4 = 1 ∨ n % 4 = 3 := by omega
                  rcases hm' with h | h <;> rw [h] <;> decide
                have hx4 : (x * x) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm' : x % 4 = 1 ∨ x % 4 = 3 := by omega
                  rcases hm' with h | h <;> rw [h] <;> decide
                have hsum4 : ((m * m) % 4 + (n * n) % 4) % 4 = (x * x) % 4 := by
                  rw [← Nat.add_mod, ← hx2_eq]
                omega
          rcases hpar_mn with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hstep_b m n hm_pos hn_pos hcop_mn h1 h2 hy2_eq hx2_eq
          · exact hstep_b n m hn_pos hm_pos (by rw [Nat.gcd_comm]; exact hcop_mn) h1 h2
              (by rw [hy2_eq]; grind) (by rw [hx2_eq]; exact Nat.add_comm _ _)
    exact ⟨hpart1, hpart2⟩

/-- Helper: if `a² ∣ b²` and `a > 0`, then `a ∣ b`. -/
private theorem dvd_of_sq_dvd_sq {a b : Nat} (ha : 0 < a) (hdv : a * a ∣ b * b) : a ∣ b := by
  let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  rcases Nat.gcd_dvd_left a b with ⟨a1, ha1⟩
  rcases Nat.gcd_dvd_right a b with ⟨b1, hb1⟩
  have hcop1 : Nat.gcd a1 b1 = 1 := by
    have hmul : d * Nat.gcd a1 b1 = d := by rw [← Nat.gcd_mul_left, ← ha1, ← hb1]
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hmul, Nat.mul_one])
  rcases hdv with ⟨k, hk⟩
  have ha1_sq_dvd : a1 * a1 ∣ b1 * b1 := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos) ?_⟩
    calc d * d * (b1 * b1) = (d * b1) * (d * b1) := by grind
      _ = b * b := by rw [← hb1]
      _ = a * a * k := hk
      _ = (d * a1) * (d * a1) * k := by rw [ha1]
      _ = d * d * (a1 * a1 * k) := by grind
  have hcop_sq : Nat.Coprime (a1 * a1) (b1 * b1) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop1 hcop1) (Nat.Coprime.mul_right hcop1 hcop1)
  have ha1_eq1 : a1 * a1 = 1 := by
    have := Nat.dvd_gcd (Nat.dvd_refl (a1 * a1)) ha1_sq_dvd
    rw [hcop_sq] at this; exact Nat.eq_one_of_dvd_one this
  have ha1_1 : a1 = 1 := by
    cases a1 with
    | zero => simp at ha1_eq1
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ k'' => have h2 : 2 ≤ k'' + 1 + 1 := by omega
                    have := Nat.mul_le_mul h2 h2; omega
  rw [ha1, ha1_1, Nat.mul_one]; exact Nat.gcd_dvd_right a b

private theorem diff_sq_id {x y : Nat} (h : y ≤ x) : (x + y) * (x - y) + y * y = x * x := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
  rw [Nat.add_sub_cancel_left]; grind

private theorem factor_3r2_s2 {r s : Nat} (h : s * s < r * r) :
    (9 * (r * r) - s * s) * (r * r - s * s) + 4 * ((r * s) * (r * s)) =
      (3 * (r * r) - s * s) * (3 * (r * r) - s * s) := by
  obtain ⟨d, hd⟩ : ∃ d, r * r = s * s + d := ⟨r * r - s * s, by omega⟩
  have h1 : 9 * (r * r) - s * s = 8 * (s * s) + 9 * d := by omega
  have h2 : r * r - s * s = d := by omega
  have h3 : 3 * (r * r) - s * s = 2 * (s * s) + 3 * d := by omega
  have h4 : (r * s) * (r * s) = (r * r) * (s * s) := by grind
  rw [h1, h2, h3, h4, hd]; grind

private theorem factor_r2_3s2_lt {r s : Nat} (h1 : 3 * (s * s) < r * r) (h2 : r * r ≤ 9 * (s * s)) :
    (r * r - s * s) * (9 * (s * s) - r * r) + (r * r - 3 * (s * s)) * (r * r - 3 * (s * s)) =
      4 * ((r * s) * (r * s)) := by
  obtain ⟨d, hd⟩ : ∃ d, r * r = 3 * (s * s) + d := ⟨r * r - 3 * (s * s), by omega⟩
  obtain ⟨e, he⟩ : ∃ e, 9 * (s * s) = r * r + e := ⟨9 * (s * s) - r * r, by omega⟩
  have ha : r * r - s * s = 2 * (s * s) + d := by omega
  have hb : 9 * (s * s) - r * r = e := by omega
  have hc : r * r - 3 * (s * s) = d := by omega
  have h4 : (r * s) * (r * s) = (r * r) * (s * s) := by grind
  have hde : d + e = 6 * (s * s) := by omega
  rw [ha, hb, hc, h4, hd]; grind

private theorem factor_r2_3s2 {r s : Nat} (h : 9 * (s * s) < r * r) :
    (r * r - s * s) * (r * r - 9 * (s * s)) + 4 * ((r * s) * (r * s)) =
      (r * r - 3 * (s * s)) * (r * r - 3 * (s * s)) := by
  obtain ⟨d, hd⟩ : ∃ d, r * r = 9 * (s * s) + d := ⟨r * r - 9 * (s * s), by omega⟩
  have h1 : r * r - s * s = 8 * (s * s) + d := by omega
  have h2 : r * r - 9 * (s * s) = d := by omega
  have h3 : r * r - 3 * (s * s) = 6 * (s * s) + d := by omega
  have h4 : (r * s) * (r * s) = (r * r) * (s * s) := by grind
  rw [h1, h2, h3, h4, hd]; grind

private theorem factor_uv_le {u v : Nat} (h1 : u * u < v * v) (h2 : v * v ≤ 2 * (u * u)) :
    (2 * (u * u) - v * v) * (2 * (u * u) - v * v) + (v * v - u * u) * (4 * (u * u) - v * v) =
      (u * v) * (u * v) := by
  obtain ⟨a, ha⟩ : ∃ a, v * v = u * u + a := ⟨v * v - u * u, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 * (u * u) = v * v + b := ⟨2 * (u * u) - v * v, by omega⟩
  have hA : 2 * (u * u) - v * v = b := by omega
  have hB : v * v - u * u = a := by omega
  have hC : 4 * (u * u) - v * v = 2 * (u * u) + b := by omega
  have hD : (u * v) * (u * v) = (u * u) * (v * v) := by grind
  have hab : a + b = u * u := by omega
  rw [hA, hB, hC, hD, ha]; grind

private theorem factor_uv_ge {u v : Nat} (h1 : 2 * (u * u) ≤ v * v) (h2 : v * v < 4 * (u * u)) :
    (v * v - 2 * (u * u)) * (v * v - 2 * (u * u)) + (v * v - u * u) * (4 * (u * u) - v * v) =
      (u * v) * (u * v) := by
  obtain ⟨a, ha⟩ : ∃ a, v * v = 2 * (u * u) + a := ⟨v * v - 2 * (u * u), by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, 4 * (u * u) = v * v + b := ⟨4 * (u * u) - v * v, by omega⟩
  have hA : v * v - 2 * (u * u) = a := by omega
  have hB : v * v - u * u = u * u + a := by omega
  have hC : 4 * (u * u) - v * v = b := by omega
  have hD : (u * v) * (u * v) = (u * u) * (v * v) := by grind
  have hab : a + b = 2 * (u * u) := by omega
  rw [hA, hB, hC, hD, ha]; grind

private theorem diff_prod_id {a b c d : Nat} (h1 : b ≤ a) (h2 : d ≤ c) :
    (a - b) * (c - d) + (a * d + b * c) = a * c + b * d := by
  obtain ⟨x, rfl⟩ : ∃ x, a = b + x := ⟨a - b, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, c = d + y := ⟨c - d, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; grind

/-- Helper: if `x * y = u * v` with `gcd(x, y) = 1` and `gcd(u, v) = 1` and all positive,
    there exist positive pairwise-coprime `p, q, r, s` with `x = p*q, y = r*s, u = p*r, v = q*s`. -/
private theorem coprime_four_factor {x y u v : Nat}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (_hv : 0 < v)
    (hxy : Nat.gcd x y = 1) (huv : Nat.gcd u v = 1) (heq : x * y = u * v) :
    ∃ p q r s : Nat, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧
      x = p * q ∧ y = r * s ∧ u = p * r ∧ v = q * s ∧
      Nat.gcd p q = 1 ∧ Nat.gcd p r = 1 ∧ Nat.gcd p s = 1 ∧
      Nat.gcd q r = 1 ∧ Nat.gcd q s = 1 ∧ Nat.gcd r s = 1 := by
  let p := Nat.gcd x u
  have hp_pos : 0 < p := Nat.gcd_pos_of_pos_left u hx
  rcases Nat.gcd_dvd_left x u with ⟨q, hq⟩
  rcases Nat.gcd_dvd_right x u with ⟨r, hr⟩
  have hq_pos : 0 < q := by cases q with | zero => simp at hq; omega | succ _ => omega
  have hr_pos : 0 < r := by cases r with | zero => simp at hr; omega | succ _ => omega
  have hcop_qr : Nat.gcd q r = 1 := by
    have hmul : p * Nat.gcd q r = p := by rw [← Nat.gcd_mul_left, ← hq, ← hr]
    exact Nat.eq_of_mul_eq_mul_left hp_pos (by rw [hmul, Nat.mul_one])
  have hqy_rv : q * y = r * v := by
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc p * (q * y) = (p * q) * y := (Nat.mul_assoc p q y).symm
      _ = x * y := by rw [← hq]
      _ = u * v := heq
      _ = (p * r) * v := by rw [hr]
      _ = p * (r * v) := Nat.mul_assoc p r v
  have hr_dvd_y : r ∣ y := by
    have : Nat.Coprime r q := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop_qr
    exact this.dvd_of_dvd_mul_left ⟨v, hqy_rv⟩
  rcases hr_dvd_y with ⟨s, hs⟩
  have hs_pos : 0 < s := by cases s with | zero => simp at hs; omega | succ _ => omega
  have hv_eq : v = q * s := by
    apply Nat.eq_of_mul_eq_mul_left hr_pos
    calc r * v = q * y := hqy_rv.symm
      _ = q * (r * s) := by rw [hs]
      _ = r * (q * s) := by grind
  have hcop_pq : Nat.gcd p q = 1 :=
    Nat.Coprime.coprime_dvd_left ⟨r, hr⟩ (Nat.Coprime.coprime_dvd_right ⟨s, hv_eq⟩ huv)
  have hcop_pr : Nat.gcd p r = 1 :=
    Nat.Coprime.coprime_dvd_left ⟨q, hq⟩ (Nat.Coprime.coprime_dvd_right ⟨s, hs⟩ hxy)
  have hcop_ps : Nat.gcd p s = 1 :=
    Nat.Coprime.coprime_dvd_left ⟨q, hq⟩ (Nat.Coprime.coprime_dvd_right ⟨r, by rw [Nat.mul_comm, ← hs]⟩ hxy)
  have hcop_qs : Nat.gcd q s = 1 :=
    Nat.Coprime.coprime_dvd_left ⟨p, by rw [Nat.mul_comm, ← hq]⟩
      (Nat.Coprime.coprime_dvd_right ⟨r, by rw [Nat.mul_comm, ← hs]⟩ hxy)
  have hcop_rs : Nat.gcd r s = 1 :=
    Nat.Coprime.coprime_dvd_left ⟨p, by rw [Nat.mul_comm, ← hr]⟩
      (Nat.Coprime.coprime_dvd_right ⟨q, by rw [Nat.mul_comm, ← hv_eq]⟩ huv)
  exact ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos, hq, hs, hr, hv_eq,
         hcop_pq, hcop_pr, hcop_ps, hcop_qr, hcop_qs, hcop_rs⟩

/-- Helper: `3 ∣ x² + y²` with `gcd(x, y) = 1` is impossible! -/
private theorem not_three_dvd_sum_sq_coprime {x y : Nat} (hcop : Nat.gcd x y = 1)
    (h3 : 3 ∣ x * x + y * y) : False := by
  have hm := Nat.mod_eq_zero_of_dvd h3
  have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy3 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have h00 : x % 3 = 0 ∧ y % 3 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod x x, Nat.mul_mod y y] at hm
    rcases hx3 with h1 | h1 | h1 <;> rcases hy3 with h2 | h2 | h2 <;> simp [h1, h2] at hm ⊢
  have h3d : 3 ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h00.1) (Nat.dvd_of_mod_eq_zero h00.2)
  rw [hcop] at h3d; exact absurd (Nat.le_of_dvd (by decide) h3d) (by decide)

/-- Helper: if `p * q = 3 * k²` with `gcd(p, q) = 1`, then either `(p = 3 r², q = s²)` or `(p = r², q = 3 s²)`. -/
private theorem coprime_mul_eq_three_sq {p q k : Nat} (hcop : Nat.gcd p q = 1) (heq : p * q = 3 * (k * k)) :
    (∃ r s : Nat, p = 3 * (r * r) ∧ q = s * s ∧ k = r * s ∧ Nat.gcd r s = 1) ∨
    (∃ r s : Nat, p = r * r ∧ q = 3 * (s * s) ∧ k = r * s ∧ Nat.gcd r s = 1) := by
  have h3dvd : 3 ∣ p * q := ⟨k * k, heq⟩
  have h3_or : 3 ∣ p ∨ 3 ∣ q := by
    have hm := Nat.mod_eq_zero_of_dvd h3dvd
    rw [Nat.mul_mod] at hm
    have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hp3 with h1 | h1 | h1 <;> rcases hq3 with h2 | h2 | h2
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)
    · exfalso; rw [h1, h2] at hm; simp at hm
    · exfalso; rw [h1, h2] at hm; simp at hm
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)
    · exfalso; rw [h1, h2] at hm; simp at hm
    · exfalso; rw [h1, h2] at hm; simp at hm
  rcases h3_or with ⟨p1, hp1⟩ | ⟨q1, hq1⟩
  · left
    have hcop1 : Nat.gcd p1 q = 1 := Nat.Coprime.coprime_dvd_left ⟨3, by rw [Nat.mul_comm, ← hp1]⟩ hcop
    have hprod : p1 * q = k * k := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc 3 * (p1 * q) = (3 * p1) * q := (Nat.mul_assoc 3 p1 q).symm
        _ = p * q := by rw [← hp1]
        _ = 3 * (k * k) := heq
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop1 hprod
    have hk_eq : k = r * s := by
      have hsq : k * k = (r * s) * (r * s) := by rw [← hprod, hr, hs]; grind
      cases Nat.lt_trichotomy k (r * s) with
      | inl h => exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
      | inr hr' =>
        rcases hr' with h | h
        · exact h
        · exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
    have hcop_rs : Nat.gcd r s = 1 := by
      let g := Nat.gcd r s
      have hgp1 : g ∣ p1 := by rw [hr]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left r s) r
      have hgq : g ∣ q := by rw [hs]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right r s) s
      have hg1 : g ∣ Nat.gcd p1 q := Nat.dvd_gcd hgp1 hgq
      rw [hcop1] at hg1; exact Nat.eq_one_of_dvd_one hg1
    exact ⟨r, s, by rw [hp1, hr], hs, hk_eq, hcop_rs⟩
  · right
    have hcop1 : Nat.gcd p q1 = 1 := Nat.Coprime.coprime_dvd_right ⟨3, by rw [Nat.mul_comm, ← hq1]⟩ hcop
    have hprod : p * q1 = k * k := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc 3 * (p * q1) = p * (3 * q1) := by grind
        _ = p * q := by rw [← hq1]
        _ = 3 * (k * k) := heq
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop1 hprod
    have hk_eq : k = r * s := by
      have hsq : k * k = (r * s) * (r * s) := by rw [← hprod, hr, hs]; grind
      cases Nat.lt_trichotomy k (r * s) with
      | inl h => exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
      | inr hr' =>
        rcases hr' with h | h
        · exact h
        · exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
    have hcop_rs : Nat.gcd r s = 1 := by
      let g := Nat.gcd r s
      have hgp : g ∣ p := by rw [hr]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left r s) r
      have hgq1 : g ∣ q1 := by rw [hs]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right r s) s
      have hg1 : g ∣ Nat.gcd p q1 := Nat.dvd_gcd hgp hgq1
      rw [hcop1] at hg1; exact Nat.eq_one_of_dvd_one hg1
    exact ⟨r, s, hr, by rw [hq1, hs], hk_eq, hcop_rs⟩

/-- Helper: if `p * q = 2 * k²` with `gcd(p, q) = 1`, then either `(p = 2 u², q = v²)` or `(p = v², q = 2 u²)`. -/
private theorem coprime_mul_eq_two_sq {p q k : Nat} (hcop : Nat.gcd p q = 1) (heq : p * q = 2 * (k * k)) :
    ∃ u v : Nat, ((p = 2 * (u * u) ∧ q = v * v) ∨ (p = v * v ∧ q = 2 * (u * u))) ∧
      k = u * v ∧ Nat.gcd u v = 1 := by
  have h2_or : 2 ∣ p ∨ 2 ∣ q := by
    have hm := Nat.mod_eq_zero_of_dvd (⟨k * k, heq⟩ : 2 ∣ p * q)
    rw [Nat.mul_mod] at hm
    have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
    have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hp2 with h1 | h1 <;> rcases hq2 with h2 | h2
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)
    · exfalso; rw [h1, h2] at hm; simp at hm
  rcases h2_or with ⟨p1, hp1⟩ | ⟨q1, hq1⟩
  · have hcop1 : Nat.gcd p1 q = 1 := Nat.Coprime.coprime_dvd_left ⟨2, by rw [Nat.mul_comm, ← hp1]⟩ hcop
    have hprod : p1 * q = k * k := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc 2 * (p1 * q) = (2 * p1) * q := (Nat.mul_assoc 2 p1 q).symm
        _ = p * q := by rw [← hp1]
        _ = 2 * (k * k) := heq
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq hcop1 hprod
    have hk_eq : k = u * v := by
      have hsq : k * k = (u * v) * (u * v) := by rw [← hprod, hu, hv]; grind
      cases Nat.lt_trichotomy k (u * v) with
      | inl h => exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
      | inr hr' =>
        rcases hr' with h | h
        · exact h
        · exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
    have hcop_uv : Nat.gcd u v = 1 := by
      let g := Nat.gcd u v
      have hgu : g ∣ p1 := by rw [hu]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left u v) u
      have hgv : g ∣ q := by rw [hv]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right u v) v
      have hg1 : g ∣ Nat.gcd p1 q := Nat.dvd_gcd hgu hgv
      rw [hcop1] at hg1; exact Nat.eq_one_of_dvd_one hg1
    exact ⟨u, v, Or.inl ⟨by rw [hp1, hu], hv⟩, hk_eq, hcop_uv⟩
  · have hcop1 : Nat.gcd p q1 = 1 := Nat.Coprime.coprime_dvd_right ⟨2, by rw [Nat.mul_comm, ← hq1]⟩ hcop
    have hprod : p * q1 = k * k := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc 2 * (p * q1) = p * (2 * q1) := by grind
        _ = p * q := by rw [← hq1]
        _ = 2 * (k * k) := heq
    obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := coprime_mul_eq_sq hcop1 hprod
    have hk_eq : k = u * v := by
      have hsq : k * k = (u * v) * (u * v) := by rw [← hprod, hv, hu]; grind
      cases Nat.lt_trichotomy k (u * v) with
      | inl h => exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
      | inr hr' =>
        rcases hr' with h | h
        · exact h
        · exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
    have hcop_uv : Nat.gcd u v = 1 := by
      let g := Nat.gcd u v
      have hgu : g ∣ q1 := by rw [hu]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left u v) u
      have hgv : g ∣ p := by rw [hv]; exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right u v) v
      have hg1 : g ∣ Nat.gcd p q1 := Nat.dvd_gcd hgv hgu
      rw [hcop1] at hg1; exact Nat.eq_one_of_dvd_one hg1
    exact ⟨u, v, Or.inr ⟨hv, by rw [hq1, hu]⟩, hk_eq, hcop_uv⟩

set_option maxHeartbeats 1200000 in
/-- **EULER'S CONCORDANT FORMS INFINITE DESCENT (`{X² + Y² = Z², X² + 4 Y² = W²}` HAS NO POSITIVE SOLUTION):**
    Inducting strictly on `W + Z` in pure zero-Mathlib `Nat`! -/
theorem euler_concordant_1_4_impossible :
    ∀ (bound : Nat) (X Y Z W : Nat), W + Z ≤ bound →
      0 < X → 0 < Y → 0 < Z → 0 < W →
      X * X + Y * Y = Z * Z → X * X + 4 * (Y * Y) = W * W → False := by
  intro bound
  induction bound with
  | zero => intro _ _ _ _ hle _ _ hZ; omega
  | succ B ih =>
    intro X Y Z W hle hX hY hZ hW hEq1 hEq2
    -- Step 1: reduce to `gcd(X, Y) = 1`
    let g := Nat.gcd X Y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Y hX
    by_cases hg1 : 1 < g
    · rcases Nat.gcd_dvd_left X Y with ⟨X', hX'⟩
      rcases Nat.gcd_dvd_right X Y with ⟨Y', hY'⟩
      have hX'_pos : 0 < X' := by cases X' with | zero => simp at hX'; omega | succ _ => omega
      have hY'_pos : 0 < Y' := by cases Y' with | zero => simp at hY'; omega | succ _ => omega
      have hgZ : g ∣ Z := dvd_of_sq_dvd_sq hg_pos ⟨X' * X' + Y' * Y', by rw [← hEq1, hX', hY']; grind⟩
      have hgW : g ∣ W := dvd_of_sq_dvd_sq hg_pos ⟨X' * X' + 4 * (Y' * Y'), by rw [← hEq2, hX', hY']; grind⟩
      rcases hgZ with ⟨Z', hZ'⟩; rcases hgW with ⟨W', hW'⟩
      have hZ'_pos : 0 < Z' := by cases Z' with | zero => simp at hZ'; omega | succ _ => omega
      have hW'_pos : 0 < W' := by cases W' with | zero => simp at hW'; omega | succ _ => omega
      have hE1' : X' * X' + Y' * Y' = Z' * Z' :=
        Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) (by
          calc g * g * (X' * X' + Y' * Y') = X * X + Y * Y := by rw [hX', hY']; grind
            _ = Z * Z := hEq1
            _ = g * g * (Z' * Z') := by rw [hZ']; grind)
      have hE2' : X' * X' + 4 * (Y' * Y') = W' * W' :=
        Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) (by
          calc g * g * (X' * X' + 4 * (Y' * Y')) = X * X + 4 * (Y * Y) := by rw [hX', hY']; grind
            _ = W * W := hEq2
            _ = g * g * (W' * W') := by rw [hW']; grind)
      have hsum_lt : W' + Z' ≤ B := by
        have h1 : 2 * W' ≤ g * W' := Nat.mul_le_mul_right W' (by omega)
        have h2 : 2 * Z' ≤ g * Z' := Nat.mul_le_mul_right Z' (by omega)
        omega
      exact ih X' Y' Z' W' hsum_lt hX'_pos hY'_pos hZ'_pos hW'_pos hE1' hE2'
    · have hcop_XY : Nat.gcd X Y = 1 := by omega
      -- Step 2: parity split!
      by_cases hX_even : X % 2 = 0
      · -- Case 1: `X = 2 X1` even, `Y` odd -> `W = 2 W1` even, swap `(Y, X1, W1, Z)` with `W1 + Z < W + Z`!
        let X1 := X / 2
        have hX_eq : X = 2 * X1 := by dsimp only [X1]; omega
        have hX1_pos : 0 < X1 := by dsimp only [X1]; omega
        have hW_even : W % 2 = 0 := by
          have hW2 : (W * W) % 2 = 0 := by
            have : W * W = 4 * (X1 * X1 + Y * Y) := by rw [← hEq2, hX_eq]; grind
            rw [this]; omega
          rw [Nat.mul_mod] at hW2; have hm : W % 2 = 0 ∨ W % 2 = 1 := by omega
          rcases hm with h | h <;> simp [h] at hW2 ⊢
        let W1 := W / 2
        have hW_eq : W = 2 * W1 := by dsimp only [W1]; omega
        have hW1_pos : 0 < W1 := by dsimp only [W1]; omega
        have hNew1 : Y * Y + X1 * X1 = W1 * W1 :=
          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by
            calc 4 * (Y * Y + X1 * X1) = X * X + 4 * (Y * Y) := by rw [hX_eq]; grind
              _ = W * W := hEq2
              _ = 4 * (W1 * W1) := by rw [hW_eq]; grind)
        have hNew2 : Y * Y + 4 * (X1 * X1) = Z * Z := by
          calc Y * Y + 4 * (X1 * X1) = X * X + Y * Y := by rw [hX_eq]; grind
            _ = Z * Z := hEq1
        exact ih Y X1 W1 Z (by omega) hY hX1_pos hW1_pos hZ hNew1 hNew2
      · -- Case 2: `X` odd! Then `Y` must be even (else `X² + Y² ≡ 2 (mod 4)`, impossible for `Z²`)!
        have hX_odd : X % 2 = 1 := by omega
        have hY_even : Y % 2 = 0 := by
          by_cases hY1 : Y % 2 = 1
          · exfalso
            have hX4 : (X * X) % 4 = 1 := by
              rw [Nat.mul_mod]; have hm : X % 4 = 1 ∨ X % 4 = 3 := by omega
              rcases hm with h | h <;> rw [h] <;> decide
            have hY4 : (Y * Y) % 4 = 1 := by
              rw [Nat.mul_mod]; have hm : Y % 4 = 1 ∨ Y % 4 = 3 := by omega
              rcases hm with h | h <;> rw [h] <;> decide
            have hZ4 : (Z * Z) % 4 = 0 ∨ (Z * Z) % 4 = 1 := by
              rw [Nat.mul_mod]; have hm : Z % 4 = 0 ∨ Z % 4 = 1 ∨ Z % 4 = 2 ∨ Z % 4 = 3 := by omega
              rcases hm with h | h | h | h <;> rw [h] <;> decide
            omega
          · omega
        let Y1 := Y / 2
        have hY_eq : Y = 2 * Y1 := by dsimp only [Y1]; omega
        have hY1_pos : 0 < Y1 := by dsimp only [Y1]; omega
        have hZ_odd : Z % 2 = 1 := by
          have hZ2 : (Z * Z) % 2 = 1 := by
            have h1 : (X * X) % 2 = 1 := by rw [Nat.mul_mod, hX_odd]
            have h2 : (Y * Y) % 2 = 0 := by rw [Nat.mul_mod, hY_even]
            omega
          rw [Nat.mul_mod] at hZ2; have hm : Z % 2 = 0 ∨ Z % 2 = 1 := by omega
          rcases hm with h | h <;> simp [h] at hZ2 ⊢
        have hW_odd : W % 2 = 1 := by
          have hW2 : (W * W) % 2 = 1 := by
            have h1 : (X * X) % 2 = 1 := by rw [Nat.mul_mod, hX_odd]
            omega
          rw [Nat.mul_mod] at hW2; have hm : W % 2 = 0 ∨ W % 2 = 1 := by omega
          rcases hm with h | h <;> simp [h] at hW2 ⊢
        have hZW_lt : Z < W := by
          cases Nat.lt_or_ge Z W with
          | inl h => exact h
          | inr hge =>
            exfalso
            have h1 : W * W ≤ Z * Z := Nat.mul_le_mul hge hge
            have h2 : 0 < Y * Y := Nat.mul_pos hY hY
            omega
        have hcop_ZW : Nat.gcd Z W = 1 := by
          let d := Nat.gcd Z W
          have hdZ : d ∣ Z := Nat.gcd_dvd_left Z W
          have hdW : d ∣ W := Nat.gcd_dvd_right Z W
          have hd3Y2 : d ∣ 3 * (Y * Y) := by
            have : Z * Z + 3 * (Y * Y) = W * W := by omega
            exact (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hdZ Z)).mp (this ▸ Nat.dvd_mul_right_of_dvd hdW W)
          have hd3X2 : d ∣ 3 * (X * X) := by
            have : W * W + 3 * (X * X) = 4 * (Z * Z) := by omega
            exact (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hdW W)).mp (this ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hdZ Z) 4)
          have hd3 : d ∣ 3 := by
            have hg1 : Nat.gcd (X * X) (Y * Y) = 1 :=
              Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop_XY hcop_XY) (Nat.Coprime.mul_right hcop_XY hcop_XY)
            have hg3 : Nat.gcd (3 * (X * X)) (3 * (Y * Y)) = 3 := by rw [Nat.gcd_mul_left, hg1, Nat.mul_one]
            rw [← hg3]; exact Nat.dvd_gcd hd3X2 hd3Y2
          have hd_cases : d = 1 ∨ d = 3 := by
            have hle3 := Nat.le_of_dvd (by decide) hd3
            have hpos : 0 < d := Nat.gcd_pos_of_pos_left W hZ
            have hc : d = 1 ∨ d = 2 ∨ d = 3 := by omega
            rcases hc with h | h | h
            · exact Or.inl h
            · exfalso; rw [h] at hd3; exact absurd (Nat.mod_eq_zero_of_dvd hd3) (by decide)
            · exact Or.inr h
          rcases hd_cases with h1 | h3
          · exact h1
          · exfalso
            rw [h3] at hdZ
            exact not_three_dvd_sum_sq_coprime hcop_XY (hEq1 ▸ Nat.dvd_mul_right_of_dvd hdZ Z)
        let p := (W + Z) / 2
        let q := (W - Z) / 2
        have hp_eq : 2 * p = W + Z := by dsimp only [p]; omega
        have hq_eq : 2 * q = W - Z := by dsimp only [q]; omega
        have hp_pos : 0 < p := by dsimp only [p]; omega
        have hq_pos : 0 < q := by dsimp only [q]; omega
        have hpq_eq : p * q = 3 * (Y1 * Y1) := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
          have hdiff : (W + Z) * (W - Z) + Z * Z = W * W := diff_sq_id (by omega)
          have h1 : 4 * (p * q) = (2 * p) * (2 * q) := by grind
          have h2 : 4 * (3 * (Y1 * Y1)) = 3 * (Y * Y) := by rw [hY_eq]; grind
          rw [h1, hp_eq, hq_eq, h2]; omega
        have hcop_pq : Nat.gcd p q = 1 := by
          let d := Nat.gcd p q
          have hdp : d ∣ p := Nat.gcd_dvd_left p q
          have hdq : d ∣ q := Nat.gcd_dvd_right p q
          have hdW : d ∣ W := by have hsum : p + q = W := (by omega); rw [← hsum]; exact Nat.dvd_add hdp hdq
          have hdZ : d ∣ Z := by have hsum : q + Z = p := (by omega); exact (Nat.dvd_add_right hdq).mp (hsum ▸ hdp)
          have hd1 : d ∣ Nat.gcd Z W := Nat.dvd_gcd hdZ hdW
          rw [hcop_ZW] at hd1; exact Nat.eq_one_of_dvd_one hd1
        -- Split `p * q = 3 * Y1²` into `(p = 3 r², q = s²)` vs `(p = r², q = 3 s²)`!
        rcases coprime_mul_eq_three_sq hcop_pq hpq_eq with ⟨r, s, hp3, hq1, hY1_rs, hcop_rs⟩ | ⟨r, s, hp1, hq3, hY1_rs, hcop_rs⟩
        · -- Subcase 1: `p = 3 r², q = s², W = 3 r² + s², Z = 3 r² - s², Y1 = r s`
          have hr_pos : 0 < r := by cases r with | zero => simp at hp3; omega | succ _ => omega
          have hs_pos : 0 < s := by cases s with | zero => simp at hq1; omega | succ _ => omega
          have hW_rs : W = 3 * (r * r) + s * s := by omega
          have hZ_rs : Z = 3 * (r * r) - s * s := by omega
          have hsr_lt : s < r := by
            -- `X² = Z² - 4 Y1² = (9 r² - s²)(r² - s²) > 0`, so `s² < r²`!
            have hX2_pos : 0 < X * X := Nat.mul_pos hX hX
            have h4Y1 : 4 * (Y1 * Y1) = Y * Y := by rw [hY_eq]; grind
            cases Nat.lt_or_ge s r with
            | inl h => exact h
            | inr hge =>
              exfalso
              have hs2_ge : r * r ≤ s * s := Nat.mul_le_mul hge hge
              have hZ_le : Z ≤ 2 * (r * r) := by omega
              have hZ2_le : Z * Z ≤ 4 * (r * r * (r * r)) := by
                have := Nat.mul_le_mul hZ_le hZ_le; grind
              have hY2_ge : 4 * (r * r * (r * r)) ≤ 4 * (Y1 * Y1) := by
                rw [hY1_rs]
                have := Nat.mul_le_mul_left (r * r) hs2_ge; grind
              omega
          have hs2_lt_r2 : s * s < r * r := Nat.mul_lt_mul_of_lt_of_lt hsr_lt hsr_lt
          have hX2_fac : (9 * (r * r) - s * s) * (r * r - s * s) = X * X := by
            have h4Y1 : 4 * (Y1 * Y1) = Y * Y := by rw [hY_eq]; grind
            have hId := factor_3r2_s2 hs2_lt_r2
            rw [← hY1_rs, h4Y1, ← hZ_rs] at hId; omega
          have hcop_fac : Nat.gcd (9 * (r * r) - s * s) (r * r - s * s) = 1 := by
            let d := Nat.gcd (9 * (r * r) - s * s) (r * r - s * s)
            have hd1 : d ∣ 9 * (r * r) - s * s := Nat.gcd_dvd_left _ _
            have hd2 : d ∣ r * r - s * s := Nat.gcd_dvd_right _ _
            have hd8r2 : d ∣ 8 * (r * r) := by
              have : (r * r - s * s) + 8 * (r * r) = 9 * (r * r) - s * s := by omega
              exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
            have hd8s2 : d ∣ 8 * (s * s) := by
              have hsum : 9 * (r * r - s * s) + 8 * (s * s) = 9 * (r * r) - s * s := by
                rw [Nat.mul_sub]; omega
              exact (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd hd2 9)).mp (hsum ▸ hd1)
            have hd8 : d ∣ 8 := by
              have hg1 : Nat.gcd (r * r) (s * s) = 1 :=
                Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop_rs hcop_rs) (Nat.Coprime.mul_right hcop_rs hcop_rs)
              have hg8 : Nat.gcd (8 * (r * r)) (8 * (s * s)) = 8 := by rw [Nat.gcd_mul_left, hg1, Nat.mul_one]
              rw [← hg8]; exact Nat.dvd_gcd hd8r2 hd8s2
            have hd_odd : d % 2 = 1 := by
              -- `d ∣ X²` and `X` is odd!
              have hdX2 : d ∣ X * X := hX2_fac ▸ Nat.dvd_mul_right_of_dvd hd1 _
              by_cases hd0 : d % 2 = 0
              · exfalso
                have h2X2 : 2 ∣ X * X := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hd0) hdX2
                have hm := Nat.mod_eq_zero_of_dvd h2X2
                rw [Nat.mul_mod, hX_odd] at hm; simp at hm
              · omega
            have hle8 := Nat.le_of_dvd (by decide) hd8
            have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
            have hcases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by omega
            rcases hcases with h | h | h | h
            · exact h
            · exfalso; rw [h] at hd8; exact absurd (Nat.mod_eq_zero_of_dvd hd8) (by decide)
            · exfalso; rw [h] at hd8; exact absurd (Nat.mod_eq_zero_of_dvd hd8) (by decide)
            · exfalso; rw [h] at hd8; exact absurd (Nat.mod_eq_zero_of_dvd hd8) (by decide)
          obtain ⟨⟨A, hA⟩, ⟨B1, hB1⟩⟩ := coprime_mul_eq_sq hcop_fac hX2_fac
          have hA_pos : 0 < A := by cases A with | zero => simp at hA; omega | succ _ => omega
          have hB1_pos : 0 < B1 := by cases B1 with | zero => simp at hB1; omega | succ _ => omega
          have hB1_lt_A : B1 < A := by
            cases Nat.lt_or_ge B1 A with
            | inl h => exact h
            | inr hge => exfalso; have := Nat.mul_le_mul hge hge; omega
          have hA_odd : A % 2 = 1 := by
            have hX2 : (A * B1) * (A * B1) = X * X := by
              calc (A * B1) * (A * B1) = (A * A) * (B1 * B1) := by grind
                _ = X * X := by rw [← hA, ← hB1, hX2_fac]
            have hm : (A * A) % 2 = 1 := by
              have hX2_2 : (X * X) % 2 = 1 := by rw [Nat.mul_mod, hX_odd]
              have : ((A * A) * (B1 * B1)) % 2 = 1 := by rw [← hA, ← hB1, hX2_fac]; exact hX2_2
              rw [Nat.mul_mod] at this
              have h1 : (A * A) % 2 = 0 ∨ (A * A) % 2 = 1 := by omega
              rcases h1 with h | h <;> simp [h] at this ⊢
            rw [Nat.mul_mod] at hm; have h1 : A % 2 = 0 ∨ A % 2 = 1 := by omega
            rcases h1 with h | h <;> simp [h] at hm ⊢
          have hB1_odd : B1 % 2 = 1 := by
            have hm : (B1 * B1) % 2 = 1 := by
              have hX2_2 : (X * X) % 2 = 1 := by rw [Nat.mul_mod, hX_odd]
              have : ((A * A) * (B1 * B1)) % 2 = 1 := by rw [← hA, ← hB1, hX2_fac]; exact hX2_2
              rw [Nat.mul_mod] at this
              have h1 : (B1 * B1) % 2 = 0 ∨ (B1 * B1) % 2 = 1 := by omega
              rcases h1 with h | h <;> simp [h] at this ⊢
            rw [Nat.mul_mod] at hm; have h1 : B1 % 2 = 0 ∨ B1 % 2 = 1 := by omega
            rcases h1 with h | h <;> simp [h] at hm ⊢
          have hcop_AB : Nat.gcd A B1 = 1 := by
            let d := Nat.gcd A B1
            have hd1 : d ∣ 9 * (r * r) - s * s := hA ▸ Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left A B1) A
            have hd2 : d ∣ r * r - s * s := hB1 ▸ Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right A B1) B1
            have hd1' : d ∣ Nat.gcd (9 * (r * r) - s * s) (r * r - s * s) := Nat.dvd_gcd hd1 hd2
            rw [hcop_fac] at hd1'; exact Nat.eq_one_of_dvd_one hd1'
          -- Now `A² - B1² = 8 r²` => `((A+B1)/2) * ((A-B1)/2) = 2 r²`, coprime!
          let p2 := (A + B1) / 2
          let q2 := (A - B1) / 2
          have hp2_eq : 2 * p2 = A + B1 := by dsimp only [p2]; omega
          have hq2_eq : 2 * q2 = A - B1 := by dsimp only [q2]; omega
          have hp2q2 : p2 * q2 = 2 * (r * r) := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
            have hdiff : (A + B1) * (A - B1) + B1 * B1 = A * A := diff_sq_id (by omega)
            have h1 : 4 * (p2 * q2) = (2 * p2) * (2 * q2) := by grind
            rw [h1, hp2_eq, hq2_eq]; omega
          have hcop_p2q2 : Nat.gcd p2 q2 = 1 := by
            let d := Nat.gcd p2 q2
            have hdA : d ∣ A := by have hsum : p2 + q2 = A := (by omega); rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
            have hdB : d ∣ B1 := by have hsum : q2 + B1 = p2 := (by omega); exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsum ▸ Nat.gcd_dvd_left _ _)
            have := Nat.dvd_gcd hdA hdB; rw [hcop_AB] at this; exact Nat.eq_one_of_dvd_one this
          obtain ⟨u, v, huv_or, hr_uv, hcop_uv⟩ := coprime_mul_eq_two_sq hcop_p2q2 hp2q2
          have hu_pos : 0 < u := by cases u with | zero => simp at hr_uv; omega | succ _ => omega
          have hv_pos : 0 < v := by cases v with | zero => simp at hr_uv; omega | succ _ => omega
          have hB1_sq : (2 * (u * u) - v * v) * (2 * (u * u) - v * v) = B1 * B1 ∨
                        (v * v - 2 * (u * u)) * (v * v - 2 * (u * u)) = B1 * B1 := by
            rcases huv_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; have : B1 = 2 * (u * u) - v * v := by omega
              rw [this]
            · right; have : B1 = v * v - 2 * (u * u) := by omega
              rw [this]
          -- `s² = r² - B1² = u² v² - (2 u² - v²)² = (v² - u²)(4 u² - v²)`!
          have hu_lt_v : u < v := by
            cases Nat.lt_or_ge u v with
            | inl h => exact h
            | inr hge =>
              exfalso
              have hv2_le_u2 : v * v ≤ u * u := Nat.mul_le_mul hge hge
              have hB1_eq : B1 = 2 * (u * u) - v * v := by
                rcases huv_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              have hB1_ge : u * v ≤ B1 := by
                have h1 : (u * u - v * v) + u * u = 2 * (u * u) - v * v := by omega
                have h2 : u * v ≤ u * u := Nat.mul_le_mul_left u hge
                omega
              have : r * r ≤ B1 * B1 := by rw [hr_uv]; exact Nat.mul_le_mul hB1_ge hB1_ge
              omega
          have hv_lt_2u : v < 2 * u := by
            cases Nat.lt_or_ge v (2 * u) with
            | inl h => exact h
            | inr hge =>
              exfalso
              have h4u2_le : 4 * (u * u) ≤ v * v := by
                have := Nat.mul_le_mul hge hge; grind
              have hB1_eq : B1 = v * v - 2 * (u * u) := by
                rcases huv_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              have hB1_ge : u * v ≤ B1 := by
                have h1 : 2 * (u * v) ≤ v * v := by
                  have := Nat.mul_le_mul_right v hge; grind
                have h2 : 2 * (u * u) ≤ u * v := by
                  have := Nat.mul_le_mul_left u (show 2 * u ≤ v by omega); grind
                omega
              have : r * r ≤ B1 * B1 := by rw [hr_uv]; exact Nat.mul_le_mul hB1_ge hB1_ge
              omega
          have hs2_fac : (v * v - u * u) * (4 * (u * u) - v * v) = s * s := by
            have hu2_lt_v2 : u * u < v * v := Nat.mul_lt_mul_of_lt_of_lt hu_lt_v hu_lt_v
            have hv2_lt_4u2 : v * v < 4 * (u * u) := by
              have := Nat.mul_lt_mul_of_lt_of_lt hv_lt_2u hv_lt_2u; grind
            have hB1_id : B1 * B1 + (v * v - u * u) * (4 * (u * u) - v * v) = (u * v) * (u * v) := by
              rcases huv_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hB1_eq : B1 = 2 * (u * u) - v * v := by omega
                have hle2 : v * v ≤ 2 * (u * u) := by omega
                rw [hB1_eq]; exact factor_uv_le hu2_lt_v2 hle2
              · have hB1_eq : B1 = v * v - 2 * (u * u) := by omega
                have hle2 : 2 * (u * u) ≤ v * v := by omega
                rw [hB1_eq]; exact factor_uv_ge hle2 hv2_lt_4u2
            rw [← hr_uv] at hB1_id; omega
          -- Since `r` is odd (as `r² - s² = B1² ≡ 1 (mod 4)`!), `v` is odd!
          have hv_odd : v % 2 = 1 := by
            have hr_odd : r % 2 = 1 := by
              by_cases hr0 : r % 2 = 0
              · exfalso
                have hs_odd : s % 2 = 1 := by
                  by_cases hs0 : s % 2 = 0
                  · have h2d : 2 ∣ Nat.gcd r s := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr0) (Nat.dvd_of_mod_eq_zero hs0)
                    rw [hcop_rs] at h2d; exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
                  · omega
                have hr4 : (r * r) % 4 = 0 := by
                  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
                  rw [show 2 * k * (2 * k) = 4 * (k * k) by grind, Nat.mul_mod_right]
                have hs4 : (s * s) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm : s % 4 = 1 ∨ s % 4 = 3 := by omega
                  rcases hm with h | h <;> rw [h] <;> decide
                have hB4 : (B1 * B1) % 4 = 1 := by
                  rw [Nat.mul_mod]; have hm : B1 % 4 = 1 ∨ B1 % 4 = 3 := by omega
                  rcases hm with h | h <;> rw [h] <;> decide
                omega
              · omega
            rw [hr_uv, Nat.mul_mod] at hr_odd
            have hm : v % 2 = 0 ∨ v % 2 = 1 := by omega
            rcases hm with h | h <;> simp [h] at hr_odd ⊢
          -- `gcd(v² - u², 4 u² - v²) ∣ 3`, and `4 u² - v² ≡ 3 (mod 4)` cannot be a square -> `gcd = 3`!
          have hd_dvd_3 : Nat.gcd (v * v - u * u) (4 * (u * u) - v * v) ∣ 3 := by
            let d := Nat.gcd (v * v - u * u) (4 * (u * u) - v * v)
            have hd1 : d ∣ v * v - u * u := Nat.gcd_dvd_left _ _
            have hd2 : d ∣ 4 * (u * u) - v * v := Nat.gcd_dvd_right _ _
            have hu2_lt_v2 : u * u < v * v := Nat.mul_lt_mul_of_lt_of_lt hu_lt_v hu_lt_v
            have hv2_lt_4u2 : v * v < 4 * (u * u) := by have := Nat.mul_lt_mul_of_lt_of_lt hv_lt_2u hv_lt_2u; grind
            have hd3u2 : d ∣ 3 * (u * u) := by
              have : (v * v - u * u) + (4 * (u * u) - v * v) = 3 * (u * u) := by omega
              rw [← this]; exact Nat.dvd_add hd1 hd2
            have hd3v2 : d ∣ 3 * (v * v) := by
              have : 4 * (v * v - u * u) + (4 * (u * u) - v * v) = 3 * (v * v) := by rw [Nat.mul_sub]; omega
              rw [← this]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd1 4) hd2
            have hg1 : Nat.gcd (u * u) (v * v) = 1 :=
              Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop_uv hcop_uv) (Nat.Coprime.mul_right hcop_uv hcop_uv)
            have hg3 : Nat.gcd (3 * (u * u)) (3 * (v * v)) = 3 := by rw [Nat.gcd_mul_left, hg1, Nat.mul_one]
            rw [← hg3]; exact Nat.dvd_gcd hd3u2 hd3v2
          have hu2_lt_v2 : u * u < v * v := Nat.mul_lt_mul_of_lt_of_lt hu_lt_v hu_lt_v
          have hv2_lt_4u2 : v * v < 4 * (u * u) := by have := Nat.mul_lt_mul_of_lt_of_lt hv_lt_2u hv_lt_2u; grind
          have hg3_eq : Nat.gcd (v * v - u * u) (4 * (u * u) - v * v) = 3 := by
            have hle3 := Nat.le_of_dvd (by decide) hd_dvd_3
            have hpos : 0 < Nat.gcd (v * v - u * u) (4 * (u * u) - v * v) :=
              Nat.gcd_pos_of_pos_left _ (by omega)
            have hc : Nat.gcd (v * v - u * u) (4 * (u * u) - v * v) = 1 ∨
                      Nat.gcd (v * v - u * u) (4 * (u * u) - v * v) = 2 ∨
                      Nat.gcd (v * v - u * u) (4 * (u * u) - v * v) = 3 := by omega
            rcases hc with h1 | h2 | h3
            · exfalso
              obtain ⟨_, ⟨t, ht⟩⟩ := coprime_mul_eq_sq h1 hs2_fac
              have hv4 : (v * v) % 4 = 1 := by
                rw [Nat.mul_mod]; have hm : v % 4 = 1 ∨ v % 4 = 3 := by omega
                rcases hm with h | h <;> rw [h] <;> decide
              have ht4 : (t * t) % 4 = 0 ∨ (t * t) % 4 = 1 := by
                rw [Nat.mul_mod]; have hm : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
                rcases hm with h | h | h | h <;> rw [h] <;> decide
              have h4u4 : (4 * (u * u)) % 4 = 0 := by omega
              omega
            · exfalso; rw [h2] at hd_dvd_3; exact absurd (Nat.mod_eq_zero_of_dvd hd_dvd_3) (by decide)
            · exact h3
          -- Divide both factors by `3`: `v² - u² = 3 a1²` and `4 u² - v² = 3 b1²`!
          have h3_1 : 3 ∣ v * v - u * u := hg3_eq ▸ Nat.gcd_dvd_left _ _
          have h3_2 : 3 ∣ 4 * (u * u) - v * v := hg3_eq ▸ Nat.gcd_dvd_right _ _
          rcases h3_1 with ⟨f1, hf1⟩; rcases h3_2 with ⟨f2, hf2⟩
          have hcop_f : Nat.gcd f1 f2 = 1 := by
            have hmul : 3 * Nat.gcd f1 f2 = 3 := by rw [← Nat.gcd_mul_left, ← hf1, ← hf2, hg3_eq]
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [hmul, Nat.mul_one])
          have h3s : 3 ∣ s := dvd_of_sq_dvd_sq (by decide : 0 < 3) ⟨f1 * f2, by rw [← hs2_fac, hf1, hf2]; grind⟩
          rcases h3s with ⟨s1, hs1⟩
          have hf12 : f1 * f2 = s1 * s1 := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
            calc 9 * (f1 * f2) = (3 * f1) * (3 * f2) := by grind
              _ = s * s := by rw [← hf1, ← hf2, hs2_fac]
              _ = 9 * (s1 * s1) := by rw [hs1]; grind
          obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := coprime_mul_eq_sq hcop_f hf12
          have ha1_pos : 0 < a1 := by cases a1 with | zero => simp at ha1; rw [ha1] at hf1; omega | succ _ => omega
          have hb1_pos : 0 < b1 := by cases b1 with | zero => simp at hb1; rw [hb1] at hf2; omega | succ _ => omega
          -- `b1² + a1² = u²` AND `b1² + 4 a1² = v²` with `v + u ≤ 2 r < 6 r² = W + Z`!!
          have hDesc1 : b1 * b1 + a1 * a1 = u * u := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
            rw [Nat.mul_add, ← hb1, ← ha1, ← hf1, ← hf2]; omega
          have hDesc2 : b1 * b1 + 4 * (a1 * a1) = v * v := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
            have h1 : 3 * (b1 * b1 + 4 * (a1 * a1)) = (3 * (b1 * b1)) + 4 * (3 * (a1 * a1)) := by grind
            rw [h1, ← hb1, ← ha1, ← hf1, ← hf2]; omega
          have hv_le_r : v ≤ r := by rw [hr_uv]; have := Nat.mul_le_mul_right v hu_pos; simpa using this
          have hu_le_r : u ≤ r := by rw [hr_uv]; have := Nat.mul_le_mul_left u hv_pos; simpa using this
          have hr_le_r2 : r ≤ r * r := by have := Nat.mul_le_mul_left r hr_pos; simpa using this
          have hsum_desc : v + u ≤ B := by
            have hWZ : W + Z = 6 * (r * r) := by omega
            omega
          exact ih b1 a1 u v hsum_desc hb1_pos ha1_pos hu_pos hv_pos hDesc1 hDesc2
        · -- Subcase 2: `p = r², q = 3 s², W = r² + 3 s², Z = r² - 3 s², Y1 = r s`
          have hr_pos : 0 < r := by cases r with | zero => simp at hp1; omega | succ _ => omega
          have hs_pos : 0 < s := by cases s with | zero => simp at hq3; omega | succ _ => omega
          have hW_rs : W = r * r + 3 * (s * s) := by omega
          have hZ_rs : Z = r * r - 3 * (s * s) := by omega
          have h3s_lt_r : 3 * s < r := by
            have hX2_pos : 0 < X * X := Nat.mul_pos hX hX
            have h4Y1 : 4 * (Y1 * Y1) = Y * Y := by rw [hY_eq]; grind
            cases Nat.lt_or_ge (3 * s) r with
            | inl h => exact h
            | inr hge =>
              exfalso
              have hr2_le : r * r ≤ 9 * (s * s) := by have := Nat.mul_le_mul hge hge; grind
              have h3s2_lt : 3 * (s * s) < r * r := by omega
              have hId := factor_r2_3s2_lt h3s2_lt hr2_le
              rw [← hY1_rs, h4Y1, ← hZ_rs] at hId; omega
          have h9s2_lt_r2 : 9 * (s * s) < r * r := by have := Nat.mul_lt_mul_of_lt_of_lt h3s_lt_r h3s_lt_r; grind
          have hX2_fac : (r * r - s * s) * (r * r - 9 * (s * s)) = X * X := by
            have h4Y1 : 4 * (Y1 * Y1) = Y * Y := by rw [hY_eq]; grind
            have hId := factor_r2_3s2 h9s2_lt_r2
            rw [← hY1_rs, h4Y1, ← hZ_rs] at hId; omega
          have hcop_fac : Nat.gcd (r * r - s * s) (r * r - 9 * (s * s)) = 1 := by
            let d := Nat.gcd (r * r - s * s) (r * r - 9 * (s * s))
            have hd1 : d ∣ r * r - s * s := Nat.gcd_dvd_left _ _
            have hd2 : d ∣ r * r - 9 * (s * s) := Nat.gcd_dvd_right _ _
            have hd8s2 : d ∣ 8 * (s * s) := by
              have : (r * r - 9 * (s * s)) + 8 * (s * s) = r * r - s * s := by omega
              exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
            have hd8r2 : d ∣ 8 * (r * r) := by
              have : (r * r - 9 * (s * s)) + 8 * (r * r) = 9 * (r * r - s * s) := by rw [Nat.mul_sub]; omega
              exact (Nat.dvd_add_right hd2).mp (this ▸ Nat.dvd_mul_left_of_dvd hd1 9)
            have hd8 : d ∣ 8 := by
              have hg1 : Nat.gcd (r * r) (s * s) = 1 :=
                Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop_rs hcop_rs) (Nat.Coprime.mul_right hcop_rs hcop_rs)
              have hg8 : Nat.gcd (8 * (r * r)) (8 * (s * s)) = 8 := by rw [Nat.gcd_mul_left, hg1, Nat.mul_one]
              rw [← hg8]; exact Nat.dvd_gcd hd8r2 hd8s2
            have hd_odd : d % 2 = 1 := by
              have hdX2 : d ∣ X * X := hX2_fac ▸ Nat.dvd_mul_right_of_dvd hd1 _
              by_cases hd0 : d % 2 = 0
              · exfalso
                have h2X2 : 2 ∣ X * X := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hd0) hdX2
                have hm := Nat.mod_eq_zero_of_dvd h2X2
                rw [Nat.mul_mod, hX_odd] at hm; simp at hm
              · omega
            have hle8 := Nat.le_of_dvd (by decide) hd8
            have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
            have hcases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by omega
            rcases hcases with h | h | h | h
            · exact h
            · exfalso; rw [h] at hd8; exact absurd (Nat.mod_eq_zero_of_dvd hd8) (by decide)
            · exfalso; rw [h] at hd8; exact absurd (Nat.mod_eq_zero_of_dvd hd8) (by decide)
            · exfalso; rw [h] at hd8; exact absurd (Nat.mod_eq_zero_of_dvd hd8) (by decide)
          obtain ⟨⟨B1, hB1⟩, ⟨A, hA⟩⟩ := coprime_mul_eq_sq hcop_fac hX2_fac
          have hA_pos : 0 < A := by cases A with | zero => simp at hA; omega | succ _ => omega
          have hB1_pos : 0 < B1 := by cases B1 with | zero => simp at hB1; omega | succ _ => omega
          have hA_lt_B1 : A < B1 := by
            cases Nat.lt_or_ge A B1 with
            | inl h => exact h
            | inr hge => exfalso; have := Nat.mul_le_mul hge hge; omega
          have hB1_odd : B1 % 2 = 1 := by
            have hm : (B1 * B1) % 2 = 1 := by
              have hX2_2 : (X * X) % 2 = 1 := by rw [Nat.mul_mod, hX_odd]
              have : ((B1 * B1) * (A * A)) % 2 = 1 := by rw [← hB1, ← hA, hX2_fac]; exact hX2_2
              rw [Nat.mul_mod] at this
              have h1 : (B1 * B1) % 2 = 0 ∨ (B1 * B1) % 2 = 1 := by omega
              rcases h1 with h | h <;> simp [h] at this ⊢
            rw [Nat.mul_mod] at hm; have h1 : B1 % 2 = 0 ∨ B1 % 2 = 1 := by omega
            rcases h1 with h | h <;> simp [h] at hm ⊢
          have hA_odd : A % 2 = 1 := by
            have hm : (A * A) % 2 = 1 := by
              have hX2_2 : (X * X) % 2 = 1 := by rw [Nat.mul_mod, hX_odd]
              have : ((B1 * B1) * (A * A)) % 2 = 1 := by rw [← hB1, ← hA, hX2_fac]; exact hX2_2
              rw [Nat.mul_mod] at this
              have h1 : (A * A) % 2 = 0 ∨ (A * A) % 2 = 1 := by omega
              rcases h1 with h | h <;> simp [h] at this ⊢
            rw [Nat.mul_mod] at hm; have h1 : A % 2 = 0 ∨ A % 2 = 1 := by omega
            rcases h1 with h | h <;> simp [h] at hm ⊢
          have hcop_BA : Nat.gcd B1 A = 1 := by
            let d := Nat.gcd B1 A
            have hd1 : d ∣ r * r - s * s := hB1 ▸ Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left B1 A) B1
            have hd2 : d ∣ r * r - 9 * (s * s) := hA ▸ Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right B1 A) A
            have hd1' : d ∣ Nat.gcd (r * r - s * s) (r * r - 9 * (s * s)) := Nat.dvd_gcd hd1 hd2
            rw [hcop_fac] at hd1'; exact Nat.eq_one_of_dvd_one hd1'
          -- Now `B1² - A² = 8 s²` => `((B1+A)/2) * ((B1-A)/2) = 2 s²`!
          let p2 := (B1 + A) / 2
          let q2 := (B1 - A) / 2
          have hp2_eq : 2 * p2 = B1 + A := by dsimp only [p2]; omega
          have hq2_eq : 2 * q2 = B1 - A := by dsimp only [q2]; omega
          have hp2q2 : p2 * q2 = 2 * (s * s) := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
            have hdiff : (B1 + A) * (B1 - A) + A * A = B1 * B1 := diff_sq_id (by omega)
            have h1 : 4 * (p2 * q2) = (2 * p2) * (2 * q2) := by grind
            rw [h1, hp2_eq, hq2_eq]; omega
          have hcop_p2q2 : Nat.gcd p2 q2 = 1 := by
            let d := Nat.gcd p2 q2
            have hdB : d ∣ B1 := by have hsum : p2 + q2 = B1 := (by omega); rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
            have hdA : d ∣ A := by have hsum : q2 + A = p2 := (by omega); exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsum ▸ Nat.gcd_dvd_left _ _)
            have := Nat.dvd_gcd hdB hdA; rw [hcop_BA] at this; exact Nat.eq_one_of_dvd_one this
          obtain ⟨u, v, huv_or, hs_uv, hcop_uv⟩ := coprime_mul_eq_two_sq hcop_p2q2 hp2q2
          have hu_pos : 0 < u := by cases u with | zero => simp at hs_uv; omega | succ _ => omega
          have hv_pos : 0 < v := by cases v with | zero => simp at hs_uv; omega | succ _ => omega
          have hB1_uv : B1 = 2 * (u * u) + v * v := by rcases huv_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hr2_fac : (v * v + u * u) * (v * v + 4 * (u * u)) = r * r := by
            have h1 : r * r = B1 * B1 + s * s := by omega
            rw [h1, hB1_uv, hs_uv]; grind
          have hcop_r2 : Nat.gcd (v * v + u * u) (v * v + 4 * (u * u)) = 1 := by
            let d := Nat.gcd (v * v + u * u) (v * v + 4 * (u * u))
            have hd1 : d ∣ v * v + u * u := Nat.gcd_dvd_left _ _
            have hd2 : d ∣ v * v + 4 * (u * u) := Nat.gcd_dvd_right _ _
            have hd3u2 : d ∣ 3 * (u * u) := by
              have : (v * v + u * u) + 3 * (u * u) = v * v + 4 * (u * u) := by omega
              exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
            have hd3v2 : d ∣ 3 * (v * v) := by
              have : (v * v + 4 * (u * u)) + 3 * (v * v) = 4 * (v * v + u * u) := by grind
              exact (Nat.dvd_add_right hd2).mp (this ▸ Nat.dvd_mul_left_of_dvd hd1 4)
            have hg1 : Nat.gcd (u * u) (v * v) = 1 :=
              Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop_uv hcop_uv) (Nat.Coprime.mul_right hcop_uv hcop_uv)
            have hg3 : Nat.gcd (3 * (u * u)) (3 * (v * v)) = 3 := by rw [Nat.gcd_mul_left, hg1, Nat.mul_one]
            have hd3 : d ∣ 3 := by rw [← hg3]; exact Nat.dvd_gcd hd3u2 hd3v2
            have hle3 := Nat.le_of_dvd (by decide) hd3
            have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by have := Nat.mul_pos hv_pos hv_pos; omega)
            have hc : d = 1 ∨ d = 2 ∨ d = 3 := by omega
            rcases hc with h1 | h2 | h3
            · exact h1
            · exfalso; rw [h2] at hd3; exact absurd (Nat.mod_eq_zero_of_dvd hd3) (by decide)
            · exfalso; rw [h3] at hd1; exact not_three_dvd_sum_sq_coprime (by rw [Nat.gcd_comm]; exact hcop_uv) hd1
          obtain ⟨⟨Z', hZ'⟩, ⟨W', hW'⟩⟩ := coprime_mul_eq_sq hcop_r2 hr2_fac
          have hZ'_pos : 0 < Z' := by cases Z' with | zero => simp at hZ'; have := Nat.mul_pos hv_pos hv_pos; omega | succ _ => omega
          have hW'_pos : 0 < W' := by cases W' with | zero => simp at hW'; have := Nat.mul_pos hv_pos hv_pos; omega | succ _ => omega
          have hr_eq_ZW : r = Z' * W' := by
            have hsq : r * r = (Z' * W') * (Z' * W') := by rw [← hr2_fac, hZ', hW']; grind
            cases Nat.lt_trichotomy r (Z' * W') with
            | inl h => exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
            | inr h =>
              rcases h with h | h
              · exact h
              · exfalso; have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
          have hW'_le_r : W' ≤ r := by rw [hr_eq_ZW]; have := Nat.mul_le_mul_right W' hZ'_pos; simpa using this
          have hZ'_le_r : Z' ≤ r := by rw [hr_eq_ZW]; have := Nat.mul_le_mul_left Z' hW'_pos; simpa using this
          have hr_ge2 : 2 ≤ r := by omega
          have hsum_desc : W' + Z' ≤ B := by
            have hWZ : W + Z = 2 * (r * r) := by omega
            have hr2_gt : 2 * r < 2 * (r * r) := by
              have : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr_ge2
              have : 0 < r * r := Nat.mul_pos hr_pos hr_pos
              omega
            omega
          exact ih v u Z' W' hsum_desc hv_pos hu_pos hZ'_pos hW'_pos hZ' hW'

set_option maxHeartbeats 1200000 in
/-- **CROWN THEOREM 7.4 (`P07` — FERMAT–EULER FOUR-SQUARES-IN-AP IMPOSSIBILITY):**
    No four strictly increasing integer squares `a² < b² < c² < d²` form a 4-term arithmetic
    progression (`a² + c² = 2 b²` and `b² + d² = 2 c²`)!
    Proved completely from scratch in zero-Mathlib `Nat` via Euler's concordant-forms descent! -/
theorem no_four_squares_in_ap_fermat_euler {a b c d : Nat}
    (hab : a < b) (h1 : a * a + c * c = 2 * (b * b)) (h2 : b * b + d * d = 2 * (c * c)) :
    False := by
  let g := Nat.gcd a b
  have hb_pos : 0 < b := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb_pos
  have hg_dvd_c : g ∣ c := by
    apply dvd_of_sq_dvd_sq hg_pos
    rcases Nat.gcd_dvd_left a b with ⟨a', ha'⟩
    rcases Nat.gcd_dvd_right a b with ⟨b', hb'⟩
    have hle' : a' * a' ≤ 2 * (b' * b') := by
      have : a' < b' := by
        cases Nat.lt_or_ge a' b' with
        | inl h => exact h
        | inr hge => exfalso; have hmul := Nat.mul_le_mul_left g hge; dsimp only [g] at hmul; rw [← ha', ← hb'] at hmul; omega
      have := Nat.mul_le_mul (show a' ≤ b' by omega) (show a' ≤ b' by omega); omega
    refine ⟨2 * (b' * b') - a' * a', ?_⟩
    rw [Nat.mul_sub]
    have hA : a * a = g * g * (a' * a') := by rw [ha']; grind
    have hB : 2 * (b * b) = g * g * (2 * (b' * b')) := by rw [hb']; grind
    omega
  have hg_dvd_d : g ∣ d := by
    apply dvd_of_sq_dvd_sq hg_pos
    rcases Nat.gcd_dvd_right a b with ⟨b', hb'⟩
    rcases hg_dvd_c with ⟨c', hc'⟩
    have hbc : b < c := by
      cases Nat.lt_or_ge b c with
      | inl h => exact h
      | inr hge =>
        exfalso
        have h1' : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt hab hab
        have h2' : c * c ≤ b * b := Nat.mul_le_mul hge hge
        omega
    have hle' : b' * b' ≤ 2 * (c' * c') := by
      have : b' < c' := by
        cases Nat.lt_or_ge b' c' with
        | inl h => exact h
        | inr hge => exfalso; have hmul := Nat.mul_le_mul_left g hge; dsimp only [g] at hmul hc'; rw [← hb', ← hc'] at hmul; omega
      have := Nat.mul_le_mul (show b' ≤ c' by omega) (show b' ≤ c' by omega); omega
    refine ⟨2 * (c' * c') - b' * b', ?_⟩
    rw [Nat.mul_sub]
    have hB : b * b = g * g * (b' * b') := by rw [hb']; grind
    have hC : 2 * (c * c) = g * g * (2 * (c' * c')) := by rw [hc']; grind
    omega
  rcases Nat.gcd_dvd_left a b with ⟨a', ha'⟩
  rcases Nat.gcd_dvd_right a b with ⟨b', hb'⟩
  rcases hg_dvd_c with ⟨c', hc'⟩
  rcases hg_dvd_d with ⟨d', hd'⟩
  have hcop' : Nat.gcd a' b' = 1 := by
    have hmul : g * Nat.gcd a' b' = g := by rw [← Nat.gcd_mul_left, ← ha', ← hb']
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [hmul, Nat.mul_one])
  have hab' : a' < b' := by
    cases Nat.lt_or_ge a' b' with
    | inl h => exact h
    | inr hge => exfalso; have hmul := Nat.mul_le_mul_left g hge; dsimp only [g] at hmul; rw [← ha', ← hb'] at hmul; omega
  have h1' : a' * a' + c' * c' = 2 * (b' * b') := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos)
    calc g * g * (a' * a' + c' * c') = a * a + c * c := by rw [ha', hc']; grind
      _ = 2 * (b * b) := h1
      _ = g * g * (2 * (b' * b')) := by rw [hb']; grind
  have h2' : b' * b' + d' * d' = 2 * (c' * c') := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos)
    calc g * g * (b' * b' + d' * d') = b * b + d * d := by rw [hb', hd']; grind
      _ = 2 * (c * c) := h2
      _ = g * g * (2 * (c' * c')) := by rw [hc']; grind
  have ⟨ha'_odd, hb'_odd, hc'_odd, _⟩ := coprime_three_squares_ap_step_dvd_24 hab' h1' hcop'
  have hbc' : b' < c' := by
    cases Nat.lt_or_ge b' c' with
    | inl h => exact h
    | inr hge =>
      exfalso
      have hlt : a' * a' < b' * b' := Nat.mul_lt_mul_of_lt_of_lt hab' hab'
      have hle : c' * c' ≤ b' * b' := Nat.mul_le_mul hge hge
      omega
  have hcd' : c' < d' := by
    cases Nat.lt_or_ge c' d' with
    | inl h => exact h
    | inr hge =>
      exfalso
      have hlt : b' * b' < c' * c' := Nat.mul_lt_mul_of_lt_of_lt hbc' hbc'
      have hle : d' * d' ≤ c' * c' := Nat.mul_le_mul hge hge
      omega
  have hcop_bc : Nat.gcd b' c' = 1 := by
    let q := Nat.gcd b' c'
    have hqb : q ∣ b' := Nat.gcd_dvd_left b' c'
    have hqc : q ∣ c' := Nat.gcd_dvd_right b' c'
    have hqa2 : q ∣ a' * a' :=
      (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd hqc c')).mp (h1' ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hqb b') 2)
    have hcop_qa : Nat.Coprime q a' := Nat.Coprime.coprime_dvd_left hqb (by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop')
    have := Nat.dvd_gcd (Nat.dvd_refl q) hqa2
    rw [Nat.Coprime.mul_right hcop_qa hcop_qa] at this; exact Nat.eq_one_of_dvd_one this
  have hd'_odd : d' % 2 = 1 := (coprime_three_squares_ap_step_dvd_24 hbc' h2' hcop_bc).2.2.1
  -- Set `x = (c' + a') / 2`, `y = (c' - a') / 2`, `u = (d' + b') / 2`, `v = (d' - b') / 2`.
  let x := (c' + a') / 2
  let y := (c' - a') / 2
  let u := (d' + b') / 2
  let v := (d' - b') / 2
  have hx_eq : 2 * x = c' + a' := by dsimp only [x]; omega
  have hy_eq : 2 * y = c' - a' := by dsimp only [y]; omega
  have hu_eq : 2 * u = d' + b' := by dsimp only [u]; omega
  have hv_eq : 2 * v = d' - b' := by dsimp only [v]; omega
  have hx_pos : 0 < x := by dsimp only [x]; omega
  have hy_pos : 0 < y := by dsimp only [y]; omega
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hv_pos : 0 < v := by dsimp only [v]; omega
  have hxy_uv : x * y = u * v := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    have hL : (c' + a') * (c' - a') + a' * a' = c' * c' := diff_sq_id (by omega)
    have hR : (d' + b') * (d' - b') + b' * b' = d' * d' := diff_sq_id (by omega)
    have h4L : 4 * (x * y) = (2 * x) * (2 * y) := by grind
    have h4R : 4 * (u * v) = (2 * u) * (2 * v) := by grind
    rw [h4L, h4R, hx_eq, hy_eq, hu_eq, hv_eq]; omega
  have hcop_xy : Nat.gcd x y = 1 := by
    let q := Nat.gcd x y
    have hqc : q ∣ c' := by have hsum : x + y = c' := (by omega); rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hqa : q ∣ a' := by have hsum : y + a' = x := (by omega); exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsum ▸ Nat.gcd_dvd_left _ _)
    have hq2b2 : q ∣ 2 * (b' * b') := h1' ▸ Nat.dvd_add (Nat.dvd_mul_right_of_dvd hqa a') (Nat.dvd_mul_right_of_dvd hqc c')
    have hq_odd : q % 2 = 1 := by
      by_cases h0 : q % 2 = 0
      · exfalso; have h2c : 2 ∣ c' := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqc
        have := Nat.mod_eq_zero_of_dvd h2c; omega
      · omega
    have hqb2 : q ∣ b' * b' := (show Nat.Coprime q 2 by
      have hgcd : Nat.gcd q 2 ∣ 2 := Nat.gcd_dvd_right q 2
      have hle2 := Nat.le_of_dvd (by decide) hgcd
      have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by decide)
      have hc : Nat.gcd q 2 = 1 ∨ Nat.gcd q 2 = 2 := by omega
      rcases hc with h | h
      · exact h
      · exfalso; have := Nat.mod_eq_zero_of_dvd (h ▸ Nat.gcd_dvd_left q 2); omega).dvd_of_dvd_mul_left hq2b2
    have hcop_qb : Nat.Coprime q b' := Nat.Coprime.coprime_dvd_left hqa hcop'
    have := Nat.dvd_gcd (Nat.dvd_refl q) hqb2
    rw [Nat.Coprime.mul_right hcop_qb hcop_qb] at this; exact Nat.eq_one_of_dvd_one this
  have hcop_uv : Nat.gcd u v = 1 := by
    let q := Nat.gcd u v
    have hqd : q ∣ d' := by have hsum : u + v = d' := (by omega); rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hqb : q ∣ b' := by have hsum : v + b' = u := (by omega); exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsum ▸ Nat.gcd_dvd_left _ _)
    have hq2c2 : q ∣ 2 * (c' * c') := h2' ▸ Nat.dvd_add (Nat.dvd_mul_right_of_dvd hqb b') (Nat.dvd_mul_right_of_dvd hqd d')
    have hq_odd : q % 2 = 1 := by
      by_cases h0 : q % 2 = 0
      · exfalso; have h2b : 2 ∣ b' := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqb
        have := Nat.mod_eq_zero_of_dvd h2b; omega
      · omega
    have hqc2 : q ∣ c' * c' := (show Nat.Coprime q 2 by
      have hgcd : Nat.gcd q 2 ∣ 2 := Nat.gcd_dvd_right q 2
      have hle2 := Nat.le_of_dvd (by decide) hgcd
      have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by decide)
      have hc : Nat.gcd q 2 = 1 ∨ Nat.gcd q 2 = 2 := by omega
      rcases hc with h | h
      · exact h
      · exfalso; have := Nat.mod_eq_zero_of_dvd (h ▸ Nat.gcd_dvd_left q 2); omega).dvd_of_dvd_mul_left hq2c2
    have hcop_qc : Nat.Coprime q c' := Nat.Coprime.coprime_dvd_left hqb hcop_bc
    have := Nat.dvd_gcd (Nat.dvd_refl q) hqc2
    rw [Nat.Coprime.mul_right hcop_qc hcop_qc] at this; exact Nat.eq_one_of_dvd_one this
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hxpq, hyrs, hupr, hvqs,
          hcpq, hcpr, hcps, hcqr, hcqs, hcrs⟩ :=
    coprime_four_factor hx_pos hy_pos hu_pos hv_pos hcop_xy hcop_uv hxy_uv
  -- `u² + v² = c'² = (x + y)²` -> `(p r)² + (q s)² = (p q + r s)²` ->
  -- `p² r² + q² s² = p² q² + r² s² + 2 p q r s`!
  have hmain_eq : p * p * (r * r) + q * q * (s * s) = p * p * (q * q) + r * r * (s * s) + 2 * (p * q * r * s) := by
    have hu2v2 : u * u + v * v = c' * c' := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      have h1 : 4 * (u * u + v * v) = (2 * u) * (2 * u) + (2 * v) * (2 * v) := by grind
      have h2 : (d' + b') * (d' + b') + (d' - b') * (d' - b') = 2 * (d' * d' + b' * b') := by
        have hle : b' ≤ d' := by omega
        have hsub : (d' - b') + b' = d' := by omega
        grind
      rw [h1, hu_eq, hv_eq, h2]; omega
    have hxy_c : x + y = c' := by omega
    have heq0 : u * u + v * v = (x + y) * (x + y) := by rw [hxy_c, hu2v2]
    rw [hupr, hvqs, hxpq, hyrs] at heq0; grind
  -- Reduce the symmetric equation `(P² - S²)(R² - Q²) = 2 P Q R S` to `euler_concordant_1_4_impossible`!
  have hreduce : ∀ P Q R S : Nat, 0 < P → 0 < Q → 0 < R → 0 < S →
      S < P → Q < R →
      Nat.gcd P S = 1 → Nat.gcd Q R = 1 →
      (P * P - S * S) * (R * R - Q * Q) = 2 * (P * S) * (Q * R) → False := by
    intro P Q R S hP hQ hR hS hSP hQR hcPS hcQR hprod
    -- First show `P*S ∣ R² - Q²` and `Q*R ∣ P² - S²`!
    have hcop_P2S2 : Nat.Coprime (P * P - S * S) (P * S) := by
      let d := Nat.gcd (P * P - S * S) (P * S)
      have hd1 : d ∣ P * P - S * S := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ P * S := Nat.gcd_dvd_right _ _
      have hd_cop_P : Nat.Coprime (Nat.gcd d P) S := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right d P) hcPS
      have hgcd_dP : Nat.gcd d P = 1 := by
        let e := Nat.gcd d P
        have heP : e ∣ P := Nat.gcd_dvd_right d P
        have heS2 : e ∣ S * S := by
          have hle : S * S ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
          have hsum : (P * P - S * S) + S * S = P * P := by omega
          exact (Nat.dvd_add_right (Nat.dvd_trans (Nat.gcd_dvd_left d P) hd1)).mp (hsum.symm ▸ Nat.dvd_mul_right_of_dvd heP P)
        have := Nat.dvd_gcd (Nat.dvd_refl e) heS2
        rw [Nat.Coprime.mul_right hd_cop_P hd_cop_P] at this; exact Nat.eq_one_of_dvd_one this
      have hgcd_dS : Nat.gcd d S = 1 := by
        let e := Nat.gcd d S
        have heS : e ∣ S := Nat.gcd_dvd_right d S
        have heP2 : e ∣ P * P := by
          have hle : S * S ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
          have : (P * P - S * S) + S * S = P * P := by omega
          rw [← this]; exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left d S) hd1) (Nat.dvd_mul_right_of_dvd heS S)
        have he_cop_P : Nat.Coprime e P := Nat.Coprime.coprime_dvd_left heS (by rw [Nat.Coprime, Nat.gcd_comm]; exact hcPS)
        have := Nat.dvd_gcd (Nat.dvd_refl e) heP2
        rw [Nat.Coprime.mul_right he_cop_P he_cop_P] at this; exact Nat.eq_one_of_dvd_one this
      have hd_cop : Nat.Coprime d (P * S) := Nat.Coprime.mul_right hgcd_dP hgcd_dS
      have := Nat.dvd_gcd (Nat.dvd_refl d) hd2
      rw [hd_cop] at this; exact Nat.eq_one_of_dvd_one this
    have hcop_R2Q2 : Nat.Coprime (R * R - Q * Q) (Q * R) := by
      let d := Nat.gcd (R * R - Q * Q) (Q * R)
      have hd1 : d ∣ R * R - Q * Q := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ Q * R := Nat.gcd_dvd_right _ _
      have hgcd_dR : Nat.gcd d R = 1 := by
        let e := Nat.gcd d R
        have heR : e ∣ R := Nat.gcd_dvd_right d R
        have heQ2 : e ∣ Q * Q := by
          have hle : Q * Q ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
          have hsum : (R * R - Q * Q) + Q * Q = R * R := by omega
          exact (Nat.dvd_add_right (Nat.dvd_trans (Nat.gcd_dvd_left d R) hd1)).mp (hsum.symm ▸ Nat.dvd_mul_right_of_dvd heR R)
        have he_cop_Q : Nat.Coprime e Q := Nat.Coprime.coprime_dvd_left heR (by rw [Nat.Coprime, Nat.gcd_comm]; exact hcQR)
        have := Nat.dvd_gcd (Nat.dvd_refl e) heQ2
        rw [Nat.Coprime.mul_right he_cop_Q he_cop_Q] at this; exact Nat.eq_one_of_dvd_one this
      have hgcd_dQ : Nat.gcd d Q = 1 := by
        let e := Nat.gcd d Q
        have heQ : e ∣ Q := Nat.gcd_dvd_right d Q
        have heR2 : e ∣ R * R := by
          have hle : Q * Q ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
          have : (R * R - Q * Q) + Q * Q = R * R := by omega
          rw [← this]; exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left d Q) hd1) (Nat.dvd_mul_right_of_dvd heQ Q)
        have he_cop_R : Nat.Coprime e R := Nat.Coprime.coprime_dvd_left heQ hcQR
        have := Nat.dvd_gcd (Nat.dvd_refl e) heR2
        rw [Nat.Coprime.mul_right he_cop_R he_cop_R] at this; exact Nat.eq_one_of_dvd_one this
      have hd_cop : Nat.Coprime d (Q * R) := Nat.Coprime.mul_right hgcd_dQ hgcd_dR
      have := Nat.dvd_gcd (Nat.dvd_refl d) hd2
      rw [hd_cop] at this; exact Nat.eq_one_of_dvd_one this
    have hPS_dvd : P * S ∣ R * R - Q * Q :=
      hcop_P2S2.symm.dvd_of_dvd_mul_left ⟨2 * (Q * R), by rw [hprod]; grind⟩
    have hQR_dvd : Q * R ∣ P * P - S * S :=
      hcop_R2Q2.symm.dvd_of_dvd_mul_right ⟨2 * (P * S), by rw [hprod]; grind⟩
    rcases hQR_dvd with ⟨k1, hk1⟩
    rcases hPS_dvd with ⟨k2, hk2⟩
    have hk12 : k1 * k2 = 2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hP hS) (Nat.mul_pos hQ hR))
      calc (P * S) * (Q * R) * (k1 * k2) = (Q * R * k1) * (P * S * k2) := by grind
        _ = (P * P - S * S) * (R * R - Q * Q) := by rw [← hk1, ← hk2]
        _ = (P * S) * (Q * R) * 2 := by rw [hprod]; grind
    -- So either `(k1, k2) = (1, 2)` or `(2, 1)`; unify into `hpair`!
    have hpair : ∀ P' S' R' Q' : Nat, 0 < P' → 0 < S' → 0 < R' → 0 < Q' →
        S' < P' → Q' < R' → Nat.gcd P' S' = 1 → Nat.gcd Q' R' = 1 →
        P' * P' - S' * S' = Q' * R' → R' * R' - Q' * Q' = 2 * (P' * S') → False := by
      intro P' S' R' Q' hP' hS' hR' hQ' hSP' hQR' hcPS' hcQR' hE1 hE2
      have hRQ_odd : R' % 2 = 1 ∧ Q' % 2 = 1 := by
        have hev : (R' * R' - Q' * Q') % 2 = 0 := by rw [hE2]; omega
        have hle : Q' * Q' ≤ R' * R' := Nat.mul_le_mul (by omega) (by omega)
        have hsame : (R' * R') % 2 = (Q' * Q') % 2 := by omega
        rw [Nat.mul_mod R' R', Nat.mul_mod Q' Q'] at hsame
        by_cases hR0 : R' % 2 = 0
        · exfalso
          have hQ0 : Q' % 2 = 0 := by
            have hm : Q' % 2 = 0 ∨ Q' % 2 = 1 := by omega
            rcases hm with h | h
            · exact h
            · simp [hR0, h] at hsame
          have h2d : 2 ∣ Nat.gcd Q' R' := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hQ0) (Nat.dvd_of_mod_eq_zero hR0)
          rw [hcQR'] at h2d; exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
        · have hQ1 : Q' % 2 = 1 := by
            have hR1 : R' % 2 = 1 := by omega
            have hm : Q' % 2 = 0 ∨ Q' % 2 = 1 := by omega
            rcases hm with h | h
            · simp [hR1, h] at hsame
            · exact h
          exact ⟨by omega, hQ1⟩
      let A := (R' + Q') / 2
      let B1 := (R' - Q') / 2
      have hA_eq : 2 * A = R' + Q' := by dsimp only [A]; omega
      have hB1_eq : 2 * B1 = R' - Q' := by dsimp only [B1]; omega
      have hA_pos : 0 < A := by dsimp only [A]; omega
      have hB1_pos : 0 < B1 := by dsimp only [B1]; omega
      have hPS_2AB : P' * S' = 2 * (A * B1) := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        have hdiff : (R' + Q') * (R' - Q') + Q' * Q' = R' * R' := diff_sq_id (by omega)
        have h1 : 2 * (2 * (A * B1)) = (2 * A) * (2 * B1) := by grind
        rw [h1, hA_eq, hB1_eq]; omega
      have hPS_AB_sq : P' * P' + B1 * B1 = S' * S' + A * A := by
        have hQR_AB : Q' * R' + B1 * B1 = A * A := by
          have hR_eq : R' = A + B1 := by omega
          have hQ_eq : Q' + B1 = A := by omega
          grind
        have hle : S' * S' ≤ P' * P' := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hcop_AB : Nat.gcd A B1 = 1 := by
        let d := Nat.gcd A B1
        have hdR : d ∣ R' := by have hsum : A + B1 = R' := (by omega); rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hdQ : d ∣ Q' := by have hsum : B1 + Q' = A := (by omega); exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsum ▸ Nat.gcd_dvd_left _ _)
        have := Nat.dvd_gcd hdQ hdR; rw [hcQR'] at this; exact Nat.eq_one_of_dvd_one this
      -- One of `P', S'` is even! Handle both via `hstep_ps`:
      have h2_or : 2 ∣ P' ∨ 2 ∣ S' := by
        have hm := Nat.mod_eq_zero_of_dvd (⟨A * B1, hPS_2AB⟩ : 2 ∣ P' * S')
        rw [Nat.mul_mod] at hm
        have h1 : P' % 2 = 0 ∨ P' % 2 = 1 := by omega
        have h2 : S' % 2 = 0 ∨ S' % 2 = 1 := by omega
        rcases h1 with ha | ha <;> rcases h2 with hb | hb
        · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
        · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
        · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)
        · exfalso; rw [ha, hb] at hm; simp at hm
      -- Both `P' = 2 p1` and `S' = 2 s1` yield `w² (4 z² - u1²) = v1² (u1² - z²)` (up to swapping names)!
      have hfinal : ∀ w v1 z u1 : Nat, 0 < w → 0 < v1 → 0 < z → 0 < u1 →
          Nat.gcd w v1 = 1 → Nat.gcd z u1 = 1 →
          w * w * (4 * (z * z)) + v1 * v1 * (z * z) = w * w * (u1 * u1) + v1 * v1 * (u1 * u1) → False := by
        intro w v1 z u1 hw hv1 hz hu1 hcwv hczu hlin
        have hz_lt_u1 : z < u1 := by
          cases Nat.lt_or_ge z u1 with
          | inl h => exact h
          | inr hge =>
            exfalso
            have h1 : u1 * u1 ≤ z * z := Nat.mul_le_mul hge hge
            have h2 : w * w * (u1 * u1) ≤ w * w * (z * z) := Nat.mul_le_mul_left _ h1
            have h3 : v1 * v1 * (u1 * u1) ≤ v1 * v1 * (z * z) := Nat.mul_le_mul_left _ h1
            have hpos : 0 < w * w * (z * z) := Nat.mul_pos (Nat.mul_pos hw hw) (Nat.mul_pos hz hz)
            have h4 : w * w * (4 * (z * z)) = 4 * (w * w * (z * z)) := by grind
            omega
        have hu1_lt_2z : u1 < 2 * z := by
          cases Nat.lt_or_ge u1 (2 * z) with
          | inl h => exact h
          | inr hge =>
            exfalso
            have h1 : 4 * (z * z) ≤ u1 * u1 := by have := Nat.mul_le_mul hge hge; grind
            have h2 : w * w * (4 * (z * z)) ≤ w * w * (u1 * u1) := Nat.mul_le_mul_left _ h1
            have h3 : v1 * v1 * (z * z) < v1 * v1 * (u1 * u1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hz_lt_u1 hz_lt_u1) (Nat.mul_pos hv1 hv1)
            omega
        have hz2_lt_u12 : z * z < u1 * u1 := Nat.mul_lt_mul_of_lt_of_lt hz_lt_u1 hz_lt_u1
        have hu12_lt_4z2 : u1 * u1 < 4 * (z * z) := by have := Nat.mul_lt_mul_of_lt_of_lt hu1_lt_2z hu1_lt_2z; grind
        have hfac : w * w * (4 * (z * z) - u1 * u1) = v1 * v1 * (u1 * u1 - z * z) := by
          have h1 : w * w * (4 * (z * z) - u1 * u1) + w * w * (u1 * u1) = w * w * (4 * (z * z)) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h2 : v1 * v1 * (u1 * u1 - z * z) + v1 * v1 * (z * z) = v1 * v1 * (u1 * u1) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hcop_w2v2 : Nat.Coprime (w * w) (v1 * v1) :=
          Nat.Coprime.mul_left (Nat.Coprime.mul_right hcwv hcwv) (Nat.Coprime.mul_right hcwv hcwv)
        have hw2_dvd : w * w ∣ u1 * u1 - z * z := hcop_w2v2.dvd_of_dvd_mul_left ⟨4 * (z * z) - u1 * u1, hfac.symm⟩
        rcases hw2_dvd with ⟨t, ht⟩
        have hv2_eq : 4 * (z * z) - u1 * u1 = t * (v1 * v1) := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hw hw)
          calc w * w * (4 * (z * z) - u1 * u1) = v1 * v1 * (u1 * u1 - z * z) := hfac
            _ = v1 * v1 * (w * w * t) := by rw [ht]
            _ = w * w * (t * (v1 * v1)) := by grind
        have ht_dvd_3 : t ∣ 3 := by
          have ht1 : t ∣ u1 * u1 - z * z := ⟨w * w, by rw [ht, Nat.mul_comm]⟩
          have ht2 : t ∣ 4 * (z * z) - u1 * u1 := ⟨v1 * v1, hv2_eq⟩
          have ht3z2 : t ∣ 3 * (z * z) := by
            have : (u1 * u1 - z * z) + (4 * (z * z) - u1 * u1) = 3 * (z * z) := by omega
            rw [← this]; exact Nat.dvd_add ht1 ht2
          have ht3u2 : t ∣ 3 * (u1 * u1) := by
            have : 4 * (u1 * u1 - z * z) + (4 * (z * z) - u1 * u1) = 3 * (u1 * u1) := by rw [Nat.mul_sub]; omega
            rw [← this]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ht1 4) ht2
          have hg1 : Nat.gcd (z * z) (u1 * u1) = 1 :=
            Nat.Coprime.mul_left (Nat.Coprime.mul_right hczu hczu) (Nat.Coprime.mul_right hczu hczu)
          have hg3 : Nat.gcd (3 * (z * z)) (3 * (u1 * u1)) = 3 := by rw [Nat.gcd_mul_left, hg1, Nat.mul_one]
          rw [← hg3]; exact Nat.dvd_gcd ht3z2 ht3u2
        have ht_pos : 0 < t := by cases t with | zero => simp at ht; omega | succ _ => omega
        have ht_cases : t = 1 ∨ t = 3 := by
          have hle3 := Nat.le_of_dvd (by decide) ht_dvd_3
          have hc : t = 1 ∨ t = 2 ∨ t = 3 := by omega
          rcases hc with h | h | h
          · exact Or.inl h
          · exfalso; rw [h] at ht_dvd_3; exact absurd (Nat.mod_eq_zero_of_dvd ht_dvd_3) (by decide)
          · exact Or.inr h
        rcases ht_cases with rfl | rfl
        · -- `t = 1` => `3 z² = w² + v1²`, impossible mod 3 since `gcd(w, v1) = 1`!
          have hsum3 : w * w + v1 * v1 = 3 * (z * z) := by simp only [Nat.mul_one, Nat.one_mul] at ht hv2_eq; omega
          exact not_three_dvd_sum_sq_coprime hcwv ⟨z * z, hsum3⟩
        · -- `t = 3` => `v1² + w² = z²` AND `v1² + 4 w² = u1²` -> CONTRADICTION by `euler_concordant_1_4_impossible`!!
          have hE1' : v1 * v1 + w * w = z * z := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
            have h1 : 3 * (v1 * v1 + w * w) = 3 * (v1 * v1) + w * w * 3 := by grind
            rw [h1, ← hv2_eq, ← ht]; omega
          have hE2' : v1 * v1 + 4 * (w * w) = u1 * u1 := by
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
            have h1 : 3 * (v1 * v1 + 4 * (w * w)) = 3 * (v1 * v1) + 4 * (w * w * 3) := by grind
            rw [h1, ← hv2_eq, ← ht]; omega
          exact euler_concordant_1_4_impossible (u1 + z) v1 w z u1 (Nat.le_refl _) hv1 hw hz hu1 hE1' hE2'
      rcases h2_or with ⟨p1, hp1⟩ | ⟨s1, hs1⟩
      · have hp1_pos : 0 < p1 := by cases p1 with | zero => simp at hp1; omega | succ _ => omega
        have hcop_p1S : Nat.gcd p1 S' = 1 := Nat.Coprime.coprime_dvd_left ⟨2, by rw [Nat.mul_comm, ← hp1]⟩ hcPS'
        have hp1S_AB : p1 * S' = A * B1 := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          calc 2 * (p1 * S') = (2 * p1) * S' := (Nat.mul_assoc 2 p1 S').symm
            _ = P' * S' := by rw [← hp1]
            _ = 2 * (A * B1) := hPS_2AB
        obtain ⟨w, z, u1, v1, hw, hz, hu1, hv1, hp1_wz, hS'_u1v1, hA_wu1, hB1_zv1,
                _, _, hcwv, hczu, _, _⟩ :=
          coprime_four_factor hp1_pos hS' hA_pos hB1_pos hcop_p1S hcop_AB hp1S_AB
        have hlin : w * w * (4 * (z * z)) + v1 * v1 * (z * z) = w * w * (u1 * u1) + v1 * v1 * (u1 * u1) := by
          rw [hp1, hp1_wz, hS'_u1v1, hA_wu1, hB1_zv1] at hPS_AB_sq; grind
        exact hfinal w v1 z u1 hw hv1 hz hu1 hcwv hczu hlin
      · have hs1_pos : 0 < s1 := by cases s1 with | zero => simp at hs1; omega | succ _ => omega
        have hcop_Ps1 : Nat.gcd P' s1 = 1 := Nat.Coprime.coprime_dvd_right ⟨2, by rw [Nat.mul_comm, ← hs1]⟩ hcPS'
        have hPs1_AB : P' * s1 = A * B1 := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          calc 2 * (P' * s1) = P' * (2 * s1) := by grind
            _ = P' * S' := by rw [← hs1]
            _ = 2 * (A * B1) := hPS_2AB
        obtain ⟨w, z, u1, v1, hw, hz, hu1, hv1, hP'_wz, hs1_u1v1, hA_wu1, hB1_zv1,
                _, _, hcwv, hczu, _, _⟩ :=
          coprime_four_factor hP' hs1_pos hA_pos hB1_pos hcop_Ps1 hcop_AB hPs1_AB
        have hlin : v1 * v1 * (4 * (u1 * u1)) + w * w * (u1 * u1) = v1 * v1 * (z * z) + w * w * (z * z) := by
          rw [hs1, hP'_wz, hs1_u1v1, hA_wu1, hB1_zv1] at hPS_AB_sq; grind
        exact hfinal v1 w u1 z hv1 hw hu1 hz (by rw [Nat.gcd_comm]; exact hcwv) (by rw [Nat.gcd_comm]; exact hczu) hlin
    have hk_or : (k1 = 1 ∧ k2 = 2) ∨ (k1 = 2 ∧ k2 = 1) := by
      have hk1_le : k1 ≤ 2 := by
        cases k2 with
        | zero => simp at hk12
        | succ k2' => have := Nat.mul_le_mul_left k1 (show 1 ≤ k2' + 1 by omega); simp at this; omega
      have hk1_pos : 0 < k1 := by cases k1 with | zero => simp at hk12 | succ _ => omega
      have hc : k1 = 1 ∨ k1 = 2 := by omega
      rcases hc with rfl | rfl
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    rcases hk_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpair P S R Q hP hS hR hQ hSP hQR hcPS hcQR (by rw [hk1, Nat.mul_one]) (by rw [hk2]; grind)
    · exact hpair R Q P S hR hQ hP hS hQR hSP (by rw [Nat.gcd_comm]; exact hcQR) (by rw [Nat.gcd_comm]; exact hcPS)
        (by rw [hk2, Nat.mul_one]; grind) (by rw [hk1]; grind)
  -- Split `(p, s)` and `(r, q)` ordering to invoke `hreduce`!
  have h2pqrs_pos : 0 < 2 * (p * q * r * s) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hq) hr) hs)
  by_cases hsp : s < p
  · have hqr : q < r := by
      cases Nat.lt_or_ge q r with
      | inl h => exact h
      | inr hge =>
        exfalso
        have hr2_le_q2 : r * r ≤ q * q := Nat.mul_le_mul hge hge
        have hs2_lt_p2 : s * s < p * p := Nat.mul_lt_mul_of_lt_of_lt hsp hsp
        have h1 := diff_prod_id (Nat.le_of_lt hs2_lt_p2) hr2_le_q2
        have hc1 : s * s * (q * q) = q * q * (s * s) := Nat.mul_comm _ _
        have hc2 : s * s * (r * r) = r * r * (s * s) := Nat.mul_comm _ _
        omega
    have hfac : (p * p - s * s) * (r * r - q * q) = 2 * (p * s) * (q * r) := by
      have hs2_le : s * s ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      have hq2_le : q * q ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
      have h1 := diff_prod_id hs2_le hq2_le
      have hc1 : s * s * (r * r) = r * r * (s * s) := Nat.mul_comm _ _
      have hc2 : s * s * (q * q) = q * q * (s * s) := Nat.mul_comm _ _
      have hcomm : 2 * (p * s) * (q * r) = 2 * (p * q * r * s) := by grind
      omega
    exact hreduce p q r s hp hq hr hs hsp hqr hcps hcqr hfac
  · have hps : p < s := by
      by_cases heq : p = s
      · exfalso; subst heq
        have hc1 : q * q * (p * p) = p * p * (q * q) := Nat.mul_comm _ _
        have hc2 : r * r * (p * p) = p * p * (r * r) := Nat.mul_comm _ _
        omega
      · omega
    have hrq : r < q := by
      cases Nat.lt_or_ge r q with
      | inl h => exact h
      | inr hge =>
        exfalso
        have hq2_le_r2 : q * q ≤ r * r := Nat.mul_le_mul hge hge
        have hp2_lt_s2 : p * p < s * s := Nat.mul_lt_mul_of_lt_of_lt hps hps
        have h1 := diff_prod_id (Nat.le_of_lt hp2_lt_s2) hq2_le_r2
        have hc1 : s * s * (q * q) = q * q * (s * s) := Nat.mul_comm _ _
        have hc2 : s * s * (r * r) = r * r * (s * s) := Nat.mul_comm _ _
        omega
    have hfac : (s * s - p * p) * (q * q - r * r) = 2 * (s * p) * (r * q) := by
      have hp2_le : p * p ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      have hr2_le : r * r ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
      have h1 := diff_prod_id hp2_le hr2_le
      have hc1 : s * s * (q * q) = q * q * (s * s) := Nat.mul_comm _ _
      have hc2 : s * s * (r * r) = r * r * (s * s) := Nat.mul_comm _ _
      have hcomm : 2 * (s * p) * (r * q) = 2 * (p * q * r * s) := by grind
      omega
    exact hreduce s r q p hs hr hq hp hps hrq (by rw [Nat.gcd_comm]; exact hcps) (by rw [Nat.gcd_comm]; exact hcqr) hfac

end Frontier85.P07
