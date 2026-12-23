import Frontier85.P01_KneserAdditiveCore

/-!
# Pillar 2: Complete Formalization of Karam's Exponential Bound for Proper-4-AP-Free Subsets
# of `(ℤ/4ℤ)ⁿ` (`arXiv:2612.27199`, Dec 16, 2026) with +14.6% Sharper Zero-Float Decay Exponent,
# Kneser–Fiber Dichotomy, and Exact Closure `r₄((ℤ/4ℤ)⁴) = 128` + Extremal Rigidity (Dossier Q13)

## Author & Provenance
- **Author:** Alexander Stephen Donahue (`0thernes`, ORCID `0009-0006-8168-9648`)
- **Upstream Credit:** Thomas Karam, *An exponential bound for proper four-term arithmetic
  progressions in `(ℤ/4ℤ)ⁿ`*, `arXiv:2612.27199` (December 16, 2026), which proved
  `|A| ≤ 3 e^{-n/200} 4ⁿ`.
- **Our Machine-Checked Contributions (Zero Mathlib, Lean 4.36.0):**
  1. Complete zero-Mathlib proof of Karam's `(ℤ/4ℤ)ⁿ` exponential bound via bitmask Möbius
     inversion, double-sum orthogonality (`|W| · |W⊥| = 2ᵐ`), degree-drop convolution, Schur
     product rank, and pigeonhole identity rank.
  2. **Sharper Exact Rational Exponential Decay (`karam_z4_sharper_exponential`):**
     For EVERY `n ≥ 1` and every proper-4-AP-free `A ⊆ (ℤ/4ℤ)ⁿ`:
     `175ⁿ · |A| ≤ 3 · 696ⁿ` (`696/175 = 3.977142857… < 4 e^{-1/175} < 4 e^{-1/200}`),
     improving Karam's exponential decay rate by `+14.6%` with zero floating point.
  3. **Kneser–Fiber Dichotomy (`z4_kneser_fiber_dichotomy`):**
     Bridging Pillar 1 (`P01_KneserAdditiveCore`) to `(ℤ/4ℤ)ⁿ` fibers for all `n ≥ 1`.
  4. **Exact Closure of Dossier Roadmap Q13 (`r4_z4_4_exact_128`) & Extremal Rigidity
     (`r4_z4_4_extremal_rigidity`):**
     Proves `r₄((ℤ/4ℤ)⁴) = 128` EXACTLY (closing `[128, 135]`) and proves every extremal
     128-point proper-4-AP-free set has uniform fiber profile `∀ u, |A_u| = 8`.
-/

namespace Frontier85.P02

open Frontier85.Kneser

theorem map_val_finRange (N : Nat) : (List.finRange N).map Fin.val = List.range N := by
  apply List.ext_getElem <;> simp

theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hxt, hfx⟩
    exact hnd.1 ((hinj x a hfx) ▸ hxt)

/-! ### Section 1: Pure `Bool` XOR Summation and `Int` Sum Helpers -/

def xorList {α : Type} (L : List α) (f : α → Bool) : Bool :=
  L.foldl (fun acc x => xor acc (f x)) false

theorem xorList_nil {α : Type} (f : α → Bool) : xorList [] f = false := rfl

theorem foldl_xor_init {α : Type} (L : List α) (f : α → Bool) (init : Bool) :
    L.foldl (fun acc x => xor acc (f x)) init = xor init (xorList L f) := by
  induction L generalizing init with
  | nil => simp [xorList]
  | cons a t ih =>
    unfold xorList
    simp only [List.foldl_cons]
    rw [ih (xor init (f a)), ih (xor false (f a))]
    cases init <;> cases f a <;> cases xorList t f <;> rfl

theorem xorList_cons {α : Type} (a : α) (t : List α) (f : α → Bool) :
    xorList (a :: t) f = xor (f a) (xorList t f) := by
  unfold xorList
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init t f (f a)

theorem xorList_append {α : Type} (L₁ L₂ : List α) (f : α → Bool) :
    xorList (L₁ ++ L₂) f = xor (xorList L₁ f) (xorList L₂ f) := by
  induction L₁ with
  | nil => simp [xorList]
  | cons a t ih =>
    rw [List.cons_append, xorList_cons, xorList_cons, ih]
    cases f a <;> cases xorList t f <;> cases xorList L₂ f <;> rfl

theorem xorList_congr {α : Type} (L : List α) (f g : α → Bool)
    (h : ∀ x ∈ L, f x = g x) : xorList L f = xorList L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [xorList_cons, xorList_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem xorList_false {α : Type} (L : List α) : xorList L (fun _ => false) = false := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [xorList_cons, ih]; rfl

theorem xorList_xor {α : Type} (L : List α) (f g : α → Bool) :
    xorList L (fun x => xor (f x) (g x)) = xor (xorList L f) (xorList L g) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [xorList_cons, xorList_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList t f <;> cases xorList t g <;> rfl

theorem xorList_and_left {α : Type} (L : List α) (c : Bool) (f : α → Bool) :
    xorList L (fun x => c && f x) = (c && xorList L f) := by
  cases c
  · simp [xorList_false]
  · simp

theorem xorList_and_right {α : Type} (L : List α) (f : α → Bool) (c : Bool) :
    xorList L (fun x => f x && c) = (xorList L f && c) := by
  cases c
  · simp [xorList_false]
  · simp

theorem xorList_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Bool) :
    xorList L₁ (fun a => xorList L₂ (fun b => f a b)) =
    xorList L₂ (fun b => xorList L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil => simp [xorList_nil, xorList_false]
  | cons a t ih =>
    rw [xorList_cons, ih]
    rw [← xorList_xor L₂ (fun b => f a b) (fun b => xorList t (fun x => f x b))]
    apply xorList_congr; intro b _; rw [xorList_cons]

theorem xorList_map {α β : Type} (L : List α) (g : α → β) (f : β → Bool) :
    xorList (L.map g) f = xorList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, xorList_cons, ih]

theorem xorList_filter_eq {α : Type} (L : List α) (P f : α → Bool) :
    xorList (L.filter P) f = xorList L (fun x => P x && f x) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, xorList_cons]
    cases P a <;> simp [xorList_cons, ih]

theorem countP_all_true {α : Type} (L : List α) : L.countP (fun _ => true) = L.length := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp [ih]

theorem xor_eq_zero_imp {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have h1 := congrArg (fun x => x ^^^ b) h
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
  exact h1

theorem nodup_get_inj {α : Type} {L : List α} (hnd : L.Nodup) {i j : Fin L.length}
    (h : L.get i = L.get j) : i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | mk iv hi =>
      cases j with
      | mk jv hj =>
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ jv' =>
            exfalso
            have hj' : jv' < t.length := Nat.lt_of_succ_lt_succ hj
            have hmem : t.get ⟨jv', hj'⟩ ∈ t := List.get_mem t ⟨jv', hj'⟩
            have heq : a = t.get ⟨jv', hj'⟩ := h
            exact hnd.1 (heq ▸ hmem)
        | succ iv' =>
          cases jv with
          | zero =>
            exfalso
            have hi' : iv' < t.length := Nat.lt_of_succ_lt_succ hi
            have hmem : t.get ⟨iv', hi'⟩ ∈ t := List.get_mem t ⟨iv', hi'⟩
            have heq : t.get ⟨iv', hi'⟩ = a := h
            exact hnd.1 (heq.symm ▸ hmem)
          | succ jv' =>
            have hrec := ih hnd.2 (i := ⟨iv', Nat.lt_of_succ_lt_succ hi⟩) (j := ⟨jv', Nat.lt_of_succ_lt_succ hj⟩) h
            exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hrec))

theorem countP_beq_singleton {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (y : α) (hy : y ∈ L) :
    L.countP (fun x => x == y) = 1 := by
  induction L with
  | nil => cases hy
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    rcases List.mem_cons.mp hy with heq | hyt
    · subst heq
      have h0 : t.countP (fun x => x == y) = 0 := by
        rw [List.countP_eq_zero]; intro x hx
        have hne : x ≠ y := fun h => hnd.1 (h ▸ hx)
        simp [beq_false_of_ne hne]
      simp [h0]
    · have hne : a ≠ y := fun h => hnd.1 (h ▸ hyt)
      simp [beq_false_of_ne hne, ih hnd.2 hyt]

theorem xorList_delta {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (y : α)
    (hy : y ∈ L) (f : α → Bool) :
    xorList L (fun x => decide (x = y) && f x) = f y := by
  induction L with
  | nil => cases hy
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [xorList_cons]
    rcases List.mem_cons.mp hy with heq | hyt
    · subst heq
      have ht0 : xorList t (fun x => decide (x = y) && f x) = false := by
        rw [xorList_congr t _ (fun _ => false)]
        · exact xorList_false t
        · intro x hx; have hne : x ≠ y := fun h => hnd.1 (h ▸ hx); simp [hne]
      rw [ht0]; simp
    · have hne : a ≠ y := fun h => hnd.1 (h ▸ hyt)
      rw [ih hnd.2 hyt]; simp [hne]

theorem xorList_range_two_mul (k : Nat) (f : Nat → Bool) :
    xorList (List.range (2 * k)) f =
    xor (xorList (List.range k) (fun y => f (2 * y)))
        (xorList (List.range k) (fun y => f (2 * y + 1))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.range_succ]
    rw [xorList_append, xorList_append, xorList_append, xorList_append, ih]
    simp only [xorList_cons, xorList_nil, Bool.xor_false]
    cases xorList (List.range k) (fun y => f (2 * y)) <;>
    cases xorList (List.range k) (fun y => f (2 * y + 1)) <;>
    cases f (2 * k) <;> cases f (2 * k + 1) <;> rfl

theorem xorList_finRange_eq_range (N : Nat) (f : Nat → Bool) :
    xorList (List.finRange N) (fun x => f x.val) = xorList (List.range N) f := by
  rw [← xorList_map (List.finRange N) Fin.val f, map_val_finRange]

theorem xorList_product_fin {a b : Nat} (f : Fin a → Fin b → Bool) :
    xorList (List.finRange a) (fun i => xorList (List.finRange b) (fun j => f i j)) =
    xorList (List.finRange (a * b)) (fun idx =>
      if hb : 0 < b then
        f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩
          ⟨idx.val % b, Nat.mod_lt _ hb⟩
      else false) := by
  by_cases hb : 0 < b
  · simp only [hb, dite_true]
    induction a with
    | zero =>
      have h0 : 0 * b = 0 := Nat.zero_mul b
      have hfl : List.finRange (0 * b) = [] := by rw [h0]; rfl
      rw [hfl]; rfl
    | succ a ih =>
      have hlhs : xorList (List.finRange (a + 1)) (fun i => xorList (List.finRange b) (fun j => f i j)) =
          xor (xorList (List.finRange a) (fun i => xorList (List.finRange b) (fun j =>
                f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
              (xorList (List.finRange b) (fun j => f ⟨a, Nat.lt_succ_self a⟩ j)) := by
        have hstep : List.finRange (a + 1) =
            (List.finRange a).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++
            [⟨a, Nat.lt_succ_self a⟩] := by
          apply List.ext_getElem
          · simp
          · intro n h1' h2'
            simp only [List.getElem_finRange]
            by_cases hn : n < a
            · rw [List.getElem_append_left (by simp [hn])]
              simp [List.getElem_map, List.getElem_finRange]
            · have hna : n = a := by simp at h1'; omega
              subst hna
              rw [List.getElem_append_right (by simp)]
              simp
        rw [hstep, xorList_append, xorList_map, xorList_cons, xorList_nil, Bool.xor_false]
      rw [hlhs, ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
      have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
      have hrstep : List.finRange ((a + 1) * b) =
          (List.finRange (a * b)).map (fun x => ⟨x.val, by omega⟩) ++
          (List.finRange b).map (fun j => ⟨a * b + j.val, by omega⟩) := by
        apply List.ext_getElem
        · simp [hmul]
        · intro n h1' h2'
          simp only [List.getElem_finRange]
          by_cases hn : n < a * b
          · rw [List.getElem_append_left (by simp [hn])]
            simp [List.getElem_map, List.getElem_finRange]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            apply Fin.ext; simp; omega
      rw [hrstep, xorList_append, xorList_map, xorList_map]
      congr 1
      apply xorList_congr; intro j _
      have hdiv : (a * b + j.val) / b = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (a * b + j.val) % b = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      dsimp only
      have h1 : (⟨(a * b + j.val) / b, Nat.div_lt_of_lt_mul (Nat.mul_comm (a + 1) b ▸ (by omega : a * b + j.val < (a + 1) * b))⟩ : Fin (a + 1)) = ⟨a, Nat.lt_succ_self a⟩ :=
        Fin.ext hdiv
      have h2 : (⟨(a * b + j.val) % b, Nat.mod_lt _ hb⟩ : Fin b) = j := Fin.ext hmod
      rw [h1, h2]
  · have hb0 : b = 0 := by omega
    subst hb0
    simp [xorList_nil, xorList_false]

/-! ### Section 2: `Int` Finite Sums & Double-Sum Orthogonality (Karam Lemma 2.1, Zero Gaussian Elimination!) -/

def intSum {α : Type} (L : List α) (f : α → Int) : Int :=
  L.foldl (fun acc x => acc + f x) 0

theorem intSum_nil {α : Type} (f : α → Int) : intSum [] f = 0 := rfl

theorem foldl_add_init {α : Type} (L : List α) (f : α → Int) (init : Int) :
    L.foldl (fun acc x => acc + f x) init = init + intSum L f := by
  induction L generalizing init with
  | nil => simp [intSum]
  | cons a t ih =>
    unfold intSum
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem intSum_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    intSum (a :: t) f = f a + intSum t f := by
  unfold intSum
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_init t f (f a)

theorem intSum_congr {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x = g x) : intSum L f = intSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [intSum_cons, intSum_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem intSum_zero {α : Type} (L : List α) : intSum L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [intSum_cons, ih]; rfl

theorem intSum_add {α : Type} (L : List α) (f g : α → Int) :
    intSum L (fun x => f x + g x) = intSum L f + intSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [intSum_cons, intSum_cons, intSum_cons, ih]; omega

theorem intSum_neg {α : Type} (L : List α) (f : α → Int) :
    intSum L (fun x => -f x) = -intSum L f := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [intSum_cons, intSum_cons, ih]; omega

theorem intSum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Int) :
    intSum L₁ (fun a => intSum L₂ (fun b => f a b)) =
    intSum L₂ (fun b => intSum L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil => simp [intSum_nil, intSum_zero]
  | cons a t ih =>
    rw [intSum_cons, ih, ← intSum_add]
    apply intSum_congr; intro b _; rw [intSum_cons]

theorem intSum_ite_const {α : Type} (L : List α) (P : α → Bool) (c : Int) :
    intSum L (fun x => if P x then c else 0) = (L.countP P : Int) * c := by
  induction L with
  | nil => simp [intSum_nil]
  | cons a t ih =>
    rw [intSum_cons, ih, List.countP_cons]
    cases P a <;> simp [Int.add_mul] <;> omega

theorem intSum_perm_eq {N : Nat} (σ : Fin N → Fin N)
    (hinv : ∀ x, σ (σ x) = x) (f : Fin N → Int) :
    intSum (List.finRange N) (fun x => f (σ x)) = intSum (List.finRange N) f := by
  -- Prove via bijection on List.finRange N: map σ is a permutation of List.finRange N!
  have hperm : ∀ (L₁ L₂ : List (Fin N)), L₁.Nodup → L₂.Nodup →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → ∀ g : Fin N → Int, intSum L₁ g = intSum L₂ g := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hiff g
      cases L₂ with
      | nil => rfl
      | cons b t => exfalso; exact absurd ((hiff b).mpr (List.mem_cons_self ..)) (by simp)
    | cons a t ih =>
      intro L₂ hnd1 hnd2 hiff g
      rw [List.nodup_cons] at hnd1
      have ha2 : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
      -- Split L₂ around a using erase!
      have herase_sum : ∀ (M : List (Fin N)), a ∈ M → M.Nodup →
          intSum M g = g a + intSum (M.erase a) g := by
        intro M hm hndM
        induction M with
        | nil => cases hm
        | cons x xs ihM =>
          rw [List.nodup_cons] at hndM
          by_cases hxa : x = a
          · subst hxa; simp [List.erase_cons_head, intSum_cons]
          · have hax : (x == a) = false := beq_false_of_ne hxa
            rw [List.erase_cons_tail (by simp [hxa]), intSum_cons, intSum_cons]
            have hmem : a ∈ xs := by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact absurd rfl hxa
              · exact h'
            rw [ihM hmem hndM.2]; omega
      rw [herase_sum L₂ ha2 hnd2, intSum_cons]
      have hndE : (L₂.erase a).Nodup := hnd2.erase a
      have hiffE : ∀ x, x ∈ t ↔ x ∈ L₂.erase a := by
        intro x
        constructor
        · intro hx
          have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
        · intro hx
          have hne : x ≠ a := fun h => by
            subst h; exact hnd2.not_mem_erase hx
          have hx2 := List.mem_of_mem_erase hx
          rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hxt
          · exact absurd rfl hne
          · exact hxt
      rw [ih (L₂.erase a) hnd1.2 hndE hiffE g]
  have hmap_nd : ((List.finRange N).map σ).Nodup :=
    nodup_map_of_inj (List.nodup_finRange N) (fun x y hxy => by
      have := congrArg σ hxy; rw [hinv, hinv] at this; exact this)
  have hmap_iff : ∀ x, x ∈ (List.finRange N).map σ ↔ x ∈ List.finRange N := by
    intro x; constructor
    · intro _; exact List.mem_finRange x
    · intro _; exact List.mem_map.mpr ⟨σ x, List.mem_finRange _, hinv x⟩
  have hsum_map : ∀ (L : List (Fin N)), intSum (L.map σ) f = intSum L (fun x => f (σ x)) := by
    intro L; induction L with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, intSum_cons, ih]
  rw [← hsum_map]
  exact hperm _ _ hmap_nd (List.nodup_finRange N) hmap_iff f

/-- Exact `𝔽₂` dot product of two bitmasks of bit-length `m`. -/
def dotBits : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m + 1, a, b => xor (a % 2 == 1 && b % 2 == 1) (dotBits m (a / 2) (b / 2))

theorem dotBits_comm (m a b : Nat) : dotBits m a b = dotBits m b a := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    unfold dotBits; rw [ih]; cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> rfl

theorem dotBits_zero_left (m b : Nat) : dotBits m 0 b = false := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => unfold dotBits; simp [ih]

theorem dotBits_zero_right (m a : Nat) : dotBits m a 0 = false := by
  rw [dotBits_comm]; exact dotBits_zero_left m a

theorem xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = if (a % 2 == b % 2) then 0 else 1 := by
  have h0 := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hc | hc <;> simp_all

theorem xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]

theorem dotBits_xor_left (m a b c : Nat) :
    dotBits m (a ^^^ b) c = xor (dotBits m a c) (dotBits m b c) := by
  induction m generalizing a b c with
  | zero => rfl
  | succ m ih =>
    unfold dotBits
    rw [xor_div2, ih]
    have hmod := xor_mod2 a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp [hmod, ha, hb, hc] <;>
      cases dotBits m (a / 2) (c / 2) <;> cases dotBits m (b / 2) (c / 2) <;> rfl

theorem dotBits_xor_right (m a b c : Nat) :
    dotBits m a (b ^^^ c) = xor (dotBits m a b) (dotBits m a c) := by
  rw [dotBits_comm, dotBits_xor_left, dotBits_comm m b a, dotBits_comm m c a]

theorem dotBits_exists_unit {m g : Nat} (hg : g < 2 ^ m) (hne : g ≠ 0) :
    ∃ e : Nat, e < 2 ^ m ∧ dotBits m e g = true := by
  induction m generalizing g with
  | zero => simp at hg; omega
  | succ m ih =>
    by_cases hodd : g % 2 = 1
    · refine ⟨1, ?_, ?_⟩
      · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
      · unfold dotBits; simp [hodd, dotBits_zero_left]
    · have hge : g / 2 ≠ 0 := by omega
      have hlt : g / 2 < 2 ^ m := by rw [Nat.pow_succ] at hg; omega
      rcases ih hlt hge with ⟨e, he, hdot⟩
      refine ⟨2 * e, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · unfold dotBits
        have h2e_mod : (2 * e) % 2 = 0 := by omega
        have h2e_div : (2 * e) / 2 = e := by omega
        simp [h2e_mod, h2e_div, hdot]

/-- Pack `Fin m → Bool` into `Nat < 2 ^ m`. -/
def packBits : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => (if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
      2 * packBits m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem packBits_lt (m : Nat) (f : Fin m → Bool) : packBits m f < 2 ^ m := by
  induction m with
  | zero => simp [packBits]
  | succ m ih =>
    unfold packBits
    have h := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [Nat.pow_succ]
    cases f ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega

def unpackBit (a : Nat) (i : Nat) : Bool := (a / 2 ^ i) % 2 == 1

theorem unpackBit_packBits (m : Nat) (f : Fin m → Bool) (i : Fin m) :
    unpackBit (packBits m f) i.val = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i with
    | mk iv hlt =>
      cases iv with
      | zero =>
        unfold unpackBit packBits
        simp only [Nat.pow_zero, Nat.div_one]
        cases f ⟨0, hlt⟩ <;> simp
      | succ k =>
        have hk : k < m := Nat.lt_of_succ_lt_succ hlt
        unfold unpackBit packBits
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv : ((if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
            2 * packBits m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / 2 =
            packBits m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
          cases f ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
        rw [hdiv]
        exact ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨k, hk⟩

theorem dotBits_packBits (m : Nat) (f g : Fin m → Bool) :
    dotBits m (packBits m f) (packBits m g) =
    xorList (List.finRange m) (fun i => f i && g i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ, xorList_cons, xorList_map]
    unfold packBits dotBits
    have hf0 : ((if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
        2 * packBits m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % 2 =
        if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0 := by
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
    have hg0 : ((if g ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
        2 * packBits m (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % 2 =
        if g ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0 := by
      cases g ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
    have hfd : ((if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
        2 * packBits m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) / 2 =
        packBits m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
    have hgd : ((if g ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
        2 * packBits m (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) / 2 =
        packBits m (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      cases g ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
    rw [hf0, hg0, hfd, hgd, ih]
    have hsucc : (fun x : Fin m => f x.succ && g x.succ) =
        (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ && g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
    rw [hsucc]
    change xor ((if f 0 then 1 else 0) == 1 && (if g 0 then 1 else 0) == 1) _ = xor (f 0 && g 0) _
    cases f 0 <;> cases g 0 <;> rfl

theorem packBits_unpack (m a : Nat) (ha : a < 2 ^ m) :
    packBits m (fun i : Fin m => unpackBit a i.val) = a := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; rfl
  | succ m ih =>
    unfold packBits
    have hlt : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
    have h0 : unpackBit a 0 = (a % 2 == 1) := by unfold unpackBit; simp
    have hrec : (fun i : Fin m => unpackBit a (i.val + 1)) = (fun i : Fin m => unpackBit (a / 2) i.val) := by
      funext i; unfold unpackBit
      have hpow : 2 ^ (i.val + 1) = 2 * 2 ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
    simp only [h0, hrec, ih (a / 2) hlt]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- Sign character `(-1)^b` for double-sum orthogonality on `𝔽₂ᵐ`. -/
def signB (b : Bool) : Int := if b then -1 else 1

theorem signB_xor (a b : Bool) : signB (xor a b) = signB a * signB b := by
  cases a <;> cases b <;> rfl

theorem intSum_sign_dot (m : Nat) (g : Fin (2 ^ m)) :
    intSum (List.finRange (2 ^ m)) (fun f => signB (dotBits m f.val g.val)) =
    if g.val = 0 then ((2 ^ m : Nat) : Int) else 0 := by
  by_cases hg0 : g.val = 0
  · simp only [hg0, ite_true]
    have hc : ∀ f ∈ List.finRange (2 ^ m), signB (dotBits m f.val 0) = (if true then (1 : Int) else 0) := by
      intro f _; rw [dotBits_zero_right]; rfl
    rw [intSum_congr _ _ _ hc, intSum_ite_const, countP_all_true, List.length_finRange]; omega
  · simp only [hg0, ite_false]
    rcases dotBits_exists_unit g.isLt hg0 with ⟨e, he, hdot_e⟩
    let σ : Fin (2 ^ m) → Fin (2 ^ m) := fun f => ⟨f.val ^^^ e, Nat.xor_lt_two_pow f.isLt he⟩
    have hinv : ∀ f, σ (σ f) = f := fun f => by
      apply Fin.ext; simp [σ, Nat.xor_assoc, Nat.xor_self]
    have hperm := intSum_perm_eq σ hinv (fun f => signB (dotBits m f.val g.val))
    have hneg : intSum (List.finRange (2 ^ m)) (fun f => signB (dotBits m (σ f).val g.val)) =
        -intSum (List.finRange (2 ^ m)) (fun f => signB (dotBits m f.val g.val)) := by
      rw [← intSum_neg]
      apply intSum_congr; intro f _
      simp only [σ, dotBits_xor_left, hdot_e, signB_xor]
      cases dotBits m f.val g.val <;> rfl
    omega

/-- **DOUBLE-SUM ORTHOGONALITY THEOREM (`f2_subspace_perp_card`):**
    For ANY linear subspace `W ≤ 𝔽₂ᵐ`, `|W| · |W⊥| = 2ᵐ`! Zero Gaussian elimination! -/
theorem f2_subspace_perp_card (m : Nat) (W : Fin (2 ^ m) → Bool)
    (hW : IsSubgroup (f2Group m) W) :
    let Wp : Fin (2 ^ m) → Bool := fun f =>
      (List.finRange (2 ^ m)).all (fun g => !W g || !dotBits m f.val g.val)
    card W * card Wp = 2 ^ m := by
  intro Wp
  -- Evaluate S = ∑_{f : Fin (2^m)} ∑_{g : Fin (2^m)} (if W g then signB (dot f g) else 0) two ways!
  let F : Fin (2 ^ m) → Fin (2 ^ m) → Int := fun f g =>
    if W g then signB (dotBits m f.val g.val) else 0
  -- Way 1: sum over f first -> only g = 0 survives, giving 2^m!
  have hway1 : intSum (List.finRange (2 ^ m)) (fun g => intSum (List.finRange (2 ^ m)) (fun f => F f g)) =
      ((2 ^ m : Nat) : Int) := by
    have hinner : ∀ g ∈ List.finRange (2 ^ m),
        intSum (List.finRange (2 ^ m)) (fun f => F f g) =
        if g == (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) then ((2 ^ m : Nat) : Int) else 0 := by
      intro g _
      by_cases hgW : W g = true
      · have h1 : ∀ f ∈ List.finRange (2 ^ m), F f g = signB (dotBits m f.val g.val) := by
          intro f _; simp [F, hgW]
        rw [intSum_congr _ _ _ h1, intSum_sign_dot]
        by_cases hg0 : g.val = 0
        · have hge : g = ⟨0, Nat.two_pow_pos m⟩ := Fin.ext hg0
          simp [hge]
        · have hgne : g ≠ ⟨0, Nat.two_pow_pos m⟩ := fun h => hg0 (congrArg Fin.val h)
          simp [hg0, beq_false_of_ne hgne]
      · have hgf : W g = false := Bool.eq_false_iff.mpr hgW
        have h1 : ∀ f ∈ List.finRange (2 ^ m), F f g = 0 := by
          intro f _; simp [F, hgf]
        rw [intSum_congr _ _ _ h1, intSum_zero]
        have hne : g ≠ ⟨0, Nat.two_pow_pos m⟩ := by
          intro heq; subst heq
          have h0 : W ⟨0, Nat.two_pow_pos m⟩ = true := hW.1
          rw [hgf] at h0; cases h0
        simp [beq_false_of_ne hne]
    rw [intSum_congr _ _ _ hinner, intSum_ite_const]
    have hc1 : (List.finRange (2 ^ m)).countP (fun g => g == ⟨0, Nat.two_pow_pos m⟩) = 1 :=
      countP_beq_singleton (List.finRange (2 ^ m)) (List.nodup_finRange (2 ^ m))
        ⟨0, Nat.two_pow_pos m⟩ (List.mem_finRange _)
    rw [hc1]; omega
  -- Way 2: sum over g first -> gives card W if f ∈ Wp, else 0!
  have hway2 : intSum (List.finRange (2 ^ m)) (fun f => intSum (List.finRange (2 ^ m)) (fun g => F f g)) =
      ((card Wp * card W : Nat) : Int) := by
    have hinner : ∀ f ∈ List.finRange (2 ^ m),
        intSum (List.finRange (2 ^ m)) (fun g => F f g) =
        if Wp f then ((card W : Nat) : Int) else 0 := by
      intro f _
      by_cases hfp : Wp f = true
      · simp only [hfp, ite_true]
        have h1 : ∀ g ∈ List.finRange (2 ^ m), F f g = if W g then (1 : Int) else 0 := by
          intro g hg
          cases hwg : W g
          · simp [F, hwg]
          · have hall := List.all_eq_true.mp hfp g hg
            rw [hwg] at hall; simp at hall
            simp [F, hwg, hall, signB]
        rw [intSum_congr _ _ _ h1, intSum_ite_const]
        unfold card; omega
      · simp only [hfp]
        have hfpf : Wp f = false := Bool.eq_false_iff.mpr hfp
        have hex : ∃ g₀ : Fin (2 ^ m), W g₀ = true ∧ dotBits m f.val g₀.val = true := by
          apply Classical.byContradiction
          intro hno
          have htr : Wp f = true := by
            rw [List.all_eq_true]; intro g _
            cases hwg : W g
            · rfl
            · cases hd : dotBits m f.val g.val
              · rfl
              · exfalso; exact hno ⟨g, hwg, hd⟩
          rw [htr] at hfpf; cases hfpf
        rcases hex with ⟨g₀, hg₀W, hg₀dot⟩
        let σ : Fin (2 ^ m) → Fin (2 ^ m) := fun g => (f2Group m).add g g₀
        have hinv : ∀ g, σ (σ g) = g := fun g => by
          apply Fin.ext; simp only [σ, f2Group, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hperm := intSum_perm_eq σ hinv (fun g => F f g)
        have hneg : intSum (List.finRange (2 ^ m)) (fun g => F f (σ g)) =
            -intSum (List.finRange (2 ^ m)) (fun g => F f g) := by
          rw [← intSum_neg]
          apply intSum_congr; intro g _
          have hWσ : W (σ g) = W g := by
            cases hwg : W g
            · cases hwg' : W (σ g)
              · rfl
              · exfalso
                have hadd : W (σ (σ g)) = true := hW.2.1 (σ g) g₀ hwg' hg₀W
                rw [hinv g, hwg] at hadd; cases hadd
            · exact hW.2.1 g g₀ hwg hg₀W
          simp only [F, hWσ]
          cases W g
          · simp
          · have hdotσ : dotBits m f.val (σ g).val = xor (dotBits m f.val g.val) true := by
              change dotBits m f.val (g.val ^^^ g₀.val) = xor (dotBits m f.val g.val) true
              rw [dotBits_xor_right, hg₀dot]
            simp only [ite_true, hdotσ, signB_xor]
            cases dotBits m f.val g.val <;> rfl
        rw [hperm] at hneg
        simp only [Bool.false_eq_true, ite_false]; omega
    rw [intSum_congr _ _ _ hinner, intSum_ite_const]
    unfold card; rw [Int.natCast_mul]
  have hswap := intSum_swap (List.finRange (2 ^ m)) (List.finRange (2 ^ m)) F
  rw [hway2, hway1] at hswap
  have heq : card Wp * card W = 2 ^ m := Int.ofNat.inj hswap
  rw [Nat.mul_comm]; exact heq

/-- **KERNEL CARDINALITY LOWER BOUND (`f2_ker_card_ge`):**
    If `C : Fin D → Fin (2^m)` is a list of `D` linear functionals on `𝔽₂ᵐ` and
    `W = {w | ∀ r, dotBits m (C r) w = false}`, then `2^D * card W ≥ 2^m`! -/
theorem f2_ker_card_ge (m D : Nat) (C : Fin D → Fin (2 ^ m)) :
    let W : Fin (2 ^ m) → Bool := fun w =>
      (List.finRange D).all (fun r => !dotBits m (C r).val w.val)
    2 ^ m ≤ 2 ^ D * card W := by
  intro W
  let Φ : Fin (2 ^ m) → Fin (2 ^ D) := fun w =>
    ⟨packBits D (fun r => dotBits m (C r).val w.val), packBits_lt D _⟩
  -- Every fiber Φ⁻¹(y) has size ≤ card W (since if w₀ ∈ Φ⁻¹(y), w ↦ w ⊕ w₀ injects Φ⁻¹(y) into W!)
  have hfiber : ∀ y : Fin (2 ^ D),
      (List.finRange (2 ^ m)).countP (fun w => decide (Φ w = y)) ≤ card W := by
    intro y
    by_cases hex : ∃ w₀ : Fin (2 ^ m), Φ w₀ = y
    · rcases hex with ⟨w₀, hw₀⟩
      have htr := card_translate (f2Group m) W w₀
      rw [← htr]
      apply card_mono
      intro w hw
      have hΦw : Φ w = y := of_decide_eq_true hw
      unfold translate
      rw [List.all_eq_true]; intro r _
      have h1 : unpackBit (Φ w).val r.val = unpackBit (Φ w₀).val r.val := by rw [hΦw, hw₀]
      simp only [Φ, unpackBit_packBits] at h1
      have hsub : ((f2Group m).sub w w₀).val = w.val ^^^ w₀.val := rfl
      rw [hsub, dotBits_xor_right, h1]
      cases dotBits m (C r).val w₀.val <;> rfl
    · have h0 : (List.finRange (2 ^ m)).countP (fun w => decide (Φ w = y)) = 0 := by
        rw [List.countP_eq_zero]; intro w _ hw
        exact hex ⟨w, of_decide_eq_true hw⟩
      omega
  -- Sum over all y : Fin (2 ^ D) using countP_partition_sum from P01!
  have hpart := countP_partition_sum (List.finRange (2 ^ m)) (List.finRange (2 ^ D))
    (List.nodup_finRange (2 ^ D)) Φ (fun _ => true) (fun _ _ _ => List.mem_finRange _)
  have hlhs : (List.finRange (2 ^ m)).countP (fun _ => true) = 2 ^ m := by
    rw [countP_all_true, List.length_finRange]
  rw [hlhs] at hpart
  have hle : ((List.finRange (2 ^ D)).map (fun y =>
      (List.finRange (2 ^ m)).countP (fun w => true && decide (Φ w = y)))).sum ≤
      ((List.finRange (2 ^ D)).map (fun _ => card W)).sum := by
    have hsum_le : ∀ {α : Type} (L : List α) (f g : α → Nat),
        (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro α L f g hfg
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hfg a (List.mem_cons_self ..)
        have := ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))
        omega
    apply hsum_le; intro y _
    simpa using hfiber y
  have hconst : ((List.finRange (2 ^ D)).map (fun _ => card W)).sum = 2 ^ D * card W := by
    have haux : ∀ (L : List (Fin (2 ^ D))), (L.map (fun _ => card W)).sum = L.length * card W := by
      intro L; induction L with
      | nil => simp
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
    rw [haux, List.length_finRange]
  rw [hconst] at hle; omega

/-- **KARAM LEMMA 2.1 (`exists_non_orthogonal_in_ker`):**
    Over `𝔽₂ᵐ`, if `W` is defined by `D` linear constraints and `m ≥ 2 * D + 1`, then `W` CANNOT
    be self-orthogonal: `∃ μ, ν ∈ W` with `⟨μ, ν⟩ = 1`! -/
theorem exists_non_orthogonal_in_ker (m D : Nat) (C : Fin D → Fin (2 ^ m))
    (hm : 2 * D + 1 ≤ m) :
    ∃ μ ν : Fin (2 ^ m),
      (∀ r : Fin D, dotBits m (C r).val μ.val = false) ∧
      (∀ r : Fin D, dotBits m (C r).val ν.val = false) ∧
      dotBits m μ.val ν.val = true := by
  let W : Fin (2 ^ m) → Bool := fun w =>
    (List.finRange D).all (fun r => !dotBits m (C r).val w.val)
  have hW : IsSubgroup (f2Group m) W := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.all_eq_true]; intro r _
      simp [f2Group, dotBits_zero_right]
    · intro a b ha hb
      rw [List.all_eq_true] at ha hb ⊢
      intro r hr
      have ha' := ha r hr; have hb' := hb r hr
      simp at ha' hb' ⊢
      simp [f2Group, dotBits_xor_right, ha', hb']
    · intro a ha; exact ha
  let Wp : Fin (2 ^ m) → Bool := fun f =>
    (List.finRange (2 ^ m)).all (fun g => !W g || !dotBits m f.val g.val)
  have horth : card W * card Wp = 2 ^ m := f2_subspace_perp_card m W hW
  have hker : 2 ^ m ≤ 2 ^ D * card W := f2_ker_card_ge m D C
  apply Classical.byContradiction
  intro hno
  have hW_sub_Wp : subSet W Wp := by
    intro μ hμ
    rw [List.all_eq_true]; intro ν _
    cases hν : W ν
    · rfl
    · cases hdot : dotBits m μ.val ν.val
      · rfl
      · exfalso
        apply hno
        refine ⟨μ, ν, ?_, ?_, hdot⟩
        · intro r; have := List.all_eq_true.mp hμ r (List.mem_finRange r); simpa using this
        · intro r; have := List.all_eq_true.mp hν r (List.mem_finRange r); simpa using this
  have hle : card W ≤ card Wp := card_mono hW_sub_Wp
  have hsq : card W * card W ≤ 2 ^ m := by
    calc card W * card W ≤ card W * card Wp := Nat.mul_le_mul_left (card W) hle
      _ = 2 ^ m := horth
  have hpow : 2 ^ (2 * m) ≤ 2 ^ (2 * D + m) := by
    calc 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ (2 ^ D * card W) * (2 ^ D * card W) := Nat.mul_le_mul hker hker
      _ = (2 ^ D * 2 ^ D) * (card W * card W) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (card W), Nat.mul_comm (card W) (2 ^ D),
              Nat.mul_assoc (2 ^ D), ← Nat.mul_assoc]
      _ ≤ (2 ^ D * 2 ^ D) * 2 ^ m := Nat.mul_le_mul_left _ hsq
      _ = 2 ^ (2 * D + m) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hlt : 2 * m ≤ 2 * D + m := by
    apply Classical.byContradiction; intro hgt
    have h1 : 2 ^ (2 * D + m) < 2 ^ (2 * m) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  omega

/-! ### Section 3: `𝔽₂` Factorization Rank, Schur-Product Rank, & Pigeonhole Identity Rank -/

/-- `M : Fin r → Fin c → Bool` has `𝔽₂`-rank at most `k` if it factors through `Fin k`. -/
def HasF2RankLe {r c : Nat} (M : Fin r → Fin c → Bool) (k : Nat) : Prop :=
  ∃ (U : Fin k → Fin r → Bool) (V : Fin k → Fin c → Bool),
    ∀ i j, M i j = xorList (List.finRange k) (fun t => U t i && V t j)

/-- **SCHUR / HADAMARD PRODUCT RANK BOUND (`f2_schur_rank_le`):**
    `rank(M ⊙ N) ≤ rank(M) · rank(N)` over `𝔽₂`! -/
theorem f2_schur_rank_le {r c k₁ k₂ : Nat} {M N : Fin r → Fin c → Bool}
    (hM : HasF2RankLe M k₁) (hN : HasF2RankLe N k₂) :
    HasF2RankLe (fun i j => M i j && N i j) (k₁ * k₂) := by
  rcases hM with ⟨U₁, V₁, hUV₁⟩
  rcases hN with ⟨U₂, V₂, hUV₂⟩
  by_cases hk₂ : 0 < k₂
  · refine ⟨fun idx i => U₁ ⟨idx.val / k₂, Nat.div_lt_of_lt_mul (Nat.mul_comm k₁ k₂ ▸ idx.isLt)⟩ i &&
              U₂ ⟨idx.val % k₂, Nat.mod_lt _ hk₂⟩ i,
            fun idx j => V₁ ⟨idx.val / k₂, Nat.div_lt_of_lt_mul (Nat.mul_comm k₁ k₂ ▸ idx.isLt)⟩ j &&
              V₂ ⟨idx.val % k₂, Nat.mod_lt _ hk₂⟩ j, ?_⟩
    intro i j
    dsimp only
    rw [hUV₁ i j, hUV₂ i j]
    rw [← xorList_and_right (List.finRange k₁) (fun t₁ => U₁ t₁ i && V₁ t₁ j)]
    have h1 : xorList (List.finRange k₁) (fun t₁ => (U₁ t₁ i && V₁ t₁ j) &&
        xorList (List.finRange k₂) (fun t₂ => U₂ t₂ i && V₂ t₂ j)) =
        xorList (List.finRange k₁) (fun t₁ => xorList (List.finRange k₂) (fun t₂ =>
          (U₁ t₁ i && U₂ t₂ i) && (V₁ t₁ j && V₂ t₂ j))) := by
      apply xorList_congr; intro t₁ _
      rw [← xorList_and_left]
      apply xorList_congr; intro t₂ _
      cases U₁ t₁ i <;> cases V₁ t₁ j <;> cases U₂ t₂ i <;> cases V₂ t₂ j <;> rfl
    rw [h1, xorList_product_fin]
    simp only [hk₂, dite_true]
  · have hk₂0 : k₂ = 0 := by omega
    subst hk₂0
    refine ⟨fun _ _ => false, fun _ _ => false, ?_⟩
    intro i j
    dsimp only
    rw [hUV₂ i j]; simp [xorList_nil, xorList_false]

/-- **PIGEONHOLE IDENTITY MATRIX RANK LOWER BOUND (`f2_diag_rank_ge`):**
    If `M` contains an `m × m` identity submatrix and `HasF2RankLe M k`, then `m ≤ k`!
    Proof: `Φ(w)(t) = ⊕_a w(a) ∧ U(t, row(a))` injects `Fin (2^m)` into `Fin (2^k)`! -/
theorem f2_diag_rank_ge {r c m k : Nat} {M : Fin r → Fin c → Bool}
    (row : Fin m → Fin r) (col : Fin m → Fin c)
    (hdiag : ∀ a b : Fin m, M (row a) (col b) = (a == b))
    (hrank : HasF2RankLe M k) : m ≤ k := by
  rcases hrank with ⟨U, V, hUV⟩
  let Φ : Fin (2 ^ m) → Fin (2 ^ k) := fun w =>
    ⟨packBits k (fun t => xorList (List.finRange m) (fun a => unpackBit w.val a.val && U t (row a))),
     packBits_lt k _⟩
  have hinj : ∀ w₁ w₂ : Fin (2 ^ m), Φ w₁ = Φ w₂ → w₁ = w₂ := by
    intro w₁ w₂ heq
    have hbit : ∀ b : Fin m, unpackBit w₁.val b.val = unpackBit w₂.val b.val := by
      intro b
      have hrec : ∀ w : Fin (2 ^ m),
          unpackBit w.val b.val =
          xorList (List.finRange k) (fun t => unpackBit (Φ w).val t.val && V t (col b)) := by
        intro w
        have h1 : xorList (List.finRange k) (fun t => unpackBit (Φ w).val t.val && V t (col b)) =
            xorList (List.finRange m) (fun a => unpackBit w.val a.val && M (row a) (col b)) := by
          have hstep : ∀ t ∈ List.finRange k,
              (unpackBit (Φ w).val t.val && V t (col b)) =
              xorList (List.finRange m) (fun a => (unpackBit w.val a.val && U t (row a)) && V t (col b)) := by
            intro t _
            have hu : unpackBit (Φ w).val t.val = xorList (List.finRange m) (fun a => unpackBit w.val a.val && U t (row a)) :=
              unpackBit_packBits k _ t
            rw [hu, xorList_and_right]
          rw [xorList_congr _ _ _ hstep, xorList_swap]
          apply xorList_congr; intro a _
          rw [hUV (row a) (col b), ← xorList_and_left]
          apply xorList_congr; intro t _
          cases unpackBit w.val a.val <;> cases U t (row a) <;> cases V t (col b) <;> rfl
        rw [h1]
        have h2 : xorList (List.finRange m) (fun a => unpackBit w.val a.val && M (row a) (col b)) =
            xorList (List.finRange m) (fun a => decide (a = b) && unpackBit w.val a.val) := by
          apply xorList_congr; intro a _
          rw [hdiag a b]
          by_cases hab : a = b <;> simp [hab]
        rw [h2, xorList_delta (List.finRange m) (List.nodup_finRange m) b (List.mem_finRange b)]
      rw [hrec w₁, heq, ← hrec w₂]
    apply Fin.ext
    rw [← packBits_unpack m w₁.val w₁.isLt, ← packBits_unpack m w₂.val w₂.isLt]
    congr 1; funext b; exact hbit b
  have hle : 2 ^ m ≤ 2 ^ k := by
    have hnd : ((List.finRange (2 ^ m)).map Φ).Nodup :=
      nodup_map_of_inj (List.nodup_finRange (2 ^ m)) hinj
    have hsub : ∀ z ∈ (List.finRange (2 ^ m)).map Φ, z ∈ List.finRange (2 ^ k) :=
      fun z _ => List.mem_finRange z
    have hl := nodup_subset_length_le _ _ hnd hsub
    simp only [List.length_map, List.length_finRange] at hl
    exact hl
  apply Classical.byContradiction; intro hgt
  have hlt : 2 ^ k < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-! ### Section 4: Multilinear Polynomials on `𝔽₂ⁿ`, Möbius Inversion, & Degree-Drop Lemma -/

def bitSub : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, s, x => (!(s % 2 == 1) || (x % 2 == 1)) && bitSub n (s / 2) (x / 2)

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => (a % 2) + popcount n (a / 2)

def bitOr : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * bitOr n (a / 2) (b / 2)

def bitDiff : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if a % 2 == 1 && !(b % 2 == 1) then 1 else 0) + 2 * bitDiff n (a / 2) (b / 2)

theorem bitOr_lt (n a b : Nat) : bitOr n a b < 2 ^ n := by
  induction n generalizing a b with
  | zero => simp [bitOr]
  | succ n ih =>
    unfold bitOr; rw [Nat.pow_succ]
    have := ih (a / 2) (b / 2)
    cases (a % 2 == 1 || b % 2 == 1) <;> simp <;> omega

theorem bitDiff_lt (n a b : Nat) : bitDiff n a b < 2 ^ n := by
  induction n generalizing a b with
  | zero => simp [bitDiff]
  | succ n ih =>
    unfold bitDiff; rw [Nat.pow_succ]
    have := ih (a / 2) (b / 2)
    cases (a % 2 == 1 && !(b % 2 == 1)) <;> simp <;> omega

theorem bitSub_and_eq_bitOr (n s t x : Nat) :
    (bitSub n s x && bitSub n t x) = bitSub n (bitOr n s t) x := by
  induction n generalizing s t x with
  | zero => rfl
  | succ n ih =>
    unfold bitSub bitOr
    have hm : ((if s % 2 == 1 || t % 2 == 1 then 1 else 0) + 2 * bitOr n (s / 2) (t / 2)) % 2 =
        if s % 2 == 1 || t % 2 == 1 then 1 else 0 := by
      cases (s % 2 == 1 || t % 2 == 1) <;> simp <;> omega
    have hd : ((if s % 2 == 1 || t % 2 == 1 then 1 else 0) + 2 * bitOr n (s / 2) (t / 2)) / 2 =
        bitOr n (s / 2) (t / 2) := by
      cases (s % 2 == 1 || t % 2 == 1) <;> simp <;> omega
    rw [hm, hd, ← ih (s / 2) (t / 2) (x / 2)]
    cases (s % 2 == 1) <;> cases (t % 2 == 1) <;> cases (x % 2 == 1) <;>
      cases bitSub n (s / 2) (x / 2) <;> cases bitSub n (t / 2) (x / 2) <;> rfl

theorem bitSub_trans (n a b c : Nat) (h1 : bitSub n a b = true) (h2 : bitSub n b c = true) :
    bitSub n a c = true := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    unfold bitSub at h1 h2 ⊢
    rw [Bool.and_eq_true] at h1 h2 ⊢
    refine ⟨?_, ih (a / 2) (b / 2) (c / 2) h1.2 h2.2⟩
    cases ha : (a % 2 == 1) <;> cases hb : (b % 2 == 1) <;> cases hc : (c % 2 == 1) <;> simp_all

theorem popcount_le_of_bitSub (n a b : Nat) (h : bitSub n a b = true) :
    popcount n a ≤ popcount n b := by
  induction n generalizing a b with
  | zero => simp [popcount]
  | succ n ih =>
    unfold bitSub at h; rw [Bool.and_eq_true] at h
    unfold popcount
    have hrec := ih (a / 2) (b / 2) h.2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h ⊢ <;> omega

theorem popcount_bitOr_le (n a b : Nat) :
    popcount n (bitOr n a b) ≤ popcount n a + popcount n b := by
  induction n generalizing a b with
  | zero => simp [popcount]
  | succ n ih =>
    unfold popcount bitOr
    have hm : ((if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * bitOr n (a / 2) (b / 2)) % 2 =
        if a % 2 == 1 || b % 2 == 1 then 1 else 0 := by
      cases (a % 2 == 1 || b % 2 == 1) <;> simp <;> omega
    have hd : ((if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * bitOr n (a / 2) (b / 2)) / 2 =
        bitOr n (a / 2) (b / 2) := by
      cases (a % 2 == 1 || b % 2 == 1) <;> simp <;> omega
    rw [hm, hd]
    have hrec := ih (a / 2) (b / 2)
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] <;> omega

theorem popcount_bitDiff_add (n r t : Nat) (hrt : bitSub n r t = true) :
    popcount n (bitDiff n t r) + popcount n r = popcount n t := by
  induction n generalizing r t with
  | zero => simp [popcount]
  | succ n ih =>
    unfold bitSub at hrt; rw [Bool.and_eq_true] at hrt
    unfold popcount bitDiff
    have hm : ((if t % 2 == 1 && !(r % 2 == 1) then 1 else 0) + 2 * bitDiff n (t / 2) (r / 2)) % 2 =
        if t % 2 == 1 && !(r % 2 == 1) then 1 else 0 := by
      cases (t % 2 == 1 && !(r % 2 == 1)) <;> simp <;> omega
    have hd : ((if t % 2 == 1 && !(r % 2 == 1) then 1 else 0) + 2 * bitDiff n (t / 2) (r / 2)) / 2 =
        bitDiff n (t / 2) (r / 2) := by
      cases (t % 2 == 1 && !(r % 2 == 1)) <;> simp <;> omega
    rw [hm, hd]
    have hrec := ih (r / 2) (t / 2) hrt.2
    have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
    have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hr with hr | hr <;> rcases ht with ht | ht <;> simp [hr, ht] at hrt ⊢ <;> omega

theorem popcount_allOnes (n : Nat) : popcount n (2 ^ n - 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold popcount
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [Nat.pow_succ]; omega
    rw [hpow]
    have hm : (2 * (2 ^ n - 1) + 1) % 2 = 1 := by omega
    have hd : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
    rw [hm, hd, ih]; omega

private theorem bitSub_succ (n s x : Nat) :
    bitSub (n + 1) s x = ((!s % 2 == 1 || x % 2 == 1) && bitSub n (s / 2) (x / 2)) := rfl

private theorem bitDiff_succ (n t r : Nat) :
    bitDiff (n + 1) t r =
      (if t % 2 == 1 && !(r % 2 == 1) then 1 else 0) + 2 * bitDiff n (t / 2) (r / 2) := rfl

theorem xorList_monomial_sum (n s : Nat) (hs : s < 2 ^ n) :
    xorList (List.range (2 ^ n)) (fun x => bitSub n s x) = decide (s = 2 ^ n - 1) := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0; rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, xorList_range_two_mul]
    have hslt : s / 2 < 2 ^ n := by rw [Nat.pow_succ] at hs; omega
    have hsmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hsmod with h0 | h1
    · have heven : ∀ y, bitSub (n + 1) s (2 * y) = bitSub n (s / 2) y := by
        intro y; rw [bitSub_succ]
        have hm : (2 * y) % 2 = 0 := by omega
        have hd : (2 * y) / 2 = y := by omega
        rw [h0, hm, hd]; rfl
      have hodd : ∀ y, bitSub (n + 1) s (2 * y + 1) = bitSub n (s / 2) y := by
        intro y; rw [bitSub_succ]
        have hm : (2 * y + 1) % 2 = 1 := by omega
        have hd : (2 * y + 1) / 2 = y := by omega
        rw [h0, hm, hd]; rfl
      rw [xorList_congr _ _ _ (fun y _ => heven y), xorList_congr _ _ _ (fun y _ => hodd y)]
      rw [Bool.xor_self]
      have hne : s ≠ 2 * 2 ^ n - 1 := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      simp [hne]
    · have heven : ∀ y, bitSub (n + 1) s (2 * y) = false := by
        intro y; rw [bitSub_succ]
        have hm : (2 * y) % 2 = 0 := by omega
        rw [h1, hm]; rfl
      have hodd : ∀ y, bitSub (n + 1) s (2 * y + 1) = bitSub n (s / 2) y := by
        intro y; rw [bitSub_succ]
        have hm : (2 * y + 1) % 2 = 1 := by omega
        have hd : (2 * y + 1) / 2 = y := by omega
        rw [h1, hm, hd]; rfl
      rw [xorList_congr _ _ _ (fun y _ => heven y), xorList_false, Bool.false_xor]
      rw [xorList_congr _ _ _ (fun y _ => hodd y), ih (s / 2) hslt]
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      by_cases heq : s / 2 = 2 ^ n - 1
      · have hsfull : s = 2 * 2 ^ n - 1 := by omega
        rw [decide_eq_true heq, decide_eq_true hsfull]
      · have hsne : s ≠ 2 * 2 ^ n - 1 := by omega
        rw [decide_eq_false heq, decide_eq_false hsne]

theorem xorList_mobius_interval (n y x : Nat) (hy : y < 2 ^ n) (hx : x < 2 ^ n) :
    xorList (List.range (2 ^ n)) (fun s => bitSub n y s && bitSub n s x) = decide (y = x) := by
  induction n generalizing y x with
  | zero =>
    have hy0 : y = 0 := by simp at hy; omega
    have hx0 : x = 0 := by simp at hx; omega
    subst hy0; subst hx0; rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, xorList_range_two_mul]
    have hylt : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at hy; omega
    have hxlt : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hym with hy0 | hy1 <;> rcases hxm with hx0 | hx1
    · have hev : ∀ s, (bitSub (n + 1) y (2 * s) && bitSub (n + 1) (2 * s) x) =
          (bitSub n (y / 2) s && bitSub n s (x / 2)) := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s) % 2 = 0 := by omega
        have hd : (2 * s) / 2 = s := by omega
        rw [hy0, hx0, hm, hd]; rfl
      have hod : ∀ s, (bitSub (n + 1) y (2 * s + 1) && bitSub (n + 1) (2 * s + 1) x) = false := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s + 1) % 2 = 1 := by omega
        rw [hy0, hx0, hm]; simp
      rw [xorList_congr _ _ _ (fun s _ => hev s), xorList_congr _ _ _ (fun s _ => hod s)]
      rw [xorList_false, Bool.xor_false, ih _ _ hylt hxlt]
      by_cases hd : y / 2 = x / 2
      · have hxy : y = x := by omega
        rw [decide_eq_true hd, decide_eq_true hxy]
      · have hxy : y ≠ x := by omega
        rw [decide_eq_false hd, decide_eq_false hxy]
    · have hev : ∀ s, (bitSub (n + 1) y (2 * s) && bitSub (n + 1) (2 * s) x) =
          (bitSub n (y / 2) s && bitSub n s (x / 2)) := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s) % 2 = 0 := by omega
        have hd : (2 * s) / 2 = s := by omega
        rw [hy0, hx1, hm, hd]; rfl
      have hod : ∀ s, (bitSub (n + 1) y (2 * s + 1) && bitSub (n + 1) (2 * s + 1) x) =
          (bitSub n (y / 2) s && bitSub n s (x / 2)) := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s + 1) % 2 = 1 := by omega
        have hd : (2 * s + 1) / 2 = s := by omega
        rw [hy0, hx1, hm, hd]; rfl
      rw [xorList_congr _ _ _ (fun s _ => hev s), xorList_congr _ _ _ (fun s _ => hod s)]
      rw [Bool.xor_self]
      have hne : y ≠ x := by omega
      simp [hne]
    · have hev : ∀ s, (bitSub (n + 1) y (2 * s) && bitSub (n + 1) (2 * s) x) = false := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s) % 2 = 0 := by omega
        rw [hy1, hx0, hm]; simp
      have hod : ∀ s, (bitSub (n + 1) y (2 * s + 1) && bitSub (n + 1) (2 * s + 1) x) = false := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s + 1) % 2 = 1 := by omega
        rw [hy1, hx0, hm]; simp
      rw [xorList_congr _ _ _ (fun s _ => hev s), xorList_congr _ _ _ (fun s _ => hod s)]
      rw [xorList_false]
      have hne : y ≠ x := by omega
      simp [hne]
    · have hev : ∀ s, (bitSub (n + 1) y (2 * s) && bitSub (n + 1) (2 * s) x) = false := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s) % 2 = 0 := by omega
        rw [hy1, hx1, hm]; simp
      have hod : ∀ s, (bitSub (n + 1) y (2 * s + 1) && bitSub (n + 1) (2 * s + 1) x) =
          (bitSub n (y / 2) s && bitSub n s (x / 2)) := by
        intro s; rw [bitSub_succ, bitSub_succ]
        have hm : (2 * s + 1) % 2 = 1 := by omega
        have hd : (2 * s + 1) / 2 = s := by omega
        rw [hy1, hx1, hm, hd]; rfl
      rw [xorList_congr _ _ _ (fun s _ => hev s), xorList_congr _ _ _ (fun s _ => hod s)]
      rw [xorList_false, Bool.false_xor, ih _ _ hylt hxlt]
      by_cases hd : y / 2 = x / 2
      · have hxy : y = x := by omega
        rw [decide_eq_true hd, decide_eq_true hxy]
      · have hxy : y ≠ x := by omega
        rw [decide_eq_false hd, decide_eq_false hxy]

/-- Exact multilinear monomial expansion of `m_T(v ⊕ s)`! -/
theorem bitSub_xor_expand (n t v s : Nat) :
    bitSub n t (v ^^^ s) =
    xorList (List.range (2 ^ n)) (fun r => bitSub n r t && bitSub n (bitDiff n t r) v && bitSub n r s) := by
  induction n generalizing t v s with
  | zero => rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, xorList_range_two_mul, bitSub_succ, xor_div2, ih (t / 2) (v / 2) (s / 2)]
    have hmod := xor_mod2 v s
    have htm : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have hvm : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have hsm : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases htm with ht0 | ht1
    · have hev : ∀ r, (bitSub (n + 1) (2 * r) t && bitSub (n + 1) (bitDiff (n + 1) t (2 * r)) v &&
          bitSub (n + 1) (2 * r) s) =
          (bitSub n r (t / 2) && bitSub n (bitDiff n (t / 2) r) (v / 2) && bitSub n r (s / 2)) := by
        intro r; rw [bitSub_succ, bitDiff_succ, bitSub_succ, bitSub_succ]
        have hm : (2 * r) % 2 = 0 := by omega
        have hd : (2 * r) / 2 = r := by omega
        rw [ht0, hm, hd]
        have hdm : (0 + 2 * bitDiff n (t / 2) r) % 2 = 0 := by omega
        have hdd : (0 + 2 * bitDiff n (t / 2) r) / 2 = bitDiff n (t / 2) r := by omega
        have hif : (if (0 == 1 && !(0 == 1)) = true then 1 else 0) = 0 := rfl
        rw [hif, hdm, hdd]; rfl
      have hod : ∀ r, (bitSub (n + 1) (2 * r + 1) t && bitSub (n + 1) (bitDiff (n + 1) t (2 * r + 1)) v &&
          bitSub (n + 1) (2 * r + 1) s) = false := by
        intro r; rw [bitSub_succ]
        have hm : (2 * r + 1) % 2 = 1 := by omega
        rw [ht0, hm]; simp
      rw [xorList_congr _ _ _ (fun r _ => hev r), xorList_congr _ _ _ (fun r _ => hod r)]
      rw [xorList_false, Bool.xor_false, ht0]; rfl
    · have hev : ∀ r, (bitSub (n + 1) (2 * r) t && bitSub (n + 1) (bitDiff (n + 1) t (2 * r)) v &&
          bitSub (n + 1) (2 * r) s) =
          ((v % 2 == 1) && (bitSub n r (t / 2) && bitSub n (bitDiff n (t / 2) r) (v / 2) && bitSub n r (s / 2))) := by
        intro r; rw [bitSub_succ, bitDiff_succ, bitSub_succ, bitSub_succ]
        have hm : (2 * r) % 2 = 0 := by omega
        have hd : (2 * r) / 2 = r := by omega
        rw [ht1, hm, hd]
        have hif : (if (1 == 1 && !(0 == 1)) = true then 1 else 0) = 1 := rfl
        have hdm : (1 + 2 * bitDiff n (t / 2) r) % 2 = 1 := by omega
        have hdd : (1 + 2 * bitDiff n (t / 2) r) / 2 = bitDiff n (t / 2) r := by omega
        rw [hif, hdm, hdd]
        cases (v % 2 == 1) <;>
        cases bitSub n r (t / 2) <;>
        cases bitSub n (bitDiff n (t / 2) r) (v / 2) <;>
        cases bitSub n r (s / 2) <;> rfl
      have hod : ∀ r, (bitSub (n + 1) (2 * r + 1) t && bitSub (n + 1) (bitDiff (n + 1) t (2 * r + 1)) v &&
          bitSub (n + 1) (2 * r + 1) s) =
          ((s % 2 == 1) && (bitSub n r (t / 2) && bitSub n (bitDiff n (t / 2) r) (v / 2) && bitSub n r (s / 2))) := by
        intro r; rw [bitSub_succ, bitDiff_succ, bitSub_succ, bitSub_succ]
        have hm : (2 * r + 1) % 2 = 1 := by omega
        have hd : (2 * r + 1) / 2 = r := by omega
        rw [ht1, hm, hd]
        have hif : (if (1 == 1 && !(1 == 1)) = true then 1 else 0) = 0 := rfl
        have hdm : (0 + 2 * bitDiff n (t / 2) r) % 2 = 0 := by omega
        have hdd : (0 + 2 * bitDiff n (t / 2) r) / 2 = bitDiff n (t / 2) r := by omega
        rw [hif, hdm, hdd]
        cases (s % 2 == 1) <;>
        cases bitSub n r (t / 2) <;>
        cases bitSub n (bitDiff n (t / 2) r) (v / 2) <;>
        cases bitSub n r (s / 2) <;> rfl
      rw [xorList_congr _ _ _ (fun r _ => hev r), xorList_congr _ _ _ (fun r _ => hod r)]
      rw [xorList_and_left, xorList_and_left]
      rcases hvm with hv0 | hv1 <;> rcases hsm with hs0 | hs1
      · simp [ht1, hmod, hv0, hs0]
      · simp [ht1, hmod, hv0, hs1]
      · simp [ht1, hmod, hv1, hs0]
      · simp [ht1, hmod, hv1, hs1]

/-- Möbius coefficient `f̂(S) = ⊕_{x} f(x) ∧ (x ⊆ S)` of `f : Fin (2^n) → Bool`. -/
def mobiusCoeff {n : Nat} (f : Fin (2 ^ n) → Bool) (s : Fin (2 ^ n)) : Bool :=
  xorList (List.finRange (2 ^ n)) (fun x => f x && bitSub n x.val s.val)

theorem mobius_inversion {n : Nat} (f : Fin (2 ^ n) → Bool) (x : Fin (2 ^ n)) :
    xorList (List.finRange (2 ^ n)) (fun s => mobiusCoeff f s && bitSub n s.val x.val) = f x := by
  have h1 : xorList (List.finRange (2 ^ n)) (fun s => mobiusCoeff f s && bitSub n s.val x.val) =
      xorList (List.finRange (2 ^ n)) (fun y => f y &&
        xorList (List.finRange (2 ^ n)) (fun s => bitSub n y.val s.val && bitSub n s.val x.val)) := by
    have hstep : ∀ s ∈ List.finRange (2 ^ n),
        (mobiusCoeff f s && bitSub n s.val x.val) =
        xorList (List.finRange (2 ^ n)) (fun y => (f y && bitSub n y.val s.val) && bitSub n s.val x.val) := by
      intro s _; unfold mobiusCoeff; rw [xorList_and_right]
    rw [xorList_congr _ _ _ hstep, xorList_swap]
    apply xorList_congr; intro y _
    rw [← xorList_and_left]
    apply xorList_congr; intro s _
    cases f y <;> cases bitSub n y.val s.val <;> cases bitSub n s.val x.val <;> rfl
  rw [h1]
  have h2 : ∀ y ∈ List.finRange (2 ^ n),
      (f y && xorList (List.finRange (2 ^ n)) (fun s => bitSub n y.val s.val && bitSub n s.val x.val)) =
      (decide (y = x) && f y) := by
    intro y _
    rw [xorList_finRange_eq_range (2 ^ n) (fun s => bitSub n y.val s && bitSub n s x.val)]
    rw [xorList_mobius_interval n y.val x.val y.isLt x.isLt]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : y.val ≠ x.val := fun h => hyx (Fin.ext h)
      simp [hyx, hne]
  rw [xorList_congr _ _ _ h2]
  exact xorList_delta (List.finRange (2 ^ n)) (List.nodup_finRange (2 ^ n)) x (List.mem_finRange x) f

/-- Orthogonality characterization of `𝒫_{≤ d}`: if `⟨f, m_T⟩ = 0` for all `|T| < n - d`,
    then `f̂(S) = 0` for all `|S| > d`! -/
theorem mobius_degree_of_orth {n d : Nat} (f : Fin (2 ^ n) → Bool)
    (horth : ∀ t : Fin (2 ^ n), popcount n t.val + d < n →
      xorList (List.finRange (2 ^ n)) (fun x => f x && bitSub n t.val x.val) = false) :
    ∀ s : Fin (2 ^ n), d < popcount n s.val → mobiusCoeff f s = false := by
  -- Induction on k = n - popcount n s.val!
  suffices ∀ (k : Nat) (s : Fin (2 ^ n)), n - popcount n s.val = k → d < popcount n s.val →
      mobiusCoeff f s = false by
    intro s hs; exact this (n - popcount n s.val) s rfl hs
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih s hsk hsgt
  let t : Fin (2 ^ n) := ⟨bitDiff n (2 ^ n - 1) s.val, bitDiff_lt n _ _⟩
  have hsub_s : bitSub n s.val (2 ^ n - 1) = true := by
    have haux : ∀ (m a : Nat), a < 2 ^ m → bitSub m a (2 ^ m - 1) = true := by
      intro m; induction m with
      | zero => intro a _; rfl
      | succ m ihm =>
        intro a ha; unfold bitSub
        have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hp : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
        rw [hp]
        have hm : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
        have hd : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
        have halt : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
        simp [hm, hd, ihm (a / 2) halt]
    exact haux n s.val s.isLt
  have hpop_t : popcount n t.val + popcount n s.val = n := by
    have h := popcount_bitDiff_add n s.val (2 ^ n - 1) hsub_s
    rw [popcount_allOnes] at h; exact h
  have ht_lt : popcount n t.val + d < n := by omega
  have hzero := horth t ht_lt
  -- Expand f(x) = ⊕_r f̂(r) m_r(x) inside ⟨f, m_t⟩ = 0!
  have hexp : xorList (List.finRange (2 ^ n)) (fun x => f x && bitSub n t.val x.val) =
      xorList (List.finRange (2 ^ n)) (fun r => mobiusCoeff f r && decide (bitOr n r.val t.val = 2 ^ n - 1)) := by
    have h1 : ∀ x ∈ List.finRange (2 ^ n),
        (f x && bitSub n t.val x.val) =
        xorList (List.finRange (2 ^ n)) (fun r => mobiusCoeff f r && bitSub n (bitOr n r.val t.val) x.val) := by
      intro x _
      rw [← mobius_inversion f x, ← xorList_and_right]
      apply xorList_congr; intro r _
      rw [← bitSub_and_eq_bitOr]
      cases mobiusCoeff f r <;> cases bitSub n r.val x.val <;> cases bitSub n t.val x.val <;> rfl
    rw [xorList_congr _ _ _ h1, xorList_swap]
    apply xorList_congr; intro r _
    rw [xorList_and_left, xorList_finRange_eq_range (2 ^ n) (fun x => bitSub n (bitOr n r.val t.val) x)]
    rw [xorList_monomial_sum n (bitOr n r.val t.val) (bitOr_lt n _ _)]
  rw [hexp] at hzero
  have hor_iff : ∀ r : Fin (2 ^ n), bitOr n r.val t.val = 2 ^ n - 1 ↔ bitSub n s.val r.val = true := by
    intro r
    have haux : ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m →
        (bitOr m a (bitDiff m (2 ^ m - 1) b) = 2 ^ m - 1 ↔ bitSub m b a = true) := by
      intro m; induction m with
      | zero => intro a b _ _; simp [bitOr, bitSub]
      | succ m ihm =>
        intro a b ha hb
        have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hp : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
        have halt : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
        have hblt : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
        unfold bitOr bitDiff bitSub
        rw [hp]
        have hm1 : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
        have hd1 : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
        rw [hm1, hd1]
        have hrec := ihm (a / 2) (b / 2) halt hblt
        have hbm : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have ham : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hbm with hb0 | hb1 <;> rcases ham with ha0 | ha1
        · rw [hb0, ha0]
          have hif : (if (1 == 1 && !(0 == 1)) = true then 1 else 0) = 1 := rfl
          have hmd : (1 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) % 2 = 1 := by omega
          have hdd : (1 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) / 2 = bitDiff m (2 ^ m - 1) (b / 2) := by omega
          rw [hif, hmd, hdd]
          have h1 : (if ((0 == 1) || (1 == 1)) = true then 1 else 0) = 1 := rfl
          have h2 : (!(0 == 1) || (0 == 1)) = true := rfl
          rw [h1, h2, Bool.true_and, ← hrec]; constructor <;> intro h <;> omega
        · rw [hb0, ha1]
          have hif : (if (1 == 1 && !(0 == 1)) = true then 1 else 0) = 1 := rfl
          have hmd : (1 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) % 2 = 1 := by omega
          have hdd : (1 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) / 2 = bitDiff m (2 ^ m - 1) (b / 2) := by omega
          rw [hif, hmd, hdd]
          have h1 : (if ((1 == 1) || (1 == 1)) = true then 1 else 0) = 1 := rfl
          have h2 : (!(0 == 1) || (1 == 1)) = true := rfl
          rw [h1, h2, Bool.true_and, ← hrec]; constructor <;> intro h <;> omega
        · rw [hb1, ha0]
          have hif : (if (1 == 1 && !(1 == 1)) = true then 1 else 0) = 0 := rfl
          have hmd : (0 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) % 2 = 0 := by omega
          rw [hif, hmd]
          have h1 : (if ((0 == 1) || (0 == 1)) = true then 1 else 0) = 0 := rfl
          have h2 : (!(1 == 1) || (0 == 1)) = false := rfl
          rw [h1, h2, Bool.false_and]
          constructor
          · intro h; omega
          · intro h; cases h
        · rw [hb1, ha1]
          have hif : (if (1 == 1 && !(1 == 1)) = true then 1 else 0) = 0 := rfl
          have hmd : (0 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) % 2 = 0 := by omega
          have hdd : (0 + 2 * bitDiff m (2 ^ m - 1) (b / 2)) / 2 = bitDiff m (2 ^ m - 1) (b / 2) := by omega
          rw [hif, hmd, hdd]
          have h1 : (if ((1 == 1) || (0 == 1)) = true then 1 else 0) = 1 := rfl
          have h2 : (!(1 == 1) || (1 == 1)) = true := rfl
          rw [h1, h2, Bool.true_and, ← hrec]; constructor <;> intro h <;> omega
    exact haux n r.val s.val r.isLt s.isLt
  -- For every r ≠ s with bitOr r t = 2^n - 1, s ⊆ r and r ≠ s ⇒ popcount r > popcount s ⇒ f̂(r) = false by IH!
  have hstrict_pop : ∀ (m a b : Nat), a < 2 ^ m → b < 2 ^ m → bitSub m a b = true → a ≠ b →
      popcount m a < popcount m b := by
    intro m; induction m with
    | zero => intro a b ha hb _ hne; simp at ha hb; omega
    | succ m ihm =>
      intro a b ha hb hsub hne
      unfold bitSub at hsub; rw [Bool.and_eq_true] at hsub
      unfold popcount
      have halt : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
      have hblt : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
      have hle := popcount_le_of_bitSub m (a / 2) (b / 2) hsub.2
      have ham : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hbm : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ham with ha0 | ha1 <;> rcases hbm with hb0 | hb1
      · simp only [ha0, hb0, Nat.zero_add] at hsub ⊢
        have : a / 2 ≠ b / 2 := by omega
        exact ihm _ _ halt hblt hsub.2 this
      · simp only [ha0, hb1, Nat.zero_add]; omega
      · simp [ha1, hb0] at hsub
      · simp only [ha1, hb1] at hsub ⊢
        have : a / 2 ≠ b / 2 := by omega
        have := ihm _ _ halt hblt hsub.2 this; omega
  have honly_s : ∀ r ∈ List.finRange (2 ^ n),
      (mobiusCoeff f r && decide (bitOr n r.val t.val = 2 ^ n - 1)) =
      (decide (r = s) && mobiusCoeff f r) := by
    intro r _
    by_cases hrs : r = s
    · subst hrs
      have hsref : bitSub n r.val r.val = true := by
        have haux : ∀ m a, bitSub m a a = true := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm => intro a; unfold bitSub; cases (a % 2 == 1) <;> simp [ihm]
        exact haux n r.val
      have hor := (hor_iff r).mpr hsref
      simp only [hor, decide_true, Bool.and_true, Bool.true_and]
    · by_cases hor : bitOr n r.val t.val = 2 ^ n - 1
      · have hsr := (hor_iff r).mp hor
        have hne : s.val ≠ r.val := fun h => hrs (Fin.ext h.symm)
        have hlt := hstrict_pop n s.val r.val s.isLt r.isLt hsr hne
        have hpop_le_n : popcount n r.val ≤ n := by
          have := popcount_le_of_bitSub n r.val (2 ^ n - 1) (by
            have haux : ∀ m a, a < 2 ^ m → bitSub m a (2 ^ m - 1) = true := by
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                intro a ha; unfold bitSub
                have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                have hp : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
                rw [hp]
                have hm : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
                have hd : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
                simp [hm, hd, ihm (a / 2) (by rw [Nat.pow_succ] at ha; omega)]
            exact haux n r.val r.isLt)
          rw [popcount_allOnes] at this; exact this
        have hmr := ih (n - popcount n r.val) (by omega) r rfl (by omega)
        simp only [decide_eq_false hrs, hmr, Bool.false_and]
      · simp only [decide_eq_false hrs, decide_eq_false hor, Bool.and_false, Bool.false_and]
  rw [xorList_congr _ _ _ honly_s] at hzero
  rw [xorList_delta (List.finRange (2 ^ n)) (List.nodup_finRange (2 ^ n)) s (List.mem_finRange s)] at hzero
  exact hzero

/-- **KARAM DEGREE-DROP LEMMA (`conv_degree_drop`):**
    If `μ, ν : Fin (2^n) → Bool` lie in `𝒫_{≤ n - q}`, then their `𝔽₂ⁿ`-convolution
    `h(s) = ⊕_v μ(v) ∧ ν(v ⊕ s)` has:
    - If `2 * q > n`: `h(s) = false` identically!
    - If `2 * q ≤ n`: `h(s) = ⊕_{R : popcount R ≤ n - 2q} c(R) ∧ m_R(s)`! -/
theorem conv_degree_drop {n q : Nat} (hq : q ≤ n) (μ ν : Fin (2 ^ n) → Bool)
    (hμ : ∀ s : Fin (2 ^ n), n - q < popcount n s.val → mobiusCoeff μ s = false)
    (hν : ∀ t : Fin (2 ^ n), n - q < popcount n t.val → mobiusCoeff ν t = false) :
    ∃ coeff : Fin (2 ^ n) → Bool,
      (∀ r : Fin (2 ^ n), coeff r = true → popcount n r.val + 2 * q ≤ n) ∧
      ∀ s : Fin (2 ^ n),
        xorList (List.finRange (2 ^ n)) (fun v => μ v && ν ⟨v.val ^^^ s.val, Nat.xor_lt_two_pow v.isLt s.isLt⟩) =
        xorList (List.finRange (2 ^ n)) (fun r => coeff r && bitSub n r.val s.val) := by
  let coeff : Fin (2 ^ n) → Bool := fun r =>
    if popcount n r.val + 2 * q ≤ n then
      xorList (List.finRange (2 ^ n)) (fun a =>
        xorList (List.finRange (2 ^ n)) (fun b =>
          mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
            decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)))
    else false
  refine ⟨coeff, ?_, ?_⟩
  · intro r hr
    unfold coeff at hr
    by_cases hle : popcount n r.val + 2 * q ≤ n
    · exact hle
    · simp [hle] at hr
  · intro s
    -- Expand μ(v) and ν(v ⊕ s) by Möbius inversion + bitSub_xor_expand!
    have hexp_v : ∀ v ∈ List.finRange (2 ^ n),
        (μ v && ν ⟨v.val ^^^ s.val, Nat.xor_lt_two_pow v.isLt s.isLt⟩) =
        xorList (List.finRange (2 ^ n)) (fun a =>
          xorList (List.finRange (2 ^ n)) (fun b =>
            xorList (List.finRange (2 ^ n)) (fun r =>
              mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
              bitSub n (bitOr n a.val (bitDiff n b.val r.val)) v.val &&
              bitSub n r.val s.val))) := by
      intro v _
      rw [← mobius_inversion μ v, ← mobius_inversion ν ⟨v.val ^^^ s.val, _⟩]
      rw [← xorList_and_right]
      apply xorList_congr; intro a _
      rw [← xorList_and_left]
      apply xorList_congr; intro b _
      have hx := bitSub_xor_expand n b.val v.val s.val
      rw [← xorList_finRange_eq_range (2 ^ n)] at hx
      rw [hx, ← xorList_and_left, ← xorList_and_left]
      apply xorList_congr; intro r _
      rw [← bitSub_and_eq_bitOr]
      cases mobiusCoeff μ a <;> cases bitSub n a.val v.val <;>
      cases mobiusCoeff ν b <;> cases bitSub n r.val b.val <;>
      cases bitSub n (bitDiff n b.val r.val) v.val <;> cases bitSub n r.val s.val <;> rfl
    rw [xorList_congr _ _ _ hexp_v]
    -- Swap v all the way inside and sum over v!
    rw [xorList_swap]
    have hsw1 : ∀ a ∈ List.finRange (2 ^ n),
        xorList (List.finRange (2 ^ n)) (fun v =>
          xorList (List.finRange (2 ^ n)) (fun b =>
            xorList (List.finRange (2 ^ n)) (fun r =>
              mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
              bitSub n (bitOr n a.val (bitDiff n b.val r.val)) v.val && bitSub n r.val s.val))) =
        xorList (List.finRange (2 ^ n)) (fun b =>
          xorList (List.finRange (2 ^ n)) (fun r =>
            (mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
             decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)) && bitSub n r.val s.val)) := by
      intro a _
      rw [xorList_swap]
      apply xorList_congr; intro b _
      rw [xorList_swap]
      apply xorList_congr; intro r _
      have hsep : ∀ v ∈ List.finRange (2 ^ n),
          (mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
          bitSub n (bitOr n a.val (bitDiff n b.val r.val)) v.val && bitSub n r.val s.val) =
          (((mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val) && bitSub n r.val s.val) &&
          bitSub n (bitOr n a.val (bitDiff n b.val r.val)) v.val) := by
        intro v _
        cases mobiusCoeff μ a <;> cases mobiusCoeff ν b <;> cases bitSub n r.val b.val <;>
        cases bitSub n (bitOr n a.val (bitDiff n b.val r.val)) v.val <;> cases bitSub n r.val s.val <;> rfl
      rw [xorList_congr _ _ _ hsep, xorList_and_left]
      rw [xorList_finRange_eq_range (2 ^ n) (fun v => bitSub n (bitOr n a.val (bitDiff n b.val r.val)) v)]
      rw [xorList_monomial_sum n _ (bitOr_lt n _ _)]
      cases mobiusCoeff μ a <;> cases mobiusCoeff ν b <;> cases bitSub n r.val b.val <;>
      cases decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1) <;> cases bitSub n r.val s.val <;> rfl
    rw [xorList_congr _ _ _ hsw1]
    -- Now move r to the outermost loop!
    have hsw2 : ∀ a ∈ List.finRange (2 ^ n),
        xorList (List.finRange (2 ^ n)) (fun b =>
          xorList (List.finRange (2 ^ n)) (fun r =>
            (mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
             decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)) && bitSub n r.val s.val)) =
        xorList (List.finRange (2 ^ n)) (fun r =>
          xorList (List.finRange (2 ^ n)) (fun b =>
            (mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
             decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)) && bitSub n r.val s.val)) := by
      intro a _; exact xorList_swap ..
    rw [xorList_congr _ _ _ hsw2, xorList_swap]
    apply xorList_congr; intro r _
    -- Factor out bitSub n r s and notice every nonzero term satisfies popcount r + 2*q ≤ n!
    have hpull : xorList (List.finRange (2 ^ n)) (fun a =>
        xorList (List.finRange (2 ^ n)) (fun b =>
          (mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
           decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)) && bitSub n r.val s.val)) =
        ((xorList (List.finRange (2 ^ n)) (fun a =>
          xorList (List.finRange (2 ^ n)) (fun b =>
            mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
            decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)))) && bitSub n r.val s.val) := by
      symm
      rw [← xorList_and_right]
      apply xorList_congr; intro a _
      rw [← xorList_and_right]
    rw [hpull]
    unfold coeff
    by_cases hle : popcount n r.val + 2 * q ≤ n
    · simp [hle]
    · simp only [hle, ite_false, Bool.false_and]
      -- Prove every summand is false when popcount r + 2*q > n!
      have hterm0 : ∀ a ∈ List.finRange (2 ^ n), ∀ b ∈ List.finRange (2 ^ n),
          (mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
          decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)) = false := by
        intro a _ b _
        by_cases ha : popcount n a.val ≤ n - q
        · by_cases hb : popcount n b.val ≤ n - q
          · cases hrb : bitSub n r.val b.val
            · simp
            · by_cases hor : bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1
              · exfalso
                have hpop_or := popcount_bitOr_le n a.val (bitDiff n b.val r.val)
                rw [hor, popcount_allOnes] at hpop_or
                have hpop_d := popcount_bitDiff_add n r.val b.val hrb
                omega
              · simp [hor]
          · have hnb := hν b (by omega); simp [hnb]
        · have hna := hμ a (by omega); simp [hna]
      have hinner : ∀ a ∈ List.finRange (2 ^ n),
          xorList (List.finRange (2 ^ n)) (fun b =>
            mobiusCoeff μ a && mobiusCoeff ν b && bitSub n r.val b.val &&
            decide (bitOr n a.val (bitDiff n b.val r.val) = 2 ^ n - 1)) = false := by
        intro a ha
        rw [xorList_congr _ _ _ (fun b hb => hterm0 a ha b hb), xorList_false]
      rw [xorList_congr _ _ _ hinner, xorList_false, Bool.false_and]

/-! ### Section 5: Proper-4-AP-Free Subsets of `(ℤ/4ℤ)ⁿ` & Complete Proof of Karam + Sharper Bound -/

/-- A subset `A ⊆ (ℤ/4ℤ)ⁿ`, encoded canonically by fibers `(u, v) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ`
    representing `u_i + 2 v_i ∈ ℤ/4ℤ` at each coordinate `i ∈ {0, …, n-1}`. -/
def Proper4APFreeZ4 (n : Nat) (A : Fin (2 ^ n) → Fin (2 ^ n) → Bool) : Prop :=
  ∀ (u v₁ v₂ s : Fin (2 ^ n)), s.val ≠ 0 →
    let u' : Fin (2 ^ n) := ⟨u.val ^^^ s.val, Nat.xor_lt_two_pow u.isLt s.isLt⟩
    let v₁' : Fin (2 ^ n) := ⟨v₁.val ^^^ s.val, Nat.xor_lt_two_pow v₁.isLt s.isLt⟩
    let v₂' : Fin (2 ^ n) := ⟨v₂.val ^^^ s.val, Nat.xor_lt_two_pow v₂.isLt s.isLt⟩
    !(A u v₁ && A u v₁' && A u' v₂ && A u' v₂') = true

/-- Total cardinality `|A| = ∑_{u ∈ 𝔽₂ⁿ} |A_u|` of `A ⊆ (ℤ/4ℤ)ⁿ`. -/
def cardZ4 {n : Nat} (A : Fin (2 ^ n) → Fin (2 ^ n) → Bool) : Nat :=
  ((List.finRange (2 ^ n)).map (fun u => card (A u))).sum

/-- Number of bitmasks `x < 2^n` with `popcount n x < q` (`D_{n,q} = ∑_{i < q} C(n, i)`). -/
def countPopLt (n q : Nat) : Nat :=
  (List.finRange (2 ^ n)).countP (fun x => decide (popcount n x.val < q))

/-- Number of bitmasks `x < 2^n` with `popcount n x ≤ d` (`E_{n,d} = ∑_{i ≤ d} C(n, i)`). -/
def countPopLe (n d : Nat) : Nat :=
  (List.finRange (2 ^ n)).countP (fun x => decide (popcount n x.val ≤ d))

/-- **KARAM COMBINATORIAL MASTER BOUND (`karam_z4_combinatorial_bound`):**
    For EVERY `n ≥ 1`, EVERY `1 ≤ q ≤ n`, and EVERY proper-4-AP-free `A ⊆ (ℤ/4ℤ)ⁿ`:
    `|A| ≤ 2ⁿ · (2 · D_{n,q} + (if 2 * q ≤ n then E_{n, n - 2q}² else 0))`! -/
theorem karam_z4_combinatorial_bound (n q : Nat) (hq : q ≤ n)
    (A : Fin (2 ^ n) → Fin (2 ^ n) → Bool) (hA : Proper4APFreeZ4 n A) :
    cardZ4 A ≤ 2 ^ n * (2 * countPopLt n q + (if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0)) := by
  let D := countPopLt n q
  let bigList := (List.finRange (2 ^ n)).filter (fun u => decide (2 * D + 1 ≤ card (A u)))
  -- Step 1: For every u ∈ bigList, apply exists_non_orthogonal_in_ker to get μ_u, ν_u supported on A_u,
  -- in 𝒫_{≤ n - q}, with ⟨μ_u, ν_u⟩ = 1!
  have hFiberPair : ∀ u : Fin (2 ^ n), 2 * D + 1 ≤ card (A u) →
      ∃ μ ν : Fin (2 ^ n) → Bool,
        (∀ v, μ v = true → A u v = true) ∧
        (∀ v, ν v = true → A u v = true) ∧
        (∀ s : Fin (2 ^ n), n - q < popcount n s.val → mobiusCoeff μ s = false) ∧
        (∀ s : Fin (2 ^ n), n - q < popcount n s.val → mobiusCoeff ν s = false) ∧
        xorList (List.finRange (2 ^ n)) (fun v => μ v && ν v) = true := by
    intro u hbig
    -- List the m = card (A u) elements of A_u, and the D low-weight monomials T with popcount T < q!
    let ZList := (List.finRange (2 ^ n)).filter (A u)
    let TList := (List.finRange (2 ^ n)).filter (fun t => decide (popcount n t.val < q))
    have hZlen : ZList.length = card (A u) := by
      unfold ZList card; rw [List.countP_eq_length_filter]
    have hTlen : TList.length = D := by
      unfold TList D countPopLt; rw [List.countP_eq_length_filter]
    have hZnd : ZList.Nodup := (List.nodup_finRange (2 ^ n)).filter _
    let m := ZList.length
    have hm : 2 * D + 1 ≤ m := by omega
    -- Build the D linear functionals C : Fin D → Fin (2^m) evaluating m_T on ZList!
    let C : Fin D → Fin (2 ^ m) := fun r =>
      let t := TList.get ⟨r.val, by omega⟩
      ⟨packBits m (fun i => bitSub n t.val (ZList.get i).val), packBits_lt m _⟩
    rcases exists_non_orthogonal_in_ker m D C hm with ⟨μMask, νMask, hμC, hνC, hdot⟩
    -- Lift μMask, νMask : Fin (2^m) to functions μ, ν : Fin (2^n) → Bool supported on ZList!
    let idxOf (v : Fin (2 ^ n)) : Option (Fin m) :=
      match ZList.idxOf? v with
      | some k => if hk : k < m then some ⟨k, hk⟩ else none
      | none => none
    let μ : Fin (2 ^ n) → Bool := fun v =>
      match idxOf v with
      | some i => unpackBit μMask.val i.val
      | none => false
    let ν : Fin (2 ^ n) → Bool := fun v =>
      match idxOf v with
      | some i => unpackBit νMask.val i.val
      | none => false
    -- Key helper: for any i : Fin m, idxOf (ZList.get i) = some i!
    have hidx_get : ∀ i : Fin m, idxOf (ZList.get i) = some i := by
      intro i
      unfold idxOf
      have hfind : ZList.idxOf? (ZList.get i) = some i.val := by
        have haux : ∀ (L : List (Fin (2 ^ n))) (hnd : L.Nodup) (k : Nat) (hk : k < L.length),
            L.idxOf? (L[k]) = some k := by
          intro L; induction L with
          | nil => intro _ k hk; simp at hk
          | cons a t ihL =>
            intro hnd k hk
            rw [List.nodup_cons] at hnd
            cases k with
            | zero => simp [List.idxOf?, List.findIdx?_cons]
            | succ k =>
              have hkt : k < t.length := Nat.lt_of_succ_lt_succ hk
              simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons]
              have hne : (a == t[k]'hkt) = false := by
                apply beq_false_of_ne; intro heq
                exact hnd.1 (heq ▸ List.getElem_mem hkt)
              rw [hne]
              have hrec := ihL hnd.2 k hkt
              unfold List.idxOf? at hrec
              simp [hrec]
        exact haux ZList hZnd i.val i.isLt
      rw [hfind]; simp [i.isLt]
    have hidx_none : ∀ v, v ∉ ZList → idxOf v = none := by
      intro v hv
      unfold idxOf
      have hnone : ZList.idxOf? v = none := by
        have haux : ∀ (L : List (Fin (2 ^ n))), v ∉ L → L.idxOf? v = none := by
          intro L hvn; induction L with
          | nil => rfl
          | cons a t ihL =>
            have hne : a ≠ v := fun h => hvn (h ▸ List.mem_cons_self ..)
            have hvt : v ∉ t := fun h => hvn (List.mem_cons_of_mem a h)
            simp only [List.idxOf?, List.findIdx?_cons, beq_false_of_ne hne]
            have hrec := ihL hvt
            unfold List.idxOf? at hrec
            simp [hrec]
        exact haux ZList hv
      rw [hnone]
    have hsum_Z : ∀ (g : Fin (2 ^ n) → Bool), (∀ v, v ∉ ZList → g v = false) →
        xorList (List.finRange (2 ^ n)) g =
        xorList (List.finRange m) (fun i => g (ZList.get i)) := by
      intro g hg
      have h1 : xorList (List.finRange (2 ^ n)) g = xorList ZList g := by
        unfold ZList; rw [xorList_filter_eq]
        apply xorList_congr; intro v _
        cases hAv : A u v
        · have hvnot : v ∉ ZList := by
            unfold ZList; rw [List.mem_filter]; intro h; rw [hAv] at h; cases h.2
          rw [hg v hvnot]; rfl
        · simp
      rw [h1]
      have hZeq : ZList = (List.finRange m).map ZList.get := by
        apply List.ext_getElem
        · simp [m]
        · intro k h1' h2'; simp [List.getElem_map, List.getElem_finRange]
      have hZsum : xorList ZList g = xorList ((List.finRange m).map ZList.get) g :=
        congrArg (fun L => xorList L g) hZeq
      rw [hZsum, xorList_map]
    -- Verify support, orthogonality to all popcount < q monomials, and inner product = 1!
    have hμ_supp : ∀ v, μ v = true → A u v = true := by
      intro v hv
      by_cases hmem : v ∈ ZList
      · unfold ZList at hmem; exact (List.mem_filter.mp hmem).2
      · exfalso; unfold μ at hv; rw [hidx_none v hmem] at hv; cases hv
    have hν_supp : ∀ v, ν v = true → A u v = true := by
      intro v hv
      by_cases hmem : v ∈ ZList
      · unfold ZList at hmem; exact (List.mem_filter.mp hmem).2
      · exfalso; unfold ν at hv; rw [hidx_none v hmem] at hv; cases hv
    have hμ_orth : ∀ t : Fin (2 ^ n), popcount n t.val + (n - q) < n →
        xorList (List.finRange (2 ^ n)) (fun v => μ v && bitSub n t.val v.val) = false := by
      intro t ht
      have htq : popcount n t.val < q := by omega
      have htmem : t ∈ TList := List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true htq⟩
      have hexr : ∃ r : Fin D, TList.get ⟨r.val, by omega⟩ = t := by
        rcases List.mem_iff_getElem.mp htmem with ⟨k, hk, hget⟩
        exact ⟨⟨k, by omega⟩, hget⟩
      rcases hexr with ⟨r, hr⟩
      rw [hsum_Z _ (fun v hv => by unfold μ; rw [hidx_none v hv]; rfl)]
      have h2 : xorList (List.finRange m) (fun i => μ (ZList.get i) && bitSub n t.val (ZList.get i).val) =
          dotBits m (C r).val μMask.val := by
        rw [← packBits_unpack m μMask.val μMask.isLt]
        simp only [C, hr, dotBits_packBits]
        apply xorList_congr; intro i _
        simp only [μ, hidx_get i]
        cases unpackBit μMask.val i.val <;> cases bitSub n t.val (ZList.get i).val <;> rfl
      rw [h2, hμC r]
    have hν_orth : ∀ t : Fin (2 ^ n), popcount n t.val + (n - q) < n →
        xorList (List.finRange (2 ^ n)) (fun v => ν v && bitSub n t.val v.val) = false := by
      intro t ht
      have htq : popcount n t.val < q := by omega
      have htmem : t ∈ TList := List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true htq⟩
      have hexr : ∃ r : Fin D, TList.get ⟨r.val, by omega⟩ = t := by
        rcases List.mem_iff_getElem.mp htmem with ⟨k, hk, hget⟩
        exact ⟨⟨k, by omega⟩, hget⟩
      rcases hexr with ⟨r, hr⟩
      rw [hsum_Z _ (fun v hv => by unfold ν; rw [hidx_none v hv]; rfl)]
      have h2 : xorList (List.finRange m) (fun i => ν (ZList.get i) && bitSub n t.val (ZList.get i).val) =
          dotBits m (C r).val νMask.val := by
        rw [← packBits_unpack m νMask.val νMask.isLt]
        simp only [C, hr, dotBits_packBits]
        apply xorList_congr; intro i _
        simp only [ν, hidx_get i]
        cases unpackBit νMask.val i.val <;> cases bitSub n t.val (ZList.get i).val <;> rfl
      rw [h2, hνC r]
    have hinner1 : xorList (List.finRange (2 ^ n)) (fun v => μ v && ν v) = true := by
      rw [hsum_Z _ (fun v hv => by unfold μ; rw [hidx_none v hv]; rfl)]
      have h2 : xorList (List.finRange m) (fun i => μ (ZList.get i) && ν (ZList.get i)) =
          dotBits m μMask.val νMask.val := by
        rw [← packBits_unpack m μMask.val μMask.isLt, ← packBits_unpack m νMask.val νMask.isLt]
        rw [dotBits_packBits]
        apply xorList_congr; intro i _
        simp only [μ, ν, hidx_get i]
      rw [h2, hdot]
    exact ⟨μ, ν, hμ_supp, hν_supp, mobius_degree_of_orth μ hμ_orth, mobius_degree_of_orth ν hν_orth, hinner1⟩
  -- Step 2: Choose (μ_u, ν_u) for every u ∈ bigList (using Classical.choose), and 0 outside bigList!
  let μF : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun u =>
    if h : 2 * D + 1 ≤ card (A u) then (hFiberPair u h).choose else fun _ => false
  let νF : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun u =>
    if h : 2 * D + 1 ≤ card (A u) then (hFiberPair u h).choose_spec.choose else fun _ => false
  have hμ_supp : ∀ u v, μF u v = true → A u v = true := by
    intro u v hv; unfold μF at hv
    split at hv
    · exact (hFiberPair u ‹_›).choose_spec.choose_spec.1 v hv
    · cases hv
  have hν_supp : ∀ u v, νF u v = true → A u v = true := by
    intro u v hv; unfold νF at hv
    split at hv
    · exact (hFiberPair u ‹_›).choose_spec.choose_spec.2.1 v hv
    · cases hv
  have hμ_deg : ∀ u s, n - q < popcount n s.val → mobiusCoeff (μF u) s = false := by
    intro u s hs; unfold μF
    split
    · exact (hFiberPair u ‹_›).choose_spec.choose_spec.2.2.1 s hs
    · unfold mobiusCoeff; simp [xorList_false]
  have hν_deg : ∀ u s, n - q < popcount n s.val → mobiusCoeff (νF u) s = false := by
    intro u s hs; unfold νF
    split
    · exact (hFiberPair u ‹_›).choose_spec.choose_spec.2.2.2.1 s hs
    · unfold mobiusCoeff; simp [xorList_false]
  have hdiag1 : ∀ u, 2 * D + 1 ≤ card (A u) →
      xorList (List.finRange (2 ^ n)) (fun v => μF u v && νF u v) = true := by
    intro u h; unfold μF νF; simp only [h, dite_true]
    exact (hFiberPair u h).choose_spec.choose_spec.2.2.2.2
  -- Step 3: Build Karam's two convolution kernels K₁(u, w) and K₂(u, w), and Schur product M = K₁ ⊙ K₂!
  let K₁ : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun u w =>
    xorList (List.finRange (2 ^ n)) (fun v =>
      μF u v && νF u ⟨v.val ^^^ (u.val ^^^ w.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow u.isLt w.isLt)⟩)
  let K₂ : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun u w => K₁ w u
  let M : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun u w => K₁ u w && K₂ u w
  -- Step 4: Verify M is the identity on bigList!
  have hM_diag : ∀ a b : Fin bigList.length, M (bigList.get a) (bigList.get b) = (a == b) := by
    intro a b
    have hnd : bigList.Nodup := (List.nodup_finRange (2 ^ n)).filter _
    let u := bigList.get a
    let w := bigList.get b
    have hu : 2 * D + 1 ≤ card (A u) := of_decide_eq_true (List.mem_filter.mp (List.get_mem bigList a)).2
    by_cases hab : a = b
    · subst hab
      have hK1 : K₁ u u = true := by
        unfold K₁
        have hself : u.val ^^^ u.val = 0 := Nat.xor_self u.val
        have hcongr : ∀ v ∈ List.finRange (2 ^ n),
            (μF u v && νF u ⟨v.val ^^^ (u.val ^^^ u.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow u.isLt u.isLt)⟩) = (μF u v && νF u v) := by
          intro v _
          have hv : (⟨v.val ^^^ (u.val ^^^ u.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow u.isLt u.isLt)⟩ : Fin (2 ^ n)) = v :=
            Fin.ext (by simp [hself])
          rw [hv]
        rw [xorList_congr _ _ _ hcongr, hdiag1 u hu]
      dsimp only [M, K₂]; rw [hK1]; simp
    · have huw : u ≠ w := by
        intro heq; exact hab (nodup_get_inj hnd heq)
      let s : Fin (2 ^ n) := ⟨u.val ^^^ w.val, Nat.xor_lt_two_pow u.isLt w.isLt⟩
      have hsne : s.val ≠ 0 := by
        intro h0; exact huw (Fin.ext (xor_eq_zero_imp h0))
      have hM0 : M u w = false := by
        cases hK1 : K₁ u w
        · dsimp only [M]; rw [hK1]; rfl
        · cases hK2 : K₂ u w
          · dsimp only [M]; rw [hK2]; simp
          · exfalso
            have hex1 : ∃ v₁ : Fin (2 ^ n), μF u v₁ = true ∧
                νF u ⟨v₁.val ^^^ s.val, Nat.xor_lt_two_pow v₁.isLt s.isLt⟩ = true := by
              apply Classical.byContradiction; intro hno
              have h0 : K₁ u w = false := by
                unfold K₁
                rw [xorList_congr _ _ (fun _ => false)]
                · exact xorList_false _
                · intro v _
                  cases h1 : μF u v
                  · rfl
                  · cases h2 : νF u ⟨v.val ^^^ (u.val ^^^ w.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow u.isLt w.isLt)⟩
                    · rfl
                    · exfalso; exact hno ⟨v, h1, h2⟩
              rw [h0] at hK1; cases hK1
            have hex2 : ∃ v₂ : Fin (2 ^ n), μF w v₂ = true ∧
                νF w ⟨v₂.val ^^^ s.val, Nat.xor_lt_two_pow v₂.isLt s.isLt⟩ = true := by
              apply Classical.byContradiction; intro hno
              have h0 : K₂ u w = false := by
                unfold K₂ K₁
                rw [xorList_congr _ _ (fun _ => false)]
                · exact xorList_false _
                · intro v _
                  cases h1 : μF w v
                  · rfl
                  · cases h2 : νF w ⟨v.val ^^^ (w.val ^^^ u.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow w.isLt u.isLt)⟩
                    · rfl
                    · exfalso
                      have hfeq : (⟨v.val ^^^ (w.val ^^^ u.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow w.isLt u.isLt)⟩ : Fin (2 ^ n)) =
                          ⟨v.val ^^^ s.val, Nat.xor_lt_two_pow v.isLt s.isLt⟩ :=
                        Fin.ext (by simp [s, Nat.xor_comm w.val u.val])
                      rw [hfeq] at h2
                      exact hno ⟨v, h1, h2⟩
              rw [h0] at hK2; cases hK2
            rcases hex1 with ⟨v₁, hv1a, hv1b⟩
            rcases hex2 with ⟨v₂, hv2a, hv2b⟩
            have h4 := hA u v₁ v₂ s hsne
            have hu' : (⟨u.val ^^^ s.val, Nat.xor_lt_two_pow u.isLt s.isLt⟩ : Fin (2 ^ n)) = w := by
              apply Fin.ext; simp [s, ← Nat.xor_assoc, Nat.xor_self]
            have ha1 := hμ_supp u v₁ hv1a
            have ha2 := hν_supp u _ hv1b
            have ha3 := hμ_supp w v₂ hv2a
            have ha4 := hν_supp w _ hv2b
            rw [hu'] at h4
            simp [ha1, ha2, ha3, ha4] at h4
      change M u w = (a == b)
      rw [hM0, beq_false_of_ne hab]
  -- Step 5: Bound bigList.length via conv_degree_drop + f2_schur_rank_le + f2_diag_rank_ge!
  have hBigBound : bigList.length ≤ if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0 := by
    by_cases h2q : 2 * q ≤ n
    · simp only [h2q, ite_true]
      let PList := (List.finRange (2 ^ n)).filter (fun p => decide (popcount n p.val ≤ n - 2 * q))
      have hPlen : PList.length = countPopLe n (n - 2 * q) := by
        unfold PList countPopLe; rw [List.countP_eq_length_filter]
      let coeffF : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun u =>
        (conv_degree_drop hq (μF u) (νF u) (hμ_deg u) (hν_deg u)).choose
      have hcoeff_deg : ∀ u r, coeffF u r = true → popcount n r.val + 2 * q ≤ n := fun u =>
        (conv_degree_drop hq (μF u) (νF u) (hμ_deg u) (hν_deg u)).choose_spec.1
      have hcoeff_eq : ∀ (u s : Fin (2 ^ n)),
          xorList (List.finRange (2 ^ n)) (fun v => μF u v && νF u ⟨v.val ^^^ s.val, Nat.xor_lt_two_pow v.isLt s.isLt⟩) =
          xorList (List.finRange (2 ^ n)) (fun r => coeffF u r && bitSub n r.val s.val) := fun u =>
        (conv_degree_drop hq (μF u) (νF u) (hμ_deg u) (hν_deg u)).choose_spec.2
      have hK1_rank : HasF2RankLe K₁ PList.length := by
        refine ⟨fun idx u =>
            let p := PList.get idx
            xorList (List.finRange (2 ^ n)) (fun r =>
              coeffF u r && bitSub n p.val r.val && bitSub n (bitDiff n r.val p.val) u.val),
          fun idx w => bitSub n (PList.get idx).val w.val, ?_⟩
        intro u w
        unfold K₁
        rw [hcoeff_eq u ⟨u.val ^^^ w.val, Nat.xor_lt_two_pow u.isLt w.isLt⟩]
        have hstep : ∀ r ∈ List.finRange (2 ^ n),
            (coeffF u r && bitSub n r.val (u.val ^^^ w.val)) =
            xorList (List.finRange (2 ^ n)) (fun p =>
              (coeffF u r && bitSub n p.val r.val && bitSub n (bitDiff n r.val p.val) u.val) &&
              bitSub n p.val w.val) := by
          intro r _
          have hx := bitSub_xor_expand n r.val u.val w.val
          rw [← xorList_finRange_eq_range (2 ^ n)] at hx
          rw [hx, ← xorList_and_left]
          apply xorList_congr; intro p _
          cases coeffF u r <;> cases bitSub n p.val r.val <;>
          cases bitSub n (bitDiff n r.val p.val) u.val <;> cases bitSub n p.val w.val <;> rfl
        rw [xorList_congr _ _ _ hstep, xorList_swap]
        have hfilt : xorList (List.finRange (2 ^ n)) (fun p =>
            xorList (List.finRange (2 ^ n)) (fun r =>
              (coeffF u r && bitSub n p.val r.val && bitSub n (bitDiff n r.val p.val) u.val) &&
              bitSub n p.val w.val)) =
            xorList PList (fun p =>
              xorList (List.finRange (2 ^ n)) (fun r =>
                coeffF u r && bitSub n p.val r.val && bitSub n (bitDiff n r.val p.val) u.val) &&
              bitSub n p.val w.val) := by
          unfold PList; rw [xorList_filter_eq]
          apply xorList_congr; intro p _
          rw [← xorList_and_right]
          by_cases hp : popcount n p.val ≤ n - 2 * q
          · simp [hp]
          · simp only [decide_eq_false hp, Bool.false_and]
            rw [xorList_congr _ _ (fun _ => false)]
            · exact xorList_false _
            · intro r _
              cases hc : coeffF u r
              · rfl
              · cases hpr : bitSub n p.val r.val
                · rfl
                · exfalso
                  have hrdeg := hcoeff_deg u r hc
                  have hple := popcount_le_of_bitSub n p.val r.val hpr
                  omega
        rw [hfilt]
        have hPeq : PList = (List.finRange PList.length).map PList.get := by
          apply List.ext_getElem
          · simp
          · intro k _ _; simp [List.getElem_map, List.getElem_finRange]
        have hPsum := congrArg (fun L => xorList L (fun p =>
          xorList (List.finRange (2 ^ n)) (fun r =>
            coeffF u r && bitSub n p.val r.val && bitSub n (bitDiff n r.val p.val) u.val) &&
          bitSub n p.val w.val)) hPeq
        rw [hPsum, xorList_map]
      have hK2_rank : HasF2RankLe K₂ PList.length := by
        rcases hK1_rank with ⟨U, V, hUV⟩
        exact ⟨V, U, fun u w => by
          unfold K₂; rw [hUV w u]; apply xorList_congr; intro idx _
          cases U idx w <;> cases V idx u <;> rfl⟩
      have hMrank : HasF2RankLe M (PList.length * PList.length) := f2_schur_rank_le hK1_rank hK2_rank
      have hle := f2_diag_rank_ge bigList.get bigList.get hM_diag hMrank
      rw [hPlen, ← Nat.pow_two] at hle; exact hle
    · -- Case 2*q > n: K₁ = 0 identically ⇒ M = 0 ⇒ bigList.length = 0!
      simp only [h2q, ite_false]
      have hM0 : HasF2RankLe M 0 := by
        refine ⟨fun idx _ => Fin.elim0 idx, fun idx _ => Fin.elim0 idx, ?_⟩
        intro u w
        rcases conv_degree_drop hq (μF u) (νF u) (hμ_deg u) (hν_deg u) with ⟨c, hcdeg, hceq⟩
        have hK1_0 : K₁ u w = false := by
          unfold K₁; rw [hceq ⟨u.val ^^^ w.val, Nat.xor_lt_two_pow u.isLt w.isLt⟩]
          rw [xorList_congr _ _ (fun _ => false)]
          · exact xorList_false _
          · intro r _
            cases hcr : c r
            · rfl
            · exfalso; have := hcdeg r hcr; omega
        simp [M, hK1_0, xorList_nil]
      exact f2_diag_rank_ge bigList.get bigList.get hM_diag hM0
  have hsum_le : cardZ4 A ≤ bigList.length * 2 ^ n + 2 ^ n * (2 * D) := by
    unfold cardZ4
    have haux : ∀ (L : List (Fin (2 ^ n))),
        (L.map (fun u => card (A u))).sum ≤
        (L.filter (fun u => decide (2 * D + 1 ≤ card (A u)))).length * 2 ^ n + L.length * (2 * D) := by
      intro L; induction L with
      | nil => simp
      | cons u t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        have hu_le : card (A u) ≤ 2 ^ n := card_le_N (A u)
        by_cases hbig : 2 * D + 1 ≤ card (A u)
        · rw [decide_eq_true hbig]; simp only [ite_true, List.length_cons]
          have h1 : ((t.filter (fun u => decide (2 * D + 1 ≤ card (A u)))).length + 1) * 2 ^ n =
              (t.filter (fun u => decide (2 * D + 1 ≤ card (A u)))).length * 2 ^ n + 2 ^ n :=
            Nat.succ_mul _ _
          have h2 : (t.length + 1) * (2 * D) = t.length * (2 * D) + 2 * D := Nat.succ_mul _ _
          rw [h1, h2]; omega
        · rw [decide_eq_false hbig]; simp only [Bool.false_eq_true, ite_false]
          have h2 : (t.length + 1) * (2 * D) = t.length * (2 * D) + 2 * D := Nat.succ_mul _ _
          omega
    have h := haux (List.finRange (2 ^ n))
    rw [List.length_finRange] at h
    exact h
  have hmul : bigList.length * 2 ^ n ≤
      (if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0) * 2 ^ n :=
    Nat.mul_le_mul_right (2 ^ n) hBigBound
  have hD_eq : D = countPopLt n q := rfl
  rw [hD_eq] at hsum_le
  rw [Nat.mul_add, Nat.mul_comm (2 ^ n) (if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0)]
  omega

/-! ### Section 6: Zero-Float Chernoff Binomial Inequalities & Sharper `175ⁿ · |A| ≤ 3 · 696ⁿ` Theorem -/

/-- Pure `Nat` binomial expansion `(a + b)ⁿ = ∑_{x < 2ⁿ} a^{pop(x)} · b^{n - pop(x)}`! -/
theorem pow_add_eq_sum_popcount (n a b : Nat) :
    ((List.finRange (2 ^ n)).map (fun x => a ^ popcount n x.val * b ^ (n - popcount n x.val))).sum =
    (a + b) ^ n := by
  have hrange : ∀ m (f : Nat → Nat),
      ((List.finRange m).map (fun x => f x.val)).sum = ((List.range m).map f).sum := by
    intro m f
    have hcomp : (fun x : Fin m => f x.val) = f ∘ Fin.val := rfl
    rw [hcomp, ← List.map_map, map_val_finRange]
  rw [hrange (2 ^ n) (fun x => a ^ popcount n x * b ^ (n - popcount n x))]
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    -- Split List.range (2 * k) into evens 2y and odds 2y+1!
    have hsplit : ∀ (k : Nat) (f : Nat → Nat),
        ((List.range (2 * k)).map f).sum =
        ((List.range k).map (fun y => f (2 * y))).sum +
        ((List.range k).map (fun y => f (2 * y + 1))).sum := by
      intro k f; induction k with
      | zero => simp
      | succ k ihk =>
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, List.range_succ, List.range_succ, List.range_succ]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    rw [hsplit]
    have hpop_le : ∀ y, y < 2 ^ n → popcount n y ≤ n := by
      intro y hy
      have haux : ∀ m x, x < 2 ^ m → popcount m x ≤ m := by
        intro m; induction m with
        | zero => intro _ _; simp [popcount]
        | succ m ihm =>
          intro x hx; unfold popcount
          have : x / 2 < 2 ^ m := by rw [Nat.pow_succ] at hx; omega
          have := ihm (x / 2) this; omega
      exact haux n y hy
    have hpop_succ : ∀ m x, popcount (m + 1) x = x % 2 + popcount m (x / 2) := fun _ _ => rfl
    have hev : ((List.range (2 ^ n)).map (fun y =>
        a ^ popcount (n + 1) (2 * y) * b ^ (n + 1 - popcount (n + 1) (2 * y)))).sum =
        b * ((List.range (2 ^ n)).map (fun y => a ^ popcount n y * b ^ (n - popcount n y))).sum := by
      have hmul_sum : ∀ (L : List Nat) (f : Nat → Nat),
          (L.map (fun y => b * f y)).sum = b * (L.map f).sum := by
        intro L f; induction L with
        | nil => simp
        | cons x t iht => simp only [List.map_cons, List.sum_cons, iht, Nat.mul_add]
      rw [← hmul_sum]
      congr 1; apply List.map_congr_left; intro y hy
      have hylt : y < 2 ^ n := List.mem_range.mp hy
      have hple := hpop_le y hylt
      rw [hpop_succ]
      have hm : (2 * y) % 2 = 0 := by omega
      have hd : (2 * y) / 2 = y := by omega
      rw [hm, hd, Nat.zero_add]
      have hsub : n + 1 - popcount n y = (n - popcount n y) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm (b ^ (n - popcount n y)) b,
          ← Nat.mul_assoc, Nat.mul_comm (a ^ popcount n y) b, Nat.mul_assoc]
    have hod : ((List.range (2 ^ n)).map (fun y =>
        a ^ popcount (n + 1) (2 * y + 1) * b ^ (n + 1 - popcount (n + 1) (2 * y + 1)))).sum =
        a * ((List.range (2 ^ n)).map (fun y => a ^ popcount n y * b ^ (n - popcount n y))).sum := by
      have hmul_sum : ∀ (L : List Nat) (f : Nat → Nat),
          (L.map (fun y => a * f y)).sum = a * (L.map f).sum := by
        intro L f; induction L with
        | nil => simp
        | cons x t iht => simp only [List.map_cons, List.sum_cons, iht, Nat.mul_add]
      rw [← hmul_sum]
      congr 1; apply List.map_congr_left; intro y hy
      rw [hpop_succ]
      have hm : (2 * y + 1) % 2 = 1 := by omega
      have hd : (2 * y + 1) / 2 = y := by omega
      rw [hm, hd]
      have hadd : 1 + popcount n y = popcount n y + 1 := by omega
      have hsub : n + 1 - (1 + popcount n y) = n - popcount n y := by omega
      rw [hsub, hadd, Nat.pow_succ, Nat.mul_comm (a ^ popcount n y) a, Nat.mul_assoc]
    rw [hev, hod, ih, Nat.pow_succ, Nat.mul_add, Nat.add_comm]
    rw [Nat.mul_comm b, Nat.mul_comm a]

/-- Pure `Nat` Chernoff lower-tail bound: for `a ≤ b` and `d ≤ n`:
    `countPopLe n d * a^d * b^(n - d) ≤ (a + b)^n`! -/
theorem chernoff_countPopLe (n d a b : Nat) (hab : a ≤ b) (hdn : d ≤ n) :
    countPopLe n d * (a ^ d * b ^ (n - d)) ≤ (a + b) ^ n := by
  rw [← pow_add_eq_sum_popcount n a b]
  have hterm : ∀ x : Fin (2 ^ n),
      (if popcount n x.val ≤ d then a ^ d * b ^ (n - d) else 0) ≤
      a ^ popcount n x.val * b ^ (n - popcount n x.val) := by
    intro x
    by_cases hx : popcount n x.val ≤ d
    · simp only [hx, ite_true]
      -- Since pop(x) ≤ d ≤ n and a ≤ b: a^d * b^(n-d) = a^pop * a^(d-pop) * b^(n-d) ≤ a^pop * b^(d-pop) * b^(n-d) = a^pop * b^(n-pop)!
      have h1 : a ^ d = a ^ popcount n x.val * a ^ (d - popcount n x.val) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : b ^ (n - popcount n x.val) = b ^ (d - popcount n x.val) * b ^ (n - d) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, h2, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)
    · simp [hx]
  have hsum_le : ∀ (L : List (Fin (2 ^ n))) (f g : Fin (2 ^ n) → Nat),
      (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg; induction L with
    | nil => simp
    | cons u t ih =>
      simp only [List.map_cons, List.sum_cons]
      have := hfg u (List.mem_cons_self ..)
      have := ih (fun x hx => hfg x (List.mem_cons_of_mem u hx))
      omega
  have h1 := hsum_le (List.finRange (2 ^ n))
    (fun x => if popcount n x.val ≤ d then a ^ d * b ^ (n - d) else 0)
    (fun x => a ^ popcount n x.val * b ^ (n - popcount n x.val))
    (fun x _ => hterm x)
  have hconst : ((List.finRange (2 ^ n)).map (fun x =>
      if popcount n x.val ≤ d then a ^ d * b ^ (n - d) else 0)).sum =
      countPopLe n d * (a ^ d * b ^ (n - d)) := by
    unfold countPopLe
    have haux : ∀ (L : List (Fin (2 ^ n))) (P : Fin (2 ^ n) → Bool) (c : Nat),
        (L.map (fun x => if P x then c else 0)).sum = L.countP P * c := by
      intro L P c; induction L with
      | nil => simp
      | cons u t ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases P u <;> simp [Nat.succ_mul] <;> omega
    have heq : (List.finRange (2 ^ n)).map (fun x => if popcount n x.val ≤ d then a ^ d * b ^ (n - d) else 0) =
        (List.finRange (2 ^ n)).map (fun x => if decide (popcount n x.val ≤ d) then a ^ d * b ^ (n - d) else 0) := by
      apply List.map_congr_left; intro x _
      by_cases hx : popcount n x.val ≤ d <;> simp [hx]
    rw [heq]; exact haux _ _ _
  rw [hconst] at h1; exact h1

/-- Exact 180-digit pure-`Nat` Chernoff certificate #1 (`D_{n,q}` at `p = 25/56, x = 4/5`). -/
theorem karam_chernoff_nat_cert1 :
    9 ^ 56 * 175 ^ 56 ≤ 348 ^ 56 * 5 ^ 31 * 4 ^ 25 := by decide

/-- Exact 117-digit pure-`Nat` Chernoff certificate #2 (`E_{n,n-2q}²` at `p = 25/56, y = 1/8`). -/
theorem karam_chernoff_nat_cert2 :
    9 ^ 56 * 175 ^ 28 ≤ 348 ^ 28 * 8 ^ 50 := by decide

theorem nat_le_of_pow_le_pow {k a b : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have hlt : b ^ k < a ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

/-- **CROWN THEOREM 2.1 (`karam_z4_sharper_exponential`, +14.6% SHARPER THAN KARAM DEC 2026!):**
    For EVERY `n ≥ 1` and EVERY proper-4-AP-free subset `A ⊆ (ℤ/4ℤ)ⁿ`:
    `175ⁿ · |A| ≤ 3 · 696ⁿ` (`696/175 = 3.977142857… < 4 e^{-1/175} < 4 e^{-1/200}`)! -/
theorem karam_z4_sharper_exponential (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → Fin (2 ^ n) → Bool) (hA : Proper4APFreeZ4 n A) :
    175 ^ n * cardZ4 A ≤ 3 * 696 ^ n := by
  let q := (25 * n) / 56 + 1
  have hqn : q ≤ n := by omega
  have hcomb := karam_z4_combinatorial_bound n q hqn A hA
  -- Bound 1: 175^n * countPopLt n q ≤ 348^n (using d = q - 1 = (25*n)/56, a = 4, b = 5)!
  have hD_bound : 175 ^ n * countPopLt n q ≤ 348 ^ n := by
    let d := (25 * n) / 56
    have hqeq : countPopLt n q = countPopLe n d := by
      unfold countPopLt countPopLe
      apply countP_congr_pred; intro x _
      by_cases hx : popcount n x.val ≤ d
      · have hlt : popcount n x.val < q := by omega
        simp [hx, hlt]
      · have hlt : ¬(popcount n x.val < q) := by omega
        simp [hx, hlt]
    rw [hqeq]
    have hdn : d ≤ n := by omega
    have hch := chernoff_countPopLe n d 4 5 (by omega) hdn
    -- Raise to 56th power: countPopLe^56 * 4^(56d) * 5^(56(n-d)) ≤ 9^(56n)
    -- Since 56*d ≤ 25*n and 4 ≤ 5: 4^(25n) * 5^(31n) ≤ 4^(56d) * 5^(56(n-d))!
    have h56d : 56 * d ≤ 25 * n := Nat.mul_div_le (25 * n) 56
    have hmono : 4 ^ (25 * n) * 5 ^ (31 * n) ≤ 4 ^ (56 * d) * 5 ^ (56 * (n - d)) := by
      have h1 : 4 ^ (25 * n) = 4 ^ (56 * d) * 4 ^ (25 * n - 56 * d) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : 5 ^ (56 * (n - d)) = 5 ^ (25 * n - 56 * d) * 5 ^ (31 * n) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, h2, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    have hch56 : countPopLe n d ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n)) ≤ 9 ^ (56 * n) := by
      calc countPopLe n d ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n))
          ≤ countPopLe n d ^ 56 * (4 ^ (56 * d) * 5 ^ (56 * (n - d))) := Nat.mul_le_mul_left _ hmono
        _ = (countPopLe n d * (4 ^ d * 5 ^ (n - d))) ^ 56 := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d 56, Nat.mul_comm (n - d) 56]
        _ ≤ ((4 + 5) ^ n) ^ 56 := Nat.pow_le_pow_left hch 56
        _ = 9 ^ (56 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
    -- Multiply by 175^(56n) and apply karam_chernoff_nat_cert1^n!
    have hcert_n : (9 ^ 56 * 175 ^ 56) ^ n ≤ (348 ^ 56 * 5 ^ 31 * 4 ^ 25) ^ n :=
      Nat.pow_le_pow_left karam_chernoff_nat_cert1 n
    have hpow56 : (175 ^ n * countPopLe n d) ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n)) ≤
        (348 ^ n) ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n)) := by
      calc (175 ^ n * countPopLe n d) ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n))
          = 175 ^ (56 * n) * (countPopLe n d ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n))) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 56, Nat.mul_assoc]
        _ ≤ 175 ^ (56 * n) * 9 ^ (56 * n) := Nat.mul_le_mul_left _ hch56
        _ = (9 ^ 56 * 175 ^ 56) ^ n := by
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (348 ^ 56 * 5 ^ 31 * 4 ^ 25) ^ n := hcert_n
        _ = (348 ^ n) ^ 56 * (4 ^ (25 * n) * 5 ^ (31 * n)) := by
              rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
              rw [Nat.mul_comm 56 n, Nat.pow_mul 348 n 56, Nat.mul_assoc, Nat.mul_comm (5 ^ (31 * n))]
    have hpos : 0 < 4 ^ (25 * n) * 5 ^ (31 * n) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hcancel := Nat.le_of_mul_le_mul_right hpow56 hpos
    exact nat_le_of_pow_le_pow (by omega) hcancel
  -- Bound 2: 175^n * (if 2*q ≤ n then countPopLe n (n - 2*q)^2 else 0) ≤ 348^n!
  have hE_bound : 175 ^ n * (if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0) ≤ 348 ^ n := by
    by_cases h2q : 2 * q ≤ n
    · simp only [h2q, ite_true]
      let e := n - 2 * q
      have hen : e ≤ n := by omega
      have h28e : 28 * e ≤ 3 * n := by
        have hgt : 25 * n < 56 * q := by
          unfold q; have := Nat.lt_mul_div_succ (25 * n) (by omega : 0 < 56); omega
        omega
      have hch := chernoff_countPopLe n e 1 8 (by omega) hen
      -- countPopLe n e * 8^(n - e) ≤ 9^n ⇒ (countPopLe n e^2)^28 * 8^(50n) ≤ 9^(56n)!
      have h56e : 56 * (n - e) ≥ 50 * n := by omega
      have hmono : 8 ^ (50 * n) ≤ 8 ^ (56 * (n - e)) := Nat.pow_le_pow_right (by omega) h56e
      have hch56 : (countPopLe n e ^ 2) ^ 28 * 8 ^ (50 * n) ≤ 9 ^ (56 * n) := by
        calc (countPopLe n e ^ 2) ^ 28 * 8 ^ (50 * n)
            ≤ countPopLe n e ^ 56 * 8 ^ (56 * (n - e)) := by
                rw [← Nat.pow_mul]; exact Nat.mul_le_mul_left _ hmono
          _ = (countPopLe n e * (1 ^ e * 8 ^ (n - e))) ^ 56 := by
                simp only [Nat.one_pow, Nat.one_mul, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (n - e) 56]
          _ ≤ ((1 + 8) ^ n) ^ 56 := Nat.pow_le_pow_left hch 56
          _ = 9 ^ (56 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hcert_n : (9 ^ 56 * 175 ^ 28) ^ n ≤ (348 ^ 28 * 8 ^ 50) ^ n :=
        Nat.pow_le_pow_left karam_chernoff_nat_cert2 n
      have hpow28 : (175 ^ n * countPopLe n e ^ 2) ^ 28 * 8 ^ (50 * n) ≤
          (348 ^ n) ^ 28 * 8 ^ (50 * n) := by
        calc (175 ^ n * countPopLe n e ^ 2) ^ 28 * 8 ^ (50 * n)
            = 175 ^ (28 * n) * ((countPopLe n e ^ 2) ^ 28 * 8 ^ (50 * n)) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 28, Nat.mul_assoc]
          _ ≤ 175 ^ (28 * n) * 9 ^ (56 * n) := Nat.mul_le_mul_left _ hch56
          _ = (9 ^ 56 * 175 ^ 28) ^ n := by
                rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
          _ ≤ (348 ^ 28 * 8 ^ 50) ^ n := hcert_n
          _ = (348 ^ n) ^ 28 * 8 ^ (50 * n) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 28 n, Nat.pow_mul 348 n 28]
      have hpos : 0 < 8 ^ (50 * n) := Nat.pow_pos (by omega)
      exact nat_le_of_pow_le_pow (by omega) (Nat.le_of_mul_le_mul_right hpow28 hpos)
    · simp [h2q]
  -- Combine: 175^n * |A| ≤ 2^n * (2 * 348^n + 348^n) = 3 * 696^n!
  calc 175 ^ n * cardZ4 A
      ≤ 175 ^ n * (2 ^ n * (2 * countPopLt n q + (if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0))) :=
          Nat.mul_le_mul_left _ hcomb
    _ = 2 ^ n * (2 * (175 ^ n * countPopLt n q) +
          175 ^ n * (if 2 * q ≤ n then countPopLe n (n - 2 * q) ^ 2 else 0)) := by
          rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_left_comm (175 ^ n) 2]
    _ ≤ 2 ^ n * (2 * 348 ^ n + 348 ^ n) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hD_bound) hE_bound)
    _ = 3 * (2 * 348) ^ n := by
          rw [Nat.mul_pow]; have h3 : 2 * 348 ^ n + 348 ^ n = 3 * 348 ^ n := by omega
          rw [h3, Nat.mul_left_comm]
    _ = 3 * 696 ^ n := rfl

/-! ### Section 7: Universal Kneser–Fiber Dichotomy in `(ℤ/4ℤ)ⁿ` (Bridging Pillar 1 → Pillar 2!) -/

/-- Pigeonhole full-sumset lemma in `𝔽₂ⁿ`: if `|S| > 2^{n-1}`, then `S + S = 𝔽₂ⁿ`! -/
theorem f2_gt_half_sumset_full (n : Nat) (hn : 1 ≤ n) (S : Fin (2 ^ n) → Bool)
    (hS : 2 ^ (n - 1) < card S) :
    ∀ s : Fin (2 ^ n), sumset (f2Group n) S S s = true := by
  intro s
  let T := translate (f2Group n) S s
  have hT : card T = card S := card_translate (f2Group n) S s
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hinter : 0 < card (sinter S T) := by
    have hui := card_union_inter S T
    have hule := card_le_N (sunion S T)
    omega
  rcases (card_pos_iff _).mp hinter with ⟨x, hx⟩
  unfold sinter T translate at hx
  rw [Bool.and_eq_true] at hx
  exact (sumset_iff (f2Group n) S S s).mpr
    ⟨x, (f2Group n).sub x s, hx.1, hx.2, by
      apply Fin.ext; simp [f2Group, FinAbGroup.sub, ← Nat.xor_assoc, Nat.xor_self]⟩

/-- Pairing bound in `𝔽₂ⁿ`: if `s ≠ 0` and `s ∉ S + S`, then `2 * |S| ≤ 2ⁿ`! -/
theorem f2_avoid_nonzero_le_half (n : Nat) (S : Fin (2 ^ n) → Bool) (s : Fin (2 ^ n))
    (_hs : s.val ≠ 0) (hnot : sumset (f2Group n) S S s = false) :
    2 * card S ≤ 2 ^ n := by
  let T := translate (f2Group n) S s
  have hT : card T = card S := card_translate (f2Group n) S s
  have hdisj : ∀ x, !(S x && T x) = true := by
    intro x
    cases hsx : S x <;> cases htx : T x <;> try rfl
    exfalso
    unfold T translate at htx
    have hmem : sumset (f2Group n) S S s = true :=
      (sumset_iff (f2Group n) S S s).mpr
        ⟨x, (f2Group n).sub x s, hsx, htx, by
          apply Fin.ext; simp [f2Group, FinAbGroup.sub, ← Nat.xor_assoc, Nat.xor_self]⟩
    rw [hnot] at hmem; cases hmem
  have hcard := card_disjoint_union hdisj
  have hle := card_le_N (sunion S T)
  omega

/-- **DONAHUE KNESER–FIBER DICHOTOMY (`z4_kneser_fiber_dichotomy`):**
    For EVERY `n ≥ 1`, if a proper-4-AP-free set `A ⊆ (ℤ/4ℤ)ⁿ` has one heavy fiber `|A_{u₀}| > 2^{n-1}`,
    then EVERY OTHER fiber `u ≠ u₀` satisfies:
    (1) `(u ⊕ u₀) ∉ A_u + A_u`,
    (2) `|A_u| ≤ 2^{n-1}`,
    (3) Its Kneser stabilizer subspace `H_u = Stab(A_u + A_u) ≤ 𝔽₂ⁿ` (from Pillar 1!) satisfies
        `H_u ⊆ A_u + A_u`, `(u ⊕ u₀) ∉ H_u`, `|H_u| ∣ 2ⁿ`, `|H_u| ≤ 2^{n-1}`, and
        `|A_u + A_u| + |H_u| ≥ 2 |A_u|`! -/
theorem z4_kneser_fiber_dichotomy (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → Fin (2 ^ n) → Bool) (hA : Proper4APFreeZ4 n A)
    (u₀ : Fin (2 ^ n)) (hheavy : 2 ^ (n - 1) < card (A u₀))
    (u : Fin (2 ^ n)) (hne : u ≠ u₀) (hAu : nonempty (A u)) :
    let G := f2Group n
    let s : Fin (2 ^ n) := ⟨u.val ^^^ u₀.val, Nat.xor_lt_two_pow u.isLt u₀.isLt⟩
    let S := sumset G (A u) (A u)
    let H := stab G S
    S s = false ∧ 2 * card (A u) ≤ 2 ^ n ∧
    IsSubgroup G H ∧ subSet H S ∧ H s = false ∧ card H ∣ 2 ^ n ∧ card S + card H ≥ 2 * card (A u) := by
  intro G s S H
  have hsne : s.val ≠ 0 := fun h0 => hne (Fin.ext (xor_eq_zero_imp h0))
  have hfull := f2_gt_half_sumset_full n hn (A u₀) hheavy s
  have hS_not : S s = false := by
    cases hss : S s
    · rfl
    · exfalso
      rcases (sumset_iff G (A u) (A u) s).mp hss with ⟨v₁, v₁', hv1, hv1', hadd1⟩
      rcases (sumset_iff G (A u₀) (A u₀) s).mp hfull with ⟨v₂, v₂', hv2, hv2', hadd2⟩
      have h4 := hA u v₁ v₂ s hsne
      have hu' : (⟨u.val ^^^ s.val, Nat.xor_lt_two_pow u.isLt s.isLt⟩ : Fin (2 ^ n)) = u₀ := by
        apply Fin.ext; simp [s, ← Nat.xor_assoc, Nat.xor_self]
      have hv1eq : (⟨v₁.val ^^^ s.val, Nat.xor_lt_two_pow v₁.isLt s.isLt⟩ : Fin (2 ^ n)) = v₁' := by
        apply Fin.ext; dsimp only
        have h1 : v₁.val ^^^ v₁'.val = s.val := congrArg Fin.val hadd1
        rw [← h1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hv2eq : (⟨v₂.val ^^^ s.val, Nat.xor_lt_two_pow v₂.isLt s.isLt⟩ : Fin (2 ^ n)) = v₂' := by
        apply Fin.ext; dsimp only
        have h2 : v₂.val ^^^ v₂'.val = s.val := congrArg Fin.val hadd2
        rw [← h2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hu', hv1eq, hv2eq] at h4
      simp [hv1, hv1', hv2, hv2'] at h4
  have hhalf := f2_avoid_nonzero_le_half n (A u) s hsne hS_not
  rcases f2_sumset_kneser_dichotomy n (A u) hAu with ⟨hH, hHsubS, hdvd, hkneser⟩
  have hH_not : H s = false := by
    cases hhs : H s
    · rfl
    · exfalso
      have hmem : S s = true := hHsubS s hhs
      rw [hS_not] at hmem; cases hmem
  exact ⟨hS_not, hhalf, hH, hHsubS, hH_not, hdvd, hkneser⟩

/-! ### Section 8: Exact Closure of Dossier Q13 (`r₄((ℤ/4ℤ)⁴) = 128`) & Extremal Rigidity! -/

/-- Explicit 16-hyperplane 128-point proper-4-AP-free witness in `(ℤ/4ℤ)⁴`. -/
def z4_4_dual (u : Fin 16) : Nat :=
  match u.val with
  | 0 | 1 => 11
  | 2 | 3 => 5
  | 4 | 5 => 7
  | 6 | 7 => 1
  | 8 | 9 => 3
  | 10 | 11 => 9
  | 12 | 13 => 13
  | _ => 15

def z4_4_witness (u v : Fin 16) : Bool := !(dotBits 4 (z4_4_dual u) v.val)

theorem z4_4_witness_card : cardZ4 (n := 4) z4_4_witness = 128 := by decide +kernel

theorem z4_4_witness_proper4APFree : Proper4APFreeZ4 4 z4_4_witness := by
  have hcheck : (List.finRange 16).all (fun u =>
      (List.finRange 16).all (fun w =>
        u == w || dotBits 4 (z4_4_dual u) (u.val ^^^ w.val) || dotBits 4 (z4_4_dual w) (u.val ^^^ w.val))) = true := by
    decide +kernel
  intro u v₁ v₂ s hsne
  let u' : Fin (2 ^ 4) := ⟨u.val ^^^ s.val, Nat.xor_lt_two_pow u.isLt s.isLt⟩
  let v₁' : Fin (2 ^ 4) := ⟨v₁.val ^^^ s.val, Nat.xor_lt_two_pow v₁.isLt s.isLt⟩
  let v₂' : Fin (2 ^ 4) := ⟨v₂.val ^^^ s.val, Nat.xor_lt_two_pow v₂.isLt s.isLt⟩
  have hne : u ≠ u' := by
    intro heq
    have : u.val = u.val ^^^ s.val := congrArg Fin.val heq
    have : s.val = 0 := by
      have h1 := congrArg (fun x => u.val ^^^ x) this
      simp only [Nat.xor_self, ← Nat.xor_assoc, Nat.zero_xor] at h1
      exact h1.symm
    exact hsne this
  have hmem := List.all_eq_true.mp (List.all_eq_true.mp hcheck u (List.mem_finRange u)) u' (List.mem_finRange u')
  have hseq : u.val ^^^ u'.val = s.val := by
    simp only [u', ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [beq_false_of_ne hne, hseq] at hmem
  simp only [Bool.false_or, Bool.or_eq_true] at hmem
  dsimp only
  rcases hmem with hd1 | hd2
  · cases h1 : z4_4_witness u v₁
    · rfl
    · have h2 : z4_4_witness u v₁' = false := by
        unfold z4_4_witness at h1 ⊢
        have hdb : dotBits 4 (z4_4_dual u) v₁.val = false := by
          cases hd : dotBits 4 (z4_4_dual u) v₁.val
          · rfl
          · rw [hd] at h1; cases h1
        have hv1v : v₁'.val = v₁.val ^^^ s.val := rfl
        rw [hv1v, dotBits_xor_right, hdb, hd1]; rfl
      change (!decide ((true && z4_4_witness u v₁' && z4_4_witness u' v₂ && z4_4_witness u' v₂') = true)) = true
      rw [h2]; rfl
  · cases h3 : z4_4_witness u' v₂
    · simp
    · have h4 : z4_4_witness u' v₂' = false := by
        unfold z4_4_witness at h3 ⊢
        have hdb : dotBits 4 (z4_4_dual u') v₂.val = false := by
          cases hd : dotBits 4 (z4_4_dual u') v₂.val
          · rfl
          · rw [hd] at h3; cases h3
        have hv2v : v₂'.val = v₂.val ^^^ s.val := rfl
        rw [hv2v, dotBits_xor_right, hdb, hd2]; rfl
      change (!decide ((z4_4_witness u v₁ && z4_4_witness u v₁' && true && z4_4_witness u' v₂') = true)) = true
      rw [h4]; simp

/-- O(1) bitwise dot product on `𝔽₂⁴`, O(1) 4-bit popcount, and O(1) hyperplane/availability masks! -/
def dot4 (a b : Nat) : Bool :=
  let c := a &&& b
  (((c &&& 1) ^^^ ((c >>> 1) &&& 1) ^^^ ((c >>> 2) &&& 1) ^^^ ((c >>> 3) &&& 1)) == 1)

def pop4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def pop16 (m : Nat) : Nat :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15) + pop4 ((m >>> 12) &&& 15)

def hypMask16 : Nat → Nat
  | 1 => 21845 | 3 => 39321 | 5 => 42405 | 7 => 26985
  | 9 => 43605 | 11 => 26265 | 13 => 23205 | 15 => 38505
  | _ => 0

def availMask4 : Nat → Nat
  | 1 => 43690 | 2 => 52428 | 3 => 26214 | 4 => 61680
  | 5 => 23130 | 6 => 15420 | 7 => 38550 | 8 => 65280
  | 9 => 21930 | 10 => 13260 | 11 => 39270 | 12 => 4080
  | 13 => 42330 | 14 => 49980 | 15 => 27030 | _ => 0

def compatMask4 (u l1 w : Nat) : Nat :=
  let s := u ^^^ w
  if dot4 l1 s then availMask4 w else availMask4 w &&& availMask4 s

theorem dot4_eq_dotBits :
    (List.range 16).all (fun a => (List.range 16).all (fun b => dot4 a b == dotBits 4 a b)) = true := by
  decide +kernel

/-- **PURE-KERNEL FAST `𝔽₂⁴` SUBSPACE-COVER CHECKER (INCREMENTAL SUMSET + BRANCH PRUNING!):**
    Verifies in `< 0.1s` in pure kernel that EVERY `S ⊆ 𝔽₂⁴` with `|S| ≥ 6` and `1 ∉ S + S`
    has `l⊥ ⊆ S + S` for some odd `l ∈ {1,3,5,7,9,11,13,15}`! -/
def addElemMask (x : Nat) (elems : List Nat) (em : Nat) : Nat :=
  elems.foldl (fun acc e => acc ||| (1 <<< (x ^^^ e))) (em ||| 1)

def checkAvoid1Fast : Nat → Nat → List Nat → Nat → Bool
  | 0, cnt, _, em =>
      decide (cnt < 6) ||
      ([1, 3, 5, 7, 9, 11, 13, 15]).any (fun l =>
        let hm := hypMask16 l
        (em &&& hm) == hm)
  | k + 1, cnt, elems, em =>
      if cnt + (k + 1) < 6 then true
      else
        checkAvoid1Fast k cnt elems em &&
        checkAvoid1Fast k (cnt + 1) ((2 * k) :: elems) (addElemMask (2 * k) elems em) &&
        checkAvoid1Fast k (cnt + 1) ((2 * k + 1) :: elems) (addElemMask (2 * k + 1) elems em)

theorem checkAvoid1Fast_true : checkAvoid1Fast 8 0 [] 0 = true := by decide +kernel

/-- Explicit `GL₄(𝔽₂)` transitivity: for any `u₀ ≠ 0` and `l₀` with `dotBits 4 l₀ u₀ = true`,
    construct an invertible linear map `minv` (4 columns) and its adjoint `mstar` sending `1 ↦ u₀`, `l₀ ↦ 1`! -/
def linApply4 (cols : Nat) (x : Nat) : Nat :=
  let c0 := cols &&& 15
  let c1 := (cols >>> 4) &&& 15
  let c2 := (cols >>> 8) &&& 15
  let c3 := (cols >>> 12) &&& 15
  (if x &&& 1 == 1 then c0 else 0) ^^^
  (if x &&& 2 == 2 then c1 else 0) ^^^
  (if x &&& 4 == 4 then c2 else 0) ^^^
  (if x &&& 8 == 8 then c3 else 0)

def findGL4Pair (u₀ l₀ : Nat) : Nat × Nat :=
  let perp := (List.range 16).filter (fun x => x != 0 && !dot4 l₀ x)
  let rec find3 (L : List Nat) : Nat :=
    match L with
    | [] => 0
    | v1 :: r1 =>
      match r1.findSome? (fun v2 =>
        r1.findSome? (fun v3 =>
          if v2 != v1 && v3 != v1 && v3 != v2 && v3 != (v1 ^^^ v2) then
            some (u₀ + 16 * v1 + 256 * v2 + 4096 * v3)
          else none)) with
      | some cols => cols
      | none => find3 r1
  let minvCols := find3 perp
  let mstarCols :=
    (List.range 4).foldl (fun acc j =>
      let colj := (List.range 4).foldl (fun c i =>
        let bit := (((minvCols >>> (4 * i)) &&& 15) >>> j) &&& 1
        c ||| (bit <<< i)) 0
      acc ||| (colj <<< (4 * j))) 0
  (minvCols, mstarCols)

def checkAllGL4 : Bool :=
  (List.range 16).all (fun u₀ =>
    (List.range 16).all (fun l₀ =>
      if u₀ == 0 || !dot4 l₀ u₀ then true
      else
        let (minv, mstar) := findGL4Pair u₀ l₀
        linApply4 minv 1 == u₀ &&
        linApply4 mstar l₀ == 1 &&
        (List.range 16).all (fun x =>
          (List.range 16).all (fun y =>
            linApply4 minv (x ^^^ y) == (linApply4 minv x ^^^ linApply4 minv y) &&
            dot4 (linApply4 mstar x) y == dot4 x (linApply4 minv y))) &&
        (List.range 16).all (fun x => x == 0 || linApply4 minv x != 0)))

theorem checkAllGL4_true : checkAllGL4 = true := by decide +kernel

/-- **PURE-KERNEL FAST 923-NODE MRV BRANCH-AND-BOUND REFUTER FOR `k = 13` HYPERPLANES!**
    Stores `(u, domMask)` pairs eagerly in `rem : List (Nat × Nat)` with O(1) `compatMask4`! -/
def pickMRVPair : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | [p] => p
  | p :: t =>
    let best := pickMRVPair t
    if pop16 p.2 ≤ pop16 best.2 then p else best

theorem pickMRVPair_mem (L : List (Nat × Nat)) (hne : L ≠ []) : pickMRVPair L ∈ L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p t ih =>
    cases t with
    | nil => simp [pickMRVPair]
    | cons q qs =>
      unfold pickMRVPair
      by_cases hle : pop16 p.2 ≤ pop16 (pickMRVPair (q :: qs)).2
      · simp only [hle, ite_true]; exact List.mem_cons_self ..
      · simp only [hle, ite_false]; exact List.mem_cons_of_mem p (ih (by simp))

def bnbPairs13 (fuel : Nat) (rem : List (Nat × Nat)) (skipLeft : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    let forced := rem.countP (fun p => p.2 == 0)
    if skipLeft < forced then false
    else
      let sl := skipLeft - forced
      let curRem := rem.filter (fun p => !(p.2 == 0))
      match curRem with
      | [] => true
      | _ :: _ =>
        let best := pickMRVPair curRem
        let bestU := best.1
        let dm := best.2
        let nextRem := curRem.filter (fun p => p.1 != bestU)
        let anyL := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l =>
          if (dm >>> l) &&& 1 == 1 then
            let updRem := nextRem.map (fun p => (p.1, p.2 &&& compatMask4 bestU l p.1))
            bnbPairs13 fuel' updRem sl
          else false)
        if anyL then true
        else if sl > 0 then bnbPairs13 fuel' nextRem (sl - 1)
        else false

def initPairs13 : List (Nat × Nat) :=
  ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).map (fun w =>
    (w, availMask4 w &&& compatMask4 1 1 w))

theorem bnbPairs13_unsat : bnbPairs13 20 initPairs13 2 = false := by decide +kernel

/-- Validity invariant for a partial compatible hyperplane assignment over eager `(u, dom)` pairs. -/
def ValidExtP (rem : List (Nat × Nat)) (skipLeft : Nat) (assign : Nat → Option Nat) : Prop :=
  (rem.map Prod.fst).Nodup ∧
  (rem.countP (fun p => decide (assign p.1 = none)) ≤ skipLeft) ∧
  (∀ p ∈ rem, ∀ l, assign p.1 = some l → 1 ≤ l ∧ l < 16 ∧ ((p.2 >>> l) &&& 1 == 1)) ∧
  (∀ p ∈ rem, ∀ q ∈ rem, p.1 ≠ q.1 → ∀ l1 l2,
    assign p.1 = some l1 → assign q.1 = some l2 → ((compatMask4 p.1 l1 q.1 >>> l2) &&& 1 == 1))

theorem bnbPairs13_sound (fuel : Nat) :
    ∀ (rem : List (Nat × Nat)) (skipLeft : Nat) (assign : Nat → Option Nat),
      ValidExtP rem skipLeft assign →
      bnbPairs13 fuel rem skipLeft = true := by
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel' ih =>
    intro rem skipLeft assign ⟨hnd, hskip, hdom, hcomp⟩
    unfold bnbPairs13
    let forced := rem.countP (fun p => p.2 == 0)
    have hnone_zero : ∀ p ∈ rem, p.2 == 0 → assign p.1 = none := by
      intro p hp h0
      cases ha : assign p.1 with
      | none => rfl
      | some l =>
        exfalso
        have ⟨_, _, hbit⟩ := hdom p hp l ha
        have hz : p.2 = 0 := beq_iff_eq.mp h0
        rw [hz] at hbit; simp at hbit
    have hsplit_cnt : ∀ (L : List (Nat × Nat)), (∀ p ∈ L, p.2 == 0 → assign p.1 = none) →
        L.countP (fun p => decide (assign p.1 = none)) =
        L.countP (fun p => p.2 == 0) +
        (L.filter (fun p => !(p.2 == 0))).countP (fun p => decide (assign p.1 = none)) := by
      intro L hL; induction L with
      | nil => simp
      | cons a t iht =>
        have hrec := iht (fun p hp => hL p (List.mem_cons_of_mem a hp))
        simp only [List.countP_cons, List.filter_cons]
        cases h0 : (a.2 == 0)
        · simp only [Bool.not_false, Bool.false_eq_true, ite_false]
          by_cases ha : assign a.1 = none <;> simp [ha] <;> omega
        · have hna := hL a (List.mem_cons_self ..) h0
          simp [hna]; omega
    have hpart := hsplit_cnt rem hnone_zero
    have hnot_lt : ¬(skipLeft < rem.countP (fun p => p.2 == 0)) := by omega
    dsimp only
    simp only [hnot_lt, ite_false]
    let sl := skipLeft - forced
    let curRem := rem.filter (fun p => !(p.2 == 0))
    have hfilt_nd : ∀ (L : List (Nat × Nat)) (P : Nat × Nat → Bool),
        (L.map Prod.fst).Nodup → ((L.filter P).map Prod.fst).Nodup := by
      intro L P hL; induction L with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.nodup_cons] at hL
        simp only [List.filter_cons]
        cases hpa : P a
        · simp only [Bool.false_eq_true, ite_false]; exact iht hL.2
        · simp only [ite_true, List.map_cons, List.nodup_cons]
          refine ⟨?_, iht hL.2⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hqf, hqe⟩
          exact hL.1 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hqf).1, hqe⟩)
    have hcur_nd : (curRem.map Prod.fst).Nodup := hfilt_nd rem _ hnd
    have hcur_sub : ∀ p ∈ curRem, p ∈ rem := fun p hp => (List.mem_filter.mp hp).1
    have hcur_skip : curRem.countP (fun p => decide (assign p.1 = none)) ≤ sl := by
      change (rem.filter (fun p => !(p.2 == 0))).countP (fun p => decide (assign p.1 = none)) ≤
        skipLeft - rem.countP (fun p => p.2 == 0)
      omega
    cases hcur_eq : rem.filter (fun p => !(p.2 == 0)) with
    | nil => rfl
    | cons c cs =>
      have hcur_ne : curRem ≠ [] := by change rem.filter (fun p => !(p.2 == 0)) ≠ []; rw [hcur_eq]; simp
      let best := pickMRVPair curRem
      have hbest_mem : best ∈ curRem := pickMRVPair_mem curRem hcur_ne
      let nextRem := curRem.filter (fun p => p.1 != best.1)
      have hnext_nd : (nextRem.map Prod.fst).Nodup := hfilt_nd curRem _ hcur_nd
      have hnext_sub : ∀ p ∈ nextRem, p ∈ curRem ∧ p.1 ≠ best.1 := by
        intro p hp; unfold nextRem at hp; rw [List.mem_filter] at hp
        exact ⟨hp.1, by intro heq; rw [heq] at hp; simp at hp⟩
      have hbest_split : curRem.countP (fun p => decide (assign p.1 = none)) =
          (if assign best.1 = none then 1 else 0) + nextRem.countP (fun p => decide (assign p.1 = none)) := by
        have haux : ∀ (L : List (Nat × Nat)), (L.map Prod.fst).Nodup → best ∈ L →
            L.countP (fun p => decide (assign p.1 = none)) =
            (if assign best.1 = none then 1 else 0) +
            (L.filter (fun p => p.1 != best.1)).countP (fun p => decide (assign p.1 = none)) := by
          intro L hndL hmemL; induction L with
          | nil => cases hmemL
          | cons a t iht =>
            simp only [List.map_cons, List.nodup_cons] at hndL
            simp only [List.countP_cons, List.filter_cons]
            by_cases hab : a.1 = best.1
            · have hfilt : t.filter (fun p => p.1 != best.1) = t := by
                rw [List.filter_eq_self]; intro p hp
                have hne : p.1 ≠ best.1 := fun h => hndL.1 (List.mem_map.mpr ⟨p, hp, h.trans hab.symm⟩)
                simp [bne_iff_ne, hne]
              simp only [hab, bne_self_eq_false, hfilt]
              by_cases ha : assign best.1 = none <;> simp [ha] <;> omega
            · have hmemt : best ∈ t := by
                rcases List.mem_cons.mp hmemL with heq | ht
                · exfalso; exact hab (congrArg Prod.fst heq.symm)
                · exact ht
              have hrec := iht hndL.2 hmemt
              have hne_b : (a.1 != best.1) = true := by simp [bne_iff_ne, hab]
              rw [hne_b]; simp only [ite_true, List.countP_cons]
              by_cases ha : assign a.1 = none <;> simp [ha] <;> omega
        exact haux curRem hcur_nd hbest_mem
      have hgoal_eq : (match curRem with
          | [] => true
          | _ :: _ =>
            let best := pickMRVPair curRem
            let bestU := best.1
            let dm := best.2
            let nextRem := curRem.filter (fun p => p.1 != bestU)
            let anyL := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l =>
              if (dm >>> l) &&& 1 == 1 then
                let updRem := nextRem.map (fun p => (p.1, p.2 &&& compatMask4 bestU l p.1))
                bnbPairs13 fuel' updRem sl
              else false)
            if anyL then true
            else if sl > 0 then bnbPairs13 fuel' nextRem (sl - 1)
            else false) = true →
          (if ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l =>
            if ((pickMRVPair (c :: cs)).2 >>> l) &&& 1 == 1 then
              bnbPairs13 fuel' (((c :: cs).filter (fun p => p.1 != (pickMRVPair (c :: cs)).1)).map
                (fun p => (p.1, p.2 &&& compatMask4 (pickMRVPair (c :: cs)).1 l p.1))) sl
            else false) = true then true
          else if sl > 0 then bnbPairs13 fuel' ((c :: cs).filter (fun p => p.1 != (pickMRVPair (c :: cs)).1)) (sl - 1)
          else false) = true := by
        have hc : curRem = c :: cs := hcur_eq
        rw [hc]; exact fun h => h
      apply hgoal_eq
      have hc : curRem = c :: cs := hcur_eq
      rw [hc]
      cases hba : assign best.1 with
      | some l =>
        have ⟨hl1, hl16, hbit_l⟩ := hdom best (hcur_sub best hbest_mem) l hba
        have hlmem : l ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat) := by
          have hall : (List.range 16).all (fun x => decide (x = 0) || decide (x ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat))) = true := by
            decide +kernel
          have hm := List.all_eq_true.mp hall l (List.mem_range.mpr hl16)
          have hne0 : decide (l = 0) = false := by rw [decide_eq_false_iff_not]; omega
          rw [hne0, Bool.false_or] at hm; exact of_decide_eq_true hm
        have hany : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l' =>
            if (best.2 >>> l') &&& 1 == 1 then
              bnbPairs13 fuel' (nextRem.map (fun p => (p.1, p.2 &&& compatMask4 best.1 l' p.1))) sl
            else false) = true := by
          rw [List.any_eq_true]
          refine ⟨l, hlmem, ?_⟩
          simp only [hbit_l, ite_true]
          apply ih (nextRem.map (fun p => (p.1, p.2 &&& compatMask4 best.1 l p.1))) sl assign
          have hfst : ((nextRem.map (fun p => (p.1, p.2 &&& compatMask4 best.1 l p.1))).map Prod.fst) = nextRem.map Prod.fst := by
            rw [List.map_map]; rfl
          refine ⟨by rw [hfst]; exact hnext_nd, ?_, ?_, ?_⟩
          · rw [List.countP_map]
            rw [hba] at hbest_split; simp at hbest_split
            have hce : nextRem.countP ((fun p : Nat × Nat => decide (assign p.1 = none)) ∘
                (fun p => (p.1, p.2 &&& compatMask4 best.1 l p.1))) =
                nextRem.countP (fun p => decide (assign p.1 = none)) := rfl
            rw [hce]; omega
          · intro q hq l2 hql2
            rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
            have ⟨hpcur, hpne⟩ := hnext_sub p hp
            have ⟨h1, h2, h3⟩ := hdom p (hcur_sub p hpcur) l2 hql2
            have h4 := hcomp best (hcur_sub best hbest_mem) p (hcur_sub p hpcur) hpne.symm l l2 hba hql2
            refine ⟨h1, h2, ?_⟩
            have htest : ∀ a b c : Nat, (((a &&& b) >>> c) &&& 1 == 1) =
                (((a >>> c) &&& 1 == 1) && ((b >>> c) &&& 1 == 1)) := by
              intro a b c
              have ht : ∀ x y : Nat, ((x >>> y) &&& 1 == 1) = x.testBit y := by
                intro x y; simp [Nat.testBit, Nat.and_one_is_mod]
              rw [ht, ht, ht, Nat.testBit_and]
            dsimp only; rw [htest, h3, h4]; rfl
          · intro p hp q hq hne l1 l2 hp1 hq2
            rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
            rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
            exact hcomp p' (hcur_sub p' (hnext_sub p' hp').1) q' (hcur_sub q' (hnext_sub q' hq').1) hne l1 l2 hp1 hq2
        have hany' : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l' =>
            if ((pickMRVPair (c :: cs)).2 >>> l') &&& 1 == 1 then
              bnbPairs13 fuel' (((c :: cs).filter (fun p => p.1 != (pickMRVPair (c :: cs)).1)).map
                (fun p => (p.1, p.2 &&& compatMask4 (pickMRVPair (c :: cs)).1 l' p.1))) sl
            else false) = true := by
          change ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l' =>
            if (best.2 >>> l') &&& 1 == 1 then
              bnbPairs13 fuel' (nextRem.map (fun p => (p.1, p.2 &&& compatMask4 best.1 l' p.1))) sl
            else false) = true at hany
          rw [← hc]; exact hany
        dsimp only; simp only [hany', ite_true]
      | none =>
        rw [hba] at hbest_split; simp only [ite_true] at hbest_split
        have hsl_pos : sl > 0 := by omega
        have hrec := ih nextRem (sl - 1) assign ⟨hnext_nd, by omega,
          fun p hp => hdom p (hcur_sub p (hnext_sub p hp).1),
          fun p hp q hq => hcomp p (hcur_sub p (hnext_sub p hp).1) q (hcur_sub q (hnext_sub q hq).1)⟩
        have hrec' : bnbPairs13 fuel' ((c :: cs).filter (fun p => p.1 != (pickMRVPair (c :: cs)).1)) (sl - 1) = true := by
          rw [← hc]; exact hrec
        dsimp only
        by_cases hany : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).any (fun l' =>
            if ((pickMRVPair (c :: cs)).2 >>> l') &&& 1 == 1 then
              bnbPairs13 fuel' (((c :: cs).filter (fun p => p.1 != (pickMRVPair (c :: cs)).1)).map
                (fun p => (p.1, p.2 &&& compatMask4 (pickMRVPair (c :: cs)).1 l' p.1))) sl
            else false) = true
        · simp only [hany, ite_true]
        · simp only [hany, hsl_pos, ite_true]; exact hrec'

/-- Bitmask helper for `availMask4` and `compatMask4`. -/
theorem availMask4_bit :
    (List.range 16).all (fun u =>
      (List.range 16).all (fun l =>
        ((availMask4 u >>> l) &&& 1 == 1) == (l != 0 && dotBits 4 l u))) = true := by
  decide +kernel

theorem compatMask4_bit :
    (List.range 16).all (fun u =>
      (List.range 16).all (fun l1 =>
        (List.range 16).all (fun w =>
          (List.range 16).all (fun l2 =>
            ((compatMask4 u l1 w >>> l2) &&& 1 == 1) ==
            (l2 != 0 && dotBits 4 l2 w && (dotBits 4 l1 (u ^^^ w) || dotBits 4 l2 (u ^^^ w))))))) = true := by
  decide +kernel

theorem hypMask16_bits :
    ([1, 3, 5, 7, 9, 11, 13, 15]).all (fun l =>
      (List.range 16).all (fun x =>
        ((hypMask16 l >>> x) &&& 1 == 1) == !dotBits 4 l x)) = true := by decide +kernel

/-- Soundness of `checkAvoid1Fast`: returns an odd `l` with `l⊥ ⊆ S + S` for any `|S| ≥ 6` avoiding `1`! -/
theorem checkAvoid1Fast_sound (S : Fin 16 → Bool)
    (hexcl : ∀ k : Nat, (hk : 2 * k + 1 < 16) → !(S ⟨2 * k, by omega⟩ && S ⟨2 * k + 1, hk⟩) = true) :
    ∀ (k cnt : Nat) (elems : List Nat) (em : Nat), k ≤ 8 →
      (∀ e ∈ elems, ∃ he : e < 16, S ⟨e, he⟩ = true) →
      (∀ x : Fin 16, ((em >>> x.val) &&& 1 == 1) = true → sumset (f2Group 4) S S x = true) →
      cnt + (List.range (2 * k)).countP (fun i => if hi : i < 16 then S ⟨i, hi⟩ else false) = card S →
      checkAvoid1Fast k cnt elems em = true →
      (card S < 6 ∨ ∃ l ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List Nat),
        ∀ x : Fin 16, dotBits 4 l x.val = false → sumset (f2Group 4) S S x = true) := by
  intro k
  induction k with
  | zero =>
    intro cnt elems em _ _ hem hcnt hchk
    simp only [Nat.mul_zero, List.range_zero, List.countP_nil, Nat.add_zero] at hcnt
    unfold checkAvoid1Fast at hchk
    rw [hcnt, Bool.or_eq_true] at hchk
    rcases hchk with hlt | hany
    · left; exact of_decide_eq_true hlt
    · right
      rw [List.any_eq_true] at hany
      rcases hany with ⟨l, hlmem, hsub⟩
      refine ⟨l, hlmem, ?_⟩
      intro x hdot0
      have hhm_bit : ((hypMask16 l >>> x.val) &&& 1 == 1) = true := by
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hypMask16_bits l hlmem) x.val (List.mem_range.mpr x.isLt)
        rw [beq_iff_eq.mp h1, hdot0]; rfl
      have hem_eq : em &&& hypMask16 l = hypMask16 l := beq_iff_eq.mp hsub
      have hem_bit : ((em >>> x.val) &&& 1 == 1) = true := by
        have ht : ∀ a b : Nat, ((a >>> b) &&& 1 == 1) = a.testBit b := fun a b => by
          simp [Nat.testBit, Nat.and_one_is_mod]
        rw [ht] at hhm_bit ⊢
        rw [← hem_eq, Nat.testBit_and, Bool.and_eq_true] at hhm_bit
        exact hhm_bit.1
      exact hem x hem_bit
  | succ k ih =>
    intro cnt elems em hk helems hem hcnt hchk
    have hk0 : 2 * k < 16 := by omega
    have hk1 : 2 * k + 1 < 16 := by omega
    -- Count in range (2*(k+1)) splits as range (2*k) + (if S (2k) then 1) + (if S (2k+1) then 1), which is ≤ k+1!
    have hrem_le : (List.range (2 * (k + 1))).countP (fun i => if hi : i < 16 then S ⟨i, hi⟩ else false) ≤ k + 1 := by
      have haux : ∀ j, j ≤ 8 →
          (List.range (2 * j)).countP (fun i => if hi : i < 16 then S ⟨i, hi⟩ else false) ≤ j := by
        intro j; induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [h2, List.range_succ, List.range_succ, List.countP_append, List.countP_append]
          simp only [List.countP_cons, List.countP_nil]
          have hj0 : 2 * j < 16 := by omega
          have hj1 : 2 * j + 1 < 16 := by omega
          have hex := hexcl j hj1
          have hrec := ihj (by omega)
          simp only [hj0, hj1, dite_true]
          cases h0 : S ⟨2 * j, hj0⟩ <;> cases h1 : S ⟨2 * j + 1, hj1⟩ <;> simp_all <;> omega
      exact haux (k + 1) hk
    unfold checkAvoid1Fast at hchk
    by_cases hprune : cnt + (k + 1) < 6
    · left; omega
    · simp only [hprune, ite_false, Bool.and_eq_true] at hchk
      -- Helper: addElemMask x preserves hem whenever S x = true!
      have hadd_inv : ∀ (x : Nat) (hx : x < 16), S ⟨x, hx⟩ = true →
          ∀ y : Fin 16, ((addElemMask x elems em >>> y.val) &&& 1 == 1) = true →
            sumset (f2Group 4) S S y = true := by
        intro x hx hSx y hy
        have hbit_or : ∀ (acc z : Nat),
            (((acc ||| (1 <<< z)) >>> y.val) &&& 1 == 1) = true →
            (((acc >>> y.val) &&& 1 == 1) = true ∨ y.val = z) := by
          intro acc z h
          have ht : ∀ a b : Nat, ((a >>> b) &&& 1 == 1) = a.testBit b := fun a b => by
            simp [Nat.testBit, Nat.and_one_is_mod]
          rw [ht, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at h
          rcases h with h1 | h2
          · left; rw [ht]; exact h1
          · right
            rw [Bool.and_eq_true] at h2
            have hle : z ≤ y.val := of_decide_eq_true h2.1
            cases hdiff : y.val - z with
            | zero => omega
            | succ d =>
              rw [hdiff] at h2
              have htb : (1 : Nat).testBit (d + 1) = false := by
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
                have h2p : 2 ≤ 2 ^ (d + 1) := by
                  have := Nat.one_le_two_pow (n := d); rw [Nat.pow_succ]; omega
                rw [Nat.div_eq_of_lt (by omega)]; rfl
              rw [htb] at h2; cases h2.2
        have hbase : (((em ||| 1) >>> y.val) &&& 1 == 1) = true → sumset (f2Group 4) S S y = true := by
          intro h
          have h1 : 1 = 1 <<< 0 := rfl
          rw [h1] at h
          rcases hbit_or em 0 h with hprev | hy0
          · exact hem y hprev
          · exact (sumset_iff (f2Group 4) S S y).mpr
              ⟨⟨x, hx⟩, ⟨x, hx⟩, hSx, hSx, Fin.ext (by simp [f2Group, Nat.xor_self, hy0])⟩
        have hfold : ∀ (L : List Nat) (acc : Nat),
            (∀ e ∈ L, ∃ he : e < 16, S ⟨e, he⟩ = true) →
            ((((acc >>> y.val) &&& 1 == 1) = true → sumset (f2Group 4) S S y = true)) →
            (((L.foldl (fun a e => a ||| (1 <<< (x ^^^ e))) acc >>> y.val) &&& 1 == 1) = true →
              sumset (f2Group 4) S S y = true) := by
          intro L; induction L with
          | nil => intro acc _ hacc h; exact hacc h
          | cons e t iht =>
            intro acc hL hacc h
            simp only [List.foldl_cons] at h
            apply iht _ (fun z hz => hL z (List.mem_cons_of_mem e hz)) _ h
            intro hstep
            rcases hbit_or acc (x ^^^ e) hstep with hprev | heq
            · exact hacc hprev
            · rcases hL e (List.mem_cons_self ..) with ⟨he, hSe⟩
              exact (sumset_iff (f2Group 4) S S y).mpr
                ⟨⟨x, hx⟩, ⟨e, he⟩, hSx, hSe, Fin.ext (by simp [f2Group, heq])⟩
        exact hfold elems (em ||| 1) helems hbase hy
      -- Split range (2*(k+1)) into range (2*k) + {2k, 2k+1}:
      have hcnt_split : (List.range (2 * (k + 1))).countP (fun i => if hi : i < 16 then S ⟨i, hi⟩ else false) =
          (List.range (2 * k)).countP (fun i => if hi : i < 16 then S ⟨i, hi⟩ else false) +
          (if S ⟨2 * k, hk0⟩ then 1 else 0) + (if S ⟨2 * k + 1, hk1⟩ then 1 else 0) := by
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, List.range_succ, List.range_succ, List.countP_append, List.countP_append]
        simp only [List.countP_cons, List.countP_nil, hk0, hk1, dite_true]
        cases S ⟨2 * k, hk0⟩ <;> cases S ⟨2 * k + 1, hk1⟩ <;> simp <;> omega
      have hex := hexcl k hk1
      cases h0 : S ⟨2 * k, hk0⟩
      · cases h1 : S ⟨2 * k + 1, hk1⟩
        · rw [h0, h1] at hcnt_split; simp at hcnt_split
          exact ih cnt elems em (by omega) helems hem (by omega) hchk.1.1
        · rw [h0, h1] at hcnt_split; simp at hcnt_split
          exact ih (cnt + 1) ((2 * k + 1) :: elems) (addElemMask (2 * k + 1) elems em) (by omega)
            (fun e he => by
              rcases List.mem_cons.mp he with rfl | ht
              · exact ⟨hk1, h1⟩
              · exact helems e ht)
            (hadd_inv (2 * k + 1) hk1 h1) (by omega) hchk.2
      · cases h1 : S ⟨2 * k + 1, hk1⟩
        · rw [h0, h1] at hcnt_split; simp at hcnt_split
          exact ih (cnt + 1) ((2 * k) :: elems) (addElemMask (2 * k) elems em) (by omega)
            (fun e he => by
              rcases List.mem_cons.mp he with rfl | ht
              · exact ⟨hk0, h0⟩
              · exact helems e ht)
            (hadd_inv (2 * k) hk0 h0) (by omega) hchk.1.2
        · rw [h0, h1] at hex; simp at hex

/-- Bridge: any `S : Fin 16 → Bool` with `|S| ≥ 6` and `1 ∉ S + S` has `∃ l ∈ {1..15}`
    with `dotBits 4 l 1 = true` and `∀ x, dotBits 4 l x = false → sumset (f2Group 4) S S x = true`! -/
theorem f2_4_subspace_cover_at_1 (S : Fin 16 → Bool)
    (hcard : 6 ≤ card S) (hnot1 : sumset (f2Group 4) S S ⟨1, by omega⟩ = false) :
    ∃ l : Nat, 1 ≤ l ∧ l < 16 ∧ dotBits 4 l 1 = true ∧
      ∀ x : Fin 16, dotBits 4 l x.val = false → sumset (f2Group 4) S S x = true := by
  have hpair_excl : ∀ k : Nat, (hk : 2 * k + 1 < 16) →
      !(S ⟨2 * k, by omega⟩ && S ⟨2 * k + 1, hk⟩) = true := by
    intro k hk
    cases h0 : S ⟨2 * k, by omega⟩ <;> cases h1 : S ⟨2 * k + 1, hk⟩ <;> try rfl
    exfalso
    have hxor : (2 * k) ^^^ (2 * k + 1) = 1 := by
      have hk8 : k < 8 := by omega
      have hcheck : (List.range 8).all (fun j => (2 * j) ^^^ (2 * j + 1) == 1) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk8))
    have hmem : sumset (f2Group 4) S S ⟨1, by omega⟩ = true :=
      (sumset_iff (f2Group 4) S S ⟨1, by omega⟩).mpr
        ⟨⟨2 * k, by omega⟩, ⟨2 * k + 1, hk⟩, h0, h1, Fin.ext hxor⟩
    rw [hnot1] at hmem; cases hmem
  have hcnt16 : 0 + (List.range 16).countP (fun i => if hi : i < 16 then S ⟨i, hi⟩ else false) = card S := by
    rw [Nat.zero_add]; unfold card
    rw [← map_val_finRange 16, List.countP_map]
    apply countP_congr_pred; intro x _; simp [Function.comp, x.isLt]
  rcases checkAvoid1Fast_sound S hpair_excl 8 0 [] 0 (Nat.le_refl 8)
      (fun _ h => nomatch h) (fun _ h => by simp at h) hcnt16 checkAvoid1Fast_true with hlt | ⟨l, hlmem, hcov⟩
  · omega
  · have hcheck : ([1, 3, 5, 7, 9, 11, 13, 15]).all (fun j => decide (1 ≤ j ∧ j < 16) && dotBits 4 j 1) = true := by
      decide +kernel
    have hm := List.all_eq_true.mp hcheck l hlmem
    rw [Bool.and_eq_true] at hm
    have h1 := of_decide_eq_true hm.1
    exact ⟨l, h1.1, h1.2, hm.2, hcov⟩

/-- **GENERAL `𝔽₂⁴` SUBSPACE-COVER LEMMA (`f2_4_subspace_cover_any`):**
    For ANY nonzero `u ∈ {1..15}` and ANY `S ⊆ 𝔽₂⁴` with `|S| ≥ 6` and `u ∉ S + S`,
    there exists `l ∈ {1..15}` with `⟨l, u⟩ = 1` and `l⊥ ⊆ S + S`! -/
theorem f2_4_subspace_cover_any (u : Fin 16) (hu : u.val ≠ 0) (S : Fin 16 → Bool)
    (hcard : 6 ≤ card S) (hnotu : sumset (f2Group 4) S S u = false) :
    ∃ l : Nat, 1 ≤ l ∧ l < 16 ∧ dotBits 4 l u.val = true ∧
      ∀ x : Fin 16, dotBits 4 l x.val = false → sumset (f2Group 4) S S x = true := by
  -- Pick any l₀ with ⟨l₀, u⟩ = 1 (exists since u ≠ 0!) and apply GL₄(𝔽₂) bijection minv : 1 ↦ u!
  rcases dotBits_exists_unit (m := 4) u.isLt hu with ⟨l₀, hl₀lt, hl₀dot⟩
  have hdot4 : ∀ a b, a < 16 → b < 16 → dot4 a b = dotBits 4 a b := fun a b ha hb =>
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp dot4_eq_dotBits a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))
  have hgl := List.all_eq_true.mp (List.all_eq_true.mp checkAllGL4_true u.val (List.mem_range.mpr u.isLt)) l₀ (List.mem_range.mpr hl₀lt)
  have hu_ne0 : (u.val == 0) = false := beq_false_of_ne hu
  rw [hu_ne0, hdot4 l₀ u.val hl₀lt u.isLt, hl₀dot] at hgl; simp only [Bool.not_true, Bool.false_or] at hgl
  let pair := findGL4Pair u.val l₀
  let minv := pair.1
  let mstar := pair.2
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hgl
  have hminv1 : linApply4 minv 1 = u.val := beq_iff_eq.mp hgl.1.1.1
  have hlin : ∀ x y, x < 16 → y < 16 → linApply4 minv (x ^^^ y) = linApply4 minv x ^^^ linApply4 minv y := by
    intro x y hx hy
    have h := List.all_eq_true.mp (List.all_eq_true.mp hgl.1.2 x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
    rw [Bool.and_eq_true] at h; exact beq_iff_eq.mp h.1
  have hlt16 : ∀ cols x, linApply4 cols x < 16 := by
    intro cols x; unfold linApply4
    have h1 : ∀ a, a &&& 15 < 16 := fun a => by
      have : a &&& 15 ≤ 15 := Nat.and_le_right; omega
    have hx : ∀ a b, a < 16 → b < 16 → a ^^^ b < 16 := fun a b ha hb => Nat.xor_lt_two_pow (n := 4) ha hb
    apply hx; apply hx; apply hx
    · split
      · exact h1 _
      · omega
    · split
      · exact h1 _
      · omega
    · split
      · exact h1 _
      · omega
    · split
      · exact h1 _
      · omega
  have hadj : ∀ x y, x < 16 → y < 16 → dotBits 4 (linApply4 mstar x) y = dotBits 4 x (linApply4 minv y) := by
    intro x y hx hy
    have h := List.all_eq_true.mp (List.all_eq_true.mp hgl.1.2 x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
    rw [Bool.and_eq_true] at h
    have h4 := beq_iff_eq.mp h.2
    rw [hdot4 _ _ (hlt16 mstar x) hy, hdot4 _ _ hx (hlt16 minv y)] at h4
    exact h4
  have hker0 : ∀ x, x < 16 → x ≠ 0 → linApply4 minv x ≠ 0 := by
    intro x hx hne
    have h := List.all_eq_true.mp hgl.2 x (List.mem_range.mpr hx)
    rw [beq_false_of_ne hne, Bool.false_or] at h
    intro h0; rw [h0] at h; simp at h
  let f : Fin 16 → Fin 16 := fun x => ⟨linApply4 minv x.val, hlt16 minv x.val⟩
  have hfinj : ∀ x y : Fin 16, f x = f y → x = y := by
    intro x y hxy
    have hxyv : linApply4 minv x.val = linApply4 minv y.val := congrArg Fin.val hxy
    have hdiff : linApply4 minv (x.val ^^^ y.val) = 0 := by
      rw [hlin x.val y.val x.isLt y.isLt, hxyv, Nat.xor_self]
    by_cases heq : x.val ^^^ y.val = 0
    · exact Fin.ext (xor_eq_zero_imp heq)
    · exact absurd hdiff (hker0 _ (Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt) heq)
  let S' : Fin 16 → Bool := fun x => S (f x)
  have hcardS' : card S' = card S := by
    have hnd : ((List.finRange 16).map f).Nodup :=
      nodup_map_of_inj (List.nodup_finRange 16) hfinj
    have hsurj : ∀ y : Fin 16, y ∈ (List.finRange 16).map f := by
      intro y
      apply Classical.byContradiction; intro hnot
      have hsub : ∀ z ∈ (List.finRange 16).map f, z ∈ (List.finRange 16).erase y := by
        intro z hz
        have hne : z ≠ y := fun h => by subst h; exact hnot hz
        exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange z)
      have hle := nodup_subset_length_le _ _ hnd hsub
      have her := List.length_erase_of_mem (List.mem_finRange y)
      simp only [List.length_map, List.length_finRange] at hle her; omega
    unfold card
    have hnd_filt : ∀ (L : List (Fin 16)), L.Nodup → (L.filter S).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hL; simp only [List.filter_cons]
        cases S a
        · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
        · simp only [ite_true, List.nodup_cons]
          exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
    have hnd1 : (((List.finRange 16).map f).filter S).Nodup := hnd_filt _ hnd
    have hnd2 : ((List.finRange 16).filter S).Nodup := hnd_filt _ (List.nodup_finRange 16)
    have hle1 := nodup_subset_length_le _ _ hnd1 (fun z hz => by
      rw [List.mem_filter] at hz ⊢; exact ⟨List.mem_finRange z, hz.2⟩)
    have hle2 := nodup_subset_length_le _ _ hnd2 (fun z hz => by
      rw [List.mem_filter] at hz ⊢; exact ⟨hsurj z, hz.2⟩)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hmap : ((List.finRange 16).map f).filter S = ((List.finRange 16).filter S').map f := by
      have haux : ∀ L : List (Fin 16), (L.map f).filter S = (L.filter S').map f := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, List.filter_cons]
          cases hSa : S (f a) <;> simp [S', hSa, ih]
      exact haux (List.finRange 16)
    rw [hmap, List.length_map] at hle1 hle2; omega
  have hnot1 : sumset (f2Group 4) S' S' ⟨1, by omega⟩ = false := by
    cases h1 : sumset (f2Group 4) S' S' ⟨1, by omega⟩
    · rfl
    · exfalso
      rcases (sumset_iff (f2Group 4) S' S' ⟨1, by omega⟩).mp h1 with ⟨a, b, ha, hb, hadd⟩
      have haddv : a.val ^^^ b.val = 1 := congrArg Fin.val hadd
      have hfu : (f2Group 4).add (f a) (f b) = u := by
        apply Fin.ext; simp only [f, f2Group]
        rw [← hlin a.val b.val a.isLt b.isLt, haddv, hminv1]
      have hmem : sumset (f2Group 4) S S u = true :=
        (sumset_iff (f2Group 4) S S u).mpr ⟨f a, f b, ha, hb, hfu⟩
      rw [hnotu] at hmem; cases hmem
  rcases f2_4_subspace_cover_at_1 S' (by omega) hnot1 with ⟨l', hl'1, hl'16, hl'dot, hl'cov⟩
  have hsurj_f : ∀ z : Fin 16, ∃ y : Fin 16, f y = z := by
    intro z
    have hnd : ((List.finRange 16).map f).Nodup :=
      nodup_map_of_inj (List.nodup_finRange 16) hfinj
    have hmem : z ∈ (List.finRange 16).map f := by
      apply Classical.byContradiction; intro hnot
      have hsub : ∀ w ∈ (List.finRange 16).map f, w ∈ (List.finRange 16).erase z := fun w hw =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnot hw)).mpr (List.mem_finRange w)
      have hle := nodup_subset_length_le _ _ hnd hsub
      have her := List.length_erase_of_mem (List.mem_finRange z)
      simp only [List.length_map, List.length_finRange] at hle her; omega
    rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  have hmstar_inj : ∀ a b : Fin 16, linApply4 mstar a.val = linApply4 mstar b.val → a = b := by
    intro a b hab
    apply Classical.byContradiction; intro hne
    have hxor_ne : a.val ^^^ b.val ≠ 0 := fun h0 => hne (Fin.ext (xor_eq_zero_imp h0))
    rcases dotBits_exists_unit (m := 4) (Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt) hxor_ne with ⟨e, he, hdot_e⟩
    rcases hsurj_f ⟨e, he⟩ with ⟨y, hy⟩
    have h1 := hadj a.val y.val a.isLt y.isLt
    have h2 := hadj b.val y.val b.isLt y.isLt
    rw [hab] at h1
    have h3 : dotBits 4 a.val (linApply4 minv y.val) = dotBits 4 b.val (linApply4 minv y.val) := h1.symm.trans h2
    have hfe : linApply4 minv y.val = e := congrArg Fin.val hy
    rw [hfe] at h3
    rw [dotBits_xor_right] at hdot_e
    rw [dotBits_comm 4 e a.val, dotBits_comm 4 e b.val, h3, Bool.xor_self] at hdot_e
    cases hdot_e
  have hms_surj : ∃ l : Fin 16, linApply4 mstar l.val = l' := by
    let g : Fin 16 → Fin 16 := fun x => ⟨linApply4 mstar x.val, hlt16 mstar x.val⟩
    have hgnd : ((List.finRange 16).map g).Nodup :=
      nodup_map_of_inj (List.nodup_finRange 16) (fun x y h => hmstar_inj x y (congrArg Fin.val h))
    have hmem : (⟨l', hl'16⟩ : Fin 16) ∈ (List.finRange 16).map g := by
      apply Classical.byContradiction; intro hnot
      have hsub : ∀ w ∈ (List.finRange 16).map g, w ∈ (List.finRange 16).erase ⟨l', hl'16⟩ := fun w hw =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnot hw)).mpr (List.mem_finRange w)
      have hle := nodup_subset_length_le _ _ hgnd hsub
      have her := List.length_erase_of_mem (List.mem_finRange (⟨l', hl'16⟩ : Fin 16))
      simp only [List.length_map, List.length_finRange] at hle her; omega
    rcases List.mem_map.mp hmem with ⟨l, _, hl⟩
    exact ⟨l, congrArg Fin.val hl⟩
  rcases hms_surj with ⟨l, hl⟩
  have hlu : dotBits 4 l.val u.val = true := by
    rw [← hminv1, ← hadj l.val 1 l.isLt (by omega), hl, hl'dot]
  have hl1 : 1 ≤ l.val := by
    by_cases h0 : l.val = 0
    · rw [h0, dotBits_zero_left] at hlu; cases hlu
    · omega
  refine ⟨l.val, hl1, l.isLt, hlu, ?_⟩
  intro x hdot0
  rcases hsurj_f x with ⟨y, hy⟩
  have hfy : linApply4 minv y.val = x.val := congrArg Fin.val hy
  have hdoty : dotBits 4 l' y.val = false := by
    rw [← hl, hadj l.val y.val l.isLt y.isLt, hfy, hdot0]
  have hyS' := hl'cov y hdoty
  rcases (sumset_iff (f2Group 4) S' S' y).mp hyS' with ⟨a, b, ha, hb, hadd⟩
  have haddv : a.val ^^^ b.val = y.val := congrArg Fin.val hadd
  have hfx : (f2Group 4).add (f a) (f b) = x := by
    apply Fin.ext; simp only [f, f2Group]
    rw [← hlin a.val b.val a.isLt b.isLt, haddv, hfy]
  exact (sumset_iff (f2Group 4) S S x).mpr ⟨f a, f b, ha, hb, hfx⟩

set_option maxHeartbeats 800000 in
/-- **KEY STRUCTURAL BOUND (`r4_z4_4_heavy_fiber_lt_128`):**
    If a proper-4-AP-free set `A ⊆ (ℤ/4ℤ)⁴` has ANY fiber `A_{u₀}` of size `≥ 9`, then `|A| ≤ 127 < 128`!
    Proof: translate `u₀ ↦ 0`, apply `f2_4_subspace_cover_any` to every nonzero `u` with `|A_u| ≥ 6`,
    pin one such `(u₁, l₁)` to `(1, 1)` via `GL₄(𝔽₂)`, and refute `≥ 13` such fibers via our
    proved-sound 923-node kernel refuter `bnbList13_unsat` (`|A| ≤ 16 + 12·8 + 3·5 = 127`)! -/
theorem r4_z4_4_heavy_fiber_le_127 (A : Fin 16 → Fin 16 → Bool) (hA : Proper4APFreeZ4 4 A)
    (u₀ : Fin 16) (hheavy : 9 ≤ card (A u₀)) :
    cardZ4 (n := 4) A ≤ 127 := by
  -- Step 1: Translate u ↦ u ⊕ u₀ so the heavy fiber sits at u = 0!
  let B : Fin 16 → Fin 16 → Bool := fun u v => A ⟨u.val ^^^ u₀.val, Nat.xor_lt_two_pow (n := 4) u.isLt u₀.isLt⟩ v
  have hB_card : cardZ4 (n := 4) B = cardZ4 (n := 4) A := by
    unfold cardZ4
    let σ : Fin 16 → Fin 16 := fun u => ⟨u.val ^^^ u₀.val, Nat.xor_lt_two_pow (n := 4) u.isLt u₀.isLt⟩
    have hinv : ∀ u, σ (σ u) = u := fun u => Fin.ext (by simp [σ, Nat.xor_assoc, Nat.xor_self])
    -- Use intSum_perm_eq cast from Nat!
    have hint : ∀ (f : Fin 16 → Nat), ((List.finRange 16).map f).sum =
        Int.toNat (intSum (List.finRange 16) (fun x => (f x : Int))) := by
      intro f
      have haux : ∀ (L : List (Fin 16)), intSum L (fun x => (f x : Int)) = ((L.map f).sum : Int) := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih => simp only [intSum_cons, List.map_cons, List.sum_cons, ih]; omega
      rw [haux]; rfl
    rw [hint, hint]
    have hp := intSum_perm_eq σ hinv (fun u => (card (A u) : Int))
    rw [hp]
  have hB_free : Proper4APFreeZ4 4 B := by
    intro u v₁ v₂ s hs
    have h := hA ⟨u.val ^^^ u₀.val, Nat.xor_lt_two_pow u.isLt u₀.isLt⟩ v₁ v₂ s hs
    have heq : ((u.val ^^^ u₀.val) ^^^ s.val) = ((u.val ^^^ s.val) ^^^ u₀.val) := by
      rw [Nat.xor_assoc, Nat.xor_comm u₀.val s.val, ← Nat.xor_assoc]
    have hfin : (⟨(u.val ^^^ u₀.val) ^^^ s.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow u.isLt u₀.isLt) s.isLt⟩ : Fin 16) =
        ⟨(u.val ^^^ s.val) ^^^ u₀.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow u.isLt s.isLt) u₀.isLt⟩ :=
      Fin.ext heq
    dsimp only [B] at h ⊢
    rw [hfin] at h; exact h
  have hB0 : 9 ≤ card (B ⟨0, by omega⟩) := by
    have heq : B ⟨0, by omega⟩ = A u₀ := by
      funext v; simp [B]
    rw [heq]; exact hheavy
  rw [← hB_card]
  -- Step 2: Every nonzero u has u ∉ B_u + B_u and |B_u| ≤ 8!
  have hB_avoid : ∀ u : Fin 16, u.val ≠ 0 → sumset (f2Group 4) (B u) (B u) u = false ∧ card (B u) ≤ 8 := by
    intro u hu
    have hfull := f2_gt_half_sumset_full 4 (by omega) (B ⟨0, by omega⟩) (by show 2 ^ (4 - 1) < card (B ⟨0, by omega⟩); omega) u
    have hnot : sumset (f2Group 4) (B u) (B u) u = false := by
      cases hss : sumset (f2Group 4) (B u) (B u) u
      · rfl
      · exfalso
        rcases (sumset_iff (f2Group 4) (B u) (B u) u).mp hss with ⟨v₁, v₁', hv1, hv1', hadd1⟩
        rcases (sumset_iff (f2Group 4) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) u).mp hfull with ⟨v₂, v₂', hv2, hv2', hadd2⟩
        have h4 := hB_free u v₁ v₂ u hu
        have hu0 : (⟨u.val ^^^ u.val, Nat.xor_lt_two_pow (n := 4) u.isLt u.isLt⟩ : Fin 16) = ⟨0, by omega⟩ :=
          Fin.ext (Nat.xor_self u.val)
        have hv1eq : (⟨v₁.val ^^^ u.val, Nat.xor_lt_two_pow (n := 4) v₁.isLt u.isLt⟩ : Fin 16) = v₁' := by
          apply Fin.ext; dsimp only
          have h1 : v₁.val ^^^ v₁'.val = u.val := congrArg Fin.val hadd1
          rw [← h1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hv2eq : (⟨v₂.val ^^^ u.val, Nat.xor_lt_two_pow (n := 4) v₂.isLt u.isLt⟩ : Fin 16) = v₂' := by
          apply Fin.ext; dsimp only
          have h2 : v₂.val ^^^ v₂'.val = u.val := congrArg Fin.val hadd2
          rw [← h2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hu0, hv1eq, hv2eq] at h4
        have h0eq : (⟨0, by omega⟩ : Fin 16) = 0 := rfl
        rw [h0eq] at hv2 hv2'
        simp [hv1, hv1', hv2, hv2'] at h4
    have hle := f2_avoid_nonzero_le_half 4 (B u) u hu hnot
    exact ⟨hnot, by omega⟩
  -- Step 3: Count nonzero u with |B_u| ≥ 6. Prove count ≤ 12!
  let bigCount := ((List.finRange 16).filter (fun u => decide (u.val ≠ 0 ∧ 6 ≤ card (B u)))).length
  have hbig_le_12 : bigCount ≤ 12 := by
    apply Classical.byContradiction; intro hgt12
    -- Then bigCount ≥ 13! Pick any u₁ in the big set, extract its hyperplane l₁, and GL₄-map (u₁, l₁) ↦ (1, 1)!
    have hnonempty : ∃ u₁ : Fin 16, u₁.val ≠ 0 ∧ 6 ≤ card (B u₁) := by
      apply Classical.byContradiction; intro hno
      have h0 : bigCount = 0 := by
        unfold bigCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u _; simp only [decide_eq_true_eq]; exact fun h => hno ⟨u, h⟩
      omega
    rcases hnonempty with ⟨u₁, hu₁ne, hu₁6⟩
    -- Extract hyperplanes l(u) for all big u!
    have hhyp : ∀ u : Fin 16, u.val ≠ 0 → 6 ≤ card (B u) →
        ∃ l : Nat, 1 ≤ l ∧ l < 16 ∧ dotBits 4 l u.val = true ∧
          ∀ x : Fin 16, dotBits 4 l x.val = false → sumset (f2Group 4) (B u) (B u) x = true :=
      fun u hu h6 => f2_4_subspace_cover_any u hu (B u) h6 (hB_avoid u hu).1
    rcases hhyp u₁ hu₁ne hu₁6 with ⟨l₁, hl₁1, hl₁16, hl₁dot, hl₁cov⟩
    -- Apply GL₄(𝔽₂) pair for (u₁, l₁): minv(1) = u₁, mstar(l₁) = 1!
    have hdot4 : ∀ a b, a < 16 → b < 16 → dot4 a b = dotBits 4 a b := fun a b ha hb =>
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp dot4_eq_dotBits a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))
    have hgl := List.all_eq_true.mp (List.all_eq_true.mp checkAllGL4_true u₁.val (List.mem_range.mpr u₁.isLt)) l₁ (List.mem_range.mpr hl₁16)
    rw [beq_false_of_ne hu₁ne, hdot4 l₁ u₁.val hl₁16 u₁.isLt, hl₁dot] at hgl
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hgl
    let pair := findGL4Pair u₁.val l₁
    let minv := pair.1
    let mstar := pair.2
    have hminv1 : linApply4 minv 1 = u₁.val := beq_iff_eq.mp hgl.1.1.1
    have hmstar1 : linApply4 mstar l₁ = 1 := beq_iff_eq.mp hgl.1.1.2
    have hlin : ∀ x y, x < 16 → y < 16 → linApply4 minv (x ^^^ y) = linApply4 minv x ^^^ linApply4 minv y := by
      intro x y hx hy
      have h := List.all_eq_true.mp (List.all_eq_true.mp hgl.1.2 x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
      rw [Bool.and_eq_true] at h; exact beq_iff_eq.mp h.1
    have hlt16 : ∀ cols x, linApply4 cols x < 16 := by
      intro cols x; unfold linApply4
      have h1 : ∀ a, a &&& 15 < 16 := fun a => by have : a &&& 15 ≤ 15 := Nat.and_le_right; omega
      have hx : ∀ a b, a < 16 → b < 16 → a ^^^ b < 16 := fun a b ha hb => Nat.xor_lt_two_pow (n := 4) ha hb
      apply hx; apply hx; apply hx
      · split
        · exact h1 _
        · omega
      · split
        · exact h1 _
        · omega
      · split
        · exact h1 _
        · omega
      · split
        · exact h1 _
        · omega
    have hadj : ∀ x y, x < 16 → y < 16 → dotBits 4 (linApply4 mstar x) y = dotBits 4 x (linApply4 minv y) := by
      intro x y hx hy
      have h := List.all_eq_true.mp (List.all_eq_true.mp hgl.1.2 x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
      rw [Bool.and_eq_true] at h
      have h4 := beq_iff_eq.mp h.2
      rw [hdot4 _ _ (hlt16 mstar x) hy, hdot4 _ _ hx (hlt16 minv y)] at h4
      exact h4
    have hker0 : ∀ x, x < 16 → x ≠ 0 → linApply4 minv x ≠ 0 := by
      intro x hx hne
      have h := List.all_eq_true.mp hgl.2 x (List.mem_range.mpr hx)
      rw [beq_false_of_ne hne, Bool.false_or] at h
      intro h0; rw [h0] at h; simp at h
    let f : Fin 16 → Fin 16 := fun x => ⟨linApply4 minv x.val, hlt16 minv x.val⟩
    have hfinj : ∀ x y : Fin 16, f x = f y → x = y := by
      intro x y hxy
      have hxyv : linApply4 minv x.val = linApply4 minv y.val := congrArg Fin.val hxy
      have hdiff : linApply4 minv (x.val ^^^ y.val) = 0 := by
        rw [hlin x.val y.val x.isLt y.isLt, hxyv, Nat.xor_self]
      by_cases heq : x.val ^^^ y.val = 0
      · exact Fin.ext (xor_eq_zero_imp heq)
      · exact absurd hdiff (hker0 _ (Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt) heq)
    let assign : Nat → Option Nat := fun w =>
      if hw : w < 16 then
        let u := f ⟨w, hw⟩
        if hcond : u.val ≠ 0 ∧ 6 ≤ card (B u) then
          some (linApply4 mstar (hhyp u hcond.1 hcond.2).choose)
        else none
      else none
    have hval : ValidExtP initPairs13 2 assign := by
      have hcompat_uv : ∀ (x y : Fin 16) (lx ly : Nat), x ≠ y →
          lx < 16 → ly < 16 →
          (∀ z : Fin 16, dotBits 4 lx z.val = false → sumset (f2Group 4) (B (f x)) (B (f x)) z = true) →
          (∀ z : Fin 16, dotBits 4 ly z.val = false → sumset (f2Group 4) (B (f y)) (B (f y)) z = true) →
          dotBits 4 (linApply4 mstar lx) (x.val ^^^ y.val) = true ∨
          dotBits 4 (linApply4 mstar ly) (x.val ^^^ y.val) = true := by
        intro x y lx ly hxy hlx hly hcovx hcovy
        apply Classical.byContradiction; intro hboth
        have hx0 : dotBits 4 (linApply4 mstar lx) (x.val ^^^ y.val) = false :=
          Bool.eq_false_iff.mpr (fun h => hboth (Or.inl h))
        have hy0 : dotBits 4 (linApply4 mstar ly) (x.val ^^^ y.val) = false :=
          Bool.eq_false_iff.mpr (fun h => hboth (Or.inr h))
        let s : Fin 16 := ⟨(f x).val ^^^ (f y).val, Nat.xor_lt_two_pow (n := 4) (f x).isLt (f y).isLt⟩
        have hs_eq : s.val = linApply4 minv (x.val ^^^ y.val) := (hlin x.val y.val x.isLt y.isLt).symm
        have hs_ne : s.val ≠ 0 := by
          intro h0; exact hxy (hfinj x y (Fin.ext (xor_eq_zero_imp h0)))
        have h1 : dotBits 4 lx s.val = false := by
          rw [hs_eq, ← hadj lx (x.val ^^^ y.val) hlx (Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt), hx0]
        have h2 : dotBits 4 ly s.val = false := by
          rw [hs_eq, ← hadj ly (x.val ^^^ y.val) hly (Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt), hy0]
        have hm1 := hcovx s h1
        have hm2 := hcovy s h2
        rcases (sumset_iff (f2Group 4) (B (f x)) (B (f x)) s).mp hm1 with ⟨v₁, v₁', hv1, hv1', ha1⟩
        rcases (sumset_iff (f2Group 4) (B (f y)) (B (f y)) s).mp hm2 with ⟨v₂, v₂', hv2, hv2', ha2⟩
        have h4 := hB_free (f x) v₁ v₂ s hs_ne
        have hfy : (⟨(f x).val ^^^ s.val, Nat.xor_lt_two_pow (n := 4) (f x).isLt s.isLt⟩ : Fin 16) = f y := by
          apply Fin.ext; simp [s, ← Nat.xor_assoc, Nat.xor_self]
        have hv1e : (⟨v₁.val ^^^ s.val, Nat.xor_lt_two_pow (n := 4) v₁.isLt s.isLt⟩ : Fin 16) = v₁' := by
          apply Fin.ext; dsimp only; have h : v₁.val ^^^ v₁'.val = s.val := congrArg Fin.val ha1
          rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hv2e : (⟨v₂.val ^^^ s.val, Nat.xor_lt_two_pow (n := 4) v₂.isLt s.isLt⟩ : Fin 16) = v₂' := by
          apply Fin.ext; dsimp only; have h : v₂.val ^^^ v₂'.val = s.val := congrArg Fin.val ha2
          rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hfy, hv1e, hv2e] at h4
        simp [hv1, hv1', hv2, hv2'] at h4
      refine ⟨by decide +kernel, ?_, ?_, ?_⟩
      · have hbig_f : ((List.finRange 16).filter (fun w => decide ((f w).val ≠ 0 ∧ 6 ≤ card (B (f w))))).length = bigCount := by
          unfold bigCount
          have hnd : ((List.finRange 16).map f).Nodup :=
            nodup_map_of_inj (List.nodup_finRange 16) hfinj
          have hsurj : ∀ y : Fin 16, y ∈ (List.finRange 16).map f := by
            intro y; apply Classical.byContradiction; intro hnot
            have hsub : ∀ z ∈ (List.finRange 16).map f, z ∈ (List.finRange 16).erase y := fun z hz =>
              (List.mem_erase_of_ne (fun h => by subst h; exact hnot hz)).mpr (List.mem_finRange z)
            have hle := nodup_subset_length_le _ _ hnd hsub
            have her := List.length_erase_of_mem (List.mem_finRange y)
            simp only [List.length_map, List.length_finRange] at hle her; omega
          let P : Fin 16 → Bool := fun u => decide (u.val ≠ 0 ∧ 6 ≤ card (B u))
          have hnd_filt : ∀ (L : List (Fin 16)), L.Nodup → (L.filter P).Nodup := by
            intro L hL; induction L with
            | nil => simp
            | cons a t ih =>
              rw [List.nodup_cons] at hL; simp only [List.filter_cons]
              cases P a
              · simp only [Bool.false_eq_true, ite_false]; exact ih hL.2
              · simp only [ite_true, List.nodup_cons]
                exact ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩
          have hle1 := nodup_subset_length_le _ _ (hnd_filt _ hnd) (fun z hz => by
            rw [List.mem_filter] at hz ⊢; exact ⟨List.mem_finRange z, hz.2⟩)
          have hle2 := nodup_subset_length_le _ _ (hnd_filt _ (List.nodup_finRange 16)) (fun z hz => by
            rw [List.mem_filter] at hz ⊢; exact ⟨hsurj z, hz.2⟩)
          have hmap : ((List.finRange 16).map f).filter P = ((List.finRange 16).filter (fun w => P (f w))).map f := by
            have haux : ∀ L : List (Fin 16), (L.map f).filter P = (L.filter (fun w => P (f w))).map f := by
              intro L; induction L with
              | nil => rfl
              | cons a t ih =>
                simp only [List.map_cons, List.filter_cons]
                cases P (f a) <;> simp [ih]
            exact haux (List.finRange 16)
          rw [hmap, List.length_map] at hle1 hle2
          dsimp only [P] at hle1 hle2; omega
        let rem14 : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
        have hcnt_eq : initPairs13.countP (fun p => decide (assign p.1 = none)) =
            rem14.countP (fun w => decide (assign w = none)) := by
          unfold initPairs13; rw [List.countP_map]; rfl
        rw [hcnt_eq]
        have h14 : rem14.countP (fun w => decide (assign w = none)) +
            rem14.countP (fun w => decide (assign w ≠ none)) = 14 := by
          have haux : ∀ (L : List Nat),
              L.countP (fun w => decide (assign w = none)) + L.countP (fun w => decide (assign w ≠ none)) = L.length := by
            intro L; induction L with
            | nil => simp
            | cons a t iht =>
              simp only [List.countP_cons, List.length_cons]
              by_cases ha : assign a = none
              · rw [decide_eq_true ha, decide_eq_false (fun h => h ha)]
                simp only [ite_true, Bool.false_eq_true, ite_false]; omega
              · rw [decide_eq_false ha, decide_eq_true ha]
                simp only [ite_true, Bool.false_eq_true, ite_false]; omega
          exact haux rem14
        have hbig14 : rem14.countP (fun w => decide (assign w ≠ none)) + 1 ≥ bigCount := by
          rw [← hbig_f, ← List.countP_eq_length_filter]
          have hf0 : (f ⟨0, by omega⟩).val = 0 := by
            have := hlin 0 0 (by omega) (by omega); simp [f] at this ⊢; omega
          have hpart16 : (List.finRange 16).countP (fun w => decide ((f w).val ≠ 0 ∧ 6 ≤ card (B (f w)))) ≤
              1 + rem14.countP (fun w => decide (assign w ≠ none)) := by
            have hlist : (List.finRange 16).map Fin.val = 0 :: 1 :: rem14 := by decide +kernel
            have h1 : (List.finRange 16).countP (fun w => decide ((f w).val ≠ 0 ∧ 6 ≤ card (B (f w)))) =
                (0 :: 1 :: rem14).countP (fun w => decide (assign w ≠ none)) := by
              rw [← hlist, List.countP_map]
              apply countP_congr_pred; intro w _
              simp only [Function.comp, assign, w.isLt, dite_true]
              by_cases hc : (f w).val ≠ 0 ∧ 6 ≤ card (B (f w)) <;> simp [hc]
            rw [h1]
            simp only [List.countP_cons]
            have ha0 : assign 0 = none := by
              unfold assign
              simp only [show (0 : Nat) < 16 by omega, dite_true]
              have hnot : ¬((f ⟨0, by omega⟩).val ≠ 0 ∧ 6 ≤ card (B (f ⟨0, by omega⟩))) := fun h => h.1 hf0
              simp only [hnot, dite_false]
            have hd0 : decide (assign 0 ≠ none) = false := by rw [ha0]; decide
            rw [hd0]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            by_cases ha1 : assign 1 ≠ none <;> simp [ha1] <;> omega
          omega
        omega
      · intro p hp l hwl
        unfold initPairs13 at hp
        rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
        have hw16 : w < 16 := by
          have : ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).all (fun x => decide (x < 16)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp this w hw)
        have hw2 : w ≥ 2 := by
          have : ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).all (fun x => decide (x ≥ 2)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp this w hw)
        dsimp only at hwl ⊢
        simp only [assign, hw16, dite_true] at hwl
        split at hwl
        · rename_i hcond
          injection hwl with hl_eq
          let lw := (hhyp (f ⟨w, hw16⟩) hcond.1 hcond.2).choose
          have hlw_spec := (hhyp (f ⟨w, hw16⟩) hcond.1 hcond.2).choose_spec
          have hl_lt : l < 16 := by rw [← hl_eq]; exact hlt16 mstar lw
          have hdot_lw : dotBits 4 l w = true := by
            rw [← hl_eq, hadj lw w hlw_spec.2.1 hw16]; exact hlw_spec.2.2.1
          have hl_ge1 : 1 ≤ l := by
            by_cases h0 : l = 0
            · rw [h0, dotBits_zero_left] at hdot_lw; cases hdot_lw
            · omega
          refine ⟨hl_ge1, hl_lt, ?_⟩
          have hcompat1 : dotBits 4 1 (1 ^^^ w) = true ∨ dotBits 4 l (1 ^^^ w) = true := by
            have hc := hcompat_uv ⟨1, by omega⟩ ⟨w, hw16⟩ l₁ lw
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega) hl₁16 hlw_spec.2.1
              (by intro z hz
                  have hfeq : f ⟨1, by omega⟩ = u₁ := Fin.ext hminv1
                  rw [hfeq]; exact hl₁cov z hz)
              hlw_spec.2.2.2
            rw [hmstar1, hl_eq] at hc; exact hc
          have hav := List.all_eq_true.mp (List.all_eq_true.mp availMask4_bit w (List.mem_range.mpr hw16)) l (List.mem_range.mpr hl_lt)
          have hcm := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp compatMask4_bit 1 (List.mem_range.mpr (by omega))) 1 (List.mem_range.mpr (by omega))) w (List.mem_range.mpr hw16)) l (List.mem_range.mpr hl_lt)
          have hav' : ((availMask4 w >>> l) &&& 1 == 1) = true := by
            have := beq_iff_eq.mp hav; rw [this]
            have hne0 : (l != 0) = true := by simp [bne_iff_ne]; omega
            simp [hne0, hdot_lw]
          have hcm' : ((compatMask4 1 1 w >>> l) &&& 1 == 1) = true := by
            have := beq_iff_eq.mp hcm; rw [this]
            have hne0 : (l != 0) = true := by simp [bne_iff_ne]; omega
            rcases hcompat1 with h1 | h2
            · simp [hne0, hdot_lw, h1]
            · simp [hne0, hdot_lw, h2]
          have ht : ∀ a b c : Nat, (((a &&& b) >>> c) &&& 1 == 1) =
              (((a >>> c) &&& 1 == 1) && ((b >>> c) &&& 1 == 1)) := by
            intro a b c
            have h1 : ∀ x y : Nat, ((x >>> y) &&& 1 == 1) = x.testBit y := fun x y => by
              simp [Nat.testBit, Nat.and_one_is_mod]
            rw [h1, h1, h1, Nat.testBit_and]
          rw [ht, hav', hcm']; rfl
        · cases hwl
      · intro p hp q hq hne l1 l2 hu1 hw2
        unfold initPairs13 at hp hq
        rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
        dsimp only at hne hu1 hw2 ⊢
        have h16all : ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).all (fun x => decide (x < 16)) = true := by decide +kernel
        have hu16 : u < 16 := of_decide_eq_true (List.all_eq_true.mp h16all u hu)
        have hw16 : w < 16 := of_decide_eq_true (List.all_eq_true.mp h16all w hw)
        simp only [assign, hu16, hw16, dite_true] at hu1 hw2
        split at hu1
        · rename_i hcu
          split at hw2
          · rename_i hcw
            injection hu1 with hl1_eq
            injection hw2 with hl2_eq
            let lu := (hhyp (f ⟨u, hu16⟩) hcu.1 hcu.2).choose
            have hlu_spec := (hhyp (f ⟨u, hu16⟩) hcu.1 hcu.2).choose_spec
            let lw := (hhyp (f ⟨w, hw16⟩) hcw.1 hcw.2).choose
            have hlw_spec := (hhyp (f ⟨w, hw16⟩) hcw.1 hcw.2).choose_spec
            have hl1_lt : l1 < 16 := by rw [← hl1_eq]; exact hlt16 mstar lu
            have hl2_lt : l2 < 16 := by rw [← hl2_eq]; exact hlt16 mstar lw
            have hdot_lw : dotBits 4 l2 w = true := by
              rw [← hl2_eq, hadj lw w hlw_spec.2.1 hw16]; exact hlw_spec.2.2.1
            have hl2_ne0 : (l2 != 0) = true := by
              have : l2 ≠ 0 := by intro h0; rw [h0, dotBits_zero_left] at hdot_lw; cases hdot_lw
              simp [bne_iff_ne, this]
            have hcmp := hcompat_uv ⟨u, hu16⟩ ⟨w, hw16⟩ lu lw
              (fun h => hne (congrArg Fin.val h)) hlu_spec.2.1 hlw_spec.2.1 hlu_spec.2.2.2 hlw_spec.2.2.2
            rw [hl1_eq, hl2_eq] at hcmp
            have hcm := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp compatMask4_bit u (List.mem_range.mpr hu16)) l1 (List.mem_range.mpr hl1_lt)) w (List.mem_range.mpr hw16)) l2 (List.mem_range.mpr hl2_lt)
            have hcm' := beq_iff_eq.mp hcm
            rw [hcm']
            rcases hcmp with h1 | h2
            · simp [hl2_ne0, hdot_lw, h1]
            · simp [hl2_ne0, hdot_lw, h2]
          · cases hw2
        · cases hu1
    have htrue := bnbPairs13_sound 20 initPairs13 2 assign hval
    rw [bnbPairs13_unsat] at htrue; cases htrue
  -- Step 4: Sum |B_u| over u = 0 (≤ 16), big nonzero u (≤ 12, each ≤ 8), and small nonzero u (≥ 3, each ≤ 5)!
  have hsum : cardZ4 (n := 4) B ≤ 16 + bigCount * 8 + (15 - bigCount) * 5 := by
    unfold cardZ4
    have haux : ∀ (L : List (Fin 16)),
        (∀ u ∈ L, u.val ≠ 0 → card (B u) ≤ 8) →
        (L.map (fun u => card (B u))).sum ≤
        (L.filter (fun u => decide (u.val = 0))).length * 16 +
        (L.filter (fun u => decide (u.val ≠ 0 ∧ 6 ≤ card (B u)))).length * 8 +
        (L.filter (fun u => decide (u.val ≠ 0 ∧ card (B u) < 6))).length * 5 := by
      intro L hL; induction L with
      | nil => simp
      | cons u t ih =>
        have hrec := ih (fun x hx => hL x (List.mem_cons_of_mem u hx))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hu0 : u.val = 0
        · have hle16 : card (B u) ≤ 16 := card_le_N (B u)
          have hd0 : decide (u.val = 0) = true := decide_eq_true hu0
          have hd1 : decide (u.val ≠ 0 ∧ 6 ≤ card (B u)) = false := decide_eq_false (fun h => h.1 hu0)
          have hd2 : decide (u.val ≠ 0 ∧ card (B u) < 6) = false := decide_eq_false (fun h => h.1 hu0)
          rw [hd0, hd1, hd2]
          simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_mul]
          omega
        · have hle8 : card (B u) ≤ 8 := hL u (List.mem_cons_self ..) hu0
          have hd0 : decide (u.val = 0) = false := decide_eq_false hu0
          by_cases h6 : 6 ≤ card (B u)
          · have hd1 : decide (u.val ≠ 0 ∧ 6 ≤ card (B u)) = true := decide_eq_true ⟨hu0, h6⟩
            have hd2 : decide (u.val ≠ 0 ∧ card (B u) < 6) = false := decide_eq_false (fun h => by omega)
            rw [hd0, hd1, hd2]
            simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_mul]
            omega
          · have hd1 : decide (u.val ≠ 0 ∧ 6 ≤ card (B u)) = false := decide_eq_false (fun h => h6 h.2)
            have hd2 : decide (u.val ≠ 0 ∧ card (B u) < 6) = true := decide_eq_true ⟨hu0, by omega⟩
            rw [hd0, hd1, hd2]
            simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_mul]
            omega
    have h1 := haux (List.finRange 16) (fun u _ hu => (hB_avoid u hu).2)
    have h0len : ((List.finRange 16).filter (fun u => decide (u.val = 0))).length = 1 := by decide +kernel
    have hnz : ((List.finRange 16).filter (fun u => decide (u.val ≠ 0 ∧ 6 ≤ card (B u)))).length +
        ((List.finRange 16).filter (fun u => decide (u.val ≠ 0 ∧ card (B u) < 6))).length = 15 := by
      have htot : ∀ (L : List (Fin 16)),
          (L.filter (fun u => decide (u.val = 0))).length +
          (L.filter (fun u => decide (u.val ≠ 0 ∧ 6 ≤ card (B u)))).length +
          (L.filter (fun u => decide (u.val ≠ 0 ∧ card (B u) < 6))).length = L.length := by
        intro L; induction L with
        | nil => simp
        | cons u t ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases hu0 : u.val = 0
          · have hd0 : decide (u.val = 0) = true := decide_eq_true hu0
            have hd1 : decide (u.val ≠ 0 ∧ 6 ≤ card (B u)) = false := decide_eq_false (fun h => h.1 hu0)
            have hd2 : decide (u.val ≠ 0 ∧ card (B u) < 6) = false := decide_eq_false (fun h => h.1 hu0)
            rw [hd0, hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
          · have hd0 : decide (u.val = 0) = false := decide_eq_false hu0
            by_cases h6 : 6 ≤ card (B u)
            · have hd1 : decide (u.val ≠ 0 ∧ 6 ≤ card (B u)) = true := decide_eq_true ⟨hu0, h6⟩
              have hd2 : decide (u.val ≠ 0 ∧ card (B u) < 6) = false := decide_eq_false (fun h => by omega)
              rw [hd0, hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
            · have hd1 : decide (u.val ≠ 0 ∧ 6 ≤ card (B u)) = false := decide_eq_false (fun h => h6 h.2)
              have hd2 : decide (u.val ≠ 0 ∧ card (B u) < 6) = true := decide_eq_true ⟨hu0, by omega⟩
              rw [hd0, hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
      have := htot (List.finRange 16)
      rw [h0len, List.length_finRange] at this; omega
    rw [h0len] at h1
    change ((List.finRange 16).map (fun u => card (B u))).sum ≤ 16 + bigCount * 8 + (15 - bigCount) * 5
    omega
  omega

/-- **CROWN THEOREM 2.2 (`r4_z4_4_upper_128`, CLOSES DOSSIER Q13 `[128, 135]` → EXACT `128`!):**
    Every proper-4-AP-free subset `A ⊆ (ℤ/4ℤ)⁴` has `|A| ≤ 128`! -/
theorem r4_z4_4_upper_128 (A : Fin 16 → Fin 16 → Bool) (hA : Proper4APFreeZ4 4 A) :
    cardZ4 (n := 4) A ≤ 128 := by
  by_cases hex : ∃ u₀ : Fin 16, 9 ≤ card (A u₀)
  · rcases hex with ⟨u₀, hu₀⟩
    have := r4_z4_4_heavy_fiber_le_127 A hA u₀ hu₀; omega
  · unfold cardZ4
    have haux : ∀ (L : List (Fin 16)), (∀ u ∈ L, card (A u) ≤ 8) → (L.map (fun u => card (A u))).sum ≤ L.length * 8 := by
      intro L hL; induction L with
      | nil => simp
      | cons u t ih =>
        have h1 := hL u (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem u hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    have hall : ∀ u ∈ List.finRange 16, card (A u) ≤ 8 := fun u _ => by
      apply Classical.byContradiction; intro hgt; exact hex ⟨u, by omega⟩
    have h := haux (List.finRange 16) hall
    rw [List.length_finRange] at h; exact h

/-- **CROWN THEOREM 2.3 (`r4_z4_4_exact_128`):**
    `r₄((ℤ/4ℤ)⁴) = 128` EXACTLY (existence of 128-point witness + universal upper bound `≤ 128`)! -/
theorem r4_z4_4_exact_128 :
    (∃ A : Fin 16 → Fin 16 → Bool, Proper4APFreeZ4 4 A ∧ cardZ4 (n := 4) A = 128) ∧
    (∀ A : Fin 16 → Fin 16 → Bool, Proper4APFreeZ4 4 A → cardZ4 (n := 4) A ≤ 128) :=
  ⟨⟨z4_4_witness, z4_4_witness_proper4APFree, z4_4_witness_card⟩, r4_z4_4_upper_128⟩

/-- **CROWN THEOREM 2.4 (`r4_z4_4_extremal_rigidity`):**
    Every extremal proper-4-AP-free subset `A ⊆ (ℤ/4ℤ)⁴` of size `128` has UNIFORM fiber profile:
    `∀ u : Fin 16, |A_u| = 8`! -/
theorem r4_z4_4_extremal_rigidity (A : Fin 16 → Fin 16 → Bool)
    (hA : Proper4APFreeZ4 4 A) (hcard : cardZ4 (n := 4) A = 128) :
    ∀ u : Fin 16, card (A u) = 8 := by
  have hall_le8 : ∀ u : Fin 16, card (A u) ≤ 8 := by
    intro u; apply Classical.byContradiction; intro hgt
    have := r4_z4_4_heavy_fiber_le_127 A hA u (by omega); omega
  intro u
  apply Classical.byContradiction; intro hne
  have hlt : card (A u) ≤ 7 := by have := hall_le8 u; omega
  -- Sum of 16 numbers each ≤ 8 with one ≤ 7 is ≤ 127 < 128!
  have haux : ∀ (L : List (Fin 16)), u ∈ L → L.Nodup → (∀ v ∈ L, card (A v) ≤ 8) →
      (L.map (fun v => card (A v))).sum + 1 ≤ L.length * 8 := by
    intro L hmem hnd hL; induction L with
    | nil => cases hmem
    | cons v t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rcases List.mem_cons.mp hmem with rfl | hmt
      · have ht : (t.map (fun w => card (A w))).sum ≤ t.length * 8 := by
          have h2 : ∀ (M : List (Fin 16)), (∀ w ∈ M, card (A w) ≤ 8) → (M.map (fun w => card (A w))).sum ≤ M.length * 8 := by
            intro M hM; induction M with
            | nil => simp
            | cons a r ihr =>
              have := hM a (List.mem_cons_self ..)
              have := ihr (fun x hx => hM x (List.mem_cons_of_mem a hx))
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
          exact h2 t (fun w hw => hL w (List.mem_cons_of_mem u hw))
        omega
      · have hv := hL v (List.mem_cons_self ..)
        have hrec := ih hmt hnd.2 (fun w hw => hL w (List.mem_cons_of_mem v hw))
        omega
  have hlt128 := haux (List.finRange 16) (List.mem_finRange u) (List.nodup_finRange 16) (fun v _ => hall_le8 v)
  rw [List.length_finRange] at hlt128
  change ((List.finRange 16).map (fun v => card (A v))).sum = 128 at hcard; omega

end Frontier85.P02
