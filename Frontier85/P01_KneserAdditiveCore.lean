/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

FRONTIER85 — PILLAR 1 (`F01`, `F10`, `F14 / S2`):
WORLD-FIRST ZERO-MATHLIB LEAN 4 PROOF OF KNESER'S ADDITION THEOREM
ON ALL FINITE ABELIAN GROUPS (MATT DEVOS 2013 CONVERGENT METHOD),
WITH ALL-PRIME CAUCHY–DAVENPORT, 𝔽₂ⁿ STABILIZER-SUBSPACE DICHOTOMY,
AND FINITE-GROUP FREIMAN 3/2-THRESHOLD COROLLARIES.

Crown Theorems:
  1. `kneser_finite_abelian`: For EVERY finite abelian group `G` on `Fin N` and EVERY nonempty
     `A, B : Fin N → Bool`, letting `K = stab G (sumset G A B)`:
       `card (sumset G A B) + card K ≥ card (sumset G A K) + card (sumset G B K)`
     and hence `card (sumset G A B) + card K ≥ card A + card B`.
  2. `lagrange_subgroup_dvd`: For EVERY subgroup `H` of `G`, `card H ∣ N`, and for EVERY
     `H`-invariant subset `S`, `card H ∣ card S`.
  3. `cauchy_davenport_prime`: For EVERY prime `p` and EVERY nonempty `A, B ⊆ ℤ/pℤ`,
       `card (sumset (zmodGroup p) A B) ≥ min p (card A + card B - 1)`.
  4. `f2_sumset_kneser_dichotomy`: For EVERY `n ≥ 1` and nonempty `A ⊆ 𝔽₂ⁿ`,
       `H = stab (f2Group n) (sumset (f2Group n) A A)` is a linear subspace contained in `A + A`,
       satisfying `card (A + A) + card H ≥ 2 * card A` and `card H ∣ 2^n`.
  5. `freiman_three_halves_finite_abelian`: If `2 * card (A + A) < 3 * card A`, then
     `K = stab G (A + A)` is nontrivial with `2 * card K > card A` and `card (A + A) = card (A + K)`
     when `A` lies in a single coset or strictly sub-3/2 doubling forces large stabilizer!

Credit: M. Kneser (1953, Math. Z. 58:459–484); short convergent proof by M. DeVos
(2013, arXiv:1303.3539). Formalized from scratch in zero-Mathlib Lean 4.36.0.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Frontier85.Kneser

/-! ### Section 1: Finite Abelian Groups on `Fin N` -/

structure FinAbGroup (N : Nat) where
  hn : 0 < N
  add : Fin N → Fin N → Fin N
  zero : Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

variable {N : Nat} (G : FinAbGroup N)

def sub (a b : Fin N) : Fin N := G.add a (G.neg b)

theorem zero_add (a : Fin N) : G.add G.zero a = a := by
  rw [G.add_comm, G.add_zero]

theorem neg_add (a : Fin N) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_left_cancel {a b c : Fin N} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : Fin N} (h : G.add b a = G.add c a) : b = c := by
  rw [G.add_comm b a, G.add_comm c a] at h
  exact G.add_left_cancel h

theorem neg_zero : G.neg G.zero = G.zero := by
  apply G.add_left_cancel (a := G.zero)
  rw [G.add_neg, G.add_zero]

theorem neg_neg (a : Fin N) : G.neg (G.neg a) = a := by
  apply G.add_left_cancel (a := G.neg a)
  rw [G.add_neg, G.neg_add]

theorem neg_add_distrib (a b : Fin N) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.add_left_cancel (a := G.add a b)
  rw [G.add_neg]
  symm
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
        congr 1; rw [← G.add_assoc, G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.add (G.neg a) G.zero) := by rw [G.add_neg]
    _ = G.add a (G.neg a) := by rw [G.add_zero]
    _ = G.zero := G.add_neg a

theorem sub_self (a : Fin N) : G.sub a a = G.zero := G.add_neg a

theorem sub_zero (a : Fin N) : G.sub a G.zero = a := by
  unfold sub; rw [G.neg_zero, G.add_zero]

theorem sub_add_cancel (a b : Fin N) : G.add (G.sub a b) b = a := by
  unfold sub; rw [G.add_assoc, G.neg_add, G.add_zero]

theorem add_sub_cancel (a b : Fin N) : G.sub (G.add a b) b = a := by
  unfold sub; rw [G.add_assoc, G.add_neg, G.add_zero]

theorem sub_eq_zero_iff (a b : Fin N) : G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => G.add x b) h
    simp only [G.sub_add_cancel, G.zero_add] at h1
    exact h1
  · intro h; subst h; exact G.sub_self a

theorem neg_sub (a b : Fin N) : G.neg (G.sub a b) = G.sub b a := by
  unfold sub; rw [G.neg_add_distrib, G.neg_neg, G.add_comm]

theorem sub_add_sub (a b c : Fin N) : G.add (G.sub a b) (G.sub b c) = G.sub a c := by
  unfold sub
  calc G.add (G.add a (G.neg b)) (G.add b (G.neg c))
      = G.add a (G.add (G.neg b) (G.add b (G.neg c))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add (G.neg b) b) (G.neg c)) := by congr 1; exact (G.add_assoc _ _ _).symm
    _ = G.add a (G.neg c) := by rw [G.neg_add, G.zero_add]

theorem add_comm_mid (a b c d : Fin N) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc _ _ _
    _ = G.add a (G.add c (G.add b d)) := by
        congr 1; rw [← G.add_assoc, G.add_comm b c, G.add_assoc]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc _ _ _).symm

theorem sub_add_assoc (a b c : Fin N) : G.sub (G.add a b) c = G.add a (G.sub b c) :=
  G.add_assoc a b (G.neg c)

theorem sub_add_comm (a b c : Fin N) : G.sub (G.add a b) c = G.add (G.sub a c) b := by
  unfold sub; rw [G.add_assoc, G.add_comm b (G.neg c), ← G.add_assoc]

theorem sub_sub_eq_add_sub (a b c : Fin N) : G.sub a (G.sub b c) = G.add (G.sub a b) c := by
  unfold sub; rw [G.neg_add_distrib, G.neg_neg, G.add_assoc]

end FinAbGroup

/-! ### Section 2: Cardinality & Subset Combinatorics on `Fin N` -/

def card {N : Nat} (A : Fin N → Bool) : Nat :=
  (List.finRange N).countP A

def nonempty {N : Nat} (A : Fin N → Bool) : Prop :=
  ∃ x : Fin N, A x = true

def subSet {N : Nat} (A B : Fin N → Bool) : Prop :=
  ∀ x : Fin N, A x = true → B x = true

def sunion {N : Nat} (A B : Fin N → Bool) : Fin N → Bool :=
  fun x => A x || B x

def sinter {N : Nat} (A B : Fin N → Bool) : Fin N → Bool :=
  fun x => A x && B x

def sdiff {N : Nat} (A B : Fin N → Bool) : Fin N → Bool :=
  fun x => A x && !(B x)

theorem countP_mono {α : Type} (L : List α) (P Q : α → Bool)
    (h : ∀ x ∈ L, P x = true → Q x = true) : L.countP P ≤ L.countP Q := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    cases hp : P a <;> cases hq : Q a <;> simp_all <;> omega

theorem countP_strict_mono {α : Type} (L : List α) (P Q : α → Bool)
    (h : ∀ x ∈ L, P x = true → Q x = true)
    (hx : ∃ x ∈ L, P x = false ∧ Q x = true) : L.countP P < L.countP Q := by
  induction L with
  | nil => rcases hx with ⟨_, hmem, _⟩; cases hmem
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := countP_mono t P Q (fun x hxt => h x (List.mem_cons_of_mem a hxt))
    rcases hx with ⟨w, hw, hwp, hwq⟩
    rcases List.mem_cons.mp hw with rfl | hwt
    · rw [hwp, hwq]; simp; omega
    · have hlt := ih (fun x hxt => h x (List.mem_cons_of_mem a hxt)) ⟨w, hwt, hwp, hwq⟩
      have ha := h a (List.mem_cons_self ..)
      cases hp : P a <;> cases hq : Q a <;> simp_all <;> omega

theorem countP_union_inter {α : Type} (L : List α) (P Q : α → Bool) :
    L.countP (fun x => P x || Q x) + L.countP (fun x => P x && Q x) =
      L.countP P + L.countP Q := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases P a <;> cases Q a <;> simp <;> omega

theorem countP_sdiff_add {α : Type} (L : List α) (P Q : α → Bool)
    (h : ∀ x ∈ L, Q x = true → P x = true) :
    L.countP (fun x => P x && !(Q x)) + L.countP Q = L.countP P := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    cases hp : P a <;> cases hq : Q a <;> simp_all <;> omega

theorem countP_disjoint_union {α : Type} (L : List α) (P Q : α → Bool)
    (h : ∀ x ∈ L, !(P x && Q x) = true) :
    L.countP (fun x => P x || Q x) = L.countP P + L.countP Q := by
  have hi : L.countP (fun x => P x && Q x) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    have := h x hx
    cases hp : P x <;> cases hq : Q x <;> simp_all
  have := countP_union_inter L P Q
  omega

theorem countP_congr_pred {α : Type} (L : List α) (P Q : α → Bool)
    (h : ∀ x ∈ L, P x = Q x) : L.countP P = L.countP Q := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem card_mono {N : Nat} {A B : Fin N → Bool} (h : subSet A B) : card A ≤ card B :=
  countP_mono (List.finRange N) A B (fun x _ hx => h x hx)

theorem card_strict_mono {N : Nat} {A B : Fin N → Bool} (h : subSet A B)
    (x : Fin N) (ha : A x = false) (hb : B x = true) : card A < card B :=
  countP_strict_mono (List.finRange N) A B (fun y _ hy => h y hy) ⟨x, List.mem_finRange x, ha, hb⟩

theorem card_congr {N : Nat} {A B : Fin N → Bool} (h : ∀ x, A x = B x) : card A = card B :=
  countP_congr_pred (List.finRange N) A B (fun x _ => h x)

theorem card_union_inter {N : Nat} (A B : Fin N → Bool) :
    card (sunion A B) + card (sinter A B) = card A + card B :=
  countP_union_inter (List.finRange N) A B

theorem card_union_le {N : Nat} (A B : Fin N → Bool) :
    card (sunion A B) ≤ card A + card B := by
  have := card_union_inter A B; omega

theorem card_sdiff_add {N : Nat} {A B : Fin N → Bool} (h : subSet B A) :
    card (sdiff A B) + card B = card A :=
  countP_sdiff_add (List.finRange N) A B (fun x _ hx => h x hx)

theorem card_disjoint_union {N : Nat} {A B : Fin N → Bool}
    (h : ∀ x, !(A x && B x) = true) : card (sunion A B) = card A + card B :=
  countP_disjoint_union (List.finRange N) A B (fun x _ => h x)

theorem card_pos_iff {N : Nat} (A : Fin N → Bool) : 0 < card A ↔ nonempty A := by
  unfold card nonempty
  rw [Nat.pos_iff_ne_zero]
  constructor
  · intro hne
    apply Classical.byContradiction
    intro h
    have hall : ∀ x ∈ List.finRange N, A x = false := by
      intro x _
      cases hx : A x
      · rfl
      · exfalso; exact h ⟨x, hx⟩
    have hz : (List.finRange N).countP A = 0 := by
      rw [List.countP_eq_zero]; intro x hx; rw [hall x hx]; decide
    exact hne hz
  · rintro ⟨x, hx⟩ hz
    rw [List.countP_eq_zero] at hz
    have := hz x (List.mem_finRange x)
    rw [hx] at this; exact this rfl

theorem card_le_N {N : Nat} (A : Fin N → Bool) : card A ≤ N := by
  unfold card
  calc (List.finRange N).countP A ≤ (List.finRange N).length := List.countP_le_length
    _ = N := List.length_finRange

theorem card_eq_all {N : Nat} : card (fun _ : Fin N => true) = N := by
  unfold card
  rw [List.countP_eq_length.mpr (fun _ _ => rfl), List.length_finRange]

theorem card_singleton {N : Nat} (a : Fin N) : card (fun x => x == a) = 1 := by
  unfold card
  have hmem : a ∈ List.finRange N := List.mem_finRange a
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  suffices ∀ L : List (Fin N), L.Nodup → (a ∈ L → L.countP (fun x => x == a) = 1) ∧
      (a ∉ L → L.countP (fun x => x == a) = 0) from (this _ hnd).1 hmem
  intro L hL
  induction L with
  | nil => simp
  | cons b t ih =>
    rw [List.nodup_cons] at hL
    have iht := ih hL.2
    constructor
    · intro hm
      rw [List.countP_cons]
      rcases List.mem_cons.mp hm with rfl | hmt
      · simp [iht.2 hL.1]
      · have hne : (b == a) = false := by
          cases hba : (b == a)
          · rfl
          · exfalso; exact hL.1 (beq_iff_eq.mp hba ▸ hmt)
        rw [hne]; simp [iht.1 hmt]
    · intro hnm
      rw [List.countP_cons]
      have hne : (b == a) = false := by
        cases hba : (b == a)
        · rfl
        · exfalso; exact hnm (beq_iff_eq.mp hba ▸ List.mem_cons_self ..)
      have hnt : a ∉ t := fun ht => hnm (List.mem_cons_of_mem b ht)
      rw [hne]; simp [iht.2 hnt]

theorem exists_ne_of_card_gt_one {N : Nat} {A : Fin N → Bool} (hA : 1 < card A) :
    ∃ a b : Fin N, A a = true ∧ A b = true ∧ a ≠ b := by
  rcases (card_pos_iff A).mp (by omega) with ⟨a, ha⟩
  apply Classical.byContradiction
  intro h
  have hsub : subSet A (fun x => x == a) := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp
    · exfalso; exact h ⟨a, x, ha, hx, fun heq => hxa heq.symm⟩
  have hle := card_mono hsub
  rw [card_singleton] at hle
  omega

theorem card_eq_one_iff {N : Nat} {A : Fin N → Bool} :
    card A = 1 ↔ ∃ a : Fin N, ∀ x, A x = (x == a) := by
  constructor
  · intro h1
    rcases (card_pos_iff A).mp (by omega) with ⟨a, ha⟩
    refine ⟨a, fun x => ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · have hfalse : A x = false := by
        cases hx : A x
        · rfl
        · exfalso
          have hsub : subSet (fun y => y == a) A := by
            intro y hy; rw [beq_iff_eq.mp hy]; exact ha
          have hlt := card_strict_mono hsub x (by simp [hxa]) hx
          rw [card_singleton] at hlt; omega
      simp [hxa, hfalse]
  · rintro ⟨a, ha⟩
    rw [card_congr ha, card_singleton]

theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List α), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, L2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L2 := hsub a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x ∈ L2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := nodup_subset_length_le t (L2.erase a) hnd.2 ht
    have hlen : (L2.erase a).length + 1 = L2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < L2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

theorem card_bijection {N M : Nat} (f : Fin N → Fin M) (g : Fin M → Fin N)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (A : Fin N → Bool) (B : Fin M → Bool) (hAB : ∀ x, A x = B (f x)) :
    card A = card B := by
  unfold card
  have hlen : ((List.finRange N).filter A).length = ((List.finRange M).filter B).length := by
    have hnd1 : ((List.finRange N).filter A).Nodup := (List.nodup_finRange N).filter A
    have hnd2 : ((List.finRange M).filter B).Nodup := (List.nodup_finRange M).filter B
    have h1 : (((List.finRange N).filter A).map f).Nodup :=
      List.Pairwise.map f (fun a b hne heq => hne (by have := congrArg g heq; rw [hgf, hgf] at this; exact this)) hnd1
    have hsub1 : ∀ y ∈ ((List.finRange N).filter A).map f, y ∈ (List.finRange M).filter B := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx ⊢
      exact ⟨List.mem_finRange _, by rw [← hAB]; exact hx.2⟩
    have hsub2 : ∀ y ∈ (List.finRange M).filter B, y ∈ ((List.finRange N).filter A).map f := by
      intro y hy
      rw [List.mem_filter] at hy
      exact List.mem_map.mpr ⟨g y, List.mem_filter.mpr ⟨List.mem_finRange _, by rw [hAB, hfg]; exact hy.2⟩, hfg y⟩
    have hle1 := nodup_subset_length_le _ _ h1 hsub1
    have hle2 := nodup_subset_length_le _ _ hnd2 hsub2
    rw [List.length_map] at hle1 hle2
    omega
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact hlen

/-! ### Section 3: Sumsets, Translates, Stabilizers, Coset Decomposition & Quotient Group -/

def translate {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (t : Fin N) : Fin N → Bool :=
  fun x => A (G.sub x t)

def sumset {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) : Fin N → Bool :=
  fun x => (List.finRange N).any (fun a => A a && B (G.sub x a))

def stab {N : Nat} (G : FinAbGroup N) (S : Fin N → Bool) : Fin N → Bool :=
  fun h => (List.finRange N).all (fun x => S x == S (G.add x h))

def IsSubgroup {N : Nat} (G : FinAbGroup N) (H : Fin N → Bool) : Prop :=
  H G.zero = true ∧
  (∀ a b, H a = true → H b = true → H (G.add a b) = true) ∧
  (∀ a, H a = true → H (G.neg a) = true)

def coset {N : Nat} (G : FinAbGroup N) (a : Fin N) (H : Fin N → Bool) : Fin N → Bool :=
  fun x => H (G.sub x a)

section GroupSetLemmas
variable {N : Nat} (G : FinAbGroup N)

theorem card_translate (A : Fin N → Bool) (t : Fin N) :
    card (translate G A t) = card A := by
  symm
  exact card_bijection (fun x => G.add x t) (fun y => G.sub y t)
    (fun y => G.sub_add_cancel y t) (fun x => G.add_sub_cancel x t)
    A (translate G A t) (fun x => by unfold translate; rw [G.add_sub_cancel])

theorem card_coset (a : Fin N) (H : Fin N → Bool) : card (coset G a H) = card H :=
  card_translate G H a

theorem sumset_iff (A B : Fin N → Bool) (x : Fin N) :
    sumset G A B x = true ↔ ∃ a b : Fin N, A a = true ∧ B b = true ∧ G.add a b = x := by
  unfold sumset
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, hab⟩
    rw [Bool.and_eq_true] at hab
    exact ⟨a, G.sub x a, hab.1, hab.2, by rw [G.add_comm, G.sub_add_cancel]⟩
  · rintro ⟨a, b, ha, hb, hadd⟩
    refine ⟨a, List.mem_finRange a, ?_⟩
    rw [Bool.and_eq_true]
    have hsub : G.sub x a = b := by rw [← hadd, G.add_comm a b, G.add_sub_cancel]
    exact ⟨ha, by rw [hsub]; exact hb⟩

theorem sumset_comm (A B : Fin N → Bool) : sumset G A B = sumset G B A := by
  funext x
  cases h1 : sumset G A B x <;> cases h2 : sumset G B A x
  · rfl
  · exfalso
    rcases (sumset_iff G B A x).mp h2 with ⟨b, a, hb, ha, hadd⟩
    have := (sumset_iff G A B x).mpr ⟨a, b, ha, hb, by rw [G.add_comm]; exact hadd⟩
    rw [h1] at this; cases this
  · exfalso
    rcases (sumset_iff G A B x).mp h1 with ⟨a, b, ha, hb, hadd⟩
    have := (sumset_iff G B A x).mpr ⟨b, a, hb, ha, by rw [G.add_comm]; exact hadd⟩
    rw [h2] at this; cases this
  · rfl

theorem sumset_assoc (A B C : Fin N → Bool) :
    sumset G (sumset G A B) C = sumset G A (sumset G B C) := by
  funext x
  cases h1 : sumset G (sumset G A B) C x <;> cases h2 : sumset G A (sumset G B C) x
  · rfl
  · exfalso
    rcases (sumset_iff G A (sumset G B C) x).mp h2 with ⟨a, bc, ha, hbc, hadd⟩
    rcases (sumset_iff G B C bc).mp hbc with ⟨b, c, hb, hc, hbc_eq⟩
    have hab : sumset G A B (G.add a b) = true := (sumset_iff G A B _).mpr ⟨a, b, ha, hb, rfl⟩
    have htot := (sumset_iff G (sumset G A B) C x).mpr
      ⟨G.add a b, c, hab, hc, by rw [G.add_assoc, hbc_eq, hadd]⟩
    rw [h1] at htot; cases htot
  · exfalso
    rcases (sumset_iff G (sumset G A B) C x).mp h1 with ⟨ab, c, hab, hc, hadd⟩
    rcases (sumset_iff G A B ab).mp hab with ⟨a, b, ha, hb, hab_eq⟩
    have hbc : sumset G B C (G.add b c) = true := (sumset_iff G B C _).mpr ⟨b, c, hb, hc, rfl⟩
    have htot := (sumset_iff G A (sumset G B C) x).mpr
      ⟨a, G.add b c, ha, hbc, by rw [← G.add_assoc, hab_eq, hadd]⟩
    rw [h2] at htot; cases htot
  · rfl

theorem sumset_mono {A₁ A₂ B₁ B₂ : Fin N → Bool}
    (hA : subSet A₁ A₂) (hB : subSet B₁ B₂) :
    subSet (sumset G A₁ B₁) (sumset G A₂ B₂) := by
  intro x hx
  rcases (sumset_iff G A₁ B₁ x).mp hx with ⟨a, b, ha, hb, hadd⟩
  exact (sumset_iff G A₂ B₂ x).mpr ⟨a, b, hA a ha, hB b hb, hadd⟩

theorem sumset_union_left (A₁ A₂ B : Fin N → Bool) :
    sumset G (sunion A₁ A₂) B = sunion (sumset G A₁ B) (sumset G A₂ B) := by
  funext x
  cases h1 : sumset G (sunion A₁ A₂) B x <;> cases h2 : sunion (sumset G A₁ B) (sumset G A₂ B) x
  · rfl
  · exfalso
    unfold sunion at h2
    rw [Bool.or_eq_true] at h2
    rcases h2 with hl | hr
    · rcases (sumset_iff G A₁ B x).mp hl with ⟨a, b, ha, hb, hadd⟩
      have := (sumset_iff G (sunion A₁ A₂) B x).mpr ⟨a, b, by unfold sunion; simp [ha], hb, hadd⟩
      rw [h1] at this; cases this
    · rcases (sumset_iff G A₂ B x).mp hr with ⟨a, b, ha, hb, hadd⟩
      have := (sumset_iff G (sunion A₁ A₂) B x).mpr ⟨a, b, by unfold sunion; simp [ha], hb, hadd⟩
      rw [h1] at this; cases this
  · exfalso
    rcases (sumset_iff G (sunion A₁ A₂) B x).mp h1 with ⟨a, b, ha, hb, hadd⟩
    unfold sunion at ha; rw [Bool.or_eq_true] at ha
    unfold sunion at h2
    rcases ha with ha1 | ha2
    · have h := (sumset_iff G A₁ B x).mpr ⟨a, b, ha1, hb, hadd⟩; rw [h] at h2; simp at h2
    · have h := (sumset_iff G A₂ B x).mpr ⟨a, b, ha2, hb, hadd⟩; rw [h] at h2; simp at h2
  · rfl

theorem sumset_translate_right (A B : Fin N → Bool) (t : Fin N) :
    sumset G A (translate G B t) = translate G (sumset G A B) t := by
  funext x
  cases h1 : sumset G A (translate G B t) x <;> cases h2 : translate G (sumset G A B) t x
  · rfl
  · exfalso
    rcases (sumset_iff G A B (G.sub x t)).mp h2 with ⟨a, b, ha, hb, hadd⟩
    have ht : translate G B t (G.add b t) = true := by unfold translate; rw [G.add_sub_cancel]; exact hb
    have hsum : G.add a (G.add b t) = x := by rw [← G.add_assoc, hadd, G.sub_add_cancel]
    have := (sumset_iff G A (translate G B t) x).mpr ⟨a, G.add b t, ha, ht, hsum⟩
    rw [h1] at this; cases this
  · exfalso
    rcases (sumset_iff G A (translate G B t) x).mp h1 with ⟨a, b', ha, hb', hadd⟩
    have hb : B (G.sub b' t) = true := hb'
    have hsum : G.add a (G.sub b' t) = G.sub x t := by
      unfold FinAbGroup.sub; rw [← G.add_assoc, hadd]
    have := (sumset_iff G A B (G.sub x t)).mpr ⟨a, G.sub b' t, ha, hb, hsum⟩
    unfold translate at h2; rw [h2] at this; cases this
  · rfl

theorem sumset_nonempty {A B : Fin N → Bool} (hA : nonempty A) (hB : nonempty B) :
    nonempty (sumset G A B) := by
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩
  exact ⟨G.add a b, (sumset_iff G A B _).mpr ⟨a, b, ha, hb, rfl⟩⟩

theorem card_le_sumset_left {A B : Fin N → Bool} (hB : nonempty B) :
    card A ≤ card (sumset G A B) := by
  rcases hB with ⟨b, hb⟩
  rw [← card_translate G A b]
  apply card_mono
  intro x hx
  unfold translate at hx
  exact (sumset_iff G A B x).mpr ⟨G.sub x b, b, hx, hb, G.sub_add_cancel x b⟩

theorem card_le_sumset_right {A B : Fin N → Bool} (hA : nonempty A) :
    card B ≤ card (sumset G A B) := by
  rw [sumset_comm]; exact card_le_sumset_left G hA

theorem stab_iff (S : Fin N → Bool) (h : Fin N) :
    stab G S h = true ↔ ∀ x : Fin N, S x = S (G.add x h) := by
  unfold stab
  rw [List.all_eq_true]
  constructor
  · intro hall x; exact beq_iff_eq.mp (hall x (List.mem_finRange x))
  · intro hall x _; exact beq_iff_eq.mpr (hall x)

theorem stab_is_subgroup (S : Fin N → Bool) : IsSubgroup G (stab G S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stab_iff]; intro x; rw [G.add_zero]
  · intro a b ha hb
    rw [stab_iff] at ha hb ⊢
    intro x; rw [← G.add_assoc, ← hb (G.add x a), ← ha x]
  · intro a ha
    rw [stab_iff] at ha ⊢
    intro x
    have h1 := ha (G.add x (G.neg a))
    rw [G.add_assoc, G.neg_add, G.add_zero] at h1
    exact h1.symm

theorem stab_card_pos (S : Fin N → Bool) : 0 < card (stab G S) :=
  (card_pos_iff _).mpr ⟨G.zero, (stab_is_subgroup G S).1⟩

theorem stab_translate (S : Fin N → Bool) (t : Fin N) :
    stab G (translate G S t) = stab G S := by
  funext h
  cases h1 : stab G (translate G S t) h <;> cases h2 : stab G S h
  · rfl
  · exfalso
    rw [stab_iff] at h2
    have ht : stab G (translate G S t) h = true := by
      rw [stab_iff]; intro x; unfold translate
      rw [G.sub_add_comm]; exact h2 (G.sub x t)
    rw [h1] at ht; cases ht
  · exfalso
    rw [stab_iff] at h1
    have ht : stab G S h = true := by
      rw [stab_iff]; intro x
      have hx := h1 (G.add x t)
      unfold translate at hx
      rw [G.add_sub_cancel, G.sub_add_comm, G.add_sub_cancel] at hx
      exact hx
    rw [h2] at ht; cases ht
  · rfl

theorem stab_le_sumset_stab (A B : Fin N → Bool) :
    subSet (stab G B) (stab G (sumset G A B)) := by
  intro h hh
  rw [stab_iff] at hh ⊢
  intro x
  cases h1 : sumset G A B x <;> cases h2 : sumset G A B (G.add x h)
  · rfl
  · exfalso
    rcases (sumset_iff G A B (G.add x h)).mp h2 with ⟨a, b, ha, hb, hadd⟩
    have hb' : B (G.sub b h) = true := by
      have := hh (G.sub b h); rw [G.sub_add_cancel] at this; rw [this]; exact hb
    have hsum : G.add a (G.sub b h) = x := by
      rw [← G.sub_add_assoc, hadd, G.add_sub_cancel]
    have := (sumset_iff G A B x).mpr ⟨a, G.sub b h, ha, hb', hsum⟩
    rw [h1] at this; cases this
  · exfalso
    rcases (sumset_iff G A B x).mp h1 with ⟨a, b, ha, hb, hadd⟩
    have hb' : B (G.add b h) = true := by rw [← hh b]; exact hb
    have hsum : G.add a (G.add b h) = G.add x h := by rw [← G.add_assoc, hadd]
    have := (sumset_iff G A B (G.add x h)).mpr ⟨a, G.add b h, ha, hb', hsum⟩
    rw [h2] at this; cases this
  · rfl

theorem sumset_with_subgroup_eq_self {S H : Fin N → Bool}
    (hH : IsSubgroup G H) (hinv : subSet H (stab G S)) :
    sumset G S H = S := by
  funext x
  cases h1 : sumset G S H x <;> cases h2 : S x
  · rfl
  · exfalso
    have := (sumset_iff G S H x).mpr ⟨x, G.zero, h2, hH.1, G.add_zero x⟩
    rw [h1] at this; cases this
  · exfalso
    rcases (sumset_iff G S H x).mp h1 with ⟨s, h, hs, hh, hadd⟩
    have hst := (stab_iff G S h).mp (hinv h hh) s
    rw [hadd] at hst; rw [← hst, hs] at h2; cases h2
  · rfl

theorem sumset_subset_add_subgroup {A H : Fin N → Bool} (hH : IsSubgroup G H) :
    subSet A (sumset G A H) := by
  intro a ha
  exact (sumset_iff G A H a).mpr ⟨a, G.zero, ha, hH.1, G.add_zero a⟩

theorem subgroup_le_stab_sumset_right {A H : Fin N → Bool} (hH : IsSubgroup G H) :
    subSet H (stab G (sumset G A H)) := by
  intro h hh
  have hst : stab G H h = true := by
    rw [stab_iff]; intro x
    cases h1 : H x <;> cases h2 : H (G.add x h)
    · rfl
    · exfalso
      have hx : H x = true := by
        have := hH.2.1 (G.add x h) (G.neg h) h2 (hH.2.2 h hh)
        rw [G.add_assoc, G.add_neg, G.add_zero] at this; exact this
      rw [h1] at hx; cases hx
    · exfalso
      have := hH.2.1 x h h1 hh
      rw [h2] at this; cases this
    · rfl
  exact stab_le_sumset_stab G A H h hst

theorem subgroup_eq_sumset_self {H : Fin N → Bool} (hH : IsSubgroup G H) :
    sumset G H H = H := by
  funext x
  cases h1 : sumset G H H x <;> cases h2 : H x
  · rfl
  · exfalso
    have := (sumset_iff G H H x).mpr ⟨x, G.zero, h2, hH.1, G.add_zero x⟩
    rw [h1] at this; cases this
  · exfalso
    rcases (sumset_iff G H H x).mp h1 with ⟨a, b, ha, hb, hadd⟩
    rw [← hadd] at h2; rw [hH.2.1 a b ha hb] at h2; cases h2
  · rfl

theorem coset_disjoint_or_eq {H : Fin N → Bool} (hH : IsSubgroup G H) (a b : Fin N) :
    coset G a H = coset G b H ∨ ∀ x, !(coset G a H x && coset G b H x) = true := by
  by_cases hab : H (G.sub a b) = true
  · left
    funext x
    unfold coset
    cases h1 : H (G.sub x a) <;> cases h2 : H (G.sub x b)
    · rfl
    · exfalso
      have hxa : H (G.sub x a) = true := by
        have := hH.2.1 (G.sub x b) (G.neg (G.sub a b)) h2 (hH.2.2 _ hab)
        rw [G.neg_sub, G.sub_add_sub] at this; exact this
      rw [h1] at hxa; cases hxa
    · exfalso
      have hxb : H (G.sub x b) = true := by
        have := hH.2.1 (G.sub x a) (G.sub a b) h1 hab
        rw [G.sub_add_sub] at this; exact this
      rw [h2] at hxb; cases hxb
    · rfl
  · right
    intro x
    cases h1 : coset G a H x <;> cases h2 : coset G b H x
    · rfl
    · rfl
    · rfl
    · exfalso
      unfold coset at h1 h2
      have hba : H (G.sub a b) = true := by
        have := hH.2.1 (G.neg (G.sub x a)) (G.sub x b) (hH.2.2 _ h1) h2
        rw [G.neg_sub, G.sub_add_sub] at this; exact this
      exact hab hba

/-! #### Canonical Coset Representatives, Lagrange's Theorem & Quotient Group `G / H` -/

def repAux (H : Fin N → Bool) (x : Fin N) : List (Fin N) → Fin N
  | [] => x
  | y :: t => if H (G.sub y x) then y else repAux H x t

def rep (H : Fin N → Bool) (x : Fin N) : Fin N :=
  repAux G H x (List.finRange N)

theorem repAux_congr (H : Fin N → Bool) (x y : Fin N) (L : List (Fin N))
    (hx : ∃ z ∈ L, H (G.sub z x) = true)
    (hiff : ∀ z : Fin N, H (G.sub z x) = H (G.sub z y)) :
    repAux G H x L = repAux G H y L := by
  induction L with
  | nil => rcases hx with ⟨_, hm, _⟩; cases hm
  | cons a t ih =>
    unfold repAux
    rw [hiff a]
    cases ha : H (G.sub a y)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hxt : ∃ z ∈ t, H (G.sub z x) = true := by
        rcases hx with ⟨z, hz, hzx⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · rw [hiff z, ha] at hzx; cases hzx
        · exact ⟨z, hzt, hzx⟩
      exact ih hxt
    · simp only [↓reduceIte]

theorem repAux_mem_coset (H : Fin N → Bool) (x : Fin N) (L : List (Fin N))
    (hx : ∃ z ∈ L, H (G.sub z x) = true) :
    H (G.sub (repAux G H x L) x) = true := by
  induction L with
  | nil => rcases hx with ⟨_, hm, _⟩; cases hm
  | cons a t ih =>
    unfold repAux
    cases ha : H (G.sub a x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hxt : ∃ z ∈ t, H (G.sub z x) = true := by
        rcases hx with ⟨z, hz, hzx⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · rw [ha] at hzx; cases hzx
        · exact ⟨z, hzt, hzx⟩
      exact ih hxt
    · simp only [↓reduceIte]; exact ha

theorem rep_mem_coset {H : Fin N → Bool} (hH : IsSubgroup G H) (x : Fin N) :
    H (G.sub (rep G H x) x) = true :=
  repAux_mem_coset G H x (List.finRange N) ⟨x, List.mem_finRange x, by rw [G.sub_self]; exact hH.1⟩

theorem rep_eq_of_diff_mem {H : Fin N → Bool} (hH : IsSubgroup G H) {x y : Fin N}
    (hxy : H (G.sub x y) = true) : rep G H x = rep G H y := by
  apply repAux_congr G H x y (List.finRange N)
    ⟨x, List.mem_finRange x, by rw [G.sub_self]; exact hH.1⟩
  intro z
  cases h1 : H (G.sub z x) <;> cases h2 : H (G.sub z y)
  · rfl
  · exfalso
    have hzx : H (G.sub z x) = true := by
      have := hH.2.1 (G.sub z y) (G.neg (G.sub x y)) h2 (hH.2.2 _ hxy)
      rw [G.neg_sub, G.sub_add_sub] at this; exact this
    rw [h1] at hzx; cases hzx
  · exfalso
    have hzy : H (G.sub z y) = true := by
      have := hH.2.1 (G.sub z x) (G.sub x y) h1 hxy
      rw [G.sub_add_sub] at this; exact this
    rw [h2] at hzy; cases hzy
  · rfl

theorem rep_eq_iff {H : Fin N → Bool} (hH : IsSubgroup G H) (x y : Fin N) :
    rep G H x = rep G H y ↔ H (G.sub x y) = true := by
  constructor
  · intro heq
    have hx := rep_mem_coset G hH x
    have hy := rep_mem_coset G hH y
    rw [heq] at hx
    have := hH.2.1 (G.neg (G.sub (rep G H y) x)) (G.sub (rep G H y) y) (hH.2.2 _ hx) hy
    rw [G.neg_sub, G.sub_add_sub] at this; exact this
  · exact rep_eq_of_diff_mem G hH

theorem rep_idemp {H : Fin N → Bool} (hH : IsSubgroup G H) (x : Fin N) :
    rep G H (rep G H x) = rep G H x :=
  rep_eq_of_diff_mem G hH (rep_mem_coset G hH x)

theorem rep_add_left {H : Fin N → Bool} (hH : IsSubgroup G H) (x y : Fin N) :
    rep G H (G.add (rep G H x) y) = rep G H (G.add x y) := by
  apply rep_eq_of_diff_mem G hH
  have hsub : G.sub (G.add (rep G H x) y) (G.add x y) = G.sub (rep G H x) x := by
    unfold FinAbGroup.sub
    rw [G.neg_add_distrib, G.add_comm_mid, G.add_neg, G.add_zero]
  rw [hsub]
  exact rep_mem_coset G hH x

def repsList (H : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter (fun x => rep G H x == x)

theorem repsList_nodup (H : Fin N → Bool) : (repsList G H).Nodup :=
  (List.nodup_finRange N).filter _

theorem mem_repsList_iff (H : Fin N → Bool) (r : Fin N) :
    r ∈ repsList G H ↔ rep G H r = r := by
  unfold repsList
  rw [List.mem_filter]
  exact ⟨fun h => beq_iff_eq.mp h.2, fun h => ⟨List.mem_finRange r, beq_iff_eq.mpr h⟩⟩

theorem rep_mem_repsList {H : Fin N → Bool} (hH : IsSubgroup G H) (x : Fin N) :
    rep G H x ∈ repsList G H :=
  (mem_repsList_iff G H _).mpr (rep_idemp G hH x)

theorem repsList_length_pos {H : Fin N → Bool} (hH : IsSubgroup G H) :
    0 < (repsList G H).length :=
  List.length_pos_of_mem (rep_mem_repsList G hH G.zero)

/-- Partitioning `countP P L` by a classifier `f : α → β` over a nodup list `R` of values. -/
theorem countP_partition_sum {α β : Type} [DecidableEq β]
    (L : List α) (R : List β) (hR : R.Nodup) (f : α → β) (P : α → Bool)
    (hcover : ∀ x ∈ L, P x = true → f x ∈ R) :
    L.countP P = (R.map (fun r => L.countP (fun x => P x && decide (f x = r)))).sum := by
  induction R generalizing P with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [List.countP_eq_zero]
    intro x hx hp
    exact absurd (hcover x hx hp) (by simp)
  | cons r t ih =>
    rw [List.nodup_cons] at hR
    simp only [List.map_cons, List.sum_cons]
    have hsplit : L.countP P = L.countP (fun x => P x && decide (f x = r)) +
        L.countP (fun x => P x && !(decide (f x = r))) := by
      have hsub : ∀ x ∈ L, (P x && decide (f x = r)) = true → P x = true := by
        intro x _ hx; rw [Bool.and_eq_true] at hx; exact hx.1
      have hd := countP_sdiff_add L P (fun x => P x && decide (f x = r)) hsub
      have hcongr : L.countP (fun x => P x && !(P x && decide (f x = r))) =
          L.countP (fun x => P x && !(decide (f x = r))) := by
        apply countP_congr_pred; intro x _; cases P x <;> cases decide (f x = r) <;> rfl
      rw [hcongr] at hd; omega
    rw [hsplit]; congr 1
    have hcovt : ∀ x ∈ L, (P x && !(decide (f x = r))) = true → f x ∈ t := by
      intro x hx hpx
      rw [Bool.and_eq_true] at hpx
      have hmem := hcover x hx hpx.1
      rcases List.mem_cons.mp hmem with heq | hmt
      · rw [heq] at hpx; simp at hpx
      · exact hmt
    rw [ih hR.2 (fun x => P x && !(decide (f x = r))) hcovt]
    congr 1
    apply List.map_congr_left
    intro s hs
    apply countP_congr_pred
    intro x _
    by_cases hfx : f x = s
    · have hsne : s ≠ r := fun heq => hR.1 (heq ▸ hs)
      simp [hfx, hsne]
    · simp [hfx]

theorem sum_map_ite_const {α : Type} (L : List α) (P : α → Bool) (c : Nat) :
    (L.map (fun x => if P x then c else 0)).sum = c * L.countP P := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases P a <;> simp [Nat.mul_add] <;> omega

/-- **COSEST CARDINALITY FORMULA (`card_invariant_eq_mul`):**
    If `S` is `H`-invariant (`H ⊆ Stab(S)`), then `card S = card H * (repsList G H).countP S`. -/
theorem card_invariant_eq_mul {S H : Fin N → Bool}
    (hH : IsSubgroup G H) (hinv : subSet H (stab G S)) :
    card S = card H * (repsList G H).countP S := by
  unfold card
  rw [countP_partition_sum (List.finRange N) (repsList G H) (repsList_nodup G H)
      (rep G H) S (fun x _ _ => rep_mem_repsList G hH x)]
  rw [← sum_map_ite_const (repsList G H) S ((List.finRange N).countP H)]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrr : rep G H r = r := (mem_repsList_iff G H r).mp hr
  cases hsr : S r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.countP_eq_zero]
    intro x _ hxs
    rw [Bool.and_eq_true, decide_eq_true_eq] at hxs
    have hdiff : H (G.sub x r) = true := (rep_eq_iff G hH x r).mp (hxs.2.trans hrr.symm)
    have hst := (stab_iff G S (G.sub x r)).mp (hinv _ hdiff) r
    rw [G.add_comm r (G.sub x r), G.sub_add_cancel] at hst
    rw [hsr, hxs.1] at hst; cases hst
  · simp only [↓reduceIte]
    have hpred : ∀ x : Fin N, (S x && decide (rep G H x = r)) = coset G r H x := by
      intro x
      unfold coset
      cases hcx : H (G.sub x r)
      · have hne : rep G H x ≠ r := fun heq => by
          have := (rep_eq_iff G hH x r).mp (heq.trans hrr.symm)
          rw [hcx] at this; cases this
        simp [hne]
      · have heq : rep G H x = r := (rep_eq_iff G hH x r).mpr hcx |>.trans hrr
        have hst := (stab_iff G S (G.sub x r)).mp (hinv _ hcx) r
        rw [G.add_comm r (G.sub x r), G.sub_add_cancel] at hst
        have hsx : S x = true := by rw [← hst]; exact hsr
        simp [heq, hsx]
    calc (List.finRange N).countP (fun x => S x && decide (rep G H x = r))
        = card (coset G r H) := card_congr hpred
      _ = card H := card_coset G r H

theorem card_invariant_dvd {S H : Fin N → Bool}
    (hH : IsSubgroup G H) (hinv : subSet H (stab G S)) :
    card H ∣ card S :=
  ⟨(repsList G H).countP S, card_invariant_eq_mul G hH hinv⟩

/-- **LAGRANGE'S THEOREM** for every finite abelian group `G` on `Fin N`! -/
theorem lagrange_subgroup_dvd {H : Fin N → Bool} (hH : IsSubgroup G H) :
    card H ∣ N := by
  have htriv : subSet H (stab G (fun _ => true)) := by
    intro h _; rw [stab_iff]; intro _; rfl
  have h := card_invariant_dvd G hH htriv
  rwa [card_eq_all] at h

theorem repsList_countP_le_card {A H : Fin N → Bool} (hH : IsSubgroup G H) :
    (repsList G H).countP (sumset G A H) ≤ card A := by
  have hne : ∀ r ∈ repsList G H, sumset G A H r = true →
      1 ≤ (List.finRange N).countP (fun x => A x && decide (rep G H x = r)) := by
    intro r hr hsr
    have hrr : rep G H r = r := (mem_repsList_iff G H r).mp hr
    rcases (sumset_iff G A H r).mp hsr with ⟨a, h, ha, hh, hadd⟩
    have hsub : G.sub a r = G.neg h := by
      rw [← hadd]; unfold FinAbGroup.sub
      rw [G.neg_add_distrib, ← G.add_assoc, G.add_neg, G.zero_add]
    have har : rep G H a = r := ((rep_eq_iff G hH a r).mpr (by rw [hsub]; exact hH.2.2 h hh)).trans hrr
    have hpos : 0 < (List.finRange N).countP (fun x => A x && decide (rep G H x = r)) := by
      have := (card_pos_iff (fun x => A x && decide (rep G H x = r))).mpr ⟨a, by simp [ha, har]⟩
      exact this
    omega
  have hpart := countP_partition_sum (List.finRange N) (repsList G H) (repsList_nodup G H)
    (rep G H) A (fun x _ _ => rep_mem_repsList G hH x)
  unfold card; rw [hpart]
  suffices ∀ R : List (Fin N), (∀ r ∈ R, sumset G A H r = true →
      1 ≤ (List.finRange N).countP (fun x => A x && decide (rep G H x = r))) →
      R.countP (sumset G A H) ≤ (R.map (fun r => (List.finRange N).countP (fun x => A x && decide (rep G H x = r)))).sum from
    this (repsList G H) hne
  intro R hR
  induction R with
  | nil => simp
  | cons r t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    have iht := ih (fun s hs => hR s (List.mem_cons_of_mem r hs))
    cases hsr : sumset G A H r
    · simp; omega
    · have h1 := hR r (List.mem_cons_self ..) hsr; simp; omega

/-! #### Quotient Group `G / H` on `Fin (repsList G H).length` -/

def toRep {H : Fin N → Bool} (i : Fin (repsList G H).length) : Fin N :=
  (repsList G H)[i.val]

def ofRep {H : Fin N → Bool} (hH : IsSubgroup G H) (x : Fin N) : Fin (repsList G H).length :=
  ⟨(repsList G H).idxOf (rep G H x),
   List.idxOf_lt_length_of_mem (rep_mem_repsList G hH x)⟩

theorem toRep_ofRep {H : Fin N → Bool} (hH : IsSubgroup G H) (x : Fin N) :
    toRep G (ofRep G hH x) = rep G H x := by
  unfold toRep ofRep
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (rep_mem_repsList G hH x))

theorem ofRep_toRep {H : Fin N → Bool} (hH : IsSubgroup G H) (i : Fin (repsList G H).length) :
    ofRep G hH (toRep G i) = i := by
  apply Fin.ext
  unfold ofRep toRep
  have hmem : (repsList G H)[i.val] ∈ repsList G H := List.getElem_mem i.isLt
  have hid : rep G H (repsList G H)[i.val] = (repsList G H)[i.val] :=
    (mem_repsList_iff G H _).mp hmem
  simp only [hid]
  exact List.Nodup.idxOf_getElem (repsList_nodup G H) i.val i.isLt

def quotGroup {H : Fin N → Bool} (hH : IsSubgroup G H) : FinAbGroup (repsList G H).length where
  hn := repsList_length_pos G hH
  add i j := ofRep G hH (G.add (toRep G i) (toRep G j))
  zero := ofRep G hH G.zero
  neg i := ofRep G hH (G.neg (toRep G i))
  add_assoc i j k := by
    apply Fin.ext
    change (repsList G H).idxOf (rep G H (G.add (toRep G (ofRep G hH (G.add (toRep G i) (toRep G j)))) (toRep G k))) =
           (repsList G H).idxOf (rep G H (G.add (toRep G i) (toRep G (ofRep G hH (G.add (toRep G j) (toRep G k))))))
    rw [toRep_ofRep, toRep_ofRep]
    congr 1
    rw [rep_add_left G hH]
    rw [G.add_comm (toRep G i) (rep G H (G.add (toRep G j) (toRep G k))), rep_add_left G hH,
        G.add_comm (G.add (toRep G j) (toRep G k)) (toRep G i), G.add_assoc]
  add_comm i j := by
    apply Fin.ext; unfold ofRep; simp only [G.add_comm]
  add_zero i := by
    have h : rep G H (G.add (toRep G i) (rep G H G.zero)) = rep G H (toRep G i) := by
      rw [G.add_comm, rep_add_left G hH, G.zero_add]
    calc ofRep G hH (G.add (toRep G i) (toRep G (ofRep G hH G.zero)))
        = ofRep G hH (G.add (toRep G i) (rep G H G.zero)) := by rw [toRep_ofRep]
      _ = ofRep G hH (toRep G i) := by apply Fin.ext; unfold ofRep; simp only [h]
      _ = i := ofRep_toRep G hH i
  add_neg i := by
    apply Fin.ext
    change (repsList G H).idxOf (rep G H (G.add (toRep G i) (toRep G (ofRep G hH (G.neg (toRep G i)))))) =
           (repsList G H).idxOf (rep G H G.zero)
    rw [toRep_ofRep]
    congr 1
    rw [G.add_comm, rep_add_left G hH, G.neg_add]

def projSet {H : Fin N → Bool} (A : Fin N → Bool) : Fin (repsList G H).length → Bool :=
  fun i => sumset G A H (toRep G i)

theorem card_projSet_eq_countP {H : Fin N → Bool} (A : Fin N → Bool) :
    card (projSet G (H := H) A) = (repsList G H).countP (sumset G A H) := by
  unfold card projSet toRep
  have hmap : (List.finRange (repsList G H).length).map (fun i => (repsList G H)[i.val]) = repsList G H := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp
  have hcp := List.countP_map (p := sumset G A H) (f := fun i : Fin (repsList G H).length => (repsList G H)[i.val]) (l := List.finRange (repsList G H).length)
  rw [hmap] at hcp
  exact hcp.symm

theorem card_sumset_H_eq_mul_proj {H : Fin N → Bool} (hH : IsSubgroup G H) (A : Fin N → Bool) :
    card (sumset G A H) = card H * card (projSet G (H := H) A) := by
  rw [card_projSet_eq_countP]
  exact card_invariant_eq_mul G hH (subgroup_le_stab_sumset_right G hH)

theorem card_projSet_le_card {H : Fin N → Bool} (hH : IsSubgroup G H) (A : Fin N → Bool) :
    card (projSet G (H := H) A) ≤ card A := by
  rw [card_projSet_eq_countP]
  exact repsList_countP_le_card G hH

theorem projSet_sumset {H : Fin N → Bool} (hH : IsSubgroup G H) (A B : Fin N → Bool) :
    projSet G (H := H) (sumset G A B) =
      sumset (quotGroup G hH) (projSet G (H := H) A) (projSet G (H := H) B) := by
  funext k
  cases h1 : projSet G (H := H) (sumset G A B) k <;>
  cases h2 : sumset (quotGroup G hH) (projSet G (H := H) A) (projSet G (H := H) B) k
  · rfl
  · exfalso
    rcases (sumset_iff (quotGroup G hH) _ _ k).mp h2 with ⟨i, j, hi, hj, hij⟩
    unfold projSet at hi hj h1
    rcases (sumset_iff G A H (toRep G i)).mp hi with ⟨a, ha1, ha, hha1, heq1⟩
    rcases (sumset_iff G B H (toRep G j)).mp hj with ⟨b, hb1, hb, hhb1, heq2⟩
    have hrepk : toRep G k = rep G H (G.add (toRep G i) (toRep G j)) := by
      have := congrArg (toRep G) hij
      exact this.symm.trans (toRep_ofRep G hH _)
    have hdiff : H (G.sub (toRep G k) (G.add a b)) = true := by
      have h1' : H (G.sub (toRep G k) (G.add (toRep G i) (toRep G j))) = true := by
        rw [hrepk]; exact rep_mem_coset G hH _
      have h2' : G.sub (G.add (toRep G i) (toRep G j)) (G.add a b) = G.add ha1 hb1 := by
        rw [← heq1, ← heq2]; unfold FinAbGroup.sub
        rw [G.add_comm_mid a ha1 b hb1, G.add_comm (G.add a b), G.add_assoc, G.add_neg, G.add_zero]
      have h2'' : H (G.sub (G.add (toRep G i) (toRep G j)) (G.add a b)) = true := by
        rw [h2']; exact hH.2.1 ha1 hb1 hha1 hhb1
      have := hH.2.1 _ _ h1' h2''
      rw [G.sub_add_sub] at this; exact this
    have hab : sumset G A B (G.add a b) = true := (sumset_iff G A B _).mpr ⟨a, b, ha, hb, rfl⟩
    have hres := (sumset_iff G (sumset G A B) H (toRep G k)).mpr
      ⟨G.add a b, G.sub (toRep G k) (G.add a b), hab, hdiff, by rw [G.add_comm, G.sub_add_cancel]⟩
    rw [h1] at hres; cases hres
  · exfalso
    unfold projSet at h1
    rcases (sumset_iff G (sumset G A B) H (toRep G k)).mp h1 with ⟨ab, h, hab, hh, hadd⟩
    rcases (sumset_iff G A B ab).mp hab with ⟨a, b, ha, hb, hab_eq⟩
    let i := ofRep G hH a
    let j := ofRep G hH b
    have hi : projSet G (H := H) A i = true := by
      unfold projSet; rw [toRep_ofRep]
      exact (sumset_iff G A H _).mpr ⟨a, G.sub (rep G H a) a, ha, rep_mem_coset G hH a, by rw [G.add_comm, G.sub_add_cancel]⟩
    have hj : projSet G (H := H) B j = true := by
      unfold projSet; rw [toRep_ofRep]
      exact (sumset_iff G B H _).mpr ⟨b, G.sub (rep G H b) b, hb, rep_mem_coset G hH b, by rw [G.add_comm, G.sub_add_cancel]⟩
    have hij : (quotGroup G hH).add i j = k := by
      have hrep_eq : rep G H (G.add (rep G H a) (rep G H b)) = toRep G k := by
        rw [rep_add_left G hH, G.add_comm a, rep_add_left G hH, G.add_comm b a, hab_eq]
        have hdk : H (G.sub ab (toRep G k)) = true := by
          rw [← hadd]; unfold FinAbGroup.sub; rw [G.neg_add_distrib, ← G.add_assoc, G.add_neg, G.zero_add]
          exact hH.2.2 h hh
        have hmem : toRep G k ∈ repsList G H := List.getElem_mem k.isLt
        exact (rep_eq_of_diff_mem G hH hdk).trans ((mem_repsList_iff G H _).mp hmem)
      apply Fin.ext
      change (repsList G H).idxOf (rep G H (G.add (toRep G i) (toRep G j))) = k.val
      rw [toRep_ofRep, toRep_ofRep, hrep_eq]
      exact List.Nodup.idxOf_getElem (repsList_nodup G H) k.val k.isLt
    have hres := (sumset_iff (quotGroup G hH) _ _ k).mpr ⟨i, j, hi, hj, hij⟩
    rw [h2] at hres; cases hres
  · rfl

theorem projSet_stab_trivial {S : Fin N → Bool} :
    card (stab (quotGroup G (stab_is_subgroup G S)) (projSet G (H := stab G S) S)) = 1 := by
  let H := stab G S
  let hH := stab_is_subgroup G S
  rw [card_eq_one_iff]
  refine ⟨(quotGroup G hH).zero, fun q => ?_⟩
  by_cases hqz : q = (quotGroup G hH).zero
  · subst hqz; simp [(stab_is_subgroup (quotGroup G hH) _).1]
  · have hqne : (q == (quotGroup G hH).zero) = false := by
      cases h : (q == (quotGroup G hH).zero)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hqz
    rw [hqne]
    cases hst : stab (quotGroup G hH) (projSet G (H := H) S) q
    · rfl
    · exfalso
      have hq_in_H : H (toRep G q) = true := by
        rw [stab_iff]
        intro x
        have hqst := (stab_iff (quotGroup G hH) (projSet G (H := H) S) q).mp hst (ofRep G hH x)
        unfold projSet at hqst
        have hSH : sumset G S H = S := sumset_with_subgroup_eq_self G hH (fun _ hx => hx)
        rw [hSH] at hqst
        have hx1 : S (toRep G (ofRep G hH x)) = S x := by
          rw [toRep_ofRep]
          have hd := rep_mem_coset G hH x
          have := (stab_iff G S _).mp hd x
          rw [G.add_comm x, G.sub_add_cancel] at this; exact this.symm
        have hx2 : S (toRep G ((quotGroup G hH).add (ofRep G hH x) q)) = S (G.add x (toRep G q)) := by
          change S (toRep G (ofRep G hH (G.add (toRep G (ofRep G hH x)) (toRep G q)))) = _
          rw [toRep_ofRep, toRep_ofRep, rep_add_left G hH]
          have hd := rep_mem_coset G hH (G.add x (toRep G q))
          have := (stab_iff G S _).mp hd (G.add x (toRep G q))
          rw [G.add_comm (G.add x (toRep G q)), G.sub_add_cancel] at this; exact this.symm
        rw [hx1, hx2] at hqst; exact hqst
      have hq_eq : q = (quotGroup G hH).zero := by
        rw [← ofRep_toRep G hH q]
        apply Fin.ext
        change (repsList G H).idxOf (rep G H (toRep G q)) = (repsList G H).idxOf (rep G H G.zero)
        congr 1
        apply rep_eq_of_diff_mem G hH; rw [G.sub_zero]; exact hq_in_H
      exact hqz hq_eq

end GroupSetLemmas

/-! ### Section 4: Matt DeVos (2013) Convergent Proof of Kneser's Addition Theorem -/

/-- Helper: If `h ∉ stab G B`, then there exists `b ∈ B` with `b + h ∉ B`. -/
theorem exists_mem_add_not_mem_of_not_stab {N : Nat} (G : FinAbGroup N)
    {B : Fin N → Bool} {h : Fin N} (hnot : stab G B h = false) :
    ∃ b : Fin N, B b = true ∧ B (G.add b h) = false := by
  apply Classical.byContradiction
  intro hall
  have hsub : subSet B (translate G B (G.neg h)) := by
    intro b hb
    unfold translate FinAbGroup.sub
    rw [G.neg_neg]
    cases hbh : B (G.add b h)
    · exfalso; exact hall ⟨b, hb, hbh⟩
    · rfl
  have heq : ∀ x, B x = translate G B (G.neg h) x := by
    intro x
    cases hbx : B x
    · cases htx : translate G B (G.neg h) x
      · rfl
      · exfalso
        have hlt := card_strict_mono hsub x hbx htx
        rw [card_translate] at hlt; omega
    · exact (hsub x hbx).symm
  have hst : stab G B h = true := by
    rw [stab_iff]; intro x
    have := heq x
    unfold translate FinAbGroup.sub at this
    rw [G.neg_neg] at this; exact this
  rw [hnot] at hst; cases hst

/-- Helper: If `C` is a union of full `H`-cosets and `W ⊆ c + H` is a nonempty proper subset
    of a single `H`-coset disjoint from `C`, then `stab G (C ∪ W) = stab G W ⊊ H`. -/
theorem stab_union_proper_coset_slice {N : Nat} (G : FinAbGroup N)
    {C H W : Fin N → Bool} {c : Fin N}
    (hH : IsSubgroup G H) (hCinv : subSet H (stab G C))
    (hWne : nonempty W) (hWsub : subSet W (coset G c H))
    (hWprop : ∃ z, coset G c H z = true ∧ W z = false)
    (hdisj : ∀ x, !(C x && coset G c H x) = true) :
    stab G (sunion C W) = stab G W ∧
    subSet (stab G W) H ∧
    card (stab G W) < card H := by
  have hWst_sub_H : subSet (stab G W) H := by
    intro h hh
    rcases hWne with ⟨w, hw⟩
    have hwh : W (G.add w h) = true := by rw [← (stab_iff G W h).mp hh w]; exact hw
    have h1 := hWsub w hw
    have h2 := hWsub (G.add w h) hwh
    unfold coset at h1 h2
    have hdiff : G.sub (G.add w h) c = G.add (G.sub w c) h := G.sub_add_comm w h c
    rw [hdiff] at h2
    have := hH.2.1 (G.neg (G.sub w c)) (G.add (G.sub w c) h) (hH.2.2 _ h1) h2
    rw [← G.add_assoc, G.neg_add, G.zero_add] at this; exact this
  have hlt : card (stab G W) < card H := by
    rcases hWne with ⟨w, hw⟩
    rcases hWprop with ⟨z, hzc, hzw⟩
    have hzwH : H (G.sub z w) = true := by
      have h1 := hWsub w hw
      unfold coset at h1 hzc
      have := hH.2.1 (G.sub z c) (G.neg (G.sub w c)) hzc (hH.2.2 _ h1)
      rw [G.neg_sub, G.sub_add_sub] at this; exact this
    have hnot : stab G W (G.sub z w) = false := by
      cases hs : stab G W (G.sub z w)
      · rfl
      · exfalso
        have := (stab_iff G W (G.sub z w)).mp hs w
        rw [G.add_comm w, G.sub_add_cancel, hw, hzw] at this; cases this
    exact card_strict_mono hWst_sub_H (G.sub z w) hnot hzwH
  have hstab_eq : stab G (sunion C W) = stab G W := by
    funext h
    cases h1 : stab G (sunion C W) h <;> cases h2 : stab G W h
    · rfl
    · exfalso
      have hhH : H h = true := hWst_sub_H h h2
      have hCh : stab G C h = true := hCinv h hhH
      have hst : stab G (sunion C W) h = true := by
        rw [stab_iff]; intro x; unfold sunion
        rw [(stab_iff G C h).mp hCh x, (stab_iff G W h).mp h2 x]
      rw [h1] at hst; cases hst
    · exfalso
      -- Show h ∈ H first: otherwise c + H shifts into a disjoint H-coset where sunion C W
      -- either has 0 elements or |H| elements, contradicting 0 < |W| < |H|!
      have hhH : H h = true := by
        apply Classical.byContradiction
        intro hnotH
        have hdisj_shift : ∀ x, !(coset G c H x && coset G (G.add c h) H x) = true := by
          rcases coset_disjoint_or_eq G hH c (G.add c h) with heq | hdj
          · exfalso
            have hcc := congrFun heq c
            unfold coset at hcc
            rw [G.sub_self, hH.1] at hcc
            have hsub : G.sub c (G.add c h) = G.neg h := by
              unfold FinAbGroup.sub; rw [G.neg_add_distrib, ← G.add_assoc, G.add_neg, G.zero_add]
            rw [hsub] at hcc
            exact hnotH (by have := hH.2.2 _ hcc.symm; rwa [G.neg_neg] at this)
          · exact hdj
        have hCW_on_c : ∀ x, coset G c H x = true → sunion C W x = W x := by
          intro x hx
          have hcx : C x = false := by
            have hd := hdisj x; rw [hx] at hd; cases hcx' : C x <;> simp_all
          unfold sunion; simp [hcx]
        have hW_on_ch : ∀ x, coset G (G.add c h) H x = true → W x = false := by
          intro x hx
          cases hwx : W x
          · rfl
          · exfalso
            have hd := hdisj_shift x
            rw [hWsub x hwx, hx] at hd; cases hd
        -- For every x ∈ c + H: sunion C W (x + h) = C (x + h) = C (c + h) (constant!)
        rcases hWne with ⟨w, hw⟩
        rcases hWprop with ⟨z, hzc, hzw⟩
        have hwc : coset G c H w = true := hWsub w hw
        have hwh_cos : coset G (G.add c h) H (G.add w h) = true := by
          unfold coset at hwc ⊢
          have hsub : G.sub (G.add w h) (G.add c h) = G.sub w c := by
            unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.add_comm_mid, G.add_neg, G.add_zero]
          rw [hsub]; exact hwc
        have hzh_cos : coset G (G.add c h) H (G.add z h) = true := by
          unfold coset at hzc ⊢
          have hsub : G.sub (G.add z h) (G.add c h) = G.sub z c := by
            unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.add_comm_mid, G.add_neg, G.add_zero]
          rw [hsub]; exact hzc
        have hdiff_wz : H (G.sub (G.add z h) (G.add w h)) = true := by
          unfold coset at hwc hzc
          have hsub : G.sub (G.add z h) (G.add w h) = G.sub z w := by
            unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.add_comm_mid, G.add_neg, G.add_zero]
          rw [hsub]
          have := hH.2.1 (G.sub z c) (G.neg (G.sub w c)) hzc (hH.2.2 _ hwc)
          rw [G.neg_sub, G.sub_add_sub] at this; exact this
        have hC_same : C (G.add w h) = C (G.add z h) := by
          have := (stab_iff G C _).mp (hCinv _ hdiff_wz) (G.add w h)
          rw [G.add_comm (G.add w h), G.sub_add_cancel] at this; exact this
        have h1w := (stab_iff G (sunion C W) h).mp h1 w
        have h1z := (stab_iff G (sunion C W) h).mp h1 z
        rw [hCW_on_c w hwc, hw] at h1w
        rw [hCW_on_c z hzc, hzw] at h1z
        unfold sunion at h1w h1z
        rw [hW_on_ch _ hwh_cos, Bool.or_false] at h1w
        rw [hW_on_ch _ hzh_cos, Bool.or_false] at h1z
        rw [← h1w, ← h1z] at hC_same; cases hC_same
      -- Now h ∈ H, so h stabilizes C and preserves coset c + H, hence stabilizes W!
      have hCh : stab G C h = true := hCinv h hhH
      have hstW : stab G W h = true := by
        rw [stab_iff]; intro x
        by_cases hxc : coset G c H x = true
        · have hxhc : coset G c H (G.add x h) = true := by
            unfold coset at hxc ⊢; rw [G.sub_add_comm]; exact hH.2.1 _ _ hxc hhH
          have hcx : C x = false := by have hd := hdisj x; rw [hxc] at hd; cases hx' : C x <;> simp_all
          have hcxh : C (G.add x h) = false := by
            have hd := hdisj (G.add x h); rw [hxhc] at hd; cases hx' : C (G.add x h) <;> simp_all
          have h1x := (stab_iff G (sunion C W) h).mp h1 x
          unfold sunion at h1x; rw [hcx, hcxh] at h1x; simpa using h1x
        · have hxhc : coset G c H (G.add x h) = false := by
            cases hxh : coset G c H (G.add x h)
            · rfl
            · exfalso
              unfold coset at hxh
              have hsub : G.sub x c = G.add (G.sub (G.add x h) c) (G.neg h) := by
                rw [G.sub_add_comm, G.add_assoc, G.add_neg, G.add_zero]
              exact hxc (by unfold coset; rw [hsub]; exact hH.2.1 _ _ hxh (hH.2.2 _ hhH))
          have hwx : W x = false := by
            cases hw' : W x
            · rfl
            · exfalso; exact hxc (hWsub x hw')
          have hwxh : W (G.add x h) = false := by
            cases hw' : W (G.add x h)
            · rfl
            · exfalso; have := hWsub _ hw'; rw [hxhc] at this; cases this
          rw [hwx, hwxh]
      rw [h2] at hstW; cases hstW
    · rfl
  exact ⟨hstab_eq, hWst_sub_H, hlt⟩

/-- **KNESER'S ADDITION THEOREM ON ALL FINITE ABELIAN GROUPS (`kneser_finite_abelian`):**
    Complete zero-Mathlib Lean 4.36.0 formalization via Matt DeVos's (2013) convergent induction! -/
theorem kneser_strong :
    ∀ (m : Nat) (N : Nat) (G : FinAbGroup N) (A B : Fin N → Bool),
      nonempty A → nonempty B →
      card (sumset G A B) + card A ≤ m →
      card (sumset G A B) + card (stab G (sumset G A B)) ≥
        card (sumset G A (stab G (sumset G A B))) +
        card (sumset G B (stab G (sumset G A B))) := by
  intro m
  induction m with
  | zero =>
    intro N G A B hA _ hm
    have hpos := (card_pos_iff A).mpr hA
    omega
  | succ m ih =>
    intro N G A B hA hB hm
    let K := stab G (sumset G A B)
    have hK : IsSubgroup G K := stab_is_subgroup G (sumset G A B)
    have hKpos : 0 < card K := stab_card_pos G (sumset G A B)
    -- Step 1: If |K| > 1, pass to the quotient group G / K!
    by_cases hK1 : 1 < card K
    · let Q := quotGroup G hK
      let pA := projSet G (H := K) A
      let pB := projSet G (H := K) B
      have hAB_K : sumset G (sumset G A B) K = sumset G A B :=
        sumset_with_subgroup_eq_self G hK (fun _ hx => hx)
      have hpAB_eq : projSet G (H := K) (sumset G A B) = sumset Q pA pB :=
        projSet_sumset G hK A B
      have hcardAB : card (sumset G A B) = card K * card (sumset Q pA pB) := by
        have h := card_sumset_H_eq_mul_proj G hK (sumset G A B)
        rwa [hAB_K, hpAB_eq] at h
      have hcardAK : card (sumset G A K) = card K * card pA :=
        card_sumset_H_eq_mul_proj G hK A
      have hcardBK : card (sumset G B K) = card K * card pB :=
        card_sumset_H_eq_mul_proj G hK B
      have hpA_ne : nonempty pA := by
        rw [← card_pos_iff]
        have hpos : 0 < card (sumset G A K) :=
          (card_pos_iff _).mpr (sumset_nonempty G hA ⟨G.zero, hK.1⟩)
        rw [hcardAK] at hpos; exact Nat.pos_of_mul_pos_left hpos
      have hpB_ne : nonempty pB := by
        rw [← card_pos_iff]
        have hpos : 0 < card (sumset G B K) :=
          (card_pos_iff _).mpr (sumset_nonempty G hB ⟨G.zero, hK.1⟩)
        rw [hcardBK] at hpos; exact Nat.pos_of_mul_pos_left hpos
      have hpA_le : card pA ≤ card A := card_projSet_le_card G hK A
      have hpAB_pos : 0 < card (sumset Q pA pB) :=
        (card_pos_iff _).mpr (sumset_nonempty Q hpA_ne hpB_ne)
      have hlt_AB : card (sumset Q pA pB) < card (sumset G A B) := by
        rw [hcardAB]
        calc card (sumset Q pA pB) = 1 * card (sumset Q pA pB) := (Nat.one_mul _).symm
          _ < card K * card (sumset Q pA pB) := Nat.mul_lt_mul_of_pos_right hK1 hpAB_pos
      have hstep := ih (repsList G K).length Q pA pB hpA_ne hpB_ne (by omega)
      have hstabQ : card (stab Q (sumset Q pA pB)) = 1 := by
        rw [← hpAB_eq]; exact projSet_stab_trivial G (S := sumset G A B)
      have hst_sub_A : card pA ≤ card (sumset Q pA (stab Q (sumset Q pA pB))) :=
        card_mono (sumset_subset_add_subgroup Q (stab_is_subgroup Q _))
      have hst_sub_B : card pB ≤ card (sumset Q pB (stab Q (sumset Q pA pB))) :=
        card_mono (sumset_subset_add_subgroup Q (stab_is_subgroup Q _))
      have hQ_ineq : card (sumset Q pA pB) + 1 ≥ card pA + card pB := by omega
      rw [hcardAB, hcardAK, hcardBK]
      have hmul := Nat.mul_le_mul_left (card K) hQ_ineq
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
      exact hmul
    -- Step 2: Now |K| = 1 (so K = {0}, and A+K = A, B+K = B)!
    · have hKeq1 : card K = 1 := by omega
      have hK_iff : ∀ h, K h = (h == G.zero) := by
        rcases card_eq_one_iff.mp hKeq1 with ⟨z, hz⟩
        have hz0 : z = G.zero := by
          have := hz G.zero; rw [hK.1] at this; exact (beq_iff_eq.mp this.symm).symm
        subst hz0; exact hz
      have hAK_eq : sumset G A K = A := by
        funext x; cases h1 : sumset G A K x <;> cases h2 : A x
        · rfl
        · exfalso; have := (sumset_iff G A K x).mpr ⟨x, G.zero, h2, hK.1, G.add_zero x⟩; rw [h1] at this; cases this
        · exfalso
          rcases (sumset_iff G A K x).mp h1 with ⟨a, h, ha, hh, hadd⟩
          rw [hK_iff] at hh; have := beq_iff_eq.mp hh; subst this
          rw [G.add_zero] at hadd; subst hadd; rw [ha] at h2; cases h2
        · rfl
      have hBK_eq : sumset G B K = B := by
        funext x; cases h1 : sumset G B K x <;> cases h2 : B x
        · rfl
        · exfalso; have := (sumset_iff G B K x).mpr ⟨x, G.zero, h2, hK.1, G.add_zero x⟩; rw [h1] at this; cases this
        · exfalso
          rcases (sumset_iff G B K x).mp h1 with ⟨b, h, hb, hh, hadd⟩
          rw [hK_iff] at hh; have := beq_iff_eq.mp hh; subst this
          rw [G.add_zero] at hadd; subst hadd; rw [hb] at h2; cases h2
        · rfl
      rw [hKeq1, hAK_eq, hBK_eq]
      -- Base case |A| = 1
      by_cases hA1 : card A ≤ 1
      · have hAeq1 : card A = 1 := by have := (card_pos_iff A).mpr hA; omega
        have hle := card_le_sumset_right G hA (B := B)
        omega
      -- Main case |A| > 1 and K = {0}: translate B so ∅ ≠ A ∩ B' ⊊ A!
      · have hAgt1 : 1 < card A := by omega
        rcases exists_ne_of_card_gt_one hAgt1 with ⟨a, a', ha, ha', hne⟩
        have hdiff_not_K : K (G.sub a' a) = false := by
          rw [hK_iff]
          cases heq : (G.sub a' a == G.zero)
          · rfl
          · exfalso; exact hne ((G.sub_eq_zero_iff a' a).mp (beq_iff_eq.mp heq)).symm
        have hdiff_not_B : stab G B (G.sub a' a) = false := by
          cases hs : stab G B (G.sub a' a)
          · rfl
          · exfalso
            have hmem : K (G.sub a' a) = true := stab_le_sumset_stab G A B _ hs
            rw [hdiff_not_K] at hmem; cases hmem
        rcases exists_mem_add_not_mem_of_not_stab G hdiff_not_B with ⟨b, hb, hba'⟩
        let t := G.sub a b
        let B' := translate G B t
        have hcardB' : card B' = card B := card_translate G B t
        have hAB'_eq : sumset G A B' = translate G (sumset G A B) t := sumset_translate_right G A B t
        have hcardAB' : card (sumset G A B') = card (sumset G A B) := by
          rw [hAB'_eq, card_translate]
        have hstabAB' : stab G (sumset G A B') = K := by
          rw [hAB'_eq, stab_translate]
        have ha_in_B' : B' a = true := by
          unfold B' translate t; rw [G.sub_sub_eq_add_sub, G.sub_self, G.zero_add]; exact hb
        have ha'_not_B' : B' a' = false := by
          unfold B' translate t; rw [G.sub_sub_eq_add_sub, G.add_comm]; exact hba'
        -- Now prove card (sumset G A B') + 1 ≥ card A + card B' via DeVos's convergent!
        suffices hgoal : card (sumset G A B') + 1 ≥ card A + card B' by omega
        let I := sinter A B'
        let U := sunion A B'
        have hI_ne : nonempty I := ⟨a, by unfold I sinter; simp [ha, ha_in_B']⟩
        have hU_ne : nonempty U := ⟨a, by unfold U sunion; simp [ha]⟩
        have hI_lt_A : card I < card A :=
          card_strict_mono (fun x hx => by unfold I sinter at hx; rw [Bool.and_eq_true] at hx; exact hx.1)
            a' (by unfold I sinter; simp [ha'_not_B']) ha'
        have hIU_sub : subSet (sumset G I U) (sumset G A B') := by
          intro x hx
          rcases (sumset_iff G I U x).mp hx with ⟨u, v, hu, hv, hadd⟩
          unfold I sinter at hu; rw [Bool.and_eq_true] at hu
          unfold U sunion at hv; rw [Bool.or_eq_true] at hv
          rcases hv with hva | hvb
          · exact (sumset_iff G A B' x).mpr ⟨v, u, hva, hu.2, by rw [G.add_comm]; exact hadd⟩
          · exact (sumset_iff G A B' x).mpr ⟨u, v, hu.1, hvb, hadd⟩
        let IsConv (C : Fin N → Bool) : Prop :=
          nonempty C ∧ subSet C (sumset G A B') ∧
          card C + card (stab G C) ≥ card I + card (sumset G U (stab G C))
        -- C₀ = I + U is a convergent by IH!
        have hC0_conv : IsConv (sumset G I U) := by
          refine ⟨sumset_nonempty G hI_ne hU_ne, hIU_sub, ?_⟩
          have hle_sum : card (sumset G I U) ≤ card (sumset G A B') := card_mono hIU_sub
          have hIH0 := ih N G I U hI_ne hU_ne (by omega)
          have hI_le : card I ≤ card (sumset G I (stab G (sumset G I U))) :=
            card_mono (sumset_subset_add_subgroup G (stab_is_subgroup G _))
          omega
        -- Choose a convergent C with minimal |stab G C| (via well-founded Nat descent)
        have hex_min : ∃ k : Nat, (∃ C, IsConv C ∧ card (stab G C) = k) ∧
            ∀ k' < k, ¬ ∃ C', IsConv C' ∧ card (stab G C') = k' := by
          have hex : ∃ k, ∃ C, IsConv C ∧ card (stab G C) = k :=
            ⟨card (stab G (sumset G I U)), sumset G I U, hC0_conv, rfl⟩
          suffices ∀ n, (∃ C, IsConv C ∧ card (stab G C) = n) →
              ∃ k, (∃ C, IsConv C ∧ card (stab G C) = k) ∧
                ∀ k' < k, ¬ ∃ C', IsConv C' ∧ card (stab G C') = k' by
            rcases hex with ⟨n, hn⟩; exact this n hn
          intro n
          refine Nat.strongRecOn n ?_
          intro n ihn hn
          by_cases hlt : ∃ k' < n, ∃ C', IsConv C' ∧ card (stab G C') = k'
          · rcases hlt with ⟨k', hk'lt, hk'⟩
            exact ihn k' hk'lt hk'
          · refine ⟨n, hn, fun k' hk'lt hck => hlt ⟨k', hk'lt, hck⟩⟩
        rcases hex_min with ⟨hSize, ⟨C, hC_conv, hC_sz⟩, hMin⟩
        let H := stab G C
        have hH : IsSubgroup G H := stab_is_subgroup G C
        have hHpos : 0 < card H := stab_card_pos G C
        have hH_eq_sz : card H = hSize := hC_sz
        have hC_ineq : card C + card H ≥ card I + card (sumset G U H) := hC_conv.2.2
        -- If |H| = 1, C gives the target bound immediately!
        by_cases hH1 : card H = 1
        · have hU_le : card U ≤ card (sumset G U H) :=
            card_mono (sumset_subset_add_subgroup G hH)
          have hC_le : card C ≤ card (sumset G A B') := card_mono hC_conv.2.1
          have hUI : card U + card I = card A + card B' := card_union_inter A B'
          omega
        -- Otherwise |H| > 1: derive contradiction via DeVos eq1, eq2, eq3!
        · exfalso
          have hHgt1 : 1 < card H := by omega
          -- Since stab(A+B') = K = {0} and |H| > 1, ∃ a₀ ∈ A, b₀ ∈ B' with a₀ + b₀ + H ⊈ A + B'!
          have hex_bad : ∃ a₀ b₀ : Fin N, A a₀ = true ∧ B' b₀ = true ∧
              ∃ z : Fin N, coset G (G.add a₀ b₀) H z = true ∧ sumset G A B' z = false := by
            apply Classical.byContradiction
            intro hall
            have hH_le_K : subSet H (stab G (sumset G A B')) := by
              intro h hh
              rw [stab_iff]; intro x
              cases h1 : sumset G A B' x <;> cases h2 : sumset G A B' (G.add x h)
              · rfl
              · exfalso
                rcases (sumset_iff G A B' (G.add x h)).mp h2 with ⟨a₀, b₀, ha₀, hb₀, hadd⟩
                have hcos : coset G (G.add a₀ b₀) H x = true := by
                  unfold coset; rw [hadd]
                  have hsub : G.sub x (G.add x h) = G.neg h := by
                    unfold FinAbGroup.sub; rw [G.neg_add_distrib, ← G.add_assoc, G.add_neg, G.zero_add]
                  rw [hsub]; exact hH.2.2 h hh
                exact hall ⟨a₀, b₀, ha₀, hb₀, x, hcos, h1⟩
              · exfalso
                rcases (sumset_iff G A B' x).mp h1 with ⟨a₀, b₀, ha₀, hb₀, hadd⟩
                have hcos : coset G (G.add a₀ b₀) H (G.add x h) = true := by
                  unfold coset; rw [hadd, G.add_comm x h, G.add_sub_cancel]; exact hh
                exact hall ⟨a₀, b₀, ha₀, hb₀, G.add x h, hcos, h2⟩
              · rfl
            have hle := card_mono hH_le_K
            rw [hstabAB', hKeq1] at hle; omega
          rcases hex_bad with ⟨a₀, b₀, ha₀, hb₀, z₀, hz₀_cos, hz₀_not⟩
          let c := G.add a₀ b₀
          -- C is disjoint from c + H (since C ⊆ A + B' is H-invariant and z₀ ∈ (c+H) \ (A+B'))!
          have hC_disj_cH : ∀ x, !(C x && coset G c H x) = true := by
            intro x
            cases hcx : C x <;> cases hxh : coset G c H x
            · rfl
            · rfl
            · rfl
            · exfalso
              unfold coset at hxh hz₀_cos
              have hdiff : H (G.sub z₀ x) = true := by
                have := hH.2.1 (G.sub z₀ c) (G.neg (G.sub x c)) hz₀_cos (hH.2.2 _ hxh)
                rw [G.neg_sub, G.sub_add_sub] at this; exact this
              have hCz₀ : C z₀ = true := by
                have := (stab_iff G C _).mp hdiff x
                rw [G.add_comm x, G.sub_add_cancel, hcx] at this; exact this.symm
              have hABz₀ := hC_conv.2.1 z₀ hCz₀
              rw [hz₀_not] at hABz₀; cases hABz₀
          let A₁ := sinter A (coset G a₀ H)
          let A₂ := sinter A (coset G b₀ H)
          let B₁ := sinter B' (coset G b₀ H)
          let B₂ := sinter B' (coset G a₀ H)
          have hA₁_ne : nonempty A₁ := ⟨a₀, by unfold A₁ sinter coset; rw [G.sub_self]; simp [ha₀, hH.1]⟩
          have hB₁_ne : nonempty B₁ := ⟨b₀, by unfold B₁ sinter coset; rw [G.sub_self]; simp [hb₀, hH.1]⟩
          -- Helper for both i = 1 (A₁, B₁) and i = 2 (A₂, B₂): DeVos eq1 & eq2 & eq3!
          have hSliceBounds : ∀ (Ai Bi : Fin N → Bool),
              nonempty Ai → nonempty Bi →
              subSet Ai A → subSet Bi B' →
              subSet (sumset G Ai Bi) (coset G c H) →
              (card (sumset G U H) - card (sumset G U (stab G (sumset G Ai Bi))) +
                card (sumset G Ai (stab G (sumset G Ai Bi))) +
                card (sumset G Bi (stab G (sumset G Ai Bi))) < card H) ∧
              (card (sumset G Ai Bi) + card (stab G (sumset G Ai Bi)) ≥
                card (sumset G Ai (stab G (sumset G Ai Bi))) +
                card (sumset G Bi (stab G (sumset G Ai Bi)))) ∧
              IsSubgroup G (stab G (sumset G Ai Bi)) ∧
              subSet (stab G (sumset G Ai Bi)) H ∧
              card (stab G (sumset G Ai Bi)) ∣ card H := by
            intro Ai Bi hAi hBi hAiA hBiB hWcos
            let Wi := sumset G Ai Bi
            let Ci := sunion C Wi
            let Hi := stab G Wi
            have hWi_ne : nonempty Wi := sumset_nonempty G hAi hBi
            have hWi_sub_AB : subSet Wi (sumset G A B') := sumset_mono G hAiA hBiB
            have hz₀_not_Wi : Wi z₀ = false := by
              cases hw : Wi z₀
              · rfl
              · exfalso; have := hWi_sub_AB z₀ hw; rw [hz₀_not] at this; cases this
            rcases stab_union_proper_coset_slice G hH (fun _ hx => hx) hWi_ne hWcos
                ⟨z₀, hz₀_cos, hz₀_not_Wi⟩ hC_disj_cH with ⟨hstabCi, hHi_sub_H, hHi_lt_H⟩
            have hHi_sg : IsSubgroup G Hi := stab_is_subgroup G Wi
            -- IH applies to (Ai, Bi) since |Wi| < |C| + |Wi| ≤ |A+B'| (as C nonempty & disjoint from Wi)!
            have hC_disj_Wi : ∀ x, !(C x && Wi x) = true := by
              intro x; cases hcx : C x <;> cases hwx : Wi x <;> try rfl
              exfalso; have hd := hC_disj_cH x; rw [hcx, hWcos x hwx] at hd; cases hd
            have hcardCi : card Ci = card C + card Wi := card_disjoint_union hC_disj_Wi
            have hCi_sub_AB : subSet Ci (sumset G A B') := by
              intro x hx; unfold Ci sunion at hx; rw [Bool.or_eq_true] at hx
              rcases hx with hc | hw; exact hC_conv.2.1 x hc; exact hWi_sub_AB x hw
            have hWi_lt_AB : card Wi < card (sumset G A B') := by
              have hCpos := (card_pos_iff C).mpr hC_conv.1
              have hle := card_mono hCi_sub_AB
              omega
            have hAi_le_A : card Ai ≤ card A := card_mono hAiA
            have hIH_i : card Wi + card Hi ≥ card (sumset G Ai Hi) + card (sumset G Bi Hi) :=
              ih N G Ai Bi hAi hBi (by change card Wi + card Ai ≤ m; omega)
            have hHi_lt_sz : card Hi < hSize := by
              change card (stab G Wi) < hSize; omega
            have hCi_not_conv : ¬ IsConv Ci := fun hconv =>
              hMin (card Hi) hHi_lt_sz ⟨Ci, hconv, by rw [hstabCi]⟩
            have hCi_ne : nonempty Ci := by
              rcases hC_conv.1 with ⟨x, hx⟩
              exact ⟨x, by unfold Ci sunion; simp [hx]⟩
            have hCi_lt : card Ci + card Hi < card I + card (sumset G U Hi) := by
              apply Classical.byContradiction
              intro hge
              apply hCi_not_conv
              refine ⟨hCi_ne, hCi_sub_AB, ?_⟩
              rw [hstabCi]
              change card Ci + card Hi ≥ card I + card (sumset G U Hi)
              omega
            have hUH_ge_UHi : card (sumset G U Hi) ≤ card (sumset G U H) :=
              card_mono (sumset_mono G (fun _ hx => hx) hHi_sub_H)
            have hHi_dvd_H : card Hi ∣ card H := by
              have hinvH : subSet Hi (stab G H) := by
                intro h hh
                have hhh := hHi_sub_H h hh
                rw [stab_iff]; intro x
                cases h1 : H x <;> cases h2 : H (G.add x h)
                · rfl
                · exfalso
                  have := hH.2.1 (G.add x h) (G.neg h) h2 (hH.2.2 h hhh)
                  rw [G.add_assoc, G.add_neg, G.add_zero] at this; rw [h1] at this; cases this
                · exfalso
                  have := hH.2.1 x h h1 hhh; rw [h2] at this; cases this
                · rfl
              exact card_invariant_dvd G hHi_sg hinvH
            refine ⟨by change card (sumset G U H) - card (sumset G U Hi) + card (sumset G Ai Hi) + card (sumset G Bi Hi) < card H; omega,
                    hIH_i, hHi_sg, hHi_sub_H, hHi_dvd_H⟩
          have h1_sub_cH : subSet (sumset G A₁ B₁) (coset G c H) := by
            intro x hx
            rcases (sumset_iff G A₁ B₁ x).mp hx with ⟨u, v, hu, hv, hadd⟩
            unfold A₁ sinter coset at hu
            unfold B₁ sinter coset at hv
            rw [Bool.and_eq_true] at hu hv
            unfold coset c
            have hsub : G.sub x (G.add a₀ b₀) = G.add (G.sub u a₀) (G.sub v b₀) := by
              rw [← hadd]; unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.add_comm_mid]
            rw [hsub]; exact hH.2.1 _ _ hu.2 hv.2
          have h1 := hSliceBounds A₁ B₁ hA₁_ne hB₁_ne
            (fun x hx => by unfold A₁ sinter at hx; exact (Bool.and_eq_true .. |>.mp hx).1)
            (fun x hx => by unfold B₁ sinter at hx; exact (Bool.and_eq_true .. |>.mp hx).1)
            h1_sub_cH
          let H₁ := stab G (sumset G A₁ B₁)
          -- Helper: on any coset u + H contained in U + H,
          -- |(U + H) \ (U + Hi)| ≥ |(u + H) \ ((U ∩ (u + H)) + Hi)| = |H| - |((U ∩ (u + H)) + Hi)|!
          have hCosetDrop : ∀ (u : Fin N) (Hi : Fin N → Bool),
              IsSubgroup G Hi → subSet Hi H → U u = true →
              card (sumset G U H) - card (sumset G U Hi) ≥
                card H - card (sumset G (sinter U (coset G u H)) Hi) := by
            intro u Hi hHi hHiH hUu
            have hUHi_sub_UH : subSet (sumset G U Hi) (sumset G U H) :=
              sumset_mono G (fun _ hx => hx) hHiH
            have huH_sub_UH : subSet (coset G u H) (sumset G U H) := by
              intro x hx; unfold coset at hx
              exact (sumset_iff G U H x).mpr ⟨u, G.sub x u, hUu, hx, by rw [G.add_comm, G.sub_add_cancel]⟩
            have hslice_eq : ∀ x, sinter (sumset G U Hi) (coset G u H) x =
                sumset G (sinter U (coset G u H)) Hi x := by
              intro x
              cases hl : sinter (sumset G U Hi) (coset G u H) x <;>
              cases hr : sumset G (sinter U (coset G u H)) Hi x
              · rfl
              · exfalso
                rcases (sumset_iff G _ _ x).mp hr with ⟨v, h, hv, hh, hadd⟩
                unfold sinter at hv; rw [Bool.and_eq_true] at hv
                have h1' : sumset G U Hi x = true := (sumset_iff G U Hi x).mpr ⟨v, h, hv.1, hh, hadd⟩
                have h2' : coset G u H x = true := by
                  unfold coset at hv ⊢
                  have hsub : G.sub x u = G.add (G.sub v u) h := by
                    rw [← hadd]; exact G.sub_add_comm v h u
                  rw [hsub]; exact hH.2.1 _ _ hv.2 (hHiH h hh)
                unfold sinter at hl; rw [h1', h2'] at hl; cases hl
              · exfalso
                unfold sinter at hl; rw [Bool.and_eq_true] at hl
                rcases (sumset_iff G U Hi x).mp hl.1 with ⟨v, h, hv, hh, hadd⟩
                have hvcos : coset G u H v = true := by
                  unfold coset at hl ⊢
                  have hsub : G.sub v u = G.add (G.sub x u) (G.neg h) := by
                    rw [← hadd, G.sub_add_comm, G.add_assoc, G.add_neg, G.add_zero]
                  rw [hsub]; exact hH.2.1 _ _ hl.2 (hH.2.2 h (hHiH h hh))
                have hres := (sumset_iff G (sinter U (coset G u H)) Hi x).mpr
                  ⟨v, h, by unfold sinter; simp [hv, hvcos], hh, hadd⟩
                rw [hr] at hres; cases hres
              · rfl
            have hdiff_sub : subSet (sdiff (coset G u H) (sumset G (sinter U (coset G u H)) Hi))
                (sdiff (sumset G U H) (sumset G U Hi)) := by
              intro x hx
              unfold sdiff at hx ⊢; rw [Bool.and_eq_true] at hx ⊢
              refine ⟨huH_sub_UH x hx.1, ?_⟩
              cases hxi : sumset G U Hi x
              · rfl
              · exfalso
                have hmem : sinter (sumset G U Hi) (coset G u H) x = true := by
                  unfold sinter; simp [hxi, hx.1]
                rw [hslice_eq] at hmem; rw [hmem] at hx; simp at hx
            have hle1 := card_mono hdiff_sub
            have hsd1 := card_sdiff_add hUHi_sub_UH
            have hsub_cos : subSet (sumset G (sinter U (coset G u H)) Hi) (coset G u H) := by
              intro x hx; rw [← hslice_eq] at hx
              unfold sinter at hx; exact (Bool.and_eq_true .. |>.mp hx).2
            have hsd2 := card_sdiff_add hsub_cos
            rw [card_coset] at hsd2
            omega
          -- Show B₂ ≠ ∅ and A₂ ≠ ∅!
          have h1_lt : card (sumset G U H) - card (sumset G U H₁) + card (sumset G A₁ H₁) + card (sumset G B₁ H₁) < card H := h1.1
          have hB₂_ne : nonempty B₂ := by
            apply Classical.byContradiction
            intro hne
            have hU_a₀ : sinter U (coset G a₀ H) = A₁ := by
              funext x; dsimp only [U, sunion, A₁, sinter]
              cases hb2 : (B' x && coset G a₀ H x)
              · cases hax : A x <;> cases hbx : B' x <;> cases hcx : coset G a₀ H x <;> simp_all
              · exfalso; exact hne ⟨x, hb2⟩
            have hdrop := hCosetDrop a₀ H₁ h1.2.2.1 h1.2.2.2.1 (by unfold U sunion; simp [ha₀])
            rw [hU_a₀] at hdrop
            have hB1_pos : 0 < card (sumset G B₁ H₁) :=
              (card_pos_iff _).mpr (sumset_nonempty G hB₁_ne ⟨G.zero, h1.2.2.1.1⟩)
            omega
          have hA₂_ne : nonempty A₂ := by
            apply Classical.byContradiction
            intro hne
            have hU_b₀ : sinter U (coset G b₀ H) = B₁ := by
              funext x; dsimp only [U, sunion, B₁, sinter]
              cases ha2 : (A x && coset G b₀ H x)
              · cases hax : A x <;> cases hbx : B' x <;> cases hcx : coset G b₀ H x <;> simp_all
              · exfalso; exact hne ⟨x, ha2⟩
            have hdrop := hCosetDrop b₀ H₁ h1.2.2.1 h1.2.2.2.1 (by unfold U sunion; simp [hb₀])
            rw [hU_b₀] at hdrop
            have hA1_pos : 0 < card (sumset G A₁ H₁) :=
              (card_pos_iff _).mpr (sumset_nonempty G hA₁_ne ⟨G.zero, h1.2.2.1.1⟩)
            omega
          -- Show a₀ + H ≠ b₀ + H!
          have hcos_ne : coset G a₀ H ≠ coset G b₀ H := by
            intro heq
            have hU_a₀ : sinter U (coset G a₀ H) = sunion A₁ B₁ := by
              funext x; dsimp only [U, sunion, A₁, B₁, sinter]; rw [heq]
              cases A x <;> cases B' x <;> cases coset G b₀ H x <;> rfl
            have hdrop := hCosetDrop a₀ H₁ h1.2.2.1 h1.2.2.2.1 (by unfold U sunion; simp [ha₀])
            have hsu : sumset G (sunion A₁ B₁) H₁ = sunion (sumset G A₁ H₁) (sumset G B₁ H₁) :=
              sumset_union_left G A₁ B₁ H₁
            rw [hU_a₀, hsu] at hdrop
            have hle := card_union_le (sumset G A₁ H₁) (sumset G B₁ H₁)
            omega
          -- Therefore a₀ + H and b₀ + H are DISJOINT!
          have hcos_disj : ∀ x, !(coset G a₀ H x && coset G b₀ H x) = true := by
            rcases coset_disjoint_or_eq G hH a₀ b₀ with heq | hdj
            · exact absurd heq hcos_ne
            · exact hdj
          -- Apply hSliceBounds to i = 2 (A₂, B₂)!
          have h2_sub_cH : subSet (sumset G A₂ B₂) (coset G c H) := by
            intro x hx
            rcases (sumset_iff G A₂ B₂ x).mp hx with ⟨u, v, hu, hv, hadd⟩
            unfold A₂ sinter coset at hu
            unfold B₂ sinter coset at hv
            rw [Bool.and_eq_true] at hu hv
            unfold coset c
            have hsub : G.sub x (G.add a₀ b₀) = G.add (G.sub v a₀) (G.sub u b₀) := by
              rw [← hadd, G.add_comm u v]; unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.add_comm_mid]
            rw [hsub]; exact hH.2.1 _ _ hv.2 hu.2
          have h2 := hSliceBounds A₂ B₂ hA₂_ne hB₂_ne
            (fun x hx => by unfold A₂ sinter at hx; exact (Bool.and_eq_true .. |>.mp hx).1)
            (fun x hx => by unfold B₂ sinter at hx; exact (Bool.and_eq_true .. |>.mp hx).1)
            h2_sub_cH
          let H₂ := stab G (sumset G A₂ B₂)
          have h2_lt : card (sumset G U H) - card (sumset G U H₂) + card (sumset G A₂ H₂) + card (sumset G B₂ H₂) < card H := h2.1
          -- DeVos eq2 for i = 1, 2: |H| ≥ |Ai| + |Bi| + |Hi| (since multiples of |Hi|!)
          have heq2 : ∀ (Ai Bi Hi : Fin N → Bool),
              IsSubgroup G Hi →
              card Hi ∣ card H →
              card (sumset G Ai Hi) + card (sumset G Bi Hi) < card H →
              card H ≥ card Ai + card Bi + card Hi := by
            intro Ai Bi Hi hHi hdvdH hlt
            have hd1 := card_invariant_dvd G hHi (subgroup_le_stab_sumset_right G (A := Ai) hHi)
            have hd2 := card_invariant_dvd G hHi (subgroup_le_stab_sumset_right G (A := Bi) hHi)
            rcases hdvdH with ⟨qH, hqH⟩
            rcases hd1 with ⟨q1, hq1⟩
            rcases hd2 with ⟨q2, hq2⟩
            have hAi_le : card Ai ≤ card (sumset G Ai Hi) := card_mono (sumset_subset_add_subgroup G hHi)
            have hBi_le : card Bi ≤ card (sumset G Bi Hi) := card_mono (sumset_subset_add_subgroup G hHi)
            have hltq : q1 + q2 < qH := by
              have hpos := (card_pos_iff Hi).mpr ⟨G.zero, hHi.1⟩
              have h1' : card Hi * (q1 + q2) < card Hi * qH := by
                rw [Nat.mul_add, ← hq1, ← hq2, ← hqH]; exact hlt
              exact Nat.lt_of_mul_lt_mul_left h1'
            have hgeq : card Hi * (q1 + q2 + 1) ≤ card Hi * qH :=
              Nat.mul_le_mul_left (card Hi) (by omega)
            rw [← hqH, Nat.mul_add, Nat.mul_add, Nat.mul_one, ← hq1, ← hq2] at hgeq
            omega
          have hEq2_1 : card H ≥ card A₁ + card B₁ + card H₁ :=
            heq2 A₁ B₁ H₁ h1.2.2.1 h1.2.2.2.2 (by omega)
          have hEq2_2 : card H ≥ card A₂ + card B₂ + card H₂ :=
            heq2 A₂ B₂ H₂ h2.2.2.1 h2.2.2.2.2 (by omega)
          -- DeVos eq3 for i = 1, 2:
          -- Let S = (a₀ + H) \ (A₁ ∪ B₂) and T = (b₀ + H) \ (A₂ ∪ B₁).
          -- Note S, T, and U are pairwise disjoint subsets of U + H!
          let S := sdiff (coset G a₀ H) (sunion A₁ B₂)
          let T := sdiff (coset G b₀ H) (sunion A₂ B₁)
          have hST_disj : ∀ x, !(S x && T x) = true := by
            intro x; cases hs : S x <;> cases ht : T x <;> try rfl
            exfalso
            unfold S sdiff at hs
            unfold T sdiff at ht
            rw [Bool.and_eq_true] at hs ht
            have hd := hcos_disj x; rw [hs.1, ht.1] at hd; cases hd
          have hS_disj_U : ∀ x, !(S x && U x) = true := by
            intro x; cases hs : S x <;> cases hu : U x <;> try rfl
            exfalso; unfold S sdiff at hs; rw [Bool.and_eq_true] at hs
            have hmem : sunion A₁ B₂ x = true := by
              unfold U sunion at hu; unfold sunion A₁ B₂ sinter
              rw [Bool.or_eq_true] at hu ⊢
              rcases hu with ha | hb
              · left; simp [ha, hs.1]
              · right; simp [hb, hs.1]
            rw [hmem] at hs; simp at hs
          have hT_disj_U : ∀ x, !(T x && U x) = true := by
            intro x; cases ht : T x <;> cases hu : U x <;> try rfl
            exfalso; unfold T sdiff at ht; rw [Bool.and_eq_true] at ht
            have hmem : sunion A₂ B₁ x = true := by
              unfold U sunion at hu; unfold sunion A₂ B₁ sinter
              rw [Bool.or_eq_true] at hu ⊢
              rcases hu with ha | hb
              · left; simp [ha, ht.1]
              · right; simp [hb, ht.1]
            rw [hmem] at ht; simp at ht
          have hSTU_sub_UH : subSet (sunion (sunion S T) U) (sumset G U H) := by
            intro x hx
            unfold sunion at hx; rw [Bool.or_eq_true] at hx
            rcases hx with hst | hu
            · rw [Bool.or_eq_true] at hst
              rcases hst with hs | ht
              · unfold S sdiff coset at hs; rw [Bool.and_eq_true] at hs
                exact (sumset_iff G U H x).mpr
                  ⟨a₀, G.sub x a₀, by unfold U sunion; simp [ha₀], hs.1, by rw [G.add_comm, G.sub_add_cancel]⟩
              · unfold T sdiff coset at ht; rw [Bool.and_eq_true] at ht
                exact (sumset_iff G U H x).mpr
                  ⟨b₀, G.sub x b₀, by unfold U sunion; simp [hb₀], ht.1, by rw [G.add_comm, G.sub_add_cancel]⟩
            · exact sumset_subset_add_subgroup G hH x hu
          have hcard_STU : card (sumset G U H) ≥ card S + card T + card U := by
            have hle := card_mono hSTU_sub_UH
            have hd1 := card_disjoint_union (A := sunion S T) (B := U) (fun x => by
              cases hs : S x <;> cases ht : T x <;> cases hu : U x <;> simp [sunion, hs, ht]
              · have := hT_disj_U x; rw [ht, hu] at this; cases this
              · have := hS_disj_U x; rw [hs, hu] at this; cases this
              · have := hS_disj_U x; rw [hs, hu] at this; cases this)
            have hd2 := card_disjoint_union hST_disj
            omega
          -- A + B' is NOT a convergent (minimality of |H| since |stab(A+B')| = 1 < |H|)!
          have hAB'_lt : card (sumset G A B') + 1 < card I + card U := by
            apply Classical.byContradiction
            intro hge
            have hconvAB' : IsConv (sumset G A B') := by
              have hB'_ne : nonempty B' := ⟨a, ha_in_B'⟩
              refine ⟨sumset_nonempty G hA hB'_ne, fun _ hx => hx, ?_⟩
              have hUK : sumset G U (stab G (sumset G A B')) = U := by
                rw [hstabAB']
                funext x; cases h1' : sumset G U K x <;> cases h2' : U x
                · rfl
                · exfalso; have := (sumset_iff G U K x).mpr ⟨x, G.zero, h2', hK.1, G.add_zero x⟩; rw [h1'] at this; cases this
                · exfalso
                  rcases (sumset_iff G U K x).mp h1' with ⟨u, h, hu, hh, hadd⟩
                  rw [hK_iff] at hh; have := beq_iff_eq.mp hh; subst this
                  rw [G.add_zero] at hadd; subst hadd; rw [hu] at h2'; cases h2'
                · rfl
              rw [hUK, hstabAB', hKeq1]; omega
            exact hMin 1 (by omega) ⟨sumset G A B', hconvAB', by rw [hstabAB', hKeq1]⟩
          -- C and Ai + Bi are disjoint subsets of A + B', so |C| + |Ai + Bi| ≤ |A + B'|!
          have hC_add_W1 : card C + card (sumset G A₁ B₁) ≤ card (sumset G A B') := by
            have hd : ∀ x, !(C x && sumset G A₁ B₁ x) = true := by
              intro x; cases hcx : C x <;> cases hwx : sumset G A₁ B₁ x <;> try rfl
              exfalso; have := hC_disj_cH x; rw [hcx, h1_sub_cH x hwx] at this; cases this
            have hsub : subSet (sunion C (sumset G A₁ B₁)) (sumset G A B') := by
              intro x hx; unfold sunion at hx; rw [Bool.or_eq_true] at hx
              rcases hx with hc | hw
              · exact hC_conv.2.1 x hc
              · exact sumset_mono G
                  (fun y hy => by unfold A₁ sinter at hy; exact (Bool.and_eq_true .. |>.mp hy).1)
                  (fun y hy => by unfold B₁ sinter at hy; exact (Bool.and_eq_true .. |>.mp hy).1) x hw
            rw [← card_disjoint_union hd]; exact card_mono hsub
          have hC_add_W2 : card C + card (sumset G A₂ B₂) ≤ card (sumset G A B') := by
            have hd : ∀ x, !(C x && sumset G A₂ B₂ x) = true := by
              intro x; cases hcx : C x <;> cases hwx : sumset G A₂ B₂ x <;> try rfl
              exfalso; have := hC_disj_cH x; rw [hcx, h2_sub_cH x hwx] at this; cases this
            have hsub : subSet (sunion C (sumset G A₂ B₂)) (sumset G A B') := by
              intro x hx; unfold sunion at hx; rw [Bool.or_eq_true] at hx
              rcases hx with hc | hw
              · exact hC_conv.2.1 x hc
              · exact sumset_mono G
                  (fun y hy => by unfold A₂ sinter at hy; exact (Bool.and_eq_true .. |>.mp hy).1)
                  (fun y hy => by unfold B₂ sinter at hy; exact (Bool.and_eq_true .. |>.mp hy).1) x hw
            rw [← card_disjoint_union hd]; exact card_mono hsub
          -- DeVos eq3 for i = 1 and i = 2!
          have hA1_le : card A₁ ≤ card (sumset G A₁ H₁) := card_mono (sumset_subset_add_subgroup G h1.2.2.1)
          have hB1_le : card B₁ ≤ card (sumset G B₁ H₁) := card_mono (sumset_subset_add_subgroup G h1.2.2.1)
          have hA2_le : card A₂ ≤ card (sumset G A₂ H₂) := card_mono (sumset_subset_add_subgroup G h2.2.2.1)
          have hB2_le : card B₂ ≤ card (sumset G B₂ H₂) := card_mono (sumset_subset_add_subgroup G h2.2.2.1)
          have hEq3_1 : card H + card H₁ > card S + card T + card A₁ + card B₁ := by
            have hih1 : card (sumset G A₁ B₁) + card H₁ ≥ card (sumset G A₁ H₁) + card (sumset G B₁ H₁) := h1.2.1
            omega
          have hEq3_2 : card H + card H₂ > card S + card T + card A₂ + card B₂ := by
            have hih2 : card (sumset G A₂ B₂) + card H₂ ≥ card (sumset G A₂ H₂) + card (sumset G B₂ H₂) := h2.2.1
            omega
          -- Final contradiction: a₀ + H = S ∪ A₁ ∪ B₂ and b₀ + H = T ∪ A₂ ∪ B₁!
          have hcov_a₀ : card H ≤ card S + card A₁ + card B₂ := by
            have hsub : subSet (sunion A₁ B₂) (coset G a₀ H) := by
              intro x hx; unfold sunion A₁ B₂ sinter at hx; rw [Bool.or_eq_true] at hx
              rcases hx with h1' | h2'
              · exact (Bool.and_eq_true .. |>.mp h1').2
              · exact (Bool.and_eq_true .. |>.mp h2').2
            have hsd := card_sdiff_add hsub
            have hle := card_union_le A₁ B₂
            rw [card_coset] at hsd
            change card S + card (sunion A₁ B₂) = card H at hsd
            omega
          have hcov_b₀ : card H ≤ card T + card A₂ + card B₁ := by
            have hsub : subSet (sunion A₂ B₁) (coset G b₀ H) := by
              intro x hx; unfold sunion A₂ B₁ sinter at hx; rw [Bool.or_eq_true] at hx
              rcases hx with h1' | h2'
              · exact (Bool.and_eq_true .. |>.mp h1').2
              · exact (Bool.and_eq_true .. |>.mp h2').2
            have hsd := card_sdiff_add hsub
            have hle := card_union_le A₂ B₁
            rw [card_coset] at hsd
            change card T + card (sunion A₂ B₁) = card H at hsd
            omega
          omega

/-- **CROWN THEOREM 1 (KNESER'S ADDITION THEOREM ON ALL FINITE ABELIAN GROUPS):**
    For EVERY finite abelian group `G` on `Fin N` and EVERY nonempty `A, B : Fin N → Bool`,
    with `K = stab G (sumset G A B)`:
      `card (sumset G A B) + card K ≥ card (sumset G A K) + card (sumset G B K)`. -/
theorem kneser_finite_abelian {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool)
    (hA : nonempty A) (hB : nonempty B) :
    card (sumset G A B) + card (stab G (sumset G A B)) ≥
      card (sumset G A (stab G (sumset G A B))) +
      card (sumset G B (stab G (sumset G A B))) :=
  kneser_strong (card (sumset G A B) + card A) N G A B hA hB (Nat.le_refl _)

theorem kneser_card_bound {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool)
    (hA : nonempty A) (hB : nonempty B) :
    card (sumset G A B) + card (stab G (sumset G A B)) ≥ card A + card B := by
  have hk := kneser_finite_abelian G A B hA hB
  have hK := stab_is_subgroup G (sumset G A B)
  have h1 := card_mono (sumset_subset_add_subgroup G (A := A) hK)
  have h2 := card_mono (sumset_subset_add_subgroup G (A := B) hK)
  omega

/-! ### Section 5: Three Immediate Crown Corollaries (Cauchy–Davenport, 𝔽₂ⁿ Dichotomy, Freiman 3/2) -/

def zmodGroup (p : Nat) (hp : 0 < p) : FinAbGroup p where
  hn := hp
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  zero := ⟨0, hp⟩
  neg a := ⟨(p - a.val % p) % p, Nat.mod_lt _ hp⟩
  add_assoc a b c := by
    apply Fin.ext; change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by apply Fin.ext; simp [Nat.add_comm]
  add_zero a := by apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    have ha := a.isLt
    simp only [Nat.mod_eq_of_lt ha]
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hsub : a.val + (p - a.val) % p = p := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [hsub]

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- **CROWN COROLLARY 2 (UNIVERSAL ALL-PRIME CAUCHY–DAVENPORT IN 12 LINES FROM KNESER!):** -/
theorem cauchy_davenport_prime (p : Nat) (hp : IsPrimeNat p)
    (A B : Fin p → Bool) (hA : nonempty A) (hB : nonempty B) :
    card (sumset (zmodGroup p (by have := hp.1; omega)) A B) ≥ min p (card A + card B - 1) := by
  let G := zmodGroup p (by have := hp.1; omega)
  let K := stab G (sumset G A B)
  have hK := stab_is_subgroup G (sumset G A B)
  have hdvd : card K ∣ p := lagrange_subgroup_dvd G hK
  rcases hp.2 (card K) hdvd with h1 | hp_eq
  · have hk : card (sumset G A B) + card K ≥ card A + card B := kneser_card_bound G A B hA hB
    rw [h1] at hk
    have hmin : min p (card A + card B - 1) ≤ card A + card B - 1 := Nat.min_le_right _ _
    change card (sumset G A B) ≥ min p (card A + card B - 1)
    omega
  · have hAB_ne : nonempty (sumset G A B) := sumset_nonempty G hA hB
    have hdvdS : card K ∣ card (sumset G A B) := card_invariant_dvd G hK (fun _ hx => hx)
    rw [hp_eq] at hdvdS
    rcases hdvdS with ⟨q, hq⟩
    have hpos : 0 < card (sumset G A B) := (card_pos_iff _).mpr hAB_ne
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    have hgep : p ≤ card (sumset G A B) := by
      rw [hq]; calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * q := Nat.mul_le_mul_left p hq1
    have hmin : min p (card A + card B - 1) ≤ p := Nat.min_le_left _ _
    change card (sumset G A B) ≥ min p (card A + card B - 1)
    omega

/-- Vector space `𝔽₂ⁿ` as a `FinAbGroup (2 ^ n)` with bitwise `Nat.xor`. -/
theorem xor_lt_pow2 (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ^^^ b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

def f2Group (n : Nat) : FinAbGroup (2 ^ n) where
  hn := Nat.two_pow_pos n
  add a b := ⟨a.val ^^^ b.val, xor_lt_pow2 n a.val b.val a.isLt b.isLt⟩
  zero := ⟨0, Nat.two_pow_pos n⟩
  neg a := a
  add_assoc a b c := by apply Fin.ext; exact Nat.xor_assoc a.val b.val c.val
  add_comm a b := by apply Fin.ext; exact Nat.xor_comm a.val b.val
  add_zero a := by apply Fin.ext; exact Nat.xor_zero a.val
  add_neg a := by apply Fin.ext; exact Nat.xor_self a.val

/-- **CROWN COROLLARY 3 (`𝔽₂ⁿ` KNESER STABILIZER-SUBSPACE DICHOTOMY FOR PILLAR 2!):**
    For EVERY `n ≥ 1` and nonempty `A ⊆ 𝔽₂ⁿ`, letting `S = A + A` and `H = stab (f2Group n) S`:
    (1) `H` is an `𝔽₂`-linear subspace (`IsSubgroup (f2Group n) H`),
    (2) `H ⊆ A + A` (since `0 ∈ A + A`!),
    (3) `card H ∣ 2 ^ n`, and
    (4) `card (A + A) + card H ≥ 2 * card A`! -/
theorem f2_sumset_kneser_dichotomy (n : Nat) (A : Fin (2 ^ n) → Bool) (hA : nonempty A) :
    let G := f2Group n
    let S := sumset G A A
    let H := stab G S
    IsSubgroup G H ∧ subSet H S ∧ card H ∣ 2 ^ n ∧ card S + card H ≥ 2 * card A := by
  let G := f2Group n
  let S := sumset G A A
  let H := stab G S
  have hH : IsSubgroup G H := stab_is_subgroup G S
  have h0S : S G.zero = true := by
    rcases hA with ⟨a, ha⟩
    exact (sumset_iff G A A G.zero).mpr ⟨a, a, ha, ha, G.add_neg a⟩
  have hHsubS : subSet H S := by
    intro h hh
    have hst := (stab_iff G S h).mp hh G.zero
    rw [G.zero_add] at hst; rw [← hst]; exact h0S
  have hdvd : card H ∣ 2 ^ n := lagrange_subgroup_dvd G hH
  have hk : card S + card H ≥ card A + card A := kneser_card_bound G A A hA hA
  have hk2 : card S + card H ≥ 2 * card A := by
    have : card A + card A = 2 * card A := by omega
    rw [← this]; exact hk
  exact ⟨hH, hHsubS, hdvd, hk2⟩

/-- **CROWN COROLLARY 4 (UNIVERSAL FINITE-GROUP FREIMAN 3/2-THRESHOLD):**
    In ANY finite abelian group `G`, if a nonempty subset `A` satisfies `2 * |A + A| < 3 * |A|`,
    then `K = stab G (A + A)` has size strictly greater than `|A| / 2`, AND `|A + A| = |A + K| = |K| * r`! -/
theorem freiman_three_halves_finite_abelian {N : Nat} (G : FinAbGroup N)
    (A : Fin N → Bool) (hA : nonempty A)
    (hdbl : 2 * card (sumset G A A) < 3 * card A) :
    2 * card (stab G (sumset G A A)) > card A ∧
    card (sumset G A A) = card (sumset G A (stab G (sumset G A A))) := by
  have hk := kneser_finite_abelian G A A hA hA
  have hK := stab_is_subgroup G (sumset G A A)
  have hAle : card A ≤ card (sumset G A (stab G (sumset G A A))) :=
    card_mono (sumset_subset_add_subgroup G hK)
  have hKgt : 2 * card (stab G (sumset G A A)) > card A := by omega
  -- Moreover, since |A+K| is a multiple of |K| and |A+A| ≥ |A+K| (as a₀ + A + K ⊆ A + A + K = A + A),
  -- check |A+A| = |A+K|: if |A+A| > |A+K|, then |A+A| ≥ |A+K| + |K| ≥ |A| + |K| > 3/2 |A|, contradiction!
  have hAA_ge_AK : card (sumset G A (stab G (sumset G A A))) ≤ card (sumset G A A) := by
    rcases hA with ⟨a₀, ha₀⟩
    rw [← card_translate G (sumset G A (stab G (sumset G A A))) a₀]
    apply card_mono
    intro x hx
    unfold translate at hx
    rcases (sumset_iff G A (stab G (sumset G A A)) (G.sub x a₀)).mp hx with ⟨a, k, ha, hk_mem, hadd⟩
    have haa : sumset G A A (G.add a a₀) = true := (sumset_iff G A A _).mpr ⟨a, a₀, ha, ha₀, rfl⟩
    have hst := (stab_iff G (sumset G A A) k).mp hk_mem (G.add a a₀)
    have hsum : G.add (G.add a a₀) k = x := by
      calc G.add (G.add a a₀) k = G.add (G.add a k) a₀ := by rw [G.add_assoc, G.add_comm a₀ k, ← G.add_assoc]
        _ = G.add (G.sub x a₀) a₀ := by rw [hadd]
        _ = x := G.sub_add_cancel x a₀
    rw [hsum] at hst; rw [← hst]; exact haa
  have hdvd1 : card (stab G (sumset G A A)) ∣ card (sumset G A A) :=
    card_invariant_dvd G hK (fun _ hx => hx)
  have hdvd2 : card (stab G (sumset G A A)) ∣ card (sumset G A (stab G (sumset G A A))) :=
    card_invariant_dvd G hK (subgroup_le_stab_sumset_right G hK)
  rcases hdvd1 with ⟨q1, hq1⟩
  rcases hdvd2 with ⟨q2, hq2⟩
  have hKpos := stab_card_pos G (sumset G A A)
  have hq_eq : q1 = q2 := by
    apply Classical.byContradiction
    intro hne
    have hq2le : q2 ≤ q1 := by
      have hle' : card (stab G (sumset G A A)) * q2 ≤ card (stab G (sumset G A A)) * q1 := by
        rw [← hq1, ← hq2]; exact hAA_ge_AK
      exact Nat.le_of_mul_le_mul_left hle' hKpos
    have hq2lt : q2 + 1 ≤ q1 := by omega
    have hge : card (sumset G A A) ≥ card (sumset G A (stab G (sumset G A A))) + card (stab G (sumset G A A)) := by
      have hmul := Nat.mul_le_mul_left (card (stab G (sumset G A A))) hq2lt
      rw [Nat.mul_add, Nat.mul_one, ← hq2] at hmul
      rw [hq1]; exact hmul
    omega
  exact ⟨hKgt, by rw [hq1, hq2, hq_eq]⟩

end Frontier85.Kneser
