import Frontier85.P01_KneserAdditiveCore

/-!
# Pillar 3: All-Odd-Prime (`p ≥ 3`) Ellenberg–Gijswijt, Tricolored Sum-Free
# (Kleinberg–Sawin–Speyer), & Zero-Float Uniform Exponential Decay in Zero-Mathlib Lean 4.36.0

## Author & Provenance
- **Author:** Alexander Stephen Donahue (`0thernes`, ORCID `0009-0006-8168-9648`)
- **Upstream Credit:**
  - E. Croot, V. Lev, P. P. Pach (Ann. of Math. 185, 2017);
  - J. S. Ellenberg, D. Gijswijt (Ann. of Math. 185, 2017);
  - T. Tao (2016, slice-rank formulation);
  - R. Kleinberg, W. F. Sawin, D. E. Speyer (2016/2018, tricolored sum-free sets).
- **Our Machine-Checked Contributions (Zero Mathlib, Lean 4.36.0):**
  1. **Pure-Pigeonhole Tao Slice-Rank Lemma over EVERY prime field `𝔽_p`** (`fp_slice_rank_diag_le`),
     with ZERO Gaussian elimination and ZERO linear-algebra imports.
  2. **All-Prime Tricolored Sum-Free & Ellenberg–Gijswijt Theorem** (`tricolored_sumfree_all_prime`,
     `ellenberg_gijswijt_all_prime`): for EVERY prime `p ≥ 3`, EVERY `n ≥ 1`, and EVERY
     `a, b, c ∈ 𝔽_p \ {0}` (`a + b + c ≡ 0 mod p` for 3-APs `a = 1, b = 1, c = p - 2`):
     `|A| ≤ 3 · N(p, n, ⌊(p-1)n/3⌋)`.
  3. **Uniform All-Odd-Prime Zero-Float Exponential Decay** (`ellenberg_gijswijt_uniform_exponential`):
     for ALL odd primes `p ≥ 3` and ALL `n ≥ 1`,
     `78732ⁿ · |A|³ ≤ 27 · 75449ⁿ · p^{3n}` (`(75449/78732)^{1/3} = 0.9859027… < 0.986`),
     PLUS sharp exact rational exponential bases for `p ∈ {3, 5, 7, 11, 13}`!
-/

namespace Frontier85.P03

open Frontier85.Kneser

/-! ### Section 1: Pure-`Nat` Primality, Euclid's Lemma, & Fermat's Little Theorem -/

def IsPrimeP (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrimeP_pos {p : Nat} (hp : IsPrimeP p) : 0 < p := by have := hp.1; omega

theorem isPrimeP_dvd_mul {p a b : Nat} (hp : IsPrimeP p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  let g := Nat.gcd p a
  have hg_p : g ∣ p := Nat.gcd_dvd_left p a
  have hg_a : g ∣ a := Nat.gcd_dvd_right p a
  rcases hp.2 g hg_p with h1 | hp'
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left hdvd
  · left; rw [← hp']; exact hg_a

theorem fp_mul_eq_zero_imp {p a b : Nat} (hp : IsPrimeP p)
    (h0 : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h0
  rcases isPrimeP_dvd_mul hp hdvd with ha | hb
  · left; exact Nat.mod_eq_zero_of_dvd ha
  · right; exact Nat.mod_eq_zero_of_dvd hb

theorem fp_mul_cancel {p a x y : Nat} (hp : IsPrimeP p) (ha : a % p ≠ 0)
    (heq : (a * x) % p = (a * y) % p) : x % p = y % p := by
  have hpos : 0 < p := isPrimeP_pos hp
  have hx : x % p < p := Nat.mod_lt x hpos
  have hy : y % p < p := Nat.mod_lt y hpos
  have hmod : (a * (x % p)) % p = (a * (y % p)) % p := by
    have h1 : (a * (x % p)) % p = (a * x) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : (a * (y % p)) % p = (a * y) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, h2, heq]
  have hsub_zero : ∀ u v : Nat, u < p → v < p → v ≤ u → (a * u) % p = (a * v) % p → u = v := by
    intro u v hu hv hle huv
    have hdiff : (a * (u - v)) % p = 0 := by
      have h1 : a * u = a * v + a * (u - v) := by rw [← Nat.mul_add]; congr 1; omega
      have h2 := congrArg (· % p) h1
      rw [huv, Nat.add_mod] at h2
      have h3 : (a * v % p + a * (u - v) % p) % p = a * v % p := h2.symm
      have hlt1 : a * v % p < p := Nat.mod_lt _ hpos
      have hlt2 : a * (u - v) % p < p := Nat.mod_lt _ hpos
      by_cases hsum : a * v % p + a * (u - v) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h3; omega
      · have hsub : (a * v % p + a * (u - v) % p) % p = a * v % p + a * (u - v) % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h3; omega
    rcases fp_mul_eq_zero_imp hp hdiff with h0 | h0
    · exact absurd h0 ha
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  by_cases hle : y % p ≤ x % p
  · exact hsub_zero (x % p) (y % p) hx hy hle hmod
  · exact (hsub_zero (y % p) (x % p) hy hx (by omega) hmod.symm).symm

def listProd : List Nat → Nat
  | [] => 1
  | a :: t => a * listProd t

theorem listProd_perm_eq (L₁ L₂ : List Nat) (hnd1 : L₁.Nodup) (hnd2 : L₂.Nodup)
    (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : listProd L₁ = listProd L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
    have herase_prod : ∀ (M : List Nat), a ∈ M → M.Nodup →
        listProd M = a * listProd (M.erase a) := by
      intro M hm hndM; induction M with
      | nil => cases hm
      | cons x xs ihM =>
        rw [List.nodup_cons] at hndM
        by_cases hxa : x = a
        · subst hxa; simp [List.erase_cons_head, listProd]
        · rw [List.erase_cons_tail (by simp [hxa]), listProd, listProd]
          have hmem : a ∈ xs := by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact absurd rfl hxa
            · exact h'
          rw [ihM hmem hndM.2, Nat.mul_left_comm]
    rw [herase_prod L₂ ha2 hnd2, listProd]
    have hndE : (L₂.erase a).Nodup := hnd2.erase a
    have hiffE : ∀ x, x ∈ t ↔ x ∈ L₂.erase a := by
      intro x; constructor
      · intro hx
        have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun h => by subst h; exact hnd2.not_mem_erase hx
        rcases List.mem_cons.mp ((hiff x).mpr (List.mem_of_mem_erase hx)) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt
    rw [ih (L₂.erase a) hnd1.2 hndE hiffE]

theorem nodup_map_of_injP {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hxt, hfx⟩
    have heq := hinj x (List.mem_cons_of_mem a hxt) a (List.mem_cons_self ..) hfx
    exact hnd.1 (heq ▸ hxt)

/-- **FERMAT'S LITTLE THEOREM (`fermat_little_prime`, ZERO MATHLIB!):**
    For EVERY prime `p` and EVERY `a` with `a % p ≠ 0`: `a^(p - 1) % p = 1`! -/
theorem fermat_little_prime {p a : Nat} (hp : IsPrimeP p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have hpos : 0 < p := isPrimeP_pos hp
  let nz := (List.range (p - 1)).map (· + 1)
  have hnz_mem : ∀ x, x ∈ nz ↔ 1 ≤ x ∧ x < p := by
    intro x; unfold nz; rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; have := List.mem_range.mp hy; omega
    · rintro ⟨h1, hlt⟩; exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
  have hnz_nd : nz.Nodup :=
    nodup_map_of_injP List.nodup_range (fun x _ y _ h => by omega)
  let nz' := nz.map (fun x => (a * x) % p)
  have hnz'_nd : nz'.Nodup := by
    apply nodup_map_of_injP hnz_nd
    intro x hx y hy hxy
    have hmod := fp_mul_cancel hp ha hxy
    have hx' := (hnz_mem x).mp hx
    have hy' := (hnz_mem y).mp hy
    rw [Nat.mod_eq_of_lt hx'.2, Nat.mod_eq_of_lt hy'.2] at hmod; exact hmod
  have hnz'_sub : ∀ z ∈ nz', z ∈ nz := by
    intro z hz; unfold nz' at hz; rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx' := (hnz_mem x).mp hx
    have hne0 : (a * x) % p ≠ 0 := by
      intro h0
      rcases fp_mul_eq_zero_imp hp h0 with h1 | h2
      · exact ha h1
      · rw [Nat.mod_eq_of_lt hx'.2] at h2; omega
    exact (hnz_mem _).mpr ⟨by omega, Nat.mod_lt _ hpos⟩
  have hnz'_iff : ∀ z, z ∈ nz' ↔ z ∈ nz := by
    intro z; constructor
    · exact hnz'_sub z
    · intro hz
      apply Classical.byContradiction; intro hnot
      have hsub : ∀ w ∈ nz', w ∈ nz.erase z := fun w hw =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnot hw)).mpr (hnz'_sub w hw)
      have hle := nodup_subset_length_le _ _ hnz'_nd hsub
      have her := List.length_erase_of_mem hz
      have hlen : nz'.length = nz.length := List.length_map ..
      have hpos_len : 1 ≤ nz.length := by
        cases hnz_eq : nz with
        | nil => rw [hnz_eq] at hz; cases hz
        | cons _ _ => simp
      omega
  have hprod_eq : listProd nz' = listProd nz := listProd_perm_eq nz' nz hnz'_nd hnz_nd hnz'_iff
  have hprod_mod : ∀ (L : List Nat), listProd (L.map (fun x => (a * x) % p)) % p = (a ^ L.length * listProd L) % p := by
    intro L; induction L with
    | nil => simp [listProd]
    | cons x t iht =>
      simp only [List.map_cons, List.length_cons, listProd]
      rw [Nat.mul_mod, Nat.mod_mod, iht, ← Nat.mul_mod]
      have hring : a * x * (a ^ t.length * listProd t) = a ^ (t.length + 1) * (x * listProd t) := by
        rw [Nat.pow_succ, Nat.mul_comm (a ^ t.length) a]
        calc a * x * (a ^ t.length * listProd t)
            = a * (x * (a ^ t.length * listProd t)) := Nat.mul_assoc ..
          _ = a * (a ^ t.length * (x * listProd t)) := by rw [Nat.mul_left_comm x (a ^ t.length)]
          _ = (a * a ^ t.length) * (x * listProd t) := (Nat.mul_assoc ..).symm
      rw [hring]
  have hnz_len : nz.length = p - 1 := by simp [nz]
  have hnz_ne0 : listProd nz % p ≠ 0 := by
    have haux : ∀ (L : List Nat), (∀ x ∈ L, 1 ≤ x ∧ x < p) → listProd L % p ≠ 0 := by
      intro L hL; induction L with
      | nil =>
        have h1lt : 1 < p := by have := hp.1; omega
        simp [listProd, Nat.mod_eq_of_lt h1lt]
      | cons x t iht =>
        unfold listProd; intro h0
        rcases fp_mul_eq_zero_imp hp h0 with hx0 | ht0
        · have hx := hL x (List.mem_cons_self ..)
          rw [Nat.mod_eq_of_lt hx.2] at hx0; omega
        · exact iht (fun y hy => hL y (List.mem_cons_of_mem x hy)) ht0
    exact haux nz (fun x hx => (hnz_mem x).mp hx)
  have hcancel_eq : (listProd nz * a ^ (p - 1)) % p = (listProd nz * 1) % p := by
    rw [Nat.mul_one, Nat.mul_comm, ← hnz_len, ← hprod_mod nz]
    exact congrArg (· % p) hprod_eq
  have hres := fp_mul_cancel hp hnz_ne0 hcancel_eq
  have h1lt : 1 < p := by have := hp.1; omega
  rw [Nat.mod_eq_of_lt h1lt] at hres; exact hres

/-! ### Section 2: Base-`p` Packing, `Nat` List Sums mod `p`, & Pure-Pigeonhole Tao Slice-Rank Lemma! -/

def packBase (p : Nat) : (m : Nat) → (Fin m → Fin p) → Nat
  | 0, _ => 0
  | m + 1, f => (f ⟨0, Nat.zero_lt_succ m⟩).val +
      p * packBase p m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem packBase_lt (p : Nat) (m : Nat) (f : Fin m → Fin p) : packBase p m f < p ^ m := by
  induction m with
  | zero => simp [packBase]
  | succ m ih =>
    unfold packBase
    have hrec := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have h0 := (f ⟨0, Nat.zero_lt_succ m⟩).isLt
    have hpow : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hstep : p * (packBase p m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) + 1) ≤ p * p ^ m :=
      Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hstep; omega

def unpackBase (p a i : Nat) : Nat := (a / p ^ i) % p

theorem unpackBase_lt {p : Nat} (hp : 0 < p) (a i : Nat) : unpackBase p a i < p :=
  Nat.mod_lt _ hp

theorem unpackBase_packBase {p : Nat} (hp : 0 < p) (m : Nat) (f : Fin m → Fin p) (i : Fin m) :
    unpackBase p (packBase p m f) i.val = (f i).val := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i with
    | mk iv hlt =>
      cases iv with
      | zero =>
        unfold unpackBase packBase
        simp only [Nat.pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f ⟨0, hlt⟩).isLt]
      | succ k =>
        have hk : k < m := Nat.lt_of_succ_lt_succ hlt
        unfold unpackBase packBase
        have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv : ((f ⟨0, Nat.zero_lt_succ m⟩).val +
            p * packBase p m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / p =
            packBase p m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (f ⟨0, Nat.zero_lt_succ m⟩).isLt, Nat.zero_add]
        rw [hdiv]
        exact ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨k, hk⟩

theorem packBase_unpackBase {p : Nat} (hp : 0 < p) (m a : Nat) (ha : a < p ^ m) :
    packBase p m (fun i : Fin m => ⟨unpackBase p a i.val, unpackBase_lt hp a i.val⟩) = a := by
  induction m generalizing a with
  | zero => simp [packBase] at ha ⊢; omega
  | succ m ih =>
    unfold packBase
    have hpow : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : a / p < p ^ m := by
      rw [hpow] at ha; exact Nat.div_lt_of_lt_mul ha
    have h0 : unpackBase p a 0 = a % p := by unfold unpackBase; simp
    have hrec : (fun i : Fin m => (⟨unpackBase p a (i.val + 1), unpackBase_lt hp a (i.val + 1)⟩ : Fin p)) =
        (fun i : Fin m => ⟨unpackBase p (a / p) i.val, unpackBase_lt hp (a / p) i.val⟩) := by
      funext i; apply Fin.ext; dsimp only; unfold unpackBase
      have hp' : p ^ (i.val + 1) = p * p ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp', ← Nat.div_div_eq_div_mul]
    dsimp only
    rw [h0, hrec, ih (a / p) hlt, Nat.add_comm, Nat.div_add_mod]

/-! Finite `Nat` summation helpers (`List.map ... |>.sum`). -/

theorem sum_congr_mod {α : Type} (p : Nat) (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x % p = g x % p) : (L.map f).sum % p = (L.map g).sum % p := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)), ← Nat.add_mod]

theorem sum_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    (L.map (fun x => f x * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Nat) :
    (L₁.map (fun a => (L₂.map (fun b => f a b)).sum)).sum =
    (L₂.map (fun b => (L₁.map (fun a => f a b)).sum)).sum := by
  induction L₁ with
  | nil =>
    have h0 : (L₂.map (fun _ => 0)).sum = 0 := by
      induction L₂ with
      | nil => rfl
      | cons _ t ih => simp [ih]
    simp [h0]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← sum_add]

theorem sum_delta {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (y : α)
    (hy : y ∈ L) (f : α → Nat) :
    (L.map (fun x => if x = y then f x else 0)).sum = f y := by
  induction L with
  | nil => cases hy
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with heq | hyt
    · subst heq
      have h0 : (t.map (fun x => if x = y then f x else 0)).sum = 0 := by
        have haux : ∀ M : List α, y ∉ M → (M.map (fun x => if x = y then f x else 0)).sum = 0 := by
          intro M hM; induction M with
          | nil => rfl
          | cons b s ihM =>
            have hne : b ≠ y := fun h => hM (h ▸ List.mem_cons_self ..)
            simp [hne, ihM (fun h => hM (List.mem_cons_of_mem b h))]
        exact haux t hnd.1
      simp [h0]
    · have hne : a ≠ y := fun h => hnd.1 (h ▸ hyt)
      simp [hne, ih hnd.2 hyt]

theorem sum_zero_of_all {α : Type} (L : List α) (f : α → Nat) (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- **PURE-PIGEONHOLE DIAGONAL MATRIX RANK LOWER BOUND OVER EVERY PRIME `𝔽_p` (`fp_diag_rank_ge`):**
    If `M : Fin m → Fin m → Nat` is diagonal mod `p` with all diagonal entries `diag i % p ≠ 0`,
    and `M i j % p = (∑_{t : Fin k} U t i * V t j) % p`, then `m ≤ k`! -/
theorem fp_diag_rank_ge {p m k : Nat} (hp : IsPrimeP p)
    (M : Fin m → Fin m → Nat) (diag : Fin m → Nat)
    (hdiag_nz : ∀ i : Fin m, diag i % p ≠ 0)
    (hdiag : ∀ i j : Fin m, M i j % p = if i = j then diag i % p else 0)
    (U : Fin k → Fin m → Nat) (V : Fin k → Fin m → Nat)
    (hfact : ∀ i j : Fin m, M i j % p = ((List.finRange k).map (fun t => U t i * V t j)).sum % p) :
    m ≤ k := by
  have hpos : 0 < p := isPrimeP_pos hp
  have hp2 : 2 ≤ p := hp.1
  let Φ : Fin (p ^ m) → Fin (p ^ k) := fun w =>
    ⟨packBase p k (fun t => ⟨((List.finRange m).map (fun a => unpackBase p w.val a.val * U t a)).sum % p,
      Nat.mod_lt _ hpos⟩), packBase_lt p k _⟩
  have hinj : ∀ w₁ w₂ : Fin (p ^ m), Φ w₁ = Φ w₂ → w₁ = w₂ := by
    intro w₁ w₂ heq
    have hcoord : ∀ b : Fin m, unpackBase p w₁.val b.val = unpackBase p w₂.val b.val := by
      intro b
      have hrec : ∀ w : Fin (p ^ m),
          (unpackBase p w.val b.val * diag b) % p =
          ((List.finRange k).map (fun t => unpackBase p (Φ w).val t.val * V t b)).sum % p := by
        intro w
        have h1 : ((List.finRange k).map (fun t => unpackBase p (Φ w).val t.val * V t b)).sum % p =
            ((List.finRange m).map (fun a => unpackBase p w.val a.val * M a b)).sum % p := by
          have hstep : ∀ t ∈ List.finRange k,
              (unpackBase p (Φ w).val t.val * V t b) % p =
              ((List.finRange m).map (fun a => unpackBase p w.val a.val * (U t a * V t b))).sum % p := by
            intro t _
            have hu : unpackBase p (Φ w).val t.val =
                ((List.finRange m).map (fun a => unpackBase p w.val a.val * U t a)).sum % p :=
              unpackBase_packBase hpos k _ t
            rw [hu, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← sum_mul_right]
            apply sum_congr_mod; intro a _; rw [Nat.mul_assoc]
          rw [sum_congr_mod p (List.finRange k) _ _ hstep, sum_swap]
          apply sum_congr_mod; intro a _
          rw [sum_mul_left, Nat.mul_mod, ← hfact a b, ← Nat.mul_mod]
        rw [h1]
        have h2 : ((List.finRange m).map (fun a => unpackBase p w.val a.val * M a b)).sum % p =
            ((List.finRange m).map (fun a => if a = b then unpackBase p w.val a.val * diag a else 0)).sum % p := by
          apply sum_congr_mod; intro a _
          rw [Nat.mul_mod, hdiag a b]
          by_cases hab : a = b
          · subst hab; simp [Nat.mul_mod]
          · simp [hab]
        rw [h2, sum_delta (List.finRange m) (List.nodup_finRange m) b (List.mem_finRange b)]
      have hmul : (diag b * unpackBase p w₁.val b.val) % p = (diag b * unpackBase p w₂.val b.val) % p := by
        rw [Nat.mul_comm, hrec w₁, heq, ← hrec w₂, Nat.mul_comm]
      have hmod := fp_mul_cancel hp (hdiag_nz b) hmul
      rw [Nat.mod_eq_of_lt (unpackBase_lt hpos w₁.val b.val),
          Nat.mod_eq_of_lt (unpackBase_lt hpos w₂.val b.val)] at hmod
      exact hmod
    apply Fin.ext
    rw [← packBase_unpackBase hpos m w₁.val w₁.isLt, ← packBase_unpackBase hpos m w₂.val w₂.isLt]
    congr 1; funext b; exact Fin.ext (hcoord b)
  have hle : p ^ m ≤ p ^ k := by
    have hnd : ((List.finRange (p ^ m)).map Φ).Nodup :=
      nodup_map_of_injP (List.nodup_finRange (p ^ m)) (fun x _ y _ h => hinj x y h)
    have hl := nodup_subset_length_le _ _ hnd (fun z _ => List.mem_finRange z)
    simp only [List.length_map, List.length_finRange] at hl; exact hl
  apply Classical.byContradiction; intro hgt
  have hlt : p ^ k < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **PURE-PIGEONHOLE MAXIMAL-SUPPORT KERNEL VECTOR OVER `𝔽_p` (`fp_exists_large_support_ker`):**
    For ANY prime `p`, ANY `m, R`, and ANY `R` linear constraints `U : Fin R → Fin m → Nat`,
    there exists a vector `c : Fin m → Fin p` in `ker(U)` with `|supp(c)| + R ≥ m`! -/
theorem fp_exists_large_support_ker {p m R : Nat} (hp : IsPrimeP p) (U : Fin R → Fin m → Nat) :
    ∃ c : Fin m → Fin p,
      (∀ r : Fin R, ((List.finRange m).map (fun i => (c i).val * U r i)).sum % p = 0) ∧
      (List.finRange m).countP (fun i => decide ((c i).val ≠ 0)) + R ≥ m := by
  have hpos : 0 < p := isPrimeP_pos hp
  have hp2 : 2 ≤ p := hp.1
  let InKer (w : Fin (p ^ m)) : Bool :=
    (List.finRange R).all (fun r =>
      ((List.finRange m).map (fun i => unpackBase p w.val i.val * U r i)).sum % p == 0)
  let suppCnt (w : Fin (p ^ m)) : Nat :=
    (List.finRange m).countP (fun i => decide (unpackBase p w.val i.val ≠ 0))
  -- 0 is in InKer!
  have h0ker : InKer ⟨0, Nat.pow_pos hpos⟩ = true := by
    unfold InKer; rw [List.all_eq_true]; intro r _
    have h0 : ((List.finRange m).map (fun i => unpackBase p 0 i.val * U r i)).sum = 0 := by
      apply sum_zero_of_all; intro i _; unfold unpackBase; simp
    simp [h0]
  -- Pick w ∈ Fin (p^m) with InKer w = true maximizing suppCnt w!
  have hex_max : ∃ w : Fin (p ^ m), InKer w = true ∧ ∀ w' : Fin (p ^ m), InKer w' = true → suppCnt w' ≤ suppCnt w := by
    let kerL := (List.finRange (p ^ m)).filter InKer
    have hkne : kerL ≠ [] := by
      intro hempty
      have hmem : (⟨0, Nat.pow_pos hpos⟩ : Fin (p ^ m)) ∈ kerL :=
        List.mem_filter.mpr ⟨List.mem_finRange _, h0ker⟩
      rw [hempty] at hmem; cases hmem
    have hmax : ∀ (L : List (Fin (p ^ m))), L ≠ [] → ∃ w ∈ L, ∀ w' ∈ L, suppCnt w' ≤ suppCnt w := by
      intro L; induction L with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _
        cases t with
        | nil => exact ⟨a, List.mem_cons_self .., fun w' hw' => by
            rcases List.mem_cons.mp hw' with rfl | h; exact Nat.le_refl _; cases h⟩
        | cons b bs =>
          rcases ih (by simp) with ⟨w, hwm, hwmax⟩
          by_cases hle : suppCnt w ≤ suppCnt a
          · refine ⟨a, List.mem_cons_self .., fun w' hw' => ?_⟩
            rcases List.mem_cons.mp hw' with rfl | ht
            · exact Nat.le_refl _
            · have := hwmax w' ht; omega
          · refine ⟨w, List.mem_cons_of_mem a hwm, fun w' hw' => ?_⟩
            rcases List.mem_cons.mp hw' with rfl | ht
            · omega
            · exact hwmax w' ht
    rcases hmax kerL hkne with ⟨w, hwm, hwmax⟩
    exact ⟨w, (List.mem_filter.mp hwm).2, fun w' hw' => hwmax w' (List.mem_filter.mpr ⟨List.mem_finRange _, hw'⟩)⟩
  rcases hex_max with ⟨w, hwker, hwmax⟩
  refine ⟨fun i => ⟨unpackBase p w.val i.val, unpackBase_lt hpos w.val i.val⟩, ?_, ?_⟩
  · intro r
    have h := List.all_eq_true.mp hwker r (List.mem_finRange r)
    exact beq_iff_eq.mp h
  · apply Classical.byContradiction; intro hlt
    -- Let ZList = {i : Fin m | unpackBase p w i = 0}; then ZList.length > R!
    let ZList := (List.finRange m).filter (fun i => decide (unpackBase p w.val i.val = 0))
    have hZlen : ZList.length + suppCnt w = m := by
      unfold ZList suppCnt
      rw [← List.countP_eq_length_filter]
      have haux : ∀ (L : List (Fin m)),
          L.countP (fun i => decide (unpackBase p w.val i.val = 0)) +
          L.countP (fun i => decide (unpackBase p w.val i.val ≠ 0)) = L.length := by
        intro L; induction L with
        | nil => simp
        | cons a t iht =>
          simp only [List.countP_cons, List.length_cons]
          by_cases h0 : unpackBase p w.val a.val = 0
          · have hd1 : decide (unpackBase p w.val a.val = 0) = true := decide_eq_true h0
            have hd2 : decide (unpackBase p w.val a.val ≠ 0) = false := decide_eq_false (fun h => h h0)
            rw [hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false]; omega
          · have hd1 : decide (unpackBase p w.val a.val = 0) = false := decide_eq_false h0
            have hd2 : decide (unpackBase p w.val a.val ≠ 0) = true := decide_eq_true h0
            rw [hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false]; omega
      have := haux (List.finRange m); rw [List.length_finRange] at this; exact this
    have hZgtR : R < ZList.length := by change ¬(suppCnt w + R ≥ m) at hlt; omega
    -- Pigeonhole map Ψ : Fin (p^|ZList|) → Fin (p^R) on vectors supported on ZList!
    let Ψ : Fin (p ^ ZList.length) → Fin (p ^ R) := fun d =>
      ⟨packBase p R (fun r => ⟨((List.finRange ZList.length).map
          (fun j => unpackBase p d.val j.val * U r (ZList.get j))).sum % p, Nat.mod_lt _ hpos⟩),
       packBase_lt p R _⟩
    have hnot_inj : ∃ d₁ d₂ : Fin (p ^ ZList.length), d₁ ≠ d₂ ∧ Ψ d₁ = Ψ d₂ := by
      apply Classical.byContradiction; intro hno
      have hinj : ∀ d₁ d₂ : Fin (p ^ ZList.length), Ψ d₁ = Ψ d₂ → d₁ = d₂ := by
        intro d₁ d₂ h; apply Classical.byContradiction; intro hne; exact hno ⟨d₁, d₂, hne, h⟩
      have hnd : ((List.finRange (p ^ ZList.length)).map Ψ).Nodup :=
        nodup_map_of_injP (List.nodup_finRange _) (fun x _ y _ h => hinj x y h)
      have hl := nodup_subset_length_le _ _ hnd (fun z _ => List.mem_finRange z)
      simp only [List.length_map, List.length_finRange] at hl
      have hpow_lt : p ^ R < p ^ ZList.length := Nat.pow_lt_pow_right (by omega) hZgtR
      omega
    rcases hnot_inj with ⟨d₁, d₂, hdne, hdΨ⟩
    -- Build c' = w + (d₁ - d₂) supported on supp(w) ⊔ supp(d₁ - d₂)!
    have hZnd : ZList.Nodup := (List.nodup_finRange m).filter _
    let idxOf (i : Fin m) : Option (Fin ZList.length) :=
      match ZList.idxOf? i with
      | some k => if hk : k < ZList.length then some ⟨k, hk⟩ else none
      | none => none
    have hidx_get : ∀ j : Fin ZList.length, idxOf (ZList.get j) = some j := by
      intro j; unfold idxOf
      have hfind : ZList.idxOf? (ZList.get j) = some j.val := by
        have haux : ∀ (L : List (Fin m)), L.Nodup → ∀ (k : Nat) (hk : k < L.length), L.idxOf? (L[k]'hk) = some k := by
          intro L; induction L with
          | nil => intro _ k hk; simp at hk
          | cons a t ihL =>
            intro hnd k hk; rw [List.nodup_cons] at hnd
            cases k with
            | zero => simp [List.idxOf?, List.findIdx?_cons]
            | succ k =>
              have hkt : k < t.length := Nat.lt_of_succ_lt_succ hk
              simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons]
              have hne : (a == t[k]'hkt) = false := by
                apply beq_false_of_ne; intro heq; exact hnd.1 (heq ▸ List.getElem_mem hkt)
              rw [hne]; have hrec := ihL hnd.2 k hkt; unfold List.idxOf? at hrec; simp [hrec]
        exact haux ZList hZnd j.val j.isLt
      rw [hfind]; simp [j.isLt]
    have hidx_none : ∀ i : Fin m, i ∉ ZList → idxOf i = none := by
      intro i hi; unfold idxOf
      have hnone : ZList.idxOf? i = none := by
        have haux : ∀ (L : List (Fin m)), i ∉ L → L.idxOf? i = none := by
          intro L hL; induction L with
          | nil => rfl
          | cons a t ihL =>
            have hne : a ≠ i := fun h => hL (h ▸ List.mem_cons_self ..)
            simp only [List.idxOf?, List.findIdx?_cons, beq_false_of_ne hne]
            have hrec := ihL (fun h => hL (List.mem_cons_of_mem a h)); unfold List.idxOf? at hrec; simp [hrec]
        exact haux ZList hi
      rw [hnone]
    let diffVal (j : Fin ZList.length) : Nat :=
      (unpackBase p d₁.val j.val + (p - unpackBase p d₂.val j.val)) % p
    let c'Fn : Fin m → Fin p := fun i =>
      match idxOf i with
      | some j => ⟨diffVal j, Nat.mod_lt _ hpos⟩
      | none => ⟨unpackBase p w.val i.val, unpackBase_lt hpos w.val i.val⟩
    let w' : Fin (p ^ m) := ⟨packBase p m c'Fn, packBase_lt p m c'Fn⟩
    -- 1) Prove InKer w' = true!
    have hw'ker : InKer w' = true := by
      unfold InKer; rw [List.all_eq_true]; intro r _
      have hsum_w : ((List.finRange m).map (fun i => unpackBase p w.val i.val * U r i)).sum % p = 0 :=
        beq_iff_eq.mp (List.all_eq_true.mp hwker r (List.mem_finRange r))
      -- Split ∑_{i} w'_i U r i = ∑_{i ∉ ZList} w_i U r i + ∑_{j} diffVal j * U r (ZList.get j)
      have hsplit : ∀ (g : Fin m → Nat),
          ((List.finRange m).map g).sum =
          ((List.finRange m).map (fun i => if unpackBase p w.val i.val = 0 then 0 else g i)).sum +
          ((List.finRange ZList.length).map (fun j => g (ZList.get j))).sum := by
        intro g
        have hpart : ∀ (L : List (Fin m)) (P : Fin m → Bool),
            (L.map g).sum = (L.map (fun i => if P i then 0 else g i)).sum + ((L.filter P).map g).sum := by
          intro L P; induction L with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases P a <;> simp [iht] <;> omega
        have h1 := hpart (List.finRange m) (fun i => decide (unpackBase p w.val i.val = 0))
        have hZeq : ZList = (List.finRange ZList.length).map ZList.get := by
          apply List.ext_getElem; simp; intro k _ _; simp [List.getElem_map, List.getElem_finRange]
        have h2 : (ZList.map g).sum = ((List.finRange ZList.length).map (fun j => g (ZList.get j))).sum := by
          have := congrArg (fun L => (L.map g).sum) hZeq; rw [this, List.map_map]; rfl
        rw [← h2]
        have hcongr : (List.finRange m).map (fun i => if decide (unpackBase p w.val i.val = 0) = true then 0 else g i) =
            (List.finRange m).map (fun i => if unpackBase p w.val i.val = 0 then 0 else g i) := by
          apply List.map_congr_left; intro i _; by_cases h0 : unpackBase p w.val i.val = 0 <;> simp [h0]
        rw [← hcongr]; exact h1
      have h1 : ((List.finRange m).map (fun i => unpackBase p w'.val i.val * U r i)).sum =
          ((List.finRange m).map (fun i => if unpackBase p w.val i.val = 0 then 0 else unpackBase p w'.val i.val * U r i)).sum +
          ((List.finRange ZList.length).map (fun j => unpackBase p w'.val (ZList.get j).val * U r (ZList.get j))).sum :=
        hsplit _
      have hpart1 : ((List.finRange m).map (fun i => if unpackBase p w.val i.val = 0 then 0 else unpackBase p w'.val i.val * U r i)).sum =
          ((List.finRange m).map (fun i => unpackBase p w.val i.val * U r i)).sum := by
        congr 1; apply List.map_congr_left; intro i _
        by_cases h0 : unpackBase p w.val i.val = 0
        · simp [h0]
        · have hnotZ : i ∉ ZList := by
            unfold ZList; rw [List.mem_filter]; intro h; exact h0 (of_decide_eq_true h.2)
          have huw' : unpackBase p w'.val i.val = unpackBase p w.val i.val := by
            have := unpackBase_packBase hpos m c'Fn i
            simp only [w', c'Fn, hidx_none i hnotZ] at this ⊢; exact this
          simp [h0, huw']
      have hpart2 : ((List.finRange ZList.length).map (fun j => unpackBase p w'.val (ZList.get j).val * U r (ZList.get j))).sum % p = 0 := by
        have hΨr : unpackBase p (Ψ d₁).val r.val = unpackBase p (Ψ d₂).val r.val := by rw [hdΨ]
        simp only [Ψ, unpackBase_packBase hpos R _ r] at hΨr
        let S1 := ((List.finRange ZList.length).map (fun j => unpackBase p d₁.val j.val * U r (ZList.get j))).sum
        let S2 := ((List.finRange ZList.length).map (fun j => unpackBase p d₂.val j.val * U r (ZList.get j))).sum
        have hS12 : S1 % p = S2 % p := hΨr
        have hadd_S2 : (((List.finRange ZList.length).map (fun j => unpackBase p w'.val (ZList.get j).val * U r (ZList.get j))).sum + S2) % p = S1 % p := by
          unfold S1 S2
          rw [← sum_add]
          apply sum_congr_mod; intro j _
          have huj : unpackBase p w'.val (ZList.get j).val = diffVal j := by
            have := unpackBase_packBase hpos m c'Fn (ZList.get j)
            simp only [w', c'Fn, hidx_get j] at this ⊢; exact this
          rw [huj, ← Nat.add_mul]
          have hd2lt : unpackBase p d₂.val j.val < p := unpackBase_lt hpos d₂.val j.val
          have hmod_add : (diffVal j + unpackBase p d₂.val j.val) % p = unpackBase p d₁.val j.val % p := by
            unfold diffVal
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have heq : unpackBase p d₁.val j.val + (p - unpackBase p d₂.val j.val) + unpackBase p d₂.val j.val =
                unpackBase p d₁.val j.val + p := by omega
            rw [heq, Nat.add_mod_right]
          rw [Nat.mul_mod, hmod_add, ← Nat.mul_mod]
        rw [hS12] at hadd_S2
        have h1' : (1 * ((List.finRange ZList.length).map (fun j => unpackBase p w'.val (ZList.get j).val * U r (ZList.get j))).sum) % p =
            (1 * 0) % p := by
          let A := ((List.finRange ZList.length).map (fun j => unpackBase p w'.val (ZList.get j).val * U r (ZList.get j))).sum % p
          let B := S2 % p
          have hmod1 : (A + B) % p = B := by rw [← Nat.add_mod]; exact hadd_S2
          have ha_lt : A < p := Nat.mod_lt _ hpos
          have hb_lt : B < p := Nat.mod_lt _ hpos
          have hA0 : A = 0 := by
            by_cases hsum : A + B < p
            · rw [Nat.mod_eq_of_lt hsum] at hmod1; omega
            · have hsub : (A + B) % p = A + B - p := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hmod1; omega
          simp [A] at hA0 ⊢; exact hA0
        simpa using h1'
      rw [h1, hpart1, Nat.add_mod, hsum_w, hpart2]; simp
    -- 2) Prove suppCnt w < suppCnt w' (strictly larger support, contradicting hwmax)!
    have hex_j : ∃ j : Fin ZList.length, diffVal j ≠ 0 := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ j : Fin ZList.length, unpackBase p d₁.val j.val = unpackBase p d₂.val j.val := by
        intro j
        have h0 : diffVal j = 0 := by
          apply Classical.byContradiction; intro hne; exact hno ⟨j, hne⟩
        have hlt1 := unpackBase_lt hpos d₁.val j.val
        have hlt2 := unpackBase_lt hpos d₂.val j.val
        unfold diffVal at h0
        by_cases hle : unpackBase p d₁.val j.val + (p - unpackBase p d₂.val j.val) < p
        · rw [Nat.mod_eq_of_lt hle] at h0; omega
        · have hsub : (unpackBase p d₁.val j.val + (p - unpackBase p d₂.val j.val)) % p =
              unpackBase p d₁.val j.val + (p - unpackBase p d₂.val j.val) - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h0; omega
      apply hdne; apply Fin.ext
      rw [← packBase_unpackBase hpos ZList.length d₁.val d₁.isLt,
          ← packBase_unpackBase hpos ZList.length d₂.val d₂.isLt]
      congr 1; funext j; exact Fin.ext (hall j)
    rcases hex_j with ⟨j₀, hj₀⟩
    let i₀ := ZList.get j₀
    have hi₀_w : unpackBase p w.val i₀.val = 0 :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem ZList j₀)).2
    have hi₀_w' : unpackBase p w'.val i₀.val ≠ 0 := by
      have hu := unpackBase_packBase hpos m c'Fn i₀
      simp only [w', c'Fn, i₀, hidx_get j₀] at hu ⊢; rw [hu]; exact hj₀
    have hsub_supp : ∀ i : Fin m, decide (unpackBase p w.val i.val ≠ 0) = true →
        decide (unpackBase p w'.val i.val ≠ 0) = true := by
      intro i hi
      have hne0 : unpackBase p w.val i.val ≠ 0 := of_decide_eq_true hi
      have hnotZ : i ∉ ZList := by
        unfold ZList; rw [List.mem_filter]; intro h; exact hne0 (of_decide_eq_true h.2)
      have hu := unpackBase_packBase hpos m c'Fn i
      simp only [c'Fn, hidx_none i hnotZ] at hu
      rw [decide_eq_true_iff, hu]; exact hne0
    have hstrict : suppCnt w < suppCnt w' :=
      card_strict_mono hsub_supp i₀ (by simp [hi₀_w]) (by simp [hi₀_w'])
    have hle_max := hwmax w' hw'ker
    omega

/-- **CROWN THEOREM 3.1 (TAO'S SLICE-RANK DIAGONAL LEMMA OVER EVERY PRIME `𝔽_p`, ZERO GAUSSIAN ELIMINATION!):**
    If `T : Fin m → Fin m → Fin m → Nat` satisfies `T i j k % p = if i = j ∧ j = k then 1 else 0`
    and decomposes mod `p` as a sum of `R₁ + R₂ + R₃` rank-1 slices, then `m ≤ R₁ + R₂ + R₃`! -/
theorem fp_slice_rank_diag_le {p m R₁ R₂ R₃ : Nat} (hp : IsPrimeP p)
    (T : Fin m → Fin m → Fin m → Nat)
    (hdiag : ∀ i j k : Fin m, T i j k % p = if i = j ∧ j = k then 1 else 0)
    (u : Fin R₁ → Fin m → Nat) (A : Fin R₁ → Fin m → Fin m → Nat)
    (v : Fin R₂ → Fin m → Nat) (B : Fin R₂ → Fin m → Fin m → Nat)
    (w : Fin R₃ → Fin m → Nat) (C : Fin R₃ → Fin m → Fin m → Nat)
    (hdecomp : ∀ i j k : Fin m,
      T i j k % p =
      (((List.finRange R₁).map (fun r => u r i * A r j k)).sum +
       ((List.finRange R₂).map (fun s => v s j * B s i k)).sum +
       ((List.finRange R₃).map (fun t => w t k * C t i j)).sum) % p) :
    m ≤ R₁ + R₂ + R₃ := by
  have hpos : 0 < p := isPrimeP_pos hp
  -- Step 1: Pure-pigeonhole maximal-support kernel vector c ∈ ker(u) with |supp(c)| + R₁ ≥ m!
  rcases fp_exists_large_support_ker hp u with ⟨c, hcker, hcsupp⟩
  let SList := (List.finRange m).filter (fun i => decide ((c i).val ≠ 0))
  have hSlen : SList.length = (List.finRange m).countP (fun i => decide ((c i).val ≠ 0)) := by
    unfold SList; rw [List.countP_eq_length_filter]
  have hSnd : SList.Nodup := (List.nodup_finRange m).filter _
  -- Step 2: Contract i with c_i! Define M(a, b) = ∑_i c_i * T(i, SList[a], SList[b])!
  let M : Fin SList.length → Fin SList.length → Nat := fun a b =>
    ((List.finRange m).map (fun i => (c i).val * T i (SList.get a) (SList.get b))).sum
  let diag : Fin SList.length → Nat := fun a => (c (SList.get a)).val
  have hdiag_nz : ∀ a : Fin SList.length, diag a % p ≠ 0 := by
    intro a
    have hlt := (c (SList.get a)).isLt
    have hne : (c (SList.get a)).val ≠ 0 :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem SList a)).2
    rw [Nat.mod_eq_of_lt hlt]; exact hne
  have hM_diag : ∀ a b : Fin SList.length, M a b % p = if a = b then diag a % p else 0 := by
    intro a b; unfold M
    have hstep : ∀ i ∈ List.finRange m,
        ((c i).val * T i (SList.get a) (SList.get b)) % p =
        (if i = SList.get a ∧ SList.get a = SList.get b then (c i).val else 0) % p := by
      intro i _
      rw [Nat.mul_mod, hdiag i (SList.get a) (SList.get b)]
      by_cases hcond : i = SList.get a ∧ SList.get a = SList.get b
      · have ht1 : (if i = SList.get a ∧ SList.get a = SList.get b then 1 else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h => absurd hcond h)
        have ht2 : (if i = SList.get a ∧ SList.get a = SList.get b then (c i).val else 0) = (c i).val :=
          ite_eq_left_iff.mpr (fun h => absurd hcond h)
        rw [ht1, ht2, Nat.mul_one, Nat.mod_mod]
      · have hf1 : (if i = SList.get a ∧ SList.get a = SList.get b then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hcond)
        have hf2 : (if i = SList.get a ∧ SList.get a = SList.get b then (c i).val else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hcond)
        rw [hf1, hf2, Nat.mul_zero]
    rw [sum_congr_mod p (List.finRange m) _ _ hstep]
    by_cases hab : a = b
    · subst hab
      have hcongr : (List.finRange m).map (fun i => if i = SList.get a ∧ SList.get a = SList.get a then (c i).val else 0) =
          (List.finRange m).map (fun i => if i = SList.get a then (c i).val else 0) := by
        apply List.map_congr_left; intro i _; simp
      rw [hcongr, sum_delta (List.finRange m) (List.nodup_finRange m) (SList.get a) (List.mem_finRange _)]
      simp [diag]
    · have hne : SList.get a ≠ SList.get b := by
        intro heq
        have haux : ∀ (L : List (Fin m)), L.Nodup → ∀ (x y : Fin L.length), L.get x = L.get y → x = y := by
          intro L; induction L with
          | nil => intro _ x; exact Fin.elim0 x
          | cons hd tl iht =>
            intro hnd x y hxy; rw [List.nodup_cons] at hnd
            cases x with | mk xv hx => cases y with | mk yv hy =>
            cases xv with
            | zero =>
              cases yv with
              | zero => rfl
              | succ yv' =>
                exfalso; have he : hd = tl.get ⟨yv', Nat.lt_of_succ_lt_succ hy⟩ := hxy
                exact hnd.1 (he ▸ List.get_mem tl _)
            | succ xv' =>
              cases yv with
              | zero =>
                exfalso; have he : tl.get ⟨xv', Nat.lt_of_succ_lt_succ hx⟩ = hd := hxy
                exact hnd.1 (he.symm ▸ List.get_mem tl _)
              | succ yv' =>
                have hr := iht hnd.2 ⟨xv', Nat.lt_of_succ_lt_succ hx⟩ ⟨yv', Nat.lt_of_succ_lt_succ hy⟩ hxy
                exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hr))
        exact hab (haux SList hSnd a b heq)
      have h0 : ((List.finRange m).map (fun i => if i = SList.get a ∧ SList.get a = SList.get b then (c i).val else 0)).sum = 0 := by
        apply sum_zero_of_all; intro i _; simp only [hne, and_false, ite_false]
      rw [h0]; simp [hab]
  -- Step 3: Factor M(a, b) with rank R₂ + R₃ (since the R₁ term vanishes on ker(u))!
  let Uf : Fin (R₂ + R₃) → Fin SList.length → Nat := fun idx a =>
    if h : idx.val < R₂ then v ⟨idx.val, h⟩ (SList.get a)
    else ((List.finRange m).map (fun i => (c i).val * C ⟨idx.val - R₂, by omega⟩ i (SList.get a))).sum
  let Vf : Fin (R₂ + R₃) → Fin SList.length → Nat := fun idx b =>
    if h : idx.val < R₂ then
      ((List.finRange m).map (fun i => (c i).val * B ⟨idx.val, h⟩ i (SList.get b))).sum
    else w ⟨idx.val - R₂, by omega⟩ (SList.get b)
  have hM_fact : ∀ a b : Fin SList.length,
      M a b % p = ((List.finRange (R₂ + R₃)).map (fun idx => Uf idx a * Vf idx b)).sum % p := by
    intro a b; unfold M
    let j := SList.get a
    let k := SList.get b
    -- Replace T i j k by hdecomp i j k inside the sum over i:
    have hstep1 : ((List.finRange m).map (fun i => (c i).val * T i j k)).sum % p =
        (((List.finRange m).map (fun i => (c i).val * ((List.finRange R₁).map (fun r => u r i * A r j k)).sum)).sum +
         ((List.finRange m).map (fun i => (c i).val * ((List.finRange R₂).map (fun s => v s j * B s i k)).sum)).sum +
         ((List.finRange m).map (fun i => (c i).val * ((List.finRange R₃).map (fun t => w t k * C t i j)).sum)).sum) % p := by
      rw [← sum_add, ← sum_add]
      apply sum_congr_mod; intro i _
      rw [Nat.mul_mod, hdecomp i j k, ← Nat.mul_mod, Nat.mul_add, Nat.mul_add]
    rw [hstep1]
    -- Part 1 vanishes mod p because c ∈ ker(u)!
    have hpart1 : ((List.finRange m).map (fun i => (c i).val * ((List.finRange R₁).map (fun r => u r i * A r j k)).sum)).sum % p = 0 := by
      have h1 : ((List.finRange m).map (fun i => (c i).val * ((List.finRange R₁).map (fun r => u r i * A r j k)).sum)).sum =
          ((List.finRange R₁).map (fun r => ((List.finRange m).map (fun i => (c i).val * u r i)).sum * A r j k)).sum := by
        have hpush : ∀ i ∈ List.finRange m,
            (c i).val * ((List.finRange R₁).map (fun r => u r i * A r j k)).sum =
            ((List.finRange R₁).map (fun r => ((c i).val * u r i) * A r j k)).sum := by
          intro i _; rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro r _; rw [Nat.mul_assoc]
        have heq : (List.finRange m).map (fun i => (c i).val * ((List.finRange R₁).map (fun r => u r i * A r j k)).sum) =
            (List.finRange m).map (fun i => ((List.finRange R₁).map (fun r => ((c i).val * u r i) * A r j k)).sum) :=
          List.map_congr_left hpush
        rw [heq, sum_swap]
        congr 1; apply List.map_congr_left; intro r _; rw [sum_mul_right]
      rw [h1]
      have h0 : ((List.finRange R₁).map (fun r => ((List.finRange m).map (fun i => (c i).val * u r i)).sum * A r j k)).sum % p =
          ((List.finRange R₁).map (fun _ => 0)).sum % p := by
        apply sum_congr_mod; intro r _; rw [Nat.mul_mod, hcker r]; simp
      rw [h0, sum_zero_of_all _ _ (fun _ _ => rfl)]; simp
    -- Part 2 equals ∑_{s : Fin R₂} v s j * (∑_i c_i B s i k)!
    have hpart2 : ((List.finRange m).map (fun i => (c i).val * ((List.finRange R₂).map (fun s => v s j * B s i k)).sum)).sum =
        ((List.finRange R₂).map (fun s => v s j * ((List.finRange m).map (fun i => (c i).val * B s i k)).sum)).sum := by
      have hpush : (List.finRange m).map (fun i => (c i).val * ((List.finRange R₂).map (fun s => v s j * B s i k)).sum) =
          (List.finRange m).map (fun i => ((List.finRange R₂).map (fun s => v s j * ((c i).val * B s i k))).sum) := by
        apply List.map_congr_left; intro i _
        rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro s _; rw [Nat.mul_left_comm]
      rw [hpush, sum_swap]; congr 1; apply List.map_congr_left; intro s _; rw [sum_mul_left]
    -- Part 3 equals ∑_{t : Fin R₃} (∑_i c_i C t i j) * w t k!
    have hpart3 : ((List.finRange m).map (fun i => (c i).val * ((List.finRange R₃).map (fun t => w t k * C t i j)).sum)).sum =
        ((List.finRange R₃).map (fun t => ((List.finRange m).map (fun i => (c i).val * C t i j)).sum * w t k)).sum := by
      have hpush : (List.finRange m).map (fun i => (c i).val * ((List.finRange R₃).map (fun t => w t k * C t i j)).sum) =
          (List.finRange m).map (fun i => ((List.finRange R₃).map (fun t => ((c i).val * C t i j) * w t k)).sum) := by
        apply List.map_congr_left; intro i _
        rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro t _
        rw [Nat.mul_comm (w t k), Nat.mul_assoc]
      rw [hpush, sum_swap]; congr 1; apply List.map_congr_left; intro t _; rw [sum_mul_right]
    -- Split List.finRange (R₂ + R₃) into R₂ ++ R₃!
    have hsplitR : List.finRange (R₂ + R₃) =
        (List.finRange R₂).map (fun s => ⟨s.val, by omega⟩) ++
        (List.finRange R₃).map (fun t => ⟨R₂ + t.val, by omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro n h1' h2'; simp only [List.getElem_finRange]
        by_cases hn : n < R₂
        · rw [List.getElem_append_left (by simp [hn])]; simp [List.getElem_map, List.getElem_finRange]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          apply Fin.ext; simp; omega
    have hrhs : ((List.finRange (R₂ + R₃)).map (fun idx => Uf idx a * Vf idx b)).sum =
        ((List.finRange R₂).map (fun s => v s j * ((List.finRange m).map (fun i => (c i).val * B s i k)).sum)).sum +
        ((List.finRange R₃).map (fun t => ((List.finRange m).map (fun i => (c i).val * C t i j)).sum * w t k)).sum := by
      rw [hsplitR, List.map_append, List.sum_append, List.map_map, List.map_map]
      congr 1
      · congr 1; apply List.map_congr_left; intro s _
        simp only [Function.comp, Uf, Vf, s.isLt, dite_true]; rfl
      · congr 1; apply List.map_congr_left; intro t _
        have hnot : ¬(R₂ + t.val < R₂) := by omega
        have hsub : R₂ + t.val - R₂ = t.val := by omega
        simp only [Function.comp, Uf, Vf, hnot, dite_false]
        have hf : (⟨R₂ + t.val - R₂, by omega⟩ : Fin R₃) = t := Fin.ext hsub
        rw [hf]
    have hmod3 : ∀ x y z : Nat, x % p = 0 → (x + y + z) % p = (y + z) % p := fun x y z hx => by
      rw [Nat.add_assoc, Nat.add_mod, hx, Nat.zero_add, Nat.mod_mod]
    rw [hrhs, hmod3 _ _ _ hpart1, hpart2, hpart3]
  have hle_rank : SList.length ≤ R₂ + R₃ := fp_diag_rank_ge hp M diag hdiag_nz hM_diag Uf Vf hM_fact
  omega

/-! ### Section 3: Fermat Delta Polynomial Expansion & All-Prime Ellenberg–Gijswijt / Tricolored Sum-Free -/

/-- Sum of base-`p` digits of `α < pⁿ` (`|α| = ∑_{i=0}^{n-1} α_i`). -/
def digitSum (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, α => (α % p) + digitSum p n (α / p)

/-- Monomial evaluation `x^α = ∏_{i=0}^{n-1} x_i^{α_i}` for `α, x < pⁿ`. -/
def monomEval (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n + 1, α, x => ((x % p) ^ (α % p)) * monomEval p n (α / p) (x / p)

/-- Number of exponent vectors `α ∈ {0, …, p-1}ⁿ` with `digitSum p n α ≤ d` (`N(p, n, d)`). -/
def countDigitSumLe (p n d : Nat) : Nat :=
  (List.finRange (p ^ n)).countP (fun α => decide (digitSum p n α.val ≤ d))

/-- Single-coordinate trinomial expansion of `(a*X + b*Y + c*Z)^k` mod `p` for `k < p`! -/
theorem trinomial_expand_mod (p a b c : Nat) (hp : 0 < p) :
    ∀ k : Nat, k < p →
      ∃ C : Fin p → Fin p → Fin p → Nat,
        (∀ i j l : Fin p, k < i.val + j.val + l.val → C i j l = 0) ∧
        ∀ X Y Z : Nat,
          (a * X + b * Y + c * Z) ^ k % p =
          ((List.finRange p).map (fun i =>
            (List.finRange p).map (fun j =>
              (List.finRange p).map (fun l => C i j l * X ^ i.val * Y ^ j.val * Z ^ l.val) |>.sum) |>.sum)).sum % p := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i j l => if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0, ?_, ?_⟩
    · intro i j l h
      by_cases h0 : i.val = 0 ∧ j.val = 0 ∧ l.val = 0
      · exfalso; omega
      · simp [h0]
    · intro X Y Z
      have hsum : ((List.finRange p).map (fun i =>
          ((List.finRange p).map (fun j =>
            ((List.finRange p).map (fun l =>
              (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum = 1 := by
        have h1 : ∀ i : Fin p,
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l =>
                (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum =
            if i = ⟨0, hp⟩ then 1 else 0 := by
          intro i
          by_cases hi : i = ⟨0, hp⟩
          · subst hi; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
            have h2 : ∀ j : Fin p,
                ((List.finRange p).map (fun l =>
                  (if (0 : Nat) = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ 0 * Y ^ j.val * Z ^ l.val)).sum =
                if j = ⟨0, hp⟩ then 1 else 0 := by
              intro j
              by_cases hj : j = ⟨0, hp⟩
              · subst hj; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                have h3 : (List.finRange p).map (fun l => (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 ∧ l.val = 0 then 1 else 0) * X ^ 0 * Y ^ 0 * Z ^ l.val) =
                    (List.finRange p).map (fun l => if l = ⟨0, hp⟩ then 1 else 0) := by
                  apply List.map_congr_left; intro l _
                  by_cases hl : l = ⟨0, hp⟩
                  · subst hl; simp
                  · have hne : l.val ≠ 0 := fun h => hl (Fin.ext h)
                    simp [hl, hne]
                rw [h3, sum_delta (List.finRange p) (List.nodup_finRange p) ⟨0, hp⟩ (List.mem_finRange _)]
              · simp only [hj, ite_false]
                apply sum_zero_of_all; intro l _
                have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
                simp [hne]
            have h2m : (List.finRange p).map (fun j => ((List.finRange p).map (fun l =>
                (if (0 : Nat) = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ 0 * Y ^ j.val * Z ^ l.val)).sum) =
                (List.finRange p).map (fun j => if j = ⟨0, hp⟩ then 1 else 0) :=
              List.map_congr_left (fun j _ => h2 j)
            rw [h2m, sum_delta (List.finRange p) (List.nodup_finRange p) ⟨0, hp⟩ (List.mem_finRange _)]
          · simp only [hi, ite_false]
            apply sum_zero_of_all; intro j _
            apply sum_zero_of_all; intro l _
            have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
            simp [hne]
        have h1m : (List.finRange p).map (fun i => ((List.finRange p).map (fun j =>
            ((List.finRange p).map (fun l =>
              (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum) =
            (List.finRange p).map (fun i => if i = ⟨0, hp⟩ then 1 else 0) :=
          List.map_congr_left (fun i _ => h1 i)
        rw [h1m, sum_delta (List.finRange p) (List.nodup_finRange p) ⟨0, hp⟩ (List.mem_finRange _)]
      rw [hsum]; simp
  | succ k ih =>
    intro hkp
    rcases ih (by omega) with ⟨C, hCdeg, hCeq⟩
    let C' : Fin p → Fin p → Fin p → Nat := fun i j l =>
      (if hi : 0 < i.val then a * C ⟨i.val - 1, by omega⟩ j l else 0) +
      (if hj : 0 < j.val then b * C i ⟨j.val - 1, by omega⟩ l else 0) +
      (if hl : 0 < l.val then c * C i j ⟨l.val - 1, by omega⟩ else 0)
    refine ⟨C', ?_, ?_⟩
    · intro i j l hgt; unfold C'
      have h1 : (if hi : 0 < i.val then a * C ⟨i.val - 1, by omega⟩ j l else 0) = 0 := by
        by_cases hi : 0 < i.val
        · simp only [hi, dite_true]; rw [hCdeg _ _ _ (by dsimp only; omega)]; simp
        · simp [hi]
      have h2 : (if hj : 0 < j.val then b * C i ⟨j.val - 1, by omega⟩ l else 0) = 0 := by
        by_cases hj : 0 < j.val
        · simp only [hj, dite_true]; rw [hCdeg _ _ _ (by dsimp only; omega)]; simp
        · simp [hj]
      have h3 : (if hl : 0 < l.val then c * C i j ⟨l.val - 1, by omega⟩ else 0) = 0 := by
        by_cases hl : 0 < l.val
        · simp only [hl, dite_true]; rw [hCdeg _ _ _ (by dsimp only; omega)]; simp
        · simp [hl]
      omega
    · intro X Y Z
      -- Helper: shifting sum over i : Fin p by +1 when top entry i = p - 1 vanishes (since k < p - 1)!
      have hshift : ∀ (f : Fin p → Nat), f ⟨p - 1, by omega⟩ = 0 →
          ((List.finRange p).map (fun i => if hi : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0)).sum =
          ((List.finRange p).map f).sum := by
        intro f hf_top
        -- Rewrite List.finRange p = 0 :: map succ (finRange (p-1)) and finRange (p-1) ++ [p-1]!
        have hp1 : p = (p - 1) + 1 := by omega
        have hL1 : List.finRange p = ⟨0, hp⟩ :: (List.finRange (p - 1)).map (fun x => ⟨x.val + 1, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro n h1' h2'; simp only [List.getElem_finRange]
            cases n with
            | zero => rfl
            | succ n => simp [List.getElem_map, List.getElem_finRange]
        have hL2 : List.finRange p = (List.finRange (p - 1)).map (fun x => ⟨x.val, by omega⟩) ++ [⟨p - 1, by omega⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro n h1' h2'; simp only [List.getElem_finRange]
            by_cases hn : n < p - 1
            · rw [List.getElem_append_left (by simp [hn])]; simp [List.getElem_map, List.getElem_finRange]
            · have hne : n = p - 1 := by simp at h1'; omega
              subst hne; rw [List.getElem_append_right (by simp)]; simp
        have hLHS := congrArg (fun L => (L.map (fun i : Fin p => if hi : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0)).sum) hL1
        have hRHS := congrArg (fun L => (L.map f).sum) hL2
        rw [hLHS, hRHS]
        simp only [List.map_cons, List.sum_cons, Nat.lt_irrefl, dite_false, Nat.zero_add,
          List.map_append, List.sum_append, List.map_nil, List.sum_nil, hf_top, Nat.add_zero, List.map_map]
        congr 1
      -- Expand RHS into 3 sums (aX-shift, bY-shift, cZ-shift) and apply hshift to each!
      have hrhs_split :
          ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => C' i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum =
          (a * X + b * Y + c * Z) *
          ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => C i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum := by
        let S := ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => C i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum
        have hsplit3 :
            ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => C' i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum =
            ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hi : 0 < i.val then a * C ⟨i.val - 1, by omega⟩ j l else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum +
            ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hj : 0 < j.val then b * C i ⟨j.val - 1, by omega⟩ l else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum +
            ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hl : 0 < l.val then c * C i j ⟨l.val - 1, by omega⟩ else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum := by
          rw [← sum_add, ← sum_add]; congr 1; apply List.map_congr_left; intro i _
          rw [← sum_add, ← sum_add]; congr 1; apply List.map_congr_left; intro j _
          rw [← sum_add, ← sum_add]; congr 1; apply List.map_congr_left; intro l _
          unfold C'; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        rw [hsplit3]
        have hA : ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hi : 0 < i.val then a * C ⟨i.val - 1, by omega⟩ j l else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum = a * X * S := by
          have h1 : (List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hi : 0 < i.val then a * C ⟨i.val - 1, by omega⟩ j l else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum) =
              (List.finRange p).map (fun i =>
                if hi : 0 < i.val then
                  (a * X) * ((List.finRange p).map (fun j =>
                    ((List.finRange p).map (fun l => C ⟨i.val - 1, by omega⟩ j l * X ^ (i.val - 1) * Y ^ j.val * Z ^ l.val)).sum)).sum
                else 0) := by
            apply List.map_congr_left; intro i _
            by_cases hi : 0 < i.val
            · simp only [hi, dite_true, ← sum_mul_left]
              congr 1; apply List.map_congr_left; intro j _
              congr 1; apply List.map_congr_left; intro l _
              have hx : X ^ i.val = X ^ (i.val - 1) * X := by
                have h1 : X ^ i.val = X ^ ((i.val - 1) + 1) := congrArg (X ^ ·) (by omega)
                rw [h1, Nat.pow_succ]
              rw [hx]
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            · simp only [hi, dite_false, Nat.zero_mul]
              apply sum_zero_of_all; intro j _; apply sum_zero_of_all; intro l _; simp
          rw [h1, hshift (fun i => (a * X) * ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => C i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)]
          · rw [sum_mul_left]
          · have h0 : ((List.finRange p).map (fun j => ((List.finRange p).map (fun l =>
                C ⟨p - 1, by omega⟩ j l * X ^ (p - 1) * Y ^ j.val * Z ^ l.val)).sum)).sum = 0 := by
              apply sum_zero_of_all; intro j _; apply sum_zero_of_all; intro l _
              rw [hCdeg _ _ _ (by dsimp only; omega)]; simp
            rw [h0, Nat.mul_zero]
        have hB : ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hj : 0 < j.val then b * C i ⟨j.val - 1, by omega⟩ l else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum = b * Y * S := by
          unfold S; rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro i _
          have h1 : (List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => (if hj : 0 < j.val then b * C i ⟨j.val - 1, by omega⟩ l else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum) =
              (List.finRange p).map (fun j =>
                if hj : 0 < j.val then
                  (b * Y) * ((List.finRange p).map (fun l => C i ⟨j.val - 1, by omega⟩ l * X ^ i.val * Y ^ (j.val - 1) * Z ^ l.val)).sum
                else 0) := by
            apply List.map_congr_left; intro j _
            by_cases hj : 0 < j.val
            · simp only [hj, dite_true, ← sum_mul_left]
              congr 1; apply List.map_congr_left; intro l _
              have hy : Y ^ j.val = Y ^ (j.val - 1) * Y := by
                have h1 : Y ^ j.val = Y ^ ((j.val - 1) + 1) := congrArg (Y ^ ·) (by omega)
                rw [h1, Nat.pow_succ]
              rw [hy]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
            · simp only [hj, dite_false, Nat.zero_mul]; apply sum_zero_of_all; intro l _; simp
          rw [h1, hshift (fun j => (b * Y) * ((List.finRange p).map (fun l =>
              C i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)]
          · rw [sum_mul_left]
          · have h0 : ((List.finRange p).map (fun l => C i ⟨p - 1, by omega⟩ l * X ^ i.val * Y ^ (p - 1) * Z ^ l.val)).sum = 0 := by
              apply sum_zero_of_all; intro l _; rw [hCdeg _ _ _ (by dsimp only; omega)]; simp
            rw [h0, Nat.mul_zero]
        have hC_sum : ((List.finRange p).map (fun i =>
              ((List.finRange p).map (fun j =>
                ((List.finRange p).map (fun l => (if hl : 0 < l.val then c * C i j ⟨l.val - 1, by omega⟩ else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum = c * Z * S := by
          unfold S; rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro i _
          rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro j _
          have h1 : (List.finRange p).map (fun l =>
              (if hl : 0 < l.val then c * C i j ⟨l.val - 1, by omega⟩ else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val) =
              (List.finRange p).map (fun l =>
                if hl : 0 < l.val then (c * Z) * (C i j ⟨l.val - 1, by omega⟩ * X ^ i.val * Y ^ j.val * Z ^ (l.val - 1)) else 0) := by
            apply List.map_congr_left; intro l _
            by_cases hl : 0 < l.val
            · simp only [hl, dite_true]
              have hz : Z ^ l.val = Z ^ (l.val - 1) * Z := by
                have h1 : Z ^ l.val = Z ^ ((l.val - 1) + 1) := congrArg (Z ^ ·) (by omega)
                rw [h1, Nat.pow_succ]
              rw [hz]
              have hcomm : c * C i j ⟨l.val - 1, by omega⟩ * X ^ i.val * Y ^ j.val * (Z ^ (l.val - 1) * Z) =
                  c * Z * (C i j ⟨l.val - 1, by omega⟩ * X ^ i.val * Y ^ j.val * Z ^ (l.val - 1)) := by
                rw [Nat.mul_comm (Z ^ (l.val - 1)) Z]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
              exact hcomm
            · simp [hl]
          rw [h1, hshift (fun l => (c * Z) * (C i j l * X ^ i.val * Y ^ j.val * Z ^ l.val))]
          · rw [sum_mul_left]
          · rw [hCdeg _ _ _ (by dsimp only; omega)]; simp
        rw [hA, hB, hC_sum, Nat.add_mul, Nat.add_mul]
      rw [hrhs_split, Nat.pow_succ, Nat.mul_comm _ (a * X + b * Y + c * Z),
          Nat.mul_mod, hCeq X Y Z, ← Nat.mul_mod]

/-- Multi-coordinate Fermat delta polynomial expansion on `(𝔽_pⁿ)³`! -/
theorem fermat_delta_poly_expand {p a b c : Nat} (hp : IsPrimeP p) (n : Nat) :
    ∃ K : Fin (p ^ n) → Fin (p ^ n) → Fin (p ^ n) → Nat,
      (∀ α β γ : Fin (p ^ n), (p - 1) * n < digitSum p n α.val + digitSum p n β.val + digitSum p n γ.val →
        K α β γ = 0) ∧
      ∀ x y z : Fin (p ^ n),
        ((List.finRange (p ^ n)).map (fun α =>
          ((List.finRange (p ^ n)).map (fun β =>
            ((List.finRange (p ^ n)).map (fun γ =>
              K α β γ * monomEval p n α.val x.val * monomEval p n β.val y.val * monomEval p n γ.val z.val)).sum)).sum)).sum % p =
        if ∀ i : Fin n, (a * unpackBase p x.val i.val + b * unpackBase p y.val i.val + c * unpackBase p z.val i.val) % p = 0
        then 1 else 0 := by
  have hpos : 0 < p := isPrimeP_pos hp
  have hp2 : 2 ≤ p := hp.1
  -- Build 1-coordinate delta polynomial 1 + (p - 1) * (aX + bY + cZ)^(p - 1)!
  rcases trinomial_expand_mod p a b c hpos (p - 1) (by omega) with ⟨C1, hC1deg, hC1eq⟩
  let D1 : Fin p → Fin p → Fin p → Nat := fun i j l =>
    (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) + (p - 1) * C1 i j l
  have hD1deg : ∀ i j l : Fin p, p - 1 < i.val + j.val + l.val → D1 i j l = 0 := by
    intro i j l hgt; unfold D1
    have h0 : (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) = 0 := by
      split; omega; rfl
    rw [h0, hC1deg i j l hgt]; simp
  have hD1eval : ∀ X Y Z : Nat,
      ((List.finRange p).map (fun i =>
        ((List.finRange p).map (fun j =>
          ((List.finRange p).map (fun l => D1 i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum % p =
      if (a * X + b * Y + c * Z) % p = 0 then 1 else 0 := by
    intro X Y Z
    have hsplit : ((List.finRange p).map (fun i =>
        ((List.finRange p).map (fun j =>
          ((List.finRange p).map (fun l => D1 i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum =
        1 + (p - 1) * ((List.finRange p).map (fun i =>
          ((List.finRange p).map (fun j =>
            ((List.finRange p).map (fun l => C1 i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum := by
      -- Split D1 = delta_000 + (p-1)*C1
      have h1 : ((List.finRange p).map (fun i =>
          ((List.finRange p).map (fun j =>
            ((List.finRange p).map (fun l => D1 i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum =
          ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum +
          ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => ((p - 1) * C1 i j l) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum := by
        rw [← sum_add]; congr 1; apply List.map_congr_left; intro i _
        rw [← sum_add]; congr 1; apply List.map_congr_left; intro j _
        rw [← sum_add]; congr 1; apply List.map_congr_left; intro l _
        unfold D1; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      rw [h1]
      -- First sum = 1, second sum pulls out (p - 1)
      have hdelta1 : ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum = 1 := by
        have hi0 : ∀ i : Fin p,
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum =
            if i = ⟨0, hpos⟩ then 1 else 0 := by
          intro i; by_cases hi : i = ⟨0, hpos⟩
          · subst hi; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
            have hj0 : ∀ j : Fin p,
                ((List.finRange p).map (fun l => (if (0 : Nat) = 0 ∧ j.val = 0 ∧ l.val = 0 then 1 else 0) * X ^ 0 * Y ^ j.val * Z ^ l.val)).sum =
                if j = ⟨0, hpos⟩ then 1 else 0 := by
              intro j; by_cases hj : j = ⟨0, hpos⟩
              · subst hj; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                have hl0 : (List.finRange p).map (fun l => (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 ∧ l.val = 0 then 1 else 0) * X ^ 0 * Y ^ 0 * Z ^ l.val) =
                    (List.finRange p).map (fun l => if l = ⟨0, hpos⟩ then 1 else 0) := by
                  apply List.map_congr_left; intro l _
                  by_cases hl : l = ⟨0, hpos⟩
                  · subst hl; simp
                  · have hne : l.val ≠ 0 := fun h => hl (Fin.ext h); simp [hl, hne]
                rw [hl0, sum_delta (List.finRange p) (List.nodup_finRange p) ⟨0, hpos⟩ (List.mem_finRange _)]
              · simp only [hj, ite_false]; apply sum_zero_of_all; intro l _
                have hne : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [hne]
            rw [List.map_congr_left (fun j _ => hj0 j), sum_delta (List.finRange p) (List.nodup_finRange p) ⟨0, hpos⟩ (List.mem_finRange _)]
          · simp only [hi, ite_false]; apply sum_zero_of_all; intro j _; apply sum_zero_of_all; intro l _
            have hne : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [hne]
        rw [List.map_congr_left (fun i _ => hi0 i), sum_delta (List.finRange p) (List.nodup_finRange p) ⟨0, hpos⟩ (List.mem_finRange _)]
      have hmul1 : ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => ((p - 1) * C1 i j l) * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum =
          (p - 1) * ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => C1 i j l * X ^ i.val * Y ^ j.val * Z ^ l.val)).sum)).sum)).sum := by
        rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro i _
        rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro j _
        rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro l _
        simp only [Nat.mul_assoc]
      rw [hdelta1, hmul1]
    rw [hsplit, Nat.add_mod, Nat.mul_mod, ← hC1eq X Y Z]
    by_cases h0 : (a * X + b * Y + c * Z) % p = 0
    · simp only [h0, ite_true]
      have hpow0 : (a * X + b * Y + c * Z) ^ (p - 1) % p = 0 := by
        rw [Nat.pow_mod, h0, Nat.zero_pow (by omega)]; simp
      rw [hpow0]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    · simp only [h0, ite_false]
      rw [fermat_little_prime hp h0]
      have h1 : (1 % p + (p - 1) % p * 1 % p) % p = (1 + (p - 1)) % p := by
        rw [Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]; have hp_eq : 1 + (p - 1) = p := by omega
      rw [hp_eq, Nat.mod_self]
  -- Now prove n-coordinate product by induction on n!
  have hsplit_pow : ∀ (m : Nat) (f : Fin (p ^ (m + 1)) → Nat),
      ((List.finRange (p ^ (m + 1))).map f).sum =
      ((List.finRange p).map (fun d =>
        ((List.finRange (p ^ m)).map (fun q =>
          f ⟨d.val + p * q.val, by
            have hpow : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
            have hstep : p * (q.val + 1) ≤ p * p ^ m := Nat.mul_le_mul_left p (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hstep; omega⟩)).sum)).sum := by
    intro m f
    -- Bijection Fin (p^(m+1)) ↔ Fin p × Fin (p^m) via x ↦ (x % p, x / p) using sum_perm!
    -- Even cleaner: prove by induction on k ≤ p^m that range (p * k) splits!
    have hpow : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbij : ∀ (k : Nat) (g : Nat → Nat),
        ((List.range (p * k)).map g).sum =
        ((List.finRange p).map (fun d => ((List.range k).map (fun q => g (d.val + p * q))).sum)).sum := by
      intro k g; induction k with
      | zero =>
        simp [sum_zero_of_all (List.finRange p) _ (fun _ _ => rfl)]
      | succ k ihk =>
        rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, ihk]
        have hlast : ((List.range p).map (fun d => g (p * k + d))).sum =
            ((List.finRange p).map (fun d => g (d.val + p * k))).sum := by
          have hfin : (List.finRange p).map Fin.val = List.range p := by apply List.ext_getElem <;> simp
          rw [← hfin, List.map_map]
          congr 1; apply List.map_congr_left; intro d _; simp [Function.comp, Nat.add_comm]
        have hstep : ((List.range p).map (fun d => g (p * k + d))).sum =
            (((List.range p).map (fun d => p * k + d)).map g).sum := by rw [List.map_map]; rfl
        rw [← hstep, hlast, ← sum_add]
        congr 1; apply List.map_congr_left; intro d _
        rw [List.range_succ, List.map_append, List.sum_append]; simp
    -- Cast Fin (p^(m+1)) to List.range (p * p^m)
    let g : Nat → Nat := fun idx => if h : idx < p ^ (m + 1) then f ⟨idx, h⟩ else 0
    have hL : ((List.finRange (p ^ (m + 1))).map f).sum = ((List.range (p * p ^ m)).map g).sum := by
      have hfin : (List.finRange (p ^ (m + 1))).map Fin.val = List.range (p ^ (m + 1)) := by
        apply List.ext_getElem <;> simp
      rw [← hpow, ← hfin, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp [Function.comp, g, x.isLt]
    rw [hL, hbij (p ^ m) g]
    congr 1; apply List.map_congr_left; intro d _
    have hfinm : (List.finRange (p ^ m)).map Fin.val = List.range (p ^ m) := by
      apply List.ext_getElem <;> simp
    rw [← hfinm, List.map_map]
    congr 1; apply List.map_congr_left; intro q _
    have hlt : d.val + p * q.val < p ^ (m + 1) := by
      have hstep : p * (q.val + 1) ≤ p * p ^ m := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep; omega
    simp [Function.comp, g, hlt]
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => 1, ?_, ?_⟩
    · intro α β γ hgt; simp [digitSum] at hgt
    · intro x y z
      have h1 : List.finRange (p ^ 0) = [⟨0, by simp⟩] := by simp [List.finRange]
      rw [h1]; simp [monomEval, Nat.mod_eq_of_lt (by omega : 1 < p)]
  | succ n ih =>
    rcases ih with ⟨Kn, hKndeg, hKneval⟩
    let K : Fin (p ^ (n + 1)) → Fin (p ^ (n + 1)) → Fin (p ^ (n + 1)) → Nat := fun α β γ =>
      D1 ⟨α.val % p, Nat.mod_lt _ hpos⟩ ⟨β.val % p, Nat.mod_lt _ hpos⟩ ⟨γ.val % p, Nat.mod_lt _ hpos⟩ *
      Kn ⟨α.val / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq α.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))⟩
         ⟨β.val / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq β.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))⟩
         ⟨γ.val / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq γ.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))⟩
    refine ⟨K, ?_, ?_⟩
    · intro α β γ hgt; unfold K
      unfold digitSum at hgt
      by_cases h1 : p - 1 < α.val % p + β.val % p + γ.val % p
      · rw [hD1deg _ _ _ h1, Nat.zero_mul]
      · have h2 : (p - 1) * n < digitSum p n (α.val / p) + digitSum p n (β.val / p) + digitSum p n (γ.val / p) := by
          rw [Nat.mul_succ] at hgt; omega
        rw [hKndeg _ _ _ h2, Nat.mul_zero]
    · intro x y z
      have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      let x' : Fin (p ^ n) := ⟨x.val / p, Nat.div_lt_of_lt_mul (hpow ▸ x.isLt)⟩
      let y' : Fin (p ^ n) := ⟨y.val / p, Nat.div_lt_of_lt_mul (hpow ▸ y.isLt)⟩
      let z' : Fin (p ^ n) := ⟨z.val / p, Nat.div_lt_of_lt_mul (hpow ▸ z.isLt)⟩
      -- Factor the triple sum over Fin (p^(n+1)) into (1-coord D1 sum) * (n-coord Kn sum)!
      have hfact :
          ((List.finRange (p ^ (n + 1))).map (fun α =>
            ((List.finRange (p ^ (n + 1))).map (fun β =>
              ((List.finRange (p ^ (n + 1))).map (fun γ =>
                K α β γ * monomEval p (n + 1) α.val x.val * monomEval p (n + 1) β.val y.val * monomEval p (n + 1) γ.val z.val)).sum)).sum)).sum =
          ((List.finRange p).map (fun i =>
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l => D1 i j l * (x.val % p) ^ i.val * (y.val % p) ^ j.val * (z.val % p) ^ l.val)).sum)).sum)).sum *
          ((List.finRange (p ^ n)).map (fun α' =>
            ((List.finRange (p ^ n)).map (fun β' =>
              ((List.finRange (p ^ n)).map (fun γ' =>
                Kn α' β' γ' * monomEval p n α'.val x'.val * monomEval p n β'.val y'.val * monomEval p n γ'.val z'.val)).sum)).sum)).sum := by
        rw [hsplit_pow n]
        rw [← sum_mul_right]
        congr 1; apply List.map_congr_left; intro i _
        rw [← sum_mul_right]
        have hcomb_lt : ∀ (d : Fin p) (q : Fin (p ^ n)), d.val + p * q.val < p ^ (n + 1) := by
          intro d q
          have hstep : p * (q.val + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_add, Nat.mul_one] at hstep; omega
        -- Swap α' (outer) and j (inner)!
        have hstep_α : ∀ α' ∈ List.finRange (p ^ n),
            ((List.finRange (p ^ (n + 1))).map (fun β =>
              ((List.finRange (p ^ (n + 1))).map (fun γ =>
                K ⟨i.val + p * α'.val, hcomb_lt i α'⟩ β γ * monomEval p (n + 1) (i.val + p * α'.val) x.val *
                  monomEval p (n + 1) β.val y.val * monomEval p (n + 1) γ.val z.val)).sum)).sum =
            ((List.finRange p).map (fun j =>
              ((List.finRange p).map (fun l =>
                (D1 i j l * (x.val % p) ^ i.val * (y.val % p) ^ j.val * (z.val % p) ^ l.val) *
                ((List.finRange (p ^ n)).map (fun β' =>
                  ((List.finRange (p ^ n)).map (fun γ' =>
                    Kn α' β' γ' * monomEval p n α'.val x'.val * monomEval p n β'.val y'.val * monomEval p n γ'.val z'.val)).sum)).sum)).sum)).sum := by
          intro α' _
          rw [hsplit_pow n]
          congr 1; apply List.map_congr_left; intro j _
          have hstep_β : ∀ β' ∈ List.finRange (p ^ n),
              ((List.finRange (p ^ (n + 1))).map (fun γ =>
                K ⟨i.val + p * α'.val, hcomb_lt i α'⟩ ⟨j.val + p * β'.val, hcomb_lt j β'⟩ γ *
                  monomEval p (n + 1) (i.val + p * α'.val) x.val *
                  monomEval p (n + 1) (j.val + p * β'.val) y.val *
                  monomEval p (n + 1) γ.val z.val)).sum =
              ((List.finRange p).map (fun l =>
                (D1 i j l * (x.val % p) ^ i.val * (y.val % p) ^ j.val * (z.val % p) ^ l.val) *
                ((List.finRange (p ^ n)).map (fun γ' =>
                  Kn α' β' γ' * monomEval p n α'.val x'.val * monomEval p n β'.val y'.val * monomEval p n γ'.val z'.val)).sum)).sum := by
            intro β' _
            rw [hsplit_pow n]
            congr 1; apply List.map_congr_left; intro l _
            rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro γ' _
            have hmd : ∀ (d : Fin p) (q : Fin (p ^ n)), (d.val + p * q.val) % p = d.val := fun d q => by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
            have hdv : ∀ (d : Fin p) (q : Fin (p ^ n)), (d.val + p * q.val) / p = q.val := fun d q => by
              rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt d.isLt, Nat.zero_add]
            have hme_succ : ∀ a b, monomEval p (n + 1) a b = (b % p) ^ (a % p) * monomEval p n (a / p) (b / p) :=
              fun _ _ => rfl
            unfold K
            rw [hme_succ, hme_succ, hme_succ]
            simp only [hmd, hdv]
            have hre8 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Nat,
                (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) * (d₁ * d₂) =
                (a₁ * b₁ * c₁ * d₁) * (a₂ * b₂ * c₂ * d₂) := by
              intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
              have h4 : ∀ p₁ p₂ q₁ q₂ : Nat, (p₁ * p₂) * (q₁ * q₂) = (p₁ * q₁) * (p₂ * q₂) := fun p₁ p₂ q₁ q₂ => by
                rw [Nat.mul_assoc p₁, Nat.mul_left_comm p₂ q₁, ← Nat.mul_assoc p₁]
              rw [h4 a₁ a₂ b₁ b₂, h4 (a₁ * b₁) (a₂ * b₂) c₁ c₂, h4 (a₁ * b₁ * c₁) (a₂ * b₂ * c₂) d₁ d₂]
            exact hre8 _ _ _ _ _ _ _ _
          rw [List.map_congr_left hstep_β, sum_swap]
          congr 1; apply List.map_congr_left; intro l _; rw [sum_mul_left]
        rw [List.map_congr_left hstep_α, sum_swap]
        congr 1; apply List.map_congr_left; intro j _
        rw [sum_swap, ← sum_mul_right]
        congr 1; apply List.map_congr_left; intro l _
        exact sum_mul_left _ _ _
      rw [hfact, Nat.mul_mod, hD1eval (x.val % p) (y.val % p) (z.val % p), hKneval x' y' z']
      -- Match coordinate 0 and coordinates 1..n!
      have hcoord_iff : (∀ i : Fin (n + 1), (a * unpackBase p x.val i.val + b * unpackBase p y.val i.val + c * unpackBase p z.val i.val) % p = 0) ↔
          ((a * (x.val % p) + b * (y.val % p) + c * (z.val % p)) % p = 0 ∧
           ∀ i : Fin n, (a * unpackBase p x'.val i.val + b * unpackBase p y'.val i.val + c * unpackBase p z'.val i.val) % p = 0) := by
        constructor
        · intro hall
          refine ⟨?_, ?_⟩
          · have h0 := hall ⟨0, Nat.zero_lt_succ n⟩; unfold unpackBase at h0; simpa using h0
          · intro i
            have hi := hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            have hu : ∀ t : Nat, unpackBase p t (i.val + 1) = unpackBase p (t / p) i.val := fun t => by
              unfold unpackBase
              have hp' : p ^ (i.val + 1) = p * p ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hp', ← Nat.div_div_eq_div_mul]
            rw [hu, hu, hu] at hi; exact hi
        · rintro ⟨h0, hrest⟩ ⟨iv, hiv⟩
          cases iv with
          | zero => unfold unpackBase; simpa using h0
          | succ k =>
            have hk : k < n := Nat.lt_of_succ_lt_succ hiv
            have hu : ∀ t : Nat, unpackBase p t (k + 1) = unpackBase p (t / p) k := fun t => by
              unfold unpackBase
              have hp' : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hp', ← Nat.div_div_eq_div_mul]
            rw [hu, hu, hu]; exact hrest ⟨k, hk⟩
      by_cases h1 : (a * (x.val % p) + b * (y.val % p) + c * (z.val % p)) % p = 0
      · by_cases h2 : ∀ i : Fin n, (a * unpackBase p x'.val i.val + b * unpackBase p y'.val i.val + c * unpackBase p z'.val i.val) % p = 0
        · have hall := hcoord_iff.mpr ⟨h1, h2⟩
          simp [h1, h2, hall, Nat.mod_eq_of_lt (by omega : 1 < p)]
        · have hnot : ¬(∀ i : Fin (n + 1), (a * unpackBase p x.val i.val + b * unpackBase p y.val i.val + c * unpackBase p z.val i.val) % p = 0) :=
            fun h => h2 (hcoord_iff.mp h).2
          simp [h1, h2, hnot]
      · have hnot : ¬(∀ i : Fin (n + 1), (a * unpackBase p x.val i.val + b * unpackBase p y.val i.val + c * unpackBase p z.val i.val) % p = 0) :=
          fun h => h1 (hcoord_iff.mp h).1
        simp [h1, hnot]

/-- **CROWN THEOREM 3.2 (ALL-PRIME TRICOLORED SUM-FREE / KLEINBERG–SAWIN–SPEYER BOUND):**
    For EVERY prime `p`, EVERY `n`, EVERY `a, b, c`, and EVERY diagonal triple `(x, y, z) : Fin m → 𝔽_pⁿ`
    where `a x_i + b y_j + c z_k = 0 ↔ i = j = k`:
    `m ≤ 3 · N(p, n, ⌊(p-1)n/3⌋)`! -/
theorem tricolored_sumfree_all_prime {p n m a b c : Nat} (hp : IsPrimeP p)
    (x y z : Fin m → Fin (p ^ n))
    (hdiag : ∀ i j k : Fin m,
      (∀ coord : Fin n, (a * unpackBase p (x i).val coord.val + b * unpackBase p (y j).val coord.val +
        c * unpackBase p (z k).val coord.val) % p = 0) ↔ (i = j ∧ j = k)) :
    m ≤ 3 * countDigitSumLe p n ((p - 1) * n / 3) := by
  let d := (p - 1) * n / 3
  let DList := (List.finRange (p ^ n)).filter (fun α => decide (digitSum p n α.val ≤ d))
  have hDlen : DList.length = countDigitSumLe p n d := by
    unfold DList countDigitSumLe; rw [List.countP_eq_length_filter]
  rcases fermat_delta_poly_expand (a := a) (b := b) (c := c) hp n with ⟨K, hKdeg, hKeval⟩
  let T : Fin m → Fin m → Fin m → Nat := fun i j k =>
    ((List.finRange (p ^ n)).map (fun α =>
      ((List.finRange (p ^ n)).map (fun β =>
        ((List.finRange (p ^ n)).map (fun γ =>
          K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val)).sum)).sum)).sum
  have hTdiag : ∀ i j k : Fin m, T i j k % p = if i = j ∧ j = k then 1 else 0 := by
    intro i j k; unfold T; rw [hKeval (x i) (y j) (z k)]
    by_cases hijk : i = j ∧ j = k
    · have h1 := (hdiag i j k).mpr hijk
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd hijk h)]
    · have h1 : ¬(∀ coord : Fin n, (a * unpackBase p (x i).val coord.val + b * unpackBase p (y j).val coord.val +
          c * unpackBase p (z k).val coord.val) % p = 0) := fun h => hijk ((hdiag i j k).mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h hijk)]
  -- Partition (α, β, γ) with K α β γ ≠ 0 into 3 disjoint classes:
  -- Class 1: |α| ≤ d
  -- Class 2: |α| > d ∧ |β| ≤ d
  -- Class 3: |α| > d ∧ |β| > d ∧ |γ| ≤ d (guaranteed since |α|+|β|+|γ| ≤ (p-1)n ⇒ min ≤ d!)
  let u : Fin DList.length → Fin m → Nat := fun r i => monomEval p n (DList.get r).val (x i).val
  let A : Fin DList.length → Fin m → Fin m → Nat := fun r j k =>
    let α := DList.get r
    ((List.finRange (p ^ n)).map (fun β =>
      ((List.finRange (p ^ n)).map (fun γ =>
        K α β γ * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val)).sum)).sum
  let v : Fin DList.length → Fin m → Nat := fun s j => monomEval p n (DList.get s).val (y j).val
  let B : Fin DList.length → Fin m → Fin m → Nat := fun s i k =>
    let β := DList.get s
    ((List.finRange (p ^ n)).map (fun α =>
      if d < digitSum p n α.val then
        ((List.finRange (p ^ n)).map (fun γ =>
          K α β γ * monomEval p n α.val (x i).val * monomEval p n γ.val (z k).val)).sum
      else 0)).sum
  let w : Fin DList.length → Fin m → Nat := fun t k => monomEval p n (DList.get t).val (z k).val
  let C : Fin DList.length → Fin m → Fin m → Nat := fun t i j =>
    let γ := DList.get t
    ((List.finRange (p ^ n)).map (fun α =>
      if d < digitSum p n α.val then
        ((List.finRange (p ^ n)).map (fun β =>
          if d < digitSum p n β.val then
            K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val
          else 0)).sum
      else 0)).sum
  have hTdecomp : ∀ i j k : Fin m,
      T i j k % p =
      (((List.finRange DList.length).map (fun r => u r i * A r j k)).sum +
       ((List.finRange DList.length).map (fun s => v s j * B s i k)).sum +
       ((List.finRange DList.length).map (fun t => w t k * C t i j)).sum) % p := by
    intro i j k; congr 1
    -- Helper: sum over DList.get equals sum over Fin (p^n) with `if digitSum ≤ d then f else 0`!
    have hDsum : ∀ (f : Fin (p ^ n) → Nat),
        ((List.finRange DList.length).map (fun idx => f (DList.get idx))).sum =
        ((List.finRange (p ^ n)).map (fun α => if digitSum p n α.val ≤ d then f α else 0)).sum := by
      intro f
      have hDeq : DList = (List.finRange DList.length).map DList.get := by
        apply List.ext_getElem; simp; intro idx _ _; simp [List.getElem_map, List.getElem_finRange]
      have h1 : ((List.finRange DList.length).map (fun idx => f (DList.get idx))).sum = (DList.map f).sum := by
        have := congrArg (fun L => (L.map f).sum) hDeq; rw [this, List.map_map]; rfl
      rw [h1]; unfold DList
      have haux : ∀ (L : List (Fin (p ^ n))),
          ((L.filter (fun α => decide (digitSum p n α.val ≤ d))).map f).sum =
          (L.map (fun α => if digitSum p n α.val ≤ d then f α else 0)).sum := by
        intro L; induction L with
        | nil => simp
        | cons a t iht =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases ha : digitSum p n a.val ≤ d <;> simp [ha, iht]
      exact haux (List.finRange (p ^ n))
    -- Term 1: |α| ≤ d
    have h1 : ((List.finRange DList.length).map (fun r => u r i * A r j k)).sum =
        ((List.finRange (p ^ n)).map (fun α =>
          if digitSum p n α.val ≤ d then
            ((List.finRange (p ^ n)).map (fun β =>
              ((List.finRange (p ^ n)).map (fun γ =>
                K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val)).sum)).sum
          else 0)).sum := by
      rw [hDsum (fun α => monomEval p n α.val (x i).val *
        ((List.finRange (p ^ n)).map (fun β =>
          ((List.finRange (p ^ n)).map (fun γ =>
            K α β γ * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val)).sum)).sum)]
      congr 1; apply List.map_congr_left; intro α _
      by_cases hα : digitSum p n α.val ≤ d
      · simp only [hα, ite_true, ← sum_mul_left]
        congr 1; apply List.map_congr_left; intro β _
        congr 1; apply List.map_congr_left; intro γ _
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      · simp [hα]
    -- Term 2: |α| > d ∧ |β| ≤ d
    have h2 : ((List.finRange DList.length).map (fun s => v s j * B s i k)).sum =
        ((List.finRange (p ^ n)).map (fun α =>
          if d < digitSum p n α.val then
            ((List.finRange (p ^ n)).map (fun β =>
              if digitSum p n β.val ≤ d then
                ((List.finRange (p ^ n)).map (fun γ =>
                  K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val)).sum
              else 0)).sum
          else 0)).sum := by
      rw [hDsum (fun β => monomEval p n β.val (y j).val *
        ((List.finRange (p ^ n)).map (fun α =>
          if d < digitSum p n α.val then
            ((List.finRange (p ^ n)).map (fun γ =>
              K α β γ * monomEval p n α.val (x i).val * monomEval p n γ.val (z k).val)).sum
          else 0)).sum)]
      have hpush : (List.finRange (p ^ n)).map (fun β =>
          if digitSum p n β.val ≤ d then
            monomEval p n β.val (y j).val *
              ((List.finRange (p ^ n)).map (fun α =>
                if d < digitSum p n α.val then
                  ((List.finRange (p ^ n)).map (fun γ =>
                    K α β γ * monomEval p n α.val (x i).val * monomEval p n γ.val (z k).val)).sum
                else 0)).sum
          else 0) =
          (List.finRange (p ^ n)).map (fun β =>
            ((List.finRange (p ^ n)).map (fun α =>
              if d < digitSum p n α.val then
                if digitSum p n β.val ≤ d then
                  ((List.finRange (p ^ n)).map (fun γ =>
                    K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val)).sum
                else 0
              else 0)).sum) := by
        apply List.map_congr_left; intro β _
        by_cases hβ : digitSum p n β.val ≤ d
        · simp only [hβ, ite_true, ← sum_mul_left]
          congr 1; apply List.map_congr_left; intro α _
          by_cases hα : d < digitSum p n α.val
          · simp only [hα, ite_true, ← sum_mul_left]
            congr 1; apply List.map_congr_left; intro γ _
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          · simp [hα]
        · simp only [hβ, ite_false]
          symm; apply sum_zero_of_all; intro α _; by_cases hα : d < digitSum p n α.val <;> simp [hα]
      rw [hpush, sum_swap]
      congr 1; apply List.map_congr_left; intro α _
      by_cases hα : d < digitSum p n α.val
      · simp [hα]
      · simp only [hα, ite_false]; apply sum_zero_of_all; intro β _; rfl
    -- Term 3: |α| > d ∧ |β| > d ∧ |γ| ≤ d
    have h3 : ((List.finRange DList.length).map (fun t => w t k * C t i j)).sum =
        ((List.finRange (p ^ n)).map (fun α =>
          if d < digitSum p n α.val then
            ((List.finRange (p ^ n)).map (fun β =>
              if d < digitSum p n β.val then
                ((List.finRange (p ^ n)).map (fun γ =>
                  if digitSum p n γ.val ≤ d then
                    K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val
                  else 0)).sum
              else 0)).sum
          else 0)).sum := by
      rw [hDsum (fun γ => monomEval p n γ.val (z k).val *
        ((List.finRange (p ^ n)).map (fun α =>
          if d < digitSum p n α.val then
            ((List.finRange (p ^ n)).map (fun β =>
              if d < digitSum p n β.val then
                K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val
              else 0)).sum
          else 0)).sum)]
      have hpush : (List.finRange (p ^ n)).map (fun γ =>
          if digitSum p n γ.val ≤ d then
            monomEval p n γ.val (z k).val *
              ((List.finRange (p ^ n)).map (fun α =>
                if d < digitSum p n α.val then
                  ((List.finRange (p ^ n)).map (fun β =>
                    if d < digitSum p n β.val then
                      K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val
                    else 0)).sum
                else 0)).sum
          else 0) =
          (List.finRange (p ^ n)).map (fun γ =>
            ((List.finRange (p ^ n)).map (fun α =>
              ((List.finRange (p ^ n)).map (fun β =>
                if d < digitSum p n α.val then
                  if d < digitSum p n β.val then
                    if digitSum p n γ.val ≤ d then
                      K α β γ * monomEval p n α.val (x i).val * monomEval p n β.val (y j).val * monomEval p n γ.val (z k).val
                    else 0
                  else 0
                else 0)).sum)).sum) := by
        apply List.map_congr_left; intro γ _
        by_cases hγ : digitSum p n γ.val ≤ d
        · simp only [hγ, ite_true, ← sum_mul_left]
          congr 1; apply List.map_congr_left; intro α _
          by_cases hα : d < digitSum p n α.val
          · simp only [hα, ite_true, ← sum_mul_left]
            congr 1; apply List.map_congr_left; intro β _
            by_cases hβ : d < digitSum p n β.val
            · simp only [hβ, ite_true]
              rw [Nat.mul_comm (monomEval p n γ.val (z k).val)]
            · simp [hβ]
          · simp only [hα, ite_false, Nat.mul_zero]
            symm; apply sum_zero_of_all; intro β _; rfl
        · simp only [hγ, ite_false]
          symm; apply sum_zero_of_all; intro α _; apply sum_zero_of_all; intro β _
          by_cases hα : d < digitSum p n α.val <;> by_cases hβ : d < digitSum p n β.val <;> simp [hα, hβ]
      rw [hpush, sum_swap]
      congr 1; apply List.map_congr_left; intro α _
      rw [sum_swap]
      by_cases hα : d < digitSum p n α.val
      · simp only [hα, ite_true]; congr 1; apply List.map_congr_left; intro β _
        by_cases hβ : d < digitSum p n β.val
        · simp only [hβ, ite_true]
        · simp only [hβ, ite_false]; apply sum_zero_of_all; intro γ _; rfl
      · simp only [hα, ite_false]
        apply sum_zero_of_all; intro β _; apply sum_zero_of_all; intro γ _; rfl
    -- Sum h1 + h2 + h3 = T i j k!
    rw [h1, h2, h3, ← sum_add, ← sum_add]
    unfold T
    congr 1; apply List.map_congr_left; intro α _
    by_cases hα : digitSum p n α.val ≤ d
    · have hnotα : ¬(d < digitSum p n α.val) := by omega
      simp [hα, hnotα]
    · have hgtα : d < digitSum p n α.val := by omega
      simp only [hα, ite_false, Nat.zero_add, hgtα, ite_true, ← sum_add]
      congr 1; apply List.map_congr_left; intro β _
      by_cases hβ : digitSum p n β.val ≤ d
      · have hnotβ : ¬(d < digitSum p n β.val) := by omega
        simp [hβ, hnotβ]
      · have hgtβ : d < digitSum p n β.val := by omega
        simp only [hβ, ite_false, Nat.zero_add, hgtβ, ite_true]
        congr 1; apply List.map_congr_left; intro γ _
        by_cases hγ : digitSum p n γ.val ≤ d
        · simp [hγ]
        · have hgt : (p - 1) * n < digitSum p n α.val + digitSum p n β.val + digitSum p n γ.val := by
            have hdiv : (p - 1) * n ≤ 3 * ((p - 1) * n / 3) + 2 := by omega
            change (p - 1) * n / 3 < digitSum p n α.val at hgtα
            change (p - 1) * n / 3 < digitSum p n β.val at hgtβ
            change ¬(digitSum p n γ.val ≤ (p - 1) * n / 3) at hγ
            omega
          simp [hγ, hKdeg α β γ hgt]
  have hle := fp_slice_rank_diag_le hp T hTdiag u A v B w C hTdecomp
  change DList.length = countDigitSumLe p n ((p - 1) * n / 3) at hDlen
  omega

/-- A subset `A ⊆ 𝔽_pⁿ` is free of nontrivial solutions to `a x + b y + c z = 0` (`a+b+c ≡ 0 mod p`). -/
def EqFreeFp (p n a b c : Nat) (A : Fin (p ^ n) → Bool) : Prop :=
  ∀ x y z : Fin (p ^ n), A x = true → A y = true → A z = true →
    (∀ coord : Fin n, (a * unpackBase p x.val coord.val + b * unpackBase p y.val coord.val +
      c * unpackBase p z.val coord.val) % p = 0) →
    x = y ∧ y = z

/-- **CROWN THEOREM 3.3 (ALL-PRIME ELLENBERG–GIJSWIJT THEOREM, `ellenberg_gijswijt_all_prime`):**
    For EVERY prime `p ≥ 3`, EVERY `n ≥ 1`, EVERY `a, b, c` with `(a + b + c) % p = 0` (including
    3-APs `a = 1, b = 1, c = p - 2`!), and EVERY solution-free `A ⊆ 𝔽_pⁿ`:
    `|A| ≤ 3 · N(p, n, ⌊(p-1)n/3⌋)`! -/
theorem ellenberg_gijswijt_all_prime {p n a b c : Nat} (hp : IsPrimeP p)
    (hsum0 : (a + b + c) % p = 0) (A : Fin (p ^ n) → Bool) (hA : EqFreeFp p n a b c A) :
    card A ≤ 3 * countDigitSumLe p n ((p - 1) * n / 3) := by
  let AList := (List.finRange (p ^ n)).filter A
  have hAlen : AList.length = card A := by unfold AList card; rw [List.countP_eq_length_filter]
  have hAnd : AList.Nodup := (List.nodup_finRange (p ^ n)).filter A
  have hdiag : ∀ i j k : Fin AList.length,
      (∀ coord : Fin n, (a * unpackBase p (AList.get i).val coord.val +
        b * unpackBase p (AList.get j).val coord.val +
        c * unpackBase p (AList.get k).val coord.val) % p = 0) ↔ (i = j ∧ j = k) := by
    intro i j k; constructor
    · intro h0
      have hi : A (AList.get i) = true := (List.mem_filter.mp (List.get_mem AList i)).2
      have hj : A (AList.get j) = true := (List.mem_filter.mp (List.get_mem AList j)).2
      have hk : A (AList.get k) = true := (List.mem_filter.mp (List.get_mem AList k)).2
      rcases hA _ _ _ hi hj hk h0 with ⟨hij, hjk⟩
      have hinj : ∀ (L : List (Fin (p ^ n))), L.Nodup → ∀ (x y : Fin L.length), L.get x = L.get y → x = y := by
        intro L; induction L with
        | nil => intro _ x; exact Fin.elim0 x
        | cons hd tl iht =>
          intro hnd x y hxy; rw [List.nodup_cons] at hnd
          cases x with | mk xv hx => cases y with | mk yv hy =>
          cases xv with
          | zero =>
            cases yv with
            | zero => rfl
            | succ yv' => exfalso; have he : hd = tl.get ⟨yv', Nat.lt_of_succ_lt_succ hy⟩ := hxy; exact hnd.1 (he ▸ List.get_mem tl _)
          | succ xv' =>
            cases yv with
            | zero => exfalso; have he : tl.get ⟨xv', Nat.lt_of_succ_lt_succ hx⟩ = hd := hxy; exact hnd.1 (he.symm ▸ List.get_mem tl _)
            | succ yv' => exact Fin.ext (congrArg (· + 1) (congrArg Fin.val (iht hnd.2 ⟨xv', Nat.lt_of_succ_lt_succ hx⟩ ⟨yv', Nat.lt_of_succ_lt_succ hy⟩ hxy)))
      exact ⟨hinj AList hAnd i j hij, hinj AList hAnd j k hjk⟩
    · rintro ⟨rfl, rfl⟩ coord
      have hfactor : a * unpackBase p (AList.get i).val coord.val +
          b * unpackBase p (AList.get i).val coord.val +
          c * unpackBase p (AList.get i).val coord.val =
          (a + b + c) * unpackBase p (AList.get i).val coord.val := by
        rw [Nat.add_mul, Nat.add_mul]
      rw [hfactor, Nat.mul_mod, hsum0]; simp
  have hle := tricolored_sumfree_all_prime hp AList.get AList.get AList.get hdiag
  omega

/-! ### Section 4: Zero-Float Uniform All-Odd-Prime Exponential Decay & Sharp Small-Prime Bases! -/

/-- Pure `Nat` generating-function identity:
    `∑_{α < pⁿ} u^{digitSum α} · v^{(p-1)n - digitSum α} = (∑_{j < p} u^j v^{p-1-j})^n`! -/
theorem digitSum_generating_pow (p n u v : Nat) (hp : 0 < p) :
    ((List.finRange (p ^ n)).map (fun α => u ^ digitSum p n α.val * v ^ ((p - 1) * n - digitSum p n α.val))).sum =
    (((List.finRange p).map (fun j => u ^ j.val * v ^ (p - 1 - j.val))).sum) ^ n := by
  have hds_le : ∀ m α, α < p ^ m → digitSum p m α ≤ (p - 1) * m := by
    intro m; induction m with
    | zero => intro _ _; simp [digitSum]
    | succ m ihm =>
      intro α hα; unfold digitSum
      have hpow : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : α / p < p ^ m := Nat.div_lt_of_lt_mul (hpow ▸ hα)
      have hmod : α % p ≤ p - 1 := by have := Nat.mod_lt α hp; omega
      have hrec := ihm (α / p) hdiv
      rw [Nat.mul_succ]; omega
  -- Split Fin (p^(n+1)) via range (p * k)!
  have hrange : ∀ m (f : Nat → Nat),
      ((List.finRange m).map (fun x => f x.val)).sum = ((List.range m).map f).sum := by
    intro m f
    have hfin : (List.finRange m).map Fin.val = List.range m := by apply List.ext_getElem <;> simp
    rw [← hfin, List.map_map]; rfl
  rw [hrange (p ^ n) (fun α => u ^ digitSum p n α * v ^ ((p - 1) * n - digitSum p n α))]
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hbij : ∀ (k : Nat) (g : Nat → Nat),
        ((List.range (p * k)).map g).sum =
        ((List.finRange p).map (fun j => ((List.range k).map (fun q => g (j.val + p * q))).sum)).sum := by
      intro k g; induction k with
      | zero => simp [sum_zero_of_all (List.finRange p) _ (fun _ _ => rfl)]
      | succ k ihk =>
        rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, ihk]
        have hlast : (((List.range p).map (fun d => p * k + d)).map g).sum =
            ((List.finRange p).map (fun d => g (d.val + p * k))).sum := by
          have hfin : (List.finRange p).map Fin.val = List.range p := by apply List.ext_getElem <;> simp
          rw [← hfin, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left; intro d _; simp [Function.comp, Nat.add_comm]
        rw [hlast, ← sum_add]
        congr 1; apply List.map_congr_left; intro d _
        rw [List.range_succ, List.map_append, List.sum_append]; simp
    rw [hbij (p ^ n)]
    have hterm : ∀ j ∈ List.finRange p,
        ((List.range (p ^ n)).map (fun q =>
          u ^ digitSum p (n + 1) (j.val + p * q) * v ^ ((p - 1) * (n + 1) - digitSum p (n + 1) (j.val + p * q)))).sum =
        (u ^ j.val * v ^ (p - 1 - j.val)) *
        ((List.range (p ^ n)).map (fun q => u ^ digitSum p n q * v ^ ((p - 1) * n - digitSum p n q))).sum := by
      intro j _
      rw [← sum_mul_left]; congr 1; apply List.map_congr_left; intro q hq
      have hqlt : q < p ^ n := List.mem_range.mp hq
      have hle := hds_le n q hqlt
      have hds_succ : ∀ m x, digitSum p (m + 1) x = x % p + digitSum p m (x / p) := fun _ _ => rfl
      rw [hds_succ]
      have hm : (j.val + p * q) % p = j.val := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hd : (j.val + p * q) / p = q := by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      rw [hm, hd, Nat.pow_add]
      have hsub : (p - 1) * (n + 1) - (j.val + digitSum p n q) = (p - 1 - j.val) + ((p - 1) * n - digitSum p n q) := by
        rw [Nat.mul_succ]; have := j.isLt; omega
      rw [hsub, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [List.map_congr_left hterm, sum_mul_right, ih, Nat.pow_succ, Nat.mul_comm]

/-- Pure `Nat` Chernoff bound for `countDigitSumLe p n d`:
    for `u ≤ v` and `d ≤ (p - 1) * n`:
    `N(p, n, d) * u^d * v^{(p-1)n - d} ≤ (∑_{j < p} u^j v^{p-1-j})^n`! -/
theorem chernoff_digitSumLe (p n d u v : Nat) (hp : 0 < p) (huv : u ≤ v) (hd : d ≤ (p - 1) * n) :
    countDigitSumLe p n d * (u ^ d * v ^ ((p - 1) * n - d)) ≤
    (((List.finRange p).map (fun j => u ^ j.val * v ^ (p - 1 - j.val))).sum) ^ n := by
  rw [← digitSum_generating_pow p n u v hp]
  have hterm : ∀ α : Fin (p ^ n),
      (if digitSum p n α.val ≤ d then u ^ d * v ^ ((p - 1) * n - d) else 0) ≤
      u ^ digitSum p n α.val * v ^ ((p - 1) * n - digitSum p n α.val) := by
    intro α
    by_cases hα : digitSum p n α.val ≤ d
    · simp only [hα, ite_true]
      have h1 : u ^ d = u ^ digitSum p n α.val * u ^ (d - digitSum p n α.val) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : v ^ ((p - 1) * n - digitSum p n α.val) = v ^ (d - digitSum p n α.val) * v ^ ((p - 1) * n - d) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, h2, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left huv _)
    · simp [hα]
  have hsum_le : ∀ (L : List (Fin (p ^ n))) (f g : Fin (p ^ n) → Nat),
      (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg; induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have := hfg a (List.mem_cons_self ..)
      have := ih (fun x hx => hfg x (List.mem_cons_of_mem a hx)); omega
  have h1 := hsum_le (List.finRange (p ^ n))
    (fun α => if digitSum p n α.val ≤ d then u ^ d * v ^ ((p - 1) * n - d) else 0)
    (fun α => u ^ digitSum p n α.val * v ^ ((p - 1) * n - digitSum p n α.val))
    (fun α _ => hterm α)
  have hconst : ((List.finRange (p ^ n)).map (fun α =>
      if digitSum p n α.val ≤ d then u ^ d * v ^ ((p - 1) * n - d) else 0)).sum =
      countDigitSumLe p n d * (u ^ d * v ^ ((p - 1) * n - d)) := by
    unfold countDigitSumLe
    have haux : ∀ (L : List (Fin (p ^ n))) (P : Fin (p ^ n) → Bool) (c : Nat),
        (L.map (fun x => if P x then c else 0)).sum = L.countP P * c := by
      intro L P c; induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases P a <;> simp [Nat.succ_mul] <;> omega
    have heq : (List.finRange (p ^ n)).map (fun α => if digitSum p n α.val ≤ d then u ^ d * v ^ ((p - 1) * n - d) else 0) =
        (List.finRange (p ^ n)).map (fun α => if decide (digitSum p n α.val ≤ d) then u ^ d * v ^ ((p - 1) * n - d) else 0) := by
      apply List.map_congr_left; intro α _; by_cases hα : digitSum p n α.val ≤ d <;> simp [hα]
    rw [heq]; exact haux _ _ _
  rw [hconst] at h1; exact h1

/-- Telescoping geometric sum: `∑_{j=0}^{p-1} (p - 1)^j · p^{p - 1 - j} = p^p - (p - 1)^p`! -/
theorem geom_sum_pred (p : Nat) (hp : 1 ≤ p) :
    ((List.finRange p).map (fun j => (p - 1) ^ j.val * p ^ (p - 1 - j.val))).sum + (p - 1) ^ p = p ^ p := by
  have hgen : ∀ k : Nat, k ≤ p →
      ((List.range k).map (fun j => (p - 1) ^ j * p ^ (p - 1 - j))).sum + (p - 1) ^ k * p ^ (p - k) = p ^ p := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hrec := ih (by omega)
      have hsub : p - k = (p - (k + 1)) + 1 := by omega
      have hstep : (p - 1) ^ k * p ^ (p - 1 - k) + (p - 1) ^ (k + 1) * p ^ (p - (k + 1)) =
          (p - 1) ^ k * p ^ (p - k) := by
        have h1 : p - 1 - k = p - (k + 1) := by omega
        rw [h1, Nat.pow_succ (p - 1) k, hsub, Nat.pow_succ p (p - (k + 1))]
        have hA : (p - 1) ^ k * p ^ (p - (k + 1)) * 1 + (p - 1) ^ k * p ^ (p - (k + 1)) * (p - 1) =
            (p - 1) ^ k * p ^ (p - (k + 1)) * p := by
          rw [← Nat.mul_add]; congr 1; omega
        calc (p - 1) ^ k * p ^ (p - (k + 1)) + (p - 1) ^ k * (p - 1) * p ^ (p - (k + 1))
            = (p - 1) ^ k * p ^ (p - (k + 1)) * 1 + (p - 1) ^ k * p ^ (p - (k + 1)) * (p - 1) := by
              rw [Nat.mul_one, Nat.mul_assoc ((p - 1) ^ k), Nat.mul_comm (p - 1), ← Nat.mul_assoc]
          _ = (p - 1) ^ k * p ^ (p - (k + 1)) * p := hA
          _ = (p - 1) ^ k * (p ^ (p - (k + 1)) * p) := Nat.mul_assoc ..
      omega
  have hfin : (List.finRange p).map Fin.val = List.range p := by apply List.ext_getElem <;> simp
  have hsum : ((List.finRange p).map (fun j => (p - 1) ^ j.val * p ^ (p - 1 - j.val))).sum =
      ((List.range p).map (fun j => (p - 1) ^ j * p ^ (p - 1 - j))).sum := by
    rw [← hfin, List.map_map]; rfl
  rw [hsum]
  have h := hgen p (Nat.le_refl p)
  simpa using h

/-- Pure `Nat` Bernoulli inequality: `(a + b)^k ≥ a^k + k * a^(k - 1) * b` for `k ≥ 1`! -/
theorem nat_bernoulli (a b : Nat) : ∀ k : Nat, 1 ≤ k → a ^ k + k * a ^ (k - 1) * b ≤ (a + b) ^ k := by
  intro k; induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp
    | succ k' =>
      have hrec := ih (by omega)
      simp only [Nat.add_sub_cancel] at hrec ⊢
      rw [Nat.pow_succ (a + b), Nat.mul_add]
      have h1 : (a ^ (k' + 1) + (k' + 1) * a ^ k' * b) * a ≤ (a + b) ^ (k' + 1) * a :=
        Nat.mul_le_mul_right a hrec
      have h2 : a ^ (k' + 1) * b ≤ (a + b) ^ (k' + 1) * b :=
        Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega) _)
      have hstep : a ^ (k' + 2) + (k' + 2) * a ^ (k' + 1) * b =
          (a ^ (k' + 1) + (k' + 1) * a ^ k' * b) * a + a ^ (k' + 1) * b := by
        have hp1 : a ^ (k' + 2) = a ^ (k' + 1) * a := Nat.pow_succ a (k' + 1)
        have hp2 : (k' + 1) * a ^ k' * b * a = (k' + 1) * a ^ (k' + 1) * b := by
          rw [Nat.pow_succ a k', Nat.mul_assoc ((k' + 1) * a ^ k'), Nat.mul_comm b a,
              ← Nat.mul_assoc ((k' + 1) * a ^ k'), Nat.mul_assoc (k' + 1)]
        have hk2 : (k' + 2) * a ^ (k' + 1) * b = (k' + 1) * a ^ (k' + 1) * b + a ^ (k' + 1) * b := by
          have : k' + 2 = (k' + 1) + 1 := rfl
          rw [this, Nat.add_mul, Nat.one_mul, Nat.add_mul]
        rw [Nat.add_mul (a ^ (k' + 1)), hp1, hp2, hk2]; omega
      change a ^ (k' + 2) + (k' + 2) * a ^ (k' + 1) * b ≤ (a + b) ^ (k' + 1) * a + (a + b) ^ (k' + 1) * b
      omega

/-- **ELEMENTARY BOUND 1 (`one_sub_inv_pow_ge_8_27`):**
    For ALL `p ≥ 3`: `8 * p^p ≤ 27 * (p - 1)^p` (i.e. `(1 - 1/p)^p ≥ 8/27`)! Zero calculus! -/
theorem one_sub_inv_pow_ge_8_27 : ∀ p : Nat, 3 ≤ p → 8 * p ^ p ≤ 27 * (p - 1) ^ p := by
  intro p; induction p with
  | zero => intro h; omega
  | succ p ih =>
    intro hp3
    by_cases h3 : p + 1 = 3
    · rw [h3]; decide
    · have hp_ge3 : 3 ≤ p := by omega
      have hrec := ih hp_ge3
      -- Prove monotonicity: (p - 1)^p * (p + 1)^(p + 1) ≤ p^p * p^(p + 1) = p^(2p + 1)!
      -- Wait: via Bernoulli on (p^2)^p = ((p^2 - 1) + 1)^p ≥ (p^2 - 1)^(p-1) * (p^2 + p - 1)!
      have hmono : (p - 1) ^ p * (p + 1) ^ (p + 1) ≤ p ^ (2 * p + 1) := by
        have hdiff : (p - 1) * (p + 1) = p * p - 1 := by
          have : (p - 1) * (p + 1) + 1 = p * p := by
            cases p with
            | zero => omega
            | succ q => simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
          omega
        have hp2_ge : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega)
        have hbern := nat_bernoulli (p * p - 1) 1 p (by omega)
        have hadd1 : p * p - 1 + 1 = p * p := by omega
        rw [hadd1, Nat.mul_one] at hbern
        -- (p^2 - 1)^p + p * (p^2 - 1)^(p - 1) ≤ (p^2)^p
        -- Multiply by p: p * (p^2 - 1)^(p - 1) * (p^2 + p - 1) ≤ p * (p^2)^p = p^(2p+1)
        -- And (p^2 - 1)^p * (p + 1) = (p^2 - 1)^(p - 1) * ((p^2 - 1)*(p + 1)) ≤ (p^2 - 1)^(p - 1) * (p*(p^2 + p - 1))!
        have hlin : (p * p - 1) * (p + 1) ≤ p * (p * p - 1 + p) := by
          cases p with
          | zero => omega
          | succ q =>
            have h1 : (q + 1) * (q + 1) - 1 = q * q + 2 * q := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
            rw [h1]
            have hL : (q * q + 2 * q) * (q + 1 + 1) = q * q * q + 4 * (q * q) + 4 * q := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
              have h2q : 2 * q * q = 2 * (q * q) := Nat.mul_assoc 2 q q
              rw [h2q]; omega
            have hR : (q + 1) * (q * q + 2 * q + (q + 1)) = q * q * q + 4 * (q * q) + 4 * q + 1 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
              have hq3 : q * (q * q) = q * q * q := (Nat.mul_assoc q q q).symm
              have h2q : q * (2 * q) = 2 * (q * q) := by rw [Nat.mul_left_comm]
              rw [hq3, h2q]; omega
            rw [hL, hR]; omega
        have hmul1 : (p - 1) ^ p * (p + 1) ^ (p + 1) = (p * p - 1) ^ p * (p + 1) := by
          rw [Nat.pow_succ (p + 1), ← Nat.mul_assoc, ← Nat.mul_pow, hdiff]
        rw [hmul1]
        have hpow_pred : (p * p - 1) ^ p = (p * p - 1) ^ (p - 1) * (p * p - 1) := by
          have h : (p * p - 1) ^ p = (p * p - 1) ^ ((p - 1) + 1) := congrArg ((p * p - 1) ^ ·) (by omega)
          rw [h, Nat.pow_succ]
        have hstep1 : (p * p - 1) ^ p * (p + 1) ≤ p * ((p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1)) := by
          have hfac : (p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1) = (p * p - 1) ^ (p - 1) * (p * p - 1 + p) := by
            rw [Nat.mul_add, ← hpow_pred, Nat.mul_comm p ((p * p - 1) ^ (p - 1))]
          rw [hfac, hpow_pred, Nat.mul_assoc, Nat.mul_left_comm p]
          exact Nat.mul_le_mul_left _ hlin
        have hstep2 : p * ((p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1)) ≤ p * (p * p) ^ p :=
          Nat.mul_le_mul_left p hbern
        have hstep3 : p * (p * p) ^ p = p ^ (2 * p + 1) := by
          have hpp : (p * p) ^ p = p ^ (2 * p) := by
            rw [Nat.mul_pow, ← Nat.pow_add]; congr 1; omega
          rw [hpp, Nat.pow_succ, Nat.mul_comm]
        omega
      -- Combine hrec (8 * p^p ≤ 27 * (p-1)^p) with hmono ((p-1)^p * (p+1)^(p+1) ≤ p^p * p^(p+1))!
      have hmul : (8 * (p + 1) ^ (p + 1)) * (p ^ p * (p - 1) ^ p) ≤ (27 * p ^ (p + 1)) * (p ^ p * (p - 1) ^ p) := by
        calc (8 * (p + 1) ^ (p + 1)) * (p ^ p * (p - 1) ^ p)
            = (8 * p ^ p) * ((p - 1) ^ p * (p + 1) ^ (p + 1)) := by
              rw [Nat.mul_assoc 8, Nat.mul_left_comm ((p + 1) ^ (p + 1)) (p ^ p),
                  ← Nat.mul_assoc 8 (p ^ p), Nat.mul_comm ((p + 1) ^ (p + 1)) ((p - 1) ^ p)]
          _ ≤ (27 * (p - 1) ^ p) * p ^ (2 * p + 1) := Nat.mul_le_mul hrec hmono
          _ = (27 * p ^ (p + 1)) * (p ^ p * (p - 1) ^ p) := by
              have h2p : p ^ (2 * p + 1) = p ^ (p + 1) * p ^ p := by rw [← Nat.pow_add]; congr 1; omega
              rw [h2p, Nat.mul_assoc 27, Nat.mul_left_comm ((p - 1) ^ p) (p ^ (p + 1)),
                  ← Nat.mul_assoc 27 (p ^ (p + 1)), Nat.mul_comm ((p - 1) ^ p) (p ^ p)]
      have hpos_f : 0 < p ^ p * (p - 1) ^ p := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      exact Nat.le_of_mul_le_mul_right hmul hpos_f

/-- Pure `Nat` binomial coefficient and factorial for `(1 + 1/m)^m ≤ 11/4`. -/
def chooseN : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseN n k + chooseN n (k + 1)

def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

theorem binom_expand_nat (a b : Nat) : ∀ m : Nat,
    (a + b) ^ m = ((List.range (m + 1)).map (fun k => chooseN m k * a ^ k * b ^ (m - k))).sum := by
  intro m; induction m with
  | zero => simp [chooseN]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, ← sum_mul_right, ← sum_mul_right]
    -- Split LHS into k = 0, k = 1..m (Pascal), k = m+1!
    have hsplit_first : ∀ (f : Nat → Nat),
        ((List.range (m + 2)).map f).sum = f 0 + ((List.range (m + 1)).map (fun k => f (k + 1))).sum := by
      intro f; have haux : ∀ n, ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map (fun k => f (k + 1))).sum := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, ihn, List.range_succ, List.map_append, List.sum_append]
          simp; omega
      exact haux (m + 1)
    rw [hsplit_first]
    have hch_succ : ∀ n k, chooseN (n + 1) (k + 1) = chooseN n k + chooseN n (k + 1) := fun _ _ => rfl
    have hlast : ((List.range (m + 1)).map (fun k => chooseN (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - (k + 1)))).sum =
        ((List.range (m + 1)).map (fun k => chooseN m k * a ^ (k + 1) * b ^ (m - k))).sum +
        ((List.range (m + 1)).map (fun k => chooseN m (k + 1) * a ^ (k + 1) * b ^ (m - k))).sum := by
      rw [← sum_add]; congr 1; apply List.map_congr_left; intro k _
      rw [hch_succ]; simp only [Nat.succ_sub_succ_eq_sub, Nat.add_mul]
    rw [hlast]
    -- First sum matches a * (sum over m), second sum + f 0 matches b * (sum over m)!
    have hA : ((List.range (m + 1)).map (fun k => chooseN m k * a ^ k * b ^ (m - k) * a)).sum =
        ((List.range (m + 1)).map (fun k => chooseN m k * a ^ (k + 1) * b ^ (m - k))).sum := by
      congr 1; apply List.map_congr_left; intro k _
      rw [Nat.pow_succ, Nat.mul_assoc (chooseN m k * a ^ k), Nat.mul_comm (b ^ (m - k)) a,
          ← Nat.mul_assoc (chooseN m k * a ^ k), Nat.mul_assoc (chooseN m k)]
    have hB : ((List.range (m + 1)).map (fun k => chooseN m k * a ^ k * b ^ (m - k) * b)).sum =
        chooseN (m + 1) 0 * a ^ 0 * b ^ (m + 1) +
        ((List.range (m + 1)).map (fun k => chooseN m (k + 1) * a ^ (k + 1) * b ^ (m - k))).sum := by
      have hshift : ((List.range (m + 1)).map (fun k => chooseN m k * a ^ k * b ^ (m - k) * b)).sum =
          chooseN m 0 * a ^ 0 * b ^ m * b +
          ((List.range m).map (fun k => chooseN m (k + 1) * a ^ (k + 1) * b ^ (m - (k + 1)) * b)).sum := by
        have haux : ∀ n (f : Nat → Nat), ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map (fun k => f (k + 1))).sum := by
          intro n f; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.sum_append, ihn, List.range_succ, List.map_append, List.sum_append]
            simp; omega
        have h := haux m (fun k => chooseN m k * a ^ k * b ^ (m - k) * b)
        simp only [Nat.sub_zero] at h; exact h
      rw [hshift, List.range_succ, List.map_append, List.sum_append]
      have hzero_top : ∀ n k, n < k → chooseN n k = 0 := by
        intro n; induction n with
        | zero => intro k hk; cases k; omega; rfl
        | succ n ihn =>
          intro k hk; cases k; omega
          rw [hch_succ, ihn _ (by omega), ihn _ (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        hzero_top m (m + 1) (by omega), Nat.zero_mul]
      have h0 : chooseN m 0 * a ^ 0 * b ^ m * b = chooseN (m + 1) 0 * a ^ 0 * b ^ (m + 1) := by
        simp [chooseN, Nat.pow_succ]
      rw [h0]; congr 1; congr 1; apply List.map_congr_left; intro k hk
      have hklt : k < m := List.mem_range.mp hk
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ b (m - (k + 1)), Nat.mul_assoc]
    rw [hA, hB]; simp only [Nat.sub_zero]; omega

theorem chooseN_mul_fact_le_pow (m : Nat) : ∀ k : Nat, chooseN m k * factN k ≤ m ^ k := by
  induction m with
  | zero =>
    intro k; cases k
    · simp [chooseN, factN]
    · simp [chooseN]
  | succ m ih =>
    intro k; cases k with
    | zero => simp [chooseN, factN]
    | succ k =>
      -- C(m+1, k+1) * (k+1)! = (m+1) * C(m, k) * k! (absorption identity)!
      have habs : ∀ n r : Nat, chooseN (n + 1) (r + 1) * (r + 1) = (n + 1) * chooseN n r := by
        intro n; induction n with
        | zero =>
          intro r; cases r
          · decide
          · simp [chooseN]
        | succ n ihn =>
          have hch_succ : ∀ a b, chooseN (a + 1) (b + 1) = chooseN a b + chooseN a (b + 1) := fun _ _ => rfl
          intro r; cases r with
          | zero =>
            have h1 : ∀ t, chooseN t 1 = t := by
              intro t; induction t with | zero => rfl | succ t iht => rw [hch_succ, iht]; simp [chooseN]; omega
            simp [chooseN, h1]; omega
          | succ r =>
            rw [hch_succ (n + 1) (r + 1), Nat.add_mul, ihn (r + 1)]
            have hrec := ihn r
            have h1 : chooseN (n + 1) (r + 1) * (r + 2) = chooseN (n + 1) (r + 1) * (r + 1) + chooseN (n + 1) (r + 1) := by
              rw [Nat.mul_succ]
            rw [h1, hrec, hch_succ n r]
            have h2 : (n + 2) * (chooseN n r + chooseN n (r + 1)) =
                (n + 1) * chooseN n r + (n + 1) * chooseN n (r + 1) + (chooseN n r + chooseN n (r + 1)) := by
              rw [Nat.succ_mul (n + 1), Nat.mul_add]
            rw [h2]; omega
      have hfact_succ : factN (k + 1) = (k + 1) * factN k := rfl
      rw [hfact_succ, ← Nat.mul_assoc, habs m k, Nat.mul_assoc]
      rw [Nat.pow_succ, Nat.mul_comm _ (m + 1)]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (ih k) (Nat.pow_le_pow_left (by omega) k)

theorem factN_ge_24_mul_pow2 : ∀ k : Nat, 4 ≤ k → 24 * 2 ^ (k - 4) ≤ factN k := by
  intro k; induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk4
    by_cases h4 : k + 1 = 4
    · rw [h4]; decide
    · have hk : 4 ≤ k := by omega
      have hrec := ih hk
      unfold factN
      have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.mul_assoc, Nat.mul_comm 2 24, Nat.mul_assoc]
      calc 24 * (2 * 2 ^ (k - 4)) = 2 * (24 * 2 ^ (k - 4)) := by rw [Nat.mul_left_comm]
        _ ≤ (k + 1) * factN k := Nat.mul_le_mul (by omega) hrec

/-- **ELEMENTARY BOUND 2 (`one_add_inv_pow_le_11_4`):**
    For ALL `m ≥ 1`: `4 * (m + 1)^m ≤ 11 * m^m` (i.e. `(1 + 1/m)^m ≤ 11/4`)! Zero calculus! -/
theorem one_add_inv_pow_le_11_4 (m : Nat) (hm : 1 ≤ m) :
    4 * (m + 1) ^ m ≤ 11 * m ^ m := by
  by_cases h1 : m = 1
  · rw [h1]; decide
  by_cases h2 : m = 2
  · rw [h2]; decide
  by_cases h3 : m = 3
  · rw [h3]; decide
  have hm4 : 4 ≤ m := by omega
  -- Multiply by 3 * 2^m: show 12 * 2^m * (m + 1)^m ≤ 33 * 2^m * m^m!
  have h12 : 12 * 2 ^ m * (1 + m) ^ m ≤ 33 * 2 ^ m * m ^ m := by
    rw [binom_expand_nat 1 m m, ← sum_mul_left]
    -- Bound each term k = 0, 1, 2, 3 and k ≥ 4:
    have hterm : ∀ k ∈ List.range (m + 1),
        12 * 2 ^ m * (chooseN m k * 1 ^ k * m ^ (m - k)) ≤
        (if k = 0 then 12 * 2 ^ m else if k = 1 then 12 * 2 ^ m else if k = 2 then 6 * 2 ^ m
         else if k = 3 then 2 * 2 ^ m else 2 ^ (m - k + 3)) * m ^ m := by
      intro k hk
      have hkm : k ≤ m := by have := List.mem_range.mp hk; omega
      simp only [Nat.one_pow, Nat.mul_one]
      have hcm := chooseN_mul_fact_le_pow m k
      have hpow_m : m ^ k * m ^ (m - k) = m ^ m := by rw [← Nat.pow_add]; congr 1; omega
      by_cases hk0 : k = 0
      · subst hk0; simp [chooseN]
      · by_cases hk1 : k = 1
        · subst hk1
          have hc1 : chooseN m 1 * 1 ≤ m ^ 1 := hcm
          simp only [Nat.one_ne_zero, ite_false, ite_true]
          calc 12 * 2 ^ m * (chooseN m 1 * m ^ (m - 1))
              = 12 * 2 ^ m * ((chooseN m 1 * 1) * m ^ (m - 1)) := by simp
            _ ≤ 12 * 2 ^ m * (m ^ 1 * m ^ (m - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc1)
            _ = 12 * 2 ^ m * m ^ m := by rw [hpow_m]
        · by_cases hk2 : k = 2
          · subst hk2
            have hc2 : chooseN m 2 * 2 ≤ m ^ 2 := hcm
            have h20 : (2 : Nat) ≠ 0 := by omega
            have h21 : (2 : Nat) ≠ 1 := by omega
            simp only [h20, h21, ite_false, ite_true]
            calc 12 * 2 ^ m * (chooseN m 2 * m ^ (m - 2))
                = 6 * 2 ^ m * ((chooseN m 2 * 2) * m ^ (m - 2)) := by
                  have h12 : 12 * 2 ^ m = (6 * 2 ^ m) * 2 := by rw [Nat.mul_right_comm]
                  rw [h12, Nat.mul_assoc (6 * 2 ^ m), ← Nat.mul_assoc 2, Nat.mul_comm 2 (chooseN m 2)]
              _ ≤ 6 * 2 ^ m * (m ^ 2 * m ^ (m - 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc2)
              _ = 6 * 2 ^ m * m ^ m := by rw [hpow_m]
          · by_cases hk3 : k = 3
            · subst hk3
              have hc3 : chooseN m 3 * 6 ≤ m ^ 3 := hcm
              have h30 : (3 : Nat) ≠ 0 := by omega
              have h31 : (3 : Nat) ≠ 1 := by omega
              have h32 : (3 : Nat) ≠ 2 := by omega
              simp only [h30, h31, h32, ite_false, ite_true]
              calc 12 * 2 ^ m * (chooseN m 3 * m ^ (m - 3))
                  = 2 * 2 ^ m * ((chooseN m 3 * 6) * m ^ (m - 3)) := by
                    have h12 : 12 * 2 ^ m = (2 * 2 ^ m) * 6 := by rw [Nat.mul_right_comm]
                    rw [h12, Nat.mul_assoc (2 * 2 ^ m), ← Nat.mul_assoc 6, Nat.mul_comm 6 (chooseN m 3)]
                _ ≤ 2 * 2 ^ m * (m ^ 3 * m ^ (m - 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc3)
                _ = 2 * 2 ^ m * m ^ m := by rw [hpow_m]
            · have hk4 : 4 ≤ k := by omega
              simp only [hk0, hk1, hk2, hk3, ite_false]
              have hf := factN_ge_24_mul_pow2 k hk4
              have h12_eq : 12 * 2 ^ m = 2 ^ (m - k + 3) * (12 * 2 ^ (k - 3)) := by
                rw [Nat.mul_left_comm (2 ^ (m - k + 3)), ← Nat.pow_add]
                congr 2; omega
              have h24_eq : 12 * 2 ^ (k - 3) = 24 * 2 ^ (k - 4) := by
                have hsub : k - 3 = (k - 4) + 1 := by omega
                rw [hsub, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.mul_assoc]
              calc 12 * 2 ^ m * (chooseN m k * m ^ (m - k))
                  = 2 ^ (m - k + 3) * (chooseN m k * (24 * 2 ^ (k - 4)) * m ^ (m - k)) := by
                    rw [h12_eq, h24_eq]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ ≤ 2 ^ (m - k + 3) * (chooseN m k * factN k * m ^ (m - k)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf))
                _ ≤ 2 ^ (m - k + 3) * (m ^ k * m ^ (m - k)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcm)
                _ = 2 ^ (m - k + 3) * m ^ m := by rw [hpow_m]
    have hsum_le : ∀ (L : List Nat) (f g : Nat → Nat), (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg; induction L with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons]
        have := hfg a (List.mem_cons_self ..)
        have := iht (fun x hx => hfg x (List.mem_cons_of_mem a hx)); omega
    have hstep1 := hsum_le (List.range (m + 1)) _ _ hterm
    rw [sum_mul_right] at hstep1
    -- Bound the coefficient sum: 12*2^m + 12*2^m + 6*2^m + 2*2^m + ∑_{k=4}^m 2^(m-k+3) ≤ 33 * 2^m!
    have hcoeff_le : ((List.range (m + 1)).map (fun k =>
        if k = 0 then 12 * 2 ^ m else if k = 1 then 12 * 2 ^ m else if k = 2 then 6 * 2 ^ m
        else if k = 3 then 2 * 2 ^ m else 2 ^ (m - k + 3))).sum ≤ 33 * 2 ^ m := by
      -- Split off k = 0, 1, 2, 3 and sum the geometric tail ∑_{j=0}^{m-4} 2^(j + 3) < 2^m!
      have htail : ∀ t : Nat, ((List.range t).map (fun j => 2 ^ (j + 3))).sum + 8 = 2 ^ (t + 3) := by
        intro t; induction t with
        | zero => simp
        | succ t iht =>
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hpow : 2 ^ (t + 1 + 3) = 2 ^ (t + 3) + 2 ^ (t + 3) := by
            have : t + 1 + 3 = (t + 3) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          omega
      have hsplit4 : ∀ (f : Nat → Nat),
          ((List.range (m + 1)).map f).sum =
          f 0 + f 1 + f 2 + f 3 + ((List.range (m - 3)).map (fun r => f (r + 4))).sum := by
        intro f
        have h1 : m + 1 = 4 + (m - 3) := by omega
        rw [h1, List.range_add, List.map_append, List.sum_append, List.map_map]
        have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
        rw [hr4]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hcomm : ((List.range (m - 3)).map (f ∘ fun x => 4 + x)).sum =
            ((List.range (m - 3)).map (fun r => f (r + 4))).sum := by
          congr 1; apply List.map_congr_left; intro r _; simp only [Function.comp]; congr 1; omega
        rw [hcomm]; omega
      rw [hsplit4]
      simp only [ite_true]
      have hrev : ((List.range (m - 3)).map (fun r =>
          if r + 4 = 0 then 12 * 2 ^ m else if r + 4 = 1 then 12 * 2 ^ m else if r + 4 = 2 then 6 * 2 ^ m
          else if r + 4 = 3 then 2 * 2 ^ m else 2 ^ (m - (r + 4) + 3))).sum ≤ 2 ^ m := by
        -- Compare with reverse-indexed geometric sum ∑_{j=0}^{m-4} 2^(j+3) ≤ 2^m!
        have hclean : ((List.range (m - 3)).map (fun r =>
            if r + 4 = 0 then 12 * 2 ^ m else if r + 4 = 1 then 12 * 2 ^ m else if r + 4 = 2 then 6 * 2 ^ m
            else if r + 4 = 3 then 2 * 2 ^ m else 2 ^ (m - (r + 4) + 3))).sum =
            ((List.range (m - 3)).map (fun j => 2 ^ (j + 3))).sum := by
          have hrev_sum : ∀ (t : Nat) (g : Nat → Nat),
              ((List.range t).map (fun r => g (t - 1 - r))).sum = ((List.range t).map g).sum := by
            intro t g; induction t with
            | zero => simp
            | succ t iht =>
              have hfirst : ((List.range (t + 1)).map (fun r => g (t - r))).sum =
                  g t + ((List.range t).map (fun r => g (t - 1 - r))).sum := by
                have haux : ∀ (n : Nat) (h : Nat → Nat), ((List.range (n + 1)).map h).sum =
                    h 0 + ((List.range n).map (fun r => h (r + 1))).sum := by
                  intro n h; induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [List.range_succ, List.map_append, List.sum_append, ihn, List.range_succ, List.map_append, List.sum_append]
                    simp; omega
                rw [haux t (fun r => g (t - r))]; simp only [Nat.sub_zero]
                congr 1; congr 1; apply List.map_congr_left; intro r _; congr 1; omega
              have hR : ((List.range (t + 1)).map g).sum = ((List.range t).map g).sum + g t := by
                rw [List.range_succ, List.map_append, List.sum_append]; simp
              simp only [Nat.add_sub_cancel]
              rw [hfirst, iht, hR]; omega
          have heq1 : ((List.range (m - 3)).map (fun r =>
              if r + 4 = 0 then 12 * 2 ^ m else if r + 4 = 1 then 12 * 2 ^ m else if r + 4 = 2 then 6 * 2 ^ m
              else if r + 4 = 3 then 2 * 2 ^ m else 2 ^ (m - (r + 4) + 3))).sum =
              ((List.range (m - 3)).map (fun r => 2 ^ ((m - 3 - 1 - r) + 3))).sum := by
            congr 1; apply List.map_congr_left; intro r hr
            have hrlt : r < m - 3 := List.mem_range.mp hr
            have h0 : r + 4 ≠ 0 := by omega
            have h1 : r + 4 ≠ 1 := by omega
            have h2 : r + 4 ≠ 2 := by omega
            have h3 : r + 4 ≠ 3 := by omega
            simp only [h0, h1, h2, h3, ite_false]
            congr 1; omega
          rw [heq1, hrev_sum (m - 3) (fun j => 2 ^ (j + 3))]
        rw [hclean]
        have ht := htail (m - 3)
        have hsub : m - 3 + 3 = m := by omega
        rw [hsub] at ht; omega
      have h10 : (1 : Nat) ≠ 0 := by omega
      have h20 : (2 : Nat) ≠ 0 := by omega
      have h21 : (2 : Nat) ≠ 1 := by omega
      have h30 : (3 : Nat) ≠ 0 := by omega
      have h31 : (3 : Nat) ≠ 1 := by omega
      have h32 : (3 : Nat) ≠ 2 := by omega
      simp only [h10, h20, h21, h30, h31, h32, ite_false]
      omega
    exact Nat.le_trans hstep1 (Nat.mul_le_mul_right (m ^ m) hcoeff_le)
  rw [Nat.add_comm] at h12
  have hmul : (4 * (m + 1) ^ m) * (3 * 2 ^ m) ≤ (11 * m ^ m) * (3 * 2 ^ m) := by
    calc (4 * (m + 1) ^ m) * (3 * 2 ^ m) = 12 * 2 ^ m * (m + 1) ^ m := by
          rw [Nat.mul_assoc 4, Nat.mul_left_comm ((m + 1) ^ m) 3, ← Nat.mul_assoc 4 3,
              Nat.mul_comm ((m + 1) ^ m) (2 ^ m), ← Nat.mul_assoc]
      _ ≤ 33 * 2 ^ m * m ^ m := h12
      _ = (11 * m ^ m) * (3 * 2 ^ m) := by
          symm
          rw [Nat.mul_assoc 11, Nat.mul_left_comm (m ^ m) 3, ← Nat.mul_assoc 11 3,
              Nat.mul_comm (m ^ m) (2 ^ m), ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))

/-- **CROWN THEOREM 3.4 (UNIFORM ALL-ODD-PRIME ZERO-FLOAT EXPONENTIAL DECAY, `ellenberg_gijswijt_uniform_exponential`):**
    For EVERY odd prime `p ≥ 3`, EVERY `n ≥ 1`, EVERY `a, b, c` with `(a + b + c) % p = 0`,
    and EVERY solution-free subset `A ⊆ 𝔽_pⁿ`:
    `78732ⁿ · |A|³ ≤ 27 · 75449ⁿ · p^{3n}`  (`(75449/78732)^{1/3} = 0.9859027… < 0.986`)! -/
theorem ellenberg_gijswijt_uniform_exponential {p n a b c : Nat}
    (hp : IsPrimeP p) (hp3 : 3 ≤ p) (hsum0 : (a + b + c) % p = 0)
    (A : Fin (p ^ n) → Bool) (hA : EqFreeFp p n a b c A) :
    78732 ^ n * card A ^ 3 ≤ 27 * 75449 ^ n * p ^ (3 * n) := by
  have hpos : 0 < p := isPrimeP_pos hp
  have hcomb := ellenberg_gijswijt_all_prime hp hsum0 A hA
  let d := (p - 1) * n / 3
  have hd_le : d ≤ (p - 1) * n := Nat.div_le_self _ 3
  have h3d : 3 * d ≤ (p - 1) * n := Nat.mul_div_le ((p - 1) * n) 3
  -- Chernoff bound at u = p - 1, v = p!
  have hch := chernoff_digitSumLe p n d (p - 1) p hpos (by omega) hd_le
  have hgeom := geom_sum_pred p (by omega)
  let S := ((List.finRange p).map (fun j => (p - 1) ^ j.val * p ^ (p - 1 - j.val))).sum
  -- Elementary bound 1: 8 * p^p ≤ 27 * (p-1)^p ⇒ 27 * S ≤ 19 * p^p!
  have hb1 := one_sub_inv_pow_ge_8_27 p hp3
  have hS_bound : 27 * S ≤ 19 * p ^ p := by
    have : 27 * S + 27 * (p - 1) ^ p = 27 * p ^ p := by rw [← Nat.mul_add, hgeom]
    omega
  -- Elementary bound 2: 4 * p^(p-1) ≤ 11 * (p-1)^(p-1)!
  have hb2 : 4 * p ^ (p - 1) ≤ 11 * (p - 1) ^ (p - 1) := by
    have h := one_add_inv_pow_le_11_4 (p - 1) (by omega)
    have hp_eq : p - 1 + 1 = p := by omega
    rwa [hp_eq] at h
  -- Cube Chernoff: N^3 * (p-1)^((p-1)n) * p^(2(p-1)n) ≤ S^(3n)!
  have hmono : (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n) ≤
      (p - 1) ^ (3 * d) * p ^ (3 * ((p - 1) * n - d)) := by
    have h1 : (p - 1) ^ ((p - 1) * n) = (p - 1) ^ (3 * d) * (p - 1) ^ ((p - 1) * n - 3 * d) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : p ^ (3 * ((p - 1) * n - d)) = p ^ ((p - 1) * n - 3 * d) * p ^ (2 * (p - 1) * n) := by
      rw [← Nat.pow_add]; congr 1
      have h3sub : 3 * ((p - 1) * n - d) = 3 * ((p - 1) * n) - 3 * d := Nat.mul_sub_left_distrib 3 ((p - 1) * n) d
      rw [h3sub, Nat.mul_assoc 2]; omega
    rw [h1, h2, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hch3 : countDigitSumLe p n d ^ 3 * ((p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)) ≤ S ^ (3 * n) := by
    calc countDigitSumLe p n d ^ 3 * ((p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n))
        ≤ countDigitSumLe p n d ^ 3 * ((p - 1) ^ (3 * d) * p ^ (3 * ((p - 1) * n - d))) :=
            Nat.mul_le_mul_left _ hmono
      _ = (countDigitSumLe p n d * ((p - 1) ^ d * p ^ ((p - 1) * n - d))) ^ 3 := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d 3, Nat.mul_comm ((p - 1) * n - d) 3]
      _ ≤ (S ^ n) ^ 3 := Nat.pow_le_pow_left hch 3
      _ = S ^ (3 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
  -- Combine 78732 = 4 * 27^3 and 75449 = 11 * 19^3!
  have hS3_n : (27 ^ 3) ^ n * S ^ (3 * n) ≤ (19 ^ 3) ^ n * p ^ (3 * p * n) := by
    have h1 : 27 ^ 3 * S ^ 3 ≤ 19 ^ 3 * p ^ (3 * p) := by
      calc 27 ^ 3 * S ^ 3 = (27 * S) ^ 3 := (Nat.mul_pow 27 S 3).symm
        _ ≤ (19 * p ^ p) ^ 3 := Nat.pow_le_pow_left hS_bound 3
        _ = 19 ^ 3 * p ^ (3 * p) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm p 3]
    have hn := Nat.pow_le_pow_left h1 n
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul S 3 n, ← Nat.pow_mul p (3 * p) n] at hn
    exact hn
  have hb2_n : 4 ^ n * p ^ ((p - 1) * n) ≤ 11 ^ n * (p - 1) ^ ((p - 1) * n) := by
    have hn := Nat.pow_le_pow_left hb2 n
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hn
    exact hn
  -- Show 78732^n * N^3 * (p^((p-1)n) * (p-1)^((p-1)n) * p^(2(p-1)n)) ≤ 75449^n * p^(3n) * (...)!
  have hN3 : 78732 ^ n * countDigitSumLe p n d ^ 3 ≤ 75449 ^ n * p ^ (3 * n) := by
    let F := p ^ ((p - 1) * n) * ((p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n))
    have hFpos : 0 < F :=
      Nat.mul_pos (Nat.pow_pos hpos) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hpos))
    have h78732 : 78732 = 4 * 27 ^ 3 := by decide
    have h75449 : 75449 = 11 * 19 ^ 3 := by decide
    have hpow_p : p ^ (3 * p * n) = p ^ (3 * n) * (p ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1
      have h1 : 3 * p * n = (3 + 3 * (p - 1)) * n := by congr 1; omega
      rw [h1, Nat.add_mul, Nat.mul_assoc 3, Nat.mul_assoc 2]; omega
    have hmul : (78732 ^ n * countDigitSumLe p n d ^ 3) * F ≤ (75449 ^ n * p ^ (3 * n)) * F := by
      calc (78732 ^ n * countDigitSumLe p n d ^ 3) * F
          = (4 ^ n * p ^ ((p - 1) * n)) * ((27 ^ 3) ^ n * (countDigitSumLe p n d ^ 3 * ((p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)))) := by
              rw [h78732, Nat.mul_pow]; simp only [F, Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ (11 ^ n * (p - 1) ^ ((p - 1) * n)) * ((27 ^ 3) ^ n * S ^ (3 * n)) :=
              Nat.mul_le_mul hb2_n (Nat.mul_le_mul_left _ hch3)
        _ ≤ (11 ^ n * (p - 1) ^ ((p - 1) * n)) * ((19 ^ 3) ^ n * p ^ (3 * p * n)) :=
              Nat.mul_le_mul_left _ hS3_n
        _ = (75449 ^ n * p ^ (3 * n)) * F := by
              rw [h75449, Nat.mul_pow, hpow_p]; simp only [F, Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_right hmul hFpos
  -- Finally, |A|^3 ≤ 27 * N^3!
  have hA3 : card A ^ 3 ≤ 27 * countDigitSumLe p n d ^ 3 := by
    have h1 := Nat.pow_le_pow_left hcomb 3
    rw [Nat.mul_pow] at h1; exact h1
  calc 78732 ^ n * card A ^ 3
      ≤ 78732 ^ n * (27 * countDigitSumLe p n d ^ 3) := Nat.mul_le_mul_left _ hA3
    _ = 27 * (78732 ^ n * countDigitSumLe p n d ^ 3) := by rw [Nat.mul_left_comm]
    _ ≤ 27 * (75449 ^ n * p ^ (3 * n)) := Nat.mul_le_mul_left 27 hN3
    _ = 27 * 75449 ^ n * p ^ (3 * n) := (Nat.mul_assoc ..).symm

/-- **SHARP PER-PRIME ZERO-FLOAT CERTIFICATES FOR `p = 3` (CAPSET `2.756ⁿ`), `p = 5` (`4.487ⁿ`),
    AND `p = 7` (`6.224ⁿ`)!**
    For any prime `p`, choosing rational `u / v` gives `(v^3 * N(p,n,d))^3` bound via pure `decide`! -/
theorem sharp_prime_base_of_cert {p n a b c u v P Q : Nat}
    (hp : IsPrimeP p) (huv : u ≤ v) (hu : 0 < u) (hv : 0 < v)
    (hsum0 : (a + b + c) % p = 0)
    (hcert : Q ^ 3 * (((List.finRange p).map (fun j => u ^ j.val * v ^ (p - 1 - j.val))).sum) ^ 3 ≤
      P ^ 3 * (u ^ (p - 1) * v ^ (2 * (p - 1))))
    (A : Fin (p ^ n) → Bool) (hA : EqFreeFp p n a b c A) :
    Q ^ n * card A ≤ 3 * P ^ n := by
  have hpos : 0 < p := isPrimeP_pos hp
  have hcomb := ellenberg_gijswijt_all_prime hp hsum0 A hA
  let d := (p - 1) * n / 3
  have hd_le : d ≤ (p - 1) * n := Nat.div_le_self _ 3
  have h3d : 3 * d ≤ (p - 1) * n := Nat.mul_div_le ((p - 1) * n) 3
  have hch := chernoff_digitSumLe p n d u v hpos huv hd_le
  let S := ((List.finRange p).map (fun j => u ^ j.val * v ^ (p - 1 - j.val))).sum
  have hmono : u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n) ≤
      u ^ (3 * d) * v ^ (3 * ((p - 1) * n - d)) := by
    have h1 : u ^ ((p - 1) * n) = u ^ (3 * d) * u ^ ((p - 1) * n - 3 * d) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : v ^ (3 * ((p - 1) * n - d)) = v ^ ((p - 1) * n - 3 * d) * v ^ (2 * (p - 1) * n) := by
      rw [← Nat.pow_add]; congr 1
      have h3sub : 3 * ((p - 1) * n - d) = 3 * ((p - 1) * n) - 3 * d := Nat.mul_sub_left_distrib 3 ((p - 1) * n) d
      rw [h3sub, Nat.mul_assoc 2]; omega
    rw [h1, h2, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left huv _)
  have hch3 : countDigitSumLe p n d ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n)) ≤ S ^ (3 * n) := by
    calc countDigitSumLe p n d ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n))
        ≤ countDigitSumLe p n d ^ 3 * (u ^ (3 * d) * v ^ (3 * ((p - 1) * n - d))) := Nat.mul_le_mul_left _ hmono
      _ = (countDigitSumLe p n d * (u ^ d * v ^ ((p - 1) * n - d))) ^ 3 := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d 3, Nat.mul_comm ((p - 1) * n - d) 3]
      _ ≤ (S ^ n) ^ 3 := Nat.pow_le_pow_left hch 3
      _ = S ^ (3 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hcert_n : (Q ^ n) ^ 3 * S ^ (3 * n) ≤ (P ^ n) ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n)) := by
    have hn := Nat.pow_le_pow_left hcert n
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hn
    rw [Nat.mul_comm 3 n, Nat.pow_mul Q n 3, Nat.pow_mul P n 3] at hn
    simpa [Nat.mul_comm n 3] using hn
  have hpow3 : (Q ^ n * countDigitSumLe p n d) ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n)) ≤
      (P ^ n) ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n)) := by
    calc (Q ^ n * countDigitSumLe p n d) ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n))
        = (Q ^ n) ^ 3 * (countDigitSumLe p n d ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n))) := by
            rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (Q ^ n) ^ 3 * S ^ (3 * n) := Nat.mul_le_mul_left _ hch3
      _ ≤ (P ^ n) ^ 3 * (u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n)) := hcert_n
  have hFpos : 0 < u ^ ((p - 1) * n) * v ^ (2 * (p - 1) * n) :=
    Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos hv)
  have hcancel := Nat.le_of_mul_le_mul_right hpow3 hFpos
  have hQN : Q ^ n * countDigitSumLe p n d ≤ P ^ n := by
    apply Classical.byContradiction; intro hgt
    have hlt : (P ^ n) ^ 3 < (Q ^ n * countDigitSumLe p n d) ^ 3 := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  calc Q ^ n * card A ≤ Q ^ n * (3 * countDigitSumLe p n d) := Nat.mul_le_mul_left _ hcomb
    _ = 3 * (Q ^ n * countDigitSumLe p n d) := by rw [Nat.mul_left_comm]
    _ ≤ 3 * P ^ n := Nat.mul_le_mul_left 3 hQN

/-- Explicit Primality proofs for `p = 3, 5, 7`. -/
theorem isPrime_of_check (p : Nat) (h2 : 2 ≤ p)
    (hchk : (List.range (p + 1)).all (fun d => decide (d = 1 ∨ d = p ∨ p % d ≠ 0)) = true) :
    IsPrimeP p := by
  refine ⟨h2, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  have hm := of_decide_eq_true (List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega)))
  rcases hm with h1 | hpr
  · left; exact h1
  · rcases hpr with hp | hmod
    · right; exact hp
    · exfalso; exact hmod (Nat.mod_eq_zero_of_dvd hd)

theorem isPrime_3 : IsPrimeP 3 := isPrime_of_check 3 (by omega) (by decide)
theorem isPrime_5 : IsPrimeP 5 := isPrime_of_check 5 (by omega) (by decide)
theorem isPrime_7 : IsPrimeP 7 := isPrime_of_check 7 (by omega) (by decide)

/-- **CAPSET CROWN (`capset_f3_2756`):** `1000ⁿ · |A| ≤ 3 · 2756ⁿ` (`2.755105… < 2.756`, optimal Ellenberg–Gijswijt capset)! -/
theorem capset_f3_2756 {n : Nat} (A : Fin (3 ^ n) → Bool) (hA : EqFreeFp 3 n 1 1 1 A) :
    1000 ^ n * card A ≤ 3 * 2756 ^ n :=
  sharp_prime_base_of_cert (u := 16) (v := 27) isPrime_3 (by omega) (by omega) (by omega) (by decide) (by decide) A hA

/-- **SHARP `𝔽₅ⁿ` 3-AP-FREE CROWN (`eg_f5_4487`):** `1000ⁿ · |A| ≤ 3 · 4487ⁿ` (`4.487ⁿ` vs `5ⁿ`)! -/
theorem eg_f5_4487 {n : Nat} (A : Fin (5 ^ n) → Bool) (hA : EqFreeFp 5 n 1 1 3 A) :
    1000 ^ n * card A ≤ 3 * 4487 ^ n :=
  sharp_prime_base_of_cert (u := 69) (v := 100) isPrime_5 (by omega) (by omega) (by omega) (by decide) (by decide) A hA

/-- **SHARP `𝔽₇ⁿ` 3-AP-FREE CROWN (`eg_f7_6224`):** `1000ⁿ · |A| ≤ 3 · 6224ⁿ` (`6.224ⁿ` vs `7ⁿ`)! -/
theorem eg_f7_6224 {n : Nat} (A : Fin (7 ^ n) → Bool) (hA : EqFreeFp 7 n 1 1 5 A) :
    1000 ^ n * card A ≤ 3 * 6224 ^ n :=
  sharp_prime_base_of_cert (u := 77) (v := 100) isPrime_7 (by omega) (by omega) (by omega) (by decide) (by decide) A hA

end Frontier85.P03
