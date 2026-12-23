/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Bundled summary module for all 7 consecutive Paley–Sárközy exact closures
`449 ≤ p ≤ 557` (kept separate from `P06_ExactCornersZ8AndPaley557` so Lake
builds the Paley refutations and the `c₂(ℤ/8ℤ) = 26` B&B in parallel!).
-/

import Frontier85.P06a_PaleyCore10

namespace Frontier85.P06

/-- **CROWN THEOREM 6.2 (`P06` / `M19` / `S3`): 7 CONSECUTIVE PALEY–SÁRKÖZY EXACT CLOSURES `449..557`
    (4 BRAND-NEW CLOSURES `509, 521, 541, 557` PAST `0TH-2026-086`, ADVANCING THE UNBROKEN PURE-KERNEL
    LEAN 4 FRONTIER TO `48` CONSECUTIVE PRIMES `p ≡ 1 (mod 4) ≤ 557`)!** -/
theorem paley_sarkozy_449_to_557_exact :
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
  ⟨⟨paley_449_exact.1.1, paley_449_exact.2⟩,
   ⟨paley_457_exact.1.1, paley_457_exact.2⟩,
   ⟨paley_461_exact.1.1, paley_461_exact.2⟩,
   ⟨paley_509_exact.1.1, paley_509_exact.2⟩,
   ⟨paley_521_exact.1.1, paley_521_exact.2⟩,
   ⟨paley_541_exact.1.1, paley_541_exact.2⟩,
   ⟨paley_557_exact.1.1, paley_557_exact.2⟩⟩

end Frontier85.P06
