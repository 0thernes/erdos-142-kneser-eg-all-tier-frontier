# Statement Fidelity & Anti-Vacuity Audit (`erdos-142-kneser-eg-all-tier-frontier`)

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.36.0`, zero Mathlib, `autoImplicit = false`, `warningAsError = true`.

---

## 1. Definition-to-Textbook Fidelity Audit

| Domain Object | Lean Definition & Module | Standard Mathematical Definition | Potential Loophole Checked |
|---|---|---|---|
| Finite Abelian Group $G$ | `FinAbGroup N` (`Frontier85.Kneser`) | Finite abelian group of order $N \ge 1$ with identity `zero`, associative/commutative `add`, inverse `neg` | `hn : 0 < N` prevents empty carriers; every finite abelian group is isomorphic to some `FinAbGroup N`. |
| Sumset $A+B$ & Stabilizer $H(S)$ | `sumset G A B`, `stab G S` (`Frontier85.Kneser`) | $A+B = \{a+b : a \in A, b \in B\}$, $H(S) = \{g \in G : g + S = S\}$ | Decidable over `Fin N` via `List.finRange N`; `stab_is_subgroup` proves $H(S) \le G$; `NC01` shows stabilizer term is genuinely needed on $\mathbb{Z}/4\mathbb{Z}$. |
| Proper 4-AP-Free in $(\mathbb{Z}/4\mathbb{Z})^n$ | `Proper4APFreeZ4 n A` (`Frontier85.P02`) | No $x, d \in (\mathbb{Z}/4\mathbb{Z})^n$ with $2d \ne 0$ and $x, x+d, x+2d, x+3d \in A$ | Uses exact 2-adic encoding $(u, v) \in \mathbb{F}_2^n \times \mathbb{F}_2^n \leftrightarrow u + 2v \pmod 4$, where $2d \ne 0 \iff d_u \ne 0$; independently verified on $(\mathbb{Z}/4\mathbb{Z})^4$ in `scripts/verify_frontier85.py` without 2-adic encoding. |
| Equation-Free in $\mathbb{F}_p^n$ | `EqFreeFp p n a b c A` (`Frontier85.P03`) | Every $x,y,z \in A$ with $ax+by+cz = 0 \in \mathbb{F}_p^n$ satisfies $x=y=z$ | Non-vacuity and violation proved explicitly in `NC04` (`cap4` accepted, `line3` rejected in $\mathbb{F}_3^2$). |
| Convolution & $L^{2m}$ Norm on $G$ | `convSet G A f x`, `lpNormPow f m` (`Frontier85.P04`) | $(1_A * f)(x) = \sum_{a \in A} f(x-a)$, $\|f\|_{L^{2m}}^{2m} = \sum_{x \in G} f(x)^{2m}$ (integer-scaled to avoid rational rounding) | Exact integer clearing of $1/k$ and $1/|A|$ factors preserves exact $L^{2m}$ almost-periodicity inequality without floats; instantiated on $\mathbb{Z}/5\mathbb{Z}$ in `NC05`. |
| Zero-Float Rational Arithmetic | `QRat` (`Frontier85.RatLog`) | Exact reduced rational numbers `num : Int`, `den : Nat`, `den_pos : 0 < den` | Zero `Float` types anywhere in repo; cross-checked against Python `fractions.Fraction`. |
| 2D Corner-Free in $(\mathbb{Z}/8\mathbb{Z})^2$ | `IsCornerFreeZ8 A` (`Frontier85.P06`) | $\forall x, y \in \mathbb{Z}/8\mathbb{Z}, \forall d \in \{1,\dots,7\}, \neg((x,y), (x+d,y), (x,y+d) \in A)$ | Exact `1 ≤ d ∧ d < 8` prevents degenerate $d = 0$ corners; `witC2Z8` achieves 26 and `NC06` refutes 27. |
| Square-Difference-Free in $\mathbb{Z}/p\mathbb{Z}$ | `IsSqDiffFree p A` (`Frontier85.P06a_PaleyCore10`) | Distinct residues $a_1, \dots, a_k \in \{0,\dots,p-1\}$ with no $a_i - a_j \equiv s^2 \pmod p$ ($s \not\equiv 0$) | Equivalent to independent sets in the Paley graph $P_p$ for primes $p \equiv 1 \pmod 4$; witnesses cross-checked in Python; `NC07`–`NC08` confirm exact sharpness at $p = 557$ and $p = 509$. |
| Cycle Strong Power Independence | `HasCycleStrongPowIndep n D M` (`Frontier85.P07`) | Existence of $M$ vertices in $C_n^{\boxtimes D}$ with no pair adjacent (at least one coordinate has Lee distance $\ge 2$ mod $n$) | Constructed via exact cyclic-quotient packing in $\mathbb{Z}/M\mathbb{Z}$ with proved fiber uniqueness (`fiber_unique`); concrete $C_{29}^{\boxtimes 8}$ instantiated in `NC10`. |
| 4-AP of Integer Squares | `a < b ∧ a^2 + c^2 = 2 b^2 ∧ b^2 + d^2 = 2 c^2` (`Frontier85.P07`) | Four strictly increasing squares $a^2 < b^2 < c^2 < d^2$ with equal consecutive differences | `a < b` + equal steps forces $a < b < c < d$ and rules out trivial constant progressions; `NC09` proves 3-AP of squares $(1^2, 5^2, 7^2)$ DOES exist so impossibility at length 4 is non-vacuous and sharp. |

---

## 2. Exact Palomar Interface Check (`Challenge.lean` ↔ `Solution.lean`)

Every one of the 23 theorem declarations `Frontier85.Challenge.crown_*` in `Challenge.lean` is proved verbatim with identical type signature under `Frontier85.Solution.crown_*` in `Solution.lean`, with:
- `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom` declarations;
- `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` (recorded verbatim in `audit_artifacts/verify_axioms_output.txt`);
- Independent verification via `lake env leanchecker --fresh Frontier85` and `lake env leanchecker --fresh Solution`.
