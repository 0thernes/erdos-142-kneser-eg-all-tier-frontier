# `erdos-142-kneser-eg-all-tier-frontier`

> **Zero-Mathlib Lean 4.36.0 Formalization of Kneser Addition, All-Prime Ellenberg–Gijswijt, Croot–Sisask $L^{2m}$ Almost-Periodicity, Tier-9 Rankin Domination ($k=3\dots 512$), Exact $c_2(\mathbb{Z}/8\mathbb{Z})=26$, Paley–Sárközy through $p=557$, and Infinite $D=8$ Odd-Cycle Shannon Families**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Web / Contact:** [0thernes.art](https://0thernes.art) · `0_0@0thernes.art`
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, `autoImplicit = false`, `warningAsError = true`)
- **Verification Bar:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` floats; all **23 crown theorems + 10 non-vacuity/adversarial negative controls** strictly within `[propext, Classical.choice, Quot.sound]`, replayed with `lake env leanchecker --fresh` and an AST-audited zero-float Python oracle (`scripts/verify_frontier85.py --tamper-test`).
- **Status:** Preprint — **not peer reviewed**. Erdős Problem #142 (\$10,000), asymptotic $r_k(N)$ bounds, Rankin's asymptotic exponent $1/\lceil\log_2 k\rceil$, and external peer review remain **OPEN** worldwide (see [`CLAIMS.md`](CLAIMS.md) and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md)).

---

## Seven Sovereign Lean 4.36.0 Pillars (`Frontier85/`)

| Pillar | Module | Crown Theorems & Highlights |
|---|---|---|
| **P01** | `Frontier85/P01_KneserAdditiveCore.lean` | **Kneser's Addition Theorem** on ALL finite abelian groups (DeVos 2013 convergent method; absent from Mathlib4), universal all-prime **Cauchy–Davenport**, $\mathbb{F}_2^n$ stabilizer dichotomy, and **Freiman $3/2$-threshold** |
| **P02** | `Frontier85/P02_KaramZ4ExponentialAndExact128.lean` | **Karam `arXiv:2612.27199`** exponential bound $175^n |A| \le 3 \cdot 696^n$ on $(\mathbb{Z}/4\mathbb{Z})^n$ + independent exact closure $r_4((\mathbb{Z}/4\mathbb{Z})^4) = 128$ + **NEW uniform extremal fiber rigidity** ($\forall u \in \mathbb{F}_2^4, |A_u| = 8$) |
| **P03** | `Frontier85/P03_AllPrimeEllenbergGijswijt.lean` | **All-Prime Ellenberg–Gijswijt & Tricolored Sum-Free** via Gaussian-elimination-free Tao slice-rank over EVERY prime $\mathbb{F}_p$, uniform zero-float decay $78732^n |A|^3 \le 27 \cdot 75449^n p^{3n}$ ($< (0.986 p)^n$), plus sharp $\mathbb{F}_3^n$ ($2.756^n$), $\mathbb{F}_5^n$ ($4.487^n$), $\mathbb{F}_7^n$ ($6.224^n$) |
| **P04** | `Frontier85/P04_CrootSisaskAlmostPeriodicity.lean` | **Croot–Sisask (2010) $L^{2m}$ Almost-Periodicity** on EVERY finite abelian group $G$ for all $m, k \ge 1$ + **Kelley–Meka $L^{2m}$ convolution energy Hölder bridge** |
| **P05** | `Frontier85/P05_AllTierRankinInfiniteHorizon.lean` | **NEW Tier-9 ($k = 257\dots 512$, ALL 256 lengths)**: $C_k < 87.7052$ ($\gamma=1$), $C_{512} < 81.2041$ ($\gamma=1/2$) — extending unbroken explicit sweep to **510 consecutive lengths ($k=3\dots 512$)** + unconditional $\forall n \ge 6$ infinite-horizon domination ($< 1/86$, $< 1/173$) + exact $D = 64, 128$ antipodal half-spaces |
| **P06** | `Frontier85/P06a_PaleyCore10.lean`, `P06b_PaleySummary.lean`, `P06_ExactCornersZ8AndPaley557.lean` | **WORLD-FIRST exact 2D corners $c_2(\mathbb{Z}/8\mathbb{Z}) = 26$** via involutive $(\mathbb{Z}/8\mathbb{Z})^\times$ affine symmetry & orbit-rank B&B ($3{,}273$ nodes / 15 canonical orbits), independent 42-pt $c_3(\mathbb{Z}/4\mathbb{Z})$ witness check, and **4 NEW Paley–Sárközy closures $509(9), 521(9), 541(11), 557(11)$** (plus $449, 457, 461$) reaching **48 consecutive primes $\le 557$** |
| **P07** | `Frontier85/P07_AllCycleShannonD8AndRecords.lean` | **Unconditional $\forall t \ge 4$ $D=4$ $C_{4t+1}$ family**, **WORLD-FIRST unconditional $\forall j \ge 1 \to \infty$ $D=8$ $C_{16j+13}$ family strictly beating $D=4^2$**, **4 NEW pure-kernel $D=8$ records ($C_{69}, C_{73}, C_{77}, C_{85}$)** strictly beating $D=4^2$, and complete zero-Mathlib `Nat` proof of **Fermat–Euler's Four-Squares-in-AP Impossibility** |

---

## Independent Replay Instructions

```bash
# 1. Build all Lean 4.36.0 targets (zero Mathlib)
lake build

# 2. Verify exact kernel axiom footprint across all 33 exported theorems
lake env lean VerifyAxioms.lean

# 3. Independent kernel replay with leanchecker --fresh (full transitive closure)
lake env leanchecker --fresh Solution

# 4. Run AST-audited zero-float Python oracle + live kernel tamper rejection
python3 scripts/verify_frontier85.py --tamper-test

# 5. Verify SHA-256 integrity manifest
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim Axiom Audit (`audit_artifacts/verify_axioms_output.txt`)

All **33** exported declarations (`23` crown theorems + `10` non-vacuity/adversarial negative controls) depend strictly on standard Lean axioms within `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms; see [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt)):

- `crown_p05_halfspace_D64_D128` and `neg04_eg_f3_n2_capset_and_line_refuted`: **0 axioms**.
- `crown_p05_all_tier_infinite_horizon_rankin`, `crown_p05_tier8_and_tier9_384_lengths`, `crown_p06_corners3d_z4_witness_42`, `neg01_kneser_stabilizer_needed_in_z4`: **`[propext, Quot.sound]`** (zero `Classical.choice`).
- All remaining 27 declarations: **`[propext, Classical.choice, Quot.sound]`**.

---

## License & Citation

- **Code (`Frontier85/`, `*.lean`, `scripts/`, `.github/`):** Apache-2.0 (`LICENSE`).
- **Paper & Documentation (`paper/`, `*.md`):** CC-BY-4.0.
- See [`CITATION.cff`](CITATION.cff), [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt).
