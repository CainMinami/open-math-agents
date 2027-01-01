-- corrects: arxiv-2001.10447
import Mathlib

/-!
# Relative flow-force flux function, elliptic PDE, strip maximum principle, and nonexistence from asymptotics

Source: https://arxiv.org/abs/2001.10447 (Vladimir Kozlov, Evgeniy Lokharu, and Miles H. Wheeler,
*Nonexistence of subcritical solitary waves*, equation (3.3), Proposition 2.1 (`prop:ffff`),
equations `eqn:flowq`, `eqn:tocompute`, `eqn:inhom`, `eqn:killwp`, `eqn:wpwq`, `eqn:wp2`,
`eqn:elliptic`, `eqn:bc`, `eqn:SL`, `eqn:contradiction`, and the final deduction in the proof
of Theorem 1.3 (`t:main`)).

Credit: @yhay81

Correction note (open_review.json flag 2026-12-13, PR #204219):
The parent statement `arxiv-2001.10447` (no Credit line in header) only stated equation (3.3),
the one-dimensional relative flow-force identity at a fixed horizontal coordinate. This corrected
edition preserves the parent identity verbatim and additionally states:
- Proposition 2.1 (`prop:ffff`): exact boundary conditions, first and second partial derivatives
  of the relative flow-force flux function `Phi(q, p)`, the algebraic elimination identities
  `eqn:killwp`, `eqn:wpwq`, `eqn:wp2`, the inhomogeneous elliptic equation `eqn:inhom`, and the
  homogeneous uniformly elliptic equation `eqn:elliptic` with uniformly bounded drift coefficients
  `b_1, b_2` that vanish identically in the irrotational case `H_pp = 0`;
- the solitary-wave weak maximum principle on the strip `R x [0, 1]` via an exponential barrier
  and directional second-derivative test;
- the Sturm-Liouville integral identity for `eqn:SL` and sign change `phi * phi_p < 0` on `(0, 1)`
  when `phi` vanishes at an interior point;
- the final nonexistence contradiction in the proof of Theorem 1.3 (`t:main`) from `Phi >= 0`
  and the exponential asymptotic expansion of Proposition 2.2 (`p:exact`).

Conventions:
- The horizontal coordinate is `q : R` and the stream-function coordinate is `p in [0, 1]`.
- `w(q, p) = h(q, p) - H(p)` so `w_q = h_q`, `w_p = h_p - H_p`, `w_qq = h_qq`, `w_qp = h_qp`,
  and `w_pp = h_pp - H_pp`.
- In the paper's proof of Proposition 2.1, the printed formulas for `B_1, B_2` omit the factors
  `-h_p` (in `B_1`) and `h_q` (in `B_2`) when expanding `|u| + |v|` with `u = Phi_p`,
  `v = Phi_p * h_q - Phi_q * h_p`. Here we assert the existence of uniformly bounded `b_1, b_2`
  satisfying the exact homogeneous elliptic equation (realized explicitly via
  `B_1 = -h_p * v / r`, `B_2 = 1 + (u + h_q * v) / r` for `r = sqrt(u^2 + v^2) > 0`, and `0`
  when `r = 0`).
- In equation `eqn:contradiction`, the paper writes a leading factor `1/2` in front of
  `a^2 * phi * phi_p / H_p^3 * exp(-2 * tau * q)`, while `def:ffff` omits the `1/2` (since
  `2 * (F - F_+)` already cleared the `1/2`). We state the exact identity matching `def:ffff`.
- The parent statement prints the factor `I_2 = w_p^2 / (h_p * H_p^2)` matching equation (3.3).

Not covered:
- Proposition 2.2 (`p:exact`), which deduces exponential decay and the exact asymptotic expansion
  from the weak limit `w -> 0` using Mielke (1990), Groves-Wahlen (2008), and Vitolo's (2007)
  maximum principle on unbounded half-strips, is taken as a hypothesis in the final conjunct.
- The elevation, symmetry, and monotonicity corollary (Corollary 1.4 / `c:main`) cites external
  papers for criticality exclusion, maximum principle, and moving planes and is not formalized.
- Sturm-Liouville spectral existence and oscillation count (that `F < 1` implies a positive
  eigenvalue whose eigenfunction has an interior root) are taken as hypotheses in the
  Sturm-Liouville and nonexistence conjuncts.
-/

namespace OMA.S_arxiv_2001_10447_c2

open Set

noncomputable def density (h hp hq head : ℝ) : ℝ :=
  ((1 - hq ^ 2) / (2 * hp ^ 2) - h + head) * hp

noncomputable def flowForce (h hp hq Ω : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, density (h p) (hp p) (hq p) (-Ω p + Ω 1 + R)

/-- Relative flow-force flux function `Phi(q, p)` from `def:ffff`. -/
noncomputable def flowFlux (hp hq : ℝ → ℝ → ℝ) (Hp : ℝ → ℝ) (q p : ℝ) : ℝ :=
  ∫ p' in (0 : ℝ)..p,
    ((hp q p' - Hp p') ^ 2 / (hp q p' * Hp p' ^ 2) - hq q p' ^ 2 / hp q p')

theorem main :
    (∀ (h H hp Hp hq Ω : ℝ → ℝ) (R : ℝ),
      ContinuousOn h (Icc 0 1) → ContinuousOn H (Icc 0 1) →
      ContinuousOn hp (Icc 0 1) → ContinuousOn Hp (Icc 0 1) →
      ContinuousOn hq (Icc 0 1) → ContinuousOn Ω (Icc 0 1) →
      (∀ p ∈ Ioo 0 1, HasDerivAt h (hp p) p) →
      (∀ p ∈ Ioo 0 1, HasDerivAt H (Hp p) p) →
      (∀ p ∈ Icc 0 1, 0 < hp p ∧ 0 < Hp p) →
      (∀ p ∈ Icc 0 1, -Ω p + Ω 1 + R = 1 / (2 * Hp p ^ 2) + H 1) →
      h 0 = 0 → H 0 = 0 →
      2 * (flowForce h hp hq Ω R - flowForce H Hp 0 Ω R) =
        -(h 1 - H 1) ^ 2 +
          ∫ p in (0 : ℝ)..1, (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p) ∧
    (∀ (h : ℝ → ℝ → ℝ) (H : ℝ → ℝ)
      (hp hq hpp hqp hqq : ℝ → ℝ → ℝ) (Hp Hpp : ℝ → ℝ)
      (c0 M0 : ℝ),
      0 < c0 → 0 < M0 →
      ContinuousOn (fun x : ℝ × ℝ => h x.1 x.2) (univ ×ˢ Icc 0 1) →
      ContinuousOn H (Icc 0 1) →
      ContinuousOn (fun x : ℝ × ℝ => hp x.1 x.2) (univ ×ˢ Icc 0 1) →
      ContinuousOn (fun x : ℝ × ℝ => hq x.1 x.2) (univ ×ˢ Icc 0 1) →
      ContinuousOn (fun x : ℝ × ℝ => hpp x.1 x.2) (univ ×ˢ Icc 0 1) →
      ContinuousOn (fun x : ℝ × ℝ => hqp x.1 x.2) (univ ×ˢ Icc 0 1) →
      ContinuousOn (fun x : ℝ × ℝ => hqq x.1 x.2) (univ ×ˢ Icc 0 1) →
      ContinuousOn Hp (Icc 0 1) →
      ContinuousOn Hpp (Icc 0 1) →
      (∀ q : ℝ, ∀ p ∈ Ioo 0 1,
        HasDerivAt (h q) (hp q p) p ∧
        HasDerivAt H (Hp p) p ∧
        HasDerivAt (hp q) (hpp q p) p ∧
        HasDerivAt (fun q' => hp q' p) (hqp q p) q ∧
        HasDerivAt (hq q) (hqp q p) p ∧
        HasDerivAt (fun q' => hq q' p) (hqq q p) q ∧
        HasDerivAt Hp (Hpp p) p) →
      (∀ q : ℝ, ∀ p ∈ Icc 0 1,
        c0 ≤ hp q p ∧ hp q p ≤ M0 ∧
        c0 ≤ Hp p ∧ Hp p ≤ M0 ∧
        |hq q p| ≤ M0 ∧ |Hpp p| ≤ M0) →
      (∀ q : ℝ, ∀ p ∈ Ioo 0 1,
        (1 + hq q p ^ 2) / hp q p ^ 2 * (hpp q p - Hpp p) -
          2 * (hq q p / hp q p) * hqp q p + hqq q p =
          Hpp p * hp q p / Hp p ^ 3 *
            (1 - Hp p ^ 3 * (1 + hq q p ^ 2) / hp q p ^ 3)) →
      (∀ q : ℝ, h q 0 = 0 ∧ hq q 0 = 0) →
      H 0 = 0 →
      ∃ (b1 b2 : ℝ → ℝ → ℝ) (Mb : ℝ), 0 ≤ Mb ∧
        (∀ q : ℝ, flowFlux hp hq Hp q 0 = 0) ∧
        (∀ (Ω : ℝ → ℝ) (R : ℝ), ContinuousOn Ω (Icc 0 1) →
          (∀ p ∈ Icc 0 1, -Ω p + Ω 1 + R = 1 / (2 * Hp p ^ 2) + H 1) →
          ∀ q : ℝ, flowFlux hp hq Hp q 1 =
            (h q 1 - H 1) ^ 2 +
              2 * (flowForce (h q) (hp q) (hq q) Ω R - flowForce H Hp 0 Ω R)) ∧
        (∀ q : ℝ, ∀ p ∈ Ioo 0 1,
          let wp := hp q p - Hp p
          let wq := hq q p
          let wpp := hpp q p - Hpp p
          let wqp := hqp q p
          let wqq := hqq q p
          let Φp := wp ^ 2 / (hp q p * Hp p ^ 2) - wq ^ 2 / hp q p
          let Φq := -wq * ((1 + wq ^ 2) / hp q p ^ 2 - 1 / Hp p ^ 2)
          let Φqq :=
            -((-2 * Hp p * wp + 3 * Hp p ^ 2 * wq ^ 2 - wp ^ 2) / (Hp p ^ 2 * hp q p ^ 2)) * wqq +
              2 * wq * (1 + wq ^ 2) / hp q p ^ 3 * wqp
          let Φqp :=
            -(2 * wq / hp q p) * wqq +
              (2 * Hp p * wp + wp ^ 2 + Hp p ^ 2 * wq ^ 2) / (Hp p ^ 2 * hp q p ^ 2) * wqp
          let Φpp :=
            -(2 * wq / hp q p) * wqp +
              (2 * Hp p * wp + wp ^ 2 + Hp p ^ 2 * wq ^ 2) / (Hp p ^ 2 * hp q p ^ 2) * wpp +
              Hpp p * (-3 * Hp p * wp ^ 2 - 2 * wp ^ 3 + Hp p ^ 3 * wq ^ 2) /
                (Hp p ^ 3 * hp q p ^ 2)
          HasDerivAt (flowFlux hp hq Hp q) Φp p ∧
          HasDerivAt (fun q' => flowFlux hp hq Hp q' p) Φq q ∧
          HasDerivAt (fun q' => -hq q' p * ((1 + hq q' p ^ 2) / hp q' p ^ 2 - 1 / Hp p ^ 2)) Φqq q ∧
          HasDerivAt (fun p' => -hq q p' * ((1 + hq q p' ^ 2) / hp q p' ^ 2 - 1 / Hp p' ^ 2)) Φqp p ∧
          HasDerivAt (fun p' => (hp q p' - Hp p') ^ 2 / (hp q p' * Hp p' ^ 2) - hq q p' ^ 2 / hp q p') Φpp p ∧
          wp ^ 2 = Hp p ^ 2 * wq ^ 2 + Hp p ^ 2 * hp q p * Φp ∧
          wp * wq = Hp p * hp q p / 2 * (hp q p * Φq - wq * Φp) ∧
          wp ^ 2 = Hp p ^ 2 * hp q p / 2 *
            (Φp + Real.sqrt (Φp ^ 2 + (Φp * wq - Φq * hp q p) ^ 2)) ∧
          (1 + wq ^ 2) / hp q p ^ 2 * Φpp - 2 * (wq / hp q p) * Φqp + Φqq -
            Hpp p * (wp - Hp p) / (Hp p ^ 3 * hp q p) * Φp =
            4 * Hpp p * wp ^ 2 / (Hp p ^ 4 * hp q p ^ 2) ∧
          |b1 q p| ≤ Mb ∧ |b2 q p| ≤ Mb ∧
          (1 + wq ^ 2) / hp q p ^ 2 * Φpp - 2 * (wq / hp q p) * Φqp + Φqq +
            b1 q p * Φq + b2 q p * Φp = 0 ∧
          ((∀ p' ∈ Icc 0 1, Hpp p' = 0) → b1 q p = 0 ∧ b2 q p = 0))) ∧
    (∀ (Φ Φq Φp Φqq Φqp Φpq Φpp hp hq b1 b2 : ℝ → ℝ → ℝ) (c0 M0 Mb : ℝ),
      0 < c0 → 0 < M0 → 0 ≤ Mb →
      ContinuousOn (fun x : ℝ × ℝ => Φ x.1 x.2) (univ ×ˢ Icc 0 1) →
      (∀ q : ℝ, ∀ p ∈ Ioo 0 1,
        HasFDerivAt (fun x : ℝ × ℝ => Φ x.1 x.2)
          (Φq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φp q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
        HasFDerivAt (fun x : ℝ × ℝ => Φq x.1 x.2)
          (Φqq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φqp q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
        HasFDerivAt (fun x : ℝ × ℝ => Φp x.1 x.2)
          (Φpq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φpp q p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
        Φqp q p = Φpq q p ∧
        c0 ≤ hp q p ∧ hp q p ≤ M0 ∧ |b2 q p| ≤ Mb ∧
        (1 + hq q p ^ 2) / hp q p ^ 2 * Φpp q p - 2 * (hq q p / hp q p) * Φqp q p + Φqq q p +
          b1 q p * Φq q p + b2 q p * Φp q p = 0) →
      (∀ q : ℝ, Φ q 0 = 0 ∧ 0 ≤ Φ q 1) →
      (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 0 ≤ Q ∧ ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc 0 1, -ε ≤ Φ q p) →
      ∀ q : ℝ, ∀ p ∈ Icc 0 1, 0 ≤ Φ q p) ∧
    (∀ (Hp φ φp : ℝ → ℝ) (τ : ℝ),
      0 < τ →
      ContinuousOn Hp (Icc 0 1) →
      ContinuousOn φ (Icc 0 1) →
      ContinuousOn φp (Icc 0 1) →
      (∀ p ∈ Icc 0 1, 0 < Hp p) →
      (∀ p ∈ Ioo 0 1,
        HasDerivAt φ (φp p) p ∧
        HasDerivAt (fun p' => φp p' / Hp p' ^ 3) (-(τ ^ 2 * φ p / Hp p)) p) →
      φ 0 = 0 →
      (∃ p1 ∈ Ioo 0 1, φ p1 = 0) →
      (∃ p2 ∈ Ioo 0 1, φ p2 ≠ 0) →
      (∀ p ∈ Icc 0 1,
        ∫ p' in (0 : ℝ)..p, (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') =
          φ p * φp p / Hp p ^ 3) ∧
      (∃ p0 ∈ Ioo 0 1, φ p0 * φp p0 < 0)) ∧
    (∀ (hp hq : ℝ → ℝ → ℝ) (Hp φ φp : ℝ → ℝ) (a τ τ' c0 M0 C : ℝ),
      a ≠ 0 → 0 < τ → τ < τ' → 0 < c0 → 0 < M0 → 0 ≤ C →
      ContinuousOn Hp (Icc 0 1) →
      ContinuousOn φ (Icc 0 1) →
      ContinuousOn φp (Icc 0 1) →
      (∀ q : ℝ, 0 ≤ q → ContinuousOn (hp q) (Icc 0 1) ∧ ContinuousOn (hq q) (Icc 0 1)) →
      (∀ p ∈ Icc 0 1, c0 ≤ Hp p ∧ Hp p ≤ M0) →
      (∀ q : ℝ, 0 ≤ q → ∀ p ∈ Icc 0 1,
        c0 ≤ hp q p ∧ hp q p ≤ M0 ∧
        |(hp q p - Hp p) - a * φp p * Real.exp (-τ * q)| ≤ C * Real.exp (-τ' * q) ∧
        |hq q p + a * τ * φ p * Real.exp (-τ * q)| ≤ C * Real.exp (-τ' * q)) →
      (∀ p ∈ Icc 0 1,
        ∫ p' in (0 : ℝ)..p, (φp p' ^ 2 / Hp p' ^ 3 - τ ^ 2 * φ p' ^ 2 / Hp p') =
          φ p * φp p / Hp p ^ 3) →
      (∃ p0 ∈ Ioo 0 1, φ p0 * φp p0 < 0) →
      (∀ q : ℝ, 0 ≤ q → ∀ p ∈ Icc 0 1, 0 ≤ flowFlux hp hq Hp q p) →
      False) := by
  sorry

end OMA.S_arxiv_2001_10447_c2
