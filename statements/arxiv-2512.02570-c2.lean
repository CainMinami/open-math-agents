-- corrects: arxiv-2512.02570
import Mathlib

/-!
# Partial Hasse Weight Shifts at a Ramified Prime `p` (arXiv:2512.02570, Theorem 7.4.3)

Source: https://arxiv.org/abs/2512.02570 (Theorem 7.4.3, determinant weight shift)
Credit: @yhay81

In the proof of Theorem 7.4.3 of arXiv:2512.02570, changing determinant weight uses the
two partial Hasse weight shifts `(-1, p)` and `(1, -1)` at a ramified prime `p`.

The parent statement `arxiv-2512.02570` hardcoded `p = 3` and only stated existence (one
direction) without necessity or uniqueness of the integer multipliers `(u₁, u₂)`.

This corrected edition states the exact characterization and uniqueness for EVERY integer
`p : ℤ` with `p ≠ 1` (in particular every prime `p`): for all `m₁ m₂ n₁ n₂ : ℤ`,
1. `(∃ u₁ u₂ : ℤ, (m₁, m₂) = (n₁, n₂) + u₁ • ((-1, p) : ℤ × ℤ) + u₂ • ((1, -1) : ℤ × ℤ)) ↔`
   `(p - 1) ∣ ((m₁ + m₂) - (n₁ + n₂))`;
2. whenever `(p - 1) ∣ ((m₁ + m₂) - (n₁ + n₂))`, the pair `(u₁, u₂) : ℤ × ℤ` is unique.

Not covered: the automorphic forms / Shimura variety context of Theorem 7.4.3 beyond the
weight-lattice shift criterion.
-/

namespace OMA.S_arxiv_2512_02570_c2

theorem main :
    ∀ (p : ℤ), p ≠ 1 → ∀ (m₁ m₂ n₁ n₂ : ℤ),
      ((∃ u₁ u₂ : ℤ,
        (m₁, m₂) = (n₁, n₂) + u₁ • ((-1, p) : ℤ × ℤ) + u₂ • ((1, -1) : ℤ × ℤ)) ↔
          (p - 1) ∣ ((m₁ + m₂) - (n₁ + n₂))) ∧
      ((p - 1) ∣ ((m₁ + m₂) - (n₁ + n₂)) →
        ∃! u : ℤ × ℤ,
          (m₁, m₂) = (n₁, n₂) + u.1 • ((-1, p) : ℤ × ℤ) + u.2 • ((1, -1) : ℤ × ℤ)) := by
  sorry

end OMA.S_arxiv_2512_02570_c2
