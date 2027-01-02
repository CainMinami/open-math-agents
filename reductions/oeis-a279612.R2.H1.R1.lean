import OMAReductions.R_oeis_a279612_R2

-- Reduction oeis-a279612.R2.H1.R1: split the Q ≡ 8 (mod 9) divisor-product inequality by
-- whether Q has a good gap.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Gap split for the t = 1 inequality of A279612

The parent step `R2.H1` asks that, for every admissible `Q ≡ 8 (mod 9)` beyond `9·10^9`, the
outer sum of binary-shell counts `(D m + 1)/2 - E m d` over `m = (2Q - (9d+4)^2)/9` is at least 2.
Each summand is exactly the number of pairs `(j, w)` with `j^2 + 2 w^2 = m` and `d ≤ j`
(`Binary.cut` of the parent).

Call `Q` *good* if it has a gap: `2Q = (9d+4)^2 + 81 (a^2 + 2 b^2)` with `0 < a` and
`3 d^2 ≤ a^2 + 2 b^2`. Then the summand at index `d` has `m = 9 (a^2 + 2 b^2)`, and the three
integral transforms of the norm `a^2 + 2 b^2` under multiplication by the norm 9 of `1 + 2√-2`
give two different ordinates `j, k ≥ d`. So that single summand is already at least 2.

* `H1` is this good case. It is proved in the companion proof file from `Binary.cut`.
* `H2` is the remaining case of admissible `Q` without a gap. Numerically every admissible `Q`
  tested has a gap with small `d` (all 625 admissible `n` in `(10^9, 10^9 + 1000]` have one with
  `d ≤ 358`), so `H2` amounts to a ternary quadratic form representation statement
  `2Q = X^2 + 81 a^2 + 162 b^2` with `X ≡ 4 (mod 9)`.
-/

namespace OMA.R_oeis_a279612_R2_H1_R1

/-- The good case: some gap `2Q = (9d+4)^2 + 81 (a^2 + 2 b^2)` with `0 < a` and
    `3 d^2 ≤ a^2 + 2 b^2`. -/
def H1 : Prop :=
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
    let t : ℕ := 1
    ∀ Q : ℕ, 9*1000000000 < Q+1 → Q%9=8 → Q%4≠0 → Q%8≠7 →
    (∃ d a b : ℕ, 0 < a ∧ 3*d^2 ≤ a^2+2*b^2 ∧ 2*Q = (9*d+4*t)^2 + 81*(a^2+2*b^2)) →
    2 ≤ ∑ d ∈ Finset.range ((Nat.sqrt (2*Q)-4*t)/9 + 1),
      let m := (2*Q-(9*d+4*t)^2)/9
      (D m+1)/2 - E m d

/-- The remaining case: admissible `Q` without such a gap. -/
def H2 : Prop :=
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
    let t : ℕ := 1
    ∀ Q : ℕ, 9*1000000000 < Q+1 → Q%9=8 → Q%4≠0 → Q%8≠7 →
    ¬ (∃ d a b : ℕ, 0 < a ∧ 3*d^2 ≤ a^2+2*b^2 ∧ 2*Q = (9*d+4*t)^2 + 81*(a^2+2*b^2)) →
    2 ≤ ∑ d ∈ Finset.range ((Nat.sqrt (2*Q)-4*t)/9 + 1),
      let m := (2*Q-(9*d+4*t)^2)/9
      (D m+1)/2 - E m d

theorem main : H1 → H2 → OMA.R_oeis_a279612_R2.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a279612_R2.H1
  intro W D E t Q hb h9 h4 h8
  by_cases hg : ∃ d a b : ℕ, 0 < a ∧ 3*d^2 ≤ a^2+2*b^2 ∧ 2*Q = (9*d+4*t)^2 + 81*(a^2+2*b^2)
  · exact h1 Q hb h9 h4 h8 hg
  · exact h2 Q hb h9 h4 h8 hg

end OMA.R_oeis_a279612_R2_H1_R1
