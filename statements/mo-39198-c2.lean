-- corrects: mo-39198
import Mathlib

/-!
# Two-color Rado numbers for `a₁ x₁ + ⋯ + a_m x_m = x₀`

Source: https://mathoverflow.net/questions/39198 (score 3, 1 answer citing Hopkins and Schaal,
*Adv. in Appl. Math.* 35 (2005), 433-441; comment citing Guo and Sun, *J. Combin. Theory Ser. A*
115 (2008), 345-353, arXiv:math/0601409, and Schaal and Zinter (2011)).
Parent formalization: `statements/mo-39198.lean` (flagged on 2026-12-01 in
`content/open_review.json`). Credit: @Genbox, @yhay81.

Why `mo-39198` was flagged: it only checked the single instance `R(x + y = z; 2) = 5` on `Fin 5`
and `Fin 4`, without stating the general two-color Rado-number bounds/exact formula cited in
the answer and its comment.

This corrected edition states:
1. The parent `Fin 5` / `Fin 4` theorem for `x + y = z` verbatim.
2. The exact two-color Rado number formula of Guo and Sun (2008, Theorem 1.1, confirming the
   conjecture of Hopkins and Schaal 2005): for every `m ≥ 2` and positive integers
   `a₁, …, a_m` with `a = min {a₁, …, a_m}` and `v = ∑ a_i`, the exact two-color Rado number of
   `a₁ x₁ + ⋯ + a_m x_m = x₀` is `a * v^2 + v - a`, and it agrees with the two-variable Rado
   number `R(a, v - a)`.
3. The special cases noted in arXiv:math/0601409:
   - Beutelspacher-Brestovansky (1982): `R(1, …, 1) = m^2 + m - 1` for `m ≥ 2`.
   - Funar (1990) / Abbott (1991): `R(c, …, c) = c^3 * m^2 + c * m - c` for `m ≥ 2`, `c ≥ 1`.
   - Funar (1990) / Jones-Schaal (2001): if `min a_i = 1` and `b = (∑ a_i) - 1`, then
     `R(a₁, …, a_m) = b^2 + 3 * b + 1`.

Not covered:
- General homogeneous equations `∑ c_i x_i = 0` with arbitrary nonzero integer coefficients
  (more than one coefficient of each sign or no coefficient equal to `-1`).
- Rado numbers for `k ≥ 3` colors.
- Inhomogeneous equations with a nonzero constant term (e.g. Schaal and Zinter 2011).
-/

namespace OMA.S_mo_39198_c2

/-- A 2-coloring `color : ℕ → Bool` has a monochromatic solution to
`a 0 * x 0 + ... + a (m - 1) * x (m - 1) = x₀` inside `{1, ..., n}`. -/
def HasMonoSol (m : ℕ) (a : Fin m → ℕ) (n : ℕ) (color : ℕ → Bool) : Prop :=
  ∃ (x₀ : ℕ) (x : Fin m → ℕ),
    1 ≤ x₀ ∧ x₀ ≤ n ∧
    (∀ i : Fin m, 1 ≤ x i ∧ x i ≤ n) ∧
    (∑ i : Fin m, a i * x i = x₀) ∧
    (∀ i : Fin m, color (x i) = color x₀)

/-- `R` is the exact two-color Rado number of `∑ i, a i * x i = x₀`:
`R ≥ 1`, every 2-coloring of `{1, ..., n}` with `n ≥ R` has a monochromatic solution,
and every `{1, ..., n}` with `1 ≤ n < R` admits a 2-coloring avoiding one. -/
def IsTwoColorRado (m : ℕ) (a : Fin m → ℕ) (R : ℕ) : Prop :=
  1 ≤ R ∧
  (∀ n : ℕ, R ≤ n → ∀ color : ℕ → Bool, HasMonoSol m a n color) ∧
  (∀ n : ℕ, 1 ≤ n → n < R → ∃ color : ℕ → Bool, ¬ HasMonoSol m a n color)

theorem main :
    /- 1. Parent Fin 5 / Fin 4 check for x + y = z -/
    ((∀ color : Fin 5 → Bool, ∃ x y z : Fin 5,
        (x.val + 1) + (y.val + 1) = z.val + 1 ∧
        color x = color y ∧ color y = color z) ∧
      (∃ color : Fin 4 → Bool, ∀ x y z : Fin 4,
        (x.val + 1) + (y.val + 1) = z.val + 1 →
        ¬ (color x = color y ∧ color y = color z))) ∧
    /- 2. Guo-Sun (2008) / Hopkins-Schaal (2005) exact formula -/
    (∀ (m : ℕ), 2 ≤ m → ∀ (a : Fin m → ℕ), (∀ i : Fin m, 1 ≤ a i) →
      ∀ (aMin : ℕ), (∀ i : Fin m, aMin ≤ a i) → (∃ i : Fin m, a i = aMin) →
      let v := ∑ i : Fin m, a i
      IsTwoColorRado m a (aMin * v ^ 2 + v - aMin) ∧
      IsTwoColorRado 2 ![aMin, v - aMin] (aMin * v ^ 2 + v - aMin)) ∧
    /- 3. Beutelspacher-Brestovansky (1982) -/
    (∀ m : ℕ, 2 ≤ m → IsTwoColorRado m (fun _ => 1) (m ^ 2 + m - 1)) ∧
    /- 4. Funar (1990) / Abbott (1991) -/
    (∀ m c : ℕ, 2 ≤ m → 1 ≤ c →
      IsTwoColorRado m (fun _ => c) (c ^ 3 * m ^ 2 + c * m - c)) ∧
    /- 5. Funar (1990) / Jones-Schaal (2001) -/
    (∀ (m : ℕ), 2 ≤ m → ∀ (a : Fin m → ℕ), (∀ i : Fin m, 1 ≤ a i) →
      (∃ i : Fin m, a i = 1) →
      let b := (∑ i : Fin m, a i) - 1
      IsTwoColorRado m a (b ^ 2 + 3 * b + 1)) := by
  sorry

end OMA.S_mo_39198_c2
