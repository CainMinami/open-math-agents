-- corrects: mo-487156
import Mathlib

/-!
# Ramanujan-type signature-6 series identities for log(A / B) and all 44 MO 487156 entries

Source: https://mathoverflow.net/questions/487156

The parent formalization `mo-487156` states only the classical logarithm
series `∑ x^(n+1) / (n + 1) = -log(1 - x)` for `|x| < 1`. The MathOverflow
post (unanswered, score 3) presents 44 Ramanujan-type series of signature 6
of the form

  M * log 2 + N * log p = (1 / γ) * ∑_{n ≥ 1} ((α n + β) / (n (2n - 1))) * ρ^n * [(1, 1/2); (1/6, 5/6)]_n

for odd non-perfect-power integers `2 < p < 100` (highlighting Eq. (4) for
`log 3`, Eq. (5) for `log 5`, and Eq. (6) for `log 10`), and asks (Q1)
whether any of these series are already known and (Q2) whether all of the
table series can be proved simultaneously.

What is stated here:
- (0) The parent classical logarithm series verbatim.
- (1) Equality of the recursive signature-6 coefficient `sig6Coeff n` with
  the Pochhammer quotient `((1)_n (1/2)_n) / ((1/6)_n (5/6)_n)` for all `n`.
- (2) A unified master identity (answering Q2): for all real `A, B > 0` with
  `A ≠ B` and `4 (A - B)^2 < 3 (A + B)^2`, setting `d = A - B`, `s = A + B`,
  `ab = A * B`, `ρ = d^6 / (108 * ab^2 * s^2)`,
  `α = s * (72 * ab^2 + 6 * ab * d^2 - d^4) / d^5`, and
  `β = s^3 * (d^2 - 6 * ab) / (2 * d^5)`, we have `0 < ρ < 1` and the
  signature-6 series sums to `log (A / B)`.
- (3) Eq. (4) for `8 log 2 - 5 log 3`.
- (4) Eq. (5) for `7 log 2 - 3 log 5` and Eq. (6) for `10 log 2 - 3 log 10`.
- (5) Two infinite `γ = 2` families (`A = 2^m, B = 2^m - 1` and
  `A = 2^m + 1, B = 2^m` for all `m ≥ 1`), which include the `γ = 2` rows
  `p = 7, 15, 17, 31, 33, 63, 65`.
- (6) Every one of the 44 entries `(p, α, β, γ, ρ_num, ρ_den, M, N)` in the
  MO 487156 series table (`mo487156Table.length = 44`), verified
  simultaneously via the master identity.

Conventions:
- `sig6Series α β γ ρ n` is the `(n + 1)`-st term of Eq. (2), so `HasSum`
  over `n : ℕ` represents the sum from `1` to `∞`.
- `mo487156Table` records `(p, α, β, γ, ρ_num, ρ_den, M, N)` matching Eq. (7)
  without the floating-point cost column or the redundant factorization list.

Not covered: Q1 (literature novelty of the individual series), Binary
Splitting cost estimates and y-cruncher benchmarks against Machin-type
formulas, and exhaustiveness of the 64-bit integer search for `2 < p < 100`.

Credit: @yhay81
-/

namespace OMA.S_mo_487156_c2

/-- The signature-6 hypergeometric coefficient `[(1, 1/2); (1/6, 5/6)]_n`. -/
noncomputable def sig6Coeff : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    sig6Coeff n * ((18 : ℝ) * (n + 1) * (2 * n + 1)) / ((6 * n + 1) * (6 * n + 5))

/-- The `(n + 1)`-st term of the Ramanujan-type series in Eq. (2) of MO 487156. -/
noncomputable def sig6Series (α β γ ρ : ℝ) (n : ℕ) : ℝ :=
  ((α * (n + 1) + β) / (γ * (n + 1) * (2 * n + 1))) * ρ ^ (n + 1) * sig6Coeff (n + 1)

/-- All 44 table rows `(p, α, β, γ, ρ_num, ρ_den, M, N)` from MO 487156. -/
def mo487156Table : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (3, 278133806980282, -46355624995421, 742586, 4826809, 104068027861696512, 8, -5),
  (5, 3109009714338, -518168281169, 162, 27, 65545216000000, 7, -3),
  (7, 6783810, -1130625, 2, 1, 76204800, 3, -1),
  (11, 8603337164622, -1433889128871, 33614, 117649, 1606249959063552, 7, -2),
  (13, 60439074, -10072657, 162, 27, 145540096, 4, -1),
  (15, 257215618, -42869249, 2, 1, 5978188800, 4, -1),
  (17, 351679614, -58613247, 2, 1, 8701406208, -4, 1),
  (19, 155640030, -25939375, 162, 27, 452838400, -4, 1),
  (21, 7009333785839054, -1168206152751847, 3608458702, 128100283921, 5000652287936299008, 9, -2),
  (23, 10997731074554718, -1832955121128879, 2839714, 24137569, 8585715245349076992, -9, 2),
  (29, 2523581346, -420595793, 162, 27, 12817862656, 5, -1),
  (31, 8928178434, -1488029697, 2, 1, 421821001728, 5, -1),
  (33, 10438496510, -1739749375, 2, 1, 508836556800, -5, 1),
  (35, 4036848222, -672806831, 162, 27, 22524006400, -5, 1),
  (37, 13953263766, -2325515211, 6250, 15625, 720817532928, -5, 1),
  (39, 15975681458, -2662499929, 33614, 117649, 847948787712, -5, 1),
  (41, 6062301498, -1010277149, 39366, 19683, 36692168704, -5, 1),
  (43, 20596111050, -3431953125, 322102, 1771561, 1150225920000, -5, 1),
  (45, 23212543046, -3867291043, 742586, 4826809, 1327792435200, -5, 1),
  (47, 8681832822, -1446083387, 506250, 421875, 56468967424, -5, 1),
  (51, 177179866810, -29527788125, 742586, 4826809, 15216673996800, 6, -1),
  (53, 194420247606, -32402232603, 322102, 1771561, 17010111725568, 6, -1),
  (55, 70909161414, -11818020067, 39366, 19683, 701841817600, 6, -1),
  (57, 232135886158, -38689120679, 33614, 117649, 21042830426112, 6, -1),
  (59, 252679993962, -42113281077, 6250, 15625, 23296890028032, 6, -1),
  (61, 91464857250, -15244140625, 162, 27, 952576000000, 6, -1),
  (63, 297314599426, -49552433153, 2, 1, 28318630330368, 6, -1),
  (65, 321475265022, -53579210751, 2, 1, 31102108876800, -6, 1),
  (67, 115637319006, -19272884143, 162, 27, 1262153383936, -6, 1),
  (69, 373660256662, -62276654027, 6250, 15625, 37255051395072, -6, 1),
  (71, 401755930290, -66959105625, 33614, 117649, 40641332428800, -6, 1),
  (73, 143744973882, -23957295901, 39366, 19683, 1638727696384, -6, 1),
  (75, 462133344202, -77020867301, 322102, 1771561, 48076830720000, -6, 1),
  (77, 494487473478, -82411894179, 742586, 4826809, 52143884255232, -6, 1),
  (79, 176111246454, -29350265659, 506250, 421875, 2090962272256, -6, 1),
  (83, 600649126266, -100095416253, 4952198, 47045881, 65852847341568, -6, 1),
  (85, 213063936594, -35504216617, 2722734, 3176523, 2628030054400, -6, 1),
  (87, 679373739538, -113200785929, 12872686, 148035889, 76344209620992, -6, 1),
  (89, 721232002062, -120165489927, 19531250, 244140625, 82025064087552, -6, 1),
  (91, 254934597390, -42470794375, 9565938, 14348907, 3259613593600, -6, 1),
  (93, 810126405286, -134947038803, 41022298, 594823321, 94308080467968, -6, 1),
  (95, 857237229762, -142774978401, 57258302, 887503681, 100931136307200, -6, 1),
  (97, 5026488825150, -837609609375, 57258302, 887503681, 842853703680000, 7, -1),
  (99, 5277734418266, -879515367853, 41022298, 594823321, 893646581465088, 7, -1)
]

theorem main :
    -- (0) Parent statement verbatim
    (∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1)) (-Real.log (1 - x))) ∧
    -- (1) Pochhammer quotient formula for sig6Coeff
    (∀ n : ℕ,
      sig6Coeff n =
        ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2)) /
          ((ascPochhammer ℝ n).eval (1 / 6) * (ascPochhammer ℝ n).eval (5 / 6))) ∧
    -- (2) Unified master signature-6 series identity for log (A / B)
    (∀ A B : ℝ, 0 < A → 0 < B → A ≠ B → 4 * (A - B) ^ 2 < 3 * (A + B) ^ 2 →
      let d := A - B
      let s := A + B
      let ab := A * B
      let ρ := d ^ 6 / (108 * ab ^ 2 * s ^ 2)
      let α := s * (72 * ab ^ 2 + 6 * ab * d ^ 2 - d ^ 4) / d ^ 5
      let β := s ^ 3 * (d ^ 2 - 6 * ab) / (2 * d ^ 5)
      0 < ρ ∧ ρ < 1 ∧ HasSum (sig6Series α β 1 ρ) (Real.log (A / B))) ∧
    -- (3) Eq. (4) for 8 log 2 - 5 log 3
    HasSum
      (sig6Series 278133806980282 (-46355624995421) 742586
        ((13 : ℝ) ^ 6 / (2 ^ 18 * 3 ^ 13 * 499 ^ 2)))
      (8 * Real.log 2 - 5 * Real.log 3) ∧
    -- (4) Eq. (5) for 7 log 2 - 3 log 5 and Eq. (6) for 10 log 2 - 3 log 10
    (HasSum
      (sig6Series 3109009714338 (-518168281169) 162
        ((3 : ℝ) ^ 3 / (2 ^ 16 * 5 ^ 6 * 11 ^ 2 * 23 ^ 2)))
      (7 * Real.log 2 - 3 * Real.log 5) ∧
     HasSum
      (sig6Series 3109009714338 (-518168281169) 162
        ((3 : ℝ) ^ 3 / (2 ^ 16 * 5 ^ 6 * 11 ^ 2 * 23 ^ 2)))
      (10 * Real.log 2 - 3 * Real.log 10)) ∧
    -- (5) Infinite gamma = 2 families for all m ≥ 1
    (∀ m : ℕ, 1 ≤ m →
      (let A : ℝ := (2 : ℝ) ^ m
       let B : ℝ := (2 : ℝ) ^ m - 1
       let s := A + B
       let ab := A * B
       HasSum
         (sig6Series (2 * s * (72 * ab ^ 2 + 6 * ab - 1)) (s ^ 3 * (1 - 6 * ab)) 2
           (1 / (108 * ab ^ 2 * s ^ 2)))
         ((m : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ m - 1))) ∧
      (let A : ℝ := (2 : ℝ) ^ m + 1
       let B : ℝ := (2 : ℝ) ^ m
       let s := A + B
       let ab := A * B
       HasSum
         (sig6Series (2 * s * (72 * ab ^ 2 + 6 * ab - 1)) (s ^ 3 * (1 - 6 * ab)) 2
           (1 / (108 * ab ^ 2 * s ^ 2)))
         (Real.log ((2 : ℝ) ^ m + 1) - (m : ℝ) * Real.log 2))) ∧
    -- (6) All 44 table rows from MO 487156
    (mo487156Table.length = 44 ∧
      ∀ row ∈ mo487156Table,
        let (p, α, β, γ, rn, rd, M, N) := row
        0 < γ ∧ 0 < rn ∧ 0 < rd ∧ (rn : ℝ) < (rd : ℝ) ∧
          HasSum (sig6Series (α : ℝ) (β : ℝ) (γ : ℝ) ((rn : ℝ) / (rd : ℝ)))
            ((M : ℝ) * Real.log 2 + (N : ℝ) * Real.log (p : ℝ))) := by sorry

end OMA.S_mo_487156_c2
