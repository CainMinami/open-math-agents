-- corrects: mo-186958-c2
import Mathlib

/-!
# Counting Almost-Standard Young Tableaux

Source: https://mathoverflow.net/questions/186958

For a partition `w = (w 0, ..., w (n - 1))` of `N = ∑ i, w i` with positive parts and a
row index `r : Fin n`, attach one extra box at `(r, w r)` at the right end of row `r`.
An almost-standard Young tableau at row `r` is a bijection from the `N + 1` boxes to
`{0, ..., N}` whose restriction to `w` increases strictly along rows and down columns
and whose added box has a larger entry than the rightmost box `(r, w r - 1)` of row `r`.

The definitions `Cell`, `lastCell`, `Standard`, and `Almost` follow `mo-186958-c2`.
In `mo-186958-c2`, the statement only gave a fiber-counting rewrite summing `N - t a`
over all standard Young tableaux `t` of shape `w`, together with the subtype inequality
against extended tableaux, without giving an explicit formula in terms of `w` and `r` or
simpler known tableau counts.

This statement provides:
1. An explicit closed determinant-integral formula in terms of `w` and `r` alone:
   `(Fintype.card (Almost w a) : ℝ) = ((N + 1)! : ℝ) * ∫ t in (0 : ℝ)..1, (almostMatrix w r t).det`,
   where `almostMatrix w r t` is an explicit `n × n` matrix of polynomials in `t` defined
   directly from `w` and `r`.
2. The exact combinatorial decomposition into standard and skew standard Young tableaux:
   `Fintype.card (Almost w a) = ∑ u ∈ subpartitions w r, Fintype.card (Standard u) * Fintype.card (SkewStandard w u)`,
   summing over all sub-partitions `u ≤ w` with `u r = w r`.
3. The exact comparison with standard Young tableaux of the extended shape `extendRow w r`
   whenever `extendRow w r` is a partition: `Fintype.card (Standard (extendRow w r)) ≤ Fintype.card (Almost w a)`,
   with equality if and only if `r.val = 0` (the first row).
-/

namespace OMA.S_mo_186958_c3

noncomputable section

variable {n : ℕ}

/-- Cells of the Young diagram of row lengths `w`, 0-indexed as `(row, col)`. -/
abbrev Cell (w : Fin n → ℕ) := {x : Fin n × Fin (∑ i, w i) // x.2.val < w x.1}

/-- The rightmost cell `(r, w r - 1)` of row `r`. -/
def lastCell (w : Fin n → ℕ) (r : Fin n) (h : 0 < w r) : Cell w :=
  ⟨(r, ⟨w r - 1, lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos)
    (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))⟩),
    Nat.sub_lt h Nat.one_pos⟩

/-- Standard Young tableaux of shape `w`: bijections from `Cell w` to `Fin (∑ i, w i)`
strictly increasing along rows and down columns. -/
abbrev Standard (w : Fin n → ℕ) :=
  {t : Cell w → Fin (∑ i, w i) // Function.Injective t ∧ StrictMono t}

/-- Cells of the skew Young diagram `w / u`. -/
abbrev SkewCell (w u : Fin n → ℕ) :=
  {x : Fin n × Fin (∑ i, w i) // u x.1 ≤ x.2.val ∧ x.2.val < w x.1}

/-- Standard skew Young tableaux of shape `w / u`. -/
abbrev SkewStandard (w u : Fin n → ℕ) :=
  {t : SkewCell w u → Fin (∑ i, (w i - u i)) // Function.Injective t ∧ StrictMono t}

/-- Almost-standard Young tableaux obtained by attaching a box to the right of `a`.
`q.1` is the label of the added box and `q.2` is the labeling of `Cell w`. -/
abbrev Almost (w : Fin n → ℕ) (a : Cell w) :=
  {q : Fin ((∑ i, w i) + 1) × (Cell w → Fin ((∑ i, w i) + 1)) //
    Function.Injective q.2 ∧ StrictMono q.2 ∧ (∀ x, q.2 x ≠ q.1) ∧ q.2 a < q.1}

/-- The shape obtained by adding one box to the right end of row `r`. -/
def extendRow (w : Fin n → ℕ) (r : Fin n) : Fin n → ℕ :=
  Function.update w r (w r + 1)

/-- All sub-partitions `u` of `w` that contain the rightmost cell of row `r`,
i.e. `Antitone u`, `∀ i, u i ≤ w i`, and `u r = w r`. -/
def subpartitions (w : Fin n → ℕ) (r : Fin n) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => Finset.Iic (w i)).filter fun u => Antitone u ∧ u r = w r

/-- Reciprocal factorial on integers: `(k!)⁻¹` for `k ≥ 0` and `0` for `k < 0`. -/
def invFact (k : ℤ) : ℝ :=
  if 0 ≤ k then ((k.toNat.factorial : ℝ))⁻¹ else 0

/-- The explicit `n × n` matrix of polynomials in `t` whose determinant integrated over `[0, 1]`
and multiplied by `(∑ i, w i + 1)!` counts almost-standard Young tableaux at row `r`. -/
def almostMatrix (w : Fin n → ℕ) (r : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a : Fin n → ℤ := fun k => (w k : ℤ) - k.val
    if i < r then
      ∑ b ∈ Finset.Ioc (a r) (a i),
        invFact (b + j.val) * invFact (a i - b) *
          t ^ (b + j.val).toNat * (1 - t) ^ (a i - b).toNat
    else if i = r then
      invFact (a r + j.val) * t ^ (a r + j.val).toNat
    else
      invFact (a i + j.val)

open Classical in
theorem main : ∀ {n : ℕ} (w : Fin n → ℕ) (_hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n),
    let a := lastCell w r (hp r)
    (Fintype.card (Almost w a) : ℝ) =
      (((∑ i, w i) + 1).factorial : ℝ) * ∫ t in (0 : ℝ)..1, (almostMatrix w r t).det ∧
    Fintype.card (Almost w a) =
      ∑ u ∈ subpartitions w r, Fintype.card (Standard u) * Fintype.card (SkewStandard w u) ∧
    (Antitone (extendRow w r) →
      Fintype.card (Standard (extendRow w r)) ≤ Fintype.card (Almost w a) ∧
      (Fintype.card (Standard (extendRow w r)) = Fintype.card (Almost w a) ↔ r.val = 0)) := by
  sorry

end
end OMA.S_mo_186958_c3
