import OMAReductions.R_Green75_green_75_R1_H2_R1

/-!
# Collinear Discharge, Cardinality Lower Bound (`103 ≤ #X`), and Boundary vs. Interior 102-Rich Line Split for `Green75.green_75.R1.H2.R1.H2`

Unconditionally proves:
1. If all points of `X` lie on the 102-rich line `pq` (`∀ x ∈ X, cross p q x = 0`), then both
   open half-planes are empty, so `imbalance X p q = 0 ≤ 100`, discharging the collinear case.
2. Otherwise, `X` has at least `103` points (`103 ≤ #X`), and by orientation reversal
   `cross q p x = -cross p q x` the 102-rich line can be oriented so that at least one point of
   `X` lies strictly to its left (`∃ x ∈ X, 0 < cross p q x`).

Splits the remaining non-collinear configurations cleanly by the geometry of the oriented
102-rich line into:
- `H1`: convex-hull boundary 102-rich line (`∀ x ∈ X, 0 ≤ cross p q x`);
- `H2`: interior 102-rich line with points strictly on both sides (`∃ y ∈ X, cross p q y < 0`).
-/

namespace OMA.R_Green75_green_75_R1_H2_R1_H2_R2

open Green75 Finset Classical

private lemma cross_swap (p q x : ℝ × ℝ) : cross q p x = -cross p q x := by
  unfold cross
  ring

private lemma imbalance_eq_zero_of_collinear {X : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hcol : ∀ x ∈ X, cross p q x = 0) :
    imbalance X p q = 0 := by
  have hl : leftCount X p q = 0 := by
    unfold leftCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hcol x hx]
    exact lt_irrefl 0
  have hr : rightCount X p q = 0 := by
    unfold rightCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hcol x hx]
    exact lt_irrefl 0
  unfold imbalance
  rw [hl, hr]
  simp

private lemma card_ge_103_of_off_line {X : Finset (ℝ × ℝ)} {p q x₀ : ℝ × ℝ}
    (h102 : 102 ≤ #{x ∈ X | cross p q x = 0}) (hx₀ : x₀ ∈ X) (hne : cross p q x₀ ≠ 0) :
    103 ≤ #X := by
  have hnotmem : x₀ ∉ X.filter (fun x => cross p q x = 0) := by
    simp [hne]
  have hsub : insert x₀ (X.filter (fun x => cross p q x = 0)) ⊆ X := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyf
    · exact hx₀
    · exact (Finset.mem_filter.mp hyf).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem] at hcard
  omega

/-- Non-collinear configurations (`103 ≤ #X`) admitting an oriented convex-hull boundary 102-rich
line (`∀ x ∈ X, 0 ≤ cross p q x`). -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 103 ≤ #X →
    (∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ 102 ≤ #{x ∈ X | cross p q x = 0} ∧
      (∃ x ∈ X, 0 < cross p q x) ∧ (∀ x ∈ X, 0 ≤ cross p q x)) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100

/-- Non-collinear configurations (`103 ≤ #X`) admitting an interior 102-rich line with points
strictly on both sides. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 103 ≤ #X →
    (∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ 102 ≤ #{x ∈ X | cross p q x = 0} ∧
      (∃ x ∈ X, 0 < cross p q x) ∧ (∃ y ∈ X, cross p q y < 0)) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100

theorem main : H1 → H2 → OMA.R_Green75_green_75_R1_H2_R1.H2 := by
  intro h1 h2 X _ ⟨p, hp, q, hq, hpq, h102⟩
  by_cases hcol : ∀ x ∈ X, cross p q x = 0
  · refine ⟨p, hp, q, hq, hpq, ?_⟩
    rw [imbalance_eq_zero_of_collinear hcol]
    norm_num
  · push Not at hcol
    obtain ⟨x₀, hx₀, hne⟩ := hcol
    have hX103 : 103 ≤ #X := card_ge_103_of_off_line h102 hx₀ hne
    by_cases hpos : ∃ x ∈ X, 0 < cross p q x
    · by_cases hneg : ∃ y ∈ X, cross p q y < 0
      · exact h2 X hX103 ⟨p, hp, q, hq, hpq, h102, hpos, hneg⟩
      · push Not at hneg
        exact h1 X hX103 ⟨p, hp, q, hq, hpq, h102, hpos, hneg⟩
    · push Not at hpos
      have hneg₀ : cross p q x₀ < 0 := lt_of_le_of_ne (hpos x₀ hx₀) hne
      have h102' : 102 ≤ #{x ∈ X | cross q p x = 0} := by
        have heq : X.filter (fun x => cross q p x = 0) = X.filter (fun x => cross p q x = 0) := by
          ext x
          simp only [Finset.mem_filter]
          rw [cross_swap, neg_eq_zero]
        rw [heq]
        exact h102
      refine h1 X hX103 ⟨q, hq, p, hp, hpq.symm, h102', ?_, ?_⟩
      · exact ⟨x₀, hx₀, by rw [cross_swap]; linarith⟩
      · intro x hx
        rw [cross_swap]
        linarith [hpos x hx]

end OMA.R_Green75_green_75_R1_H2_R1_H2_R2
