import OMAReductions.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1

/-!
A dominant root formulation for large orders. Iterating the exact
doubling defect excludes a long initial range uniformly. For the rest
the only Diophantine input is separation for a single algebraic power.
The rounding estimate can be obtained by a positive moving average.
-/

open OMA.S_oeis_a124168
namespace OMA.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- A uniform strict bracket from the doubling defect. -/
def H1 : Prop := ∀ m r : ℕ, 2 ≤ m → m ≤ r → 2*r < 2^m →
    2^r < 2 * nb m (m+r) ∧ nb m (m+r) < 2^r

/-- Uniform nearest integer estimate at the real dominant root. -/
def H2 : Prop := ∀ m : ℕ, 150 < m → m ≤ 300 →
    ∀ x : ℝ, 19999/10000 ≤ x → x < 2 → (2-x)*x^m = 1 →
    let c := (x-1)*x / (x - (m : ℝ)*(2-x))
    ∀ r : ℕ, |(nb m (m+r) : ℝ) - c*x^r| < 1/2

/-- Algebraic separation beyond the exponential threshold. -/
def H3 : Prop := ∀ m : ℕ, 150 < m → m ≤ 300 →
    ∀ x : ℝ, 19999/10000 ≤ x → x < 2 → (2-x)*x^m = 1 →
    let c := (x-1)*x / (x - (m : ℝ)*(2-x))
    ∀ r e : ℕ, 2^m ≤ 2*r → 1/2 ≤ |(2:ℝ)^e - c*x^r|

lemma root_exists (m : ℕ) (hm : 150 < m) :
    ∃ x : ℝ, 19999/10000 ≤ x ∧ x < 2 ∧ (2-x)*x^m = 1 := by
  let t : ℝ := 19999/10000
  let f : ℝ → ℝ := fun x => (2-x)*x^m
  have hle : t ≤ 2 := by unfold t; norm_num
  have low : 1 ≤ f t := by
    have he : (10000:ℝ) ≤ t^m := calc
      _ ≤ (3/2:ℝ)^32 := by norm_num
      _ ≤ t^32 := pow_le_pow_left₀ (by norm_num) (by unfold t; norm_num) _
      _ ≤ t^m := pow_le_pow_right₀ (by unfold t; norm_num) (by omega)
    unfold f
    rw [show 2-t = 1/10000 by unfold t; norm_num]
    linarith
  have high : f 2 ≤ 1 := by simp [f]
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc' hle
    (show ContinuousOn f (Set.Icc t 2) by unfold f; fun_prop) (show 1 ∈ Set.Icc (f 2) (f t) from ⟨high,low⟩)
  exact ⟨x,hx.1,lt_of_le_of_ne hx.2 (by rintro rfl; norm_num [f] at ex),ex⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro bound round sep m r e hm hu _ h2 hr he
  exfalso
  by_cases h : 2*r < 2^m
  · obtain ⟨lo,hi⟩ := bound m r h2 hr h
    rw [he] at lo hi
    have el : e < r := by
      by_contra! H
      exact hi.not_ge (Nat.pow_le_pow_right (by decide) H)
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ r by omega)
    rw [pow_succ] at pow
    omega
  obtain ⟨x,hx,hx',eq⟩ := root_exists m hm
  have hb := round m hm hu x hx hx' eq r
  rw [he] at hb
  push_cast at hb
  exact (not_le.mpr hb) (sep m hm hu x hx hx' eq r e (by omega))

end OMA.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1_H1_R1
