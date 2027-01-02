import OMAReductions.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a080735 Finset Filter Topology
namespace OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Sampling just the visits to primes suffices. The sampled orbit
starts at two, and each gap is the least nonnegative admissible jump. -/
def H1 : Prop :=
  ∀ x : ℕ, ∃ p g : ℕ → ℕ, p 0 = 2 ∧
    (∀ j, p (j+1) = x*p j + g j) ∧
    (∀ j, IsLeast {d : ℕ | (x*p j+d).Prime} (g j)) ∧
    ∀ M : ℝ, Tendsto (fun j : ℕ => (j:ℝ)^2 /
      ((2 + j + ∑ i ∈ range j, g i : ℕ) : ℝ)) atTop (𝓝 M) →
    Tendsto (fun n : ℕ => (((Ico 1 n).filter (fun k => (a x 1 k).Prime)).card : ℝ) /
      Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt M))

/-- A quadratic version of Stolz's lemma. Additive errors in the
initial segment disappear after division by the square. -/
def H2 : Prop :=
  ∀ (F : ℕ → ℝ) (L : ℝ),
    Tendsto (fun n : ℕ => (F (n+1)-F n)/(2*(n:ℝ)+1)) atTop (𝓝 L) →
    Tendsto (fun n : ℕ => F n/(n:ℝ)^2) atTop (𝓝 L)

/-- Recover the inverse time statistic from the mean of the
individual normalized jumps by summation by parts. -/
def H3 : Prop :=
  ∀ (g : ℕ → ℕ) (C : ℝ), 0 < C →
    let S (n : ℕ) := ∑ i ∈ range n, (g i : ℝ)/((i:ℝ)+1)
    Tendsto (fun n : ℕ => S n/(n:ℝ)) atTop (𝓝 C) →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, S i)/(n:ℝ)^2) atTop (𝓝 (C/2)) →
    Tendsto (fun n : ℕ => (n:ℝ)^2 /
      ((2 + n + ∑ i ∈ range n, g i : ℕ) : ℝ)) atTop (𝓝 (C/2)⁻¹)

/-- Remaining prime-gap question. The single-step jumps are measured
in units of their visit index, without reference to the original
sequence or its count of visits. -/
def H4 : Prop :=
  ∀ x ∈ Icc (2:ℕ) 77, ∀ p g : ℕ → ℕ, p 0 = 2 →
    (∀ j, p (j+1) = x*p j + g j) →
    (∀ j, IsLeast {d : ℕ | (x*p j+d).Prime} (g j)) →
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, (g i : ℝ)/((i:ℝ)+1))/(n:ℝ)) atTop (𝓝 C)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro visits quad parts law x lo hi
  obtain ⟨p,g,p0,step,least,reduce⟩ := visits x
  obtain ⟨C,pos,avg⟩ := law x (mem_Icc.mpr ⟨lo,hi⟩) p g p0 step least
  let S (n : ℕ) := ∑ i ∈ range n, (g i : ℝ)/((i:ℝ)+1)
  change Tendsto (fun n : ℕ => S n/(n:ℝ)) atTop (𝓝 C) at avg
  refine ⟨_,reduce _ (parts g C pos avg (quad (fun n => ∑ i ∈ range n, S i) (C/2) ?_))⟩
  have no : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have denom : Tendsto (fun n : ℕ => 2+1/(n:ℝ)) atTop (𝓝 2) := by
    simpa only [add_zero] using no.const_add 2
  refine (avg.div denom (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  rw [sum_range_succ,add_sub_cancel_left]
  have nz : (n:ℝ) ≠ 0 := by positivity
  field_simp

end OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1

