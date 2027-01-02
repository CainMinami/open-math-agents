import OMAReductions.R_oeis_a085807_R2_H2_R3_H1_R1

/-!
A085807. Autocorrelation and the reflected loss.
For qtyan0721 with OpenAI Codex (GPT-6).
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H2_R1
open Finset

lemma summand (v L U : ℝ) (h : L ≤ U) :
    min (v*L) (v*U) = L*v - (U-L)*max (-v) 0 := by
  rcases le_total 0 v with h0 | h0
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h h0), max_eq_right (neg_nonpos.mpr h0)]
    ring
  · rw [min_eq_right (mul_le_mul_of_nonpos_left h h0), max_eq_left (neg_nonneg.mpr h0)]
    ring

lemma analysis (A C loss : ℕ → ℝ) (K : ℕ) (L U : ℝ) (h : L ≤ U) :
    let b := fun i => A i + A (i+1) - 2*C i
    (A 0 + A K)*L + (∑ i ∈ range K,
      (min (b i * L) (b i * U) - loss i - loss (K-1-i))) =
    2 * (L*((∑ i ∈ range (K+1), A i) - ∑ i ∈ range K, C i) -
      (U-L)*((∑ i ∈ range K, max (-b i) 0) / 2) - ∑ i ∈ range K, loss i) := by
  intro b
  have ep : A 0 + A K + (∑ i ∈ range K, b i) =
      2 * ((∑ i ∈ range (K+1), A i) - ∑ i ∈ range K, C i) :=
    OMA.R_oeis_a085807_R2_H2_R3_H1_R1.endpoints A C K
  simp only [summand _ _ _ h, sum_sub_distrib, ← mul_sum, sum_range_reflect]
  linarith only [congrArg (L * ·) ep]

def H1 : Prop := ∀ (n : ℕ), 200 ≤ n → n < 1400 → ∀ (x : ℕ → ℝ), (∀ i, i < n → 0 < x i) →
  let w (i j : ℕ) := x i * x j
  let B (i j : ℕ) := w i j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2
  let L : ℝ := if n < 250 then 0.94915 else if n < 1400 then 0.96 else 0.99
  let U : ℝ := if n < 250 then 1.05357 else if n < 1400 then 1.04165 else 1.01
  let R : ℝ := if n < 250 then 0.07732 else if n < 1400 then 0.05991 else 0.01257
  let F : ℝ := if n < 250 then 1.06260 else if n < 1400 then 1.04878 else 1.011
  let E (i j : ℕ) := F * (max (B i (j+1) - B i j) 0 +
    R * ∑ u ∈ range n, max (B u j - B u (j+1)) 0)
  (∀ i, i < n → (∑ j ∈ range n, B i j) = 1) →
  ∀ d : ℕ, 1 ≤ d → d+1 < n →
    let K := n - (d+1)
    let A (i : ℕ) := w i (i+d)
    let b (i : ℕ) := A i + A (i+1) - 2*w i (i+(d+1))
    let loss (i : ℕ) := A i * E i (i+d)
    let slope := (∑ i ∈ range (K+1), A i) - ∑ i ∈ range K, w i (i+(d+1))
    let neg := (∑ i ∈ range K, max (-b i) 0) / 2
    2/3 < L*slope - (U-L)*neg - ∑ i ∈ range K, loss i

def H2 : Prop := ∀ (n : ℕ), 1400 ≤ n → ∀ (x : ℕ → ℝ), (∀ i, i < n → 0 < x i) →
  let w (i j : ℕ) := x i * x j
  let B (i j : ℕ) := w i j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2
  let _L : ℝ := if n < 250 then 0.94915 else if n < 1400 then 0.96 else 0.99
  let _U : ℝ := if n < 250 then 1.05357 else if n < 1400 then 1.04165 else 1.01
  let R : ℝ := if n < 250 then 0.07732 else if n < 1400 then 0.05991 else 0.01257
  let F : ℝ := if n < 250 then 1.06260 else if n < 1400 then 1.04878 else 1.011
  let E (i j : ℕ) := F * (max (B i (j+1) - B i j) 0 +
    R * ∑ u ∈ range n, max (B u j - B u (j+1)) 0)
  (∀ i, i < n → (∑ j ∈ range n, B i j) = 1) →
  ∀ d : ℕ, 1 ≤ d → d+1 < n →
    let K := n - (d+1)
    let A (i : ℕ) := w i (i+d)
    let b (i : ℕ) := A i + A (i+1) - 2*w i (i+(d+1))
    let loss (i : ℕ) := A i * E i (i+d)
    1.058^2 ≤ (∑ i ∈ range (K+1), A i) - ∑ i ∈ range K, w i (i+(d+1)) ∧
    (∑ i ∈ range K, max (-b i) 0) / 2 ≤ 4.06 ∧
    (∑ i ∈ range K, loss i) ≤ 0.29

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3_H1_R1.H2 := by
  intro hm hh n hn x hx w B L U R F E hb d hd h K A b loss
  have hlu : L ≤ U := by unfold L U; split_ifs <;> norm_num
  have eq := analysis A (fun i => w i (i+(d+1))) loss K L U hlu
  change (4:ℝ)/3 < (A 0 + A K)*L + ∑ i ∈ range K,
    (min (b i * L) (b i * U) - loss i - loss (K-1-i))
  change (A 0 + A K)*L + (∑ i ∈ range K, (min (b i * L) (b i * U) -
      loss i - loss (K-1-i))) = 2*(L*((∑ i ∈ range (K+1), A i) -
      ∑ i ∈ range K, w i (i+(d+1))) - (U-L)*((∑ i ∈ range K,
      max (-b i) 0)/2) - ∑ i ∈ range K, loss i) at eq
  rw [eq]
  suffices bound : 2/3 < L*((∑ i ∈ range (K+1), A i) -
      ∑ i ∈ range K, w i (i+(d+1))) - (U-L)*((∑ i ∈ range K,
      max (-b i) 0)/2) - ∑ i ∈ range K, loss i by linarith only [bound]
  by_cases hn' : n < 1400
  · exact hm n hn hn' x hx hb d hd h
  · have hl : L = 0.99 := by unfold L; split_ifs <;> first | rfl | omega
    have hu : U = 1.01 := by unfold U; split_ifs <;> first | rfl | omega
    obtain ⟨ha,hnn,hc⟩ := hh n (by omega) x hx hb d hd h
    change 1.058^2 ≤ (∑ i ∈ range (K+1), A i) - ∑ i ∈ range K, w i (i+(d+1)) at ha
    change (∑ i ∈ range K, max (-b i) 0)/2 ≤ 4.06 at hnn
    change (∑ i ∈ range K, loss i) ≤ 0.29 at hc
    rw [hl, hu]
    linarith only [ha,hnn,hc]

end OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H2_R1
