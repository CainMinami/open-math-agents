import OMAReductions.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1

/-!
Coincidences of high-order Lucas sequences. Strict comparison at a
fixed index, followed by an estimate of the loss from doubling,
puts the smaller-order index beyond an exponential cutoff.
The trace is within a uniform interval of its dominant power by
a weighted-average recurrence. Only two real powers remain to separate.
-/

namespace OMA.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a127208 (lucas)

/-- Order and index restrictions before any real estimates. -/
def H1 : Prop := ∀ n m k j : ℕ, 2 ≤ n → n < m → n < k → m < j →
    lucas n k = lucas m j → j < k ∧ 2^n < k

/-- A uniform interval about the dominant power, including index zero. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 1 < x → x < 2 → (2-x)*x^n = 1 →
    ∀ k : ℕ, -1 ≤ (lucas n k : ℝ) - x^k ∧ (lucas n k : ℝ) - x^k ≤ (n:ℝ)-1

/-- Separation beyond the exponential cutoff. -/
def H3 : Prop := ∀ n m k j : ℕ, 150 < n → n ≤ 300 → n < m → m < j → j < k → 2^n < k →
    ∀ x y : ℝ, 19999/10000 ≤ x → x < 2 → (2-x)*x^n = 1 →
      19999/10000 ≤ y → y < 2 → (2-y)*y^m = 1 →
      x^k + n < y^j ∨ y^j + m < x^k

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

theorem main : H1 → H2 → H3 → OMA.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n m k j hn hle _ hn' hm hk hj he
  obtain ⟨hlt,hbig⟩ := h₁ n m k j hn' hm hk hj he
  obtain ⟨x,hx,hx',ex⟩ := root_exists n hn
  obtain ⟨y,hy,hy',ey⟩ := root_exists m (by omega)
  obtain ⟨a,b⟩ := h₂ n hn' x (by linarith) hx' ex k
  obtain ⟨c,d⟩ := h₂ m (by omega) y (by linarith) hy' ey j
  rw [he] at a b
  rcases h₃ n m k j hn hle hm hj hlt hbig x y hx hx' ex hy hy' ey with h|h <;> linarith

end OMA.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1_H1_R1
