import OMAReductions.R_OeisA247824_conjecture_1_R1_H2_R1_H2_R1
import Mathlib

/-! A base determines the slope uniquely for each fixed exponent. -/

open ArithmeticFunction Finset

open scoped Classical in
theorem power_fiber (x : ℕ → ℕ) (p n : ℕ)
    (h : ∀ k, 0 < x k → x k + p = 2 * (Nat.primeCounting' (x k) + 1 + n) * k)
    (b : ℕ → ℕ)
    (hb : ∀ e : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧
      2 * (Nat.primeCounting' (q^(e+2)) + 1 + n) ∣ q^(e+2) + p) → S.card ≤ b e)
    (e T N : ℕ) :
    ((Ico T N).filter (fun k => ∃ q : ℕ, q.Prime ∧ x k = q^(e+2))).card ≤ b e := by
  classical
  let D := (Ico T N).filter (fun k => ∃ q : ℕ, q.Prime ∧ x k = q^(e+2))
  have ex : ∀ k ∈ D, ∃ q : ℕ, q.Prime ∧ x k = q^(e+2) :=
    fun _ hk => (mem_filter.mp hk).2
  choose! f hf he using ex
  have pos (k : ℕ) (hk : k ∈ D) : 0 < x k := by
    rw [he k hk]
    exact pow_pos (hf k hk).pos _
  have hi : Set.InjOn f D := by
    intro i hi j hj hij
    have same : x i = x j := by rw [he i hi, he j hj, hij]
    have h1 := h i (pos i hi)
    rw [same, h j (pos j hj)] at h1
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h1).symm
  change D.card ≤ _
  rw [← card_image_of_injOn hi]
  apply hb
  intro q hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  refine ⟨hf k hk, k, ?_⟩
  rw [← he k hk]
  exact h k (pos k hk)

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H2_R1.H1 := power_fiber
