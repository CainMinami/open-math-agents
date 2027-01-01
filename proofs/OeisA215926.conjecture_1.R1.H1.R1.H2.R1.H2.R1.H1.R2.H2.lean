import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1.R2
-- Credit: @chrisneeley

namespace QED215926

def f (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)

lemma f_nonneg (p : ℕ) : 0 ≤ f p := by
  unfold f
  positivity

lemma f_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ f p := by
  have h : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
  unfold f
  rw [le_div_iff₀ h, one_mul]
  exact_mod_cast (Nat.sub_le p 1)

lemma f_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : f b ≤ f a := by
  have ha' : (0 : ℚ) < ((a - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < a - 1 by omega)
  have hb' : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < b - 1 by omega)
  unfold f
  rw [div_le_div_iff₀ hb' ha']
  have ca : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have cb : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [ca, cb]
  have : (a : ℚ) ≤ b := by exact_mod_cast hab
  nlinarith

def bound (T : ℕ) : List ℕ → ℕ → ℚ
  | [], k => f T ^ k
  | _ :: _, 0 => 1
  | a :: L, k + 1 => max (bound T L (k + 1)) (f a * bound T L k)

lemma upper (T : ℕ) (hT : 2 ≤ T) :
    ∀ (L : List ℕ) (k : ℕ) (S : Finset ℕ),
      S.card ≤ k → (∀ p ∈ S, p ∈ L ∨ T ≤ p) →
      (∏ p ∈ S, f p) ≤ bound T L k := by
  intro L
  induction L with
  | nil =>
    intro k S hk hS
    simp only [bound]
    calc
      (∏ p ∈ S, f p) ≤ ∏ _p ∈ S, f T := by
        apply Finset.prod_le_prod
        · intro p hp; exact f_nonneg p
        · intro p hp
          rcases hS p hp with h | h
          · simp at h
          · exact f_anti hT h
      _ = f T ^ S.card := by simp
      _ ≤ f T ^ k := pow_le_pow_right₀ (f_ge_one hT) hk
  | cons a L ih =>
    intro k S hk hS
    cases k with
    | zero =>
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      simp [bound]
    | succ k =>
      simp only [bound]
      by_cases ha : a ∈ S
      · apply le_trans _ (le_max_right _ _)
        rw [← Finset.mul_prod_erase S f ha]
        apply mul_le_mul_of_nonneg_left _ (f_nonneg a)
        apply ih
        · rw [Finset.card_erase_of_mem ha]
          omega
        · intro p hp
          obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
          rcases hS p hpS with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact (hne h).elim
            · exact Or.inl h
          · exact Or.inr h
      · apply le_trans _ (le_max_left _ _)
        apply ih (k + 1) S hk
        intro p hp
        rcases hS p hp with h | h
        · rcases List.mem_cons.mp h with h | h
          · subst p; exact (ha hp).elim
          · exact Or.inl h
        · exact Or.inr h

lemma primes_small (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31] ∨ 37 ≤ p := by
  by_cases h : 37 ≤ p
  · exact Or.inr h
  · left
    interval_cases p <;> norm_num at hp <;> norm_num

end QED215926

open QED215926 in
theorem OMA.solution :
    OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro S hcard hS hprod
  change 2 ≤ ∏ p ∈ S, f p at hprod
  have small := fun p (hp : p ∈ S) => primes_small p (hS p hp).1 (hS p hp).2
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    have hu := upper 23 (by norm_num) [5, 7, 11, 13, 17, 19] 6 S (by omega) (by
      intro p hp
      by_cases ht : 23 ≤ p
      · exact Or.inr ht
      · left
        rcases small p hp with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          omega
        · exact (ht (by omega)).elim)
    have hb : bound 23 [5, 7, 11, 13, 17, 19] 6 < 2 := by
      norm_num [bound, f, max_def]
    linarith
  · by_contra hn
    have hu := upper 37 (by norm_num) [7, 11, 13, 17, 19, 23, 29, 31] 9 S hcard (by
      intro p hp
      rcases small p hp with h | h
      · left
        have hne : p ≠ 5 := by rintro rfl; exact hn hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        omega
      · exact Or.inr h)
    have hb : bound 37 [7, 11, 13, 17, 19, 23, 29, 31] 9 < 2 := by
      norm_num [bound, f, max_def]
    linarith
  · by_contra hn
    have hu := upper 37 (by norm_num) [5, 11, 13, 17, 19, 23, 29, 31] 9 S hcard (by
      intro p hp
      rcases small p hp with h | h
      · left
        have hne : p ≠ 7 := by rintro rfl; exact hn hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        omega
      · exact Or.inr h)
    have hb : bound 37 [5, 11, 13, 17, 19, 23, 29, 31] 9 < 2 := by
      norm_num [bound, f, max_def]
    linarith
