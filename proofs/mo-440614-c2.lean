import OMAStatements.S_mo_440614_c2

open OMA.S_mo_440614_c2
namespace Holonomic
noncomputable section
variable {K : Type} [Field K] {d : ℕ} (q : Polynomial K) (p : Fin d → Polynomial K)

lemma localStep (a c : ℕ → K) (n : ℕ) (h : ∀ m < n, a m = c m) :
    step q p a n = step q p c n := by
  unfold step
  split
  · rfl
  · have ht : tail p a n = tail p c n := by
      unfold tail
      apply Finset.sum_congr rfl
      intro i _
      rw [h _ (by have := i.isLt; omega : n - (i.val + 1) < n)]
    rw [ht]

lemma addStep (a c : ℕ → K) :
    step q p (a + c) = step q p a + step q p c := by
  funext n
  simp only [Pi.add_apply, step, tail, mul_add, Finset.sum_add_distrib]
  split <;> simp [add_div, add_comm]

def partialSum (s : ℕ → K) (r : ℕ) : ℕ → K :=
  ∑ j ∈ Finset.range r, (step q p)^[j] s

lemma expandSum (s : ℕ → K) (r : ℕ) :
    partialSum q p s (r + 1) = s + step q p (partialSum q p s r) := by
  induction r with
  | zero =>
    funext n
    simp [partialSum, step, tail]
  | succ r ih =>
    have aux (k : ℕ) : partialSum q p s (k+1) =
        partialSum q p s k + (step q p)^[k] s := Finset.sum_range_succ _ _
    rw [aux (r+1), Function.iterate_succ_apply']
    conv_rhs => rw [aux r, addStep, ← add_assoc]
    rw [ih]

lemma stabilize (s : ℕ → K) (r n : ℕ) (hn : n < r) :
    partialSum q p s r n = partialSum q p s (n+1) n := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [expandSum, expandSum q p s n, Pi.add_apply, Pi.add_apply]
      congr 1
      apply localStep
      intro m hm
      exact (ih m hm r (by omega)).trans (ih m hm n hm).symm

lemma fixed (b : ℕ → K) (n : ℕ) :
    series q p b n = seed q d b n + step q p (series q p b) n := by
  have e (m : ℕ) : series q p b m = partialSum q p (seed q d b) (m+1) m := by
    simp [series, partialSum, Finset.sum_apply]
  rw [e, expandSum, Pi.add_apply]
  congr 1
  apply localStep
  intro m hm
  rw [e]
  exact stabilize q p _ n m hm

end
end Holonomic

open Holonomic

theorem OMA.solution : type_of% @OMA.S_mo_440614_c2.main := by
  intro K inst d q p a
  constructor
  · intro ha
    have eq : a = series q p a := by
      funext n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [fixed, ← localStep q p a _ n ih]
        by_cases hd : n < d
        · simp [seed, step, hd]
        by_cases hz : q.eval (n : K) = 0
        · simp [seed, step, hz]
        simp only [seed, step, hd, hz, or_self, if_false, zero_add]
        apply (eq_div_iff hz).2
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left (ha n (le_of_not_gt hd))
    refine ⟨a, eq, ?_⟩
    intro n hd hz
    rw [← eq]
    simpa [hz] using ha n hd
  · rintro ⟨b, rfl, hb⟩ n hd
    by_cases hz : q.eval (n : K) = 0
    · simp [hz, hb n hd hz]
    rw [fixed q p b n]
    simp [seed, step, not_lt.mpr hd, hz, mul_div_cancel₀]
