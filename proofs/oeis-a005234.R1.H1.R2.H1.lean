import OMAReductions.R_oeis_a005234_R1_H1_R2
import Mathlib

open Finset Real
open scoped ArithmeticFunction

namespace OMA.P_A005234_weights

lemma reciprocal (s : Finset ℕ) (h : ∀ i ∈ s, 2 ≤ i) :
    (∑ i ∈ s, (1 : ℝ) / (i:ℝ)^2) ≤ 2/3 := by
  let F (i : ℕ) : ℝ := 2 / (2*(i:ℝ)-1)
  have major (i : ℕ) (hi : 2 ≤ i) : 1/(i:ℝ)^2 ≤ F i - F (i+1) := by
    have h2 : (2:ℝ) ≤ i := by exact_mod_cast hi
    have hp : 0 < (i:ℝ) := by linarith
    have ha : 0 < 2*(i:ℝ)-1 := by linarith
    have hb : 0 < 2*((i:ℝ)+1)-1 := by linarith
    unfold F
    rw [Nat.cast_add,Nat.cast_one]
    rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (mul_pos ha hb)]
    nlinarith
  have aux (n : ℕ) (hn : 2 ≤ n) :
      (∑ i ∈ Ico 2 n, (1:ℝ)/(i:ℝ)^2) ≤ 2/3 - F n := by
    induction n,hn using Nat.le_induction with
    | base => norm_num [F]
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn]
      linarith [major n hn]
  let N := s.sup id + 2
  have sub : s ⊆ Ico 2 N := by
    intro i hi
    have hle : i ≤ s.sup id := le_sup (f:=id) hi
    exact mem_Ico.mpr ⟨h i hi,by unfold N; omega⟩
  have hn : 2 ≤ N := by unfold N; omega
  have pos : 0 ≤ F N := by
    have hh : (2:ℝ) ≤ N := by exact_mod_cast hn
    exact div_nonneg (by norm_num) (by linarith)
  exact (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans
    ((aux N hn).trans (sub_le_self _ pos))

lemma separate {P W k x y : ℕ} (hh : W^2 ≤ P) (hk : 2 ≤ k)
    (hx : P < x^k) (hy : y^k ≤ P+W) : y ≤ x := by
  by_contra! h
  have hp : 0 < x := by
    by_contra! hz
    rw [show x = 0 by omega, zero_pow (by omega)] at hx
    omega
  have hlarge : W < x^(k-1) := by
    by_contra! hu
    have h1 := Nat.pow_le_pow_right hp (show k ≤ (k-1)*2 by omega)
    rw [pow_mul] at h1
    exact hx.not_ge (h1.trans ((Nat.pow_le_pow_left hu 2).trans hh))
  have hz := Nat.mul_le_mul (Nat.pow_le_pow_left h.le (k-1)) (show x+1 ≤ y by omega)
  have he (a : ℕ) : a^(k-1)*a = a^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [mul_add,he,he,mul_one] at hz
  omega

lemma mass (P W : ℕ) (s : Finset ℕ) (hh : W^2 ≤ P)
    (hs : ∀ i ∈ s, P < i ∧ i ≤ P+W ∧ ¬ i.Prime) :
    (∑ i ∈ s, (Λ i)^2) ≤ (2/3:ℝ) * (Real.log (↑(P+W) : ℝ))^2 := by
  let t := s.filter IsPrimePow
  let f (i : ℕ) := i.factorization i.minFac
  have eq (i : ℕ) (hi : i ∈ t) : i.minFac ^ f i = i :=
    (mem_filter.mp hi).2.minFac_pow_factorization_eq
  have h2 (i : ℕ) (hi : i ∈ t) : 2 ≤ f i := by
    have hi' := (mem_filter.mp hi).2
    have hnp := (hs i (mem_filter.mp hi).1).2.2
    have he := eq i hi
    by_contra! h
    rcases (show f i = 0 ∨ f i = 1 by omega) with h0|h1
    · rw [h0,pow_zero] at he
      exact hi'.ne_one he.symm
    · rw [h1,pow_one] at he
      exact hnp (he ▸ Nat.minFac_prime hi'.ne_one)
  have ord (i j : ℕ) (hi : i ∈ t) (hj : j ∈ t) (e : f i = f j) : j ≤ i := by
    have h1 := (hs i (mem_filter.mp hi).1).1
    have h3 := (hs j (mem_filter.mp hj).1).2.1
    have hj' := eq j hj
    rw [← e] at hj'
    have hv : j.minFac ≤ i.minFac :=
      separate hh (h2 i hi) ((eq i hi).symm ▸ h1) (by rwa [hj'])
    exact (le_of_eq hj'.symm).trans ((Nat.pow_le_pow_left hv _).trans_eq (eq i hi))
  have hinj : Set.InjOn f ↑t := fun i hi j hj e =>
    le_antisymm (ord j i hj hi e.symm) (ord i j hi hj e)
  let L := Real.log (↑(P+W) : ℝ)
  have small (i : ℕ) (hi : i ∈ t) : (Λ i)^2 ≤ 1/(f i:ℝ)^2 * L^2 := by
    have hp := (mem_filter.mp hi).2
    have hval : (f i:ℝ) * Λ i = Real.log (i : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply,if_pos hp,← Real.log_pow,← Nat.cast_pow,eq i hi]
    obtain ⟨hlo,hhi,_⟩ := hs i (mem_filter.mp hi).1
    have hi0 : 0 < i := by omega
    have hb : Real.log (i : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hhi)
    have hl := Real.log_nonneg (show 1 ≤ (i : ℝ) by exact_mod_cast (show 1 ≤ i by omega))
    have hn : 0 < f i := lt_of_lt_of_le (by decide : 0 < 2) (h2 i hi)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm,← mul_pow,hval]
    exact pow_le_pow_left₀ hl hb 2
  calc
    _ = ∑ i ∈ t, (Λ i)^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi h
      have hp : ¬IsPrimePow i := fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
      norm_num
    _ ≤ ∑ i ∈ t, 1/(f i:ℝ)^2 * L^2 := sum_le_sum small
    _ = (∑ j ∈ t.image f, 1/(j:ℝ)^2) * L^2 := by rw [← sum_mul,sum_image hinj]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
      apply reciprocal
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact h2 i hi


end OMA.P_A005234_weights

theorem OMA.solution : OMA.R_oeis_a005234_R1_H1_R2.H1 := by
  exact OMA.P_A005234_weights.mass

