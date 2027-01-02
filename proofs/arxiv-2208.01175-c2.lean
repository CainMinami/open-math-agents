import OMAStatements.S_arxiv_2208_01175_c2
import Mathlib

namespace PfPlabic
open LaurentPolynomial OMA.S_arxiv_2208_01175_c2

/-- Leading coefficients. -/
noncomputable def lead (z : ℝ) : ℕ → ℝ
  | 0 => z⁻¹
  | 1 => 1
  | k + 2 => lead z k + z * lead z (k + 1)

section count
variable {K : Type} [Field K] [Fintype K]
open Classical

def Good (n : ℕ) (p : (Fin (n + 2) → K) × (Fin n → K)) : Prop := p.1 (Fin.last (n + 1)) ≠ 0 ∧
    ∀ i : Fin n, p.1 i.succ.castSucc * p.2 i = p.1 i.castSucc.castSucc + p.1 i.succ.succ

/-- Sum over the solutions of a weight of the first two coordinates. -/
noncomputable def W (n : ℕ) (f : K → K → ℝ) : ℝ := ∑ p with Good n p, f (p.1 0) (p.1 1)

/-- Split off the first equation. -/
lemma W_succ (n : ℕ) (f : K → K → ℝ) :
    W (n + 1) f = W n (fun c d => if c = 0 then Fintype.card K * f (-d) 0 else ∑ u, f u c) := by
  have h (m : ℕ) (g : (Fin (m + 1) → K) → ℝ) : ∑ x, g x = ∑ c, ∑ t, g (Fin.cons c t) := by
    rw [← (Fin.consEquiv fun _ => K).sum_comp, Fintype.sum_prod_type]; rfl
  have g (a y : K) (x : Fin (n + 2) → K) (x' : Fin n → K) :
      Good (n + 1) (Fin.cons a x, Fin.cons y x') ↔ x 0 * y = a + x 1 ∧ Good n (x, x') :=
    (and_congr_right' Fin.forall_fin_succ).trans and_left_comm
  simp only [W, Finset.sum_filter, Fintype.sum_prod_type, h (n + 2), h n]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hg : Good n (x, x') <;> simp [g, hg]
  split_ifs with h
  · simp [h, eq_comm (a := (0 : K)), ← eq_neg_iff_add_eq_zero]
  · simp [← eq_inv_mul_iff_mul_eq₀ h]

lemma W_card (s : ℝ) (hz : s - s⁻¹ ≠ 0) (hzs : (s - s⁻¹) * s = Fintype.card K - 1)
    (hsq : s ^ 2 = Fintype.card K) (n : ℕ) : ∀ a : K, a ≠ 0 →
    W n (fun u _ => if u = a then 1 else 0) = (s - s⁻¹) * s ^ (n + 1) * lead (s - s⁻¹) (n + 1) ∧
    W n (fun u v => if u = 0 ∧ v = a then 1 else 0) = (s - s⁻¹) * s ^ n * lead (s - s⁻¹) n := by
  induction n with
  | zero =>
    intro a ha
    have h (f : K → K → ℝ) : W 0 f = ∑ c, ∑ d ∈ Finset.univ.erase 0, f c d := by
      rw [W, Finset.sum_filter, Fintype.sum_prod_type, ← (finTwoArrowEquiv K).symm.sum_comp, Fintype.sum_prod_type]
      simp [Good, Finset.sum_ite, Finset.filter_ne']
    constructor
    · rw [h, Finset.sum_comm]
      simp [lead, hzs, Nat.cast_pred Fintype.card_pos]
    · simp [h, lead, hz, ha, ite_and]
  | succ n ih =>
    intro a ha
    constructor
    · have e : W (n + 1) (fun u _ => if u = a then 1 else 0) =
          ∑ c ∈ Finset.univ.erase (0 : K), W n (fun u _ => if u = c then 1 else 0)
            + Fintype.card K * W n (fun u v => if u = 0 ∧ v = -a then 1 else 0) := by
        rw [W_succ]
        simp only [W]
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [ite_and, neg_eq_iff_eq_neg]
        split_ifs <;> simp [*]
      rw [e, Finset.sum_congr rfl fun c hc => (ih c (Finset.ne_of_mem_erase hc)).1, (ih _ (neg_ne_zero.2 ha)).2]
      simp [lead, Nat.cast_pred Fintype.card_pos]
      rw [← hzs, ← hsq]
      ring
    · rw [W_succ, ← (ih a ha).1]
      congr 1
      funext c d
      simp [ite_and, ha.symm]
      rintro rfl; exact ha.symm

end count

lemma coeff_T_mul (m j : ℤ) (f : ℝ[T;T⁻¹]) : (T m * f).coeff j = f.coeff (j - m) :=
  (AddMonoidAlgebra.coeff_single_mul_apply f 1 m j).trans (by rw [one_mul, neg_add_eq_sub])

lemma coeff_C_mul (c : ℝ) (j : ℤ) (f : ℝ[T;T⁻¹]) : (C c * f).coeff j = c * f.coeff j := by
  rw [← smul_eq_C_mul]; rfl

lemma lead_pos (z : ℝ) (hz : 0 < z) : ∀ k, 0 < lead z k
  | 0 => inv_pos.2 hz
  | 1 => one_pos
  | k + 2 => add_pos (lead_pos z hz k) (mul_pos hz (lead_pos z hz (k + 1)))

lemma top (z : ℝ) (hz : 0 < z) (k : ℕ) : IsTop (homfly z k) (1 - k) (lead z k) := by
  have key : ∀ j : ℤ, 1 - k ≤ j → (homfly z k).coeff j = if j = 1 - k then lead z k else 0 := by
    induction k using Nat.twoStepInduction with
    | more k h1 h2 =>
      intro j hj
      push_cast at hj h2 ⊢
      rw [homfly, lead, coeff_T_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul, coeff_C_mul,
        h1 _ (by omega), h2 _ (by omega)]
      split_ifs <;> first | (exfalso; omega) | simp
    | _ =>
      intro j hj
      have : -1 ≠ j := by omega
      simp [homfly, lead, coeff_C_mul, ← T_zero, this, eq_comm]
  exact ⟨by simp [key], (lead_pos z hz k).ne', fun j hj => by rw [key j hj.le, if_neg hj.ne']⟩

end PfPlabic

open LaurentPolynomial OMA.S_arxiv_2208_01175_c2 PfPlabic in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175_c2.main := by
  constructor
  · intro z _ k
    have h : (T 1 * T (-1) : ℝ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
    rw [homfly]
    linear_combination (T (-1) * homfly z k + C z * homfly z (k + 1)) * h
  · intro K _ _ n q s hq hs hsq
    classical
    subst hq
    have hq1 : (1 : ℝ) < Fintype.card K := mod_cast Fintype.one_lt_card
    have hs1 : 1 < s := by nlinarith
    have hz : 0 < s - s⁻¹ := sub_pos.2 ((inv_lt_one_of_one_lt₀ hs1).trans hs1)
    have hzs : (s - s⁻¹) * s = Fintype.card K - 1 := by rw [← hsq]; field_simp
    refine ⟨_, _, top _ hz (n + 1), ?_⟩
    have hc : (Nat.card (Points K n) : ℝ) = (s - s⁻¹) * s ^ (n + 1) * lead (s - s⁻¹) (n + 1) := by
      rw [← (W_card s hz.ne' hzs hsq n (1 : K) one_ne_zero).1, W, Finset.sum_boole, Finset.filter_filter]
      exact congrArg _ (Nat.subtype_card _ fun p => by simp [Good, and_comm])
    rw [hc, pow_succ', ← mul_assoc, hzs, mul_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.2 hq1.ne')]
    congr 1
    simp
