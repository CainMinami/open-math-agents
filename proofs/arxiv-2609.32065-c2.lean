import OMAStatements.S_arxiv_2609_32065_c2
import Mathlib

/-
Route: field identities for T; T is injective on sets avoiding v squared, so products over
the image T(S) or R(T(S)) reindex; the reflection of each factor x squared minus a is minus a
times (x squared minus 1/a), and reflection is multiplicative under degree bounds.
-/

namespace L3KC32065

open Polynomial OMA.S_arxiv_2609_32065_c2

variable {K : Type} [Field K] [DecidableEq K]

theorem T_invol (v a : K) (hv : v ^ 4 ≠ 1) (ha : a ≠ v ^ 2) :
    T v a ≠ v ^ 2 ∧ T v (T v a) = a := by
  have hd : a - v ^ 2 ≠ 0 := sub_ne_zero.mpr ha
  have hv' : v ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hv
  have hTa : T v a - v ^ 2 = (v ^ 4 - 1) / (a - v ^ 2) := by
    unfold T; field_simp; ring
  have hne : T v a - v ^ 2 ≠ 0 := by rw [hTa]; exact div_ne_zero hv' hd
  refine ⟨sub_ne_zero.mp hne, ?_⟩
  have h2 : T v (T v a) = (v ^ 2 * T v a - 1) / (T v a - v ^ 2) := rfl
  rw [h2, hTa]
  have hnum : v ^ 2 * T v a - 1 = a * (v ^ 4 - 1) / (a - v ^ 2) := by
    unfold T; field_simp; ring
  rw [hnum]
  field_simp

theorem RT_comm (v a : K) (ha : a ≠ 0) : R (T v a) = T v (R a) := by
  unfold R T
  rw [inv_div]
  have h1 : v ^ 2 * a⁻¹ - 1 = (v ^ 2 - a) / a := by field_simp
  have h2 : a⁻¹ - v ^ 2 = (1 - v ^ 2 * a) / a := by field_simp
  rw [h1, h2, div_div_div_cancel_right₀ ha]
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

theorem T_inj (v : K) (hv : v ^ 4 ≠ 1) (S : Finset K) (hS : ∀ a ∈ S, a ≠ v ^ 2) :
    Set.InjOn (T v) S := by
  intro a ha b hb hab
  have h1 := (T_invol v a hv (hS a ha)).2
  have h2 := (T_invol v b hv (hS b hb)).2
  rw [← h1, ← h2, hab]

theorem part_T (v : K) (hv : v ^ 4 ≠ 1) (S : Finset K) (hS : ∀ a ∈ S, a ≠ v ^ 2)
    (himg : S.image (T v) = S) : kS' v S = kS S := by
  unfold kS' kS
  have := Finset.prod_image (f := fun b => (X ^ 2 - C b : K[X])) (T_inj v hv S hS)
  rw [himg] at this
  exact this.symm

theorem natDeg_kS (S : Finset K) : (kS S).natDegree ≤ 2 * S.card := by
  unfold kS
  calc (∏ a ∈ S, (X ^ 2 - C a : K[X])).natDegree
      ≤ ∑ a ∈ S, (X ^ 2 - C a : K[X]).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _a ∈ S, 2 := Finset.sum_le_sum fun a _ => by
        rw [natDegree_X_pow_sub_C]
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem reflect_factor (a : K) (ha : a ≠ 0) :
    reflect 2 (X ^ 2 - C a : K[X]) = C (-a) * (X ^ 2 - C a⁻¹) := by
  rw [reflect_sub, reflect_monomial, reflect_C, revAt_le (le_refl 2), Nat.sub_self, pow_zero]
  rw [mul_sub, ← C_mul, show -a * a⁻¹ = -1 by field_simp, C_neg, C_neg, map_one]
  ring

theorem reflect_kS (S : Finset K) (hS : ∀ a ∈ S, a ≠ 0) :
    reflect (2 * S.card) (kS S) = C (∏ a ∈ S, (-a)) * ∏ a ∈ S, (X ^ 2 - C a⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [kS]
  | insert a S haS ih =>
    have ha : a ≠ 0 := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ b ∈ S, b ≠ 0 := fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have hk : kS (insert a S) = (X ^ 2 - C a) * kS S := by
      unfold kS; rw [Finset.prod_insert haS]
    rw [hk, Finset.card_insert_of_notMem haS, show 2 * (S.card + 1) = 2 + 2 * S.card by ring,
      reflect_mul _ _ (by rw [natDegree_X_pow_sub_C]) (natDeg_kS S), reflect_factor a ha,
      ih hS', Finset.prod_insert haS, Finset.prod_insert haS, C_mul]
    ring

theorem part_RT (v : K) (hv : v ^ 4 ≠ 1) (S : Finset K) (hS : ∀ a ∈ S, a ≠ 0 ∧ a ≠ v ^ 2)
    (himg : S.image (fun a => R (T v a)) = S) :
    reflect (2 * S.card) (kS S) = C (∏ a ∈ S, (-a)) * kS' v S := by
  rw [reflect_kS S fun a ha => (hS a ha).1]
  congr 1
  have hinj : Set.InjOn (fun a => R (T v a)) S := by
    intro a ha b hb hab
    have : T v a = T v b := inv_injective hab
    exact T_inj v hv S (fun c hc => (hS c hc).2) ha hb this
  have := Finset.prod_image (f := fun b => (X ^ 2 - C b⁻¹ : K[X])) hinj
  rw [himg] at this
  rw [this]
  unfold kS' R
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [inv_inv]

end L3KC32065

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065_c2.main := by
  intro K _ _ v hv
  exact ⟨fun a ha => L3KC32065.T_invol v a hv ha, fun a ha => L3KC32065.RT_comm v a ha,
    fun S hS himg => L3KC32065.part_T v hv S hS himg,
    fun S hS himg => L3KC32065.part_RT v hv S hS himg⟩
