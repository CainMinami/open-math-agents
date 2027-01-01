import OMAStatements.S_mo_150688_c2
import Mathlib

/-!
Proof. The number of x ∈ [−T, T]^k with sum 0 is the coefficient of X^(kT) in (1 + X + … + X^(2T))^k = (1 − X^(2T+1))^k (1 − X)^(−k). For two
different non-empty sets I, J the two conditions fix two coordinates, so both hold with probability at most 1/(2T+1)². The rest is the
Bonferroni inequality.
-/

namespace OMA.MO150688

open OMA.S_mo_150688_c2 Finset

noncomputable abbrev Cu (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Icc (-(T : ℤ)) T

lemma card_Cu (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) : (Cu ι T).card = (2 * T + 1) ^ Fintype.card ι := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]; congr 1; omega

open PowerSeries in
lemma count (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : ℕ) :
    (((Cu ι T).filter fun c => ∑ i, c i = 0).card : ℤ) = Z (Fintype.card ι) T := by
  set k := Fintype.card ι
  set G : ℤ⟦X⟧ := ∑ a ∈ Icc (-(T : ℤ)) T, X ^ (a + T).toNat with hG
  have h1 : (1 - X) * G = 1 - X ^ (2 * T + 1) := by
    rw [← mul_neg_geom_sum, hG, Int.Icc_eq_finset_map, sum_map, show ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 by omega]
    simp
  have h3 : G ^ k = ∑ c ∈ Cu ι T, (X : ℤ⟦X⟧) ^ (∑ i, (c i + T).toNat) := by
    simpa only [prod_const, card_univ, prod_pow_eq_pow_sum] using prod_univ_sum (fun _ : ι => Icc (-(T : ℤ)) T) fun _ a => (X : ℤ⟦X⟧) ^ (a + T).toNat
  have h4 : coeff (k * T) (G ^ k) = (((Cu ι T).filter fun c => ∑ i, c i = 0).card : ℤ) := by
    rw [h3, map_sum, card_filter]
    push_cast
    refine sum_congr rfl fun c hc => ?_
    have h0 i : 0 ≤ c i + T := by linarith [(mem_Icc.1 (Fintype.mem_piFinset.1 hc i)).1]
    have e : ((∑ i, (c i + T).toNat : ℕ) : ℤ) = ∑ i, c i + (k * T : ℕ) := by
      simp [max_eq_left (h0 _), sum_add_distrib, k]
    rw [coeff_X_pow]
    exact if_congr (by omega) rfl rfl
  have h5 : G ^ k = (1 - X ^ (2 * T + 1)) ^ k * (invOneSubPow ℤ k).val := by
    rw [← h1, mul_pow, mul_right_comm, ← invOneSubPow_inv_eq_one_sub_pow, (invOneSubPow ℤ k).inv_val, one_mul]
  have h6 : (1 - X ^ (2 * T + 1) : ℤ⟦X⟧) ^ k = ∑ j ∈ range (k + 1), C ((-1) ^ j * (k.choose j : ℤ)) * X ^ (j * (2 * T + 1)) := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun j _ => ?_
    simp [neg_pow (X ^ (2 * T + 1) : ℤ⟦X⟧), ← pow_mul, mul_comm j]
    ring
  rw [← h4, h5, h6, sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ k Fintype.card_pos]
  split_ifs <;> simp

variable {n : ℕ}

noncomputable abbrev B (I : Finset (Fin n)) (T : ℕ) : Finset (Fin n → ℤ) := (Cu (Fin n) T).filter fun c => ∑ i ∈ I, c i = 0

abbrev Sets (n : ℕ) : Finset (Finset (Fin n)) := univ.erase ∅

noncomputable abbrev U (n T : ℕ) : Finset (Fin n → ℤ) := (Sets n).biUnion (B · T)

lemma ne {I : Finset (Fin n)} (hI : I ∈ Sets n) : I.Nonempty := nonempty_iff_ne_empty.2 (ne_of_mem_erase hI)

lemma countI (I : Finset (Fin n)) (hI : I.Nonempty) (T : ℕ) :
    ((B I T).card : ℤ) = Z I.card T * (2 * (T : ℤ) + 1) ^ (n - I.card) := by
  have := hI.to_subtype
  have h1 : (B I T).card = (((Cu I T).filter fun c => ∑ i, c i = 0) ×ˢ Cu {i // i ∉ I} T).card := by
    refine card_equiv (Equiv.piEquivPiSubtypeProd (· ∈ I) _) fun c => ?_
    simp only [mem_filter, mem_product, Fintype.mem_piFinset, Equiv.piEquivPiSubtypeProd_apply, sum_coe_sort I c, Subtype.forall]
    grind
  rw [h1, card_product, card_Cu, Nat.cast_mul, count]
  simp [Fintype.card_subtype_compl]

lemma few (P : Finset (Fin n)) (T : ℕ) (S : Finset (Fin n → ℤ)) (hS : S ⊆ Cu (Fin n) T)
    (h : ∀ c ∈ S, ∀ d ∈ S, (∀ l ∉ P, c l = d l) → ∀ l ∈ P, c l = d l) : S.card * (2 * T + 1) ^ P.card ≤ (2 * T + 1) ^ n := by
  have h1 : S.card ≤ (Cu {l // l ∉ P} T).card := by
    refine card_le_card_of_injOn (fun c l => c l) (fun c hc => Fintype.mem_piFinset.2 fun l => Fintype.mem_piFinset.1 (hS hc) l)
      fun c hc d hd e => funext fun l => ?_
    have he : ∀ l ∉ P, c l = d l := fun l hl => congrFun e ⟨l, hl⟩
    by_cases hl : l ∈ P
    exacts [h c hc d hd he l hl, he l hl]
  rw [card_Cu, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at h1
  refine (Nat.mul_le_mul_right _ h1).trans_eq ?_
  rw [← pow_add, Nat.sub_add_cancel ((card_le_univ P).trans_eq (Fintype.card_fin n))]

lemma det {I : Finset (Fin n)} {i} (hi : i ∈ I) {c d : Fin n → ℤ} (hc : ∑ l ∈ I, c l = 0) (hd : ∑ l ∈ I, d l = 0)
    (h : ∀ l ∈ I, l ≠ i → c l = d l) : c i = d i := by
  have := sum_eq_single_of_mem (f := fun l => c l - d l) i hi fun l hl hl' => sub_eq_zero.2 (h l hl hl')
  rw [sum_sub_distrib, hc, hd] at this
  omega

lemma one (I : Finset (Fin n)) (hI : I.Nonempty) (T : ℕ) : (B I T).card * (2 * T + 1) ≤ (2 * T + 1) ^ n := by
  obtain ⟨i, hi⟩ := hI
  simpa using few {i} T (B I T) (filter_subset _ _) fun c hc d hd h => by
    simpa using det hi (mem_filter.1 hc).2 (mem_filter.1 hd).2 fun l _ hl => h l (by simpa)

lemma two (I J : Finset (Fin n)) (hI : I.Nonempty) (hJ : J.Nonempty) (hne : I ≠ J) (T : ℕ) :
    (B I T ∩ B J T).card * (2 * T + 1) ^ 2 ≤ (2 * T + 1) ^ n := by
  wlog h : ¬ I ⊆ J generalizing I J
  · rw [inter_comm]
    exact this J I hJ hI hne.symm fun h' => hne ((not_not.1 h).antisymm h')
  obtain ⟨i, hi, hi'⟩ := not_subset.1 h
  obtain ⟨j, hj⟩ := hJ
  have := few {i, j} T (B I T ∩ B J T) (inter_subset_left.trans (filter_subset _ _)) fun c hc d hd h => by
    simp only [mem_inter, mem_filter] at hc hd
    have e : c j = d j := det hj hc.2.2 hd.2.2 fun l hl hl' => h l (by simp [hl', ne_of_mem_of_not_mem hl hi'])
    have e' : c i = d i := det hi hc.1.2 hd.1.2 fun l _ hl => if hl' : l = j then hl' ▸ e else h l (by simp [hl, hl'])
    simp [e, e']
  rwa [card_pair (ne_of_mem_of_not_mem hj hi').symm] at this

lemma bonf (T : ℕ) (s : Finset (Finset (Fin n))) (hs : ∀ I ∈ s, I.Nonempty) :
    2 * (∑ I ∈ s, (B I T).card) * (2 * T + 1) ^ 2 ≤ 2 * (s.biUnion (B · T)).card * (2 * T + 1) ^ 2 + s.card ^ 2 * (2 * T + 1) ^ n := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (B a T ∩ s.biUnion (B · T)).card * (2 * T + 1) ^ 2 ≤ s.card * (2 * T + 1) ^ n := by
      rw [inter_biUnion]
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul]
      exact sum_le_card_nsmul _ _ _ fun b hb =>
        two a b (hs a (mem_insert_self _ _)) (hs b (mem_insert_of_mem hb)) (ne_of_mem_of_not_mem hb ha).symm T
    have h2 := congrArg (· * (2 * T + 1) ^ 2) (card_union_add_card_inter (B a T) (s.biUnion (B · T)))
    have := ih fun I hI => hs I (mem_insert_of_mem hI)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    nlinarith [Nat.zero_le ((2 * T + 1) ^ n)]

lemma P_eq (n T : ℕ) : P n T = 1 - (U n T).card / (2 * (T : ℝ) + 1) ^ n := by
  have h : (Cu (Fin n) T).filter (fun c => ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, c i ≠ 0) = Cu (Fin n) T \ U n T := by
    ext c; simp [nonempty_iff_ne_empty]; grind
  have hU : U n T ⊆ Cu (Fin n) T := biUnion_subset.2 fun _ _ => filter_subset _ _
  rw [P, h, cast_card_sdiff hU, sub_div, card_Cu, Fintype.card_fin]
  push_cast
  rw [div_self (by positivity)]

lemma total (n T : ℕ) : (∑ I ∈ Sets n, ((B I T).card : ℝ)) / (2 * (T : ℝ) + 1) ^ n = 1 - approx n T := by
  have h3 := sum_powerset_apply_card (fun k => (Z k T : ℝ) / (2 * (T : ℝ) + 1) ^ k) (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin, sum_range_eq_add_Ico _ n.succ_pos, ← sum_erase_add _ _ (mem_univ ∅)] at h3
  rw [approx, sub_sub_cancel, sum_div, sum_congr rfl (g := fun I : Finset (Fin n) => (Z I.card T : ℝ) / (2 * (T : ℝ) + 1) ^ I.card) fun I hI => ?_]
  · simp only [card_empty, Nat.choose_zero_right, one_smul, nsmul_eq_mul, mul_div_assoc] at h3 ⊢
    rw [add_comm] at h3
    exact add_left_cancel h3
  have h2 := congrArg (Int.cast : ℤ → ℝ) (countI I (ne hI) T)
  push_cast at h2
  rw [h2, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((card_le_univ I).trans_eq (Fintype.card_fin n))]

theorem bounds (n T : ℕ) : approx n T ≤ P n T ∧ P n T ≤ approx n T + 4 ^ n / (2 * (2 * (T : ℝ) + 1) ^ 2) := by
  have h3 : (Sets n).card ^ 2 ≤ 4 ^ n := (Nat.pow_le_pow_left (card_erase_le.trans (by simp)) 2).trans_eq (pow_right_comm 2 n 2)
  have h2 := (bonf T (Sets n) fun _ => ne).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _)
  rw [P_eq, ← sub_sub_cancel 1 (approx n T), ← total]
  refine ⟨by gcongr; exact_mod_cast card_biUnion_le, ?_⟩
  have h5 : (∑ I ∈ Sets n, ((B I T).card : ℝ) - (U n T).card) / (2 * (T : ℝ) + 1) ^ n ≤ 4 ^ n / (2 * (2 * (T : ℝ) + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * (∑ I ∈ Sets n, ((B I T).card : ℝ)) * (2 * (T : ℝ) + 1) ^ 2 ≤
        2 * (U n T).card * (2 * (T : ℝ) + 1) ^ 2 + 4 ^ n * (2 * (T : ℝ) + 1) ^ n := by exact_mod_cast h2
    linarith
  rw [sub_div] at h5
  linarith

theorem simple (n T : ℕ) (hn : 1 ≤ n) : 1 / (2 * (T : ℝ) + 1) ≤ 1 - P n T ∧ 1 - P n T ≤ (2 ^ n - 1) / (2 * (T : ℝ) + 1) := by
  have hI : ({⟨0, hn⟩} : Finset (Fin n)) ∈ Sets n := by simp
  have h : (B {⟨0, hn⟩} T).card = (2 * T + 1) ^ (n - 1) := by
    have := countI {⟨0, hn⟩} (singleton_nonempty _) T
    rw [card_singleton, show Z 1 T = 1 by simp [Z, sum_range_succ, show ¬ 2 * T + 1 ≤ T by omega], one_mul] at this
    exact_mod_cast this
  have lb : (2 * T + 1) ^ n ≤ (U n T).card * (2 * T + 1) := by
    refine le_of_eq_of_le ?_ (Nat.mul_le_mul_right _ (card_le_card (subset_biUnion_of_mem (B · T) hI)))
    rw [h, ← pow_succ, Nat.sub_add_cancel hn]
  have ub : (U n T).card * (2 * T + 1) ≤ (Sets n).card * (2 * T + 1) ^ n := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    exact sum_le_card_nsmul _ _ _ fun I hI => one I (ne hI) T
  have e : ((Sets n).card : ℝ) = 2 ^ n - 1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast (card_erase_add_one (mem_univ _)).trans (by simp)
  rw [P_eq, sub_sub_cancel, div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity), ← e, one_mul]
  exact_mod_cast And.intro lb ub

end OMA.MO150688

open OMA.MO150688 in
theorem OMA.solution : type_of% @OMA.S_mo_150688_c2.main :=
  fun n T => ⟨fun I hI => countI I hI T, bounds n T, simple n T⟩
