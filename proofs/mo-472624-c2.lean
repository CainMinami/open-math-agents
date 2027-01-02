import OMAStatements.S_mo_472624_c2
import Mathlib

namespace IntValuedW3
open OMA.S_mo_472624_c2 Polynomial

private lemma prod_eq (i : ℕ) : ∏ j ∈ Finset.range i, (X - C (j : ℚ)) = descPochhammer ℚ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.prod_range_succ, ih, descPochhammer_succ_right]; simp

private lemma binom_nat (i n : ℕ) : (binom i).eval (n : ℚ) = n.choose i := by
  have h : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  rw [binom, prod_eq, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

private lemma binom_mem (i : ℕ) : binom i ∈ IntZ := by
  intro m
  refine ⟨Ring.choose m i, ?_⟩
  have h : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose m i
  rw [← eval_eq_smeval, nsmul_eq_mul] at h1
  have h2 : (descPochhammer ℚ i).eval (m : ℚ) = (((descPochhammer ℤ i).eval m : ℤ) : ℚ) := by
    rw [← descPochhammer_map (Int.castRingHom ℚ), eval_intCast_map]; simp
  rw [binom, prod_eq, eval_mul, eval_C, h2, h1]
  push_cast
  field_simp

private lemma C_mem (a : ℤ) : C (a : ℚ) ∈ IntZ := fun n => ⟨a, by simp⟩

private lemma binom_natDegree (i : ℕ) : (binom i).natDegree ≤ i := by
  rw [binom, prod_eq]
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ i).le

private lemma eval_sum_nat (c : ℕ →₀ ℤ) (n : ℕ) :
    (c.sum (fun i a => C (a : ℚ) * binom i)).eval (n : ℚ) = ((c.sum (fun i a => a * n.choose i) : ℤ) : ℚ) := by
  rw [Finsupp.sum, Finsupp.sum, eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [eval_mul, eval_C, binom_nat]

private lemma uniq (c d : ℕ →₀ ℤ)
    (h : c.sum (fun i a => C (a : ℚ) * binom i) = d.sum (fun i a => C (a : ℚ) * binom i)) : c = d := by
  have h1 : ∀ n : ℕ, (c - d).sum (fun i a => a * (n.choose i : ℤ)) = 0 := by
    intro n
    rw [Finsupp.sum_sub_index (fun i a b => sub_mul a b _), sub_eq_zero]
    have := congrArg (eval (n : ℚ)) h
    rw [eval_sum_nat, eval_sum_nat] at this
    exact_mod_cast this
  have h2 : ∀ n, (c - d) n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have := h1 n
      rw [Finsupp.sum, Finset.sum_eq_single n] at this
      · simpa using this
      · intro i _ hi
        rcases lt_or_gt_of_ne hi with h | h
        · rw [ih i h, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt h]; simp
      · intro hn
        rw [Finsupp.notMem_support_iff.1 hn, zero_mul]
  exact sub_eq_zero.1 (Finsupp.ext h2)

private lemma exist (f : ℚ[X]) (hf : f ∈ IntZ) :
    ∃ c : ℕ →₀ ℤ, f = c.sum (fun i a => C (a : ℚ) * binom i) := by
  choose F hF using hf
  let G : ℕ → ℤ := fun n => F n
  let N := f.natDegree + 1
  let c : ℕ →₀ ℤ := Finsupp.onFinset (Finset.range N)
    (fun i => if i ∈ Finset.range N then (fwdDiff 1)^[i] G 0 else 0) (fun i hi => by
      by_contra hc; exact hi (if_neg hc))
  have hc : c.sum (fun i a => C (a : ℚ) * binom i) =
      ∑ i ∈ Finset.range N, C (((fwdDiff 1)^[i] G 0 : ℤ) : ℚ) * binom i := by
    rw [Finsupp.onFinset_sum _ (fun i => by simp)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_pos hi]
  refine ⟨c, ?_⟩
  have inj : Set.InjOn (fun n : ℕ => (n : ℚ)) (Finset.range N : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective (R := ℚ) h
  refine eq_of_degrees_lt_of_eval_index_eq (Finset.range N) inj ?_ ?_ ?_
  · rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · rw [hc, Finset.card_range]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by exact WithBot.bot_lt_coe N)).2 ?_)
    intro i hi
    refine degree_le_natDegree.trans_lt ?_
    have h1 := (natDegree_C_mul_le (((fwdDiff 1)^[i] G 0 : ℤ) : ℚ) (binom i)).trans (binom_natDegree i)
    exact_mod_cast h1.trans_lt (Finset.mem_range.1 hi)
  · intro n hn
    have hn' := Finset.mem_range.1 hn
    have h1 := shift_eq_sum_fwdDiff_iter 1 G n 0
    rw [zero_add, nsmul_eq_mul, mul_one] at h1
    have h2 : f.eval (n : ℚ) = ((G n : ℤ) : ℚ) := by simpa using hF n
    change f.eval (n : ℚ) = eval (n : ℚ) _
    rw [hc, h2, eval_finsetSum]
    have h3 : G n = ∑ i ∈ Finset.range N, (fwdDiff 1)^[i] G 0 * (n.choose i : ℤ) := by
      have h4 : G ((n : ℕ) : ℕ) = G n := rfl
      rw [show G n = _ from h1]
      rw [← Finset.sum_subset (Finset.range_mono (show n + 1 ≤ N from hn'))]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [nsmul_eq_mul, mul_comm]
      · intro i _ hi
        rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
    rw [h3]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [eval_mul, eval_C, binom_nat]

private lemma not_iso : IsEmpty (IntZ ≃+* ℤ[X]) := by
  refine ⟨fun e => ?_⟩
  have h : ∃ z : IntZ, (e.symm X) ^ 2 - e.symm X = 2 * z := by
    have hy := (e.symm X).2
    set y := e.symm X
    refine ⟨⟨C (1 / 2 : ℚ) * ((y : ℚ[X]) ^ 2 - y), fun n => ?_⟩, ?_⟩
    · obtain ⟨m, hm⟩ := hy n
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self m
      refine ⟨k, ?_⟩
      have hk' : (m : ℚ) * (m - 1) = k + k := by exact_mod_cast hk
      rw [eval_mul, eval_C, eval_sub, eval_pow, hm]
      linarith
    · apply Subtype.ext
      have h2 : ((2 : IntZ) : ℚ[X]) = 2 := rfl
      change (y : ℚ[X]) ^ 2 - y = ((2 : IntZ) : ℚ[X]) * (C (1 / 2 : ℚ) * ((y : ℚ[X]) ^ 2 - y))
      rw [h2, ← mul_assoc]
      have h3 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
        rw [← map_ofNat C 2, ← C_mul]; norm_num
      rw [h3, one_mul]
  obtain ⟨z, hz⟩ := h
  have h1 := congrArg e hz
  rw [map_sub, map_pow, e.apply_symm_apply, map_mul, map_ofNat] at h1
  have h2 := congrArg (fun p : ℤ[X] => p.coeff 2) h1
  simp only [coeff_sub, coeff_X_pow, coeff_X] at h2
  rw [← map_ofNat C 2, coeff_C_mul] at h2
  norm_num at h2
  have h3 : (1 : ℤ) = 2 * (e z).coeff 2 := h2
  omega

private lemma unit_iff (f : IntZ) : IsUnit f ↔ f = 1 ∨ f = -1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have hg' : (f : ℚ[X]) * (g : ℚ[X]) = 1 := congrArg Subtype.val hg
    obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hg')
    obtain ⟨m, hm⟩ := f.2 0
    obtain ⟨k, hk⟩ := g.2 0
    have h1 := congrArg (eval ((0 : ℤ) : ℚ)) hg'
    rw [eval_mul, hm, hk, eval_one] at h1
    have h2 : m * k = 1 := by exact_mod_cast h1
    have h3 : a = m := by rw [← hm, ← ha, eval_C]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
    · left; apply Subtype.ext; rw [← ha, h3, h]; simp
    · right; apply Subtype.ext; rw [← ha, h3, h]; simp
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

private lemma cast_bij : Function.Bijective (Units.map (Int.castRingHom IntZ).toMonoidHom) := by
  constructor
  · intro a b h
    have h1 : ((a : ℤ) : IntZ) = ((b : ℤ) : IntZ) := congrArg Units.val h
    exact Units.ext (Int.cast_injective h1)
  · intro u
    rcases (unit_iff u).1 u.isUnit with h | h
    · exact ⟨1, Units.ext (by simp [h])⟩
    · exact ⟨-1, Units.ext (by simp [h])⟩

end IntValuedW3

open IntValuedW3 OMA.S_mo_472624_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_472624_c2.main := by
  refine ⟨fun f => ⟨fun h => ?_, ?_⟩, not_iso, unit_iff, ?_⟩
  · obtain ⟨c, hc⟩ := exist f h
    exact ⟨c, hc, fun d hd => uniq d c (hd.symm.trans hc)⟩
  · rintro ⟨c, hc, -⟩
    rw [hc]
    exact Subring.sum_mem _ (fun i _ => IntZ.mul_mem (C_mem _) (binom_mem i))
  · intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let e := MulEquiv.ofBijective _ cast_bij
    refine ⟨Abelianization.lift (e.symm.toMonoidHom.comp Matrix.GeneralLinearGroup.det), ?_, ?_⟩
    · intro u
      let d : Fin (n + 1) → IntZ := Fin.cons (e u : IntZ) (fun _ => 1)
      have hd : (Matrix.diagonal d).det = (e u : IntZ) := by
        rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simp [d]
      have hu : IsUnit (Matrix.diagonal d).det := by rw [hd]; exact (e u).isUnit
      refine ⟨Abelianization.of (Matrix.GeneralLinearGroup.mk'' _ hu), ?_⟩
      rw [Abelianization.lift_apply_of]
      change e.symm _ = u
      rw [MulEquiv.symm_apply_eq]
      exact Units.ext hd
    · intro g
      rw [Abelianization.lift_apply_of]
      exact congrArg Units.val (e.apply_symm_apply (Matrix.GeneralLinearGroup.det g))
