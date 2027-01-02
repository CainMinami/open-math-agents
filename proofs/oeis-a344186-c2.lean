import OMAStatements.S_oeis_a344186_c2

open Polynomial OMA.S_oeis_a344186_c2

private lemma bitOne (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) a h

private lemma transfer {p : Binary} {n k m : ℕ}
    (hp : Irreducible p) (hm : p.Monic) (hd : p.natDegree = n)
    (he : p - X ^ n = (1 + X ^ k) ^ m) (hlt : k*m < n) :
    Irreducible (X ^ n + (1 + X ^ (k*m)) : Binary) := by
  let g : Binary := X ^ n + (1 + X ^ (k*m))
  have dg : g.natDegree = n := by
    unfold g
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_add_le ..)
    simpa using hlt
  have gn : g ≠ 0 := by intro h; rw [h, natDegree_zero] at dg; omega
  obtain ⟨f, hf, dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos_of_isReduced g (by omega)) gn
  let : Fact (Irreducible f) := ⟨hf⟩
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
  let a := AdjoinRoot.root f
  have ha : a ^ n + (1 + a ^ (k*m)) = 0 := by
    have h : aeval a g = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact dvd
    simpa [g] using h
  have han : a ^ n = 1 + a ^ (k*m) := by
    rw [← sub_eq_zero, CharTwo.sub_eq_add]
    exact ha
  have root : aeval (a ^ m) p = 0 := by
    rw [sub_eq_iff_eq_add.mp he]
    simp only [map_add, map_pow, map_one, aeval_X, ← pow_mul]
    rw [mul_comm m k, mul_comm m n, pow_mul a n, han, CharTwo.add_self_eq_zero]
  have hdeg : g.natDegree ≤ f.natDegree := by
    let : Module.Finite (ZMod 2) (AdjoinRoot f) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
    rw [dg, ← hd, minpoly.eq_of_irreducible_of_monic hp root hm]
    exact (minpoly.natDegree_le (A := ZMod 2) (a ^ m)).trans_eq
      (AdjoinRoot.powerBasis hf.ne_zero).finrank
  exact (associated_of_dvd_of_natDegree_le dvd gn hdeg).irreducible_iff.mp hf

private lemma extra (k e r : ℕ) (hk : 0 < k) (hr : Odd r) (hr' : 1 < r) :
    ((1 + X ^ k) ^ (2 ^ e * r) : Binary) ≠ 1 + X ^ (k * (2 ^ e * r)) := by
  intro h
  rw [pow_mul, add_pow_char_pow, one_pow, ← pow_mul, ← mul_assoc, pow_mul X (k * 2 ^ e)] at h
  have eq : ((1 + X) ^ r : Binary) = 1 + X ^ r := by
    apply expand_injective (R := ZMod 2) (show 0 < k * 2 ^ e by positivity)
    simpa only [map_pow, map_add, map_one, expand_X] using h
  have d := congrArg (fun p : Binary => eval 0 (derivative p)) eq
  have hn : r - 1 ≠ 0 := by omega
  have ho : (r : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hr
    rw [ht]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]
    simp
  simp [derivative_pow, hn, ho] at d

theorem OMA.solution : type_of% @OMA.S_oeis_a344186_c2.main := by
  intro n e r k p hn hr hr' hk sel he
  obtain ⟨hd, hi, best⟩ := sel
  have hm : p.Monic := bitOne _ (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have kp : 0 < k := by obtain ⟨t, ht⟩ := hk; omega
  let m := 2 ^ e * r
  let b : Binary := (1 + X ^ k) ^ m
  have db : b.natDegree = k*m := by
    unfold b
    rw [natDegree_pow, natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow, mul_comm]
    simpa using kp
  have hlt : k*m < n := by
    have h := IsMonicOfDegree.natDegree_sub_X_pow hn.ne' (show p.IsMonicOfDegree n from ⟨hd, hm⟩)
    rw [he] at h
    exact db ▸ h
  let g : Binary := X ^ n + (1 + X ^ (k*m))
  have dg : g.natDegree = n := by
    unfold g
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_add_le ..)
    simpa using hlt
  have le : p.support.card ≤ g.support.card :=
    (best g dg (transfer hi hm hd he hlt)).elim le_of_lt (fun h => h.1.le)
  have ep : p = b + X ^ n := sub_eq_iff_eq_add.mp he
  have sub : g.support ⊆ p.support := by
    intro i hi'
    rcases Finset.mem_union.mp (support_add hi') with h | h
    · rw [support_X_pow, Finset.mem_singleton] at h
      rw [h, ← hd]
      exact natDegree_mem_support_of_nonzero hi.ne_zero
    rcases Finset.mem_union.mp (support_add h) with h0 | ht
    · have hz : i = 0 := by simpa [mem_support_iff, coeff_one] using h0
      rw [hz, mem_support_iff, ep, coeff_add, coeff_X_pow]
      rw [if_neg hn.ne, add_zero]
      change constantCoeff b ≠ 0
      unfold b
      rw [map_pow, map_add, map_one, map_pow, show constantCoeff (X : Binary) = 0 by simp, zero_pow kp.ne', add_zero, one_pow]
      exact one_ne_zero
    · rw [support_X_pow, Finset.mem_singleton] at ht
      rw [ht, mem_support_iff, ep, coeff_add, coeff_X_pow, if_neg hlt.ne, add_zero, ← db]
      exact leadingCoeff_ne_zero.mpr (by intro h; rw [h, natDegree_zero] at db; exact (show 0 < k*m by unfold m; positivity).ne db)
  have same := Finset.eq_of_subset_of_card_le sub le
  have eq : p = g := by
    ext i
    have h : p.coeff i ≠ 0 ↔ g.coeff i ≠ 0 := by simp only [← mem_support_iff, same]
    by_cases hz : p.coeff i ≠ 0
    · exact (bitOne _ hz).trans (bitOne _ (h.mp hz)).symm
    · exact (not_ne_iff.mp hz).trans (not_ne_iff.mp (mt h.mpr hz)).symm
  apply extra k e r kp hr hr'
  rw [← he, eq]
  unfold g m
  abel
