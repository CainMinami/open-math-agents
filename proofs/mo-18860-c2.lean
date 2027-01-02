import OMAStatements.S_mo_18860_c2

open MvPolynomial
namespace OMA.S_mo_18860_c2
noncomputable section

variable {n : ℕ}

private abbrev generated (n : ℕ) : Subalgebra K (Poly n) :=
  (aeval (R := K) (generator (n := n))).range

private lemma shift_apply (a : I n) (d : Exp n) (i : I n) :
    shift a d i = d (-a + i) := rfl

private lemma shift_zero (d : Exp n) : shift 0 d = d := by
  ext i
  simp [shift_apply]

private lemma shift_add (a b : I n) (d : Exp n) :
    shift a (shift b d) = shift (a + b) d := by
  ext i
  simp only [shift_apply]
  congr 1
  abel

private lemma inOrbit {d t : Exp n} : t ∈ orbit d ↔ ∃ a, shift a d = t := by
  simp [orbit]

private lemma symm_fixed (d : Exp n) : invariant (symmMon d) := by
  intro a
  unfold symmMon
  rw [map_sum]
  refine Finset.sum_bij (fun t _ => shift a t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨b, rfl⟩ := inOrbit.mp ht
    exact inOrbit.mpr ⟨a + b, (shift_add a b d).symm⟩
  · intro s _ t _ h
    have h' := congrArg (shift (-a)) h
    simpa only [shift_add, neg_add_cancel, shift_zero] using h'
  · intro t ht
    obtain ⟨b, rfl⟩ := inOrbit.mp ht
    exact ⟨shift (-a + b) d, inOrbit.mpr ⟨_, rfl⟩, by rw [shift_add, add_neg_cancel_left]⟩
  · intro t _
    rw [rename_monomial, shift, Finsupp.equivMapDomain_eq_mapDomain]

private lemma symm_coeff (d t : Exp n) :
    (symmMon d).coeff t = if t ∈ orbit d then 1 else 0 := by
  simp [symmMon, coeff_sum, coeff_monomial]

/- Remove one entire orbit at a time, without dividing by a group order. -/
private lemma collect (m : ℕ) (p : Poly n) (hm : p.support.card ≤ m)
    (hp : invariant p) (hs : ∀ t ∈ p.support, symmMon t ∈ generated n) :
    p ∈ generated n := by
  induction m generalizing p with
  | zero =>
    rw [support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm))]
    exact (generated n).zero_mem
  | succ m ih =>
    by_cases h : p.support = ∅
    · rw [support_eq_empty.mp h]
      exact (generated n).zero_mem
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr h
    let q := C (p.coeff d) * symmMon d
    have hsub : (p - q).support ⊆ p.support \ orbit d := by
      intro t ht
      rw [mem_support_iff, coeff_sub] at ht
      unfold q at ht
      rw [coeff_C_mul, symm_coeff] at ht
      by_cases hor : t ∈ orbit d
      · rw [if_pos hor, mul_one] at ht
        obtain ⟨a, rfl⟩ := inOrbit.mp hor
        have hc := coeff_rename_mapDomain _ (Equiv.addLeft a).injective p d
        rw [hp a, ← Finsupp.equivMapDomain_eq_mapDomain] at hc
        exact (ht (sub_eq_zero.mpr hc)).elim
      · rw [if_neg hor, mul_zero, sub_zero] at ht
        exact Finset.mem_sdiff.mpr ⟨mem_support_iff.mpr ht, hor⟩
    have hsmall : (p - q).support ⊆ p.support.erase d := by
      intro t ht
      obtain ⟨htp, hto⟩ := Finset.mem_sdiff.mp (hsub ht)
      exact Finset.mem_erase.mpr ⟨fun htd => hto (inOrbit.mpr ⟨0, (shift_zero d).trans htd.symm⟩), htp⟩
    have hcard := Finset.card_le_card hsmall
    rw [Finset.card_erase_of_mem hd] at hcard
    have hfix : invariant (p - q) := by
      intro a
      simp only [q, map_sub, hp a, map_mul, rename_C, symm_fixed d a]
    have hr := ih (p - q) (by omega) hfix
      (fun t ht => hs t (Finset.mem_sdiff.mp (hsub ht)).1)
    have hq : q ∈ generated n :=
      (generated n).mul_mem ((generated n).algebraMap_mem _) (hs d hd)
    exact (sub_add_cancel p q) ▸ (generated n).add_mem hr hq

private lemma pattern_mem (d : Exp n) (hd : pattern d) : symmMon d ∈ generated n := by
  by_cases hz : d = 0
  · subst d
    have ho : orbit (0 : Exp n) = {0} := by
      ext t
      have h : ∀ a : I n, shift a 0 = 0 := by
        intro a
        ext i
        rfl
      simp [inOrbit, h, eq_comm]
    rw [symmMon, ho, Finset.sum_singleton, monomial_zero', map_one]
    exact (generated n).one_mem
  have hb : ∀ i, d i ≤ 2 ^ n := by
    intro i
    rcases hd with h | h
    · exact (h i).trans (Nat.succ_le_of_lt (by positivity : 0 < 2 ^ n))
    · have hs : Finset.range (d i) ⊆ Finset.univ.image (fun j => d j) := by
        intro k hk
        obtain ⟨j, hj⟩ := h i k (Finset.mem_range.mp hk)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      simpa [I] using (Finset.card_le_card hs).trans Finset.card_image_le
  let f : I n → Fin (2 ^ n + 1) := fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩
  have hf : exponent f = d := by ext i; rfl
  let g : Gen n := ⟨f, by rw [hf]; exact ⟨hz, hd⟩⟩
  refine ⟨X g, ?_⟩
  change aeval generator (X g : Pres n) = _
  rw [aeval_X]
  exact congrArg symmMon hf

private lemma image_fixed (F : Pres n) : invariant (aeval generator F) := by
  intro a
  change ((rename (Equiv.addLeft a)).comp (aeval (R := K) generator)) F = _
  rw [comp_aeval]
  have h : (fun i : Gen n => rename (Equiv.addLeft a) (generator i)) = generator :=
    funext fun i => symm_fixed _ a
  rw [h]

/- The graph equations give all relations after eliminating the x variables. -/
private lemma graph_difference (F : Pres n) :
    (rename Sum.inl F - rename Sum.inr (aeval generator F) : Joint n) ∈ graphIdeal n := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact (graphIdeal n).add_mem hp hq
  | mul_X p g hp =>
    rw [map_mul, map_mul, map_mul, aeval_X, rename_X]
    exact (graphIdeal n).mul_sub_mul_mem hp (Ideal.subset_span ⟨g, rfl⟩)

private lemma all_relations (n : ℕ) :
    RingHom.ker (aeval (R := K) (generator (n := n))) = relations n := by
  let ev : Joint n →ₐ[K] Poly n := aeval (Sum.elim generator X)
  have he : ∀ p : Poly n, ev (rename Sum.inr p) = p := by
    intro p
    unfold ev
    rw [aeval_rename]
    exact aeval_X_left_apply p
  have hg : graphIdeal n ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, he]
    exact sub_eq_zero.mpr (aeval_X _ _)
  ext F
  rw [RingHom.mem_ker, relations, Ideal.mem_comap]
  constructor
  · intro h
    simpa only [h, map_zero, sub_zero] using graph_difference F
  · intro h
    have hf := RingHom.mem_ker.mp (hg h)
    unfold ev at hf
    rw [aeval_rename] at hf
    exact hf


/- At a missing level k, peel one layer from every exponent above k. -/
private def layer (k : ℕ) (d : Exp n) : Exp n :=
  Finsupp.equivFunOnFinite.symm fun i => if k < d i then 1 else 0

private def lower (k : ℕ) (d : Exp n) : Exp n := d - layer k d

private lemma layer_val (k : ℕ) (d : Exp n) (i : I n) :
    layer k d i = if k < d i then 1 else 0 := rfl

private lemma lower_val (k : ℕ) (d : Exp n) (i : I n) :
    lower k d i = d i - layer k d i := rfl

private lemma rejoin (k : ℕ) (d : Exp n) : lower k d + layer k d = d := by
  ext i
  rw [Finsupp.add_apply, lower_val, layer_val]
  split <;> omega

private lemma layer_shift (k : ℕ) (a : I n) (d : Exp n) :
    layer k (shift a d) = shift a (layer k d) := by
  ext i
  rfl

private lemma lower_shift (k : ℕ) (a : I n) (d : Exp n) :
    lower k (shift a d) = shift a (lower k d) := by
  ext i
  rfl

private def wt (d : Exp n) : ℕ := ∑ i, (d i) ^ 2

private lemma sum_shift (a : I n) (d : Exp n) (f : ℕ → ℕ) :
    ∑ i, f (shift a d i) = ∑ i, f (d i) :=
  Equiv.sum_comp (Equiv.addLeft (-a)) (fun i => f (d i))

private lemma wt_shift (a : I n) (d : Exp n) : wt (shift a d) = wt d :=
  sum_shift a d (fun x => x ^ 2)

private lemma lower_lt {k : ℕ} {d : Exp n} {i : I n} (hi : k < d i) :
    wt (lower k d) < wt d := by
  apply Finset.sum_lt_sum
  · intro j _
    rw [lower_val]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [lower_val, layer_val, if_pos hi]
    exact Nat.pow_lt_pow_left (by omega) (by decide)

/- Charging 2k for a unit of the layer makes a misplaced unit strictly
   worse at each coordinate where the two layers disagree. -/
private lemma penalty (x k v : ℕ) (hx : x ≠ k) (hv : v ≤ 1)
    (hne : v ≠ if k < x then 1 else 0) :
    (x - (if k < x then 1 else 0) + v) ^ 2 + 2 * k * (if k < x then 1 else 0)
      < x ^ 2 + 2 * k * v := by
  by_cases hh : k < x <;> simp only [hh, if_true, if_false] at hne ⊢
  · have hv0 : v = 0 := by omega
    have he : x - 1 + 1 = x := by omega
    subst v
    nlinarith [congrArg (fun z : ℕ => z ^ 2) he]
  · have hv1 : v = 1 := by omega
    have hlt : x < k := by omega
    subst v
    simp only [tsub_zero, mul_zero, add_zero, mul_one]
    nlinarith

private lemma off_diagonal {k : ℕ} {d v : Exp n} (hgap : ∀ i, d i ≠ k)
    (hv : v ∈ orbit (layer k d)) (hne : v ≠ layer k d) :
    wt (lower k d + v) < wt d := by
  have hb (i : I n) : v i ≤ 1 := by
    obtain ⟨a, rfl⟩ := inOrbit.mp hv
    rw [shift_apply, layer_val]
    split <;> omega
  have hsum : ∑ i, 2 * k * v i = ∑ i, 2 * k * layer k d i := by
    obtain ⟨a, rfl⟩ := inOrbit.mp hv
    exact sum_shift a _ (fun z => 2 * k * z)
  have hs (i : I n) (hi : v i ≠ layer k d i) :
      ((lower k d + v) i) ^ 2 + 2 * k * layer k d i < (d i) ^ 2 + 2 * k * v i :=
    penalty (d i) k (v i) (hgap i) (hb i) hi
  have hlt : (∑ i, (((lower k d + v) i) ^ 2 + 2 * k * layer k d i)) <
      ∑ i, ((d i) ^ 2 + 2 * k * v i) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : v i = layer k d i
      · have hval := DFunLike.congr_fun (rejoin k d) i
        simp only [Finsupp.add_apply] at hval ⊢
        rw [hi, hval]
      · exact (hs i hi).le
    · have hex : ∃ i, v i ≠ layer k d i := by
        by_contra! h
        exact hne (Finsupp.ext h)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_univ _, hs i hi⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hlt
  exact lt_of_add_lt_add_right hlt


private def pairs (k : ℕ) (d : Exp n) : Finset (Exp n × Exp n) :=
  orbit (lower k d) ×ˢ orbit (layer k d)

private def aligned (k : ℕ) (d : Exp n) : Finset (Exp n × Exp n) :=
  (orbit d).image fun t => (lower k t, layer k t)

private lemma aligned_subset (k : ℕ) (d : Exp n) : aligned k d ⊆ pairs k d := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨a, rfl⟩ := inOrbit.mp ht
  exact Finset.mem_product.mpr
    ⟨inOrbit.mpr ⟨a, (lower_shift k a d).symm⟩, inOrbit.mpr ⟨a, (layer_shift k a d).symm⟩⟩

private def term (z : Exp n × Exp n) : Poly n := monomial (z.1 + z.2) 1

/- The aligned pairs give the whole leading orbit exactly once. -/
private lemma product_expansion (k : ℕ) (d : Exp n) :
    symmMon (lower k d) * symmMon (layer k d) - symmMon d =
      ∑ z ∈ pairs k d \ aligned k d, term z := by
  have ha : ∑ z ∈ aligned k d, term z = symmMon d := by
    unfold aligned
    rw [Finset.sum_image]
    · simp only [term, rejoin, symmMon]
    · intro x _ y _ he
      have he' := congrArg (fun z : Exp n × Exp n => z.1 + z.2) he
      simpa only [rejoin] using he'
  have hp : ∑ z ∈ pairs k d, term z = symmMon (lower k d) * symmMon (layer k d) := by
    unfold pairs symmMon
    rw [Finset.sum_product, Finset.sum_mul_sum]
    simp only [term, monomial_mul, one_mul]
  rw [← hp, ← ha, sub_eq_iff_eq_add]
  exact (Finset.sum_sdiff (aligned_subset k d)).symm

private lemma unaligned_lt {k : ℕ} {d : Exp n} (hgap : ∀ i, d i ≠ k)
    {z : Exp n × Exp n} (hz : z ∈ pairs k d \ aligned k d) :
    wt (z.1 + z.2) < wt d := by
  rcases z with ⟨u,v⟩
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
  change u ∈ orbit (lower k d) at hu
  change v ∈ orbit (layer k d) at hv
  obtain ⟨a, rfl⟩ := inOrbit.mp hu
  change wt (shift a (lower k d) + v) < wt d
  rw [← lower_shift, ← wt_shift a d]
  apply off_diagonal
  · exact fun i => hgap (-a + i)
  · obtain ⟨b, rfl⟩ := inOrbit.mp hv
    rw [layer_shift]
    exact inOrbit.mpr ⟨b - a, by rw [shift_add, sub_add_cancel]⟩
  · intro he
    apply ha
    exact Finset.mem_image.mpr ⟨shift a d, inOrbit.mpr ⟨a, rfl⟩,
      Prod.ext (lower_shift k a d) he.symm⟩

private lemma generate_orbit (d : Exp n) : symmMon d ∈ generated n := by
  induction d using (measure (fun t : Exp n => wt t)).wf.induction with
  | h d ih =>
    by_cases hpat : pattern d
    · exact pattern_mem d hpat
    unfold pattern at hpat
    push Not at hpat
    obtain ⟨_, i, k, hi, hgap⟩ := hpat
    have hlo := ih (lower k d) (lower_lt hi)
    have hlay : symmMon (layer k d) ∈ generated n := by
      apply pattern_mem
      left
      intro j
      rw [layer_val]
      split <;> omega
    let p := symmMon (lower k d) * symmMon (layer k d)
    have hfix : invariant (p - symmMon d) := by
      intro a
      simp only [p, map_sub, map_mul, symm_fixed _ a]
    have hrem : p - symmMon d ∈ generated n := by
      apply collect _ _ (le_refl _) hfix
      intro t ht
      change t ∈ (symmMon (lower k d) * symmMon (layer k d) - symmMon d).support at ht
      rw [product_expansion] at ht
      obtain ⟨z, hz, htz⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)
      have he : t = z.1 + z.2 := Finset.mem_singleton.mp (support_monomial_subset htz)
      rw [he]
      exact ih _ (unaligned_lt hgap hz)
    have hp : p ∈ generated n := (generated n).mul_mem hlo hlay
    simpa only [sub_sub_cancel] using (generated n).sub_mem hp hrem

end
end OMA.S_mo_18860_c2

open OMA.S_mo_18860_c2

theorem OMA.solution : type_of% @OMA.S_mo_18860_c2.main := by
  intro n
  refine ⟨?_, all_relations n, (isNoetherianRing_iff_ideal_fg _).mp inferInstance _⟩
  intro p
  constructor
  · intro hp
    exact collect _ p (le_refl _) hp (fun d _ => generate_orbit d)
  · rintro ⟨F, rfl⟩
    exact image_fixed F
