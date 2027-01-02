import OMAStatements.S_mo_308840_c2

open OMA.S_mo_308840_c2

namespace GridClassification
noncomputable section

variable {n r p : ℕ} {X Y : Submodule ℝ (Fin n → ℝ)}

open MvPolynomial in
private def form (p : ℕ) (v : Fin r → X) : MvPolynomial (Fin r) ℝ :=
  ∑ j : Fin n, (∑ i, MvPolynomial.X i * C ((v i).val j)) ^ p

open MvPolynomial in
private lemma bound (v : Fin r → X) (i : Fin r) :
    degreeOf i (form p v) ≤ p := by
  unfold form
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (degreeOf_pow_le _ _ _).trans ?_
  apply mul_le_of_le_one_right (Nat.zero_le _)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
  apply (degreeOf_mul_C_le _ _ _).trans
  simp only [degreeOf_X]
  split <;> decide

open MvPolynomial in
private lemma evaluate (he : Even p) (v : Fin r → X) (c : Fin r → ℝ) :
    eval c (form p v) = power p (↑(∑ i, c i • v i) : Fin n → ℝ) := by
  simp [form, power, Finset.sum_apply, he.pow_abs]

private lemma interpolate (he : Even p) (v : Fin r → X) (w : Fin r → Y)
    (h : samples p X v = samples p Y w) (c : Fin r → ℝ) :
    power p (↑(∑ i, c i • v i) : Fin n → ℝ) =
    power p (↑(∑ i, c i • w i) : Fin n → ℝ) := by
  let f : Fin (p+1) → ℝ := fun k => k.val
  have hf : Function.Injective f := fun a b hab => Fin.ext (Nat.cast_injective hab)
  have H : form p v - form p w = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => Finset.univ.image f)
    · intro i
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_sub_le _ _ _).trans
        (max_le (bound v i) (bound w i)))
    · intro x hx
      choose a _ ha using fun i => Finset.mem_image.mp (hx i)
      rw [map_sub, sub_eq_zero, evaluate he, evaluate he, ← show (fun i => f (a i)) = x from funext ha]
      exact congrFun h a
  rw [← evaluate he, ← evaluate he, sub_eq_zero.mp H]

private def tables (p R r : ℕ) (X : Submodule ℝ (Fin n → ℝ)) : Set (Grid r p → ℝ) :=
  samples p X '' {v : Fin r → X | ∀ i, power p (v i).val ≤ (R : ℝ) ^ p}

private lemma coord (x : Fin n → ℝ) (j : Fin n) : |x j| ^ p ≤ power p x :=
  Finset.single_le_sum (f := fun i => |x i| ^ p) (fun _ _ => by positivity) (Finset.mem_univ j)

private lemma contPower (p : ℕ) (X : Submodule ℝ (Fin n → ℝ)) :
    Continuous (fun x : X => power p x.val) := by
  unfold power
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).abs.pow _

private lemma closed (hp : 0 < p) (R r : ℕ) (X : Submodule ℝ (Fin n → ℝ)) :
    IsClosed (tables p R r X) := by
  apply IsCompact.isClosed
  apply IsCompact.image
  · apply (isCompact_closedBall (0 : Fin r → X) (R : ℝ)).of_isClosed_subset
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le ((contPower p X).comp (continuous_apply i)) continuous_const
    · intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖(v i).val‖ ≤ (R : ℝ)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs]
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hp.ne').mp
        ((coord _ j).trans (hv i))
  · apply continuous_pi
    intro a
    exact (contPower p X).comp (continuous_finsetSum _ fun i _ =>
      (continuous_const (y := ((a i).val : ℝ))).smul (show Continuous (fun v : Fin r → X => v i) from continuous_apply i))

private lemma matchTables (hp : 0 < p) (R : ℕ)
    (h : ∀ q : Grid r p → ℚ, error p R X q = error p R Y q) :
    tables p R r X ⊆ tables p R r Y := by
  have hd : DenseRange (fun q : Grid r p → ℚ => fun a => (q a : ℝ)) :=
    DenseRange.piMap (f := fun _ => fun z : ℚ => (z : ℝ)) (fun _ => Rat.denseRange_cast)
  have H := hd.equalizer (Metric.continuous_infDist_pt (tables p R r X))
    (Metric.continuous_infDist_pt (tables p R r Y)) (funext h)
  have hn : (tables p R r Y).Nonempty := by
    refine ⟨_, (0 : Fin r → Y), ?_, rfl⟩
    intro i
    simp [power, hp.ne']

  intro t ht
  rw [(closed hp R r Y).mem_iff_infDist_zero hn, ← congrFun H t]
  exact Metric.infDist_zero_of_mem ht
private lemma transport (U : X ≃ₗ[ℝ] Y)
    (h : ∀ x : X, power p x.val = power p (U x).val) (R r : ℕ) :
    tables p R r X ⊆ tables p R r Y := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨fun i => U (v i), fun i => (h (v i)).symm.trans_le (hv i), ?_⟩
  funext a
  unfold samples
  rw [h (∑ i, ((a i).val : ℝ) • v i), map_sum]
  simp only [map_smul]

private lemma recover (hp : 0 < p) (he : Even p)
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (h : ∀ (R : ℕ) (q : Grid (Module.finrank ℝ X) p → ℚ),
          error p R X q = error p R Y q) :
    ∃ U : X ≃ₗ[ℝ] Y, ∀ x : X, power p x.val = power p (U x).val := by
  let b := Module.finBasis ℝ X
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => power p (b i).val)).bddAbove
  obtain ⟨R, hR⟩ := exists_nat_gt (max M 1)
  have hb : samples p X b ∈ tables p R (Module.finrank ℝ X) X := by
    refine ⟨b, ?_, rfl⟩
    intro i
    exact (hM (Set.mem_range_self i)).trans (((le_max_left M 1).trans hR.le).trans
      (le_self_pow₀ ((le_max_right M 1).trans hR.le) hp.ne'))
  obtain ⟨w, _, hw⟩ := matchTables hp R (h R) hb
  let L := b.constr ℝ w
  have hL : ∀ x : X, power p x.val = power p (L x).val := by
    intro x
    have H := interpolate he (fun i => b i) w hw.symm (b.equivFun x)
    rw [b.sum_equivFun x] at H
    unfold L
    rw [Module.Basis.constr_apply_fintype]
    exact H
  have hi : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hz := hL (x - y)
    rw [map_sub, hxy, sub_self] at hz
    have hz' : power p (x - y).val = 0 := by simpa [power, hp.ne'] using hz
    apply Subtype.ext
    funext j
    have hj := (coord (x - y).val j).trans hz'.le
    exact abs_eq_zero.mp ((pow_le_pow_iff_left₀ (abs_nonneg _) le_rfl hp.ne').mp
      (by rw [zero_pow hp.ne']; exact hj) |>.antisymm (abs_nonneg _))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := L)).mp hi
  exact ⟨LinearEquiv.ofBijective L ⟨hi, hs⟩, hL⟩

end
end GridClassification

open GridClassification in
theorem OMA.solution : type_of% @OMA.S_mo_308840_c2.main := by
  intro n p X Y hp he
  constructor
  · rintro ⟨U, h⟩
    refine ⟨U.finrank_eq, fun R q => ?_⟩
    have H := Set.Subset.antisymm (transport U h R (Module.finrank ℝ X))
      (transport U.symm (fun y => by simpa using (h (U.symm y)).symm) R _)
    exact congrArg (Metric.infDist (fun a => (q a : ℝ))) H
  · exact fun ⟨hd, h⟩ => recover hp he hd h
