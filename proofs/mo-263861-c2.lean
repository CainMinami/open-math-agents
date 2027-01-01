import OMAStatements.S_mo_263861_c2

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace OMA.S_mo_263861_c2

private lemma frame (p q : ℂ) :
    ∃ f : ℂ → ℂ, Isometry f ∧ MeasurePreserving f volume volume ∧
      f p = 0 ∧ f q = ↑(dist p q) := by
  obtain ⟨u, hu, he⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * (q - p) = ↑(dist p q) := by
    rw [dist_comm, dist_eq_norm]
    by_cases h : q - p = 0
    · exact ⟨1, by simp, by simp [h]⟩
    exact ⟨↑‖q - p‖ / (q - p), by simp [norm_ne_zero_iff.mpr h],
      div_mul_cancel₀ _ h⟩
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := {
    toFun := fun z => u * z
    invFun := fun z => u⁻¹ * z
    left_inv := fun z => inv_mul_cancel_left₀ hne z
    right_inv := fun z => mul_inv_cancel_left₀ hne z
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := by intro r z; exact mul_smul_comm r u z
    norm_map' := by intro z; change ‖u * z‖ = _; rw [norm_mul, hu, one_mul] }
  refine ⟨fun z => e (-p + z), e.isometry.comp (isometry_add_left (-p)),
    e.measurePreserving.comp (measurePreserving_add_left volume (-p)), by simp, ?_⟩
  change u * (-p + q) = _
  rwa [add_comm, ← sub_eq_add_neg]

private def box (f : ℂ → ℂ) (c w h : ℝ) : Set ℂ :=
  (measurableEquivRealProd ∘ f) ⁻¹'
    (Set.Icc (c-w) (c+w) ×ˢ Set.Icc (-h) h)

private lemma area {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume)
    (c w h : ℝ) (hw : 0 ≤ w) :
    volume (box f c w h) = ENNReal.ofReal (2*w*(2*h)) := by
  unfold box
  rw [(volume_preserving_equiv_real_prod.comp hf).measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ c+w-(c-w))]
  congr 1
  ring

private lemma visit (k : ℕ) (p q : ℂ) (xs : Fin k → ℂ) :
    dist p q ≤ pathLength k p q xs ∧
    ∀ i, dist p (xs i) + dist (xs i) q ≤ pathLength k p q xs := by
  induction k generalizing p with
  | zero => exact ⟨le_rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [pathLength]
    obtain ⟨h, h'⟩ := ih (xs 0) (fun i => xs i.succ)
    constructor
    · exact (dist_triangle p (xs 0) q).trans (by gcongr)
    intro i
    cases i using Fin.cases with
    | zero => exact add_le_add_right h _
    | succ i =>
      specialize h' i
      linarith [dist_triangle p (xs 0) (xs i.succ)]

private lemma outer (z : ℂ) (d L b : ℝ) (hb : 0 ≤ b) (hb2 : b^2 = L^2-d^2)
    (hz : dist 0 z + dist z (d : ℂ) ≤ L) :
    z.re ∈ Set.Icc (d/2-L/2) (d/2+L/2) ∧ z.im ∈ Set.Icc (- (b/2)) (b/2) := by
  rw [dist_zero_left, dist_eq_norm] at hz
  have h₁ := abs_le.mp (abs_re_le_norm z)
  have h₂ := abs_le.mp (abs_re_le_norm (z - ↑d))
  simp only [sub_re, ofReal_re] at h₂
  have ht : ‖z + conj ((d : ℂ) - z)‖ ≤ L := by
    apply (norm_add_le _ _).trans
    rwa [norm_conj, norm_sub_rev]
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  simp only [Complex.sq_norm, normSq_apply, add_re, conj_re, sub_re, ofReal_re,
    add_im, conj_im, sub_im, ofReal_im] at hs
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  change - (b/2) ≤ z.im ∧ z.im ≤ b/2
  rw [← abs_le]
  nlinarith [sq_abs z.im]

private lemma halfBound (t a b x y r : ℝ) (ht : 0 < t) (ha : 0 ≤ a)
    (ha' : a ≤ t) (hb : b^2 = t^2-a^2)
    (hx : - (t/4) ≤ x ∧ x ≤ t/4) (hy : - (b/4) ≤ y ∧ y ≤ b/4)
    (hr : r^2 = (a/2+x)^2+y^2) :
    t*r ≤ t^2/2 + a*x := by
  have hp : 0 ≤ t^2/2 + a*x := by
    nlinarith [mul_le_mul_of_nonneg_left hx.1 ha]
  have h1 : 0 ≤ b^2 * (t^2/16-x^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)])
  have h2 : 0 ≤ t^2 * (b^2/16-y^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)])
  have h3 : (t*r)^2 ≤ (t^2/2+a*x)^2 := by
    rw [mul_pow, hr]
    rw [hb] at h1 h2
    have h4 : 0 ≤ t^2 * (t^2-a^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith only [h1,h2,h4]
  nlinarith only [h3,hp]

private lemma innerBox (t a b c : ℝ) (ht : 0 < t) (ha : 0 ≤ a)
    (ha' : a ≤ t) (hb : b^2 = t^2-a^2) (z : ℂ)
    (hx : z.re ∈ Set.Icc (c+a/2-t/4) (c+a/2+t/4))
    (hy : z.im ∈ Set.Icc (- (b/4)) (b/4)) :
    dist (c : ℂ) z + dist z (↑(c+a) : ℂ) ≤ t := by
  obtain ⟨hxl,hxu⟩ := hx
  have h₁ := halfBound t a b (z.re-(c+a/2)) z.im (dist (c : ℂ) z)
    ht ha ha' hb ⟨by linarith, by linarith⟩ hy (by
      simp [dist_eq_norm, Complex.sq_norm, normSq_apply]; ring)
  have h₂ := halfBound t a b (c+a/2-z.re) z.im (dist z (↑(c+a) : ℂ))
    ht ha ha' hb ⟨by linarith, by linarith⟩ hy (by
      simp [dist_eq_norm, Complex.sq_norm, normSq_apply]; ring)
  apply le_of_mul_le_mul_left _ ht
  linarith

private lemma boxes {f : ℂ → ℂ} (hi : Isometry f) (hf : MeasurePreserving f volume volume)
    (t a b : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (ha' : a ≤ t) (hb : b^2 = t^2-a^2)
    (k : ℕ) (c : ℝ) (q : ℂ) (hq : f q = ↑(c+k*a)) :
    ∃ S : Fin k → Set ℂ, (∀ i, volume (S i) = ENNReal.ofReal (t*b/4)) ∧
      ∀ xs : Fin k → ℂ, (∀ i, xs i ∈ S i) → ∀ y : ℂ,
        pathLength k y q xs ≤ dist (f y) (c : ℂ) + k*t := by
  induction k generalizing c with
  | zero =>
    simp at hq
    refine ⟨fun _ => ∅, fun i => Fin.elim0 i, fun xs _ y => ?_⟩
    simp [pathLength, ← hq, hi.dist_eq]
  | succ k ih =>
    obtain ⟨S,hS,hpath⟩ := ih (c+a) (by rw [hq, Nat.cast_succ]; congr 1; ring)
    let B := box f (c+a/2) (t/4) (b/4)
    refine ⟨Fin.cons B S, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        change volume B = _
        unfold B
        rw [area hf _ _ _ (by positivity)]
        congr 1
        ring
      | succ i => simpa using hS i
    intro xs hx y
    have hm : xs 0 ∈ B := hx 0
    have hstep := innerBox t a b c ht ha ha' hb (f (xs 0)) hm.1 hm.2
    have htail := hpath (fun j => xs j.succ) (fun j => by simpa using hx j.succ) (xs 0)
    have htri := dist_triangle (f y) (c : ℂ) (f (xs 0))
    rw [hi.dist_eq] at htri
    rw [pathLength, Nat.cast_succ]
    linarith

end OMA.S_mo_263861_c2
open OMA.S_mo_263861_c2

theorem OMA.solution : type_of% @OMA.S_mo_263861_c2.main := by
  intro k hk p q L
  dsimp only
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hd : dist p q ≤ L
  · have hL := dist_nonneg.trans hd
    let b := Real.sqrt (L^2 - dist p q ^ 2)
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hb2 : b^2 = L^2 - dist p q ^ 2 :=
      Real.sq_sqrt (by nlinarith [dist_nonneg (x := p) (y := q)])
    obtain ⟨f,hi,hf,hp,hq⟩ := frame p q
    constructor
    · rcases hL.eq_or_lt with h0 | ht
      · subst L
        simp [zero_pow hk.ne']
      obtain ⟨S,hS,hpath⟩ := boxes hi hf (L/k) (dist p q/k) (b/k)
        (by positivity) (by positivity) (div_le_div_of_nonneg_right hd hk'.le)
        (by rw [div_pow, div_pow, div_pow, hb2, sub_div]) k 0 q
        (by rw [zero_add, mul_div_cancel₀ _ hk'.ne', hq])
      have hm : volume (Set.univ.pi S) ≤ hopVolume k p q L := by
        apply measure_mono
        intro xs hx
        have h := hpath xs (fun i => hx i (Set.mem_univ _)) p
        simpa [hp, mul_div_cancel₀ _ hk'.ne'] using h
      rw [volume_pi_pi] at hm
      have he : L / k * (b / k) / 4 = L * b / (4 * (k : ℝ)^2) := by field_simp
      simpa [hS, he, b] using hm
    · let B := box f (dist p q/2) (L/2) (b/2)
      have hm : hopVolume k p q L ≤ volume (Set.univ.pi (fun _ : Fin k => B)) := by
        apply measure_mono
        intro xs hx i _
        have h := ((visit k p q xs).2 i).trans hx
        have hz : dist 0 (f (xs i)) + dist (f (xs i)) (↑(dist p q) : ℂ) ≤ L := by
          rw [← hp, ← hq, hi.dist_eq, hi.dist_eq]
          exact h
        exact outer _ _ _ _ hb hb2 hz
      have he : volume B = ENNReal.ofReal (L*b) := by
        unfold B
        rw [area hf _ _ _ (by positivity)]
        congr 1
        ring
      rw [volume_pi_pi] at hm
      simpa [he,b] using hm
  · have hem : hopVolume k p q L = 0 := by
      unfold hopVolume
      have hset : {xs : Fin k → ℂ | pathLength k p q xs ≤ L} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun xs hx => hd ((visit k p q xs).1.trans hx))
      rw [hset, measure_empty]
    have hn : L * Real.sqrt (L^2-dist p q^2) ≤ 0 := by
      rcases le_total L 0 with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)
      rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [not_le.mp hd]), mul_zero]
    rw [hem, ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn (by positivity)),
      zero_pow hk.ne']
    exact ⟨le_rfl,bot_le⟩
