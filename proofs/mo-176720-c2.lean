import OMAStatements.S_mo_176720_c2

open MeasureTheory Metric Set OMA.S_mo_176720_c2

namespace TorusBMO

variable {n : ℕ} {u : Torus n → ℝ} {s t : Set (Torus n)}

private lemma positive (hs : IsOpen s) (hne : s.Nonempty) : 0 < volume.real s :=
  ENNReal.toReal_pos (hs.measure_pos volume hne).ne' (measure_ne_top _ _)

private lemma intDev (hu : Integrable u volume) (c : ℝ) :
    Integrable (fun y => |u y - c|) volume :=
  (hu.sub (integrable_const c)).abs

private lemma restrictDev (hu : Integrable u volume) (c : ℝ) (hst : s ⊆ t) :
    (∫ y in s, |u y - c|) ≤ ∫ y in t, |u y - c| :=
  setIntegral_mono_set (intDev hu c).integrableOn
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hst)

private lemma changeCenter (hu : Integrable u volume) (a b : ℝ) :
    (∫ y in s, |u y - a|) ≤ (∫ y in s, |u y - b|) + volume.real s * |b - a| := by
  have h := integral_mono (μ := volume.restrict s) (intDev hu a).integrableOn
    (((intDev hu b).add (integrable_const |b - a|)).integrableOn)
    (fun y => show |u y - a| ≤ |u y - b| + |b - a| from abs_sub_le _ _ _)
  simp only [Pi.add_apply, integral_add (intDev hu b).integrableOn
    (integrable_const |b - a|), setIntegral_const, smul_eq_mul] at h
  exact h

private lemma compareCenters (hu : Integrable u volume) (a b : ℝ) :
    volume.real s * |a - b| ≤ (∫ y in s, |u y - a|) + ∫ y in s, |u y - b| := by
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_add
    (intDev hu a).integrableOn (intDev hu b).integrableOn]
  apply integral_mono (integrable_const _) ((intDev hu a).integrableOn.add (intDev hu b).integrableOn)
  intro y
  change |a - b| ≤ |u y - a| + |u y - b|
  simpa only [abs_sub_comm a (u y)] using abs_sub_le a (u y) b

private lemma boundOsc (hu : Integrable u volume) (a : ℝ) (hv : 0 < volume.real s) :
    osc u s ≤ (2 * (∫ y in s, |u y - a|)) / volume.real s := by
  have h : volume.real s * |avg u s - a| ≤ ∫ y in s, |u y - a| := by
    rw [← abs_of_pos hv, ← abs_mul, mul_sub, avg, ← mul_assoc,
      mul_inv_cancel₀ hv.ne', one_mul, ← smul_eq_mul, ← setIntegral_const,
      ← integral_sub hu.integrableOn (integrable_const a)]
    exact abs_integral_le_integral_abs
  unfold osc
  rw [avg, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hv.le
  have hc := changeCenter (s := s) hu (avg u s) a
  rw [abs_sub_comm a] at hc
  linarith

private def controlled (d : ℝ) (x : Torus n) : Prop :=
  ∃ K : ℝ, ∀ (u : Torus n → ℝ), Integrable u volume → ∀ M : ℝ,
    (∀ z, osc u (ball z d) ≤ M) →
    (∫ y in ball x d, |u y - avg u (ball 0 d)|) ≤ K * M

private lemma localDev {d M : ℝ} (hd : 0 < d) (x : Torus n)
    (h : ∀ z, osc u (ball z d) ≤ M) :
    (∫ y in ball x d, |u y - avg u (ball x d)|) ≤ volume.real (ball x d) * M :=
  (inv_mul_le_iff₀ (positive isOpen_ball ⟨x, mem_ball_self hd⟩)).mp (h x)

-- Transfer a uniform estimate across an overlap of positive volume.
private lemma transfer {d : ℝ} (hd : 0 < d) {x z : Torus n}
    (hx : controlled d x) (hz : z ∈ ball x d) : controlled d z := by
  obtain ⟨K, hk⟩ := hx
  let B := ball z d
  let I := B ∩ ball x d
  have hi : 0 < volume.real I :=
    positive (isOpen_ball.inter isOpen_ball) ⟨z, mem_ball_self hd, hz⟩
  let L := (volume.real B + K) / volume.real I
  refine ⟨volume.real B + volume.real B * L, ?_⟩
  intro u hu M h
  let a := avg u B
  let b := avg u (ball 0 d)
  have hB := localDev hd z h
  have hab : |a - b| ≤ L * M := by
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ hi, mul_comm, add_mul]
    exact (compareCenters (s := I) hu a b).trans (add_le_add
      ((restrictDev hu a inter_subset_left).trans hB)
      ((restrictDev hu b inter_subset_right).trans (hk u hu M h)))
  rw [add_mul, mul_assoc]
  exact (changeCenter hu b a).trans (add_le_add hB
    (mul_le_mul_of_nonneg_left hab (positive isOpen_ball ⟨z, mem_ball_self hd⟩).le))

private lemma propagate {d : ℝ} (hd : 0 < d) (x : Torus n) : controlled d x := by
  let A : Set (Torus n) := {z | controlled d z}
  have hA : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      exact Metric.isOpen_iff.mpr fun z hz =>
        ⟨d, hd, fun _ hw h => hz (transfer hd h (mem_ball_comm.mp hw))⟩
    · exact Metric.isOpen_iff.mpr fun z hz => ⟨d, hd, fun _ hw => transfer hd hz hw⟩
  have h0 : (0 : Torus n) ∈ A :=
    ⟨volume.real (ball (0 : Torus n) d), fun _ _ _ h => localDev hd 0 h⟩
  change x ∈ A
  rw [hA.eq_univ ⟨0, h0⟩]
  exact mem_univ _

private lemma coverIntegral (F : Finset (Torus n)) (d : ℝ)
    (hc : ∀ x, ∃ z ∈ F, x ∈ ball z d) (hu : Integrable u volume) (hn : ∀ x, 0 ≤ u x) :
    (∫ y, u y) ≤ ∑ z ∈ F, ∫ y in ball z d, u y := by
  let f := fun z : Torus n => (ball z d).indicator u
  have hf : ∀ z ∈ F, Integrable (f z) volume :=
    fun _ _ => hu.indicator measurableSet_ball
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finsetSum F hf]
  apply integral_mono hu (integrable_finsetSum F hf)
  intro x
  obtain ⟨z, hz, hx⟩ := hc x
  exact le_trans (le_of_eq (indicator_of_mem hx u).symm)
    (Finset.single_le_sum (f := fun i => f i x)
      (fun _ _ => indicator_nonneg (fun y _ => hn y) x) hz)

end TorusBMO

open TorusBMO

theorem OMA.solution : type_of% @OMA.S_mo_176720_c2.main := by
  classical
  intro n r hr
  let d := r / 4
  have hd : 0 < d := by unfold d; positivity
  have hcover : (univ : Set (Torus n)) ⊆ ⋃ z : Torus n, ball z d :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hd⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Torus n => ball z d) (fun _ => isOpen_ball) hcover
  have hc : ∀ x : Torus n, ∃ z ∈ F, x ∈ ball z d :=
    fun x => by
      obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
      exact ⟨z, hz, hx⟩
  have hne : F.Nonempty := by
    obtain ⟨z, hz, _⟩ := hc 0
    exact ⟨z, hz⟩
  obtain ⟨w, _, hw⟩ := F.exists_min_image (fun z => volume.real (ball z d)) hne
  let v := volume.real (ball w d)
  have hv : 0 < v := positive isOpen_ball ⟨w, mem_ball_self hd⟩
  have hall := fun x : Torus n => propagate hd x
  unfold controlled at hall
  choose K hK using hall
  let D := ∑ z ∈ F, K z
  let C := max 1 (2 * D / v)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro u hu M hM hsmall x t ht
  by_cases h : 2 * t ≤ r
  · exact (hsmall x t ht h).trans (le_mul_of_one_le_left hM hC)
  have hlocal := fun z => hsmall z d hd (by unfold d; linarith)
  let b := avg u (ball 0 d)
  have hglobal : (∫ y, |u y - b|) ≤ D * M := by
    apply (coverIntegral F d hc (intDev hu b) (fun _ => abs_nonneg _)).trans
    unfold D
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => hK z u hu M hlocal
  obtain ⟨z, hz, hx⟩ := hc x
  have hsub : ball z d ⊆ ball x t := by
    apply ball_subset_ball'
    have hdist : dist z x < d := mem_ball.mp (mem_ball_comm.mp hx)
    unfold d at *
    linarith
  have hvol : v ≤ volume.real (ball x t) := (hw z hz).trans (measureReal_mono hsub)
  have hdev : (∫ y in ball x t, |u y - b|) ≤ D * M := by
    have hle := restrictDev hu b (subset_univ (ball x t))
    rw [setIntegral_univ] at hle
    exact hle.trans hglobal
  apply (boundOsc hu b (hv.trans_le hvol)).trans
  apply (div_le_iff₀ (hv.trans_le hvol)).mpr
  calc
    _ ≤ 2 * (D * M) := by gcongr
    _ = (2 * D / v) * M * v := by field_simp
    _ ≤ C * M * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) hv.le
    _ ≤ C * M * volume.real (ball x t) :=
      mul_le_mul_of_nonneg_left hvol (mul_nonneg (zero_le_one.trans hC) hM)
