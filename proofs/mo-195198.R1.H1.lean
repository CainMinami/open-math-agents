import OMAReductions.R_mo_195198_R1

/-!
First-exit probabilities for a walk with bounded jumps, mo-195198.R1.H1.
This uses the classical random walk representation of the Dirichlet solution
(compare M. Biskup, Theorem 2, https://www.math.ucla.edu/~biskup/PDFs/talks/GSO.pdf).
Here the jumps can be asymmetric. Conditioning on the first coordinate gives
harmonicity directly on the product space. The rightmost maximizer argument
uses a single positive jump of positive mass. No almost-sure stopping result
or candidate asymmetric law is needed for this implication.
-/

open MeasureTheory ProbabilityTheory Set

namespace BarrierWalk

noncomputable section

abbrev law (p : PMF ℤ) := Measure.infinitePi (fun _ : ℕ => p.toMeasure)

def shift (w : ℕ → ℤ) (i : ℕ) := w (i + 1)

def hit (n : ℕ) (s x : ℤ) : Set (ℕ → ℤ) :=
  {w | ∃ t : ℕ, (n : ℤ) ≤ s * (x + ∑ i ∈ Finset.range t, w i) ∧
    ∀ k < t, (x + ∑ i ∈ Finset.range k, w i).natAbs < n}

lemma measurable_hit (n : ℕ) (s x : ℤ) : MeasurableSet (hit n s x) := by
  simp only [hit, ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter
    (measurableSet_le measurable_const (by fun_prop)) ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt ?_ measurable_const
  exact (measurable_of_countable Int.natAbs).comp (by fun_prop)

lemma first_indep (p : PMF ℤ) : IndepFun (fun w : ℕ → ℤ => w 0) shift (law p) := by
  have hi : iIndepFun (fun (i : ℕ) (w : ℕ → ℤ) => w i) (law p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure)
      (X := fun _ (x : ℤ) => x) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
    hi.iIndep (S := {0}) (T := Set.range Nat.succ) (by simp)
  rw [iSup_singleton, iSup_range] at h
  rw [IndepFun_iff_Indep, show shift = fun (w : ℕ → ℤ) i => w (i + 1) from rfl,
    MeasurableSpace.comap_process_pi (fun (i : ℕ) (w : ℕ → ℤ) => w (i + 1))]
  exact h

lemma first_mass (p : PMF ℤ) (j : ℤ) (A : Set (ℕ → ℤ)) (hA : MeasurableSet A) :
    law p ({w | w 0 = j} ∩ shift ⁻¹' A) = p j * law p A := by
  have hm : Measurable shift := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have ht : (law p).map shift = law p :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => p.toMeasure) Nat.succ_injective
  have hf : (law p).map (fun w => w 0) = p.toMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) 0
  have h := (first_indep p).measure_inter_preimage_eq_mul {j} A (measurableSet_singleton j) hA
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton j),
    ← Measure.map_apply hm hA, ht, hf, p.toMeasure_apply_singleton j (measurableSet_singleton j)] at h
  exact h

lemma restart (n : ℕ) (s x : ℤ) (hs : s = 1 ∨ s = -1)
    (hx : x ∈ Ioo (-(n : ℤ)) n) (w : ℕ → ℤ) :
    w ∈ hit n s x ↔ shift w ∈ hit n s (x + w 0) := by
  have hsum (k : ℕ) :
      x + ∑ i ∈ Finset.range (k + 1), w i = x + w 0 + ∑ i ∈ Finset.range k, shift w i := by
    rw [Finset.sum_range_succ', add_comm _ (w 0), ← add_assoc]
    rfl
  obtain ⟨hl, hr⟩ := hx
  constructor
  · rintro ⟨_ | t, ht, h⟩
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero] at ht
      rcases hs with rfl | rfl <;> simp at ht <;> omega
    · refine ⟨t, by rwa [hsum] at ht, fun k hk => ?_⟩
      rw [← hsum]
      exact h (k + 1) (by omega)
  · rintro ⟨t, ht, h⟩
    refine ⟨t + 1, by rwa [hsum], ?_⟩
    rintro (_ | k) hk
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      omega
    · rw [hsum]
      exact h k (by omega)

def chance (p : PMF ℤ) (n : ℕ) (s x : ℤ) : ℝ := (law p).real (hit n s x)

lemma off_support {p : PMF ℤ} {a b : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {j : ℤ} (hj : j ∉ Finset.Icc (-(a : ℤ)) b) : p j = 0 := by
  by_contra h
  exact hj (Finset.mem_Icc.mpr (hp ((p.mem_support_iff j).mpr h)))

lemma average {p : PMF ℤ} {a b n : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    (s x : ℤ) (hs : s = 1 ∨ s = -1) (hx : x ∈ Ioo (-(n : ℤ)) n) :
    chance p n s x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * chance p n s (x + j) := by
  let U (j : ℤ) := {w : ℕ → ℤ | w 0 = j} ∩ shift ⁻¹' hit n s (x + j)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)
  have hm (j : ℤ) : MeasurableSet (U j) :=
    ((measurableSet_singleton j).preimage (measurable_pi_apply 0)).inter
      ((measurable_hit _ _ _).preimage (measurable_pi_lambda _ fun _ => measurable_pi_apply _))
  have hu : hit n s x = ⋃ j, U j := by
    ext w
    rw [restart n s x hs hx w, Set.mem_iUnion]
    exact ⟨fun h => ⟨w 0, rfl, h⟩, by rintro ⟨j, hj, h⟩; exact hj.symm ▸ h⟩
  have he (j : ℤ) : law p (U j) = p j * law p (hit n s (x + j)) :=
    first_mass p j _ (measurable_hit _ _ _)
  have hz (j : ℤ) (hj : j ∉ Finset.Icc (-(a : ℤ)) b) : law p (U j) = 0 := by
    rw [he, off_support hp hj, zero_mul]
  unfold chance
  simp only [measureReal_def]
  rw [hu, measure_iUnion hd hm, tsum_eq_sum hz,
    ENNReal.toReal_sum (fun j _ => measure_ne_top (law p) (U j))]
  simp only [he, ENNReal.toReal_mul]

lemma outside (p : PMF ℤ) {n : ℕ} {x : ℤ} (hx : n ≤ x.natAbs) (s : ℤ) :
    chance p n s x = if (n : ℤ) ≤ s * x then 1 else 0 := by
  split
  next h =>
    have hU : hit n s x = univ := by
      exact Set.eq_univ_of_forall fun w => ⟨0, by simpa using h, by simp⟩
    simp [chance, hU, measureReal_def]
  next h =>
    have hE : hit n s x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨_ | t, ht, ht'⟩
      · exact h (by simpa using ht)
      · exact (not_lt.mpr hx) (by simpa using ht' 0 (by omega))
    simp [chance, hE]

/-- On the interval extended by all possible overshoots, a harmonic function
with zero boundary values vanishes. The rightmost absolute maximizer must
lie on the boundary or fail the averaging equation. -/
lemma zero_of_boundary {p : PMF ℤ} {a b n : ℕ} (hb : 0 < b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hp' : p b ≠ 0) (f : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), f x = 0)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), f x = 0)
    (ha : ∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
      f x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * f (x + j)) :
    ∀ z ∈ Icc (1 - (n : ℤ) - a) ((n : ℤ) + b - 1), f z = 0 := by
  intro z hz
  by_contra hne
  let D := Finset.Icc (1 - (n : ℤ) - a) ((n : ℤ) + b - 1)
  let J := Finset.Icc (-(a : ℤ)) (b : ℤ)
  have hzD : z ∈ D := Finset.mem_Icc.mpr hz
  obtain ⟨y, hy, hmax⟩ := D.exists_max_image (fun x => |f x|) ⟨z, hzD⟩
  let M := D.filter (fun x => |f x| = |f y|)
  have hM : M.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  let x := M.max' hM
  obtain ⟨hx, hxy⟩ := Finset.mem_filter.mp (show x ∈ M from M.max'_mem hM)
  have hpos : 0 < |f x| := hxy.symm ▸ (abs_pos.mpr hne).trans_le (hmax z hzD)
  obtain ⟨hxl, hxr⟩ := Finset.mem_Icc.mp hx
  have hi : x ∈ Ioo (-(n : ℤ)) (n : ℤ) := by
    constructor
    · by_contra! h
      simp [hl x ⟨hxl, h⟩] at hpos
    · by_contra! h
      simp [hr x ⟨h, hxr⟩] at hpos
  have hmem (j : ℤ) (hj : j ∈ J) : x + j ∈ D := by
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle (j : ℤ) (hj : j ∈ J) : |f (x + j)| ≤ |f x| :=
    (hmax _ (hmem j hj)).trans_eq hxy.symm
  have hbJ : (b : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hlt : |f (x + b)| < |f x| := by
    refine lt_of_le_of_ne (hle b hbJ) fun heq => ?_
    have hmb : x + b ∈ M := Finset.mem_filter.mpr ⟨hmem b hbJ, heq.trans hxy⟩
    have : x + b ≤ x := Finset.le_max' M _ hmb
    omega
  have hmass : ∑ j ∈ J, (p j).toReal = 1 := by
    have hsum : ∑ j ∈ J, p j = 1 :=
      (tsum_eq_sum (f := p) (fun j hj => off_support hp hj)).symm.trans p.tsum_coe
    rw [← ENNReal.toReal_sum (fun j _ => p.apply_ne_top j), hsum, ENNReal.toReal_one]
  apply lt_irrefl |f x|
  calc
    |f x| = |∑ j ∈ J, (p j).toReal * f (x + j)| := congrArg abs (ha x hi)
    _ ≤ ∑ j ∈ J, |(p j).toReal * f (x + j)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ j ∈ J, (p j).toReal * |f x| := by
      simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact Finset.sum_lt_sum
        (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) ENNReal.toReal_nonneg)
        ⟨b, hbJ, mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos hp' (p.apply_ne_top b))⟩
    _ = |f x| := by rw [← Finset.sum_mul, hmass, one_mul]

/-- The Dirichlet data determine the difference of the two exit probabilities
at every starting point between the barriers and on the overshoot strips. -/
theorem representation {p : PMF ℤ} {a b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hp' : p b ≠ 0) (h : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), h x = -1)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), h x = 1)
    (ha : ∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
      h x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * h (x + j))
    (z : ℤ) (hz : z ∈ Icc (1 - (n : ℤ) - a) ((n : ℤ) + b - 1)) :
    chance p n 1 z - chance p n (-1) z = h z := by
  let f (x : ℤ) := chance p n 1 x - chance p n (-1) x - h x
  apply sub_eq_zero.mp
  refine zero_of_boundary hb hp hp' f ?_ ?_ ?_ z hz
  · intro x hx
    have hx' := hx.2
    have he : n ≤ x.natAbs := by omega
    simp [f, hl x hx, outside p he, show ¬(n : ℤ) ≤ x by omega,
      show (n : ℤ) ≤ -x by omega]
  · intro x hx
    have hx' := hx.1
    have he : n ≤ x.natAbs := by omega
    simp [f, hr x hx, outside p he, hx', show ¬(n : ℤ) ≤ -x by omega]
  · intro x hx
    dsimp only [f]
    rw [average hp 1 x (Or.inl rfl) hx, average hp (-1) x (Or.inr rfl) hx, ha x hx]
    simp only [mul_sub, Finset.sum_sub_distrib]

end
end BarrierWalk

open BarrierWalk in
theorem OMA.solution : OMA.R_mo_195198_R1.H1 := by
  intro p a b n _ hb hn hp _ hp' h hl hr ha h0
  have hrep := representation hb hn hp hp' h hl hr ha 0 ⟨by omega, by omega⟩
  rw [h0, sub_eq_zero] at hrep
  have heq := (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (law p) (hit n 1 0)) (measure_ne_top (law p) (hit n (-1) 0))).mp hrep
  simpa only [hit, zero_add, law] using heq
