import OMAStatements.S_mo_94657_c2
import Mathlib

namespace P94657
open OMA.S_mo_94657_c2 Topology

lemma part1 (M ι : Type) [TopologicalSpace M] (U : ι → Set M) (c : ι → ι → ι → M → ℂ) (hc : IsCocycle U c) :
    ComesFromZ1 U c ↔ ExpIsCoboundary U c := by
  constructor
  · rintro ⟨z, -, hzi, b, hb, hcb⟩
    refine ⟨fun i j x => Complex.exp (b i j x), ?_, fun _ _ _ _ => Complex.exp_ne_zero _, ?_⟩
    · intro i j x hx
      filter_upwards [hb i j x hx] with y hy
      rw [hy]
    · intro i j k x hx
      obtain ⟨m, hm⟩ := hzi i j k x hx
      have h1 : c i j k x = (b j k x - b i k x + b i j x) + m * (2 * Real.pi * Complex.I) := by
        rw [← hcb i j k x hx, hm]; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add, Complex.exp_sub,
        div_eq_mul_inv]
  · rintro ⟨g, hg, hg0, hcg⟩
    have hlog : ∀ i j, LocConstOn (U i ∩ U j) (fun x => Complex.log (g i j x)) := by
      intro i j x hx
      filter_upwards [hg i j x hx] with y hy
      rw [hy]
    refine ⟨fun i j k x => c i j k x -
      (Complex.log (g j k x) - Complex.log (g i k x) + Complex.log (g i j x)), ⟨?_, ?_⟩, ?_,
      fun i j x => Complex.log (g i j x), hlog, ?_⟩
    · rintro i j k x ⟨⟨hi, hj⟩, hk⟩
      filter_upwards [hc.1 i j k x ⟨⟨hi, hj⟩, hk⟩, hlog j k x ⟨hj, hk⟩, hlog i k x ⟨hi, hk⟩,
        hlog i j x ⟨hi, hj⟩] with y h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    · intro i j k l x hx
      linear_combination hc.2 i j k l x hx
    · rintro i j k x ⟨⟨hi, hj⟩, hk⟩
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (c i j k x -
        (Complex.log (g j k x) - Complex.log (g i k x) + Complex.log (g i j x))) = 1 by
          have n1 := hg0 j k x ⟨hj, hk⟩
          have n2 := hg0 i k x ⟨hi, hk⟩
          have n3 := hg0 i j x ⟨hi, hj⟩
          rw [Complex.exp_sub, hcg i j k x ⟨⟨hi, hj⟩, hk⟩, Complex.exp_add, Complex.exp_sub,
            Complex.exp_log n1, Complex.exp_log n2, Complex.exp_log n3]
          field_simp)
      exact ⟨m, hm⟩
    · intro i j k x _
      ring

lemma locConst_of_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {f : E → ℂ} (h : ∀ x ∈ s, HasFDerivAt f (0 : E →L[ℝ] ℂ) x) : LocConstOn s f := by
  intro x hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hs x hx
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun z hz => (h z (hb hz)).differentiableAt.differentiableWithinAt) (fun z hz => ?_) hy
    (Metric.mem_ball_self hr)
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
  exact (h z (hb hz)).fderiv

lemma part2 (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (A : ι → E → (E →L[ℝ] ℂ)) (f : ι → ι → E → ℂ)
    (hf : ∀ i j, ∀ x ∈ U i ∩ U j, HasFDerivAt (f i j) (A j x - A i x) x) :
    ComesFromZ1 U (fun i j k x => f j k x - f i k x + f i j x) ↔
      ∃ h : ι → ι → E → ℂ, (∀ i j, ∀ x ∈ U i ∩ U j, h i j x ≠ 0) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, h i j x * h j k x = h i k x) ∧
        ∀ i j, ∀ x ∈ U i ∩ U j, HasFDerivAt (h i j) (h i j x • (A j x - A i x)) x := by
  constructor
  · rintro ⟨z, -, hzi, b, hb, hcb⟩
    refine ⟨fun i j x => Complex.exp (f i j x - b i j x), fun _ _ _ _ => Complex.exp_ne_zero _, ?_, ?_⟩
    · intro i j k x hx
      obtain ⟨m, hm⟩ := hzi i j k x hx
      have h1 := hcb i j k x hx
      rw [← Complex.exp_add]
      have h2 : f i j x - b i j x + (f j k x - b j k x) =
          (f i k x - b i k x) + m * (2 * Real.pi * Complex.I) := by
        rw [← hm]; linear_combination h1
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro i j x hx
      have hb' : HasFDerivAt (b i j) (0 : E →L[ℝ] ℂ) x :=
        (hasFDerivAt_const (b i j x) x).congr_of_eventuallyEq (hb i j x hx)
      have := ((hf i j x hx).sub hb').cexp
      rwa [sub_zero] at this
  · rintro ⟨h, h0, hco, hd⟩
    have hcoc : IsCocycle U (fun i j k x => f j k x - f i k x + f i j x) := by
      constructor
      · intro i j k
        apply locConst_of_deriv (((hU i).inter (hU j)).inter (hU k))
        rintro x ⟨⟨hi, hj⟩, hk⟩
        have := ((hf j k x ⟨hj, hk⟩).sub (hf i k x ⟨hi, hk⟩)).add (hf i j x ⟨hi, hj⟩)
        convert! this using 1
        abel
      · intro i j k l x _
        ring
    rw [part1 E ι U _ hcoc]
    refine ⟨fun i j x => Complex.exp (f i j x) * (h i j x)⁻¹, ?_, ?_, ?_⟩
    · intro i j
      apply locConst_of_deriv ((hU i).inter (hU j))
      intro x hx
      have h1 := h0 i j x hx
      have h2 := (hf i j x hx).cexp.mul ((hasFDerivAt_inv' (𝕜 := ℝ) h1).comp x (hd i j x hx))
      convert! h2 using 1
      ext v
      simp
      field_simp
      ring
    · intro i j x hx
      exact mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (h0 i j x hx))
    · rintro i j k x ⟨⟨hi, hj⟩, hk⟩
      have n1 := h0 j k x ⟨hj, hk⟩
      have n2 := h0 i k x ⟨hi, hk⟩
      have n3 := h0 i j x ⟨hi, hj⟩
      have e1 := Complex.exp_ne_zero (f i k x)
      rw [Complex.exp_add, Complex.exp_sub, mul_inv, inv_inv, ← hco i j k x ⟨⟨hi, hj⟩, hk⟩]
      field_simp

end P94657

theorem OMA.solution : type_of% @OMA.S_mo_94657_c2.main :=
  ⟨P94657.part1, P94657.part2⟩
