import OMAStatements.S_mo_427816_c2
import Mathlib

namespace OMA_Helpers
open Filter Set OMA.S_mo_427816_c2
open scoped ContDiff

theorem op_local {X U V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : (X → U) → X → V} (hT : Op X T) {s : Set X} (hs : IsOpen s) :
    ∀ f g : X → U, EqOn f g s → EqOn (T f) (T g) s := by
  induction hT with
  | mat L =>
    intro f g h x hx
    simp only [h hx]
  | partialD v =>
    intro f g h x hx
    unfold diff
    apply Filter.EventuallyEq.deriv_eq
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have hm : s ∈ nhds (x + (0 : ℝ) • v) := by
      simpa using hs.mem_nhds hx
    filter_upwards [hc.preimage_mem_nhds hm] with t ht
    exact h ht
  | add _ _ ihA ihB =>
    intro f g h x hx
    simp only [ihA f g h hx, ihB f g h hx]
  | comp _ _ ihB ihA =>
    intro f g h
    exact ihB _ _ (ihA f g h)

theorem criterion : TransferCriterion := by
  intro X U V W _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ a r hr S h1 h2 hC hP
  have hS : IsOpen S := Metric.isOpen_ball
  refine ⟨fun hE => ⟨?_, ?_⟩, ?_⟩
  · intro u f hu hf hconv
    refine (hE f hf).1 ?_
    intro x hx
    have h := hconv W D₂ h2 {x} (by simpa using hx) isCompact_singleton
    have h' := h.tendsto_at (mem_singleton x)
    have h0 : (fun i => D₂ (D₁ (u i)) x) = fun _ => 0 := by
      funext i
      exact (hC (u i) (hu i)).2 hx
    rw [h0] at h'
    exact (tendsto_nhds_unique h' tendsto_const_nhds)
  · intro hD f hf hBf
    obtain ⟨u, hu, hAu⟩ := (hE f hf).1 hBf
    obtain ⟨q, hq, hqc⟩ := hD u hu
    refine ⟨fun i => D₁ (q i), fun i => hP.1 _ (hq i), ?_⟩
    intro Z _ _ T hT K hK hKc
    have h := hqc Z (fun f => T (D₁ f)) (Op.comp hT h1) K hK hKc
    exact h.congr_right (fun x hx => op_local hT hS _ _ hAu (hK hx))
  · intro hR hD f hf
    constructor
    · intro hBf
      obtain ⟨p, hp, hpc⟩ := hD f hf hBf
      choose u hu hAu using fun i => ((hP.2 (p i) (hp i).1).1 (hp i).2)
      refine hR u f (fun i => (hu i).1.contDiffOn) hf ?_
      have : (fun i => D₁ (u i)) = p := funext hAu
      rw [this]
      exact hpc
    · rintro ⟨u, hu, hAu⟩ x hx
      rw [← op_local h2 hS _ _ hAu hx]
      exact (hC u hu).2 hx

noncomputable def D1 : (ℝ → ℝ) → ℝ → ℝ := fun f x => (0 : ℝ →L[ℝ] ℝ) (f x)
noncomputable def D2 : (ℝ → ℝ) → ℝ → ℝ :=
  fun f x => diff (1 : ℝ) f x + (-ContinuousLinearMap.id ℝ ℝ) (f x)

theorem D1_eq (u : ℝ → ℝ) : D1 u = 0 := by
  funext x; simp [D1]

theorem D2_eq (f : ℝ → ℝ) (x : ℝ) : D2 f x = deriv f x - f x := by
  have : deriv (fun t : ℝ => f (x + t)) 0 = deriv f x := by
    rw [deriv_comp_const_add]; simp
  simp [D2, diff, this, sub_eq_add_neg]

theorem D2_zero : D2 0 = 0 := by
  funext x
  rw [D2_eq]
  simp

theorem poly_zero : Poly (0 : ℝ → ℝ) :=
  ⟨contDiff_const, fun l x v => ⟨0, fun t => by simp⟩⟩

theorem not_uncond : ¬ UnconditionalTransfer := by
  intro h
  have h1 := h ℝ ℝ ℝ ℝ D1 D2 0 1 one_pos (Op.mat _) (Op.add (Op.partialD 1) (Op.mat _))
    (by
      intro u _
      rw [D1_eq, D2_zero]
      exact ⟨contDiffOn_const, fun _ _ => rfl⟩)
    (by
      refine ⟨fun u _ => ?_, fun f hf => ⟨fun hB => ?_, ?_⟩⟩
      · rw [D1_eq]
        exact ⟨poly_zero, D2_zero⟩
      · refine ⟨0, poly_zero, ?_⟩
        rw [D1_eq]
        obtain ⟨p, hp⟩ := hf.2 (ContinuousLinearMap.id ℝ ℝ) 0 1
        have hfp : f = fun t => p.eval t := by
          funext t
          simpa using (hp t).symm
        have hd : p.derivative = p := by
          apply Polynomial.funext
          intro x
          have := congrFun hB x
          rw [D2_eq, hfp, Polynomial.deriv] at this
          simpa [sub_eq_zero] using this
        have hp0 : p = 0 := by
          by_contra hne
          have := Polynomial.degree_derivative_lt hne
          rw [hd] at this
          exact lt_irrefl _ this
        rw [hfp, hp0]
        funext t
        simp
      · rintro ⟨u, _, hu⟩
        rw [← hu, D1_eq, D2_zero])
  obtain ⟨u, _, hu⟩ := (h1 Real.exp Real.contDiff_exp.contDiffOn).1
    (fun x _ => by rw [D2_eq]; simp)
  have h0 := hu (Metric.mem_ball_self one_pos)
  rw [D1_eq] at h0
  simp at h0

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_427816_c2.main := by
  exact ⟨OMA_Helpers.not_uncond, OMA_Helpers.criterion⟩
