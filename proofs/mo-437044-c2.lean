import OMAStatements.S_mo_437044_c2

open OMA.S_mo_437044_c2
open scoped Manifold ContDiff Topology

namespace ConjugateAtlasProof

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M]

private theorem twice (z : V n) : C n (C n z) = z := by
  ext i
  simp [C]

private noncomputable def conjugation (n : ℕ) : V n ≃ₜ V n where
  toFun := C n
  invFun := C n
  left_inv := twice
  right_inv := twice
  continuous_toFun := (C n).continuous
  continuous_invFun := (C n).continuous

private noncomputable def idx (n : ℕ) [ChartedSpace (V n) M] (x : M) : ↥(atlas (V n) M) :=
  ⟨chartAt (V n) x, chart_mem_atlas (V n) x⟩

private theorem transport (h : SelfConjugate n M) : ConjugateGluing n M := by
  obtain ⟨f, hf⟩ := h
  let b := fun i : ↥(atlas (V n) M) =>
    (f.symm.toOpenPartialHomeomorph.trans i.val).trans
      (conjugation n).toOpenPartialHomeomorph
  have src (i) (y : M) : y ∈ (b i).source ↔ f.symm y ∈ i.val.source := by
    change ((y ∈ Set.univ ∧ f.symm y ∈ i.val.source) ∧
      i.val (f.symm y) ∈ Set.univ) ↔ _
    simp
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro i d hd y hy hdy
    have H := hf i.val i.property d hd (f.symm y) ((src i y).mp hy)
      (by simpa using hdy)
    rw [f.apply_symm_apply] at H
    exact H
  · intro y
    exact ⟨idx n (f.symm y), (src _ _).mpr (mem_chart_source (V n) _)⟩
  · intro i z
    change (C n z ∈ Set.univ ∧ C n (C n z) ∈ i.val.target ∧
      i.val.symm (C n (C n z)) ∈ Set.univ) ↔ _
    simp [twice]
  · intro i j z _ w _
    change _ ↔ f (i.val.symm (C n (C n z))) = f (j.val.symm (C n (C n w)))
    rw [twice, twice, f.injective.eq_iff]

private theorem glue (h : ConjugateGluing n M) : SelfConjugate n M := by
  obtain ⟨b, compatible, coverM, targets, overlap⟩ := h
  let I := ↥(atlas (V n) M)
  let F := fun x : M => (b (idx n x)).symm (C n (chartAt (V n) x x))
  have localF (i : I) (z : V n) (hz : z ∈ i.val.target) :
      F (i.val.symm z) = (b i).symm (C n z) := by
    let x := i.val.symm z
    exact (overlap (idx n x) i _ ((chartAt (V n) x).map_source
      (mem_chart_source (V n) x)) z hz).mp
        ((chartAt (V n) x).left_inv (mem_chart_source (V n) x))
  have bij : Function.Bijective F := by
    constructor
    · intro x y he
      have e := (overlap (idx n x) (idx n y) _
        ((chartAt (V n) x).map_source (mem_chart_source (V n) x)) _
        ((chartAt (V n) y).map_source (mem_chart_source (V n) y))).mpr he
      exact ((chartAt (V n) x).left_inv (mem_chart_source (V n) x)).symm.trans
        (e.trans ((chartAt (V n) y).left_inv (mem_chart_source (V n) y)))
    · intro y
      obtain ⟨i, hi⟩ := coverM y
      have hz := (targets i (C n (b i y))).mp (by
        rw [twice]; exact (b i).map_source hi)
      exact ⟨_, (localF i _ hz).trans (by rw [twice, (b i).left_inv hi])⟩
  let e := Equiv.ofBijective F bij
  have forward (i : I) (x : M) (hx : x ∈ i.val.source) :
      e x = (b i).symm (C n (i.val x)) := by
    have E := localF i _ (i.val.map_source hx)
    rw [i.val.left_inv hx] at E
    exact E
  have targetInv (i : I) (y : M) (hy : y ∈ (b i).source) :
      C n (b i y) ∈ i.val.target :=
    (targets i _).mp (by rw [twice]; exact (b i).map_source hy)
  have backward (i : I) (y : M) (hy : y ∈ (b i).source) :
      e.symm y = i.val.symm (C n (b i y)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((localF i _ (targetInv i y hy)).trans (by rw [twice, (b i).left_inv hy])).symm
  have ce : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let i := idx n x
    have hx : x ∈ i.val.source := mem_chart_source (V n) x
    have ht := (targets i _).mpr (i.val.map_source hx)
    have mid : ContinuousAt (C n ∘ i.val) x :=
      (C n).continuous.continuousAt.comp (i.val.continuousAt hx)
    have outer := ((b i).continuousAt_symm ht).comp (f := C n ∘ i.val) mid
    apply outer.congr
    filter_upwards [i.val.open_source.mem_nhds hx] with u hu
    exact (forward i u hu).symm
  have ci : Continuous e.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i, hi⟩ := coverM y
    have mid : ContinuousAt (C n ∘ (b i)) y :=
      (C n).continuous.continuousAt.comp ((b i).continuousAt hi)
    have outer := (i.val.continuousAt_symm (targetInv i y hi)).comp (f := C n ∘ (b i)) mid
    apply outer.congr
    filter_upwards [(b i).open_source.mem_nhds hi] with u hu
    exact (backward i u hu).symm
  refine ⟨Homeomorph.mk e ce ci, ?_⟩
  intro a ha d hd x hx hdx
  let i : I := ⟨a, ha⟩
  have ht := (targets i _).mpr (a.map_source hx)
  have hy : e x ∈ (b i).source := by
    rw [forward i x hx]
    exact (b i).map_target ht
  obtain ⟨p, q⟩ := compatible i d hd (e x) hy hdx
  have coord (y : M) (h : y ∈ (b i).source) :
      C n (a (e.symm y)) = b i y := by
    rw [backward i y h]
    change C n (a (a.symm _)) = _
    rw [a.right_inv (targetInv i y h), twice]
  rw [← coord _ hy, e.symm_apply_apply] at p
  constructor
  · apply p.congr_of_eventuallyEq
    filter_upwards [(b i).open_target.mem_nhds ht] with z hz
    have t := (targets i (C n z)).mp (by rwa [twice])
    have r := localF i _ t
    rw [twice] at r
    exact congrArg d r
  · apply q.congr_of_eventuallyEq
    have hdt := d.map_source (show e x ∈ d.source from hdx)
    have hmem : d.symm (d (e x)) ∈ (b i).source := by
      rw [d.left_inv (show e x ∈ d.source from hdx)]
      exact hy
    filter_upwards [(d.continuousAt_symm hdt).preimage_mem_nhds
      ((b i).open_source.mem_nhds hmem)] with z hz
    exact coord _ hz

end ConjugateAtlasProof

open ConjugateAtlasProof in
theorem OMA.solution : type_of% @OMA.S_mo_437044_c2.main := by
  intro n M _ _ _ _
  exact ⟨transport, glue⟩
