import OMAStatements.S_mo_334514_c2

open OMA.S_mo_334514_c2 MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace LTPoints
variable {R A : Type} [CommRing R] [UniformSpace R] [DiscreteUniformity R]
  [CommRing A] [Algebra R A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsLinearTopology A A]
  {n : ℕ} {v : Fin n → A}

lemma closedEval (hv : HasEval v) {g : MvPowerSeries (Fin n) R}
    (hg : constantCoeff g = 0) :
    IsTopologicallyNilpotent (eval₂ (algebraMap R A) v g) := by
  have h : HasSubst (fun _ : Unit => g) :=
    hasSubst_of_constantCoeff_zero (fun _ => hg)
  have hc : Continuous (algebraMap R A) := continuous_of_discreteTopology
  rw [← coe_eval₂Hom hc hv]
  apply IsTopologicallyNilpotent.map _ (h.hasEval.hpow ())
  rw [coe_eval₂Hom]
  exact continuous_eval₂ hc hv

lemma ev2 (hv : HasEval v) {g h : MvPowerSeries (Fin n) R}
    (hs : HasSubst ![g,h]) (F : MvPowerSeries (Fin 2) R) :
    eval₂ (algebraMap R A) v (F.subst ![g,h]) =
      eval₂ (algebraMap R A) ![eval₂ (algebraMap R A) v g, eval₂ (algebraMap R A) v h] F := by
  rw [eval₂_subst hs hv]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma ev1 (hv : HasEval v) {g : MvPowerSeries (Fin n) R}
    (hg : constantCoeff g = 0) (f : MvPowerSeries (Fin 1) R) :
    eval₂ (algebraMap R A) v (f.subst ![g]) =
      eval₂ (algebraMap R A) ![eval₂ (algebraMap R A) v g] f := by
  have hs : HasSubst ![g] := hasSubst_of_constantCoeff_zero (by intro i; fin_cases i; exact hg)
  rw [eval₂_subst hs hv]
  congr 1
  funext i
  fin_cases i
  rfl

lemma onePoint (x : Points A) : HasEval ![x.val] := by
  refine ⟨?_, by simp [Filter.cofinite_eq_bot]⟩
  intro i
  fin_cases i
  exact x.property

lemma twoPoints (x y : Points A) : HasEval ![x.val,y.val] := by
  refine ⟨?_, by simp [Filter.cofinite_eq_bot]⟩
  intro i
  fin_cases i
  · exact x.property
  · exact y.property

lemma evZero (hv : HasEval v) :
    eval₂ (algebraMap R A) v 0 = 0 := by
  have hc : Continuous (algebraMap R A) := continuous_of_discreteTopology
  rw [← coe_eval₂Hom hc hv, map_zero]

end LTPoints

open LTPoints
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_334514_c2.main := by
  intro R _ _ _ _ _ _ _ _ D A _ _ _ _ _ _ _ _
  let F := D.F.toPowerSeries
  let u : Points A := ⟨0, IsTopologicallyNilpotent.zero⟩
  let op (x y : Points A) : Points A :=
    ⟨eval₂ (algebraMap R A) ![x.val,y.val] F, closedEval (twoPoints x y) D.F.zero_constantCoeff⟩
  let neg (x : Points A) : Points A :=
    ⟨eval₂ (algebraMap R A) ![x.val] D.inv, closedEval (onePoint x) D.inv_zero⟩
  have assoc (x y z : Points A) : op (op x y) z = op x (op y z) := by
    have hv : HasEval ![x.val,y.val,z.val] := by
      refine ⟨?_, by simp [Filter.cofinite_eq_bot]⟩
      intro i
      fin_cases i
      · exact x.property
      · exact y.property
      · exact z.property
    have h := congrArg (eval₂ (algebraMap R A) ![x.val,y.val,z.val]) D.F.assoc
    rw [ev2 hv (HasSubst.cons_subst_zero_left _ _ _ D.F.zero_constantCoeff),
      ev2 hv (HasSubst.cons_subst_zero_right _ _ _ D.F.zero_constantCoeff),
      ev2 hv HasSubst.X_X, ev2 hv HasSubst.X_X] at h
    simp only [eval₂_X] at h
    exact Subtype.ext h
  have comm (x y : Points A) : op x y = op y x := by
    have h := congrArg (eval₂ (algebraMap R A) ![x.val,y.val]) D.comm.comm
    rw [ev2 (twoPoints x y) HasSubst.X_X, eval₂_X, eval₂_X] at h
    exact Subtype.ext h
  have left (x : Points A) : op u x = x := by
    have hs : HasSubst ![0, X (0 : Fin 1) (R := R)] :=
      hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp)
    have h := congrArg (eval₂ (algebraMap R A) ![x.val])
      (D.F.zero_add (f := X (0 : Fin 1)) (by simp))
    rw [ev2 (onePoint x) hs, evZero (onePoint x), eval₂_X] at h
    exact Subtype.ext h
  have canc (x : Points A) : op (neg x) x = u := by
    have hs : HasSubst ![D.inv, X (0 : Fin 1)] :=
      hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [D.inv_zero])
    have h := congrArg (eval₂ (algebraMap R A) ![x.val]) D.inverse
    rw [ev2 (onePoint x) hs, evZero (onePoint x), eval₂_X] at h
    exact Subtype.ext h
  letI : Zero (Points A) := ⟨u⟩
  letI : Add (Points A) := ⟨op⟩
  letI : Neg (Points A) := ⟨neg⟩
  let G : AddCommGroup (Points A) := {
    add := op
    zero := u
    neg := neg
    add_assoc := assoc
    add_comm := comm
    zero_add := left
    add_zero := fun x => (comm x u).trans (left x)
    neg_add_cancel := canc
    nsmul := nsmulRec
    zsmul := zsmulRec }
  letI := G
  refine ⟨G, rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · let e (x : Points A) : Points A :=
      ⟨eval₂ (algebraMap R A) ![x.val] D.φ, closedEval (onePoint x) D.origin⟩
    have hadd (x y : Points A) : e (x + y) = e x + e y := by
      have hv := twoPoints x y
      have hs : HasSubst ![D.φ.subst ![X (0 : Fin 2)], D.φ.subst ![X 1]] (S := R) := by
        apply hasSubst_of_constantCoeff_zero
        have hX (i : Fin 2) : HasSubst ![X i (R := R)] :=
          hasSubst_of_constantCoeff_zero (by intro j; fin_cases j; simp)
        intro i
        fin_cases i <;> simp [constantCoeff_subst_eq_zero (hX _) (by intro j; fin_cases j; simp) D.origin]
      have h := congrArg (eval₂ (algebraMap R A) ![x.val,y.val]) D.compatible
      rw [ev1 hv D.F.zero_constantCoeff, ev2 hv hs, ev1 hv (constantCoeff_X _),
        ev1 hv (constantCoeff_X _)] at h
      simp only [eval₂_X] at h
      exact Subtype.ext h
    have hz : e 0 = 0 := by
      have h := hadd 0 0
      rw [zero_add] at h
      exact add_left_cancel (show e 0 + e 0 = e 0 + 0 by rw [← h, add_zero])
    exact ⟨⟨⟨e, hz⟩, hadd⟩, fun _ => rfl⟩
  · intro B _ _ _ _ _ _ _ _ f hf
    refine ⟨fun x => x.property.map hf, ?_⟩
    intro x y
    have hc : Continuous (algebraMap R A) := continuous_of_discreteTopology
    have h := congrFun (comp_eval₂ hc (twoPoints x y) (ε := f.toRingHom) hf) F
    have he : f.toRingHom.comp (algebraMap R A) = algebraMap R B :=
      RingHom.ext (fun r => f.commutes r)
    have hv : f.toRingHom ∘ ![x.val,y.val] = ![f x.val,f y.val] := by
      funext i
      fin_cases i <;> rfl
    rw [he, hv] at h
    exact h
  · intro _ x
    refine ⟨fun hx => ?_, fun hx => hx.isTopologicallyNilpotent⟩
    obtain ⟨n, hn⟩ := hx.exists_pow_mem_of_mem_nhds
      (show ({0} : Set A) ∈ 𝓝 (0 : A) from isOpen_discrete _ |>.mem_nhds rfl)
    exact ⟨n, hn⟩
  · intro _ hb x
    constructor
    · intro hx
      have hm : (↑(maximalIdeal A) : Set A) ∈ 𝓝 (0 : A) := by
        simpa using hb.mem_of_mem (i := 1) trivial
      obtain ⟨n, hn⟩ := hx.exists_pow_mem_of_mem_nhds hm
      exact (inferInstance : (maximalIdeal A).IsPrime).mem_of_pow_mem (r := x) n hn
    · intro hx
      unfold IsTopologicallyNilpotent
      rw [hb.tendsto_right_iff]
      intro n _
      exact eventually_atTop.2 ⟨n, fun m hm =>
        Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hx _)⟩
  · intro hF x y
    change 1 + eval₂ (algebraMap R A) ![x.val,y.val] D.F.toPowerSeries = _
    rw [hF]
    have hc : Continuous (algebraMap R A) := continuous_of_discreteTopology
    rw [← coe_eval₂Hom hc (twoPoints x y)]
    change 1 + eval₂Hom hc (twoPoints x y)
      (X (0 : Fin 2) + X 1 + X 0 * X 1) = _
    rw [map_add, map_add, map_mul, coe_eval₂Hom, eval₂_X, eval₂_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
