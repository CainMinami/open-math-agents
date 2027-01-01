import OMAStatements.S_mo_312486_c2

namespace OMA.S_mo_312486_c2

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem extendSpan {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : Set X} (hd : Dense (↑(Submodule.span ℂ s) : Set X))
    (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) (f : X →L[ℂ] E)
    (hf : ∀ x ∈ s, f x ∈ K) (x : X) : f x ∈ K := by
  have h : Submodule.span ℂ s ≤ K.comap f.toLinearMap := Submodule.span_le.mpr hf
  exact closure_minimal (show (↑(Submodule.span ℂ s) : Set X) ⊆ f ⁻¹' ↑K from h)
    (hK.preimage f.continuous) (hd x)

private theorem latticeForms {c : Lattice → Lattice → ℂ} {W : Lattice → A}
    (hc : Multiplier c) (hw : FourierModel c W) (t : A →L[ℂ] A →L[ℂ] E)
    (g : Lattice) (a b : A) :
    t (a * W g) b - t a (W g * b) ∈ Forms W t := by
  let K := Forms W t
  let good := fun i : Lattice => ∀ x y : A, t (x * W i) y - t x (W i * y) ∈ K
  have nz (i j : Lattice) : c i j ≠ 0 := by
    intro h
    simpa [h] using hc.1 i j
  have hzero : good 0 := by
    intro x y
    simp [hw.1]
  have hadd (i j : Lattice) (hi : good i) (hj : good j) : good (i + j) := by
    intro x y
    have h := K.add_mem (hj (x * W i) y) (hi x (W j * y))
    rw [sub_add_sub_cancel, mul_assoc, ← mul_assoc (W i), hw.2.1] at h
    apply (K.smul_mem_iff (nz i j)).mp
    simpa only [mul_smul_comm, smul_mul_assoc, map_smul, smul_apply,
      smul_sub] using h
  have hneg (i : Lattice) (hi : good i) : good (-i) := by
    intro x y
    have h := K.neg_mem (hi (x * W (-i)) (W (-i) * y))
    rw [neg_sub, mul_assoc, ← mul_assoc (W i), hw.2.1, hw.2.1, hc.2.2.2 i,
      neg_add_cancel, add_neg_cancel, hw.1] at h
    apply (K.smul_mem_iff (nz (-i) i)).mp
    apply (K.smul_mem_iff (nz 0 0)).mp
    simpa only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one, map_smul,
      smul_apply, smul_sub, smul_comm (c 0 0) (c (-i) i)] using h
  let H : AddSubgroup Lattice :=
    { carrier := {i | good i}
      zero_mem' := hzero
      add_mem' := fun {i j} => hadd i j
      neg_mem' := fun {i} => hneg i }
  have gen (i : Lattice) (hi : i = (1,0) ∨ i = (0,1)) : i ∈ H := by
    intro x y
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,x,y,hi,rfl⟩)
  have hg : g ∈ H := by
    have h := H.add_mem (H.zsmul_mem (gen (1,0) (.inl rfl)) g.1)
      (H.zsmul_mem (gen (0,1) (.inr rfl)) g.2)
    simpa [Prod.smul_mk, zsmul_eq_mul] using h
  exact (show good g from hg) a b

private theorem identify [CompleteSpace A] {c : Lattice → Lattice → ℂ} {W : Lattice → A}
    (hc : Multiplier c) (hw : FourierModel c W) : Identification W := by
  intro T _ _ _ t
  constructor
  · intro ht
    exact ht.2 A (ContinuousLinearMap.mul ℂ A)
  constructor
  · intro ht a b
    let l := ContinuousLinearMap.mul ℂ A a
    let r := (ContinuousLinearMap.mul ℂ A).flip b
    exact ht.2 T (((t.comp l).flip.comp r).flip)
  intro ht m hm
  suffices eq : LinearMap.ker m.toLinearMap = Forms W t by
    refine ⟨eq, ?_⟩
    intro a b L hL
    let l := ContinuousLinearMap.mul ℂ A a
    let r := (ContinuousLinearMap.mul ℂ A).flip b
    have comm (z : T) : m (L z) = a * m z * b := by
      have e : m.comp L = r.comp (l.comp m) := by
        let f := m.comp L - r.comp (l.comp m)
        have hf (x : T) : f x ∈ (⊥ : Submodule ℂ A) := by
          apply extendSpan ht _ (by simp) f
          rintro _ ⟨⟨u,v⟩,rfl⟩
          change m (L (t u v)) - a * m (t u v) * b = 0
          rw [hL u v, hm, hm]
          simp only [mul_assoc, sub_self]
        ext x
        exact sub_eq_zero.mp (show m (L x) - a * m x * b = 0 from hf x)
      exact DFunLike.congr_fun e z
    refine ⟨comm, ?_⟩
    rw [← eq]
    intro z hz
    change m z = 0 at hz
    change m (L z) = 0
    rw [comm, hz, mul_zero, zero_mul]
  apply le_antisymm
  · intro z hz
    change m z = 0 at hz
    have closed : IsClosed (↑(Forms W t) : Set T) := Submodule.isClosed_topologicalClosure _
    let P := ContinuousLinearMap.id ℂ T - (t.flip 1).comp m
    have hp : P z ∈ Forms W t := by
      apply extendSpan ht _ closed P
      rintro _ ⟨⟨x,y⟩, rfl⟩
      change t x y - t (m (t x y)) 1 ∈ Forms W t
      rw [hm]
      let D := (t.flip 1).comp (ContinuousLinearMap.mul ℂ A x) - t x
      have h : D y ∈ Forms W t := by
        apply extendSpan hw.2.2 _ closed D
        rintro _ ⟨i, rfl⟩
        change t (x * W i) 1 - t x (W i) ∈ Forms W t
        simpa only [mul_one] using latticeForms hc hw t i x 1
      rw [← neg_sub]
      exact (Forms W t).neg_mem h
    change z - t (m z) 1 ∈ Forms W t at hp
    simpa [hz] using hp
  · apply Submodule.topologicalClosure_minimal _ _ m.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,y,_,rfl⟩
    change m (t (x * W i) y - t x (W i * y)) = 0
    rw [map_sub, hm, hm, mul_assoc, sub_self]

end OMA.S_mo_312486_c2

open OMA.S_mo_312486_c2

theorem OMA.solution : type_of% @OMA.S_mo_312486_c2.main := by
  constructor
  · intro θ B _ W h
    obtain ⟨c,hc,hw⟩ := h.1
    exact identify hc hw
  · intro c B _ _ _ W h
    exact identify h.1 h.2.1
