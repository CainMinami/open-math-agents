import OMAStatements.S_arxiv_1809_07191_c2
import Mathlib

namespace W1809a

open OMA.S_arxiv_1809_07191_c2

theorem fst_zero {A G H : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]
    (hA : TorsionFree A) (hG : IsTorsion G) (e : (A × G) ≃+ (A × H)) (g : G) :
    (e (0, g)).1 = 0 := by
  obtain ⟨n, hn, hng⟩ := hG g
  apply hA n _ hn
  have : n • e (0, g) = 0 := by
    rw [← map_nsmul]; simp [hng]
  have := congrArg Prod.fst this
  simpa using this

noncomputable def cancel {A G H : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]
    (hA : TorsionFree A) (hG : IsTorsion G) (hH : IsTorsion H) (e : (A × G) ≃+ (A × H)) :
    G ≃+ H where
  toFun g := (e (0, g)).2
  invFun h := (e.symm (0, h)).2
  left_inv g := by
    have h1 := fst_zero hA hH e.symm (e (0, g)).2
    have : ((0 : A), (e (0, g)).2) = e (0, g) := by
      ext
      · exact (fst_zero hA hG e g).symm
      · rfl
    simp only [this, AddEquiv.symm_apply_apply]
  right_inv h := by
    have : ((0 : A), (e.symm (0, h)).2) = e.symm (0, h) := by
      ext
      · exact (fst_zero hA hH e.symm h).symm
      · rfl
    simp only [this, AddEquiv.apply_symm_apply]
  map_add' x y := by
    have : ((0 : A), x + y) = (0, x) + (0, y) := by simp
    rw [this, map_add]; rfl

noncomputable def shiftEquiv : ((ℕ →₀ ℤ) × ℤ) ≃+ (ℕ →₀ ℤ) :=
  ((AddEquiv.refl (ℕ →₀ ℤ)).prodCongr
      (Finsupp.LinearEquiv.finsuppUnique ℤ ℤ PUnit.{1}).toAddEquiv.symm).trans
    ((Finsupp.sumFinsuppAddEquivProdFinsupp (M := ℤ) (α := ℕ) (β := PUnit.{1})).symm.trans
      (Finsupp.domCongr Equiv.natSumPUnitEquivNat.{0}))

end W1809a

open W1809a OMA.S_arxiv_1809_07191_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A G H _ _ _ hA hG hH ⟨e⟩
    exact ⟨cancel hA hG hH e⟩
  · exact ⟨shiftEquiv.trans (AddEquiv.prodUnique.symm)⟩
  · refine ⟨fun e => ?_⟩
    have h := e.injective (Subsingleton.elim (e 1) (e 0))
    exact one_ne_zero h
