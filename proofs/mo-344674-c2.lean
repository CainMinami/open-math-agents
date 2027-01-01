import OMAStatements.S_mo_344674_c2
import Mathlib

namespace Y1_344674
open OMA.S_mo_344674_c2 CategoryTheory CategoryTheory.Limits

lemma peano_of_initial {N : Type} {S : N → N} {z : N} (h : IsInitialNat N S z) : Peano N S z := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, ⟨hz, hs⟩, -⟩ := h (N × N) (fun x => (S x.1, x.1)) (z, z)
    have h1 : ∀ n, (p n).1 = n := by
      obtain ⟨k, -, hk⟩ := h N S z
      have a := hk (fun n => (p n).1) ⟨by simp [hz], fun n => by simp [hs]⟩
      have b := hk id ⟨rfl, fun n => rfl⟩
      intro n
      exact congrFun (a.trans b.symm) n
    intro a b hab
    have h2 : ∀ n, (p (S n)).2 = n := fun n => by rw [hs]; exact h1 n
    rw [← h2 a, ← h2 b, hab]
  · obtain ⟨p, ⟨hz, hs⟩, -⟩ := h Bool (fun _ => true) false
    intro n hn
    have := hs n
    rw [hn, hz] at this
    exact Bool.noConfusion this
  · intro P h0 hS
    obtain ⟨p, ⟨hz, hs⟩, -⟩ := h {n // P n} (fun x => ⟨S x.1, hS _ x.2⟩) ⟨z, h0⟩
    obtain ⟨k, -, hk⟩ := h N S z
    have a := hk (fun n => (p n).1) ⟨by simp [hz], fun n => by simp [hs]⟩
    have b := hk id ⟨rfl, fun n => rfl⟩
    intro n
    have := congrFun (a.trans b.symm) n
    simp only [id] at this
    rw [← this]
    exact (p n).2

lemma initial_of_peano {N : Type} {S : N → N} {z : N} (h : Peano N S z) : IsInitialNat N S z := by
  obtain ⟨hi, hz, ind⟩ := h
  have hb : Function.Bijective (fun n : ℕ => S^[n] z) := by
    constructor
    · intro a b
      induction a generalizing b with
      | zero =>
        cases b with
        | zero => intro; rfl
        | succ b => intro hab; simp only [Function.iterate_succ_apply'] at hab; exact absurd hab.symm (hz _)
      | succ a iha =>
        cases b with
        | zero => intro hab; simp only [Function.iterate_succ_apply'] at hab; exact absurd hab (hz _)
        | succ b =>
          intro hab
          simp only [Function.iterate_succ_apply'] at hab
          rw [iha (hi hab)]
    · refine ind _ ⟨0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, by simp only [Function.iterate_succ_apply']⟩
  intro X f x
  let e := Equiv.ofBijective _ hb
  have e0 : e.symm z = 0 := by rw [Equiv.symm_apply_eq]; rfl
  have eS : ∀ n, e.symm (S n) = e.symm n + 1 := by
    intro n
    rw [Equiv.symm_apply_eq]
    change S n = S^[e.symm n + 1] z
    rw [Function.iterate_succ_apply']
    congr 1
    exact (e.apply_symm_apply n).symm
  refine ⟨fun n => f^[e.symm n] x, ⟨by simp [e0], fun n => by simp only [eS, Function.iterate_succ_apply']⟩, ?_⟩
  rintro k ⟨k0, kS⟩
  funext n
  refine ind (fun n => k n = f^[e.symm n] x) (by simp [e0, k0]) (fun n hn => ?_) n
  simp only [eS, Function.iterate_succ_apply', kS, hn]

/-- the point `x` as a map from the one-point type -/
def pt {X : Type} (x : X) : (PUnit : Type) ⟶ X := ↾(fun _ => x)

lemma pt_comp {X Y : Type} (f : X ⟶ Y) (x : X) : pt x ≫ f = pt (f x) := rfl

def isColPt (X : Type) : IsColimit (Cofan.mk (f := fun _ : X => (PUnit : Type)) X (fun x => pt x)) :=
  mkCofanColimit _ (fun s => ↾(fun x => s.inj x PUnit.unit))
    (fun s x => by ext ⟨⟩; rfl)
    (fun s m hm => by
      ext x
      exact congrArg (fun k : (PUnit : Type) ⟶ s.pt => k PUnit.unit) (hm x))

variable {C : Type 1} [Category.{0} C]

noncomputable def colF (F : Type ⥤ C) (hF : PreservesCoprod F) (X : Type) :
    IsColimit (Cofan.mk (f := fun _ : X => F.obj PUnit) (F.obj X) (fun x => F.map (pt x))) := by
  haveI := hF X
  exact isColimitCofanMkObjOfIsColimit F _ _ (isColPt X)

lemma hom_ext_pt {F : Type ⥤ C} (hF : PreservesCoprod F) {X : Type} {c : C} {a b : F.obj X ⟶ c}
    (h : ∀ x : X, F.map (pt x) ≫ a = F.map (pt x) ≫ b) : a = b :=
  Cofan.IsColimit.hom_ext (colF F hF X) _ _ h

noncomputable def ext1 {F G : Type ⥤ C} (hF : PreservesCoprod F) (e : F.obj PUnit ⟶ G.obj PUnit) : F ⟶ G where
  app X := Cofan.IsColimit.desc (colF F hF X) (fun x => e ≫ G.map (pt x))
  naturality X Y f := by
    apply hom_ext_pt hF
    intro x
    have h1 := Cofan.IsColimit.fac (colF F hF X) (fun x => e ≫ G.map (pt x)) x
    have h2 := Cofan.IsColimit.fac (colF F hF Y) (fun x => e ≫ G.map (pt x)) (f x)
    simp only [Cofan.inj, Cofan.mk_ι_app] at h1 h2
    rw [← Category.assoc, ← F.map_comp, pt_comp, h2, ← Category.assoc, h1, Category.assoc, ← G.map_comp, pt_comp]

lemma ext1_pt {F G : Type ⥤ C} (hF : PreservesCoprod F) (e : F.obj PUnit ⟶ G.obj PUnit) {X : Type} (x : X) :
    F.map (pt x) ≫ (ext1 hF e).app X = e ≫ G.map (pt x) :=
  Cofan.IsColimit.fac (colF F hF X) (fun x => e ≫ G.map (pt x)) x

lemma pt_unit : pt PUnit.unit = 𝟙 (PUnit : Type) := rfl

lemma ext1_unit {F G : Type ⥤ C} (hF : PreservesCoprod F) (e : F.obj PUnit ⟶ G.obj PUnit) :
    (ext1 hF e).app PUnit = e := by
  simpa [pt_unit] using ext1_pt hF e PUnit.unit

lemma nat_ext {F G : Type ⥤ C} (hF : PreservesCoprod F) {a b : F ⟶ G} (h : a.app PUnit = b.app PUnit) : a = b := by
  ext X
  apply hom_ext_pt hF
  intro x
  rw [a.naturality, b.naturality, h]

end Y1_344674

open OMA.S_mo_344674_c2 Y1_344674 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_344674_c2.main := by
  refine ⟨fun N S z => ⟨peano_of_initial, initial_of_peano⟩, ?_⟩
  intro C _ _
  refine ⟨fun c => ⟨sigmaConst.obj c, fun J => inferInstance, ⟨?_⟩⟩, ?_⟩
  · exact
      { hom := Sigma.desc fun _ => 𝟙 c
        inv := Sigma.ι (fun _ : PUnit => c) PUnit.unit
        hom_inv_id := by
          apply Sigma.hom_ext
          rintro ⟨⟩
          simp
        inv_hom_id := by simp }
  · intro F G hF hG e
    refine ⟨⟨ext1 hF e.hom, ext1 hG e.inv, nat_ext hF ?_, nat_ext hG ?_⟩, ?_, ?_⟩
    · simp [ext1_unit]
    · simp [ext1_unit]
    · ext
      simp [ext1_unit]
    · intro β hβ
      ext1
      apply nat_ext hF
      have := congrArg Iso.hom hβ
      simpa [ext1_unit] using this
