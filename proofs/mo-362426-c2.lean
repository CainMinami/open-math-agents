import OMAStatements.S_mo_362426_c2

open OMA.S_mo_362426_c2

private theorem criterion {A : Type} [PartialOrder A] {t p : A → A → A}
    {n f g : A → A} {e d : A} (h : Linear t p n f g e d) :
    Beck f g ↔ Mixed f g := by
  constructor
  · intro law
    refine ⟨fun x => (h.counit x).trans (h.eta x), ?_⟩
    intro x y z u v
    exact (h.comul x).trans ((h.bangMono _ _ u).trans
      ((law y).trans ((h.whyMono _ _ v).trans (h.mul z))))
  · intro m x
    exact m.2 (g x) x (f x) (h.counit _) (h.eta _)

set_option maxHeartbeats 2000000 in
private theorem point_symm : ∀ x y : V, tenV x y = tenV y x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_assoc : ∀ x y z : V, tenV (tenV x y) z = tenV x (tenV y z) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_unit : ∀ x : V, tenV (3 : V) x = x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_tensorMono : ∀ x y z : V, x ≤ y → tenV x z ≤ tenV y z := by decide
set_option maxHeartbeats 2000000 in
private theorem point_dual : ∀ x : V, negV (negV x) = x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_contra : ∀ x y : V, x ≤ y → negV y ≤ negV x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_closed : ∀ x y z : V, tenV x y ≤ z ↔ y ≤ negV (tenV x (negV z)) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_bottom : negV (3 : V) = (0 : V) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_parDef : ∀ x y : V, parV x y = negV (tenV (negV x) (negV y)) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_parUnit : ∀ x : V, parV (0 : V) x = x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_bangMono : ∀ x y : V, x ≤ y → bangV x ≤ bangV y := by decide
set_option maxHeartbeats 2000000 in
private theorem point_whyMono : ∀ x y : V, x ≤ y → whyV x ≤ whyV y := by decide
set_option maxHeartbeats 2000000 in
private theorem point_deMorgan : ∀ x : V, whyV x = negV (bangV (negV x)) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_counit : ∀ x : V, bangV x ≤ x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_comul : ∀ x : V, bangV x ≤ bangV (bangV x) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_eta : ∀ x : V, x ≤ whyV x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_mul : ∀ x : V, whyV (whyV x) ≤ whyV x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_bangUnit : (3 : V) ≤ bangV (3 : V) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_bangTensor : ∀ x y : V, tenV (bangV x) (bangV y) ≤ bangV (tenV x y) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_whyUnit : whyV (0 : V) ≤ (0 : V) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_whyPar : ∀ x y : V, whyV (parV x y) ≤ parV (whyV x) (whyV y) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_weaken : ∀ x : V, bangV x ≤ (3 : V) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_contract : ∀ x : V, bangV x ≤ tenV (bangV x) (bangV x) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_coweaken : ∀ x : V, (0 : V) ≤ whyV x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_cocontract : ∀ x : V, parV (whyV x) (whyV x) ≤ whyV x := by decide
set_option maxHeartbeats 2000000 in
private theorem point_strength : ∀ x y : V, tenV (bangV x) (whyV y) ≤ whyV (tenV x y) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_costrength : ∀ x y : V, bangV (parV x y) ≤ parV (bangV x) (whyV y) := by decide
set_option maxHeartbeats 2000000 in
private theorem point_dist : ∀ x : V, bangV (whyV x) ≤ whyV (bangV x) := by decide

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_362426_c2.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ h => criterion h, ?_⟩
  intro I hi
  let i := Classical.choice hi
  have model : Linear (binary I tenV) (binary I parV) (power I negV)
      (power I bangV) (power I whyV) (fun _ => 3) (fun _ => 0) := {
    symm := fun x y => funext fun i => point_symm (x i) (y i)
    assoc := fun x y z => funext fun i => point_assoc (x i) (y i) (z i)
    unit := fun x => funext fun i => point_unit (x i)
    tensorMono := fun x y z h => fun i => point_tensorMono (x i) (y i) (z i) (h i)
    dual := fun x => funext fun i => point_dual (x i)
    contra := fun x y h => fun i => point_contra (x i) (y i) (h i)
    closed := by
      intro x y z
      exact ⟨fun h i => (point_closed (x i) (y i) (z i)).mp (h i), fun h i => (point_closed (x i) (y i) (z i)).mpr (h i)⟩
    bottom := funext fun i => point_bottom
    parDef := fun x y => funext fun i => point_parDef (x i) (y i)
    parUnit := fun x => funext fun i => point_parUnit (x i)
    bangMono := fun x y h => fun i => point_bangMono (x i) (y i) (h i)
    whyMono := fun x y h => fun i => point_whyMono (x i) (y i) (h i)
    deMorgan := fun x => funext fun i => point_deMorgan (x i)
    counit := fun x => fun i => point_counit (x i)
    comul := fun x => fun i => point_comul (x i)
    eta := fun x => fun i => point_eta (x i)
    mul := fun x => fun i => point_mul (x i)
    bangUnit := fun i => point_bangUnit
    bangTensor := fun x y => fun i => point_bangTensor (x i) (y i)
    whyUnit := fun i => point_whyUnit
    whyPar := fun x y => fun i => point_whyPar (x i) (y i)
    weaken := fun x => fun i => point_weaken (x i)
    contract := fun x => fun i => point_contract (x i)
    coweaken := fun x => fun i => point_coweaken (x i)
    cocontract := fun x => fun i => point_cocontract (x i)
    strength := fun x y => fun i => point_strength (x i) (y i)
    costrength := fun x y => fun i => point_costrength (x i) (y i)
  }
  have law : Beck (power I bangV) (power I whyV) := fun x j => point_dist (x j)
  refine ⟨model, law, (criterion model).mp law, ⟨fun _ => 1, ?_, ?_⟩,
    ⟨fun _ => 2, ?_, ?_⟩, ⟨fun _ => 1, ?_⟩, ⟨fun _ => 3, fun _ => 0, ?_⟩⟩
  · exact fun h => (by decide : (0 : V) ≠ 1) (congrFun h i)
  · exact fun h => (by decide : whyV (bangV 1) ≠ 1) (congrFun h i)
  · exact fun h => (by decide : whyV 2 ≠ 2) (congrFun h i)
  · exact fun h => (by decide : bangV (whyV 2) ≠ 2) (congrFun h i)
  · exact fun h => (by decide : (0 : V) ≠ 1) (congrFun h i)
  · exact fun h => (by decide : ¬ (3 : V) ≤ 0) (h i)
