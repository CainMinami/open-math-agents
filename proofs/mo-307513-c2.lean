import OMAStatements.S_mo_307513_c2

namespace OMA.S_mo_307513_c2
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module A V]

private def assign (u w q : V) (c d : A) : ∀ i, Var i → D A V i
  | _, .x => u
  | _, .y => w
  | _, .z => q
  | _, .r => c
  | _, .t => d

private def decode (m : Models K A V) : LR K A V :=
  letI : Module K V := Module.compHom V (algebraMap K A)
  { bracket := m.val .br
    anchor := m.val .anc
    bilB := {
      add_left := fun u w q => m.property (assign u w q 0 0) .badd₁
      smul_left := fun k u w => m.property (assign u w 0 0 0) (.bsmul₁ k)
      add_right := fun u w q => m.property (assign u w q 0 0) .badd₂
      smul_right := fun k u w => m.property (assign u w 0 0 0) (.bsmul₂ k) }
    bilH := {
      add_left := fun u w c => m.property (assign u w 0 c 0) .hadd₁
      smul_left := fun k u c => m.property (assign u 0 0 c 0) (.hsmul₁ k)
      add_right := fun u c d => m.property (assign u 0 0 c d) .hadd₂
      smul_right := fun k u c => m.property (assign u 0 0 c 0) (.hsmul₂ k) }
    alt := fun u => m.property (assign u 0 0 0 0) .alt
    jac := fun u w q => m.property (assign u w q 0 0) .jac
    deriv := fun u c d => m.property (assign u 0 0 c d) .deriv
    alin := fun c u d => m.property (assign u 0 0 c d) .alin
    morph := fun u w c => eq_sub_iff_add_eq.mpr (m.property (assign u w 0 c 0) .morph)
    leib := fun u c w => m.property (assign u w 0 c 0) .leib }

private def encode (l : LR K A V) : Models K A V := by
  letI : Module K V := Module.compHom V (algebraMap K A)
  refine ⟨(fun {_ _ _} op => match op with
    | .br => l.bracket
    | .anc => l.anchor), ?_⟩
  intro f i lhs rhs rel
  let u : V := f _ .x
  let w : V := f _ .y
  let q : V := f _ .z
  let c : A := f _ .r
  let d : A := f _ .t
  cases rel with
  | badd₁ => exact l.bilB.add_left u w q
  | bsmul₁ k => exact l.bilB.smul_left k u w
  | badd₂ => exact l.bilB.add_right u w q
  | bsmul₂ k => exact l.bilB.smul_right k u w
  | hadd₁ => exact l.bilH.add_left u w c
  | hsmul₁ k => exact l.bilH.smul_left k u c
  | hadd₂ => exact l.bilH.add_right u c d
  | hsmul₂ k => exact l.bilH.smul_right k u c
  | alt => exact l.alt u
  | jac => exact l.jac u w q
  | deriv => exact l.deriv u c d
  | alin => exact l.alin c u d
  | morph => exact eq_sub_iff_add_eq.mp (l.morph u w c)
  | leib => exact l.leib u c w

private def classify : Models K A V ≃ LR K A V where
  toFun := decode
  invFun := encode
  left_inv := by
    intro m
    apply Subtype.ext
    funext i j k op
    cases op <;> rfl
  right_inv := by intro l; rfl

end OMA.S_mo_307513_c2

open OMA.S_mo_307513_c2

theorem OMA.solution : type_of% @OMA.S_mo_307513_c2.main := by
  intro K A V _ _ _ _ _
  constructor
  · intro C U B F D X Y d p g f i u
    induction u <;> simp only [subst, eval, *]
  · exact ⟨classify, fun _ => ⟨rfl, rfl⟩⟩
