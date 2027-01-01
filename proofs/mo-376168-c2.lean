import OMAStatements.S_mo_376168_c2

open OMA.S_mo_376168_c2

namespace PresentedTypes

private def discrete (X : Type) : Ty :=
  ⟨X, fun _ => True, Setoid.ker (fun x : {_x : X // True} => x.val)⟩

private def unpack (X : Type) : El (discrete X) ≃ X :=
  Setoid.quotientKerEquivOfRightInverse (fun x : {_x : X // True} => x.val)
    (fun x => ⟨x, trivial⟩) (fun _ => rfl)

private theorem closedModel : Closed := by
  refine ⟨fun X => ⟨discrete X, ⟨unpack X⟩⟩, ?_, ?_⟩
  · exact ⟨fun A B => discrete ((x : El A) → El (B x)),
      fun A B => discrete ((x : El A) × El (B x)), fun _ _ => ⟨⟨unpack _⟩, ⟨unpack _⟩⟩⟩
  · exact ⟨fun _ x y => discrete (PLift (x = y)), fun _ _ _ => ⟨unpack _⟩⟩

/- 保持解释的双射保留并反映表达式间的所有等式。由商的有效性可以恢复
   整个 Setoid。最后用商归纳确定给定双射就是沿所得相等的代换。 -/
private theorem realize {A B : Ty} (e : El A ≃ El B) (hc : Canonical A B e) :
    ∃ p : A = B, e = Equiv.cast (congrArg El p) := by
  rcases A with ⟨X, v, r⟩
  rcases B with ⟨Y, w, s⟩
  obtain ⟨h, hv, he⟩ := hc
  change X = Y at h
  subst Y
  change ∀ x, v x ↔ w x at hv
  have vw : v = w := funext fun x => propext (hv x)
  subst w
  have rs : r = s := by
    apply Setoid.ext
    intro a b
    have ha := he a a rfl
    have hb := he b b rfl
    constructor
    · intro hab
      apply Quotient.exact
      exact ha.symm.trans ((congrArg e (Quotient.sound hab)).trans hb)
    · intro hab
      apply Quotient.exact
      apply e.injective
      exact ha.trans ((Quotient.sound hab).trans hb.symm)
  subst s
  refine ⟨rfl, Equiv.ext fun z => ?_⟩
  exact Quotient.inductionOn z fun a => he a a rfl

private theorem restricted (A B : Ty) : Function.Bijective (idToCanonical A B) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  rintro ⟨e, hc⟩
  obtain ⟨p, hp⟩ := realize e hc
  exact ⟨⟨p⟩, Subtype.ext hp.symm⟩

private theorem inductionRule : CanonicalInduction := by
  intro A P d
  let k := fun B => Equiv.ofBijective _ (restricted A B)
  let along : (B : Ty) → (p : PLift (A = B)) → P B (k B p) := by
    rintro _ ⟨rfl⟩
    exact d
  refine ⟨fun B e => cast (congrArg (P B) ((k B).apply_symm_apply e))
    (along B ((k B).symm e)), ?_⟩
  rfl

private theorem carrier (A B : Ty) (e : El A ≃ El B) (hc : Canonical A B e) :
    ∃ h : El A = El B, e = Equiv.cast h ∧
      ∀ (P : (X : Type) → X → Type) (x : El A), P (El A) x = P (El B) (e x) := by
  obtain ⟨rfl, rfl⟩ := realize e hc
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem families (Γ : Type 1) (A B : Γ → Ty) (e : ∀ γ, El (A γ) ≃ El (B γ)) :
    (∀ γ, Canonical (A γ) (B γ) (e γ)) ↔
      ∃ p : A = B, ∀ γ, e γ = Equiv.cast (congrFun (congrArg (fun C : Γ → Ty =>
        fun i => El (C i)) p) γ) := by
  constructor
  · intro hc
    refine ⟨funext (fun γ => (realize _ (hc γ)).choose), fun γ => ?_⟩
    exact (realize _ (hc γ)).choose_spec
  · rintro ⟨rfl, he⟩ γ
    rw [he γ]
    exact (idToCanonical _ _ ⟨rfl⟩).property

/- 两个投影的商都是二元集，但它们在同一表达式语言中识别不同的表达式。 -/
private theorem strictModel : Strict := by
  unfold Strict
  constructor
  case right =>
    let u := unpack Bool
    let e := (u.trans (Equiv.swap true false)).trans u.symm
    refine ⟨discrete Bool, e, fun h he => ?_⟩
    have moved : u (e (u.symm true)) = false := by simp [e]
    rw [he] at moved
    change u (u.symm true) = false at moved
    exact Bool.false_ne_true (moved.symm.trans (u.apply_symm_apply true))
  let D := {p : Bool × Bool // True}
  let f : D → Bool := fun p => p.val.1
  let g : D → Bool := fun p => p.val.2
  let A : Ty := ⟨Bool × Bool, fun _ => True, Setoid.ker f⟩
  let B : Ty := ⟨Bool × Bool, fun _ => True, Setoid.ker g⟩
  let d : Bool → D := fun b => ⟨(b, b), trivial⟩
  let u : El A ≃ Bool := Setoid.quotientKerEquivOfRightInverse f d (fun _ => rfl)
  let v : El B ≃ Bool := Setoid.quotientKerEquivOfRightInverse g d (fun _ => rfl)
  refine ⟨A, B, rfl, ⟨u.trans v.symm⟩, ?_⟩
  intro h
  have hrel : Setoid.ker f = Setoid.ker g := eq_of_heq (Ty.mk.inj h).2.2
  have hbad : (Setoid.ker f).r (d false) ⟨(false, true), trivial⟩ := rfl
  rw [hrel] at hbad
  exact Bool.false_ne_true hbad

section Local

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

private theorem readBij (M : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization M S] : Function.Bijective (readFraction R S) := by
  refine ⟨Setoid.kerLift_injective _, ?_⟩
  intro z
  obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj M z
  have hy := IsLocalization.map_units S y
  refine ⟨denote (loc R S) ⟨(x, y.val), hy⟩, ?_⟩
  exact ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ hy).2 h).symm

private theorem mapLegal (f : S ≃ₐ[R] T) (p : R × R) : legal R S p ↔ legal R T p := by
  unfold legal
  constructor
  · intro h
    rw [← f.commutes]
    exact h.map f
  · intro h
    rw [← f.symm.commutes]
    exact h.map f.symm

private theorem mapFraction (f : S ≃ₐ[R] T)
    (a : {p // legal R S p}) (b : {p // legal R T p}) (hab : a.val = b.val) :
    f (fraction R S a) = fraction R T b := by
  rcases a with ⟨p, ha⟩
  rcases b with ⟨q, hb⟩
  change p = q at hab
  subst q
  apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (show IsUnit (algebraMap R T p.2) from hb)).2
  rw [← f.commutes, ← map_mul, ← f.commutes]
  exact congrArg f (Ring.inverse_mul_cancel_right _ _ ha)

private theorem algPath (f : S ≃ₐ[R] T)
    (hs : Function.Bijective (readFraction R S)) (ht : Function.Bijective (readFraction R T)) :
    ∃ p : loc R S = loc R T, ∀ x : El (loc R S),
      readFraction R T (cast (congrArg El p) x) = f (readFraction R S x) := by
  let u := Equiv.ofBijective _ hs
  let v := Equiv.ofBijective _ ht
  let e := (u.trans f.toEquiv).trans v.symm
  have comm (x) : readFraction R T (e x) = f (readFraction R S x) :=
    v.apply_symm_apply _
  have hc : Canonical (loc R S) (loc R T) e := by
    refine ⟨rfl, mapLegal f, ?_⟩
    intro a b hab
    apply ht.1
    rw [comm]
    exact mapFraction f a b hab
  obtain ⟨p, hp⟩ := realize e hc
  refine ⟨p, fun x => ?_⟩
  rw [hp] at comm
  exact comm x

/- 表示相等给出相同的可逆分母集合。把两边都扩张到这个子幺半群，
   由局部化的泛性质构造代数同构。 -/
private theorem algOfPath (M N : Submonoid R) [IsLocalization M S] [IsLocalization N T]
    (p : loc R S = loc R T) : Nonempty (S ≃ₐ[R] T) := by
  obtain ⟨h, hv, _⟩ := (idToCanonical _ _ ⟨p⟩).property
  have units (r : R) : IsUnit (algebraMap R S r) ↔ IsUnit (algebraMap R T r) :=
    hv (1, r)
  let D : Submonoid R :=
    { carrier := {r | IsUnit (algebraMap R S r)}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change IsUnit (algebraMap R S (a * b))
        rw [map_mul]
        exact IsUnit.mul ha hb }
  have : IsLocalization D S :=
    IsLocalization.of_le M D (fun x hx => IsLocalization.map_units S (⟨x, hx⟩ : M))
      (fun _ hx => hx)
  have : IsLocalization D T :=
    IsLocalization.of_le N D (fun x hx => (units x).2 (IsLocalization.map_units T (⟨x, hx⟩ : N)))
      (fun x hx => (units x).1 hx)
  exact ⟨IsLocalization.algEquiv D S T⟩

private theorem localizationModel : Localizations := by
  intro R S T _ _ _ _ _ M N _ _
  have hs := readBij M S
  have ht := readBij N T
  refine ⟨hs, ht, fun e => ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨p, hp⟩ := algPath f hs ht
    exact ⟨p, fun x => (hp x).trans (hf _)⟩
  · rintro ⟨p, hp⟩
    obtain ⟨f⟩ := algOfPath M N p
    obtain ⟨q, hq⟩ := algPath f hs ht
    refine ⟨f, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hs.2 y
    exact (hq x).symm.trans (hp x)

end Local

end PresentedTypes

open PresentedTypes

theorem OMA.solution : type_of% @OMA.S_mo_376168_c2.main := by
  exact ⟨closedModel, restricted, inductionRule, carrier, families, strictModel, localizationModel⟩
