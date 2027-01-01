import OMAStatements.S_mo_409505_c2

open CategoryTheory OMA.S_mo_409505_c2
namespace FactorProof
variable {C : Type} [Category.{0} C] (P : Presentation C)

private theorem dvdObj (x z : C) :
    DividesObj (split P) x z ↔ P.cls x ∣ P.cls z := by
  constructor
  · rintro ⟨y, h⟩
    exact (Associated.dvd_iff_dvd_right h).mp (dvd_mul_right _ _)
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := P.onto b
    exact ⟨y, show Associated _ (P.cls z) by rw [hb]⟩

private theorem unitObj (x : C) : UnitObj (split P) x ↔ IsUnit (P.cls x) := by
  simp only [UnitObj, dvdObj]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := P.onto 1
    exact isUnit_iff_dvd_one.mpr (hz ▸ h z)
  · exact fun h _ => h.dvd

private theorem atomObj (p : C) : AtomObj (split P) p ↔ Irreducible (P.cls p) := by
  simp only [AtomObj, unitObj, split]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro a b e
    obtain ⟨x, rfl⟩ := P.onto a
    obtain ⟨y, rfl⟩ := P.onto b
    exact h x y (e.symm ▸ Associated.refl _)
  · intro hp
    exact ⟨hp.not_isUnit, fun _ _ h => (h.symm.irreducible hp).isUnit_or_isUnit rfl⟩

private theorem primeObj (p : C) :
    PrimeObj (split P) p ↔ ¬ IsUnit (P.cls p) ∧
      ∀ a b : P.M, P.cls p ∣ a * b → P.cls p ∣ a ∨ P.cls p ∣ b := by
  simp only [PrimeObj, unitObj, dvdObj, split]
  apply and_congr_right
  intro _
  constructor
  · intro h a b hab
    obtain ⟨x, rfl⟩ := P.onto a
    obtain ⟨y, rfl⟩ := P.onto b
    obtain ⟨z, hz⟩ := P.onto (P.cls x * P.cls y)
    apply h x y z
    · rw [hz]
    · rwa [hz]
  · exact fun h x y _ e d => h _ _ (e.dvd_iff_dvd_right.mpr d)

private theorem step (x : C) (s : Multiset C) (z : C) :
    factors P (x ::ₘ s) z ↔ ∃ y, factors P s y ∧ split P x y z := by
  simp only [factors, split, Multiset.map_cons, Multiset.prod_cons]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := P.onto (s.map P.cls).prod
    exact ⟨y, by rw [hy], by rwa [hy]⟩
  · rintro ⟨y, h, e⟩
    exact (h.mul_left _).trans e

private theorem recover (Q : Presentation C) :
    factors P = factors Q ↔ split P = split Q := by
  constructor
  · intro h
    funext x y z
    have e := congrFun (congrFun h (x ::ₘ y ::ₘ 0)) z
    simpa [factors, split] using e
  · intro h
    funext s z
    apply propext
    induction s using Multiset.induction_on generalizing z with
    | empty =>
      have base (T : Presentation C) : factors T 0 z ↔ UnitObj (split T) z := by
        rw [unitObj, ← associated_one_iff_isUnit]
        simp only [factors, Multiset.map_zero, Multiset.prod_zero]
        exact ⟨Associated.symm, Associated.symm⟩
      rw [base, base Q, h]
    | @cons x s ih =>
      rw [step, step Q, h]
      exact exists_congr fun y => and_congr (ih y) Iff.rfl

private def op (b : Bool) (x y : Fin 3) : Fin 3 :=
  if b ∧ x = 1 ∧ y = 1 then 2 else max x y

private def model (b : Bool) : Presentation (Discrete (Fin 3)) where
  M := Fin 3
  cm := {
    mul := op b
    one := 0
    npow := fun n x => Nat.rec (motive := fun _ => Fin 3) 0 (fun _ a => op b a x) n
    mul_assoc := by change ∀ x y z, op b (op b x y) z = op b x (op b y z); cases b <;> decide
    mul_comm := by change ∀ x y, op b x y = op b y x; cases b <;> decide
    one_mul := by change ∀ x, op b 0 x = x; cases b <;> decide
    mul_one := by change ∀ x, op b x 0 = x; cases b <;> decide }
  cls := Discrete.as
  onto := fun x => ⟨⟨x⟩, rfl⟩
  iso := by
    rintro ⟨x⟩ ⟨y⟩
    change x = y ↔ _
    constructor
    · rintro rfl; exact ⟨Iso.refl _⟩
    · rintro ⟨i⟩; exact i.hom.down.down

private def graph (b : Bool) : Split (Discrete (Fin 3)) :=
  fun x y z => op b x.as y.as = z.as

private theorem graph_eq (b : Bool) : split (model b) = graph b := by
  funext x y z
  apply propext
  constructor
  · rintro ⟨u, hu⟩
    have only : ∀ a c, op b a c = 0 → a = 0 := by cases b <;> decide
    have e : @Eq (Fin 3) u.val 0 := only u.val u.inv u.val_inv
    change op b (op b x.as y.as) u.val = z.as at hu
    rw [e, show ∀ a, op b a 0 = a by cases b <;> decide] at hu
    exact hu
  · intro h
    have e : (model b).cls x * (model b).cls y = (model b).cls z := h
    unfold split
    rw [e]

private theorem allD (p : Discrete (Fin 3) → Prop) :
    (∀ x, p x) ↔ ∀ x : Fin 3, p ⟨x⟩ :=
  ⟨fun h x => h ⟨x⟩, fun h ⟨x⟩ => h x⟩
private theorem exD (p : Discrete (Fin 3) → Prop) :
    (∃ x, p x) ↔ ∃ x : Fin 3, p ⟨x⟩ :=
  ⟨fun ⟨⟨x⟩, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨⟨x⟩, h⟩⟩

private theorem invariant (R : Split C) (h : Stable R) (p q : C) (i : p ≅ q) :
    (AtomObj R p ↔ AtomObj R q) ∧ (PrimeObj R p ↔ PrimeObj R q) := by
  have d (z : C) : DividesObj R p z ↔ DividesObj R q z :=
    exists_congr fun y => h p q y y z z i (Iso.refl _) (Iso.refl _)
  have u : UnitObj R p ↔ UnitObj R q := forall_congr' d
  have r (x y : C) := h x x y y p q (Iso.refl _) (Iso.refl _) i
  simp only [AtomObj, PrimeObj, d, u, r, iff_self, and_self]

private abbrev G := Multiplicative (ZMod 2)

private def shift (a : G) : Presentation (Discrete G) where
  M := G
  cm := inferInstance
  cls := fun x => a * x.as
  onto := fun x => ⟨⟨a⁻¹ * x⟩, mul_inv_cancel_left a x⟩
  iso := by
    rintro ⟨x⟩ ⟨y⟩
    change a * x = a * y ↔ _
    rw [mul_right_inj]
    constructor
    · rintro rfl; exact ⟨Iso.refl _⟩
    · rintro ⟨i⟩; exact i.hom.down.down

private theorem total (a : G) (x y z : Discrete G) : split (shift a) x y z := by
  change Associated ((a * x.as) * (a * y.as)) (a * z.as)
  exact (associated_one_iff_isUnit.mpr (Group.isUnit _)).trans
    (associated_one_iff_isUnit.mpr (Group.isUnit _)).symm

theorem result : type_of% @OMA.S_mo_409505_c2.main := by
  refine ⟨fun _ _ => invariant, ?_, ?_, ?_, ?_⟩
  · intro B inst T p
    refine ⟨?_, unitObj T p, atomObj T p, primeObj T p⟩
    intro x x' y y' z z' i j k
    unfold split
    rw [(T.iso _ _).mpr ⟨i⟩, (T.iso _ _).mpr ⟨j⟩, (T.iso _ _).mpr ⟨k⟩]
  · intro B inst D data
    exact ⟨fun h T U e => (recover T U).mp (h T U e),
      fun h T U e => (recover T U).mpr (h T U e)⟩
  · let a : G := Multiplicative.ofAdd 1
    refine ⟨Discrete G, inferInstance, shift 1, shift a, ?_, ⟨1⟩, ⟨1⟩, ⟨1⟩, ?_, ?_⟩
    · funext x y z
      exact propext ⟨fun _ => total a x y z, fun _ => total 1 x y z⟩
    · change (1 : G) * 1 * (1 * 1) = 1 * 1
      simp
    · change a * 1 * (a * 1) ≠ a * 1
      have ha : a ≠ 1 := show (1 : ZMod 2) ≠ 0 by exact one_ne_zero
      simpa using ha
  · refine ⟨model true, model false, ?_⟩
    rw [graph_eq, graph_eq]
    refine ⟨?_, ⟨⟨1⟩, ?_⟩, ⟨⟨2⟩, ?_⟩⟩ <;>
      simp only [SamePairs, AtomObj, PrimeObj, UnitObj, DividesObj, graph, allD, exD] <;>
      decide

end FactorProof

theorem OMA.solution : type_of% @OMA.S_mo_409505_c2.main := FactorProof.result
