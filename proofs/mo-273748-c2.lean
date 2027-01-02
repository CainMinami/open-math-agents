import OMAStatements.S_mo_273748_c2

namespace OMA.S_mo_273748_c2
variable {N A : Type} [CommGroup N] [CommGroup A]

def tables (E : Extension N A) : Set (Table (N × A)) :=
  {t | ∃ e : N × A ≃ E.G, ∀ x y, e (t x y) = e x * e y}

lemma normalize (E : Extension N A) :
    ∃ t ∈ tables E, valid N A t := by
  classical
  choose r hr using E.surj
  let s : A → E.G := fun a => r a * (r 1)⁻¹
  have hs (a) : E.p (s a) = a := by simp [s, hr]
  let f : N × A → E.G := fun x => E.i x.1 * s x.2
  have pf (x) : E.p (f x) = x.2 := by
    unfold f; rw [map_mul, hs, (E.exactness _).2 ⟨x.1, rfl⟩, one_mul]
  have fi (n) : f (n, 1) = E.i n := by simp [f, s]
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨n,a⟩ ⟨m,b⟩ h
      have hab : a = b := (pf (n,a)).symm.trans ((congrArg E.p h).trans (pf (m,b)))
      subst b
      exact Prod.ext (E.inj (mul_right_cancel h)) rfl
    · intro g
      obtain ⟨n, hn⟩ := (E.exactness (g * (s (E.p g))⁻¹)).1 (by simp [hs])
      exact ⟨(n, E.p g), show E.i n * s (E.p g) = g by rw [hn, inv_mul_cancel_right]⟩
  let e := Equiv.ofBijective f bij
  let t : Table (N × A) := fun x y => e.symm (e x * e y)
  have ht (x y) : e (t x y) = e x * e y := e.apply_symm_apply _
  have ei (n) : e (n, 1) = E.i n := fi n
  have eo : e 1 = 1 := (ei 1).trans (map_one _)
  have pe (x) : E.p (e x) = x.2 := pf x
  refine ⟨t, ⟨e, ht⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    apply e.injective
    simp only [ht, mul_assoc]
  · intro x
    apply e.injective
    rw [ht, eo, one_mul]
  · intro x
    apply e.injective
    rw [ht, eo, mul_one]
  · intro x
    refine ⟨e.symm (e x)⁻¹, e.injective ?_⟩
    rw [ht, e.apply_symm_apply, inv_mul_cancel, eo]
  · intro n m
    apply e.injective
    rw [ht, ei, ei, ei, map_mul]
  · intro x y
    rw [← pe, ht, map_mul, pe, pe]

lemma realize (t : Table (N × A)) (h : valid N A t) :
    ∃ E : Extension N A, t ∈ tables E := by
  choose inv hi using h.2.2.2.1
  let : Mul (N × A) := ⟨t⟩
  let : Inv (N × A) := ⟨inv⟩
  let gr : Group (N × A) := Group.ofLeftAxioms h.1 h.2.1 hi
  let : MulOne (N × A) := gr.toMulOneClass.toMulOne
  let E : Extension N A := {
    G := N × A
    i := { toFun := fun n => (n, 1), map_one' := rfl,
           map_mul' := fun n m => (h.2.2.2.2.1 n m).symm }
    p := { toFun := Prod.snd, map_one' := rfl, map_mul' := h.2.2.2.2.2 }
    inj := fun _ _ he => congrArg Prod.fst he
    surj := fun a => ⟨(1,a), rfl⟩
    exactness := by
      rintro ⟨n,a⟩
      change a = 1 ↔ ∃ m : N, (m, (1 : A)) = (n,a)
      simp [eq_comm] }
  exact ⟨E, Equiv.refl _, fun _ _ => rfl⟩

lemma transport {E F : Extension N A} (u : E.G ≃* F.G) :
    tables E ⊆ tables F := by
  rintro t ⟨e,h⟩
  exact ⟨e.trans u.toEquiv, fun x y => (congrArg u (h x y)).trans (map_mul u _ _)⟩

def signature (N A : Type) [CommGroup N] [CommGroup A] :
    Quotient (sameGroup N A) → Set (Table (N × A)) :=
  Quotient.lift tables (by
    intro E F h
    obtain ⟨u⟩ := h
    exact Set.Subset.antisymm (transport u) (transport u.symm))

lemma separates : Function.Injective (signature N A) := by
  intro q r
  induction q using Quotient.inductionOn with
  | _ E =>
    induction r using Quotient.inductionOn with
    | _ F =>
      change tables E = tables F → _
      intro h
      obtain ⟨t, ht, _⟩ := normalize E
      have ht' : t ∈ tables F := h ▸ ht
      obtain ⟨e,he⟩ := ht
      obtain ⟨f,hf⟩ := ht'
      apply Quotient.sound
      refine ⟨{ toEquiv := e.symm.trans f, map_mul' := ?_ }⟩
      intro x y
      change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
      rw [← hf]
      apply congrArg f
      apply e.injective
      simp only [he, Equiv.apply_symm_apply]

variable [Fintype N] [Fintype A]

lemma orbit_eq {E : Extension N A} {t : Table (N × A)} (ht : t ∈ tables E) :
    (↑(orbitTables t) : Set _) = tables E := by
  classical
  obtain ⟨e,he⟩ := ht
  letI : DecidableEq (N × A) := fun a b => Classical.propDecidable (a = b)
  ext u
  change u ∈ orbitTables t ↔ _
  unfold orbitTables
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, _, rfl⟩
    refine ⟨p.trans e, ?_⟩
    intro x y
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, he]
  · rintro ⟨f,hf⟩
    let p := f.trans e.symm
    refine ⟨p, Finset.mem_univ _, ?_⟩
    funext x y
    apply p.injective
    rw [Equiv.apply_symm_apply]
    apply e.injective
    rw [he]
    simp only [p, Equiv.trans_apply, Equiv.apply_symm_apply, hf]

end OMA.S_mo_273748_c2

open OMA.S_mo_273748_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_273748_c2.main := by
  classical
  intro N A _ _ _ _
  let S := (Finset.univ.filter (valid N A)).image orbitTables
  let c : Finset (Table (N × A)) → Set (Table (N × A)) := fun s => ↑s
  have hr : Set.range (signature N A) = ↑(S.image c) := by
    ext u
    change (∃ q, signature N A q = u) ↔ u ∈ S.image c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨E,rfl⟩ := Quotient.exists_rep q
      obtain ⟨t,ht,hv⟩ := normalize E
      exact ⟨orbitTables t, Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩, orbit_eq ht⟩
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨E,hE⟩ := realize t (Finset.mem_filter.mp ht).2
      exact ⟨Quotient.mk _ E, (orbit_eq hE).symm⟩
  let e := (Equiv.ofInjective (signature N A) separates).trans (Equiv.setCongr hr)
  refine ⟨Finite.of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e]
  change Nat.card ↥(S.image c) = count N A
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_image_of_injective _ (show Function.Injective c from Finset.coe_injective)]
  rfl
