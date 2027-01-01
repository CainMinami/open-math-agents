import OMAStatements.S_mo_463245_c2

namespace OMA.S_mo_463245_c2

variable {I E : Type} [TopologicalSpace E] {A : Model I → Prop}

private theorem necessary (P : Bundle E A) : LocalForm A (invariantOf P) := by
  refine ⟨P.support, fun a => ?_⟩
  obtain ⟨m, hm, T, τ, j, e, _, he, ⟨t, ht⟩, comm, full, hr⟩ := P.charts (P.p a)
  obtain ⟨x, hx⟩ := full t a ht.symm
  refine ⟨m, hm, T, τ, e, he, ⟨(t,x), hx.symm⟩, ?_, hr⟩
  intro u v y
  change P.p (e (u,v)) = P.p y ↔ _
  rw [comm]
  exact ⟨fun h => full u y h.symm, by rintro ⟨w, rfl⟩; exact (comm u w).symm⟩

private theorem partition {d : Pattern I E} (hd : LocalForm A d) :
    Equivalence d.same := by
  constructor
  · intro a
    obtain ⟨m, _, T, τ, e, _, ⟨⟨t,x⟩, rfl⟩, h, _⟩ := hd.2 a
    exact (h t x _).mpr ⟨x,rfl⟩
  · intro a b hab
    obtain ⟨m, _, T, τ, e, _, ⟨⟨t,x⟩, rfl⟩, h, _⟩ := hd.2 a
    obtain ⟨y,rfl⟩ := (h t x b).mp hab
    exact (h t y _).mpr ⟨x,rfl⟩
  · intro a b c hab hbc
    obtain ⟨m, _, T, τ, e, _, ⟨⟨t,x⟩, rfl⟩, h, _⟩ := hd.2 a
    obtain ⟨y,rfl⟩ := (h t x b).mp hab
    exact (h t x c).mpr ((h t y c).mp hbc)

private theorem reconstruct {d : Pattern I E} (hd : LocalForm A d) :
    ∃ P : Bundle E A, invariantOf P = d := by
  let s : Setoid E := ⟨d.same, partition hd⟩
  let q : E → Quotient s := Quotient.mk s
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  have ker : ∀ x y, q x = q y ↔ d.same x y :=
    fun x y => by
      change (Quotient.mk s x = Quotient.mk s y ↔ @Setoid.r E s x y)
      exact ⟨Quotient.exact, @Quotient.sound E s x y⟩
  have charts : Trivial A d.r q := by
    intro b
    obtain ⟨a,rfl⟩ := hq.surjective b
    obtain ⟨m, hm, T, τ, e, he, ⟨⟨t₀,x₀⟩, rfl⟩, h, hr⟩ := hd.2 a
    let j : T → Quotient s := fun t => q (e (t,x₀))
    have fiber : ∀ t y, q y = j t ↔ ∃ z, y = e (t,z) := by
      intro t y
      exact (eq_comm.trans (ker (e (t,x₀)) y)).trans (h t x₀ y)
    have comm : ∀ t x, q (e (t,x)) = j t :=
      fun t x => (fiber t _).mpr ⟨x,rfl⟩
    refine ⟨m, hm, T, τ, j, e, ?_, he, ⟨t₀,rfl⟩, comm, fun t y => (fiber t y).mp, hr⟩
    refine ⟨hq.continuous.comp (he.1.comp (continuous_id.prodMk continuous_const)), ?_, ?_⟩
    · intro u v huv
      obtain ⟨w, hw⟩ := (fiber v (e (u,x₀))).mp huv
      exact congrArg Prod.fst (he.2.1 hw)
    · intro U hU
      have pre : q ⁻¹' (j '' U) = e '' (Prod.fst ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨u,hu,hy⟩
          obtain ⟨w, hw⟩ := (fiber u y).mp hy.symm
          exact ⟨(u,w),hu,hw.symm⟩
        · rintro ⟨⟨u,w⟩,hu,rfl⟩
          exact ⟨u,hu,(comm u w).symm⟩
      apply (isOpen_coinduced (f := q)).mpr
      rw [pre]
      exact he.2.2 _ (hU.preimage continuous_fst)
  have supp : ∀ i x y z, d.r i x y z → q x = q y ∧ q x = q z := by
    intro i x y z h
    exact ⟨(ker x y).mpr (hd.1 i x y z h).1, (ker x z).mpr (hd.1 i x y z h).2⟩
  refine ⟨⟨Quotient s, inferInstance, q, hq, d.r, supp, charts⟩, ?_⟩
  change Pattern.mk (fun x y => q x = q y) d.r = d
  rw [show (fun x y => q x = q y) = d.same from
    funext fun x => funext fun y => propext (ker x y)]

private theorem descend (P Q : Bundle E A) (h : E ≃ₜ E)
    (hk : ∀ x y, P.p x = P.p y → Q.p (h x) = Q.p (h y)) :
    ∃ k : P.B → Q.B, Continuous k ∧ ∀ x, k (P.p x) = Q.p (h x) := by
  choose f hf using P.quot.surjective
  let k := fun b => Q.p (h (f b))
  have comm : ∀ x, k (P.p x) = Q.p (h x) := fun x => hk _ _ (hf (P.p x))
  refine ⟨k, P.quot.continuous_iff.mpr ?_, comm⟩
  rw [show k ∘ P.p = Q.p ∘ h from funext comm]
  exact Q.quot.continuous.comp h.continuous

private theorem complete (P Q : Bundle E A) :
    Iso P Q ↔ Conjugate (invariantOf P) (invariantOf Q) := by
  constructor
  · rintro ⟨h,k,c,r⟩
    refine ⟨h, ?_, r⟩
    intro x y
    change P.p x = P.p y ↔ Q.p (h x) = Q.p (h y)
    rw [← c, ← c, k.injective.eq_iff]
  · rintro ⟨h,hk,r⟩
    change ∀ x y, P.p x = P.p y ↔ Q.p (h x) = Q.p (h y) at hk
    obtain ⟨k,ck,ek⟩ := descend P Q h (fun x y => (hk x y).mp)
    obtain ⟨l,cl,el⟩ := descend Q P h.symm (by
      intro x y hxy
      apply (hk _ _).mpr
      simpa using hxy)
    have lk : Function.LeftInverse l k := by
      intro b
      obtain ⟨x,rfl⟩ := P.quot.surjective b
      rw [ek, el, h.symm_apply_apply]
    have kl : Function.RightInverse l k := by
      intro b
      obtain ⟨x,rfl⟩ := Q.quot.surjective b
      rw [el, ek, h.apply_symm_apply]
    exact ⟨h, ⟨⟨k,l,lk,kl⟩,ck,cl⟩, ek, r⟩

private theorem classify (X : Type) [TopologicalSpace X] (D : Model I → Prop) :
    Classifies X D := by
  refine ⟨?_, complete⟩
  ext d
  exact ⟨by rintro ⟨P,rfl⟩; exact necessary P, reconstruct⟩

end OMA.S_mo_463245_c2

open OMA.S_mo_463245_c2

theorem OMA.solution : type_of% @OMA.S_mo_463245_c2.main := by
  intro X _
  exact ⟨by intros; apply classify, by intros; apply classify, classify X covering⟩
