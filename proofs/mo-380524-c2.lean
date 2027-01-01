import OMAStatements.S_mo_380524_c2

namespace SquareClassification
open OMA.S_mo_380524_c2
variable {G H : Type} [Group G] [Group H] {n : ℕ}

-- A graph over a subgroup can be enlarged one coset at a time.
private theorem extendGraph [Finite G] [Finite H]
    (P K : Subgroup (G × H)) (hk : K ≤ P)
    (hsq : ∀ p ∈ P, p ^ 2 ∈ K)
    (hker : ∀ p ∈ K, p.1 = 1 → p = 1)
    (honto : ∀ g : G, ∃ h : H, (g,h) ∈ P) :
    ∃ R : Subgroup (G × H), K ≤ R ∧ R ≤ P ∧
      (∀ p ∈ R, p.1 = 1 → p = 1) ∧ ∀ g : G, ∃ h : H, (g,h) ∈ R := by
  let S : Set (Subgroup (G × H)) := {R | K ≤ R ∧ R ≤ P ∧ ∀ p ∈ R, p.1 = 1 → p = 1}
  obtain ⟨R, hR, hm⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S)
    ⟨K, le_rfl, hk, hker⟩
  obtain ⟨kr, rp, rk⟩ := hR
  refine ⟨R, kr, rp, rk, ?_⟩
  intro g
  by_contra missing
  obtain ⟨h, hp⟩ := honto g
  let x : G × H := (g,h)
  have hx : x ∈ P := hp
  have xx : x * x ∈ R := kr (by rw [← sq]; exact hsq x hx)
  have swap (a : G × H) (ha : a ∈ R) : x⁻¹ * a * x ∈ R := by
    have h1 := kr (hsq (x⁻¹ * a) (P.mul_mem (P.inv_mem hx) (rp ha)))
    convert R.mul_mem (R.mul_mem h1 (R.inv_mem ha)) xx using 1
    rw [sq]; group
  let T : Subgroup (G × H) :=
    { carrier := {a | a ∈ R ∨ ∃ b ∈ R, a = x * b}
      one_mem' := Or.inl R.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨c,hc,rfl⟩) (hb | ⟨d,hd,rfl⟩)
        · exact Or.inl (R.mul_mem ha hb)
        · exact Or.inr ⟨_, R.mul_mem (swap a ha) hd, by group⟩
        · exact Or.inr ⟨_, R.mul_mem hc hb, mul_assoc ..⟩
        · left
          convert R.mul_mem (R.mul_mem xx (swap c hc)) hd using 1
          group
      inv_mem' := by
        rintro a (ha | ⟨c,hc,rfl⟩)
        · exact Or.inl (R.inv_mem ha)
        · exact Or.inr ⟨_, R.mul_mem (swap _ (R.inv_mem hc)) (R.inv_mem xx), by group⟩ }
  have rt : R ≤ T := fun _ ha => Or.inl ha
  have ht : T ∈ S := by
    refine ⟨kr.trans rt, ?_, ?_⟩
    · rintro a (ha | ⟨c,hc,rfl⟩)
      · exact rp ha
      · exact P.mul_mem hx (rp hc)
    · rintro a (ha | ⟨c,hc,rfl⟩) he
      · exact rk a ha he
      · change g * c.1 = 1 at he
        have e : g = c.1⁻¹ := eq_inv_of_mul_eq_one_left he
        exact (missing ⟨c.2⁻¹, by rw [e]; exact R.inv_mem hc⟩).elim
  have tr : T ≤ R := hm ht rt
  exact missing ⟨h, tr (show x ∈ T from Or.inr ⟨1,R.one_mem,(mul_one x).symm⟩)⟩

private theorem liftElem (a : Abelianization G) : ∃ x : G, Abelianization.of x = a :=
  QuotientGroup.mk_surjective a

private theorem ker (x : G) : Abelianization.of x = 1 ↔ x ∈ commutator G := by
  rw [← Abelianization.ker_of]
  rfl

private theorem torsion (f : Family n G) (x : G) :
    x ∈ commutator G ↔ x ∈ Subgroup.center G ∧ x^2 = 1 :=
  f.2.2.2.2.2.2.2.2.2.2.1 x

private theorem graph (f : Family n G) (a : Abelianization G) :
    ∃! d : commutator G, SquareGraph a d := by
  obtain ⟨x,rfl⟩ := liftElem a
  have hx : x^2 ∈ commutator G := by
    rw [← ker, map_pow]
    exact f.2.2.2.2.2.2.2.2.2.2.2.1 _
  refine ⟨⟨x^2,hx⟩, ⟨x,rfl,rfl⟩, ?_⟩
  rintro d ⟨y,hy,hd⟩
  have ht : x⁻¹ * y ∈ commutator G := by rw [← ker, map_mul, map_inv, hy, inv_mul_cancel]
  obtain ⟨hc,hs⟩ := (torsion f _).mp ht
  have comm : Commute x (x⁻¹ * y) := Subgroup.mem_center_iff.mp hc x
  apply Subtype.ext
  change (d : G) = x^2
  rw [← hd]
  simpa only [mul_inv_cancel_left, hs, mul_one] using comm.mul_pow 2

private theorem quotientIso (e : G ≃* H) :
    ∃ u : Abelianization G ≃* Abelianization H,
      ∀ x : G, u (Abelianization.of x) = Abelianization.of (e x) := by
  let f := Abelianization.map e.toMonoidHom
  let g := Abelianization.map e.symm.toMonoidHom
  have l : Function.LeftInverse g f := by
    intro a
    obtain ⟨x,rfl⟩ := liftElem a
    simp [f,g,Abelianization.map_of]
  have r : Function.RightInverse g f := by
    intro a
    obtain ⟨x,rfl⟩ := liftElem a
    simp [f,g,Abelianization.map_of]
  exact ⟨MulEquiv.ofBijective f ⟨l.injective,r.surjective⟩, fun x => Abelianization.map_of _ x⟩

private theorem forward (e : G ≃* H) :
    ∃ (u : Abelianization G ≃* Abelianization H) (v : commutator G ≃* commutator H),
      ∀ a d, SquareGraph a d ↔ SquareGraph (u a) (v d) := by
  obtain ⟨u,hu⟩ := quotientIso e
  have mem (x : G) : e x ∈ commutator H ↔ x ∈ commutator G := by
    rw [← ker, ← ker, ← hu, map_eq_one_iff u u.injective]
  have back (y : commutator H) : e.symm y ∈ commutator G := by
    rw [← mem, e.apply_symm_apply]
    exact y.property
  let v : commutator G ≃* commutator H :=
    { toFun := fun x => ⟨e x,(mem x).mpr x.property⟩
      invFun := fun y => ⟨e.symm y,back y⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul e (x : G) (y : G)) }
  refine ⟨u,v,?_⟩
  intro a d
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact ⟨e x,(hu x).symm, by rw [← map_pow,hx]; rfl⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,u.injective ((hu x).trans hy), e.injective (by rw [map_pow]; exact he)⟩

private theorem injKer {A B : Type} [Group A] [Group B] (f : A →* B)
    (h : ∀ a, f a = 1 → a = 1) : Function.Injective f := by
  intro a b he
  exact inv_mul_eq_one.mp (h (a⁻¹*b) (by rw [map_mul,map_inv,he,inv_mul_cancel]))

private theorem backward (f : Family n G) (j : Family n H)
    (u : Abelianization G ≃* Abelianization H) (v : commutator G ≃* commutator H)
    (h : ∀ a d, SquareGraph a d ↔ SquareGraph (u a) (v d)) :
    Nonempty (G ≃* H) := by
  let : Finite G := f.2.1
  let : Finite H := j.2.1
  -- P is the pullback along u. Modulo the graph of v every square vanishes.
  let P : Subgroup (G × H) :=
    { carrier := {p | u (Abelianization.of p.1) = Abelianization.of p.2}
      one_mem' := by change u (Abelianization.of 1) = Abelianization.of 1; simp
      mul_mem' := by
        intro x y hx hy
        change u (Abelianization.of (x.1*y.1)) = Abelianization.of (x.2*y.2)
        rw [map_mul,map_mul,map_mul,hx,hy]
      inv_mem' := by
        intro x hx
        change u (Abelianization.of x.1⁻¹) = Abelianization.of x.2⁻¹
        rw [map_inv,map_inv,map_inv,hx] }
  let m : commutator G →* G × H :=
    (commutator G).subtype.prod ((commutator H).subtype.comp v.toMonoidHom)
  have kp : m.range ≤ P := by
    rintro _ ⟨d,rfl⟩
    change u (Abelianization.of (d : G)) = Abelianization.of (v d : H)
    rw [(ker _).mpr d.property, (ker _).mpr (v d).property,map_one]
  have squares (p : G × H) (hp : p ∈ P) : p^2 ∈ m.range := by
    change u (Abelianization.of p.1) = Abelianization.of p.2 at hp
    have dsq {A : Type} [Group A] (fa : Family n A) (x : A) : x^2 ∈ commutator A := by
      rw [← ker,map_pow]
      exact fa.2.2.2.2.2.2.2.2.2.2.2.1 _
    let d : commutator G := ⟨p.1^2,dsq f _⟩
    let b : commutator H := ⟨p.2^2,dsq j _⟩
    have hv := (h _ d).mp (show SquareGraph (Abelianization.of p.1) d from ⟨p.1,rfl,rfl⟩)
    rw [hp] at hv
    have eq : v d = b := (graph j _).unique hv ⟨p.2,rfl,rfl⟩
    exact ⟨d, Prod.ext rfl (congrArg Subtype.val eq)⟩

  have base (p : G × H) (hp : p ∈ m.range) (he : p.1 = 1) : p = 1 := by
    obtain ⟨d,rfl⟩ := hp
    have hd : d = 1 := Subtype.ext he
    rw [hd,map_one]
  have onto (g : G) : ∃ y : H, (g,y) ∈ P := by
    obtain ⟨y,hy⟩ := liftElem (u (Abelianization.of g))
    exact ⟨y,hy.symm⟩
  obtain ⟨R,kr,rp,rk,ro⟩ := extendGraph P m.range kp squares base onto
  let l := (MonoidHom.fst G H).comp R.subtype
  let r := (MonoidHom.snd G H).comp R.subtype
  have li : Function.Injective l := injKer l fun a ha => Subtype.ext (rk _ a.property ha)
  have ls : Function.Surjective l := by
    intro g
    obtain ⟨y,hy⟩ := ro g
    exact ⟨⟨(g,y),hy⟩,rfl⟩
  -- An element killed by the second projection lies over the derived group.
  -- There the two projections are already related by v.
  have ri : Function.Injective r := by
    apply injKer
    intro a ha
    have hp : u (Abelianization.of (l a)) = Abelianization.of (r a) := rp a.property
    rw [ha,map_one] at hp
    let d : commutator G := ⟨l a, (ker _).mp (u.injective (hp.trans (map_one u).symm))⟩
    let b : R := ⟨m d,kr ⟨d,rfl⟩⟩
    have ab : a = b := li rfl
    have vd : v d = 1 := Subtype.ext (show r b = 1 from ab ▸ ha)
    have de : d = 1 := v.injective (vd.trans (map_one v).symm)
    exact li ((show l a = 1 from congrArg Subtype.val de).trans (map_one l).symm)
  let e := MulEquiv.ofBijective l ⟨li,ls⟩
  have rb : Function.Bijective r := (Nat.bijective_iff_injective_and_card r).mpr
    ⟨ri,(Nat.card_congr e.toEquiv).trans (f.2.2.2.1.trans j.2.2.2.1.symm)⟩
  exact ⟨e.symm.trans (MulEquiv.ofBijective r rb)⟩

end SquareClassification

open SquareClassification OMA.S_mo_380524_c2

theorem OMA.solution : type_of% @OMA.S_mo_380524_c2.main := by
  intro n G H _ _ f j
  refine ⟨?_, graph f, ?_⟩
  · have hc : Nat.card G = Nat.card (Abelianization G) * Nat.card (commutator G) :=
      (commutator G).card_eq_card_quotient_mul_card_subgroup
    rw [f.2.2.2.1,f.2.2.2.2.2.2.2.1] at hc
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^n by positivity)
    rw [← hc, ← pow_mul, ← pow_add, show 2*n*3 = 5*n+n by omega]
  · exact ⟨fun ⟨e⟩ => forward e, fun ⟨u,v,h⟩ => backward f j u v h⟩
