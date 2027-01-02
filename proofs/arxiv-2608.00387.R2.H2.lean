import OMAReductions.R_arxiv_2608_00387_R2

-- Credit: @Qwert-ly

/-!
# Marked quotients of finite abelian groups

For a fixed epimorphism to G, push out its kernel along each map to K.
The resulting extension together with its lift has no automorphisms.
Counting the possible identifications of its middle group gives the
automorphism denominator. A free presentation of G gives the total mass.
-/

noncomputable section

open Classical

private abbrev BitGroup := Multiplicative (ZMod 2)
private abbrev Plane (j : ℕ) := Fin j → BitGroup
private abbrev Onto (A B : Type) [CommGroup A] [CommGroup B] :=
  { f : A →* B // Function.Surjective f }

variable {A B G K E : Type} [CommGroup A] [CommGroup B] [CommGroup G]
  [CommGroup K] [CommGroup E]

private local instance finiteHom [Finite A] [Finite B] : Finite (A →* B) :=
  FunLike.finite _

private local instance finiteIso [Finite A] [Finite B] : Finite (A ≃* B) :=
  FunLike.finite _

private theorem bitCard : Nat.card BitGroup = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private theorem planeCard (j : ℕ) : Nat.card (Plane j) = 2 ^ j := by
  rw [Nat.card_fun, bitCard, Nat.card_fin]

private theorem characters (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* BitGroup) = Nat.card (powMonoidHom (α := A) 2).ker := by
  have roots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity n).ge
  have : HasEnoughRootsOfUnity ℂ (Nat.card BitGroup) := roots _
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) := roots _
  let c := (IsCyclic.monoidHom_equiv_self BitGroup ℂ).some
  let d := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some
  let flip : (A →* BitGroup →* ℂˣ) ≃ (BitGroup →* A →* ℂˣ) :=
    ⟨MonoidHom.flip, MonoidHom.flip, fun _ => rfl, fun _ => rfl⟩
  let e : (A →* BitGroup) ≃ (BitGroup →* A) :=
    c.symm.monoidHomCongrRightEquiv.trans (flip.trans d.monoidHomCongrRightEquiv)
  let t := (IsCyclic.monoidHom_mulEquiv_rootsOfUnity BitGroup A).some
  rw [Nat.card_congr e, Nat.card_congr t.toEquiv, bitCard]
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (toUnits : A ≃* Aˣ).toEquiv ?_
  intro a
  change a ^ 2 = 1 ↔ (toUnits a) ^ 2 = 1
  rw [← map_pow, MulEquiv.map_eq_one_iff]

private theorem planeCharacters (j : ℕ) :
    Nat.card (Plane j →* BitGroup) = 2 ^ j := by
  rw [characters, ← planeCard]
  apply Nat.card_congr
  have sq : ∀ x : BitGroup, x ^ 2 = 1 := by decide
  exact Equiv.subtypeUnivEquiv fun x => show x ^ 2 = 1 from funext fun i => sq (x i)

private theorem ontoPair (f : A →* B) (g : A →* BitGroup) :
    Function.Surjective (g.prod f) ↔ Function.Surjective f ∧ ¬ f.ker ≤ g.ker := by
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨x, hx⟩ := h (1, b)
      exact ⟨x, congrArg Prod.snd hx⟩
    · intro le
      obtain ⟨u, hu⟩ := exists_ne (1 : BitGroup)
      obtain ⟨x, hx⟩ := h (u, 1)
      have hxk : x ∈ f.ker := MonoidHom.mem_ker.mpr (congrArg Prod.snd hx)
      exact hu ((show g x = u from congrArg Prod.fst hx).symm.trans
        (MonoidHom.mem_ker.mp (le hxk)))
  · rintro ⟨hf, hn⟩ ⟨u, b⟩
    obtain ⟨x, hx⟩ := hf b
    obtain ⟨y, hy, hny⟩ : ∃ y, f y = 1 ∧ g y ≠ 1 := by
      by_contra! h
      exact hn fun z hz => h z hz
    have bit : ∀ a b c : BitGroup, c ≠ 1 → a ≠ b → a * c = b := by decide
    by_cases h : g x = u
    · exact ⟨x, Prod.ext h hx⟩
    · have hfxy : f (x * y) = b := by rw [map_mul, hy, mul_one, hx]
      exact ⟨x * y, Prod.ext ((map_mul g x y).trans (bit _ _ _ hny h)) hfxy⟩

private def pairEquiv (A B : Type) [CommGroup A] [CommGroup B] :
    (Σ f : Onto A B, { g : A →* BitGroup // ¬ f.val.ker ≤ g.ker }) ≃
      Onto A (BitGroup × B) where
  toFun x := ⟨x.2.val.prod x.1.val, (ontoPair _ _).mpr ⟨x.1.property, x.2.property⟩⟩
  invFun x := by
    let f := (MonoidHom.snd BitGroup B).comp x.val
    let g := (MonoidHom.fst BitGroup B).comp x.val
    have h := (ontoPair f g).mp (show Function.Surjective (g.prod f) from x.property)
    exact ⟨⟨f, h.1⟩, ⟨g, h.2⟩⟩
  left_inv := by rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩; rfl
  right_inv := by intro x; rfl

private def splitPlane (j : ℕ) : Plane (j + 1) ≃* BitGroup × Plane j where
  toEquiv := (Fin.consEquiv (fun _ : Fin (j + 1) => BitGroup)).symm
  map_mul' _ _ := rfl

private def ontoCongr (e : B ≃* E) : Onto A B ≃ Onto A E where
  toFun f := ⟨e.toMonoidHom.comp f.val, e.surjective.comp f.property⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.val, e.symm.surjective.comp f.property⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.val x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (f.val x))

private theorem nextChoices [Finite A] {j : ℕ} (f : Onto A (Plane j)) :
    (Nat.card { g : A →* BitGroup // ¬ f.val.ker ≤ g.ker } : ℝ) =
      (Nat.card (powMonoidHom (α := A) 2).ker : ℝ) - 2 ^ j := by
  let p := fun g : A →* BitGroup => f.val.ker ≤ g.ker
  have e : { g // p g } ≃ (Plane j →* BitGroup) := f.val.liftOfSurjective f.property
  have h := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, Nat.card_congr e, planeCharacters, characters] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h

private theorem framesCount (A : Type) [CommGroup A] [Finite A] (j : ℕ) :
    (∏ k ∈ Finset.range j, ((Nat.card (powMonoidHom (α := A) 2).ker : ℝ) - 2 ^ k)) =
      (Nat.card (Onto A (Plane j)) : ℝ) := by
  induction j with
  | zero =>
    have : Nonempty (Onto A (Plane 0)) :=
      ⟨⟨1, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩
    have : Subsingleton (Onto A (Plane 0)) :=
      ⟨fun _ _ => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
    rw [Finset.prod_range_zero, Nat.card_unique, Nat.cast_one]
  | succ j ih =>
    let := Fintype.ofFinite (Onto A (Plane j))
    rw [Finset.prod_range_succ, ih, Nat.card_congr (ontoCongr (A := A) (splitPlane j)),
      ← Nat.card_congr (pairEquiv A (Plane j)), Nat.card_sigma, Nat.cast_sum]
    simp only [nextChoices, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card]

private abbrev Projections (E G K : Type) [CommGroup E] [CommGroup G] [CommGroup K] :=
  Σ p : Onto E G, (↥p.val.ker ≃* K)

private def inc (p : Projections E G K) : K →* E :=
  p.1.val.ker.subtype.comp p.2.symm.toMonoidHom

private theorem incInj (p : Projections E G K) : Function.Injective (inc p) :=
  fun _ _ h => p.2.symm.injective (Subtype.ext h)

private theorem incKer (p : Projections E G K) (k : K) : p.1.val (inc p k) = 1 :=
  (p.2.symm k).property

private theorem incOnto (p : Projections E G K) (x : E) (hx : p.1.val x = 1) :
    ∃ k, inc p k = x :=
  ⟨p.2 ⟨x, hx⟩, congrArg Subtype.val (p.2.symm_apply_apply ⟨x, hx⟩)⟩

private theorem projectionCard (p : Projections E G K) :
    Nat.card E = Nat.card G * Nat.card K := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup p.1.val.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p.1.val p.1.property).toEquiv,
    Nat.card_congr p.2.toEquiv]

/- The parameter b selects all lifts or just the surjective ones. -/
private abbrev Maps (b : Prop) (A K : Type) [CommGroup A] [CommGroup K] :=
  { h : A →* K // b → Function.Surjective h }

private abbrev Lifts (b : Prop) (f : Onto A G) (p : Projections E G K) :=
  { g : Maps b A E // ∀ x, p.1.val (g.val x) = f.val x }

private abbrev Diagrams (b : Prop) (f : Onto A G) (K E : Type) [CommGroup K] [CommGroup E] :=
  Σ p : Projections E G K, Lifts b f p

variable {b : Prop} {f : Onto A G}

private def restriction (y : Diagrams b f K E) : Maps b f.val.ker K := by
  let g := y.2.val.val
  let r : f.val.ker →* y.1.1.val.ker :=
    (g.comp f.val.ker.subtype).codRestrict _ fun x =>
      show y.1.1.val (g x) = 1 from (y.2.property x).trans x.property
  refine ⟨y.1.2.toMonoidHom.comp r, fun hb k => ?_⟩
  let z := y.1.2.symm k
  obtain ⟨a, ha⟩ := y.2.val.property hb z.val
  have h : f.val a = 1 := (y.2.property a).symm.trans
    ((congrArg y.1.1.val ha).trans z.property)
  exact ⟨⟨a, h⟩, (congrArg y.1.2 (show r ⟨a, h⟩ = z from Subtype.ext ha)).trans
    (y.1.2.apply_symm_apply k)⟩

private theorem restrictionEq (y : Diagrams b f K E) (x : f.val.ker) :
    inc y.1 ((restriction y).val x) = y.2.val.val x :=
  congrArg Subtype.val (y.1.2.symm_apply_apply
    ⟨y.2.val.val x, (y.2.property x).trans x.property⟩)

private def totalMap (y : Diagrams b f K E) : A × K →* E :=
  y.2.val.val.coprod (inc y.1)

private theorem totalProj (y : Diagrams b f K E) (x : A × K) :
    y.1.1.val (totalMap y x) = f.val x.1 := by
  rw [totalMap, MonoidHom.coprod_apply, map_mul, incKer, mul_one, y.2.property]

private theorem totalSurj (y : Diagrams b f K E) : Function.Surjective (totalMap y) := by
  intro z
  obtain ⟨a, ha⟩ := f.property (y.1.1.val z)
  obtain ⟨k, hk⟩ := incOnto y.1 (z / y.2.val.val a) (by
    rw [map_div, y.2.property, ha, div_self'])
  exact ⟨(a, k), by
    change y.2.val.val a * inc y.1 k = z
    rw [hk, mul_comm, div_mul_cancel]⟩

private theorem totalInj : Function.Injective (totalMap (b := b) (f := f) (K := K) (E := E)) := by
  intro y z h
  have hp : y.1.1 = z.1.1 := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro a
    obtain ⟨x, rfl⟩ := totalSurj y a
    exact (totalProj y x).trans (by rw [h, totalProj])
  have hi (k : K) : inc y.1 k = inc z.1 k := by
    simpa only [totalMap, MonoidHom.coprod_apply, map_one, one_mul] using
      DFunLike.congr_fun h (1, k)
  have hg (a : A) : y.2.val.val a = z.2.val.val a := by
    simpa only [totalMap, MonoidHom.coprod_apply, map_one, mul_one] using
      DFunLike.congr_fun h (a, 1)
  rcases y with ⟨⟨p, u⟩, g⟩
  rcases z with ⟨⟨q, v⟩, l⟩
  change p = q at hp
  subst q
  have huv : u = v := by
    have hs : u.symm = v.symm := MulEquiv.ext fun k => Subtype.ext (hi k)
    exact congrArg MulEquiv.symm hs
  subst v
  have hgl : g = l := Subtype.ext (Subtype.ext (MonoidHom.ext hg))
  subst l
  rfl

private def relations (f : Onto A G) (h : Maps b f.val.ker K) : Subgroup (A × K) :=
  (f.val.ker.subtype.prod h.val⁻¹).range

private theorem memRelations (h : Maps b f.val.ker K) (a : A) (k : K) :
    (a, k) ∈ relations f h ↔ ∃ ha : f.val a = 1, h.val ⟨a, ha⟩ * k = 1 := by
  constructor
  · rintro ⟨⟨x, hx⟩, he⟩
    change (x, (h.val ⟨x, hx⟩)⁻¹) = (a, k) at he
    cases he
    exact ⟨hx, mul_inv_cancel _⟩
  · rintro ⟨ha, he⟩
    exact ⟨⟨a, ha⟩, Prod.ext rfl (inv_eq_of_mul_eq_one_right he)⟩

private theorem totalKer (y : Diagrams b f K E) :
    (totalMap y).ker = relations f (restriction y) := by
  apply Subgroup.ext
  rintro ⟨a, k⟩
  rw [MonoidHom.mem_ker, memRelations]
  have eq (ha : f.val a = 1) :
      inc y.1 ((restriction y).val ⟨a, ha⟩ * k) = totalMap y (a, k) := by
    simp only [map_mul, restrictionEq, totalMap, MonoidHom.coprod_apply]
  constructor
  · intro hz
    have ha : f.val a = 1 :=
      (totalProj y (a, k)).symm.trans ((congrArg y.1.1.val hz).trans (map_one _))
    exact ⟨ha, incInj y.1 ((eq ha).trans (hz.trans (map_one _).symm))⟩
  · rintro ⟨ha, hk⟩
    rw [← eq ha, hk, map_one]

private theorem recover (h : Maps b f.val.ker K) (q : A × K →* E)
    (sq : Function.Surjective q) (kq : q.ker = relations f h) :
    ∃ y : Diagrams b f K E, restriction y = h ∧ totalMap y = q := by
  let t := f.val.comp (MonoidHom.fst A K)
  have kt : q.ker ≤ t.ker := by
    rintro ⟨a, k⟩ hk
    rw [kq, memRelations] at hk
    obtain ⟨ha, _⟩ := hk
    exact ha
  let p : E →* G := q.liftOfSurjective sq ⟨t, kt⟩
  have pq (a : A) (k : K) : p (q (a, k)) = f.val a :=
    q.liftOfRightInverse_comp_apply (Function.surjInv sq)
      (Function.rightInverse_surjInv sq) ⟨t, kt⟩ (a, k)
  have sp : Function.Surjective p := by
    intro x
    obtain ⟨a, rfl⟩ := f.property x
    exact ⟨q (a, 1), pq a 1⟩
  let i := q.comp (MonoidHom.inr A K)
  let g := q.comp (MonoidHom.inl A K)
  have decomp (a : A) (k : K) : g a * i k = q (a, k) := by
    change q (a, 1) * q (1, k) = _
    rw [← map_mul]
    simp
  have gh (x : f.val.ker) : g x.val = i (h.val x) := by
    have hz : (x.val, (h.val x)⁻¹) ∈ q.ker := by
      rw [kq, memRelations]
      exact ⟨x.property, mul_inv_cancel _⟩
    apply mul_inv_eq_one.mp
    rw [← map_inv, decomp]
    exact hz
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_one i).mpr
    intro k hk
    have hz : ((1 : A), k) ∈ q.ker := hk
    rw [kq, memRelations] at hz
    obtain ⟨ha, he⟩ := hz
    change h.val 1 * k = 1 at he
    rwa [map_one, one_mul] at he
  let j : K →* p.ker := i.codRestrict _ fun k =>
    show p (i k) = 1 from (pq 1 k).trans (map_one _)
  have sj : Function.Surjective j := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨a, k⟩, rfl⟩ := sq z
    have ha : f.val a = 1 := (pq a k).symm.trans hz
    refine ⟨h.val ⟨a, ha⟩ * k, Subtype.ext ?_⟩
    change i (h.val ⟨a, ha⟩ * k) = q (a, k)
    rw [map_mul, ← gh, decomp]
  let u := MulEquiv.ofBijective j ⟨fun _ _ he => inj (congrArg Subtype.val he), sj⟩
  let P : Projections E G K := ⟨⟨p, sp⟩, u.symm⟩
  have sg : b → Function.Surjective g := by
    intro hb z
    obtain ⟨⟨a, k⟩, rfl⟩ := sq z
    obtain ⟨x, rfl⟩ := h.property hb k
    exact ⟨a * x.val, by rw [map_mul, gh, decomp]⟩
  let y : Diagrams b f K E := ⟨P, ⟨⟨g, sg⟩, fun a => pq a 1⟩⟩
  refine ⟨y, Subtype.ext (MonoidHom.ext fun x => inj ?_), MonoidHom.ext ?_⟩
  · exact (restrictionEq y x).trans (gh x)
  · rintro ⟨a, k⟩
    exact decomp a k

private theorem quotientCard (h : Maps b f.val.ker K) :
    Nat.card ((A × K) ⧸ relations f h) = Nat.card G * Nat.card K := by
  obtain ⟨y, _, _⟩ := recover (f := f) h (QuotientGroup.mk' (relations f h))
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
  exact projectionCard y.1

private theorem fiberCard (h : Maps b f.val.ker K) (E : Type) [CommGroup E] :
    Nat.card { y : Diagrams b f K E // restriction y = h } =
      Nat.card (((A × K) ⧸ relations f h) ≃* E) := by
  let N := relations f h
  let Y := { y : Diagrams b f K E // restriction y = h }
  have ker (y : Y) : (totalMap y.val).ker = N := by
    rw [totalKer, y.property]
  let equiv (y : Y) : ((A × K) ⧸ N) ≃* E :=
    (QuotientGroup.quotientMulEquivOfEq (ker y).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (totalMap y.val) (totalSurj y.val))
  have ev (y : Y) (x : A × K) :
      equiv y (QuotientGroup.mk' N x) = totalMap y.val x := by
    change QuotientGroup.quotientKerEquivOfSurjective (totalMap y.val) (totalSurj y.val)
      (QuotientGroup.quotientMulEquivOfEq (ker y).symm (QuotientGroup.mk x)) = _
    rw [QuotientGroup.quotientMulEquivOfEq_mk]; rfl
  apply Nat.card_congr
  refine Equiv.ofBijective equiv ⟨?_, ?_⟩
  · intro y z he
    apply Subtype.ext
    apply totalInj
    apply MonoidHom.ext
    intro x
    rw [← ev y, ← ev z, he]
  · intro e
    let q := e.toMonoidHom.comp (QuotientGroup.mk' N)
    have kq : q.ker = N := by
      apply Subgroup.ext
      intro x
      change e (QuotientGroup.mk' N x) = 1 ↔ x ∈ N
      rw [MulEquiv.map_eq_one_iff]
      exact QuotientGroup.eq_one_iff x
    obtain ⟨y, hy, hq⟩ := recover (f := f) h q
      (e.surjective.comp (QuotientGroup.mk'_surjective _)) kq
    refine ⟨⟨y, hy⟩, MulEquiv.ext fun z => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact (ev ⟨y, hy⟩ x).trans (DFunLike.congr_fun hq x)

/- Representatives can be indexed by a finite set since a labelled
multiplication table determines the group up to isomorphism. -/
private abbrev Models (N : ℕ) := { T : CommGrpCat.{0} // Nat.card T = N }

private def modelRel (N : ℕ) : Setoid (Models N) where
  r X Y := Nonempty (X.val ≃* Y.val)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

private def Represents {n : ℕ} (N : ℕ) (T : Fin n → CommGrpCat.{0}) : Prop :=
  ∀ (X : Type) [CommGroup X], Nat.card X = N → ∃! i, Nonempty (X ≃* T i)

private theorem representatives (N : ℕ) (hN : N ≠ 0) :
    ∃ (n : ℕ) (T : Fin n → CommGrpCat.{0}),
      (∀ i, Nat.card (T i) = N) ∧ Represents N T := by
  let R := modelRel N
  let I := Quotient R
  let X (i : I) := (Quotient.out i).val
  have cardX (i : I) : Nat.card (X i) = N := (Quotient.out i).property
  let label (i : I) : X i ≃ Fin N := by
    have : Finite (X i) := Nat.finite_of_card_ne_zero (fun he => hN ((cardX i).symm.trans he))
    exact Finite.equivFinOfCardEq (cardX i)
  let table (i : I) (a b : Fin N) :=
    label i ((label i).symm a * (label i).symm b)
  have inj : Function.Injective table := by
    intro i j h
    let e : X i ≃* X j :=
      { toEquiv := (label i).trans (label j).symm
        map_mul' := by
          intro a b
          apply (label j).injective
          have eq := congrFun (congrFun h (label i a)) (label i b)
          change label j ((label j).symm (label i (a * b))) =
            label j ((label j).symm (label i a) * (label j).symm (label i b))
          simpa only [table, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using eq }
    have he : Quotient.mk R (Quotient.out i) = Quotient.mk R (Quotient.out j) :=
      Quotient.sound (show Nonempty (X i ≃* X j) from ⟨e⟩)
    exact (Quotient.out_eq i).symm.trans (he.trans (Quotient.out_eq j))
  have : Finite I := Finite.of_injective table inj
  obtain ⟨n, ⟨u⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨n, fun i => X (u.symm i), fun i => cardX (u.symm i), ?_⟩
  intro B _ hB
  let Y : Models N := ⟨CommGrpCat.of B, hB⟩
  let i := Quotient.mk R Y
  refine ⟨u i, ?_, ?_⟩
  · have hi : Quotient.mk R Y = Quotient.mk R (Quotient.out (u.symm (u i))) :=
      (u.symm_apply_apply i).symm.trans (Quotient.out_eq _).symm
    exact Quotient.exact hi
  · intro j hj
    have he : Quotient.mk R Y = Quotient.mk R (Quotient.out (u.symm j)) :=
      Quotient.sound hj
    exact u.symm.injective (((he.trans (Quotient.out_eq _)).symm).trans
      (u.symm_apply_apply i).symm)

private def aut (E : Type) [CommGroup E] : ℝ := Nat.card (E ≃* E)

private theorem autPos (E : Type) [CommGroup E] [Finite E] : 0 < aut E := by
  have : Nonempty (E ≃* E) := ⟨MulEquiv.refl E⟩
  unfold aut
  exact Nat.cast_pos.mpr Nat.card_pos

variable {n : ℕ} {T : Fin n → CommGrpCat.{0}}

private theorem sumIso {N : ℕ} (rep : Represents N T) (ft : ∀ i, Finite (T i))
    (X : Type) [CommGroup X] (hx : Nat.card X = N) :
    (∑ i, (Nat.card (X ≃* T i) : ℝ) / aut (T i)) = 1 := by
  obtain ⟨i, ⟨e⟩, hi⟩ := rep X hx
  rw [Finset.sum_eq_single i]
  · have : Finite (T i) := ft i
    let d : (X ≃* T i) ≃ (T i ≃* T i) :=
      { toFun := fun a => e.symm.trans a
        invFun := fun a => e.trans a
        left_inv := fun a => MulEquiv.ext fun x => congrArg a (e.symm_apply_apply x)
        right_inv := fun a => MulEquiv.ext fun x => congrArg a (e.apply_symm_apply x) }
    rw [Nat.card_congr d]
    exact div_self (autPos (T i)).ne'
  · intro j _ hj
    have he : IsEmpty (X ≃* T j) := ⟨fun a => hj (hi j ⟨a⟩)⟩
    rw [Nat.card_eq_zero.mpr (.inl he), Nat.cast_zero, zero_div]
  · simp

private theorem cardFibers {X Y : Type} [Finite X] [Fintype Y] (r : X → Y) :
    (Nat.card X : ℝ) = ∑ y, (Nat.card { x // r x = y } : ℝ) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma, Nat.cast_sum]

private theorem countDiagrams [Finite G] [Finite K] (rep : Represents (Nat.card G * Nat.card K) T)
    (ft : ∀ i, Finite (T i)) (b : Prop) (f : Onto A G)
    [Finite (f.val.ker →* K)] (fa : ∀ i, Finite (A →* T i)) :
    (Nat.card (Maps b f.val.ker K) : ℝ) =
      ∑ i, (Nat.card (Diagrams b f K (T i)) : ℝ) / aut (T i) := by
  let := Fintype.ofFinite (Maps b f.val.ker K)
  have decomp (i : Fin n) :
      (Nat.card (Diagrams b f K (T i)) : ℝ) / aut (T i) =
        ∑ h : Maps b f.val.ker K,
          (Nat.card (((A × K) ⧸ relations f h) ≃* T i) : ℝ) / aut (T i) := by
    have : Finite (T i) := ft i
    have : Finite (A →* T i) := fa i
    rw [cardFibers (restriction (b := b) (f := f) (K := K) (E := T i)), Finset.sum_div]
    exact Finset.sum_congr rfl fun h _ => by rw [fiberCard (f := f)]
  simp_rw [decomp]
  rw [Finset.sum_comm]
  have one (h : Maps b f.val.ker K) := sumIso rep ft _ (quotientCard (f := f) h)
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card]

private def weightOf (G K E : Type) [CommGroup G] [CommGroup K] [CommGroup E] : ℝ :=
  (Nat.card (Projections E G K) : ℝ) / aut E

private def freeHom (G E : Type) [CommGroup E] :
    (G → E) ≃ (Multiplicative (FreeAbelianGroup G) →* E) :=
  (Equiv.arrowCongr (Equiv.refl G) (Additive.ofMul : E ≃ Additive E)).trans
    (FreeAbelianGroup.lift.trans AddMonoidHom.toMultiplicativeLeft)

private def gen (x : G) : Multiplicative (FreeAbelianGroup G) :=
  Multiplicative.ofAdd (FreeAbelianGroup.of x)

omit [CommGroup G] in
private theorem freeApply (w : G → E) (x : G) : freeHom G E w (gen x) = w x :=
  congrArg Additive.toMul
    (FreeAbelianGroup.lift_apply_of (fun z => Additive.ofMul (w z)) x)

private theorem freeExt (u v : Multiplicative (FreeAbelianGroup G) →* E)
    (h : ∀ x, u (gen x) = v (gen x)) : u = v := by
  obtain ⟨a, rfl⟩ := (freeHom G E).surjective u
  obtain ⟨c, rfl⟩ := (freeHom G E).surjective v
  apply congrArg (freeHom G E)
  exact funext fun x => (freeApply a x).symm.trans ((h x).trans (freeApply c x))

private def presentation (G : Type) [CommGroup G] :
    Onto (Multiplicative (FreeAbelianGroup G)) G :=
  ⟨freeHom G G id, fun x => ⟨gen x, freeApply id x⟩⟩

private theorem freeFinite (G E : Type) [CommGroup E] [Finite G] [Finite E] :
    Finite (Multiplicative (FreeAbelianGroup G) →* E) :=
  Finite.of_equiv _ (freeHom G E)

private theorem freeKernel (G : Type) [CommGroup G] [Finite G] :
    Nonempty (↥(presentation G).val.ker ≃* Multiplicative (FreeAbelianGroup G)) := by
  let r : FreeAbelianGroup G →+ Additive G :=
    AddMonoidHom.toMultiplicativeLeft.symm (presentation G).val
  let S := r.ker.toIntSubmodule
  have : Module.Finite ℤ S := Module.Finite.of_fg (IsNoetherian.noetherian S)
  have hr : Module.finrank ℤ S = Module.finrank ℤ (FreeAbelianGroup G) :=
    AddSubgroup.finrank_eq_of_finiteIndex r.ker
  let e := LinearEquiv.ofFinrankEq (R := ℤ) S (FreeAbelianGroup G) hr
  exact ⟨AddEquiv.toMultiplicative e.toAddEquiv⟩

private theorem freeLiftCard (p : Projections E G K) :
    Nat.card (Lifts False (presentation G) p) =
      Nat.card (Multiplicative (FreeAbelianGroup G) →* K) := by
  let s := Function.surjInv p.1.property
  have hs : Function.RightInverse s p.1.val := Function.rightInverse_surjInv p.1.property
  let g := freeHom G E s
  have hg (a : Multiplicative (FreeAbelianGroup G)) : p.1.val (g a) = (presentation G).val a := by
    have he : p.1.val.comp g = (presentation G).val := by
      apply freeExt
      intro x
      change p.1.val (freeHom G E s (gen x)) = freeHom G G id (gen x)
      rw [freeApply, freeApply]
      exact hs x
    exact DFunLike.congr_fun he a
  let F := Multiplicative (FreeAbelianGroup G)
  let lift (h : F →* K) : Lifts False (presentation G) p :=
    ⟨⟨(inc p).comp h * g, False.elim⟩, fun a => by
      change p.1.val (inc p (h a) * g a) = _
      rw [map_mul, incKer, one_mul, hg]⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro h k he
    apply MonoidHom.ext
    intro x
    have eq : inc p (h x) * g x = inc p (k x) * g x :=
      congrArg (fun y : Lifts False (presentation G) p => y.val.val x) he
    exact incInj p (mul_right_cancel eq)
  · intro y
    let d : F →* p.1.val.ker := (y.val.val / g).codRestrict _ fun a => by
      change p.1.val (y.val.val a / g a) = 1
      rw [map_div, hg, y.property, div_self']
    refine ⟨p.2.toMonoidHom.comp d, Subtype.ext (Subtype.ext (MonoidHom.ext ?_))⟩
    intro a
    have hd : inc p (p.2 (d a)) = y.val.val a / g a :=
      congrArg Subtype.val (p.2.symm_apply_apply (d a))
    change inc p (p.2 (d a)) * g a = y.val.val a
    rw [hd, div_mul_cancel]

private theorem massOne [Finite G] [Finite K] (rep : Represents (Nat.card G * Nat.card K) T)
    (ft : ∀ i, Finite (T i)) : (∑ i, weightOf G K (T i)) = 1 := by
  let F := Multiplicative (FreeAbelianGroup G)
  let f := presentation G
  let e : (↥f.val.ker →* K) ≃ (F →* K) := (freeKernel G).some.monoidHomCongrLeftEquiv
  have : Finite (F →* K) := freeFinite G K
  have : Finite (↥f.val.ker →* K) := Finite.of_equiv _ e.symm
  have fa (i : Fin n) : Finite (F →* T i) := by
    have : Finite (T i) := ft i
    exact freeFinite G (T i)
  have h := countDiagrams rep ft False f fa
  have he : Maps False f.val.ker K ≃ (F →* K) :=
    (Equiv.subtypeUnivEquiv (p := fun g : ↥f.val.ker →* K => False → Function.Surjective g)
      (fun _ => False.elim)).trans e
  rw [Nat.card_congr he] at h
  have pos : (Nat.card (F →* K) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  apply mul_right_cancel₀ pos
  rw [one_mul, Finset.sum_mul]
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro i _
  have : Finite (T i) := ft i
  have : Finite (F →* T i) := freeFinite G (T i)
  let := Fintype.ofFinite (Projections (T i) G K)
  unfold Diagrams weightOf
  rw [Nat.card_sigma (β := fun p : Projections (T i) G K => Lifts False f p)]
  simp only [f, freeLiftCard, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_eq_nat_card, Nat.cast_mul, div_mul_eq_mul_div]
  rfl

private def composePair (u : Projections E G K × Onto A E) : Onto A G :=
  ⟨u.1.1.val.comp u.2.val, u.1.1.property.comp u.2.property⟩

private def diagramFiber (f : Onto A G) (K E : Type) [CommGroup K] [CommGroup E] :
    Diagrams True f K E ≃
      { u : Projections E G K × Onto A E // composePair u = f } where
  toFun y := ⟨(y.1, ⟨y.2.val.val, y.2.val.property trivial⟩),
    Subtype.ext (MonoidHom.ext y.2.property)⟩
  invFun u := ⟨u.val.1, ⟨⟨u.val.2.val, fun _ => u.val.2.property⟩,
    fun a => DFunLike.congr_fun (congrArg Subtype.val u.property) a⟩⟩
  left_inv := by rintro ⟨p, ⟨⟨g, hg⟩, h⟩⟩; rfl
  right_inv := by rintro ⟨⟨p, g⟩, h⟩; rfl

private theorem allDiagrams [Finite A] [Finite G] [Finite K] [Finite E]
    [Fintype (Onto A G)] :
    (∑ f : Onto A G, (Nat.card (Diagrams True f K E) : ℝ) / aut E) =
      weightOf G K E * (Nat.card (Onto A E) : ℝ) := by
  have h := cardFibers (composePair (A := A) (G := G) (K := K) (E := E))
  rw [Nat.card_prod, Nat.cast_mul] at h
  rw [← Finset.sum_div, weightOf, div_mul_eq_mul_div, h]
  exact congrArg (fun x : ℝ => x / aut E) (Finset.sum_congr rfl fun f _ =>
    congrArg Nat.cast (Nat.card_congr (diagramFiber f K E)))

private theorem countAll [Finite A] [Finite G] (j : ℕ)
    (rep : Represents (Nat.card G * Nat.card (Plane j)) T) (ft : ∀ i, Finite (T i)) :
    (∑ᶠ f : Onto A G, ∏ k ∈ Finset.range j,
      ((Nat.card (powMonoidHom (α := ↥f.val.ker) 2).ker : ℝ) - 2 ^ k)) =
      ∑ i, weightOf G (Plane j) (T i) * (Nat.card (Onto A (T i)) : ℝ) := by
  let := Fintype.ofFinite (Onto A G)
  have each (f : Onto A G) :
      (∏ k ∈ Finset.range j,
        ((Nat.card (powMonoidHom (α := ↥f.val.ker) 2).ker : ℝ) - 2 ^ k)) =
      ∑ i, (Nat.card (Diagrams True f (Plane j) (T i)) : ℝ) / aut (T i) := by
    let e : Onto f.val.ker (Plane j) ≃ Maps True f.val.ker (Plane j) :=
      Equiv.subtypeEquivRight fun _ => ⟨fun h _ => h, fun h => h trivial⟩
    rw [framesCount, Nat.card_congr e]
    refine countDiagrams rep ft True f ?_
    intro i
    have : Finite (T i) := ft i
    infer_instance
  rw [finsum_eq_sum_of_fintype]
  simp_rw [each]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have : Finite (T i) := ft i
  exact allDiagrams

end

theorem OMA.solution : OMA.R_arxiv_2608_00387_R2.H2 := by
  intro G _ _ hG j
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  have hn : Nat.card G * Nat.card (Plane j) = 2 ^ (k + j) := by
    rw [hk, planeCard, pow_add]
  have hpos : Nat.card G * Nat.card (Plane j) ≠ 0 := by
    rw [hn]
    exact pow_ne_zero _ (by decide)
  obtain ⟨n, T, ht, rep⟩ := representatives _ hpos
  have ft (i : Fin n) : Finite (T i) :=
    Nat.finite_of_card_ne_zero (fun he => hpos ((ht i).symm.trans he))
  refine ⟨n, T, fun i => weightOf G (Plane j) (T i), fun i =>
    ⟨ft i, IsPGroup.of_card ((ht i).trans hn)⟩, fun _ => rfl,
    massOne rep ft, ?_⟩
  intro A _ _ _
  exact countAll j rep ft
