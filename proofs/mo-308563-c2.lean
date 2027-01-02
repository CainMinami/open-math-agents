import OMAStatements.S_mo_308563_c2

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace OMA.S_mo_308563_c2
section
variable {C : Type 1} [Category.{0} C] (F : Post C) (T : Diag C)

def pullId {A : Bi C} (a : Cell F T A) : pull F T (𝟙 A) a ≅ a :=
  (F.mapId ⟨A⟩ ▷ᵢ a) ≪≫ λ_ a

def pullComp {H K A : Bi C} (f : H ⟶ K) (g : K ⟶ A) (a : Cell F T A) :
    pull F T (f ≫ g) a ≅ pull F T f (pull F T g a) :=
  (F.mapComp (show LocallyDiscrete.mk H ⟶ LocallyDiscrete.mk K from ⟨f⟩)
    (show LocallyDiscrete.mk K ⟶ LocallyDiscrete.mk A from ⟨g⟩) ▷ᵢ a) ≪≫ α_ _ _ _

def pullIso {H K : Bi C} (f : H ⟶ K) {x y : Cell F T K} (v : x ≅ y) :
    pull F T f x ≅ pull F T f y :=
  F.map (show LocallyDiscrete.mk H ⟶ LocallyDiscrete.mk K from ⟨f⟩) ◁ᵢ v

theorem criterionProof (R : Bi C → Prop) : Criterion F T R := by
  constructor
  · rintro ⟨K, hK, e, he, ff⟩
    refine ⟨?_, ⟨K, e, he⟩, ?_⟩
    · intro H x y
      obtain ⟨f, ⟨u⟩⟩ := he H x
      obtain ⟨g, ⟨v⟩⟩ := he H y
      have un : Subsingleton (x ⟶ y) := by
        constructor
        intro m n
        have eq := (ff H f g).1.elim (u.hom ≫ m ≫ v.inv) (u.hom ≫ n ≫ v.inv)
        simpa using congrArg (fun z => u.inv ≫ z ≫ v.hom) eq
      refine ⟨un, ?_⟩
      intro m
      have eq := (ff H f g).2 (u.hom ≫ m ≫ v.inv)
      subst g
      rw [un.elim m (u.inv ≫ v.hom)]
      infer_instance
    · intro A a ha
      obtain ⟨p, ⟨v⟩⟩ := he A a
      obtain ⟨s, ⟨u⟩⟩ := ha K e
      refine ⟨K, hK, p, s, ?_, ?_, ?_⟩
      · apply (ff K _ _).2
        exact (pullComp F T s p e ≪≫ pullIso F T s v ≪≫ u ≪≫ (pullId F T e).symm).hom
      · exact ⟨pullComp F T p s a ≪≫ pullIso F T p u ≪≫ v⟩
      · rintro H f g ⟨w⟩
        apply (ff H _ _).2
        exact (pullComp F T f p e ≪≫ pullIso F T f v ≪≫ w ≪≫
          (pullIso F T g v).symm ≪≫ (pullComp F T g p e).symm).hom
  · rintro ⟨rigid, ⟨A, a, ha⟩, split⟩
    obtain ⟨K, hK, p, s, sp, ⟨v⟩, sep⟩ := split A a ha
    refine ⟨K, hK, pull F T s a, ?_, ?_⟩
    · intro H x
      obtain ⟨f, ⟨w⟩⟩ := ha H x
      refine ⟨f ≫ p, ⟨?_⟩⟩
      exact (pullComp F T (f ≫ p) s a).symm ≪≫
        eqToIso (congrArg (fun t => pull F T t a) (Category.assoc f p s)) ≪≫
        pullComp F T f (p ≫ s) a ≪≫ pullIso F T f v ≪≫ w
    · intro H f g
      refine ⟨(rigid H _ _).1, ?_⟩
      intro m
      have := (rigid H _ _).2 m
      have eq := sep H (f ≫ s) (g ≫ s)
        ⟨pullComp F T f s a ≪≫ asIso m ≪≫ (pullComp F T g s a).symm⟩
      simpa only [Category.assoc, sp, Category.comp_id] using eq
end

def origin : D := (op (GrpCat.of PUnit), GrpCat.of PUnit)

def start (X : D) : origin ⟶ X :=
  CategoryTheory.Prod.mkHom (1 : X.1.unop ⟶ origin.1.unop).op (1 : origin.2 ⟶ X.2)

theorem start_comp {X Y : D} (f : X ⟶ Y) : start X ≫ f = start Y := by
  apply CategoryTheory.Prod.hom_ext
  · apply Quiver.Hom.unop_inj
    apply GrpCat.ext
    intro x
    exact Subsingleton.elim (α := PUnit) _ _
  · apply GrpCat.ext
    intro x
    change f.2.hom 1 = 1
    exact map_one _

variable {H : Bi G}

def gauge (a : Comparison H) (X : D) : X.2 := a.twist (start X)

theorem gauge_mul (a : Comparison H) {X Y : D} (f : X ⟶ Y) :
    a.twist f * f.2.hom (gauge a X) = gauge a Y := by
  unfold gauge
  rw [← a.cocycle, start_comp]

theorem base_one (a : Comparison H) (X : D) (x : X.1.unop) : a.base X x = 1 := by
  have eq := a.onBase (start X) x
  change gauge a X * 1 = a.base X x * gauge a X at eq
  exact mul_right_cancel (b := gauge a X) (by rw [← eq, mul_one, one_mul])

theorem rigidGroup (a b : Comparison H) : Subsingleton (Modification a b) := by
  have fixed (m : Modification a b) (X : D) : m.val X * gauge a X = gauge b X := by
    have eq := m.square (start X)
    change m.val X * gauge a X = gauge b X * 1 at eq
    exact eq.trans (mul_one _)
  constructor
  intro m n
  have eq : m.val = n.val := funext fun X =>
    mul_right_cancel ((fixed m X).trans (fixed n X).symm)
  cases m
  cases n
  congr

theorem invert_square {Y : G} {u v x y : Y} (h : u * x = y * v) :
    u⁻¹ * y = x * v⁻¹ := by
  calc
    _ = u⁻¹ * (y * v) * v⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [← h, inv_mul_cancel_left]

def inverseMod {a b : Comparison H} (m : Modification a b) : Modification b a where
  val X := (m.val X)⁻¹
  onBase X x := invert_square (m.onBase X x)
  onAction X h := invert_square (m.onAction X h)
  square f := by rw [map_inv]; exact invert_square (m.square f)

/- Conjugate the action using the component of the unique normalizing modification. -/
def normal (a : Comparison H) (X : D) : H.obj X →* X.2 where
  toFun h := (gauge a X)⁻¹ * (a.action X h * gauge a X)
  map_one' := by simp
  map_mul' := by intros; simp [mul_assoc]

theorem normal_eq (a : Comparison H) (X : D) (h : H.obj X) :
    gauge a X * normal a X h = a.action X h * gauge a X :=
  mul_inv_cancel_left _ _

def factor (a : Comparison H) : H ⟶ second where
  app X := GrpCat.ofHom (normal a X)
  naturality X Y f := by
    apply GrpCat.ext
    intro h
    change normal a Y ((H.map f).hom h) = f.2.hom (normal a X h)
    apply mul_left_cancel (a := gauge a Y)
    rw [normal_eq, ← gauge_mul a f, ← mul_assoc, ← a.onAction f h]
    simp only [mul_assoc, ← map_mul, normal_eq]

def witness (a : Comparison H) : Modification (canonical (factor a)) a where
  val := gauge a
  onBase X x := by rw [base_one a X x]; change gauge a X * 1 = 1 * gauge a X; simp
  onAction X h := normal_eq a X h
  square f := by
    change gauge a _ * 1 = _
    rw [mul_one, gauge_mul]

def identityMod (a : Comparison H) : Modification a a where
  val _ := 1
  onBase := by intros; simp
  onAction := by intros; simp
  square := by intros; simp

theorem factor_unique (a : Comparison H) (f : H ⟶ second)
    (m : Modification (canonical f) a) : f = factor a := by
  apply NatTrans.ext
  funext X
  apply GrpCat.ext
  intro h
  have eq := m.square (start X)
  change m.val X * 1 = gauge a X * 1 at eq
  have hm := m.onAction X h
  rw [mul_right_cancel eq] at hm
  exact mul_left_cancel (hm.trans (normal_eq a X h).symm)

theorem strict_eq (a : Comparison H) (ha : Strict a) : canonical (factor a) = a := by
  have hb : (canonical (factor a)).base = a.base := by
    funext X
    apply MonoidHom.ext
    intro x
    exact (base_one a X x).symm
  have ht : @Comparison.twist H (canonical (factor a)) = @Comparison.twist H a := by
    funext X Y f
    exact (ha f).symm
  have hc : (canonical (factor a)).action = a.action := by
    funext X
    apply MonoidHom.ext
    intro h
    have eq := normal_eq a X h
    unfold gauge at eq
    rw [ha, one_mul, mul_one] at eq
    exact eq
  generalize canonical (factor a) = b at *
  cases a
  cases b
  congr

theorem secondLift : GroupLift second (canonical (𝟙 second)) := by
  intro H a
  exact ⟨factor a, ⟨witness a⟩, fun f m => factor_unique a f m.some⟩

theorem factor_restrict {K : Bi G} (a : Comparison K) (f : H ⟶ K) :
    factor (restrict a f) = f ≫ factor a := by
  apply NatTrans.ext
  funext X
  apply GrpCat.ext
  intro h
  rfl

theorem uniqueLift {K : Bi G} (a : Comparison K) (ha : GroupLift K a) :
    Nonempty (K ≅ second) := by
  obtain ⟨s, ⟨m⟩, _⟩ := ha second (canonical (𝟙 second))
  have hs : s ≫ factor a = 𝟙 second :=
    (factor_restrict a s).symm.trans
      (factor_unique (restrict a s) (𝟙 second) (inverseMod m)).symm
  have hmod (g : K ⟶ K) (hg : g ≫ factor a = factor a) :
      Nonempty (Modification (restrict a g) (canonical (factor a))) := by
    have w := inverseMod (witness (restrict a g))
    rw [factor_restrict, hg] at w
    exact ⟨w⟩
  have left := (ha K (canonical (factor a))).unique
    (hmod (factor a ≫ s) (by rw [Category.assoc, hs, Category.comp_id]))
    (hmod (𝟙 K) (Category.id_comp _))
  exact ⟨⟨factor a, s, left, hs⟩⟩

/- A change of coordinates gives a non-strict comparison isomorphic to
a strict one. Thus equivalence cannot be replaced by literal isomorphism
of categories when pseudonatural transformations are retained. -/
def twisted (r : ∀ X : D, X.2) : Comparison second where
  base _ := 1
  action _ := 1
  central := by intros; simp
  twist {X Y} f := r Y * (f.2.hom (r X))⁻¹
  onBase := by intros; simp
  onAction := by intros; simp
  unit := by intro X; change r X * (r X)⁻¹ = 1; exact mul_inv_cancel _
  cocycle := by
    intro X Y Z f g
    change r Z * (g.2.hom (f.2.hom (r X)))⁻¹ = _
    simp [mul_assoc]

theorem distinct : ∃ (H : Bi G) (a b : Comparison H), a ≠ b ∧
    Nonempty (Modification a b) := by
  classical
  let Z : D := (origin.1, GrpCat.of (Multiplicative ℤ))
  let z : Z.2 := Multiplicative.ofAdd (1 : ℤ)
  let r : ∀ X : D, X.2 := Function.update (fun X : D => (1 : X.2)) Z z
  let a := twisted r
  refine ⟨second, canonical (factor a), a, ?_, ⟨witness a⟩⟩
  intro h
  have heq := congrArg (fun b : Comparison second => b.twist (start Z)) h
  change (1 : Z.2) = r Z * (1 : Z.2)⁻¹ at heq
  have hr : r Z = z := Function.update_self _ _ _
  rw [hr, inv_one, mul_one] at heq
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd heq.symm)

theorem notClosed (K : Bi G) (e : K ≅ second) : ¬ Nonempty (Closed K) := by
  rintro ⟨c⟩
  let O : G := GrpCat.of PUnit
  let Y : G := GrpCat.of (Multiplicative ℤ)
  have small : Subsingleton (O ⟶ Y) := by
    constructor
    intro f g
    apply GrpCat.ext
    intro x
    have hx : x = (1 : O) := Subsingleton.elim (α := PUnit) _ _
    rw [hx]
    exact (map_one f.hom).trans (map_one g.hom).symm
  let b (X : G) : (X ⟶ Y) ≃ (c.I ⟶ Y) :=
    (Equiv.ofBijective _ (c.cc5 X Y)).trans
      (Iso.homCongr (Iso.refl c.I) (e.app (op X, Y)))
  have heq := (b Y).injective ((b O).symm.injective
    (small.elim ((b O).symm (b Y (𝟙 Y))) ((b O).symm (b Y 1))))
  have h := DFunLike.congr_fun (congrArg GrpCat.Hom.hom heq) (Multiplicative.ofAdd (1 : ℤ))
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h)

end OMA.S_mo_308563_c2

open OMA.S_mo_308563_c2

theorem OMA.solution : type_of% @OMA.S_mo_308563_c2.main := by
  refine ⟨fun _ _ F T => ⟨criterionProof F T _, criterionProof F T _⟩,
    fun _ => rigidGroup, ?_, secondLift, ?_, ?_, distinct⟩
  · intro H a b m
    exact ⟨inverseMod m, fun X => ⟨inv_mul_cancel _, mul_inv_cancel _⟩⟩
  · intro K a ha
    obtain ⟨e⟩ := uniqueLift a ha
    exact ⟨⟨e⟩, notClosed K e⟩
  · intro H a ha
    refine ⟨factor a, strict_eq a ha, ?_⟩
    intro f hf
    apply factor_unique a f
    rw [hf]
    exact identityMod a
