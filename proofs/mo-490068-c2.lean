import OMAStatements.S_mo_490068_c2
open CategoryTheory OMA.S_mo_490068_c2
namespace DegreeConstruction
variable {C D : Type} [Category.{0} C] [Category.{0} D] {F : C ⥤ D} {G : D ⥤ C}

theorem graphs (A : F ⊣ G) : CategoricalDegrees A := by
  refine ⟨(𝟭 C).prod' F, G.prod' (𝟭 D), A.unit.prod' (𝟙 F),
    NatTrans.prod' (𝟙 G) A.counit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f
    rw [isIso_prod_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, F.map_isIso f⟩⟩
  · intro X Y f
    rw [isIso_prod_iff]
    exact ⟨fun h => h.2, fun h => ⟨G.map_isIso f, h⟩⟩
  · intro X
    apply Prod.hom_ext
    · exact (Category.comp_id _).symm
    · exact (A.left_triangle_components X).symm
  · intro Y
    apply Prod.hom_ext
    · exact (A.right_triangle_components Y).symm
    · exact (Category.id_comp _).symm
  · intro X
    rw [isIso_prod_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, inferInstanceAs (IsIso (𝟙 (F.obj X)))⟩⟩
  · intro Y
    rw [isIso_prod_iff]
    exact ⟨fun h => h.2, fun h => ⟨inferInstanceAs (IsIso (𝟙 (G.obj Y))), h⟩⟩

theorem necessary (I : Degree C) : NoProperRetracts C := by
  intro X Y f g h
  have e : I.val f * I.val g = 1 := by
    rw [← I.comp, h]
    exact (I.one _).2 inferInstance
  exact ⟨(I.one f).1 (le_antisymm ((ENat.self_le_mul_right _ (ne_of_gt
    (lt_of_lt_of_le zero_lt_one (I.pos g)))).trans e.le) (I.pos f)),
    (I.one g).1 (le_antisymm ((ENat.self_le_mul_left _ (ne_of_gt
    (lt_of_lt_of_le zero_lt_one (I.pos f)))).trans e.le) (I.pos g))⟩

theorem factors (h : NoProperRetracts C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso (f ≫ g)] : IsIso f ∧ IsIso g := by
  have hf := (h f (g ≫ inv (f ≫ g)) (by rw [← Category.assoc, IsIso.hom_inv_id])).1
  have hg := (h (inv (f ≫ g) ≫ f) g (by rw [Category.assoc, IsIso.inv_hom_id])).2
  exact ⟨hf, hg⟩

noncomputable def binary (h : NoProperRetracts C) : Degree C := by
  classical
  exact {
    val := fun f => if IsIso f then 1 else ⊤
    pos := by intros; split <;> simp
    one := by intros; split <;> simp_all
    comp := by
      intro X Y Z f g
      have e : IsIso (f ≫ g) ↔ IsIso f ∧ IsIso g :=
        ⟨fun _ => factors h f g, fun ⟨_, _⟩ => by infer_instance⟩
      by_cases hf : IsIso f <;> by_cases hg : IsIso g <;> simp [e, hf, hg] }

theorem bound (h : NoProperRetracts C) (k : NoProperRetracts D) (L : C ⥤ D)
    {X Y} (f : X ⟶ Y) : (binary k).val (L.map f) ≤ (binary h).val f := by
  by_cases hf : IsIso f
  · rw [((binary h).one f).2 hf, ((binary k).one _).2 (L.map_isIso f)]
  · simp [binary, hf]

theorem square (I : Degree C) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z)
    (u : W ⟶ Y) (v : X ⟶ Z) (hu : IsIso u) (hv : IsIso v)
    (e : f ≫ v = u ≫ g) : I.val f = I.val g := by
  have t := congrArg (fun m : W ⟶ Z => I.val m) e
  simpa only [I.comp, (I.one u).2 hu, (I.one v).2 hv, one_mul, mul_one] using t

theorem classify (A : F ⊣ G) : Classification A := by
  constructor
  · constructor
    · rintro ⟨I, J, _⟩
      exact ⟨necessary I, necessary J⟩
    · rintro ⟨h, k⟩
      exact ⟨binary h, binary k, fun _ _ => bound h k F, fun _ _ => bound k h G⟩
  intro I J H
  have c := fun X => (necessary J _ _ (A.left_triangle_components X)).2
  have u := fun Y => (necessary I _ _ (A.right_triangle_components Y)).1
  refine ⟨c, u, ?_, ?_⟩
  · intro X Y f
    exact le_antisymm ((square J _ (F.map f) _ _ (c X) (c Y)
      (A.counit.naturality (F.map f))).ge.trans (H.1 _)) (H.2 _)
  · intro X Y g
    exact le_antisymm ((square I (G.map g) _ _ _ (u X) (u Y)
      (A.unit.naturality (G.map g))).le.trans (H.2 _)) (H.1 _)

/- Two levels with an additive natural-number label on every arrow.
Both adjoints retain the label and reset the level. -/
structure Level where
  n : ℕ
  small : n ≤ 1

theorem Level.ext {X Y : Level} (h : X.n = Y.n) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

structure Arrow (X Y : Level) where
  label : ℕ
  up : X.n ≤ Y.n

theorem Arrow.ext {X Y : Level} {f g : Arrow X Y} (h : f.label = g.label) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category.{0} Level where
  Hom := Arrow
  id _ := ⟨0, le_rfl⟩
  comp f g := ⟨f.label + g.label, f.up.trans g.up⟩
  id_comp := by intros; apply Arrow.ext; exact Nat.zero_add _
  comp_id := by intros; apply Arrow.ext; exact Nat.add_zero _
  assoc := by intros; apply Arrow.ext; exact Nat.add_assoc _ _ _

def reset (P : Level) : Level ⥤ Level where
  obj _ := P
  map f := ⟨f.label, le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def low : Level := ⟨0, by decide⟩
def high : Level := ⟨1, le_rfl⟩

def adj : reset low ⊣ reset high where
  unit := {
    app := fun X => ⟨0, X.small⟩
    naturality := by
      intro X Y f
      apply Arrow.ext
      exact (Nat.zero_add f.label).symm }
  counit := {
    app := fun X => ⟨0, Nat.zero_le X.n⟩
    naturality := by
      intro X Y f
      apply Arrow.ext
      exact (Nat.zero_add f.label).symm }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

def weight {X Y : Level} (f : X ⟶ Y) : ℕ := f.label + (Y.n - X.n)

noncomputable def finite : Degree Level where
  val f := ↑(2 ^ weight f : ℕ)
  pos := by
    intro X Y f
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ weight f from Nat.one_le_pow _ _ (by decide))
  comp := by
    intro X Y Z f g
    have e : weight (f ≫ g) = weight f + weight g := by
      change f.label + g.label + (Z.n - X.n) = _
      unfold weight
      have := f.up
      have := g.up
      omega
    rw [e, pow_add, Nat.cast_mul]
  one := by
    intro X Y f
    constructor
    · intro h
      have e : (2 : ℕ) ^ weight f = 1 := by exact_mod_cast h
      have z : weight f = 0 := by
        by_contra hn
        exact (one_lt_pow₀ (show (1 : ℕ) < 2 by decide) hn).ne' e
      unfold weight at z
      have t := f.up
      have xy : X = Y := Level.ext (by omega)
      subst Y
      have hz : f.label = 0 := by omega
      have hf : f = 𝟙 X := Arrow.ext hz
      rw [hf]
      infer_instance
    · rintro ⟨g, h, _⟩
      have hz : f.label + g.label = 0 := congrArg Arrow.label h
      have t := g.up
      have e : weight f = 0 := by unfold weight; omega
      simp [e]

theorem decreases (P : Level) {X Y : Level} (f : X ⟶ Y) :
    finite.val ((reset P).map f) ≤ finite.val f := by
  change (↑(2 ^ weight ((reset P).map f) : ℕ) : ℕ∞) ≤ ↑(2 ^ weight f : ℕ)
  apply Nat.cast_le.mpr
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  change f.label + (P.n - P.n) ≤ f.label + (Y.n - X.n)
  omega

theorem exampleExists : FiniteExample := by
  refine ⟨Level, inferInstance, reset low, reset high, adj, finite,
    ⟨fun _ _ => decreases low, fun _ _ => decreases high⟩, ?_, ?_, ?_⟩
  · intro X Y f
    exact ENat.natCast_lt_top _
  · refine ⟨low, ⟨1, le_rfl⟩, ?_⟩
    change (1 : ℕ∞) < ↑(2 : ℕ)
    norm_num
  · refine ⟨low, high, ⟨0, by decide⟩, ?_, ?_⟩ <;>
      change (↑(1 : ℕ) : ℕ∞) < ↑(2 : ℕ) <;> norm_num
end DegreeConstruction

theorem OMA.solution : type_of% @OMA.S_mo_490068_c2.main := by
  refine ⟨?_, DegreeConstruction.exampleExists⟩
  intro C D _ _ F G A
  exact ⟨DegreeConstruction.graphs A, DegreeConstruction.classify A⟩
