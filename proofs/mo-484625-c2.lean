import OMAStatements.S_mo_484625_c2

open CategoryTheory MonoidalCategory OMA.S_mo_484625_c2

namespace GraphTensor

variable {n : ℕ} {e : Fin n → Fin n → ℕ} {A : Type} [AddCommGroup A] {P : AddSubgroup A}

private def deg (X : GrRep e P) : A ⧸ P := X.div

private def maps (X Y : GrRep e P) : AddSubgroup (Fin n → ℤ) where
  carrier := {f | (deg X ≠ deg Y → f = 0) ∧
    ∀ a : Arrow e, X.maps a * f a.2.1 = f a.1 * Y.maps a}
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun h => by rw [hf.1 h, hg.1 h, add_zero],
      fun a => by simp only [Pi.add_apply, mul_add, add_mul, hf.2 a, hg.2 a]⟩
  neg_mem' := by
    intro f hf
    exact ⟨fun h => by rw [hf.1 h, neg_zero],
      fun a => by simp only [Pi.neg_apply, mul_neg, neg_mul, hf.2 a]⟩

private instance : Category (GrRep e P) where
  Hom X Y := ↥(maps X Y)
  id X := ⟨1, fun h => (h rfl).elim, by simp⟩
  comp {X Y Z} f g := ⟨f.val * g.val, by
    intro h
    by_cases k : deg X = deg Y
    · rw [g.property.1 (fun l => h (k.trans l)), mul_zero]
    · rw [f.property.1 k, zero_mul], by
    intro a
    simp only [Pi.mul_apply]
    rw [← mul_assoc, f.property.2 a, mul_assoc, g.property.2 a, mul_assoc]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

private instance : Preadditive (GrRep e P) where
  homGroup X Y := (maps X Y).toAddCommGroup
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

private def iso {X Y : GrRep e P} (h : deg X = deg Y) (k : X.maps = Y.maps) : X ≅ Y where
  hom := ⟨1, fun hn => (hn h).elim, by simp [k]⟩
  inv := ⟨1, fun hn => (hn h.symm).elim, by simp [k]⟩
  hom_inv_id := Subtype.ext (one_mul _)
  inv_hom_id := Subtype.ext (one_mul _)

private lemma deg_add (X Y : GrRep e P) : deg (product X Y) = deg X + deg Y := rfl

private def leftMap (X : GrRep e P) {Y Z : GrRep e P} (f : Y ⟶ Z) :
    product X Y ⟶ product X Z :=
  ⟨f.val, fun h => f.property.1 (fun k => h (by rw [deg_add, deg_add, k])), by
    intro a
    simp only [product, Pi.mul_apply, Nat.cast_mul]
    rw [mul_assoc, f.property.2 a, mul_left_comm]⟩

private def rightMap {X Y : GrRep e P} (f : X ⟶ Y) (Z : GrRep e P) :
    product X Z ⟶ product Y Z :=
  ⟨f.val, fun h => f.property.1 (fun k => h (by rw [deg_add, deg_add, k])), by
    intro a
    simp only [product, Pi.mul_apply, Nat.cast_mul]
    rw [mul_right_comm, f.property.2 a, mul_assoc]⟩

private instance : MonoidalCategory (GrRep e P) where
  tensorObj := product
  whiskerLeft := leftMap
  whiskerRight := rightMap
  tensorUnit := line e P 0
  associator X Y Z := iso (by simp [deg_add, add_assoc]) (by simp [product, mul_assoc])
  leftUnitor X := iso (by simp [deg, product, line]) (by simp [product, line])
  rightUnitor X := iso (by simp [deg, product, line]) (by simp [product, line])
  tensorHom_def := by intros; rfl
  id_tensorHom_id := by intros; exact Subtype.ext (one_mul _)
  tensorHom_comp_tensorHom f g h i := Subtype.ext (mul_mul_mul_comm f.1 h.1 g.1 i.1).symm
  whiskerLeft_id := by intros; rfl
  id_whiskerRight := by intros; rfl
  associator_naturality := by
    intro X Y Z U V W f g h
    apply Subtype.ext
    change (f.val * g.val * h.val) * 1 = 1 * (f.val * (g.val * h.val))
    rw [mul_one, one_mul, mul_assoc]
  leftUnitor_naturality := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  rightUnitor_naturality := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  pentagon := by intros; rfl
  triangle := by intros; rfl

private instance : MonoidalPreadditive (GrRep e P) where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

private instance : SymmetricCategory (GrRep e P) where
  braiding X Y := iso (by change deg (product X Y) = deg (product Y X); simp [deg_add, add_comm])
    (by change (product X Y).maps = (product Y X).maps; simp [product, mul_comm])
  braiding_naturality_right := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  braiding_naturality_left := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  hexagon_forward := by intros; rfl
  hexagon_reverse := by intros; rfl
  symmetry := by intros; rfl

private lemma units {X Y : GrRep e P} (i : X ≅ Y) (v : Fin n) : IsUnit (i.hom.val v) := by
  have h := congrArg Subtype.val i.hom_inv_id
  change i.hom.val * i.inv.val = 1 at h
  exact isUnit_of_mul_isUnit_left (show IsUnit (i.hom.val v * i.inv.val v) from
    (show i.hom.val v * i.inv.val v = 1 from congrFun h v).symm ▸ isUnit_one)

private lemma inv_iff (X : GrRep e P) : invertible X ↔ X.maps = 1 := by
  constructor
  · rintro ⟨Y, ⟨i⟩⟩
    funext a
    have h := i.hom.property.2 a
    change ((↑(X.maps a * Y.maps a) : ℤ) * i.hom.val a.2.1) = i.hom.val a.1 * ↑(1 : ℕ) at h
    rw [Nat.cast_one, mul_one] at h
    have u : IsUnit (↑(X.maps a * Y.maps a) : ℤ) :=
      isUnit_of_mul_isUnit_left (h.symm ▸ units i a.1 : IsUnit ((↑(X.maps a * Y.maps a) : ℤ) * i.hom.val a.2.1))
    change X.maps a = 1
    apply Nat.eq_one_of_mul_eq_one_right (n := Y.maps a)
    rcases Int.isUnit_iff.mp u with hu | hu <;> omega
  · intro h
    refine ⟨line e P (-X.div), ⟨iso ?_ ?_⟩⟩
    · change deg (product X (line e P (-X.div))) = deg (line e P 0)
      simp [deg, product, line]
    · change X.maps * 1 = 1
      rw [h, one_mul]

private lemma realize (e : Fin n → Fin n → ℕ) (P : AddSubgroup A)
    (empty : IsEmpty (Fin n) → Subsingleton A) : realizes e A P := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun X Y => (maps X Y).subtype, fun _ _ => Subtype.val_injective, ?_,
    fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    rfl, fun _ _ => rfl, inv_iff, ?_, ?_⟩
  · intro X Y f
    have k : deg X = deg Y ↔ X.div - Y.div ∈ P := QuotientAddGroup.eq_iff_sub_mem
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨fun h => g.property.1 (mt k.mp h), g.property.2⟩
    · intro h
      exact ⟨⟨f, fun l => h.1 (mt k.mpr l), h.2⟩, rfl⟩
  · intro a b
    have k : deg (line e P a) = deg (line e P b) ↔ a - b ∈ P :=
      QuotientAddGroup.eq_iff_sub_mem
    constructor
    · rintro ⟨i⟩
      rcases isEmpty_or_nonempty (Fin n) with h | hv
      · have := empty h
        rw [Subsingleton.elim a b, sub_self]
        exact P.zero_mem
      obtain ⟨v⟩ := hv
      apply k.mp
      by_contra hn
      exact (units i v).ne_zero (congrFun (i.hom.property.1 hn) v)
    · exact fun h => ⟨iso (k.mpr h) rfl⟩
  · rintro ⟨a⟩
    let X : GrRep e P := ⟨0, 0⟩
    refine ⟨X, ?_, fun h => ?_⟩
    · intro h
      have k : (1 : ℤ) = 0 := congrFun (congrArg Subtype.val h) a.1
      contradiction
    · have k : (0 : ℕ) = 1 := congrFun ((inv_iff X).mp h) a
      contradiction

private lemma signed (x : Arrow e → ℤ) : (∃ y, trivialRep (x * y)) ↔
    (∀ a, IsUnit (x a)) ∧ x * x = 1 := by
  constructor
  · rintro ⟨y, u, hu, h⟩
    have k (a : Arrow e) : IsUnit (x a) := by
      have l : IsUnit ((x a * y a) * u a.2.1) := by
        change IsUnit ((x * y) a * u a.2.1)
        rw [h a]
        exact hu _
      exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left l)
    refine ⟨k, ?_⟩
    funext a
    rcases Int.isUnit_iff.mp (k a) with l | l <;> simp [l]
  · rintro ⟨_, h⟩
    exact ⟨x, 1, fun _ => isUnit_one, by rw [h]; simp⟩

private lemma expansion (s : ∀ i j, e i j = e j i) (f : Fin n → ℤ) :
    laplace e f = ∑ v, f v • fire e v := by
  funext i
  simp only [laplace, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id, fire,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i), ← Finset.sum_mul, mul_comm (f i)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [s j i, mul_comm]

private lemma image_eq (s : ∀ i j, e i j = e j i) (d : Fin n → ℤ) :
    d ∈ principal e ↔ ∃ f, laplace e f = d := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      refine ⟨fun i => if i = v then 1 else 0, ?_⟩
      rw [expansion s]
      simp [ite_smul]
    | zero => exact ⟨0, by simp [expansion s]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f + g, by simp [expansion s, add_smul, Finset.sum_add_distrib]⟩
    | neg x _ hx =>
      obtain ⟨f, rfl⟩ := hx
      exact ⟨-f, by simp [expansion s, neg_smul, Finset.sum_neg_distrib]⟩
  · rintro ⟨f, rfl⟩
    rw [expansion s]
    exact (principal e).sum_mem fun v _ => (principal e).zsmul_mem
      (AddSubgroup.subset_closure (Set.mem_range_self v)) _

private lemma total (e : Fin n → Fin n → ℕ) : principal e ≤ degreeZero n := by
  rw [principal, AddSubgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  change ∑ i, fire e v i = 0
  simp [fire, Finset.sum_sub_distrib]

end GraphTensor

open GraphTensor in
theorem OMA.solution : type_of% @OMA.S_mo_484625_c2.main := by
  intro n e s
  exact ⟨image_eq s, total e, realize e _ (fun _ => inferInstance),
    realize e _ (fun _ => inferInstance), signed⟩
