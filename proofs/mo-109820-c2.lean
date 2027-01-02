import OMAStatements.S_mo_109820_c2

open CategoryTheory

namespace OMA.S_mo_109820_c2

variable {s : ℕ}

/- 在交换群中，把负号位置的两项互换，便将带符号的等式化为等长的普通乘积等式。 -/
def swapNeg {α : Type} (ε : Fin s → Bool) (x y : Fin s → α) : Fin s → α :=
  fun i => if ε i then x i else y i

lemma word_eq_iff {G : Type} [CommGroup G] (ε : Fin s → Bool) (x y : Fin s → G) :
    word ε x = word ε y ↔ (∏ i, swapNeg ε x y i) = ∏ i, swapNeg ε y x i := by
  have e : word ε x / word ε y = (∏ i, swapNeg ε x y i) / ∏ i, swapNeg ε y x i := by
    rw [word, word, Fin.prod_ofFn, Fin.prod_ofFn,
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    cases hi : ε i <;> simp [swapNeg, hi, div_eq_mul_inv, mul_comm]
  exact div_eq_one.symm.trans ((congrArg (· = 1) e).to_iff.trans div_eq_one)

lemma classical_iff (s : ℕ) (G H : CommGrpCat.{0}) (X : Set G) (f : X → H) :
    Preserves (commObject s G X) f ↔ TaoVu s X f := by
  constructor
  · intro hf x y h
    have e : word (fun _ : Fin s => true) (fun i => (x i).val) =
        word (fun _ => true) (fun i => (y i).val) := by
      simpa [word, Fin.prod_ofFn] using h
    have q := hf _ x y e
    simp only [word, if_true, Fin.prod_ofFn] at q
    exact q
  · intro hf
    change ∀ (ε : Fin s → Bool) (x y : Fin s → X),
      word ε (fun i => (x i).val) = word ε (fun i => (y i).val) →
      word ε (f ∘ x) = word ε (f ∘ y)
    intro ε x y h
    rw [word_eq_iff] at h ⊢
    have e := hf (swapNeg ε x y) (swapNeg ε y x) (by
      simpa only [swapNeg, apply_ite Subtype.val] using h)
    simpa only [swapNeg, Function.comp_def, apply_ite f] using e

section Groups

variable {G H : Type} [Group G] [Group H]

lemma map_word (φ : G →* H) (ε : Fin s → Bool) (x : Fin s → G) :
    φ (word ε x) = word ε (φ ∘ x) := by
  simp only [word, map_list_prod, List.map_ofFn, Function.comp_def, apply_ite φ, map_inv]

lemma postcompose {A : Fr s} {f : A.points → G} (hf : Preserves A f) (φ : G →* H) :
    Preserves A (φ ∘ f) := by
  intro ε x y h
  have e := congrArg φ (hf ε x y h)
  rw [map_word, map_word] at e
  exact e

/-- 回到原群的同态在生成元上恢复原来的点，故可以反射关系。 -/
lemma realizes_of_retraction (A : Fr s) (j : A.points → H)
    (hj : Preserves A j) (hgen : Subgroup.closure (Set.range j) = ⊤)
    (p : H →* A.ambient) (hp : ∀ a, p (j a) = a.val) : Realizes A j := by
  refine ⟨?_, hgen, fun ε x y => ⟨?_, hj ε x y⟩⟩
  · intro x y h
    exact Subtype.ext ((hp x).symm.trans ((congrArg p h).trans (hp y)))
  · intro h
    have e := congrArg p h
    rw [map_word, map_word] at e
    simpa only [Function.comp_def, hp] using e

end Groups

/-- 从环境群读取全部规定长度的关系，在自由群里写成左边乘右边的逆。 -/
def relations (A : Fr s) : Set (FreeGroup A.points) :=
  {r | ∃ (ε : Fin s → Bool) (x y : Fin s → A.points),
    word ε (fun i => (x i).val) = word ε (fun i => (y i).val) ∧
    r = word ε (FreeGroup.of ∘ x) * (word ε (FreeGroup.of ∘ y))⁻¹}

abbrev Envelope (A : Fr s) := PresentedGroup (relations A)

def point (A : Fr s) : A.points → Envelope A := PresentedGroup.of

lemma point_preserves (A : Fr s) : Preserves A (point A) := by
  intro ε x y h
  have mem : word ε (FreeGroup.of ∘ x) * (word ε (FreeGroup.of ∘ y))⁻¹ ∈
      relations A := ⟨ε, x, y, h, rfl⟩
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem mem
  rw [map_word, map_word] at e
  exact e

def extend {A : Fr s} {H : Type} [Group H] (f : A.points → H) (hf : Preserves A f) :
    Envelope A →* H :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨ε, x, y, h, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one, map_word, map_word]
    simpa only [Function.comp_def, FreeGroup.lift_apply_of] using hf ε x y h)

lemma extend_point {A : Fr s} {H : Type} [Group H] (f : A.points → H) (hf : Preserves A f)
    (x : A.points) : extend f hf (point A x) = f x :=
  PresentedGroup.toGroup.of _

lemma canonical_realization (A : Fr s) : Realizes A (point A) := by
  have hi : Preserves A (fun x => x.val) := fun _ _ _ h => h
  exact realizes_of_retraction A (point A) (point_preserves A)
    (PresentedGroup.closure_range_of _) (extend _ hi) (extend_point _ hi)

/-- 限制到生成元和按关系延拓互为逆映射。 -/
def restriction (A : Fr s) (G : GrpCat.{0}) :
    (GrpCat.of (Envelope A) ⟶ G) ≃ (A ⟶ (whole s).obj G) where
  toFun g := ⟨fun a => ⟨g.hom (point A a), Set.mem_univ _⟩,
    postcompose (point_preserves A) g.hom⟩
  invFun f := GrpCat.ofHom (extend (fun a => (f.val a).val) f.property)
  left_inv g := by
    apply GrpCat.hom_ext
    apply PresentedGroup.ext
    intro a
    exact extend_point _ (postcompose (point_preserves A) g.hom) a
  right_inv f := by
    apply Subtype.ext
    funext a
    apply Subtype.ext
    exact extend_point _ f.property a

/-- 交换化只在目标为交换群时使用。 -/
def abPoint (A : Fr s) : A.points → Abelianization (Envelope A) :=
  Abelianization.of ∘ point A

lemma ab_generates (A : Fr s) :
    Subgroup.closure (Set.range (abPoint A)) = ⊤ := by
  unfold abPoint
  rw [Set.range_comp, ← MonoidHom.map_closure, (canonical_realization A).2.1]
  exact Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective

lemma ab_realization (s : ℕ) (G : CommGrpCat.{0}) (X : Set G) :
    Realizes (commObject s G X) (abPoint (commObject s G X)) := by
  let A := commObject s G X
  have hi : Preserves A (fun x => (x.val : G)) := fun _ _ _ h => h
  let p : Abelianization (Envelope A) →* G := Abelianization.lift (extend _ hi)
  exact realizes_of_retraction A (abPoint A)
    (postcompose (point_preserves A) Abelianization.of) (ab_generates A)
    p (extend_point _ hi)

lemma ab_extension (A : Fr s) (H : CommGrpCat.{0}) (f : A.points → H) :
    Preserves A f ↔ ∃! φ : Abelianization (Envelope A) →* H,
      ∀ x, φ (abPoint A x) = f x := by
  constructor
  · intro hf
    refine ⟨Abelianization.lift (extend f hf), extend_point f hf, ?_⟩
    intro φ hφ
    apply Abelianization.hom_ext
    apply PresentedGroup.ext
    intro x
    exact (hφ x).trans (extend_point f hf x).symm
  · rintro ⟨φ, hφ, _⟩
    have h : φ ∘ abPoint A = f := funext hφ
    rw [← h]
    exact postcompose (postcompose (point_preserves A) Abelianization.of) φ

end OMA.S_mo_109820_c2

open OMA.S_mo_109820_c2

theorem OMA.solution : type_of% @OMA.S_mo_109820_c2.main := by
  intro s
  refine ⟨classical_iff s, ?_⟩
  let obj : Fr s → GrpCat.{0} := fun A => GrpCat.of (Envelope A)
  have natural : ∀ (A : Fr s) (G H : GrpCat.{0}) (g : G ⟶ H) (h : obj A ⟶ G),
      restriction A H (h ≫ g) = restriction A G h ≫ (whole s).map g :=
    fun _ _ _ _ _ => rfl
  let U := Adjunction.leftAdjointOfEquiv (G := whole s) (F_obj := obj) restriction natural
  let adj : U ⊣ whole s :=
    Adjunction.adjunctionOfEquivLeft (G := whole s) (F_obj := obj) restriction natural
  refine ⟨U, adj, fun A => canonical_realization A, ?_⟩
  intro G X
  refine ⟨ab_realization s G X, ?_⟩
  intro H f
  exact (classical_iff s G H X f).symm.trans (ab_extension (commObject s G X) H f)
