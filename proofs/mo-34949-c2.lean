import OMAStatements.S_mo_34949_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_34949_c2
noncomputable section
namespace CubeProof

variable {I : Type} [SmallCategory I] [FinCategory I]

instance finitePaths (k : ℕ) : Finite (Fin (k+1) ⥤ I) := by
  let code : (Fin (k+1) ⥤ I) → Σ f : Fin (k+1) → I, ∀ a b, (a ⟶ b) → (f a ⟶ f b) :=
    fun P => ⟨P.obj, fun _ _ g => P.map g⟩
  apply Finite.of_injective code
  rintro ⟨x, f, hx, hf⟩ ⟨y, g, hy, hg⟩ h
  simp only [code, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have ef : @f = @g := eq_of_heq h
  cases ef
  rfl

variable {C : Type 1} [Category.{0} C] [Preadditive C]
variable {T : Type} {n : ℕ}

/- The left coordinates select a diagram on the natural numbers.
Within a fixed selection the right coordinates act by their cardinality.
Changing the selection gives a zero map. Along a monotone path a selection
cannot change and then return, so the rule respects composition. -/
open scoped Classical in
def bridge (F : Finset T → ℕ ⥤ C) (a b : Finset T) (i j : ℕ) (h : i ≤ j) :
    (F a).obj i ⟶ (F b).obj j :=
  if e : a = b then (F a).map (homOfLE h) ≫ eqToHom (by rw [e]) else 0

lemma bridge_comp (F : Finset T → ℕ ⥤ C) {a b c : Finset T}
    (ab : a ≤ b) (bc : b ≤ c) {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) :
    bridge F a c i k (ij.trans jk) =
      bridge F a b i j ij ≫ bridge F b c j k jk := by
  by_cases ac : a = c
  · subst c
    obtain rfl := le_antisymm ab bc
    simp only [bridge, dif_pos rfl, eqToHom_refl, Category.comp_id]
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
  · by_cases e : a = b
    · subst b
      simp [bridge, ac]
    · simp [bridge, ac, e]

lemma left_le {x y : Finset (T ⊕ Fin n)} (h : x ≤ y) : x.toLeft ≤ y.toLeft := by
  intro t ht
  exact Finset.mem_toLeft.mpr (h (Finset.mem_toLeft.mp ht))

lemma rank_le {x y : Finset (T ⊕ Fin n)} (h : x ≤ y) :
    x.toRight.card ≤ y.toRight.card := by
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_toRight.mpr (h (Finset.mem_toRight.mp ht))

def cube (n : ℕ) (F : Finset T → ℕ ⥤ C) : Finset (T ⊕ Fin n) ⥤ C where
  obj x := (F x.toLeft).obj x.toRight.card
  map {x y} f := bridge F x.toLeft y.toLeft _ _ (rank_le (leOfHom f))
  map_id x := by simp [bridge]
  map_comp f g := bridge_comp F (left_le (leOfHom f)) (left_le (leOfHom g))
    (rank_le (leOfHom f)) (rank_le (leOfHom g))

lemma path_bound (h : Acyclic I) {k : ℕ} (P : Fin (k+1) ⥤ I) (s : IsString P) :
    k + 1 ≤ Fintype.card I := by
  have step (i j : Fin (k+1)) (lt : i < j) (e : P.obj i = P.obj j) : False := by
    let m : Fin (k+1) := ⟨i.val + 1, by omega⟩
    have a : i ≤ m := by simp [m, Fin.le_def]
    have b : m ≤ j := by change i.val + 1 ≤ j.val; omega
    have d := h.1 _ _ (P.map (homOfLE a)) (P.map (homOfLE b) ≫ eqToHom e.symm)
    apply s i m rfl
    revert d
    generalize P.map (homOfLE a) = f
    generalize P.obj i = X at *
    generalize P.obj m = Y at *
    intro d
    subst Y
    rw [h.2 X f]
    infer_instance
  have inj : Function.Injective P.obj := by
    intro i j e
    rcases lt_trichotomy i j with l | l | l
    · exact (step i j l e).elim
    · exact l
    · exact (step j i l e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

/- Keep the singleton tag fixed, and turn on right coordinates in order. -/
def line {k : ℕ} (b : k + 1 ≤ n) (t : T) : Fin (k+1) ⥤ Finset (T ⊕ Fin n) :=
  Monotone.functor (f := fun i : Fin (k+1) =>
      ({t} : Finset T).disjSum (Finset.Iio (i.castLE b))) (by
    intro i j h
    exact Finset.disjSum_mono (Finset.Subset.refl _) (Finset.Iio_subset_Iio h))

def count (k : ℕ) : Fin (k+1) ⥤ ℕ :=
  Monotone.functor (f := fun i => i.val) (by intro i j h; exact h)

def cap (k : ℕ) : ℕ ⥤ Fin (k+1) :=
  Monotone.functor (f := fun i : ℕ => (⟨min i k, by omega⟩ : Fin (k+1))) (by
    intro i j h
    exact min_le_min_right k h)

lemma retract (k : ℕ) : count k ⋙ cap k = 𝟭 _ := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    apply Fin.ext
    change min i.val k = i.val
    omega
  · intro i j f
    exact Subsingleton.elim _ _

lemma bridge_heq (F : Finset T → ℕ ⥤ C) {a b c : Finset T}
    {i j x y : ℕ} (h : i ≤ j) (f : x ⟶ y)
    (ha : a = c) (hb : b = c) (hi : i = x) (hj : j = y) :
    HEq (bridge F a b i j h) ((F c).map f) := by
  subst a b i j
  have e : f = homOfLE h := Subsingleton.elim _ _
  subst f
  simp [bridge]

lemma restrict_line {k : ℕ} (b : k + 1 ≤ n) (t : T) (F : Finset T → ℕ ⥤ C) :
    line b t ⋙ cube n F = count k ⋙ F {t} := by
  apply CategoryTheory.Functor.hext
  · intro i
    simp [line, cube, count, Monotone.functor, Fin.card_Iio]
  · intro i j f
    apply bridge_heq
    all_goals simp [line, count, Monotone.functor, Fin.card_Iio]

abbrev Tags (I : Type) [SmallCategory I] [FinCategory I] :=
  Σ k : Fin (Fintype.card I + 1), Fin (k.val+1) ⥤ I

end CubeProof

open CubeProof
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_34949_c2.main := by
  intro I _ _ h C _ _ _ D
  classical
  /- Each string gets a singleton tag. Repeat its last object above its
  length, and use the zero object away from singleton tags. -/
  let G : Tags I → ℕ ⥤ C := fun t => cap t.1.val ⋙ t.2 ⋙ D
  let F : Finset (Tags I) → ℕ ⥤ C :=
    Function.extend (fun t => {t}) G (fun _ => (CategoryTheory.Functor.const ℕ).obj 0)
  refine ⟨Tags I ⊕ Fin (Fintype.card I), inferInstance, cube (Fintype.card I) F, ?_⟩
  intro k P s
  have b := path_bound h P s
  let t : Tags I := ⟨⟨k, by omega⟩, P⟩
  refine ⟨line b t, ?_, ?_⟩
  · intro i
    simp [line, Monotone.functor, Finset.card_disjSum, Fin.card_Iio]
  · have e : F {t} = G t := Finset.singleton_injective.extend_apply G _ t
    rw [restrict_line, e]
    change count k ⋙ cap k ⋙ P ⋙ D = _
    rw [← CategoryTheory.Functor.assoc, retract]
    rfl
