import OMAStatements.S_mo_357196_c2
import Mathlib

namespace Deform357196

open OMA.S_mo_357196_c2 AlgebraicGeometry CategoryTheory

section pull
variable {X Y Z : Scheme.{0}} {m n o : Type}

lemma pull_pull (f : Y ⟶ X) (g : Z ⟶ Y) {V : X.Opens} {W : Y.Opens} {T : Z.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (h' : T ≤ g ⁻¹ᵁ W) (M : Matrix m n Γ(X, V)) :
    pull g h' (pull f h M) = pull (g ≫ f) (h'.trans (fun _ hx => h hx)) M := by
  ext i j
  simp only [pull, Matrix.map_apply]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ h h']
  rfl

lemma pull_self {V : X.Opens} {f : X ⟶ X} (e : f = 𝟙 X) (h : V ≤ f ⁻¹ᵁ V) (M : Matrix m n Γ(X, V)) :
    pull f h M = M := by
  subst e
  ext i j
  have : (𝟙 X : X ⟶ X).appLE V V h = 𝟙 _ :=
    (Scheme.Hom.appLE_eq_app (f := 𝟙 X) (U := V)).trans (Scheme.Hom.id_app _)
  simp only [pull, Matrix.map_apply, this]
  rfl

/-- Restriction commutes with pullback. -/
lemma res_pull (f : Y ⟶ X) {V W : X.Opens} (h : W ≤ V) (h' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V) (M : Matrix m n Γ(X, V)) :
    res h' (pull f (le_refl (f ⁻¹ᵁ V)) M) = pull f (le_refl (f ⁻¹ᵁ W)) (res h M) := by
  have e : f.appLE V (f ⁻¹ᵁ V) le_rfl ≫ Y.presheaf.map (homOfLE h').op =
      X.presheaf.map (homOfLE h).op ≫ f.appLE W (f ⁻¹ᵁ W) le_rfl := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  ext i j
  exact congrArg (fun φ => φ.hom (M i j)) e

lemma res_add {V W : X.Opens} (h : W ≤ V) (M N : Matrix m n Γ(X, V)) :
    res h (M + N) = res h M + res h N := by
  ext i j; simp [res]

lemma res_smul {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) (M : Matrix m n Γ(X, V)) :
    res h (a • M) = (X.presheaf.map (homOfLE h).op).hom a • res h M := by
  ext i j; simp [res]

lemma res_zero {V W : X.Opens} (h : W ≤ V) : res h (0 : Matrix m n Γ(X, V)) = 0 := by
  ext i j; simp [res]

lemma pull_mul [Fintype n] (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (M : Matrix m n Γ(X, V)) (N : Matrix n o Γ(X, V)) : pull f h (M * N) = pull f h M * pull f h N :=
  Matrix.map_mul

lemma pull_add (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (M N : Matrix m n Γ(X, V)) : pull f h (M + N) = pull f h M + pull f h N := by
  ext i j; simp [pull]

lemma pull_smul (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) (a : Γ(X, V))
    (M : Matrix m n Γ(X, V)) : pull f h (a • M) = (f.appLE V W h).hom a • pull f h M := by
  ext i j; simp [pull]

lemma pull_one [DecidableEq n] (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) :
    pull f h (1 : Matrix n n Γ(X, V)) = 1 := by
  simp [pull]

lemma pull_zero (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) :
    pull f h (0 : Matrix m n Γ(X, V)) = 0 := by
  ext i j; simp [pull]

end pull

/-- The cocycle condition of a block triangular system, block by block. -/
lemma cocycle_iff {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens) {p q : ℕ}
    (a : ∀ i j, Matrix (Fin p) (Fin p) Γ(X, U i ⊓ U j)) (c : ∀ i j, Matrix (Fin q) (Fin q) Γ(X, U i ⊓ U j))
    (u : ∀ i j, Matrix (Fin p) (Fin q) Γ(X, U i ⊓ U j)) :
    IsCocycle U (fun i j => Matrix.fromBlocks (a i j) (u i j) 0 (c i j)) ↔
      IsCocycle U a ∧ IsCocycle U c ∧ (∀ i, u i i = 0) ∧ ∀ i j k,
        res (W := U i ⊓ U j ⊓ U k) inf_le_left (a i j) *
          res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (u j k) +
        res (W := U i ⊓ U j ⊓ U k) inf_le_left (u i j) *
          res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (u i k) := by
  have hb : ∀ {V W : X.Opens} (h : W ≤ V) (A : Matrix (Fin p) (Fin p) Γ(X, V))
      (B : Matrix (Fin p) (Fin q) Γ(X, V)) (D : Matrix (Fin q) (Fin q) Γ(X, V)),
      res h (Matrix.fromBlocks A B 0 D) =
        Matrix.fromBlocks (res h A) (res h B) 0 (res h D) := by
    intro V W h A B D
    have := res_zero (m := Fin q) (n := Fin p) h
    rw [← this]
    exact Matrix.fromBlocks_map _ _ _ _ _
  have hm : ∀ i j k,
      (res (W := U i ⊓ U j ⊓ U k) inf_le_left (Matrix.fromBlocks (a i j) (u i j) 0 (c i j)) *
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          (Matrix.fromBlocks (a j k) (u j k) 0 (c j k)) =
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          (Matrix.fromBlocks (a i k) (u i k) 0 (c i k))) ↔
      (res (W := U i ⊓ U j ⊓ U k) inf_le_left (a i j) *
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (a j k) =
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (a i k)) ∧
      (res (W := U i ⊓ U j ⊓ U k) inf_le_left (a i j) *
          res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (u j k) +
        res (W := U i ⊓ U j ⊓ U k) inf_le_left (u i j) *
          res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (u i k)) ∧
      (res (W := U i ⊓ U j ⊓ U k) inf_le_left (c i j) *
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)) := by
    intro i j k
    rw [hb (V := U i ⊓ U j) (W := U i ⊓ U j ⊓ U k) inf_le_left,
      hb (V := U j ⊓ U k) (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
      hb (V := U i ⊓ U k) (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, true_and]
  have h1' : ∀ i, Matrix.fromBlocks (a i i) (u i i) 0 (c i i) = 1 ↔ a i i = 1 ∧ u i i = 0 ∧ c i i = 1 := by
    intro i
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    simp
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := fun i => (h1' i).1 (h1 i)
    have h2 := fun i j k => (hm i j k).1 (h2 i j k)
    exact ⟨⟨fun i => (h1 i).1, fun i j k => (h2 i j k).1⟩, ⟨fun i => (h1 i).2.2, fun i j k => (h2 i j k).2.2⟩,
      fun i => (h1 i).2.1, fun i j k => (h2 i j k).2.1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => (h1' i).2 ⟨h1.1 i, h3 i, h2.1 i⟩, fun i j k => (hm i j k).2 ⟨h1.2 i j k, h4 i j k, h2.2 i j k⟩⟩

lemma combine {R : Type} [CommRing R] {m n : Type} [Fintype m] [Fintype n] (t : R) (A : Matrix m m R)
    (C : Matrix n n R) (U₁ U₂ V₁ V₂ W₁ W₂ : Matrix m n R) (h₁ : A * U₁ + V₁ * C = W₁)
    (h₂ : A * U₂ + V₂ * C = W₂) :
    A * ((1 - t) • U₁ + t • U₂) + ((1 - t) • V₁ + t • V₂) * C = (1 - t) • W₁ + t • W₂ := by
  rw [← h₁, ← h₂]
  simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact add_add_add_comm _ _ _ _

section main
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {p q : ℕ}

/-- The coordinate of `𝔸¹`, restricted to an open set. -/
noncomputable def tt (W : (Cyl X).Opens) : Γ(Cyl X, W) :=
  ((Cyl X).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (AffineSpace.coord X ())

lemma tt_app {Y : Scheme.{0}} (f : Y ⟶ Cyl X) {V : (Cyl X).Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) :
    (f.appLE V W h).hom (tt V) =
      (Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (f.appTop.hom (AffineSpace.coord X ())) := by
  have := Scheme.Hom.map_appLE (f := f) h (homOfLE (le_top : V ≤ ⊤)).op
  exact congrArg (fun φ => φ.hom (AffineSpace.coord X ())) this

lemma tt_res {V W : (Cyl X).Opens} (h : W ≤ V) :
    ((Cyl X).presheaf.map (homOfLE h).op).hom (tt V) = tt W := by
  have : (Cyl X).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ (Cyl X).presheaf.map (homOfLE h).op =
      (Cyl X).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun φ => φ.hom (AffineSpace.coord X ())) this

lemma slice_proj (e : ℕ) : slice X e ≫ proj X = 𝟙 X := AffineSpace.homOfVector_over _ _

lemma slice_le (e : ℕ) (i j : ι) :
    U i ⊓ U j ≤ slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) := by
  have h : ∀ V : X.Opens, slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ V) = V := by
    intro V
    rw [← Scheme.Hom.comp_preimage, slice_proj]; rfl
  have : slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) =
      slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U i) ⊓ slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U j) := rfl
  rw [this, h, h]

lemma tt_slice (e : ℕ) {V : (Cyl X).Opens} {W : X.Opens} (h : W ≤ slice X e ⁻¹ᵁ V) :
    ((slice X e).appLE V W h).hom (tt V) = e := by
  rw [tt_app]
  have h2 : (slice X e).appTop.hom (AffineSpace.coord X ()) = (e : Γ(X, ⊤)) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  rw [h2]
  exact map_natCast _ e

/-- The straight line from `E` to `E'` in the affine space of extensions. -/
noncomputable def line (E E' : Extension X U p q) (ha : E.sub = E'.sub) (hc : E.quo = E'.quo) :
    Extension (Cyl X) (fun i => proj X ⁻¹ᵁ U i) p q where
  sub i j := pull (proj X) le_rfl (E.sub i j)
  quo i j := pull (proj X) le_rfl (E.quo i j)
  glue i j := (1 - tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j)) • pull (proj X) (W := proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) le_rfl (E.glue i j) +
    tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) • pull (proj X) (W := proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) le_rfl (E'.glue i j)
  cocycle := by
    obtain ⟨a1, c1, z1, u1⟩ := (cocycle_iff U _ _ _).1 E.cocycle
    obtain ⟨-, -, z2, u2⟩ := (cocycle_iff U _ _ _).1 E'.cocycle
    rw [← ha, ← hc] at u2
    have sw : ∀ {m n : Type} {V W : X.Opens} (h : W ≤ V) (M : Matrix m n Γ(X, V)),
        res (V := proj X ⁻¹ᵁ V) (W := proj X ⁻¹ᵁ W) (fun _ hx => h hx)
          (pull (proj X) (le_refl (proj X ⁻¹ᵁ V)) M) =
          pull (proj X) (le_refl (proj X ⁻¹ᵁ W)) (res h M) := fun h M => res_pull _ h _ M
    refine (cocycle_iff _ _ _ _).2 ⟨⟨fun i => ?_, fun i j k => ?_⟩, ⟨fun i => ?_, fun i j k => ?_⟩, fun i => ?_,
      fun i j k => ?_⟩
    · exact (congrArg _ (a1.1 i)).trans (pull_one _ _)
    · have h := congrArg (pull (proj X) (W := proj X ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (a1.2 i j k)
      rw [pull_mul, ← sw, ← sw, ← sw] at h
      exact h
    · exact (congrArg _ (c1.1 i)).trans (pull_one _ _)
    · have h := congrArg (pull (proj X) (W := proj X ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (c1.2 i j k)
      rw [pull_mul, ← sw, ← sw, ← sw] at h
      exact h
    · change (1 - tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U i)) • pull (proj X) (W := proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U i) le_rfl (E.glue i i) +
        tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U i) • pull (proj X) (W := proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U i) le_rfl (E'.glue i i) = 0
      refine (congrArg₂ (fun A B => (1 - tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U i)) • A +
        tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U i) • B) ((congrArg _ (z1 i)).trans (pull_zero _ _))
        ((congrArg _ (z2 i)).trans (pull_zero _ _))).trans ?_
      simp only [smul_zero, add_zero]
    · have h := congrArg (pull (proj X) (W := proj X ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (u1 i j k)
      have h' := congrArg (pull (proj X) (W := proj X ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (u2 i j k)
      rw [pull_add, pull_mul, pull_mul, ← sw, ← sw, ← sw, ← sw, ← sw] at h
      rw [pull_add, pull_mul, pull_mul, ← sw, ← sw, ← sw, ← sw, ← sw] at h'
      simp only [res_add, res_smul, map_sub, map_one, tt_res]
      exact combine _ _ _ _ _ _ _ _ _ h h'

lemma pull_slice_proj (e : ℕ) {m n : Type} {V : X.Opens} {T : (Cyl X).Opens} (hT : T ≤ proj X ⁻¹ᵁ V)
    (h : V ≤ slice X e ⁻¹ᵁ T) (M : Matrix m n Γ(X, V)) :
    pull (slice X e) h (pull (proj X) hT M) = M := by
  rw [pull_pull, pull_self (slice_proj e)]

variable (E E' : Extension X U p q) (ha : E.sub = E'.sub) (hc : E.quo = E'.quo)

lemma line_zero : RestrictsTo (line E E' ha hc) 0 E := by
  intro i j h
  refine ⟨pull_slice_proj 0 _ h _, ?_, pull_slice_proj 0 _ h _⟩
  simp only [line, pull_add, pull_smul, map_sub, map_one, tt_slice]
  simp
  exact pull_slice_proj _ _ h _

lemma line_one : RestrictsTo (line E E' ha hc) 1 E' := by
  intro i j h
  refine ⟨(pull_slice_proj 1 _ h _).trans (congrFun (congrFun ha i) j), ?_,
    (pull_slice_proj 1 _ h _).trans (congrFun (congrFun hc i) j)⟩
  simp only [line, pull_add, pull_smul, map_sub, map_one, tt_slice]
  simp
  exact pull_slice_proj _ _ h _

/-- The split extension with the same ends. -/
def split : Extension X U p q where
  sub := E.sub
  quo := E.quo
  glue _ _ := 0
  cocycle := by
    obtain ⟨a1, c1, -, -⟩ := (cocycle_iff U _ _ _).1 E.cocycle
    exact (cocycle_iff U _ _ _).2 ⟨a1, c1, fun _ => rfl, fun i j k => by simp [res_zero]⟩

end main
end Deform357196

open Deform357196 OMA.S_mo_357196_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_357196_c2.main := by
  intro X ι U _ p q E E' ha hc
  refine ⟨fun e i j => slice_le e i j, ⟨line E E' ha hc, fun _ _ => ⟨rfl, rfl⟩, line_zero _ _ _ _, line_one _ _ _ _⟩,
    line E (split E) rfl rfl, line E' (split E) ha.symm hc.symm, split E, fun _ _ => ⟨rfl, rfl⟩,
    fun i j => ⟨?_, ?_⟩, fun _ _ => rfl, line_zero _ _ _ _, line_zero _ _ _ _, line_one _ _ _ _, line_one _ _ _ _⟩
  · exact congrArg (pull (proj X) le_rfl) (congrFun (congrFun ha.symm i) j)
  · exact congrArg (pull (proj X) le_rfl) (congrFun (congrFun hc.symm i) j)
