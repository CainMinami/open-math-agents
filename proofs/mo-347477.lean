import OMAStatements.S_mo_347477

-- Problem: What is the core of a localization?
-- Upstream: statements/mo-347477.lean (declaration OMA.S_mo_347477.main)
-- Credit: @JohannesDav

section

open CategoryTheory

namespace MO347477Proof

/-- The nonnegative half-line labelled `b`, together with the base point. -/
def inS (b : Bool) (u : Option (Bool × ℤ)) : Prop := ∀ p ∈ u, p.1 = b ∧ 0 ≤ p.2

/-- `none` is the whole pointed set; `some b` is the base point and `(b, 0)`. -/
abbrev F (x : Option Bool) : Set (Option (Bool × ℤ)) := {u | ∀ b ∈ x, u = none ∨ u = some (b, 0)}

/-- Morphisms are the maps preserving both half-lines. -/
instance cat : SmallCategory (Option Bool) where
  Hom x y := {φ : F x → F y // ∀ b (u : F x), inS b u.1 → inS b (φ u).1}
  id _ := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.1 ∘ f.1, fun b u h => g.2 b _ (f.2 b u h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def forget : Option Bool ⥤ Type where
  obj x := F x
  map f := TypeCat.ofHom f.1
  map_id _ := rfl
  map_comp _ _ := rfl

def W : MorphismProperty (Option Bool) := (MorphismProperty.isomorphisms Type).inverseImage forget

instance : W.IsMultiplicative := by delta W; infer_instance

def K : WideSubcategory W ⥤ Discrete (Option Bool) where
  obj x := ⟨x.obj⟩
  map {x y} f := Discrete.eqToHom <| by
    have h : Function.Bijective f.1.1 := (isIso_iff_bijective _).1 f.2
    have (b : Bool) : Finite (F (some b)) :=
      Set.Finite.to_subtype <| .subset (t := F (some b)) (Set.toFinite {none, some (b, 0)}) fun _ h => h b rfl
    have : Infinite (F none) :=
      .of_injective (fun n : ℤ => ⟨some (true, n), nofun⟩) fun _ _ h => by simpa using h
    obtain ⟨_ | a⟩ := x <;> obtain ⟨_ | b⟩ := y
    · rfl
    · exact (not_injective_infinite_finite _ h.1).elim
    · exact (not_surjective_finite_infinite _ h.2).elim
    · obtain ⟨u, e⟩ := h.2 ⟨some (b, 0), by simp [F]⟩
      have := f.1.2 a u (by rcases u.2 a rfl with h | h <;> simp [inS, h])
      rw [show f.1.1 u = _ from e] at this
      exact congrArg some (this _ rfl).1.symm
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

/-- The shift by one. -/
def s : Option (Bool × ℤ) ≃ Option (Bool × ℤ) :=
  ((Equiv.refl _).prodCongr (Equiv.addRight 1)).optionCongr

def e : F none ≃ F none := s.subtypeEquiv fun _ => by simp [F]

def w : (none : Option Bool) ⟶ none :=
  ⟨e, fun b u h q hq => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact ⟨(h p hp).1, Int.le_add_one (h p hp).2⟩⟩

instance : IsIso (W.Q.map w) := Localization.inverts W.Q W w ((isIso_iff_bijective _).2 e.bijective)

/-- The map sending `p` to `q` and everything else to the base point. -/
def m (x y : Option Bool) (p q : Bool × ℤ) (hq : ∀ b ∈ y, some q = none ∨ some q = some (b, 0) := by simp)
    (h : ∀ b, inS b (some p) → inS b (some q) := by simp [inS]) : x ⟶ y :=
  ⟨fun u => if u.1 = some p then ⟨some q, hq⟩ else ⟨none, fun _ _ => .inl rfl⟩, fun b u hu => by
    dsimp only
    split_ifs with e
    exacts [h b (e ▸ hu), nofun]⟩

lemma ext {x y : Option Bool} {f g : x ⟶ y} (h : ∀ u, (f.1 u).1 = (g.1 u).1) : f = g :=
  Subtype.ext (funext fun u => Subtype.ext (h u))

/-- The zigzags `some b ⟶ some c` in the localization are mutually inverse. -/
lemma key (b c : Bool) :
    (W.Q.map (m (some b) none (b, 0) (b, 0)) ≫ inv (W.Q.map w) ≫ W.Q.map (m none (some c) (b, -1) (c, 0))) ≫
      W.Q.map (m (some c) none (c, 0) (c, 0)) ≫ inv (W.Q.map w) ≫
        W.Q.map (m none (some b) (c, -1) (b, 0)) = 𝟙 _ := by
  have e1 : m none (some c) (b, -1) (c, 0) ≫ m (some c) none (c, 0) (c, 0) =
      m none none (b, -1) (c, -1) ≫ w := ext fun u => by
    by_cases h : u.1 = some (b, -1) <;> simp [m, w, e, s, CategoryStruct.comp, h]
  have e2 : m none none (b, -1) (c, -1) ≫ m none (some b) (c, -1) (b, 0) =
      w ≫ m none (some b) (b, 0) (b, 0) := ext fun u => by
    have : s u.1 = some (b, 0) ↔ u.1 = some (b, -1) := s.injective.eq_iff' rfl
    by_cases h : u.1 = some (b, -1) <;>
      simp [m, w, e, this, CategoryStruct.comp, h, show s (some (b, -1)) = some (b, 0) from rfl]
  have e3 : m (some b) none (b, 0) (b, 0) ≫ m none (some b) (b, 0) (b, 0) = 𝟙 _ := ext fun u => by
    rcases u.2 b rfl with h | h <;> simp [m, CategoryStruct.comp, CategoryStruct.id, h]
  rw [Category.assoc, Category.assoc, ← W.Q.map_comp_assoc (m none (some c) _ _), e1, W.Q.map_comp_assoc,
    IsIso.hom_inv_id_assoc, ← W.Q.map_comp, e2, W.Q.map_comp, IsIso.inv_hom_id_assoc, ← W.Q.map_comp,
    e3, W.Q.map_id]

end MO347477Proof

theorem OMA.solution : type_of% @OMA.S_mo_347477.main :=
  ⟨Option Bool, MO347477Proof.cat, MO347477Proof.W, inferInstance, some false, some true,
   fun _ _ f => ⟨Localization.inverts _ _ f, fun _ => (inferInstance : IsIso
     ((Localization.Construction.lift (W := MO347477Proof.W) MO347477Proof.forget fun _ _ _ h => h).map
       (MO347477Proof.W.Q.map f)))⟩,
   ⟨⟨_, _, MO347477Proof.key false true, MO347477Proof.key true false⟩⟩,
   ⟨fun φ => by
     cases Discrete.eq_of_hom
       ((Localization.Construction.lift (W := ⊤) MO347477Proof.K fun _ _ _ _ => inferInstance).map φ)⟩⟩

end
