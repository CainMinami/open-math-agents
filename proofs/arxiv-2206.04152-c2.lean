import OMAStatements.S_arxiv_2206_04152_c2
import Mathlib

/-!
Proof of arxiv-2206.04152-c2. Source of the result: M. Mihalik, Near Ascending HNN-Extensions and a
Combination Result for Semistability at Infinity, https://arxiv.org/abs/2206.04152 (Theorem MMFI).

Outline. The level of a vertex is the exponent sum of the stable letter. Sliding: a horizontal path in
a coset g H₀ is pushed one level up within a bounded distance, because H₁ has finite index. Above the
finite set C, and near C for paths that stay far from C, repeated sliding moves horizontal paths with
far endpoints out of a given finite set E. At the level just below C a finiteness argument on pairs of
components (Lemma Like4.4 of the paper) gives the set D; there the part of the complex in the lower
levels is simply connected (Britton's lemma), which replaces the homotopies of the paper by an
argument with endpoints only. Lower levels follow by sliding up. Then all paths are treated edge by
edge, with an escape path at each vertex. The case of the empty set C gives one-endedness.
-/

namespace OMA.S_arxiv_2206_04152_c2

section generic

variable {G ι : Type} [Group G] {a : ι → G} {R : Set (List (ι × Bool))}

theorem letter_flip (x : ι × Bool) : letter a (x.1, !x.2) = (letter a x)⁻¹ := by
  rcases x with ⟨i, b⟩; cases b <;> simp [letter]

@[simp] theorem value_nil : value a [] = 1 := rfl

@[simp] theorem value_cons (x : ι × Bool) (w : List (ι × Bool)) :
    value a (x :: w) = letter a x * value a w := by simp [value]

@[simp] theorem value_append (u v : List (ι × Bool)) :
    value a (u ++ v) = value a u * value a v := by simp [value]

@[simp] theorem value_invRev (w : List (ι × Bool)) :
    value a (FreeGroup.invRev w) = (value a w)⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [FreeGroup.invRev_cons, value_append, ih, value_cons, mul_inv_rev]
    simp [FreeGroup.invRev, letter_flip]

theorem value_eq_lift (w : List (ι × Bool)) : FreeGroup.lift a (FreeGroup.mk w) = value a w := by
  rw [FreeGroup.lift_mk]; rfl

theorem Avoids.start {C : Set G} {g : G} {w : List (ι × Bool)} (h : Avoids a C g w) : g ∉ C := by
  cases w with
  | nil => exact h
  | cons x w => exact h.1

theorem Avoids.stop {C : Set G} {g : G} {w : List (ι × Bool)} (h : Avoids a C g w) :
    g * value a w ∉ C := by
  induction w generalizing g with
  | nil => simpa [Avoids] using h
  | cons x w ih => simpa [mul_assoc] using ih h.2

theorem avoids_append {C : Set G} {g : G} {u v : List (ι × Bool)} :
    Avoids a C g (u ++ v) ↔ Avoids a C g u ∧ Avoids a C (g * value a u) v := by
  induction u generalizing g with
  | nil =>
    simp only [List.nil_append, value_nil, mul_one]
    exact ⟨fun h => ⟨h.start, h⟩, fun h => h.2⟩
  | cons x u ih =>
    simp only [List.cons_append, Avoids, ih, value_cons, mul_assoc, and_assoc]

theorem Avoids.mono {C C' : Set G} (hC : C ⊆ C') {g : G} {w : List (ι × Bool)}
    (h : Avoids a C' g w) : Avoids a C g w := by
  induction w generalizing g with
  | nil => exact fun h' => h (hC h')
  | cons x w ih => exact ⟨fun h' => h.1 (hC h'), ih h.2⟩

theorem avoids_union {C C' : Set G} {g : G} {w : List (ι × Bool)} :
    Avoids a (C ∪ C') g w ↔ Avoids a C g w ∧ Avoids a C' g w := by
  induction w generalizing g with
  | nil => simp [Avoids]
  | cons x w ih => simp only [Avoids, ih, Set.mem_union, not_or]; tauto

theorem avoids_empty (g : G) (w : List (ι × Bool)) : Avoids a (∅ : Set G) g w := by
  induction w generalizing g with
  | nil => simp [Avoids]
  | cons x w ih => simp [Avoids, ih]

theorem Avoids.inv {C : Set G} {g : G} {w : List (ι × Bool)} (h : Avoids a C g w) :
    Avoids a C (g * value a w) (FreeGroup.invRev w) := by
  induction w generalizing g with
  | nil => simpa [Avoids] using h
  | cons x w ih =>
    rw [FreeGroup.invRev_cons, avoids_append]
    refine ⟨by simpa [mul_assoc] using ih h.2, ?_⟩
    have h1 := h.2.start
    have h2 := h.1
    simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, Avoids, letter_flip, value_cons]
    have e := value_invRev (a := a) w
    simp only [FreeGroup.invRev] at e
    rw [e]
    constructor
    · simpa [mul_assoc] using h1
    · simpa [mul_assoc] using h2

/-- the vertices of a path are at a bounded position with respect to its start -/
theorem exists_verts (w : List (ι × Bool)) :
    ∃ F : Set G, F.Finite ∧ ∀ (g : G) (C : Set G), (∀ f ∈ F, g * f ∉ C) → Avoids a C g w := by
  induction w with
  | nil => exact ⟨{1}, Set.finite_singleton _, fun g C h => by simpa [Avoids] using h 1 rfl⟩
  | cons x w ih =>
    obtain ⟨F, hF, h⟩ := ih
    refine ⟨insert 1 ((fun f => letter a x * f) '' F), (hF.image _).insert _, fun g C h' => ?_⟩
    refine ⟨by simpa using h' 1 (by simp), h _ _ fun f hf => ?_⟩
    simpa [mul_assoc] using h' (letter a x * f) (by right; exact ⟨f, hf, rfl⟩)

theorem exists_level (p : G → ℤ) (g : G) (w : List (ι × Bool)) :
    ∃ m : ℤ, ∀ m' ≥ m, Avoids a {v | m' < p v} g w := by
  induction w generalizing g with
  | nil => exact ⟨p g, fun m' h => by simpa [Avoids] using h⟩
  | cons x w ih =>
    obtain ⟨m, hm⟩ := ih (g * letter a x)
    refine ⟨max m (p g), fun m' h => ⟨?_, hm _ (le_trans (le_max_left _ _) h)⟩⟩
    simpa using le_trans (le_max_right _ _) h

theorem Homotopic.value_eq (hR : ∀ r ∈ R, value a r = 1) {C : Set G} {g : G}
    {w w' : List (ι × Bool)} (h : Homotopic a R C g w w') : value a w = value a w' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack u v x _ => simp [letter_flip]
  | cell u r v hr _ => simp [hR r hr]

theorem Homotopic.avoids_iff (hR : ∀ r ∈ R, value a r = 1) {C : Set G} {g : G}
    {w w' : List (ι × Bool)} (h : Homotopic a R C g w w') :
    Avoids a C g w ↔ Avoids a C g w' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack u v x hx =>
    rw [avoids_append, avoids_append, avoids_append]
    have : value a [x, (x.1, !x.2)] = 1 := by simp [letter_flip]
    simp only [value_append, this, mul_one]
    tauto
  | cell u r v hr hx =>
    rw [avoids_append, avoids_append, avoids_append]
    simp only [value_append, hR r hr, mul_one]
    tauto

theorem Homotopic.mono {C C' : Set G} (hC : C ⊆ C') {g : G}
    {w w' : List (ι × Bool)} (h : Homotopic a R C' g w w') : Homotopic a R C g w w' := by
  induction h with
  | refl w => exact .refl w
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack u v x hx => exact .backtrack u v x (hx.mono hC)
  | cell u r v hr hx => exact .cell u r v hr (hx.mono hC)

theorem Homotopic.append_left {C : Set G} {g : G} (u : List (ι × Bool))
    {w w' : List (ι × Bool)} (h : Homotopic a R C (g * value a u) w w') :
    Homotopic a R C g (u ++ w) (u ++ w') := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack u' v x hx =>
    have := Homotopic.backtrack (R := R) (g := g) (u ++ u') v x (by simpa [mul_assoc] using hx)
    simpa using this
  | cell u' r v hr hx =>
    have := Homotopic.cell (R := R) (g := g) (u ++ u') r v hr (by simpa [mul_assoc] using hx)
    simpa using this

theorem Homotopic.append_right {C : Set G} {g : G} (v : List (ι × Bool))
    {w w' : List (ι × Bool)} (h : Homotopic a R C g w w') :
    Homotopic a R C g (w ++ v) (w' ++ v) := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack u v' x hx =>
    have := Homotopic.backtrack (R := R) (g := g) u (v' ++ v) x hx
    simpa using this
  | cell u r v' hr hx =>
    have := Homotopic.cell (R := R) (g := g) u r (v' ++ v) hr hx
    simpa using this

theorem Homotopic.cancel {C : Set G} {g : G} {u : List (ι × Bool)} (h : Avoids a C g u) :
    Homotopic a R C g [] (u ++ FreeGroup.invRev u) := by
  induction u generalizing g with
  | nil => simpa using Homotopic.refl []
  | cons x u ih =>
    have h1 : Homotopic a R C g [] ([] ++ [x, (x.1, !x.2)] ++ []) :=
      Homotopic.backtrack (R := R) [] [] x (by
        have h2 := h.2.start
        have h3 := h.1
        simp only [value_nil, mul_one, Avoids, letter_flip]
        exact ⟨h3, h2, by simpa using h3⟩)
    refine h1.trans ?_
    have h4 := (ih h.2).append_right [(x.1, !x.2)]
    have h5 := Homotopic.append_left (R := R) (C := C) (g := g) [x] (by simpa using h4)
    rw [FreeGroup.invRev_cons]
    simpa [FreeGroup.invRev] using h5

theorem Homotopic.cancel' {C : Set G} {g : G} {u : List (ι × Bool)}
    (h : Avoids a C g (FreeGroup.invRev u)) :
    Homotopic a R C g [] (FreeGroup.invRev u ++ u) := by
  simpa using Homotopic.cancel (R := R) h

theorem Homotopic.inv (hR : ∀ r ∈ R, value a r = 1) {C : Set G} {g g' : G}
    {w w' : List (ι × Bool)} (h : Homotopic a R C g w w') (ha : Avoids a C g w)
    (hg : g' = g * value a w) :
    Homotopic a R C g' (FreeGroup.invRev w) (FreeGroup.invRev w') := by
  subst hg
  have ha' := (h.avoids_iff hR).1 ha
  have e := h.value_eq hR
  have h1 : Homotopic a R C (g * value a w) (FreeGroup.invRev w)
      (FreeGroup.invRev w ++ (w' ++ FreeGroup.invRev w')) := by
    have := Homotopic.append_left (R := R) (C := C) (g := g * value a w) (FreeGroup.invRev w)
      (w := []) (w' := w' ++ FreeGroup.invRev w')
      (by rw [value_invRev, mul_inv_cancel_right]; exact Homotopic.cancel ha')
    simpa using this
  have h2 : Homotopic a R C (g * value a w) (FreeGroup.invRev w ++ (w' ++ FreeGroup.invRev w'))
      (FreeGroup.invRev w ++ (w ++ FreeGroup.invRev w')) :=
    Homotopic.append_left _ (Homotopic.append_right _ (by simpa using h.symm))
  have h3 : Homotopic a R C (g * value a w) []
      (FreeGroup.invRev w ++ w) := Homotopic.cancel' ha.inv
  refine h1.trans (h2.trans ?_)
  have := (h3.append_right (FreeGroup.invRev w')).symm
  simpa using this

theorem Homotopic.uniform {w w' : List (ι × Bool)} (h : Homotopic a R ∅ 1 w w') :
    ∃ F : Set G, F.Finite ∧ ∀ (g : G) (C : Set G), (∀ f ∈ F, g * f ∉ C) →
      Homotopic a R C g w w' := by
  induction h with
  | refl w => exact ⟨∅, Set.finite_empty, fun _ _ _ => .refl _⟩
  | symm _ ih => obtain ⟨F, hF, h⟩ := ih; exact ⟨F, hF, fun g C h' => (h g C h').symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨F, hF, h⟩ := ih
    obtain ⟨F', hF', h'⟩ := ih'
    exact ⟨F ∪ F', hF.union hF', fun g C hh => (h g C fun f hf => hh f (Or.inl hf)).trans
      (h' g C fun f hf => hh f (Or.inr hf))⟩
  | backtrack u v x _ =>
    obtain ⟨F, hF, h⟩ := exists_verts (a := a) [x, (x.1, !x.2)]
    refine ⟨(fun f => value a u * f) '' F, hF.image _, fun g C hh => .backtrack u v x ?_⟩
    exact h _ _ fun f hf => by simpa [mul_assoc] using hh _ ⟨f, hf, rfl⟩
  | cell u r v hr _ =>
    obtain ⟨F, hF, h⟩ := exists_verts (a := a) r
    refine ⟨(fun f => value a u * f) '' F, hF.image _, fun g C hh => .cell u r v hr ?_⟩
    exact h _ _ fun f hf => by simpa [mul_assoc] using hh _ ⟨f, hf, rfl⟩

theorem Homotopic.mem_normalClosure {C : Set G} {g : G} {w w' : List (ι × Bool)}
    (h : Homotopic a R C g w w') :
    (QuotientGroup.mk (FreeGroup.mk w) :
      FreeGroup ι ⧸ Subgroup.normalClosure (FreeGroup.mk '' R)) =
      QuotientGroup.mk (FreeGroup.mk w') := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack u v x _ =>
    congr 1
    exact (Quot.sound (by simpa using FreeGroup.Red.Step.not (L₁ := u) (L₂ := v) (x := x.1) (b := x.2))).symm
  | cell u r v hr _ =>
    have h1 : (QuotientGroup.mk (FreeGroup.mk r) :
        FreeGroup ι ⧸ Subgroup.normalClosure (FreeGroup.mk '' R)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)
    have h2 : ∀ x y : FreeGroup ι, (QuotientGroup.mk (x * y) :
        FreeGroup ι ⧸ Subgroup.normalClosure (FreeGroup.mk '' R)) =
        QuotientGroup.mk x * QuotientGroup.mk y := fun _ _ => rfl
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, h2, h2, h2, h1, mul_one]

/-- the vertices `v` with `v * f ∈ C` for some `f ∈ F` -/
def Nb (F C : Set G) : Set G := {v | ∃ f ∈ F, v * f ∈ C}

theorem Nb_finite {F C : Set G} (hF : F.Finite) (hC : C.Finite) : (Nb F C).Finite := by
  refine ((hC.prod hF).image fun x => x.1 * x.2⁻¹).subset ?_
  rintro v ⟨f, hf, hv⟩
  exact ⟨(v * f, f), ⟨hv, hf⟩, by simp⟩

theorem notMem_Nb {F C : Set G} {v : G} : v ∉ Nb F C ↔ ∀ f ∈ F, v * f ∉ C := by
  simp [Nb]

theorem subset_Nb {F : Set G} (h : (1 : G) ∈ F) (C : Set G) : C ⊆ Nb F C :=
  fun v hv => ⟨1, h, by simpa using hv⟩

theorem Nb_mono {F C C' : Set G} (h : C ⊆ C') : Nb F C ⊆ Nb F C' :=
  fun _ ⟨f, hf, hv⟩ => ⟨f, hf, h hv⟩

/-- the path is homotopic in `K - C` to a path in `K - E` -/
def Good (a : ι → G) (R : Set (List (ι × Bool))) (C E : Set G) (g : G)
    (w : List (ι × Bool)) : Prop :=
  ∃ w', Homotopic a R C g w w' ∧ Avoids a E g w'

theorem Good.append (hR : ∀ r ∈ R, value a r = 1) {C E : Set G} {g : G}
    {u v : List (ι × Bool)} (h : Good a R C E g u) (h' : Good a R C E (g * value a u) v) :
    Good a R C E g (u ++ v) := by
  obtain ⟨u', h1, h2⟩ := h
  obtain ⟨v', h3, h4⟩ := h'
  have e := h1.value_eq hR
  refine ⟨u' ++ v', (h1.append_right v).trans (Homotopic.append_left u' (by rwa [← e])), ?_⟩
  rw [avoids_append]
  exact ⟨h2, by rwa [← e]⟩

theorem Good.of_homotopic {C E : Set G} {g : G} {u v : List (ι × Bool)}
    (h : Homotopic a R C g u v) (h' : Good a R C E g v) : Good a R C E g u := by
  obtain ⟨v', h3, h4⟩ := h'
  exact ⟨v', h.trans h3, h4⟩

theorem Good.of_avoids {C E : Set G} {g : G} {u : List (ι × Bool)}
    (h : Avoids a E g u) : Good a R C E g u := ⟨u, .refl _, h⟩

end generic
section hnn

open HNNExtension

variable {H : Type} [Group H] {A B : Subgroup H} {ψ : A ≃* B} {κ : Type}

/-- the generators of the HNN-extension: those of the base and the inverse of Mathlib's `t` -/
def gen (ψ : A ≃* B) (b : κ → H) : Option κ → HNNExtension H A B ψ
  | none => t⁻¹
  | some i => of (b i)

/-- a word in the generators of the base as a word in all generators -/
def emb (w : List (κ × Bool)) : List (Option κ × Bool) := w.map fun x => (some x.1, x.2)

@[simp] theorem emb_nil : emb ([] : List (κ × Bool)) = [] := rfl

@[simp] theorem emb_cons (x : κ × Bool) (w : List (κ × Bool)) :
    emb (x :: w) = (some x.1, x.2) :: emb w := rfl

@[simp] theorem emb_append (u v : List (κ × Bool)) : emb (u ++ v) = emb u ++ emb v := by
  simp [emb]

theorem invRev_emb (w : List (κ × Bool)) :
    FreeGroup.invRev (emb w) = emb (FreeGroup.invRev w) := by
  simp [emb, FreeGroup.invRev, List.map_reverse, Function.comp_def]

theorem letter_some (b : κ → H) (x : κ × Bool) :
    letter (gen ψ b) (some x.1, x.2) = of (letter b x) := by
  rcases x with ⟨i, c⟩; cases c <;> simp [letter, gen]

@[simp] theorem value_emb (b : κ → H) (w : List (κ × Bool)) :
    value (gen ψ b) (emb w) = of (value b w) := by
  induction w with
  | nil => simp
  | cons x w ih => rw [emb_cons, value_cons, ih, letter_some, value_cons, map_mul]

/-- the level homomorphism -/
def lev (ψ : A ≃* B) : HNNExtension H A B ψ →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd (-1)) (by intro a; simp)

/-- the level of a vertex -/
def p (g : HNNExtension H A B ψ) : ℤ := Multiplicative.toAdd (lev ψ g)

theorem p_mul (g g' : HNNExtension H A B ψ) : p (g * g') = p g + p g' := by simp [p]
theorem p_inv (g : HNNExtension H A B ψ) : p g⁻¹ = - p g := by simp [p]
@[simp] theorem p_of (h : H) : p (of h : HNNExtension H A B ψ) = 0 := by simp [p, lev]
@[simp] theorem p_t : p (t : HNNExtension H A B ψ) = -1 := by simp [p, lev]

/-- the vertices above level `m` -/
def Up (ψ : A ≃* B) (m : ℤ) : Set (HNNExtension H A B ψ) := {v | m < p v}

theorem notMem_Up {m : ℤ} {g : HNNExtension H A B ψ} : g ∉ Up ψ m ↔ p g ≤ m := by simp [Up]

theorem avoids_emb {b : κ → H} {C : Set (HNNExtension H A B ψ)} {g : HNNExtension H A B ψ}
    (h : ∀ x : H, g * of x ∉ C) (w : List (κ × Bool)) : Avoids (gen ψ b) C g (emb w) := by
  induction w generalizing g with
  | nil => simpa [Avoids] using h 1
  | cons x w ih =>
    refine ⟨by simpa using h 1, ?_⟩
    have := ih (g := g * of (letter b x)) fun y => by simpa [mul_assoc] using h (letter b x * y)
    rwa [← letter_some] at this

theorem avoids_emb_Up {b : κ → H} {m : ℤ} {g : HNNExtension H A B ψ}
    (h : p g ≤ m) (w : List (κ × Bool)) : Avoids (gen ψ b) (Up ψ m) g (emb w) :=
  avoids_emb (fun x => by rw [notMem_Up, p_mul, p_of]; simpa using h) w

/-- the data of the finite presentation -/
structure Setup (ψ : A ≃* B) (κ : Type) where
  b : κ → H
  R₀ : Set (List (κ × Bool))
  R : Set (List (Option κ × Bool))
  surj : ∀ h : H, ∃ w, value b w = h
  ker : ∀ w, value b w = 1 → FreeGroup.mk w ∈ Subgroup.normalClosure (FreeGroup.mk '' R₀)
  sub : ∀ r ∈ R₀, emb r ∈ R
  val : ∀ r ∈ R, value (gen ψ b) r = 1
  gens : ∀ x : A, x ∈ Subgroup.closure {x : A | ∃ u v, value b u = x ∧ value b v = ψ x ∧
    (none, false) :: (emb u ++ (none, true) :: emb (FreeGroup.invRev v)) ∈ R}

variable (S : Setup ψ κ)

theorem red_step_hom {C : Set (HNNExtension H A B ψ)} {g : HNNExtension H A B ψ}
    (h : ∀ x : H, g * of x ∉ C) {w w' : List (κ × Bool)} (hs : FreeGroup.Red w w') :
    Homotopic (gen ψ S.b) S.R C g (emb w) (emb w') := by
  induction hs with
  | refl => exact .refl _
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | @not u v x c =>
      have := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := C) (g := g) (emb u) (emb v)
        (some x, c) (by
          have := avoids_emb (b := S.b) (g := g * value (gen ψ S.b) (emb u)) (C := C)
            (fun y => by rw [value_emb, mul_assoc, ← map_mul]; exact h _) [(x, c), (x, !c)]
          simpa using this)
      simpa using this.symm

theorem free_hom {C : Set (HNNExtension H A B ψ)} {g : HNNExtension H A B ψ}
    (h : ∀ x : H, g * of x ∉ C) {w w' : List (κ × Bool)}
    (hs : FreeGroup.mk w = FreeGroup.mk w') :
    Homotopic (gen ψ S.b) S.R C g (emb w) (emb w') := by
  obtain ⟨u, h1, h2⟩ := FreeGroup.Red.exact.1 hs
  exact (red_step_hom S h h1).trans (red_step_hom S h h2).symm

/-- the elements of the free group whose paths are null-homotopic in each good coset -/
def nullSub (C : Set (HNNExtension H A B ψ)) : Subgroup (FreeGroup κ) where
  carrier := {x | ∀ w, FreeGroup.mk w = x → ∀ g : HNNExtension H A B ψ, (∀ x : H, g * of x ∉ C) →
    Homotopic (gen ψ S.b) S.R C g (emb w) []}
  one_mem' := fun w hw g hg => free_hom S hg (w' := []) (by rw [hw]; rfl)
  mul_mem' := by
    intro x y hx hy w hw g hg
    obtain ⟨u, rfl⟩ := Quot.exists_rep x
    obtain ⟨v, rfl⟩ := Quot.exists_rep y
    refine (free_hom S hg (w' := u ++ v) hw).trans ?_
    rw [emb_append]
    refine ((hx u rfl g hg).append_right (emb v)).trans ?_
    simpa using hy v rfl g hg
  inv_mem' := by
    intro x hx w hw g hg
    obtain ⟨u, rfl⟩ := Quot.exists_rep x
    have h1 : Homotopic (gen ψ S.b) S.R C g (emb w) (emb (FreeGroup.invRev u)) :=
      free_hom S hg hw
    refine h1.trans ?_
    have h2 := Homotopic.cancel' (a := gen ψ S.b) (R := S.R) (C := C) (g := g) (u := emb u)
      (by rw [invRev_emb]; exact avoids_emb hg _)
    refine Homotopic.trans ?_ h2.symm
    have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := g)
      (emb (FreeGroup.invRev u)) (w := emb u) (w' := [])
      (hx u rfl _ fun y => by rw [value_emb, mul_assoc, ← map_mul]; exact hg _)
    rw [invRev_emb]
    simpa using h3.symm

theorem nullSub_normal (C : Set (HNNExtension H A B ψ)) : (nullSub S C).Normal := by
  constructor
  intro x hx y w hw g hg
  obtain ⟨u, rfl⟩ := Quot.exists_rep x
  obtain ⟨v, rfl⟩ := Quot.exists_rep y
  have h1 : Homotopic (gen ψ S.b) S.R C g (emb w) (emb (v ++ (u ++ FreeGroup.invRev v))) :=
    free_hom S hg (by
      have e : FreeGroup.mk (v ++ (u ++ FreeGroup.invRev v)) =
          FreeGroup.mk v * FreeGroup.mk u * (FreeGroup.mk v)⁻¹ := by
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]
      rw [e]; exact hw)
  refine h1.trans ?_
  rw [emb_append, emb_append]
  have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := g)
      (emb v) ((hx u rfl (g * value (gen ψ S.b) (emb v)) fun y => by
        rw [value_emb, mul_assoc, ← map_mul]; exact hg _).append_right (emb (FreeGroup.invRev v)))
  refine h3.trans ?_
  have h2 := Homotopic.cancel (a := gen ψ S.b) (R := S.R) (C := C) (g := g) (u := emb v)
      (avoids_emb hg _)
  rw [invRev_emb] at h2
  simpa using h2.symm

/-- words in the generators of the base with the same value are homotopic within the coset -/
theorem base_hom {C : Set (HNNExtension H A B ψ)} {g : HNNExtension H A B ψ}
    (hg : ∀ x : H, g * of x ∉ C) {w w' : List (κ × Bool)} (h : value S.b w = value S.b w') :
    Homotopic (gen ψ S.b) S.R C g (emb w) (emb w') := by
  have key : ∀ w, value S.b w = 1 → ∀ g : HNNExtension H A B ψ, (∀ x : H, g * of x ∉ C) →
      Homotopic (gen ψ S.b) S.R C g (emb w) [] := by
    intro w hw
    have h1 := S.ker w hw
    have h2 : Subgroup.normalClosure (FreeGroup.mk '' S.R₀) ≤ nullSub S C := by
      have := nullSub_normal S C
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨r, hr, rfl⟩ w hw g hg
      refine (free_hom S hg hw).trans ?_
      have := Homotopic.cell (a := gen ψ S.b) (R := S.R) (C := C) (g := g) [] (emb r) []
        (S.sub r hr) (avoids_emb (fun y => by simpa using hg y) _)
      simpa using this.symm
    exact h2 h1 w rfl
  have h1 := key (w ++ FreeGroup.invRev w') (by simp [h]) g hg
  have h2 := h1.append_right (emb w')
  have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := g) (emb w)
    (Homotopic.cancel' (a := gen ψ S.b) (R := S.R) (C := C)
      (g := g * value (gen ψ S.b) (emb w)) (u := emb w')
      (by rw [invRev_emb, value_emb]
          exact avoids_emb (fun y => by rw [mul_assoc, ← map_mul]; exact hg _) _))
  rw [invRev_emb] at h3
  refine Homotopic.trans (by simpa using h3) (by simpa using h2)

theorem letter_none (b : κ → H) (c : Bool) :
    letter (gen ψ b) (none, c) = t ^ ((cond c (-1) 1 : ℤˣ) : ℤ) := by
  cases c <;> simp [letter, gen]

@[simp] theorem letter_up (b : κ → H) : letter (gen ψ b) (none, true) = t⁻¹ := rfl
@[simp] theorem letter_down (b : κ → H) : letter (gen ψ b) (none, false) = t := by
  simp [letter, gen]

theorem pinch_down (x : A) : ∃ u v, value S.b u = x ∧ value S.b v = ψ x ∧
    ∀ (g : HNNExtension H A B ψ) (m : ℤ), p g ≤ m →
      Homotopic (gen ψ S.b) S.R (Up ψ m) g ((none, false) :: (emb u ++ [(none, true)])) (emb v) := by
  have hx := S.gens x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, v, hu, hv, hr⟩ := hx
    refine ⟨u, v, hu, hv, fun g m hm => ?_⟩
    have hval := S.val _ hr
    have h1 := Homotopic.cell (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g) [] _ (emb v) hr (by
      have h0 : p (g * t : HNNExtension H A B ψ) ≤ m := by rw [p_mul, p_t]; omega
      simp only [value_nil, mul_one, Avoids, avoids_append, notMem_Up, letter_down, letter_up,
        value_emb]
      refine ⟨hm, avoids_emb_Up h0 _, ?_, avoids_emb_Up ?_ _⟩
      · rw [p_mul, p_of]; omega
      · rw [p_mul, p_mul, p_of, p_inv, p_t]; rw [p_mul, p_t] at h0; rw [p_mul, p_t]; omega)
    have h2 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g)
      ((none, false) :: (emb u ++ [(none, true)]))
      (Homotopic.cancel' (u := emb v) (by
        rw [invRev_emb]
        refine avoids_emb_Up ?_ _
        simp only [value_cons, value_append, value_emb, letter_up, letter_down, p_mul, p_t, p_of,
          value_nil, mul_one, p_inv]; omega))
    rw [invRev_emb] at h2
    refine Homotopic.trans (by simpa using h2) (by simpa using h1.symm)
  | one =>
    refine ⟨[], [], by simp, by simp, fun g m hm => ?_⟩
    have := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g) [] []
      (none, false) (by
        simp only [value_nil, mul_one, Avoids, notMem_Up, letter_down, Bool.not_false, letter_up,
          p_mul, p_t, p_inv]; omega)
    simpa using this.symm
  | mul x y _ _ hx hy =>
    obtain ⟨u, v, hu, hv, h⟩ := hx
    obtain ⟨u', v', hu', hv', h'⟩ := hy
    refine ⟨u ++ u', v ++ v', by simp [hu, hu'], by simp [hv, hv'], fun g m hm => ?_⟩
    have h1 := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g)
      ((none, false) :: emb u) (emb u' ++ [(none, true)]) (none, true) (by
        simp only [value_cons, value_emb, Avoids, notMem_Up, letter_down, Bool.not_true, letter_up,
          p_mul, p_t, p_inv, p_of]; omega)
    have h2 := (h g m hm).append_right ((none, false) :: (emb u' ++ [(none, true)]))
    have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g)
      (emb v) (h' (g * value (gen ψ S.b) (emb v)) m (by simpa [p_mul] using hm))
    refine Homotopic.trans (by simpa using h1) (Homotopic.trans (by simpa using h2) (by simpa using h3))
  | inv x _ hx =>
    obtain ⟨u, v, hu, hv, h⟩ := hx
    refine ⟨FreeGroup.invRev u, FreeGroup.invRev v, by simp [hu], by simp [hv], fun g m hm => ?_⟩
    have h1 := (h (g * (of (ψ x : H))⁻¹) m (by simpa [p_mul, p_inv] using hm)).symm.inv S.val
      (g' := g) (avoids_emb_Up (by simpa [p_mul, p_inv] using hm) _) (by simp [hv])
    have h2 := h1.symm
    rw [invRev_emb] at h2
    have e : FreeGroup.invRev ((none, false) :: (emb u ++ [(none, true)])) =
        (none, false) :: (emb (FreeGroup.invRev u) ++ [(none, true)]) := by
      rw [← invRev_emb]; simp [FreeGroup.invRev]
    rwa [e] at h2

/-- the exponent of Mathlib's stable letter -/
def sg (c : Bool) : ℤˣ := cond c (-1) 1

/-- the word has a pinch -/
def Pinch (A B : Subgroup H) (b : κ → H) (w : List (Option κ × Bool)) : Prop :=
  ∃ u c h v, w = u ++ (none, c) :: (emb h ++ (none, !c) :: v) ∧ value b h ∈ toSubgroup A B (sg c)

theorem parse (b : κ → H) (w : List (Option κ × Bool)) :
    Pinch A B b w ∨ ∃ (h₀ : List (κ × Bool)) (rw : NormalWord.ReducedWord H A B),
      rw.head = value b h₀ ∧ rw.prod ψ = value (gen ψ b) w ∧
      ((w = emb h₀ ∧ rw.toList = []) ∨
        ∃ c v y l, w = emb h₀ ++ (none, c) :: v ∧ rw.toList = (sg c, y) :: l) := by
  induction w with
  | nil => exact Or.inr ⟨[], ⟨1, [], List.isChain_nil⟩, by simp, by simp [NormalWord.ReducedWord.prod], Or.inl (by simp)⟩
  | cons x w ih =>
    rcases ih with ⟨u, c, h, v, hw, hh⟩ | ⟨h₀, rw, h1, h2, h3⟩
    · exact Or.inl ⟨x :: u, c, h, v, by simp [hw], hh⟩
    · rcases x with ⟨_ | i, c⟩
      · rcases h3 with ⟨hw, hl⟩ | ⟨c', v, y, l, hw, hl⟩
        · refine Or.inr ⟨[], ⟨1, [(sg c, rw.head)], by simp⟩, by simp, ?_, Or.inr ⟨c, w, rw.head, [], by simp, rfl⟩⟩
          rw [value_cons, ← h2, letter_none]
          simp [NormalWord.ReducedWord.prod, hl, sg]
        · by_cases hc : rw.head ∈ toSubgroup A B (sg c) → sg c = sg c'
          · refine Or.inr ⟨[], ⟨1, (sg c, rw.head) :: rw.toList, ?_⟩, by simp, ?_,
              Or.inr ⟨c, w, rw.head, rw.toList, by simp, rfl⟩⟩
            · have := rw.chain
              rw [hl] at this ⊢
              rw [List.isChain_cons_cons]
              exact ⟨hc, this⟩
            · rw [value_cons, ← h2, letter_none]
              simp [NormalWord.ReducedWord.prod, sg, mul_assoc]
          · push Not at hc
            left
            have : c' = !c := by
              have := hc.2
              cases c <;> cases c' <;> simp_all
            subst this
            exact ⟨[], c, h₀, v, by simp [hw], by rw [← h1]; exact hc.1⟩
      · right
        refine ⟨(i, c) :: h₀, ⟨letter b (i, c) * rw.head, rw.toList, rw.chain⟩, by simp [h1], ?_, ?_⟩
        · have := letter_some (ψ := ψ) b (i, c)
          simp only at this
          rw [value_cons, ← h2, this]
          simp [NormalWord.ReducedWord.prod, mul_assoc]
        · rcases h3 with ⟨hw, hl⟩ | ⟨c', v, y, l, hw, hl⟩
          · exact Or.inl ⟨by simp [hw], hl⟩
          · exact Or.inr ⟨c', v, y, l, by simp [hw], hl⟩

/-- Britton's lemma for words -/
theorem britton (b : κ → H) (w : List (Option κ × Bool)) (hw : value (gen ψ b) w = 1) :
    Pinch A B b w ∨ ∃ h₀, w = emb h₀ ∧ value b h₀ = 1 := by
  rcases parse (ψ := ψ) (A := A) (B := B) b w with h | ⟨h₀, rw, h1, h2, h3⟩
  · exact Or.inl h
  · right
    have h4 := ReducedWord.toList_eq_nil_of_mem_of_range ψ rw (by rw [h2, hw]; exact one_mem _)
    rcases h3 with ⟨hw', hl⟩ | ⟨c', v, y, l, hw', hl⟩
    · refine ⟨h₀, hw', ?_⟩
      apply of_injective (φ := ψ)
      rw [← value_emb, ← hw', hw, map_one]
    · rw [hl] at h4; simp at h4

theorem pinch_hom (c : Bool) (h : List (κ × Bool)) (hh : value S.b h ∈ toSubgroup A B (sg c)) :
    ∃ k, ∀ (g : HNNExtension H A B ψ) (m : ℤ),
      Avoids (gen ψ S.b) (Up ψ m) g ((none, c) :: (emb h ++ [(none, !c)])) →
      Homotopic (gen ψ S.b) S.R (Up ψ m) g ((none, c) :: (emb h ++ [(none, !c)])) (emb k) := by
  have good : ∀ (g : HNNExtension H A B ψ) (m : ℤ), p g ≤ m → ∀ x : H, g * of x ∉ Up ψ m :=
    fun g m hm x => by rw [notMem_Up, p_mul, p_of]; simpa using hm
  cases c with
  | false =>
    obtain ⟨u, v, hu, hv, hp⟩ := pinch_down S ⟨value S.b h, by simpa [sg] using hh⟩
    refine ⟨v, fun g m ha => ?_⟩
    have h1 := ha.start
    have h2 := ha.2.start
    rw [notMem_Up] at h1 h2
    have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g)
      [(none, false)] ((base_hom S (g := g * value (gen ψ S.b) [(none, false)])
        (good _ m (by simpa using h2)) hu.symm).append_right [(none, true)])
    exact Homotopic.trans (by simpa using h3) (hp g m h1)
  | true =>
    obtain ⟨u, v, hu, hv, hp⟩ := pinch_down S (ψ.symm ⟨value S.b h, by simpa [sg] using hh⟩)
    refine ⟨u, fun g m ha => ?_⟩
    have h1 := ha.start
    have h2 := ha.2.start
    rw [notMem_Up] at h1 h2
    have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g)
      [(none, true)] ((base_hom S (g := g * value (gen ψ S.b) [(none, true)])
        (good _ m (by simpa using h2)) (w := h) (w' := v) (by simp [hv])).append_right [(none, false)])
    have h4 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g)
      [(none, true)] ((hp (g * value (gen ψ S.b) [(none, true)]) m
        (by simpa using h2)).append_right [(none, false)])
    have h5 := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g) []
      (emb u ++ [(none, true), (none, false)]) (none, true) (by
        simp only [letter_up, p_mul, p_inv, p_t] at h2
        simp only [value_nil, mul_one, Avoids, notMem_Up, letter_down, Bool.not_true, letter_up,
          p_mul, p_t, p_inv]; omega)
    have h6 := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g) (emb u)
      [] (none, true) (by
        simp only [letter_up, p_mul, p_inv, p_t] at h2
        simp only [value_emb, Avoids, notMem_Up, letter_down, Bool.not_true, letter_up,
          p_mul, p_t, p_inv, p_of]; omega)
    refine Homotopic.trans (by simpa using h3) (Homotopic.trans (by simpa using h4.symm)
      (Homotopic.trans (by simpa using h5.symm) (by simpa using h6.symm)))

/-- the number of stable letters -/
def nst (w : List (Option κ × Bool)) : ℕ := (w.filter fun x => x.1.isNone).length

theorem nst_append (u v : List (Option κ × Bool)) : nst (u ++ v) = nst u + nst v := by simp [nst]
theorem nst_emb (w : List (κ × Bool)) : nst (emb w) = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => simpa [nst] using ih
theorem nst_none (c : Bool) (w : List (Option κ × Bool)) : nst ((none, c) :: w) = nst w + 1 := by
  simp [nst]

/-- the lower part is simply connected -/
theorem lower_null (n : ℕ) : ∀ (w : List (Option κ × Bool)), nst w = n →
    ∀ (g : HNNExtension H A B ψ) (m : ℤ), value (gen ψ S.b) w = 1 →
    Avoids (gen ψ S.b) (Up ψ m) g w → Homotopic (gen ψ S.b) S.R (Up ψ m) g w [] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn g m hw ha
    rcases britton S.b w hw with ⟨u, c, h, v, rfl, hh⟩ | ⟨h₀, rfl, h0⟩
    · obtain ⟨k, hk⟩ := pinch_hom S c h hh
      have e : u ++ (none, c) :: (emb h ++ (none, !c) :: v) =
        u ++ (((none, c) :: (emb h ++ [(none, !c)])) ++ v) := by simp
      have ha' := ha
      rw [e, avoids_append, avoids_append] at ha'
      have h1 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g) u
        ((hk _ m ha'.2.1).append_right v)
      rw [← e] at h1
      refine h1.trans (ih (nst (u ++ (emb k ++ v))) ?_ _ rfl g m ?_ ?_)
      · subst hn
        simp only [nst_append, nst_emb, nst_none]; omega
      · rw [← h1.value_eq S.val]; exact hw
      · exact (h1.avoids_iff S.val).1 ha
    · have := base_hom S (C := Up ψ m) (g := g)
        (fun x => by rw [notMem_Up, p_mul, p_of]; simpa using notMem_Up.1 ha.start)
        (w := h₀) (w' := []) (by simpa using h0)
      simpa using this

theorem lower_hom {w w' : List (Option κ × Bool)} {g : HNNExtension H A B ψ} {m : ℤ}
    (h : value (gen ψ S.b) w = value (gen ψ S.b) w') (ha : Avoids (gen ψ S.b) (Up ψ m) g w)
    (ha' : Avoids (gen ψ S.b) (Up ψ m) g w') :
    Homotopic (gen ψ S.b) S.R (Up ψ m) g w w' := by
  have h0 := ha'.inv
  rw [← h] at h0
  have h1 := lower_null S _ (w ++ FreeGroup.invRev w') rfl g m (by simp [h])
    (by rw [avoids_append]; exact ⟨ha, h0⟩)
  have h2 := h1.append_right w'
  have h3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := Up ψ m) (g := g) w
    (Homotopic.cancel' h0)
  exact Homotopic.trans (by simpa using h3) (by simpa using h2)

theorem any_hom {w w' : List (Option κ × Bool)}
    (h : value (gen ψ S.b) w = value (gen ψ S.b) w') (g : HNNExtension H A B ψ) :
    Homotopic (gen ψ S.b) S.R ∅ g w w' := by
  obtain ⟨m, hm⟩ := exists_level (a := gen ψ S.b) p g w
  obtain ⟨m', hm'⟩ := exists_level (a := gen ψ S.b) p g w'
  exact (lower_hom S h (hm (max m m') (le_max_left _ _))
    (hm' (max m m') (le_max_right _ _))).mono (Set.empty_subset _)

/-- two words with the same value are homotopic near the start -/
theorem near_hom {w w' : List (Option κ × Bool)}
    (h : value (gen ψ S.b) w = value (gen ψ S.b) w') :
    ∃ F : Set (HNNExtension H A B ψ), F.Finite ∧ ∀ (g) (C : Set (HNNExtension H A B ψ)),
      (∀ f ∈ F, g * f ∉ C) → Homotopic (gen ψ S.b) S.R C g w w' :=
  (any_hom S h 1).uniform

theorem surj_gen (g : HNNExtension H A B ψ) : ∃ w, value (gen ψ S.b) w = g := by
  induction g using HNNExtension.induction_on with
  | of h => obtain ⟨w, hw⟩ := S.surj h; exact ⟨emb w, by rw [value_emb, hw]⟩
  | t => exact ⟨[(none, false)], by simp⟩
  | mul x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp⟩
  | inv x hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨FreeGroup.invRev u, by simp⟩

theorem isPresentation : IsPresentation (gen ψ S.b) S.R := by
  constructor
  · intro g
    obtain ⟨w, hw⟩ := surj_gen S g
    exact ⟨FreeGroup.mk w, by rw [value_eq_lift, hw]⟩
  · apply le_antisymm
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, value_eq_lift, S.val r hr]
    · intro x hx
      obtain ⟨w, rfl⟩ := Quot.exists_rep x
      have hx : value (gen ψ S.b) w = 1 := by
        rw [← value_eq_lift]; exact hx
      have := (any_hom S (w := w) (w' := []) (by simpa using hx) 1).mem_normalClosure
      exact (QuotientGroup.eq_one_iff _).1 (this.trans rfl)
theorem collect {α X : Type} [Finite α] {Q : α → Set X → Prop}
    (h : ∀ i, ∃ F : Set X, F.Finite ∧ Q i F) :
    ∃ F : Set X, F.Finite ∧ ∀ i, ∃ F' ⊆ F, Q i F' := by
  choose F hF hQ using h
  exact ⟨⋃ i, F i, Set.finite_iUnion hF, fun i => ⟨F i, Set.subset_iUnion F i, hQ i⟩⟩

/-- one step of sliding a horizontal path upward -/
def Slides (F : Set (HNNExtension H A B ψ)) : Prop :=
  F.Finite ∧ 1 ∈ F ∧ t⁻¹ ∈ F ∧ ∀ τ : List (κ × Bool), ∃ (τ' : List (κ × Bool))
    (k : List (Option κ × Bool)),
    of (value S.b τ) = t⁻¹ * of (value S.b τ') * value (gen ψ S.b) k ∧
    ∀ g : HNNExtension H A B ψ,
      Avoids (gen ψ S.b) (Up ψ (p g + 1)) (g * (t⁻¹ * of (value S.b τ'))) k ∧
      ∀ C : Set (HNNExtension H A B ψ),
        (g * of (value S.b τ) ∉ Nb F C →
          Avoids (gen ψ S.b) C (g * (t⁻¹ * of (value S.b τ'))) k) ∧
        (Avoids (gen ψ S.b) (Nb F C) g (emb τ) →
          Homotopic (gen ψ S.b) S.R C g (emb τ) ((none, true) :: (emb τ' ++ k)))

theorem exists_slides [Finite κ] [hA : A.FiniteIndex] : ∃ F, Slides S F := by
  classical
  have : Finite (H ⧸ A) := Subgroup.finite_quotient_of_finiteIndex
  have hc : ∀ h : H, ∃ q : H ⧸ A, h * q.out ∈ A := fun h => by
    refine ⟨QuotientGroup.mk h⁻¹, ?_⟩
    have := (QuotientGroup.eq (s := A) (a := h⁻¹) (b := (QuotientGroup.mk h⁻¹ : H ⧸ A).out)).1
      (by rw [QuotientGroup.out_eq'])
    simpa using this
  choose cw hcw using fun q : H ⧸ A => S.surj (q.out)⁻¹
  let k : H ⧸ A → List (Option κ × Bool) := fun q => (none, false) :: emb (cw q)
  have hk : ∀ q, value (gen ψ S.b) (k q) = t * of (q.out)⁻¹ := fun q => by
    simp only [k, value_cons, letter_down, value_emb, hcw]
  have hk' : ∀ q, k q = (none, false) :: emb (cw q) := fun q => rfl
  clear_value k
  -- vertices of `k q` from the end
  have h1 : ∀ q : H ⧸ A, ∃ F : Set (HNNExtension H A B ψ), F.Finite ∧ ∀ e C, (∀ f ∈ F, e * f ∉ C) →
      Avoids (gen ψ S.b) C (e * (value (gen ψ S.b) (k q))⁻¹) (k q) := fun q => by
    obtain ⟨F, hF, h⟩ := exists_verts (a := gen ψ S.b) (k q)
    exact ⟨(fun f => (value (gen ψ S.b) (k q))⁻¹ * f) '' F, hF.image _, fun e C h' =>
      h _ _ fun f hf => by simpa [mul_assoc] using h' _ ⟨f, hf, rfl⟩⟩
  have h2 : ∀ i : (H ⧸ A) × (κ × Bool) × (H ⧸ A), ∃ F : Set (HNNExtension H A B ψ), F.Finite ∧
      ((i.1.out)⁻¹ * letter S.b i.2.1 * i.2.2.out ∈ A → ∃ u : List (κ × Bool),
        value (gen ψ S.b) (emb u ++ k i.2.2) =
          value (gen ψ S.b) (k i.1 ++ [(some i.2.1.1, i.2.1.2)]) ∧
        ∀ e C, (∀ f ∈ F, e * f ∉ C) →
          Homotopic (gen ψ S.b) S.R C (e * (value (gen ψ S.b) (k i.1))⁻¹)
            (k i.1 ++ [(some i.2.1.1, i.2.1.2)]) (emb u ++ k i.2.2)) := by
    rintro ⟨q, x, q'⟩
    by_cases hx : (q.out)⁻¹ * letter S.b x * q'.out ∈ A
    · obtain ⟨u, hu⟩ := S.surj (ψ ⟨_, hx⟩)
      have e1 : value (gen ψ S.b) (emb u ++ k q') =
          value (gen ψ S.b) (k q ++ [(some x.1, x.2)]) := by
        rw [value_append, value_append, hk, hk, value_emb, hu, value_cons, letter_some, value_nil,
          ← mul_assoc, ← t_mul_of]
        simp only [map_mul, map_inv]
        group
      obtain ⟨F, hF, h⟩ := near_hom S e1.symm
      refine ⟨(fun f => (value (gen ψ S.b) (k q))⁻¹ * f) '' F, hF.image _, fun _ =>
        ⟨u, e1, fun e C h' => h _ _ fun f hf => by simpa [mul_assoc] using h' _ ⟨f, hf, rfl⟩⟩⟩
    · exact ⟨∅, Set.finite_empty, fun h => absurd h hx⟩
  obtain ⟨q₀, hq₀⟩ := hc 1
  obtain ⟨u₀, hu₀⟩ := S.surj (ψ ⟨_, hq₀⟩)
  have e0 : value (gen ψ S.b) [] = value (gen ψ S.b) ((none, true) :: (emb u₀ ++ k q₀)) := by
    rw [value_cons, value_append, hk, value_emb, hu₀, letter_up]
    have := t_mul_of (φ := ψ) ⟨_, hq₀⟩
    rw [← mul_assoc (of _) t, ← this]
    simp
  obtain ⟨F₀, hF₀, h0⟩ := near_hom S e0
  obtain ⟨F₁, hF₁, h1⟩ := collect h1
  obtain ⟨F₂, hF₂, h2⟩ := collect h2
  refine ⟨insert 1 (insert t⁻¹ (F₀ ∪ (F₁ ∪ F₂))), ((hF₀.union (hF₁.union hF₂)).insert _).insert _,
    by simp, by simp, ?_⟩
  have sub0 : F₀ ⊆ insert 1 (insert t⁻¹ (F₀ ∪ (F₁ ∪ F₂))) := fun x hx => by simp [hx]
  have sub1 : F₁ ⊆ insert 1 (insert t⁻¹ (F₀ ∪ (F₁ ∪ F₂))) := fun x hx => by simp [hx]
  have sub2 : F₂ ⊆ insert 1 (insert t⁻¹ (F₀ ∪ (F₁ ∪ F₂))) := fun x hx => by simp [hx]
  generalize insert 1 (insert t⁻¹ (F₀ ∪ (F₁ ∪ F₂))) = F at sub0 sub1 sub2
  have key : ∀ τ : List (κ × Bool), ∃ (τ' : List (κ × Bool)) (q : H ⧸ A),
      value S.b τ * q.out ∈ A ∧
      of (value S.b τ) = t⁻¹ * of (value S.b τ') * value (gen ψ S.b) (k q) ∧
      ∀ (g : HNNExtension H A B ψ) (C : Set (HNNExtension H A B ψ)),
        (Avoids (gen ψ S.b) (Nb F C) g (emb τ) →
          Homotopic (gen ψ S.b) S.R C g (emb τ) ((none, true) :: (emb τ' ++ k q))) := by
    intro τ
    induction τ using List.reverseRecOn with
    | nil =>
      refine ⟨u₀, q₀, by simpa using hq₀, ?_, fun g C h => ?_⟩
      · have := e0
        rw [value_cons, value_append, value_emb, letter_up] at this
        simpa [mul_assoc] using this
      · have h := h.start
        rw [notMem_Nb] at h
        exact h0 g C fun f hf => h f (sub0 hf)
    | append_singleton τ x ih =>
      obtain ⟨τ', q, hq, hv, ih⟩ := ih
      obtain ⟨q', hq'⟩ := hc (value S.b (τ ++ [x]))
      obtain ⟨F', hF', h2⟩ := h2 (q, x, q')
      obtain ⟨u, hu, h2⟩ := h2 (by
        have := A.mul_mem (A.inv_mem hq) hq'
        simpa [mul_assoc] using this)
      refine ⟨τ' ++ u, q', hq', ?_, fun g C h => ?_⟩
      · have e1 : value (gen ψ S.b) (emb u ++ k q') =
          value (gen ψ S.b) (k q ++ [(some x.1, x.2)]) := hu
        rw [value_append, value_append, value_emb, value_cons, letter_some, value_nil, mul_one] at e1
        rw [value_append, map_mul, hv, value_append, map_mul, value_cons, value_nil, mul_one]
        simp only [mul_assoc]
        rw [e1]
      · rw [emb_append, avoids_append] at h
        have h3 := h.1.stop
        rw [notMem_Nb, value_emb] at h3
        have h4 := (ih g C h.1).append_right (emb [x])
        have h5 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := g)
          ((none, true) :: emb τ') (w := k q ++ [(some x.1, x.2)]) (w' := emb u ++ k q') (by
            have := h2 (g * of (value S.b τ)) C fun f hf => h3 f (sub2 (hF' hf))
            have e : g * of (value S.b τ) * (value (gen ψ S.b) (k q))⁻¹ =
                g * value (gen ψ S.b) ((none, true) :: emb τ') := by
              rw [hv, value_cons, value_emb, letter_up]; group
            rwa [e] at this)
        refine Homotopic.trans (by simpa using h4) (by simpa using h5)
  intro τ
  obtain ⟨τ', q, -, hv, h⟩ := key τ
  refine ⟨τ', k q, hv, fun g => ⟨?_, fun C => ⟨fun h' => ?_, h g C⟩⟩⟩
  · rw [hk']
    refine ⟨?_, avoids_emb_Up ?_ _⟩
    · rw [notMem_Up]; simp [p_mul, p_inv]
    · rw [letter_down]; simp [p_mul, p_inv]
  · obtain ⟨F', hF', h1⟩ := h1 q
    rw [notMem_Nb] at h'
    have := h1 (g * of (value S.b τ)) C fun f hf => h' f (sub1 (hF' hf))
    have e : g * of (value S.b τ) * (value (gen ψ S.b) (k q))⁻¹ =
        g * (t⁻¹ * of (value S.b τ')) := by
      rw [hv]; group
    rwa [e] at this

theorem good_of_slide {F C E : Set (HNNExtension H A B ψ)} (h1 : 1 ∈ F) (hs : t⁻¹ ∈ F)
    {g : HNNExtension H A B ψ}
    {τ τ' : List (κ × Bool)} {k : List (Option κ × Bool)}
    (hh : Homotopic (gen ψ S.b) S.R C g (emb τ) ((none, true) :: (emb τ' ++ k)))
    (hg : g ∉ Nb F E) (hk : Avoids (gen ψ S.b) E (g * (t⁻¹ * of (value S.b τ'))) k)
    (h : Good (gen ψ S.b) S.R C E (g * t⁻¹) (emb τ')) :
    Good (gen ψ S.b) S.R C E g (emb τ) := by
  rw [notMem_Nb] at hg
  refine Good.of_homotopic hh ?_
  have := Good.append (a := gen ψ S.b) S.val (C := C) (E := E) (g := g) (u := [(none, true)])
    (v := emb τ' ++ k)
    (Good.of_avoids (by simpa [Avoids] using ⟨by simpa using hg 1 h1, hg _ hs⟩)) (by
      refine Good.append S.val (by simpa using h) (Good.of_avoids ?_)
      simpa [mul_assoc] using hk)
  simpa using this

theorem exists_ub {C : Set (HNNExtension H A B ψ)} (hC : C.Finite) : ∃ b : ℤ, ∀ c ∈ C, p c < b := by
  obtain ⟨b, hb⟩ := (hC.image p).bddAbove
  exact ⟨b + 1, fun c hc => by have := hb ⟨c, hc, rfl⟩; omega⟩

theorem exists_lb {C : Set (HNNExtension H A B ψ)} (hC : C.Finite) : ∃ b : ℤ, ∀ c ∈ C, b < p c := by
  obtain ⟨b, hb⟩ := (hC.image p).bddBelow
  exact ⟨b - 1, fun c hc => by have := hb ⟨c, hc, rfl⟩; omega⟩

theorem avoids_emb_level {C : Set (HNNExtension H A B ψ)} {g : HNNExtension H A B ψ}
    (h : ∀ c ∈ C, p c ≠ p g) (τ : List (κ × Bool)) : Avoids (gen ψ S.b) C g (emb τ) :=
  avoids_emb (fun x hx => h _ hx (by simp [p_mul])) τ

/-- horizontal paths above `C` with far endpoints -/
theorem high_top {F : Set (HNNExtension H A B ψ)} (hF : Slides S F)
    {C : Set (HNNExtension H A B ψ)} {b : ℤ}
    (hb : ∀ c ∈ Nb F C, p c < b) {E : Set (HNNExtension H A B ψ)} (hE : E.Finite) {T : ℤ}
    (hT : ∀ e ∈ E, p e < T) (n : ℕ) :
    ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧ ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      b ≤ p g → T - n ≤ p g → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ) := by
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
  induction n with
  | zero =>
    exact ⟨∅, Set.finite_empty, fun g τ _ h _ _ => Good.of_avoids
      (avoids_emb_level S (fun c hc => by have := hT c hc; simp at h; omega) τ)⟩
  | succ n ih =>
    obtain ⟨E₁, hE₁, ih⟩ := ih
    refine ⟨Nb F (E ∪ E₁), Nb_finite hF1 (hE.union hE₁), fun g τ h1 h2 h3 h4 => ?_⟩
    obtain ⟨τ', k, hv, hs⟩ := hF4 τ
    obtain ⟨-, hs⟩ := hs g
    have h5 := (hs C).2 (avoids_emb_level S (fun c hc => by have := hb c hc; omega) τ)
    have h6 := avoids_union.1 ((hs (E ∪ E₁)).1 h4)
    refine good_of_slide S hF2 hF3 h5 (fun h => h3 (Nb_mono Set.subset_union_left h)) h6.1 ?_
    have hp : p (g * t⁻¹) = p g + 1 := by simp [p_mul, p_inv]
    refine ih _ _ (by omega) (by rw [hp]; push_cast at h2; omega) ?_ ?_
    · rw [notMem_Nb] at h3
      exact fun h => h3 _ hF3 (Or.inr h)
    · rw [mul_assoc]; exact h6.2.start

/-- horizontal paths at levels at least `b - i` with far endpoints, far from `C` -/
theorem high {F : Set (HNNExtension H A B ψ)} (hF : Slides S F)
    {C : Set (HNNExtension H A B ψ)} (hC : C.Finite) {b : ℤ}
    (hb : ∀ c ∈ Nb F C, p c < b) (i : ℕ) :
    ∃ D : Set (HNNExtension H A B ψ), D.Finite ∧ ∀ E : Set (HNNExtension H A B ψ), E.Finite →
      ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      b - i ≤ p g → Avoids (gen ψ S.b) D g (emb τ) → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ) := by
  induction i with
  | zero =>
    refine ⟨∅, Set.finite_empty, fun E hE => ?_⟩
    obtain ⟨T, hT⟩ := exists_ub hE
    obtain ⟨E', hE', h⟩ := high_top S hF hb hE hT (T - b).toNat
    refine ⟨E', hE', fun g τ h1 _ h2 h3 => h g τ (by simpa using h1) ?_ h2 h3⟩
    simp at h1; omega
  | succ i ih =>
    obtain ⟨D, hD, ih⟩ := ih
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
    refine ⟨Nb F (C ∪ D), Nb_finite hF1 (hC.union hD), fun E hE => ?_⟩
    obtain ⟨E₁, hE₁, ih⟩ := ih E hE
    refine ⟨Nb F (E ∪ E₁), Nb_finite hF1 (hE.union hE₁), fun g τ h1 h2 h3 h4 => ?_⟩
    obtain ⟨τ', k, hv, hs⟩ := hF4 τ
    obtain ⟨-, hs⟩ := hs g
    have h5 := (hs (C ∪ D)).2 h2
    have h6 := avoids_union.1 ((hs (E ∪ E₁)).1 h4)
    refine good_of_slide S hF2 hF3 (h5.mono Set.subset_union_left)
      (fun h => h3 (Nb_mono Set.subset_union_left h)) h6.1 ?_
    have hp : p (g * t⁻¹) = p g + 1 := by simp [p_mul, p_inv]
    have h7 := (avoids_union.1 ((h5.avoids_iff S.val).1 (h2.mono (subset_Nb hF2 _)))).2.2
    rw [avoids_append] at h7
    refine ih _ _ (by rw [hp]; push_cast at h1; omega) (by simpa using h7.1) ?_ ?_
    · rw [notMem_Nb] at h3
      exact fun h => h3 _ hF3 (Or.inr h)
    · rw [mul_assoc]; exact h6.2.start

/-- the boundary of `D` in the horizontal direction -/
def Bdy (b : κ → H) (D : Set (HNNExtension H A B ψ)) : Set (HNNExtension H A B ψ) :=
  {v | ∃ x : κ × Bool, v * of (letter b x) ∈ D}

theorem Bdy_finite [Finite κ] (b : κ → H) {D : Set (HNNExtension H A B ψ)} (hD : D.Finite) :
    (Bdy b D).Finite := by
  have : Bdy b D = ⋃ x : κ × Bool, (fun v => v * of (letter b x)) ⁻¹' D := by
    ext v; simp [Bdy]
  rw [this]
  exact Set.finite_iUnion fun x => hD.preimage (mul_left_injective _).injOn

theorem reach {D : Set (HNNExtension H A B ψ)} (τ : List (κ × Bool)) :
    ∀ g : HNNExtension H A B ψ, g ∉ D → g * of (value S.b τ) ∈ D →
      ∃ τ₁, Avoids (gen ψ S.b) D g (emb τ₁) ∧ g * of (value S.b τ₁) ∈ Bdy S.b D := by
  induction τ with
  | nil => intro g h h'; exact absurd (by simpa using h') h
  | cons x τ ih =>
    intro g h h'
    by_cases hx : g * of (letter S.b x) ∈ D
    · exact ⟨[], h, x, by simpa using hx⟩
    · obtain ⟨τ₁, h1, h2⟩ := ih _ hx (by simpa [mul_assoc] using h')
      exact ⟨x :: τ₁, ⟨h, by rw [letter_some]; exact h1⟩, by simpa [mul_assoc] using h2⟩

/-- joined by a horizontal path outside `D` -/
def HC (D : Set (HNNExtension H A B ψ)) (x y : HNNExtension H A B ψ) : Prop :=
  ∃ τ : List (κ × Bool), x * of (value S.b τ) = y ∧ Avoids (gen ψ S.b) D x (emb τ)

theorem HC.symm {D : Set (HNNExtension H A B ψ)} {x y : HNNExtension H A B ψ} (h : HC S D x y) :
    HC S D y x := by
  obtain ⟨τ, rfl, h⟩ := h
  have := h.inv
  rw [invRev_emb, value_emb] at this
  exact ⟨FreeGroup.invRev τ, by simp, this⟩

theorem HC.trans {D : Set (HNNExtension H A B ψ)} {x y z : HNNExtension H A B ψ}
    (h : HC S D x y) (h' : HC S D y z) : HC S D x z := by
  obtain ⟨τ, rfl, h⟩ := h
  obtain ⟨τ', rfl, h'⟩ := h'
  exact ⟨τ ++ τ', by simp [mul_assoc], by rw [emb_append, avoids_append, value_emb]; exact ⟨h, h'⟩⟩

theorem escape [Finite κ] [Infinite H] {D : Set (HNNExtension H A B ψ)} (hD : D.Finite) :
    ∃ D' : Set (HNNExtension H A B ψ), D'.Finite ∧ ∀ g ∉ D', ∀ E : Set (HNNExtension H A B ψ),
      E.Finite → ∃ τ, Avoids (gen ψ S.b) D g (emb τ) ∧ g * of (value S.b τ) ∉ E := by
  classical
  refine ⟨D ∪ ⋃ n ∈ Bdy S.b D, (if {y | HC S D n y}.Finite then {y | HC S D n y} else ∅), ?_, ?_⟩
  · refine hD.union ((Bdy_finite S.b hD).biUnion fun n _ => ?_)
    split_ifs with h
    · exact h
    · exact Set.finite_empty
  · intro g hg E hE
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hg
    obtain ⟨hg, hg'⟩ := hg
    by_cases h : ∃ x : H, g * of x ∈ D
    · obtain ⟨x, hx⟩ := h
      obtain ⟨w, rfl⟩ := S.surj x
      obtain ⟨τ₁, h1, h2⟩ := reach S w g hg hx
      have h3 : HC S D g (g * of (value S.b τ₁)) := ⟨τ₁, rfl, h1⟩
      have h4 := hg' _ h2
      split_ifs at h4 with h5
      · exact absurd h3.symm h4
      · obtain ⟨y, hy, hyE⟩ := Set.Infinite.exists_notMem_finite h5 hE
        obtain ⟨τ, h6, h7⟩ := h3.trans S hy
        exact ⟨τ, h7, by rwa [h6]⟩
    · push Not at h
      have h5 : (Set.range fun x : H => g * (of x : HNNExtension H A B ψ)).Infinite :=
        Set.infinite_range_of_injective ((mul_right_injective g).comp (of_injective (φ := ψ)))
      obtain ⟨_, ⟨x, rfl⟩, hyE⟩ := h5.exists_notMem_finite hE
      obtain ⟨w, rfl⟩ := S.surj x
      exact ⟨w, avoids_emb h w, hyE⟩

/-- joined by a path outside `D` in the levels at most `m` -/
def LC (m : ℤ) (D : Set (HNNExtension H A B ψ)) (x y : HNNExtension H A B ψ) : Prop :=
  ∃ w, x * value (gen ψ S.b) w = y ∧ Avoids (gen ψ S.b) D x w ∧ Avoids (gen ψ S.b) (Up ψ m) x w

/-- the critical level just below `C` -/
theorem mid [Finite κ] {C D₁ : Set (HNNExtension H A B ψ)} (hD₁ : D₁.Finite) {m : ℤ} (hm : C ⊆ Up ψ m)
    (hi : ∀ E : Set (HNNExtension H A B ψ), E.Finite → ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      m ≤ p g → Avoids (gen ψ S.b) D₁ g (emb τ) → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ)) :
    ∃ D₂ : Set (HNNExtension H A B ψ), D₂.Finite ∧ D₁ ⊆ D₂ ∧
      ∀ E : Set (HNNExtension H A B ψ), E.Finite → ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      p g = m → LC S m D₂ g (g * of (value S.b τ)) → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ) := by
  have h0 : ∀ n n' : HNNExtension H A B ψ, ∃ E₀ : Set (HNNExtension H A B ψ), E₀.Finite ∧
      ((∀ E : Set (HNNExtension H A B ψ), E.Finite → ∃ w l, HC S D₁ n w ∧ HC S D₁ l n' ∧
        LC S m E w l) ∨ ∀ w l, HC S D₁ n w → HC S D₁ l n' → ¬ LC S m E₀ w l) := by
    intro n n'
    by_cases h : ∀ E : Set (HNNExtension H A B ψ), E.Finite → ∃ w l, HC S D₁ n w ∧ HC S D₁ l n' ∧
        LC S m E w l
    · exact ⟨∅, Set.finite_empty, Or.inl h⟩
    · push Not at h
      obtain ⟨E, hE, h⟩ := h
      exact ⟨E, hE, Or.inr h⟩
  choose E₀ hE₀ h0 using h0
  refine ⟨D₁ ∪ ⋃ n ∈ Bdy S.b D₁, ⋃ n' ∈ Bdy S.b D₁, E₀ n n', ?_, Set.subset_union_left, ?_⟩
  · exact hD₁.union ((Bdy_finite S.b hD₁).biUnion fun n _ =>
      (Bdy_finite S.b hD₁).biUnion fun n' _ => hE₀ n n')
  · intro E hE
    obtain ⟨E', hE', hi⟩ := hi E hE
    refine ⟨E', hE', fun g τ hg hlc h1 h2 => ?_⟩
    obtain ⟨w₀, hw₀, ha₀, ha₁⟩ := hlc
    by_cases h : ∃ x : H, g * of x ∈ D₁
    · obtain ⟨x, hx⟩ := h
      obtain ⟨w, rfl⟩ := S.surj x
      obtain ⟨w', hw'⟩ := S.surj ((value S.b τ)⁻¹ * value S.b w)
      have hs := ha₀.start
      have ht := ha₀.stop
      rw [hw₀] at ht
      obtain ⟨τ₁, h3, h4⟩ := reach S w g (fun h => hs (Or.inl h)) hx
      obtain ⟨τ₂, h5, h6⟩ := reach S w' (g * of (value S.b τ)) (fun h => ht (Or.inl h))
        (by rw [hw', mul_assoc, ← map_mul]; simpa using hx)
      have hc1 : HC S D₁ g (g * of (value S.b τ₁)) := ⟨τ₁, rfl, h3⟩
      have hc2 : HC S D₁ (g * of (value S.b τ))
        (g * of (value S.b τ) * of (value S.b τ₂)) := ⟨τ₂, rfl, h5⟩
      rcases h0 _ _ with h7 | h7
      · obtain ⟨w, l, hw, hl, μ, hμ, hμ1, hμ2⟩ := h7 (E ∪ E') (hE.union hE')
        rw [avoids_union] at hμ1
        obtain ⟨σ₁, hσ₁, hσ₁'⟩ := hc1.trans S hw
        obtain ⟨σ₂, hσ₂, hσ₂'⟩ := hl.trans S hc2.symm
        have hpl : p l = m := by
          have := congrArg p hσ₂
          simp only [p_mul, p_of] at this; omega
        have hw1 := hμ1.2.start
        have hl1 := hμ1.2.stop
        rw [hμ] at hl1
        have hval : value (gen ψ S.b) (emb τ) = value (gen ψ S.b) (emb σ₁ ++ (μ ++ emb σ₂)) := by
          rw [value_append, value_append, value_emb, value_emb, value_emb]
          have : g * of (value S.b τ) = g * (of (value S.b σ₁) * (value (gen ψ S.b) μ *
            of (value S.b σ₂))) := by
            rw [← hσ₂, ← hμ, ← hσ₁]; simp [mul_assoc]
          exact mul_left_cancel this
        have hhom := lower_hom S (m := m) (g := g) hval (avoids_emb_Up hg.le _) (by
          rw [avoids_append, avoids_append, value_emb, hσ₁, hμ]
          exact ⟨avoids_emb_Up hg.le _, hμ2, avoids_emb_Up hpl.le _⟩)
        refine Good.of_homotopic (hhom.mono hm) ?_
        refine Good.append S.val (hi g σ₁ hg.ge hσ₁' h1 (by rwa [hσ₁])) ?_
        refine Good.append S.val (Good.of_avoids ?_) ?_
        · rw [value_emb, hσ₁]; exact hμ1.1
        · rw [value_emb, hσ₁, hμ]
          exact hi l σ₂ hpl.ge hσ₂' hl1 (by rwa [hσ₂])
      · refine absurd ⟨w₀, hw₀, ha₀.mono ?_, ha₁⟩ (h7 _ _ hc1.symm hc2)
        refine Set.subset_union_of_subset_right ?_ _
        exact Set.subset_biUnion_of_mem (u := fun n => ⋃ n' ∈ Bdy S.b D₁, E₀ n n') h4 |>.trans'
          (Set.subset_biUnion_of_mem (u := fun n' => E₀ (g * of (value S.b τ₁)) n') h6)
    · push Not at h
      exact hi g τ hg.ge (avoids_emb h τ) h1 h2

/-- the levels below `C` -/
theorem low {F : Set (HNNExtension H A B ψ)} (hF : Slides S F)
    {C D₂ E : Set (HNNExtension H A B ψ)} {m : ℤ} (hm : C ⊆ Up ψ m) (hD₂ : D₂.Finite) (hE : E.Finite)
    (h0 : ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      p g = m → LC S m D₂ g (g * of (value S.b τ)) → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ)) (j : ℕ) :
    ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      p g ≤ m → m - j ≤ p g → LC S m D₂ g (g * of (value S.b τ)) → g ∉ E' →
      g * of (value S.b τ) ∉ E' → Good (gen ψ S.b) S.R C E g (emb τ) := by
  induction j with
  | zero =>
    obtain ⟨E', hE', h⟩ := h0
    exact ⟨E', hE', fun g τ h1 h2 h3 h4 h5 => h g τ (by simp at h2; omega) h3 h4 h5⟩
  | succ j ih =>
    obtain ⟨E₀, hE₀, h0⟩ := h0
    obtain ⟨E₁, hE₁, ih⟩ := ih
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
    refine ⟨E₀ ∪ Nb F (E ∪ (E₁ ∪ D₂)), hE₀.union (Nb_finite hF1 (hE.union (hE₁.union hD₂))),
      fun g τ h1 h2 h3 h4 h5 => ?_⟩
    rw [Set.mem_union, not_or] at h4 h5
    rcases h1.eq_or_lt with h1 | h1
    · exact h0 g τ h1 h3 h4.1 h5.1
    obtain ⟨τ', k, hv, hs⟩ := hF4 τ
    obtain ⟨hlev, hs⟩ := hs g
    have h6 := (hs _).1 h5.2
    rw [avoids_union, avoids_union] at h6
    have hp : p (g * t⁻¹) = p g + 1 := by simp [p_mul, p_inv]
    have hlev' : Avoids (gen ψ S.b) (Up ψ m) (g * (t⁻¹ * of (value S.b τ'))) k :=
      hlev.mono fun v hv => lt_of_le_of_lt (by omega : p g + 1 ≤ m) hv
    have hhom := lower_hom S (m := m) (g := g) (w := emb τ) (w' := (none, true) :: (emb τ' ++ k))
      (by rw [value_emb, hv, value_cons, value_append, value_emb, letter_up, mul_assoc])
      (avoids_emb_Up h1.le _) (by
        refine ⟨by rw [notMem_Up]; exact h1.le, ?_⟩
        rw [avoids_append, letter_up, value_emb, mul_assoc]
        exact ⟨avoids_emb_Up (by omega) _, hlev'⟩)
    have h7 := h4.2
    rw [notMem_Nb] at h7
    refine good_of_slide S hF2 hF3 (hhom.mono hm)
      (fun h => h4.2 (Nb_mono Set.subset_union_left h)) h6.1 ?_
    refine ih _ _ (by omega) (by rw [hp]; push_cast at h2; omega) ?_ ?_ ?_
    · obtain ⟨w, hw, hw1, hw2⟩ := h3
      refine ⟨(none, false) :: (w ++ FreeGroup.invRev k), ?_, ?_, ?_⟩
      · rw [value_cons, value_append, value_invRev, letter_down]
        have : g * value (gen ψ S.b) w = g * (t⁻¹ * of (value S.b τ') * value (gen ψ S.b) k) := by
          rw [hw, hv]
        rw [mul_left_cancel this]; group
      · refine ⟨fun h => h7 _ hF3 (Or.inr (Or.inr h)), ?_⟩
        rw [letter_down, inv_mul_cancel_right, avoids_append, hw]
        refine ⟨hw1, ?_⟩
        have := h6.2.2.inv
        have e : g * of (value S.b τ) = g * (t⁻¹ * of (value S.b τ')) * value (gen ψ S.b) k := by
          rw [hv]; group
        rwa [e]
      · refine ⟨by rw [notMem_Up]; omega, ?_⟩
        rw [letter_down, inv_mul_cancel_right, avoids_append, hw]
        refine ⟨hw2, ?_⟩
        have := hlev'.inv
        have e : g * of (value S.b τ) = g * (t⁻¹ * of (value S.b τ')) * value (gen ψ S.b) k := by
          rw [hv]; group
        rwa [e]
    · exact fun h => h7 _ hF3 (Or.inr (Or.inl h))
    · rw [mul_assoc]; exact h6.2.1.start

/-- horizontal paths far from `C` with far endpoints -/
theorem horizontal [Finite κ] {F : Set (HNNExtension H A B ψ)} (hF : Slides S F)
    {C : Set (HNNExtension H A B ψ)} (hC : C.Finite) :
    ∃ D : Set (HNNExtension H A B ψ), D.Finite ∧ ∀ E : Set (HNNExtension H A B ψ), E.Finite →
      ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      Avoids (gen ψ S.b) D g (emb τ) → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ) := by
  obtain ⟨b, hb⟩ := exists_ub (Nb_finite hF.1 hC)
  obtain ⟨m, hm⟩ := exists_lb hC
  obtain ⟨D₁, hD₁, hi⟩ := high S hF hC hb (b - m).toNat
  have hi' : ∀ E : Set (HNNExtension H A B ψ), E.Finite → ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      m ≤ p g → Avoids (gen ψ S.b) D₁ g (emb τ) → g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R C E g (emb τ) := fun E hE => by
    obtain ⟨E', hE', h⟩ := hi E hE
    exact ⟨E', hE', fun g τ h1 => h g τ (by omega)⟩
  obtain ⟨D₂, hD₂, hsub, hmid⟩ := mid S hD₁ (m := m) (fun c hc => hm c hc) hi'
  refine ⟨D₂, hD₂, fun E hE => ?_⟩
  obtain ⟨E₁, hE₁, h1⟩ := hi' E hE
  obtain ⟨l, hl⟩ := exists_lb hE
  obtain ⟨E₂, hE₂, h2⟩ := low S hF (m := m) (fun c hc => hm c hc) hD₂ hE (hmid E hE) (m - l).toNat
  refine ⟨E₁ ∪ E₂, hE₁.union hE₂, fun g τ h3 h4 h5 => ?_⟩
  rw [Set.mem_union, not_or] at h4 h5
  rcases le_total m (p g) with h6 | h6
  · exact h1 g τ h6 (h3.mono hsub) h4.1 h5.1
  · by_cases h7 : l < p g
    · exact h2 g τ h6 (by omega) ⟨emb τ, by rw [value_emb], h3, avoids_emb_Up h6 _⟩ h4.2 h5.2
    · exact Good.of_avoids (avoids_emb_level S (fun c hc => by have := hl c hc; omega) τ)

/-- the case of the empty set `C` -/
theorem horizontal_empty {F : Set (HNNExtension H A B ψ)} (hF : Slides S F)
    {E : Set (HNNExtension H A B ψ)} (hE : E.Finite) :
      ∃ E' : Set (HNNExtension H A B ψ), E'.Finite ∧
      ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      g ∉ E' → g * of (value S.b τ) ∉ E' →
      Good (gen ψ S.b) S.R ∅ E g (emb τ) := by
  obtain ⟨l, hl⟩ := exists_lb hE
  obtain ⟨T, hT⟩ := exists_ub hE
  obtain ⟨E', hE', h⟩ := high_top S hF (C := ∅) (b := l) (by simp [Nb]) hE hT (T - l).toNat
  refine ⟨E', hE', fun g τ h1 h2 => ?_⟩
  by_cases h7 : l < p g
  · exact h g τ h7.le (by omega) h1 h2
  · exact Good.of_avoids (avoids_emb_level S (fun c hc => by have := hl c hc; omega) τ)
/-- from horizontal paths to all paths -/
theorem assemble {F : Set (HNNExtension H A B ψ)} (hF : Slides S F)
    {C D D' E E₁ : Set (HNNExtension H A B ψ)} (hE : E.Finite) (hE₁ : E₁.Finite)
    (esc : ∀ g ∉ D', ∀ E : Set (HNNExtension H A B ψ), E.Finite → ∃ τ,
      Avoids (gen ψ S.b) (Nb F (C ∪ D)) g (emb τ) ∧ g * of (value S.b τ) ∉ E)
    (hor : ∀ (g : HNNExtension H A B ψ) (τ : List (κ × Bool)),
      Avoids (gen ψ S.b) D g (emb τ) → g ∉ E₁ → g * of (value S.b τ) ∉ E₁ →
      Good (gen ψ S.b) S.R C E g (emb τ))
    (x : HNNExtension H A B ψ) (w : List (Option κ × Bool)) (hw : Avoids (gen ψ S.b) D' x w)
    (hx : x ∉ E₁) (hy : x * value (gen ψ S.b) w ∉ E₁) :
    Good (gen ψ S.b) S.R C E x w := by
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
  have hsub : C ∪ D ⊆ Nb F (C ∪ D) := subset_Nb hF2 _
  have hCD : ∀ {g w}, Avoids (gen ψ S.b) (Nb F (C ∪ D)) g w → Avoids (gen ψ S.b) C g w ∧
      Avoids (gen ψ S.b) D g w := fun h => avoids_union.1 (h.mono hsub)
  have hE2 : (Nb F (E ∪ E₁)).Finite := Nb_finite hF1 (hE.union hE₁)
  have hE2' : ∀ {z}, z ∉ Nb F (E ∪ E₁) → z ∉ E₁ := fun h h' =>
    h (subset_Nb hF2 _ (Or.inr h'))
  have key : ∀ (w : List (Option κ × Bool)) (x z : HNNExtension H A B ψ) (σ : List (κ × Bool)),
      Avoids (gen ψ S.b) D' x w → z * of (value S.b σ) = x →
      Avoids (gen ψ S.b) (Nb F (C ∪ D)) z (emb σ) → z ∉ Nb F (E ∪ E₁) →
      x * value (gen ψ S.b) w ∉ E₁ → Good (gen ψ S.b) S.R C E z (emb σ ++ w) := by
    intro w
    induction w with
    | nil =>
      intro x z σ hw hσ ha hz hy
      simpa using hor z σ (hCD ha).2 (hE2' hz) (by rw [hσ]; simpa using hy)
    | cons e w ih =>
      intro x z σ hw hσ ha hz hy
      have hx' : x * letter (gen ψ S.b) e ∉ D' := hw.2.start
      have hy' : x * letter (gen ψ S.b) e * value (gen ψ S.b) w ∉ E₁ := by
        simpa [mul_assoc] using hy
      obtain ⟨ρ, hρ, hρE⟩ := esc _ hx' _ hE2
      -- the path `ρ⁻¹ w` is good
      have hρ' : Avoids (gen ψ S.b) (Nb F (C ∪ D)) (x * letter (gen ψ S.b) e * of (value S.b ρ))
          (emb (FreeGroup.invRev ρ)) := by
        have := hρ.inv
        rwa [invRev_emb, value_emb] at this
      have hback := ih (x * letter (gen ψ S.b) e) (x * letter (gen ψ S.b) e * of (value S.b ρ))
        (FreeGroup.invRev ρ) hw.2 (by simp) hρ' hρE hy'
      rcases e with ⟨_ | i, c⟩
      · cases c with
        | true =>
          rw [letter_up] at hx' hy' hρ hρE hρ' hback
          -- slide `σ⁻¹`
          have hσ' : Avoids (gen ψ S.b) (Nb F (C ∪ D)) x (emb (FreeGroup.invRev σ)) := by
            have := ha.inv
            rwa [invRev_emb, value_emb, hσ] at this
          obtain ⟨τ', k, hv, hs⟩ := hF4 (FreeGroup.invRev σ)
          obtain ⟨-, hs⟩ := hs x
          have hz' : x * of (value S.b (FreeGroup.invRev σ)) = z := by rw [← hσ]; simp
          have h1 := (hs (C ∪ D)).2 hσ'
          have h2 := (hs (E ∪ E₁)).1 (by rwa [hz'])
          rw [avoids_union] at h2
          have h3 := (h1.avoids_iff S.val).1 (hσ'.mono hsub)
          have h4 := h1.inv S.val (g' := z) (hσ'.mono hsub) (by rw [value_emb, hz'])
          rw [invRev_emb, FreeGroup.invRev_invRev] at h4
          have e1 : FreeGroup.invRev ((none, true) :: (emb τ' ++ k)) =
              FreeGroup.invRev k ++ (emb (FreeGroup.invRev τ') ++ [(none, false)]) := by
            rw [FreeGroup.invRev_cons, FreeGroup.invRev_append, invRev_emb]
            simp [FreeGroup.invRev]
          rw [e1] at h4
          have h3' := h3.2
          rw [letter_up, avoids_append, value_emb] at h3'
          -- the new horizontal path `τ'⁻¹ ρ`
          set y := x * (t⁻¹ * of (value S.b τ')) with hydef
          have hyz : y * value (gen ψ S.b) k = z := by rw [← hz', hv, hydef]; group
          have hyτ : y * of (value S.b (FreeGroup.invRev τ')) = x * t⁻¹ := by
            rw [hydef]; simp [mul_assoc]
          have h5 : Avoids (gen ψ S.b) (C ∪ D) y (emb (FreeGroup.invRev τ' ++ ρ)) := by
            rw [emb_append, avoids_append, value_emb, hyτ]
            refine ⟨?_, hρ.mono hsub⟩
            have := h3'.1.inv
            rw [invRev_emb, value_emb] at this
            rwa [hydef, ← mul_assoc]
          have h6 := hor y (FreeGroup.invRev τ' ++ ρ) (avoids_union.1 h5).2 h2.2.start (by
            rw [value_append, map_mul, ← mul_assoc, hyτ]; exact hE2' hρE)
          have h7 := h6.append S.val (v := emb (FreeGroup.invRev ρ) ++ w) (by
            rw [value_emb, value_append, map_mul, ← mul_assoc, hyτ]; exact hback)
          have h8 : Good (gen ψ S.b) S.R C E z (FreeGroup.invRev k ++
              (emb (FreeGroup.invRev τ' ++ ρ) ++ (emb (FreeGroup.invRev ρ) ++ w))) := by
            refine Good.append S.val (Good.of_avoids ?_) ?_
            · rw [← hyz]; exact h2.1.inv
            · rw [value_invRev, ← hyz, mul_inv_cancel_right]; exact h7
          refine Good.of_homotopic ?_ h8
          -- the homotopy
          have g1 := (h4.mono (Set.subset_union_left (t := D))).append_right ((none, true) :: w)
          have hzk : z * (value (gen ψ S.b) k)⁻¹ = y := by rw [← hyz]; group
          have g2 := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := C) (g := z)
            (FreeGroup.invRev k ++ emb (FreeGroup.invRev τ')) w (none, false) (by
              rw [value_append, value_invRev, value_emb, ← mul_assoc, hzk, hyτ]
              have q1 := hCD hσ'
              have q2 := hCD hρ
              have q3 := q1.1.start
              have q4 := q2.1.start
              simp only [Avoids, letter_down, Bool.not_false, letter_up]
              exact ⟨q4, by simpa using q3, by simpa using q4⟩)
          have g3 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := z)
            (FreeGroup.invRev k ++ emb (FreeGroup.invRev τ')) (w := [] ++ w)
            ((Homotopic.cancel (u := emb ρ) (by
              rw [value_append, value_invRev, value_emb, ← mul_assoc, hzk, hyτ]
              exact (hCD hρ).1)).append_right w)
          rw [invRev_emb] at g3
          refine Homotopic.trans (by simpa using g1) (Homotopic.trans (by simpa using g2.symm)
            (by simpa using g3))
        | false =>
          rw [letter_down] at hx' hy' hρ hρE hρ' hback
          obtain ⟨τ', k, hv, hs⟩ := hF4 ρ
          obtain ⟨-, hs⟩ := hs (x * t)
          have h1 := (hs (C ∪ D)).2 hρ
          have h2 := (hs (E ∪ E₁)).1 hρE
          rw [avoids_union] at h2
          have h3 := (h1.avoids_iff S.val).1 (hρ.mono hsub)
          have h3' := h3.2
          rw [letter_up, avoids_append, value_emb, mul_inv_cancel_right] at h3'
          have e1 : x * t * (t⁻¹ * of (value S.b τ')) = x * of (value S.b τ') := by group
          rw [e1] at h2
          have e2 : x * of (value S.b τ') * value (gen ψ S.b) k = x * t * of (value S.b ρ) := by
            rw [hv]; group
          have h5 : Avoids (gen ψ S.b) D z (emb (σ ++ τ')) := by
            rw [emb_append, avoids_append, value_emb, hσ]
            exact ⟨(hCD ha).2, (avoids_union.1 h3'.1).2⟩
          have h6 := hor z (σ ++ τ') h5 (hE2' hz) (by
            rw [value_append, map_mul, ← mul_assoc, hσ]; exact h2.2.start)
          have h7 := h6.append S.val (v := k ++ (emb (FreeGroup.invRev ρ) ++ w)) (by
            rw [value_emb, value_append, map_mul, ← mul_assoc, hσ]
            refine Good.append S.val (Good.of_avoids h2.1) ?_
            rw [e2]; exact hback)
          refine Good.of_homotopic ?_ h7
          have hzσ : z * value (gen ψ S.b) (emb σ ++ [(none, false)]) = x * t := by
            rw [value_append, value_emb, ← mul_assoc, hσ]; simp
          have g1 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := z)
            (emb σ ++ [(none, false)]) (w := [] ++ w)
            ((Homotopic.cancel (u := emb ρ) (by rw [hzσ]; exact (hCD hρ).1)).append_right w)
          rw [invRev_emb] at g1
          have g2 := Homotopic.append_left (a := gen ψ S.b) (R := S.R) (C := C) (g := z)
            (emb σ ++ [(none, false)]) ((by
              rw [hzσ]; exact h1.mono (Set.subset_union_left (t := D)) :
              Homotopic (gen ψ S.b) S.R C (z * value (gen ψ S.b) (emb σ ++ [(none, false)]))
                (emb ρ) ((none, true) :: (emb τ' ++ k))).append_right (emb (FreeGroup.invRev ρ) ++ w))
          have g3 := Homotopic.backtrack (a := gen ψ S.b) (R := S.R) (C := C) (g := z)
            (emb σ) (emb τ' ++ (k ++ (emb (FreeGroup.invRev ρ) ++ w))) (none, false) (by
              rw [value_emb, hσ]
              have q3 := (avoids_union.1 h3'.1).1.start
              have q4 := (hCD hρ).1.start
              simp only [Avoids, letter_down, Bool.not_false, letter_up]
              exact ⟨q3, q4, by simpa using q3⟩)
          refine Homotopic.trans (by simpa using g1) (Homotopic.trans (by simpa using g2)
            (by simpa using g3.symm))
      · -- a horizontal edge
        have hl : letter (gen ψ S.b) (some i, c) = of (letter S.b (i, c)) :=
          letter_some S.b (i, c)
        have h9 := ih (x * letter (gen ψ S.b) (some i, c)) z (σ ++ [(i, c)]) hw.2
          (by rw [value_append, map_mul, ← mul_assoc, hσ, hl]; simp) (by
            rw [emb_append, avoids_append, value_emb, hσ]
            refine ⟨ha, ?_⟩
            have q1 := ha.stop
            rw [value_emb, hσ] at q1
            exact ⟨q1, hρ.start⟩) hz hy'
        simpa using h9
  obtain ⟨ρ, hρ, hρE⟩ := esc x hw.start _ hE2
  have hρ' : Avoids (gen ψ S.b) (Nb F (C ∪ D)) (x * of (value S.b ρ))
      (emb (FreeGroup.invRev ρ)) := by
    have := hρ.inv
    rwa [invRev_emb, value_emb] at this
  have h1 := key w x (x * of (value S.b ρ)) (FreeGroup.invRev ρ) hw (by simp) hρ' hρE hy
  have h2 := hor x ρ (hCD hρ).2 hx (hE2' hρE)
  have h3 := h2.append S.val (v := emb (FreeGroup.invRev ρ) ++ w) (by rw [value_emb]; exact h1)
  refine Good.of_homotopic ?_ h3
  have h4 := (Homotopic.cancel (a := gen ψ S.b) (R := S.R) (C := C) (g := x) (u := emb ρ)
    (hCD hρ).1).append_right w
  rw [invRev_emb] at h4
  simpa using h4

theorem oneEnded [Finite κ] [Infinite H] [A.FiniteIndex] : OneEnded (gen ψ S.b) := by
  obtain ⟨F, hF⟩ := exists_slides S
  refine ⟨Infinite.of_injective _ (of_injective (φ := ψ)), fun C hC => ?_⟩
  obtain ⟨E₁, hE₁, hor⟩ := horizontal_empty S hF hC
  refine ⟨E₁, hE₁, fun x y hx hy => ?_⟩
  obtain ⟨w, hw⟩ := surj_gen S (x⁻¹ * y)
  have hN : Nb F (∅ ∪ ∅ : Set (HNNExtension H A B ψ)) = ∅ := by simp [Nb]
  obtain ⟨w', h1, h2⟩ := assemble S hF (C := ∅) (D := ∅) (D' := ∅) hC hE₁ (fun g _ E hE => by
      obtain ⟨D', _, h⟩ := escape S (D := (∅ : Set (HNNExtension H A B ψ))) Set.finite_empty
      have h5 : (Set.range fun x : H => g * (of x : HNNExtension H A B ψ)).Infinite :=
        Set.infinite_range_of_injective ((mul_right_injective g).comp (of_injective (φ := ψ)))
      obtain ⟨_, ⟨x, rfl⟩, hyE⟩ := h5.exists_notMem_finite hE
      obtain ⟨w, rfl⟩ := S.surj x
      exact ⟨w, by rw [hN]; exact avoids_empty _ _, hyE⟩)
    (fun g τ _ => hor g τ) x w (avoids_empty _ _) hx (by rw [hw]; simpa using hy)
  exact ⟨w', by rw [← h1.value_eq S.val, hw]; simp, h2⟩

end hnn

section ray

variable {G ι : Type} [Group G] {a : ι → G} {R : Set (List (ι × Bool))}

theorem segment_add (e : ℕ → ι × Bool) (k m n : ℕ) :
    segment e k (m + n) = segment e k m ++ segment e (k + m) n := by
  simp [segment, List.range_add, Function.comp_def, add_assoc]

theorem rayVertex_add (g₀ : G) (e : ℕ → ι × Bool) (k m : ℕ) :
    rayVertex a g₀ e (k + m) = rayVertex a g₀ e k * value a (segment e k m) := by
  simp [rayVertex, segment_add, mul_assoc]

theorem avoids_segment {C : Set G} (g₀ : G) (e : ℕ → ι × Bool) (k m : ℕ)
    (h : ∀ i, k ≤ i → rayVertex a g₀ e i ∉ C) :
    Avoids a C (rayVertex a g₀ e k) (segment e k m) := by
  induction m with
  | zero => simpa [segment, Avoids] using h k le_rfl
  | succ m ih =>
    rw [segment_add, avoids_append, ← rayVertex_add]
    refine ⟨ih, ?_⟩
    have h1 := h (k + m) (by omega)
    have h2 := h (k + m + 1) (by omega)
    rw [rayVertex_add] at h2
    have e1 : segment e (k + m) 1 = [e (k + m)] := by simp [segment]
    rw [e1] at h2 ⊢
    exact ⟨h1, by simpa [Avoids] using h2⟩

theorem semistable_of_good (hR : ∀ r ∈ R, value a r = 1)
    (h : ∀ C : Set G, C.Finite → ∃ D : Set G, D.Finite ∧ ∀ E : Set G, E.Finite →
      ∃ E' : Set G, E'.Finite ∧ ∀ (x : G) (w : List (ι × Bool)), Avoids a D x w → x ∉ E' →
        x * value a w ∉ E' → Good a R C E x w) : SemistableAtInfinity a R := by
  intro g₀ e hr C hC
  obtain ⟨D, hD, h⟩ := h C hC
  obtain ⟨N, hN⟩ := hr (C ∪ D) (hC.union hD)
  refine ⟨D ∪ (rayVertex a g₀ e) '' (Set.Iio N), hD.union ((Set.finite_Iio N).image _),
    fun E hE k α hα ha => ?_⟩
  obtain ⟨E', hE', h⟩ := h E hE
  have hk : N ≤ k := by
    by_contra hk
    exact ha.start (Or.inr ⟨k, by simpa using hk, rfl⟩)
  rw [avoids_union] at ha
  obtain ⟨M, hM⟩ := hr E' hE'
  have hseg := avoids_segment (a := a) (C := C ∪ D) g₀ e k M fun i hi => hN i (le_trans hk hi)
  rw [avoids_union] at hseg
  have hfar := hM (k + M) (by omega)
  have e0 := rayVertex_add (a := a) g₀ e k M
  set r := rayVertex a g₀ e k with hrdef
  set s := segment e k M with hsdef
  have hinv := hseg.2.inv
  rw [← e0] at hinv
  have e1 : rayVertex a g₀ e (k + M) * (value a s)⁻¹ = r := by rw [e0]; group
  have hval : value a (FreeGroup.invRev s ++ (α ++ s)) = 1 := by simp [hα]
  obtain ⟨α', h1, h2⟩ := h (rayVertex a g₀ e (k + M)) (FreeGroup.invRev s ++ (α ++ s)) (by
      rw [avoids_append, avoids_append, value_invRev, e1, hα, mul_one]
      exact ⟨hinv, ha.1, hseg.2⟩) hfar (by rw [hval, mul_one]; exact hfar)
  refine ⟨M, α', by rw [← h1.value_eq hR, hval], h2, ?_⟩
  have hc := Homotopic.cancel (a := a) (R := R) hseg.1
  have g1 := hc.append_right α
  have g2 := Homotopic.append_left (a := a) (R := R) (C := C) (g := r)
    (s ++ (FreeGroup.invRev s ++ α)) (w := []) (w' := s ++ FreeGroup.invRev s)
    (by simpa [hα] using hc)
  have g3 := Homotopic.append_left (a := a) (R := R) (C := C) (g := r) s
    ((by rwa [← e0] : Homotopic a R C (r * value a s) (FreeGroup.invRev s ++ (α ++ s)) α').append_right
      (FreeGroup.invRev s))
  refine Homotopic.trans (by simpa using g1) (Homotopic.trans (by simpa using g2)
    (by simpa using g3))

end ray

section final

open HNNExtension

variable {H : Type} [Group H] {A B : Subgroup H} {ψ : A ≃* B} {κ : Type}

theorem semistable (S : Setup ψ κ) [Finite κ] [Infinite H] [A.FiniteIndex] :
    SemistableAtInfinity (gen ψ S.b) S.R := by
  obtain ⟨F, hF⟩ := exists_slides S
  refine semistable_of_good S.val fun C hC => ?_
  obtain ⟨D, hD, hor⟩ := horizontal S hF hC
  obtain ⟨D', hD', esc⟩ := escape S (Nb_finite hF.1 (hC.union hD))
  refine ⟨D', hD', fun E hE => ?_⟩
  obtain ⟨E₁, hE₁, hor⟩ := hor E hE
  exact ⟨E₁, hE₁, fun x w h1 h2 h3 => assemble S hF hE hE₁ esc hor x w h1 h2 h3⟩

theorem exists_setup [hH : Group.IsFinitelyPresented H] [A.FiniteIndex] :
    ∃ (κ : Type) (_ : Finite κ) (S : Setup ψ κ), S.R.Finite := by
  obtain ⟨n, f, hf, T, hT, hTf⟩ := hH.out
  let b : Fin n → H := fun i => f (FreeGroup.of i)
  have hfb : ∀ w, f (FreeGroup.mk w) = value b w := by
    intro w
    rw [← value_eq_lift]
    congr 1
    ext i; simp [b]
  have hsurj : ∀ h : H, ∃ w, value b w = h := fun h => by
    obtain ⟨x, rfl⟩ := hf h
    obtain ⟨w, rfl⟩ := Quot.exists_rep x
    exact ⟨w, (hfb w).symm⟩
  choose wd hwd using hsurj
  have : Group.FG H := Group.fg_iff.2 ⟨Set.range b, by
    rw [eq_top_iff]
    rintro h -
    rw [← hwd h]
    generalize wd h = w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [value_cons]
      refine mul_mem ?_ ih
      rcases x with ⟨i, c⟩
      cases c
      · exact inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)
      · exact Subgroup.subset_closure ⟨i, rfl⟩, Set.finite_range b⟩
  have hAfg : Group.FG A := inferInstance
  obtain ⟨Y, hY, hYf⟩ := Group.fg_iff.1 hAfg
  let R₀ : Set (List (Fin n × Bool)) := FreeGroup.toWord '' T
  let rel : A → List (Option (Fin n) × Bool) := fun x =>
    (none, false) :: (emb (wd x) ++ (none, true) :: emb (FreeGroup.invRev (wd (ψ x))))
  have hT' : FreeGroup.mk '' R₀ = T := by
    simp only [R₀, Set.image_image, FreeGroup.mk_toWord, Set.image_id']
  have hr0 : ∀ r ∈ R₀, value b r = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfb, FreeGroup.mk_toWord]
    have : x ∈ f.ker := by rw [← hTf]; exact Subgroup.subset_normalClosure hx
    exact this
  refine ⟨Fin n, inferInstance, ⟨b, R₀, emb '' R₀ ∪ rel '' Y, fun h => ⟨wd h, hwd h⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    rw [hT', hTf, MonoidHom.mem_ker, hfb, hw]
  · exact fun r hr => Or.inl ⟨r, hr, rfl⟩
  · rintro _ (⟨r, hr, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [value_emb, hr0 r hr, map_one]
    · simp only [rel, value_cons, value_append, value_emb, letter_up, letter_down, value_invRev, hwd]
      have := t_mul_of (φ := ψ) x
      rw [← mul_assoc, this, map_inv]; group
  · intro x
    have h1 : x ∈ Subgroup.closure Y := by rw [hY]; trivial
    refine Subgroup.closure_mono ?_ h1
    exact fun y hy => ⟨wd y, wd (ψ y), hwd _, hwd _, Or.inr ⟨y, hy, rfl⟩⟩
  · exact ((hT.image _).image _).union (hYf.image _)

theorem final (ψ : A ≃* B) [Infinite H] [Group.IsFinitelyPresented H] [A.FiniteIndex] :
    OneEndedAndSemistable (HNNExtension H A B ψ) := by
  obtain ⟨κ, hκ, S, hR⟩ := exists_setup (ψ := ψ)
  exact ⟨Option κ, inferInstance, gen ψ S.b, S.R, hR, isPresentation S, oneEnded S, semistable S⟩

end final

end OMA.S_arxiv_2206_04152_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152_c2.main := by
  intro H₀ _ _ _ H₁ _ φ hφ
  exact OMA.S_arxiv_2206_04152_c2.final (MonoidHom.ofInjective hφ)
