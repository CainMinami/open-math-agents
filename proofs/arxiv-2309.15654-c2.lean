import OMAStatements.S_arxiv_2309_15654_c2
import Mathlib

/-!
Proof of arxiv-2309.15654-c2. Source of the argument: M. Bodirsky, Ž. Semanišinová, C. Lutz,
The Complexity of Resilience Problems via Valued Constraint Satisfaction, Proposition 8.29,
https://arxiv.org/abs/2309.15654

The dual is built explicitly here instead of as a model-complete core of a Fraïssé limit: three sorts
(elements in S, loops, other elements), all edges between distinct elements except that between an
element of S and a loop exactly one direction is present, chosen by a generic bipartite graph.
The two operations are embeddings into it of two structures on pairs, as in the paper.
-/

open FirstOrder MeasureTheory
open FirstOrder.Language
open scoped ENNReal

namespace C2
open OMA.S_arxiv_2309_15654_c2

instance : τ.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance : IsEmpty τ.Constants := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty (τ.Relations 0) := ⟨fun r => nomatch (r : Sym 0)⟩

/-- The structure with the given interpretations. -/
def mkS {A : Type} (S : A → Prop) (R : A → A → Prop) : τ.Structure A where
  funMap := fun f => Empty.elim f
  RelMap := fun {n} r => match n, r with
    | _, Sym.S => fun x => S (x 0)
    | _, Sym.R => fun x => R (x 0) (x 1)

def SS {A : Type} [τ.Structure A] (x : A) : Prop := Structure.RelMap symS ![x]
def RR {A : Type} [τ.Structure A] (x y : A) : Prop := Structure.RelMap symR ![x, y]

lemma relS {A : Type} [τ.Structure A] (x : Fin 1 → A) :
    Structure.RelMap symS x ↔ SS (x 0) := by
  unfold SS
  have : x = ![x 0] := by ext i; fin_cases i; rfl
  rw [← this]

lemma relR {A : Type} [τ.Structure A] (x : Fin 2 → A) :
    Structure.RelMap symR x ↔ RR (x 0) (x 1) := by
  unfold RR
  have : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [← this]

/-- The universal theory of the dual. -/
structure T (A : Type) [τ.Structure A] : Prop where
  t2 : ∀ x y : A, x ≠ y → (RR x y ∧ RR y x) ∨ (SS x ∧ RR y y) ∨ (RR x x ∧ SS y)
  t3 : ∀ x y : A, x ≠ y → RR x y ∨ RR y x
  t4 : ∀ x y : A, ¬ (SS x ∧ RR x y ∧ RR y x ∧ RR y y)

lemma hom_SS {A B : Type} [τ.Structure A] [τ.Structure B] (f : A →[τ] B) {x : A} (h : SS x) :
    SS (f x) := by
  have := f.map_rel symS ![x] h
  rw [relS] at this; exact this

lemma hom_RR {A B : Type} [τ.Structure A] [τ.Structure B] (f : A →[τ] B) {x y : A} (h : RR x y) :
    RR (f x) (f y) := by
  have := f.map_rel symR ![x, y] h
  rw [relR] at this; exact this

lemma emb_SS {A B : Type} [τ.Structure A] [τ.Structure B] (f : A ↪[τ] B) (x : A) :
    SS (f x) ↔ SS x := by
  have := f.map_rel symS ![x]
  rw [relS, relS] at this; exact this

lemma emb_RR {A B : Type} [τ.Structure A] [τ.Structure B] (f : A ↪[τ] B) (x y : A) :
    RR (f x) (f y) ↔ RR x y := by
  have := f.map_rel symR ![x, y]
  rw [relR, relR] at this; exact this

def mkHom {A B : Type} [τ.Structure A] [τ.Structure B] (f : A → B)
    (hS : ∀ x, SS x → SS (f x)) (hR : ∀ x y, RR x y → RR (f x) (f y)) : A →[τ] B where
  toFun := f
  map_fun' := fun g => Empty.elim g
  map_rel' := by
    intro n r x h
    cases r with
    | S => exact (relS _).2 (hS _ ((relS _).1 h))
    | R => exact (relR _).2 (hR _ _ ((relR _).1 h))

def mkEmb {A B : Type} [τ.Structure A] [τ.Structure B] (f : A → B) (hf : Function.Injective f)
    (hS : ∀ x, SS (f x) ↔ SS x) (hR : ∀ x y, RR (f x) (f y) ↔ RR x y) : A ↪[τ] B where
  toFun := f
  inj' := hf
  map_fun' := fun g => Empty.elim g
  map_rel' := by
    intro n r x
    cases r with
    | S => exact (relS _).trans ((hS _).trans (relS _).symm)
    | R => exact (relR _).trans ((hR _ _).trans (relR _).symm)

lemma T.of_emb {A B : Type} [τ.Structure A] [τ.Structure B] (hB : T B) (f : A ↪[τ] B) : T A := by
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x y => ?_⟩
  · simpa only [emb_SS, emb_RR] using hB.t2 (f x) (f y) (f.injective.ne h)
  · simpa only [emb_SS, emb_RR] using hB.t3 (f x) (f y) (f.injective.ne h)
  · simpa only [emb_SS, emb_RR] using hB.t4 (f x) (f y)

lemma T.char {A : Type} [τ.Structure A] (hA : T A) {x y : A} (h : x ≠ y) :
    RR x y ↔ (SS x → RR y y → RR x y) ∧ (RR x x → SS y → ¬ RR y x) := by
  have a1 := hA.t2 x y h
  have a2 := hA.t3 x y h
  have a4 := hA.t4 y x
  have a5 := hA.t4 x x
  have a6 := hA.t4 y y
  tauto

/-- In models of `T` only the pairs in `S × L` matter. -/
def mkEmbT {A B : Type} [τ.Structure A] [τ.Structure B] (hA : T A) (hB : T B) (f : A → B)
    (hf : Function.Injective f) (hS : ∀ x, SS (f x) ↔ SS x) (hL : ∀ x, RR (f x) (f x) ↔ RR x x)
    (hE : ∀ x y, SS x → RR y y → (RR (f x) (f y) ↔ RR x y)) : A ↪[τ] B :=
  mkEmb f hf hS (by
    intro x y
    by_cases h : x = y
    · subst h; exact hL x
    · rw [hB.char (hf.ne h), hA.char h, hS, hS, hL, hL]
      exact and_congr (imp_congr_right fun a => imp_congr_right fun b => hE x y a b)
        (imp_congr_right fun a => imp_congr_right fun b => not_congr (hE y x b a)))

/-- The model of `T` with prescribed `S`, loops and edges from `S` to loops. -/
def mkT {A : Type} (S L : A → Prop) (E : A → A → Prop) : τ.Structure A :=
  mkS S (fun p q => (p = q ∧ L p) ∨ (p ≠ q ∧ (S p → L q → E p q) ∧ (L p → S q → ¬ E q p)))

lemma mkT_SS {A : Type} (S L : A → Prop) (E : A → A → Prop) (x : A) :
    @SS A (mkT S L E) x ↔ S x := Iff.rfl

lemma mkT_RR {A : Type} (S L : A → Prop) (E : A → A → Prop) (p q : A) :
    @RR A (mkT S L E) p q ↔
      (p = q ∧ L p) ∨ (p ≠ q ∧ (S p → L q → E p q) ∧ (L p → S q → ¬ E q p)) := Iff.rfl

lemma mkT_LL {A : Type} (S L : A → Prop) (E : A → A → Prop) (p : A) :
    @RR A (mkT S L E) p p ↔ L p := by
  rw [mkT_RR]; tauto

lemma mkT_E {A : Type} (S L : A → Prop) (E : A → A → Prop) (h : ∀ x, ¬ (S x ∧ L x)) (p q : A)
    (hp : S p) (hq : L q) :
    @RR A (mkT S L E) p q ↔ E p q := by
  rw [mkT_RR]
  have : p ≠ q := by rintro rfl; exact h _ ⟨hp, hq⟩
  have := h p
  tauto

lemma mkT_T {A : Type} (S L : A → Prop) (E : A → A → Prop) (h : ∀ x, ¬ (S x ∧ L x)) :
    @T A (mkT S L E) := by
  letI := mkT S L E
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun x y => ?_⟩
  · have h1 := h x
    have h2 := h y
    have h3 : y ≠ x := hxy.symm
    rw [mkT_LL, mkT_LL, mkT_SS, mkT_SS, mkT_RR, mkT_RR]
    tauto
  · have h1 := h x
    have h2 := h y
    have h3 : y ≠ x := hxy.symm
    rw [mkT_RR, mkT_RR]
    tauto
  · have h1 := h x
    have h2 := h y
    rw [mkT_LL, mkT_SS, mkT_RR, mkT_RR]
    by_cases hxy : x = y
    · subst hxy; tauto
    · have h3 : y ≠ x := fun e => hxy e.symm
      tauto

/-- Coding of finite sets with infinite fibres. -/
def dec (n : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) (Nat.unpair n).1).getD ∅

/-- A countable random graph. -/
def G (m n : ℕ) : Prop := m ∈ dec n ∨ n ∈ dec m

lemma G_wit (F U : Finset ℕ) : ∃ n, n ∉ F ∧ ∀ u ∈ F, (G u n ↔ u ∈ U) := by
  classical
  let W := F ∪ F.biUnion dec
  let n := Nat.pair (Encodable.encode U) (W.sup id + 1)
  have hn : ∀ w ∈ W, w < n := by
    intro w hw
    have h1 : w ≤ W.sup id := Finset.le_sup (f := id) hw
    have h2 : W.sup id + 1 ≤ n := Nat.right_le_pair _ _
    omega
  have hd : dec n = U := by simp [dec, n]
  refine ⟨n, fun h => lt_irrefl _ (hn n (Finset.mem_union_left _ h)), fun u hu => ?_⟩
  unfold G
  rw [hd]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (hn n (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, h⟩)))
        (lt_irrefl _)
  · exact Or.inl

/-- The dual: three sorts, with a generic bipartite graph between the first two. -/
def BB : Type := Fin 3 × ℕ

instance : Countable BB := inferInstanceAs (Countable (Fin 3 × ℕ))

/-- The point of sort `i` with index `n`. -/
def pt (i : Fin 3) (n : ℕ) : BB := (i, n)

def bS (p : BB) : Prop := p.1 = 0
def bL (p : BB) : Prop := p.1 = 1
def bE (p q : BB) : Prop := G p.2 q.2

lemma bSL (x : BB) : ¬ (bS x ∧ bL x) := by
  rintro ⟨h1, h2⟩
  unfold bS at h1; unfold bL at h2
  rw [h1] at h2; exact absurd h2 (by decide)

instance instBB : τ.Structure BB := mkT bS bL bE

lemma BB_T : T BB := mkT_T bS bL bE bSL

lemma BB_SS (x : BB) : SS x ↔ bS x := Iff.rfl
lemma BB_LL (x : BB) : RR x x ↔ bL x := mkT_LL _ _ _ _
lemma BB_E (x y : BB) (hx : bS x) (hy : bL y) : RR x y ↔ bE x y := mkT_E _ _ _ bSL _ _ hx hy

/-- One-point extension. -/
lemma one_point {X : Type} [τ.Structure X] (hX : T X) (D : Set X) [Finite D] (f : D → BB)
    (hf : Function.Injective f) (hS : ∀ x, SS (f x) ↔ SS (x : X))
    (hL : ∀ x, RR (f x) (f x) ↔ RR (x : X) x) (m : X) :
    ∃ b : BB, (∀ d, b ≠ f d) ∧ (SS b ↔ SS m) ∧ (RR b b ↔ RR m m) ∧
      (∀ d : D, SS m → RR (d : X) d → (RR b (f d) ↔ RR m d)) ∧
      (∀ d : D, SS (d : X) → RR m m → (RR (f d) b ↔ RR (d : X) m)) := by
  classical
  haveI := Fintype.ofFinite D
  let F : Finset ℕ := Finset.univ.image (fun d : D => (f d).2)
  have hF : ∀ d, (f d).2 ∈ F := fun d => Finset.mem_image_of_mem _ (Finset.mem_univ d)
  have hmm := hX.t4 m m
  by_cases h1 : SS m
  · have h2 : ¬ RR m m := by tauto
    let U : Finset ℕ :=
      (Finset.univ.filter (fun d : D => RR (d : X) d ∧ RR m d)).image (fun d : D => (f d).2)
    obtain ⟨n, hn, hG⟩ := G_wit F U
    have b0 : bS (pt 0 n) := rfl
    have b1 : ¬ bL (pt 0 n) := fun h => bSL _ ⟨b0, h⟩
    refine ⟨pt 0 n, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; apply hn; rw [show n = (f d).2 from congrArg Prod.snd hd]; exact hF d
    · rw [BB_SS]; tauto
    · rw [BB_LL]; tauto
    · intro d _ hd
      have hd' : bL (f d) := (BB_LL _).1 ((hL d).2 hd)
      rw [BB_E _ _ b0 hd']
      have : bE (pt 0 n) (f d) ↔ G (f d).2 n := by unfold bE G; exact or_comm
      rw [this, hG _ (hF d)]
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d', ⟨h3, h4⟩, h5⟩
        have h6 : bL (f d') := (BB_LL _).1 ((hL d').2 h3)
        have : f d' = f d := Prod.ext (h6.trans hd'.symm) h5
        rw [← hf this]; exact h4
      · intro h; exact ⟨d, ⟨hd, h⟩, rfl⟩
    · intro d _ h; exact absurd h h2
  · by_cases h2 : RR m m
    · let U : Finset ℕ :=
        (Finset.univ.filter (fun d : D => SS (d : X) ∧ RR (d : X) m)).image (fun d : D => (f d).2)
      obtain ⟨n, hn, hG⟩ := G_wit F U
      have b0 : bL (pt 1 n) := rfl
      have b1 : ¬ bS (pt 1 n) := fun h => bSL _ ⟨h, b0⟩
      refine ⟨pt 1 n, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd; apply hn; rw [show n = (f d).2 from congrArg Prod.snd hd]; exact hF d
      · rw [BB_SS]; tauto
      · rw [BB_LL]; tauto
      · intro d h; exact absurd h h1
      · intro d hd _
        have hd' : bS (f d) := (BB_SS _).1 ((hS d).2 hd)
        rw [BB_E _ _ hd' b0]
        have : bE (f d) (pt 1 n) ↔ G (f d).2 n := Iff.rfl
        rw [this, hG _ (hF d)]
        simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨d', ⟨h3, h4⟩, h5⟩
          have h6 : bS (f d') := (BB_SS _).1 ((hS d').2 h3)
          have : f d' = f d := Prod.ext (h6.trans hd'.symm) h5
          rw [← hf this]; exact h4
        · intro h; exact ⟨d, ⟨hd, h⟩, rfl⟩
    · obtain ⟨n, hn, hG⟩ := G_wit F ∅
      refine ⟨pt 2 n, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd; apply hn; rw [show n = (f d).2 from congrArg Prod.snd hd]; exact hF d
      · rw [BB_SS]; exact iff_of_false (fun h : (2 : Fin 3) = 0 => absurd h (by decide)) h1
      · rw [BB_LL]; exact iff_of_false (fun h : (2 : Fin 3) = 1 => absurd h (by decide)) h2
      · intro d h; exact absurd h h1
      · intro d _ h; exact absurd h h2

lemma extPair {X : Type} [τ.Structure X] (hX : T X) : τ.IsExtensionPair X BB := by
  classical
  rw [isExtensionPair_iff_exists_embedding_closure_singleton_sup]
  intro S hS f m
  haveI : Finite S := Substructure.FG.finite hS
  haveI : Finite (S : Set X) := this
  have hm : ∀ x, x ∈ (Substructure.closure τ {m} ⊔ S : τ.Substructure X) → x ∉ S → x = m := by
    intro x hx hxS
    rw [← Substructure.closure_eq S, ← Substructure.closure_union,
      Substructure.mem_closure_iff_of_isRelational] at hx
    rcases hx with h | h
    · exact h
    · exact absurd h hxS
  have fS : ∀ x : S, SS (f x) ↔ SS (x : X) := fun x =>
    (emb_SS f x).trans (emb_SS S.subtype x).symm
  have fR : ∀ x y : S, RR (f x) (f y) ↔ RR (x : X) y := fun x y =>
    (emb_RR f x y).trans (emb_RR S.subtype x y).symm
  obtain ⟨b, hb0, hb1, hb2, hb3, hb4⟩ := one_point hX (S : Set X) (fun x => f x) f.injective
    fS (fun x => fR x x) m
  let W := (Substructure.closure τ {m} ⊔ S : τ.Substructure X)
  let g : W → BB := fun x => if h : (x : X) ∈ S then f ⟨x, h⟩ else b
  have g1 : ∀ (x : W) (h : (x : X) ∈ S), g x = f ⟨x, h⟩ := fun x h => dif_pos h
  have g2 : ∀ (x : W) (h : (x : X) ∉ S), g x = b := fun x h => dif_neg h
  have hW : T W := hX.of_emb W.subtype
  have wS : ∀ x : W, SS x ↔ SS (x : X) := fun x => (emb_SS W.subtype x).symm
  have wR : ∀ x y : W, RR x y ↔ RR (x : X) y := fun x y => (emb_RR W.subtype x y).symm
  refine ⟨mkEmbT hW BB_T g ?_ ?_ ?_ ?_, ?_⟩
  · intro x y hxy
    by_cases hx : (x : X) ∈ S <;> by_cases hy : (y : X) ∈ S
    · rw [g1 x hx, g1 y hy] at hxy
      have h3 := congrArg Subtype.val (f.injective hxy)
      exact Subtype.ext h3
    · rw [g1 x hx, g2 y hy] at hxy
      exact absurd hxy.symm (hb0 ⟨x, hx⟩)
    · rw [g2 x hx, g1 y hy] at hxy
      exact absurd hxy (hb0 ⟨y, hy⟩)
    · exact Subtype.ext ((hm _ x.2 hx).trans (hm _ y.2 hy).symm)
  · intro x
    rw [wS]
    by_cases hx : (x : X) ∈ S
    · rw [g1 x hx, fS]
    · rw [g2 x hx, hb1, hm _ x.2 hx]
  · intro x
    rw [wR]
    by_cases hx : (x : X) ∈ S
    · rw [g1 x hx, fR]
    · rw [g2 x hx, hb2, hm _ x.2 hx]
  · intro x y h1 h2
    rw [wS] at h1
    rw [wR] at h2 ⊢
    by_cases hx : (x : X) ∈ S <;> by_cases hy : (y : X) ∈ S
    · rw [g1 x hx, g1 y hy, fR]
    · rw [g1 x hx, g2 y hy]
      rw [hm _ y.2 hy] at h2 ⊢
      exact hb4 ⟨x, hx⟩ h1 h2
    · rw [g2 x hx, g1 y hy]
      rw [hm _ x.2 hx] at h1 ⊢
      exact hb3 ⟨y, hy⟩ h1 h2
    · rw [hm _ x.2 hx] at h1
      rw [hm _ y.2 hy] at h2
      exact absurd ⟨h1, h2, h2, h2⟩ (hX.t4 m m)
  · ext x
    exact (g1 (Substructure.inclusion le_sup_right x) x.2).symm

lemma BB_homog : τ.IsUltrahomogeneous BB :=
  (isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2 (extPair BB_T)

lemma embT {X : Type} [τ.Structure X] [Countable X] (hX : T X) : Nonempty (X ↪[τ] BB) := by
  obtain ⟨f, _⟩ := embedding_from_cg Structure.cg_of_countable default (extPair hX)
  exact ⟨f⟩

/-- Two embeddings agree on every finite set up to an automorphism. -/
lemma orbit {X : Type} [τ.Structure X] (f f' : X ↪[τ] BB) (t : Set X) (ht : t.Finite) :
    ∃ h : BB ≃[τ] BB, ∀ x ∈ t, h (f x) = f' x := by
  let S := Substructure.closure τ t
  have hS : S.FG := Substructure.fg_closure ht
  obtain ⟨h, hh⟩ := BB_homog (S.map f.toHom) (hS.map _)
    ((f'.comp S.subtype).comp (f.substructureEquivMap S).symm.toEmbedding)
  refine ⟨h, fun x hx => ?_⟩
  have hxS : x ∈ S := Substructure.subset_closure hx
  have := DFunLike.congr_fun hh (f.substructureEquivMap S ⟨x, hxS⟩)
  simpa using this.symm

lemma emb_closure (e : BB ↪[τ] BB) : (e : BB → BB) ∈ groupClosure (Aut τ BB) := by
  intro F
  obtain ⟨h, hh⟩ := orbit (Embedding.refl τ BB) e F F.finite_toSet
  exact ⟨h.toEquiv, ⟨h, rfl⟩, fun x hx => hh x hx⟩

/-- Free amalgamation of two copies of the dual along two embeddings of `X`. -/
lemma amalg {X : Type} [τ.Structure X] (f f' : X ↪[τ] BB) :
    ∃ e e' : BB ↪[τ] BB, ∀ x, e (f x) = e' (f' x) := by
  classical
  let D := BB ⊕ {c : BB // ∀ x, f' x ≠ c}
  let dS : D → Prop := Sum.elim bS (fun c => bS c.1)
  let dL : D → Prop := Sum.elim bL (fun c => bL c.1)
  let dE : D → D → Prop := fun p q => match p, q with
    | Sum.inl b, Sum.inl c => RR b c
    | Sum.inr b, Sum.inr c => RR b.1 c.1
    | Sum.inl b, Sum.inr c => ∀ x, f x = b → RR (f' x) c.1
    | Sum.inr c, Sum.inl b => ∀ x, f x = b → RR c.1 (f' x)
  have dSL : ∀ x, ¬ (dS x ∧ dL x) := by
    rintro (x | x)
    · exact bSL x
    · exact bSL x.1
  letI : τ.Structure D := mkT dS dL dE
  have hD : T D := mkT_T dS dL dE dSL
  haveI : Countable D := inferInstanceAs (Countable (BB ⊕ {c : BB // ∀ x, f' x ≠ c}))
  obtain ⟨j⟩ := embT hD
  have DS : ∀ x : D, SS x ↔ dS x := fun x => Iff.rfl
  have DL : ∀ x : D, RR x x ↔ dL x := fun x => mkT_LL _ _ _ _
  have DE : ∀ x y : D, dS x → dL y → (RR x y ↔ dE x y) := fun x y => mkT_E _ _ _ dSL x y
  let i1 : BB ↪[τ] D := mkEmbT BB_T hD Sum.inl Sum.inl_injective (fun x => Iff.rfl)
    (fun x => (DL _).trans (BB_LL x).symm)
    (fun x y hx hy => DE _ _ ((BB_SS x).1 hx) ((BB_LL y).1 hy))
  let g : BB → D := fun b => if h : ∃ x, f' x = b then Sum.inl (f h.choose)
    else Sum.inr ⟨b, fun x hx => h ⟨x, hx⟩⟩
  have g1 : ∀ x, g (f' x) = Sum.inl (f x) := by
    intro x
    have h : ∃ x', f' x' = f' x := ⟨x, rfl⟩
    have h2 : h.choose = x := f'.injective h.choose_spec
    change (if h : ∃ x', f' x' = f' x then _ else _) = _
    rw [dif_pos h, h2]
  have g2 : ∀ b (h : ∀ x, f' x ≠ b), g b = Sum.inr ⟨b, h⟩ := by
    intro b h
    exact dif_neg (fun ⟨x, hx⟩ => h x hx)
  have cs : ∀ b, (∃ x, b = f' x) ∨ (∀ x, f' x ≠ b) := by
    intro b
    by_cases h : ∃ x, b = f' x
    · exact Or.inl h
    · exact Or.inr (fun x hx => h ⟨x, hx.symm⟩)
  have sEq : ∀ x, SS (f x) ↔ SS (f' x) := fun x => (emb_SS f x).trans (emb_SS f' x).symm
  have rEq : ∀ x y, RR (f x) (f y) ↔ RR (f' x) (f' y) := fun x y =>
    (emb_RR f x y).trans (emb_RR f' x y).symm
  let i2 : BB ↪[τ] D := mkEmbT BB_T hD g (by
      intro b c hbc
      rcases cs b with ⟨x, rfl⟩ | hb <;> rcases cs c with ⟨y, rfl⟩ | hc
      · rw [g1, g1] at hbc
        rw [f.injective (Sum.inl_injective hbc)]
      · rw [g1, g2 c hc] at hbc; cases hbc
      · rw [g1, g2 b hb] at hbc; cases hbc
      · rw [g2 b hb, g2 c hc] at hbc
        exact congrArg Subtype.val (Sum.inr_injective hbc))
    (by
      intro b
      rcases cs b with ⟨x, rfl⟩ | hb
      · rw [g1]; exact sEq x
      · rw [g2 b hb]; exact Iff.rfl)
    (by
      intro b
      rcases cs b with ⟨x, rfl⟩ | hb
      · rw [g1, DL]; exact (BB_LL _).symm.trans (rEq x x)
      · rw [g2 b hb, DL]; exact (BB_LL _).symm)
    (by
      intro b c hb0 hc0
      rcases cs b with ⟨x, rfl⟩ | hb <;> rcases cs c with ⟨y, rfl⟩ | hc
      · rw [g1, g1, DE (Sum.inl (f x)) (Sum.inl (f y)) ((sEq x).2 hb0) ((BB_LL _).1 ((rEq y y).2 hc0))]; exact rEq x y
      · rw [g1, g2 c hc, DE (Sum.inl (f x)) (Sum.inr ⟨c, hc⟩) ((sEq x).2 hb0) ((BB_LL _).1 hc0)]
        constructor
        · intro h; exact h x rfl
        · intro h x' hx'; rw [f.injective hx']; exact h
      · rw [g1, g2 b hb, DE (Sum.inr ⟨b, hb⟩) (Sum.inl (f y)) hb0 ((BB_LL _).1 ((rEq y y).2 hc0))]
        constructor
        · intro h; exact h y rfl
        · intro h x' hx'; rw [f.injective hx']; exact h
      · rw [g2 b hb, g2 c hc, DE (Sum.inr ⟨b, hb⟩) (Sum.inr ⟨c, hc⟩) hb0 ((BB_LL _).1 hc0)])
  refine ⟨j.comp i1, j.comp i2, fun x => ?_⟩
  change j (Sum.inl (f x)) = j (g (f' x))
  rw [g1]

/-- A binary operation. -/
def toOp (f : (Fin 2 → BB) → BB) : Op BB 2 := f

/-- A structure on pairs that is preserved by automorphisms in each coordinate and by the swap
yields a canonical and pseudo cyclic operation. -/
lemma canon {inst : τ.Structure (Fin 2 → BB)} (f : (Fin 2 → BB) ↪[τ] BB)
    (hQ : ∀ h : Fin 2 → (BB ≃[τ] BB), ∃ Q : (Fin 2 → BB) ↪[τ] (Fin 2 → BB),
      ∀ p, Q p = fun j => h j (p j)) :
    Canonical (Aut τ BB) (toOp f) := by
  intro k a b hab
  have h1 : ∀ j, ∃ h : BB ≃[τ] BB, ∀ i, h (a j i) = b j i := by
    intro j
    obtain ⟨_, ⟨h, rfl⟩, hh⟩ := hab j
    exact ⟨h, hh⟩
  choose h hh using h1
  obtain ⟨Q, hQ⟩ := hQ h
  obtain ⟨e, he⟩ := orbit f (f.comp Q) (Set.range fun i : Fin k => fun j => a j i)
    (Set.finite_range _)
  refine ⟨e.toEquiv, ⟨e, rfl⟩, fun i => ?_⟩
  have h2 := he _ ⟨i, rfl⟩
  have h3 : Q (fun j => a j i) = fun j => b j i := by
    rw [hQ]; funext j; exact hh j i
  rw [Embedding.comp_apply, h3] at h2
  exact h2

lemma pseudo {inst : τ.Structure (Fin 2 → BB)} (f : (Fin 2 → BB) ↪[τ] BB)
    (hQ : ∃ Q : (Fin 2 → BB) ↪[τ] (Fin 2 → BB), ∀ p, Q p = p ∘ finRotate 2) :
    PseudoCyclic (Aut τ BB) (toOp f) := by
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨e, e', h⟩ := amalg f (f.comp Q)
  refine ⟨e, emb_closure e, e', emb_closure e', fun x => ?_⟩
  have := h x
  rw [Embedding.comp_apply, hQ] at this
  exact this

def mS (p : Fin 2 → BB) : Prop := SS (p 0) ∨ SS (p 1)
def mL (p : Fin 2 → BB) : Prop := RR (p 0) (p 0) ∧ RR (p 1) (p 1)
def mE (p q : Fin 2 → BB) : Prop := (SS (p 0) ∧ RR (p 0) (q 0)) ∨ (SS (p 1) ∧ RR (p 1) (q 1))

def nS (p : Fin 2 → BB) : Prop := SS (p 0) ∧ SS (p 1)
def nL (p : Fin 2 → BB) : Prop := RR (p 0) (p 0) ∨ RR (p 1) (p 1)
def nE (p q : Fin 2 → BB) : Prop :=
  (RR (q 0) (q 0) → RR (p 0) (q 0)) ∧ (RR (q 1) (q 1) → RR (p 1) (q 1))

lemma BB_SL (x : BB) : ¬ (SS x ∧ RR x x) := fun h => BB_T.t4 x x ⟨h.1, h.2, h.2, h.2⟩

lemma mSL (p : Fin 2 → BB) : ¬ (mS p ∧ mL p) := by
  have h0 := BB_SL (p 0)
  have h1 := BB_SL (p 1)
  unfold mS mL; tauto

lemma nSL (p : Fin 2 → BB) : ¬ (nS p ∧ nL p) := by
  have h0 := BB_SL (p 0)
  have h1 := BB_SL (p 1)
  unfold nS nL; tauto

/-- Maps of `mkT`-structures. -/
lemma mkT_map {A : Type} (S L : A → Prop) (E : A → A → Prop) (hSL : ∀ x, ¬ (S x ∧ L x))
    (Q : A → A) (hQ : Function.Injective Q) (h1 : ∀ x, S (Q x) ↔ S x) (h2 : ∀ x, L (Q x) ↔ L x)
    (h3 : ∀ x y, E (Q x) (Q y) ↔ E x y) :
    ∃ Q' : @Embedding τ A A (mkT S L E) (mkT S L E), ∀ x, Q' x = Q x := by
  letI := mkT S L E
  refine ⟨mkEmb Q hQ h1 (fun x y => ?_), fun x => rfl⟩
  rw [mkT_RR, mkT_RR, h1, h1, h2, h2, h3, h3, hQ.eq_iff, hQ.ne_iff]

lemma coord_inj (h : Fin 2 → (BB ≃[τ] BB)) :
    Function.Injective (fun (p : Fin 2 → BB) j => h j (p j)) := by
  intro p q hpq
  funext j
  exact (h j).injective (congrFun hpq j)

lemma rot_inj : Function.Injective (fun (p : Fin 2 → BB) => p ∘ finRotate 2) := by
  intro p q hpq
  funext j
  have := congrFun hpq ((finRotate 2).symm j)
  simpa using this

lemma aSS (h : BB ≃[τ] BB) (x : BB) : SS (h x) ↔ SS x := emb_SS h.toEmbedding x
lemma aRR (h : BB ≃[τ] BB) (x y : BB) : RR (h x) (h y) ↔ RR x y := emb_RR h.toEmbedding x y

lemma rot0 : finRotate 2 0 = 1 := by decide
lemma rot1 : finRotate 2 1 = 0 := by decide

/-- The embedding of the first product structure. -/
lemma exM : ∃ f : Op BB 2, Canonical (Aut τ BB) f ∧ PseudoCyclic (Aut τ BB) f ∧
    (∀ p, SS (f p) ↔ mS p) ∧
    (∀ p q, RR (f p) (f q) ↔ (p = q ∧ mL p) ∨
      (p ≠ q ∧ (mS p → mL q → mE p q) ∧ (mL p → mS q → ¬ mE q p))) := by
  letI := mkT mS mL mE
  obtain ⟨f⟩ := embT (mkT_T mS mL mE mSL)
  refine ⟨toOp f, canon f ?_, pseudo f ?_, fun p => (emb_SS f p).trans Iff.rfl,
    fun p q => (emb_RR f p q).trans (mkT_RR _ _ _ _ _)⟩
  · intro h
    refine mkT_map mS mL mE mSL _ (coord_inj h) (fun x => ?_) (fun x => ?_) (fun x y => ?_)
    · simp only [mS, aSS]
    · simp only [mL, aRR]
    · simp only [mE, aSS, aRR]
  · refine mkT_map mS mL mE mSL _ rot_inj (fun x => ?_) (fun x => ?_) (fun x y => ?_)
    · simp only [mS, Function.comp, rot0, rot1]; exact or_comm
    · simp only [mL, Function.comp, rot0, rot1]; exact and_comm
    · simp only [mE, Function.comp, rot0, rot1]; exact or_comm

/-- The embedding of the second product structure. -/
lemma exN : ∃ f : Op BB 2, Canonical (Aut τ BB) f ∧ PseudoCyclic (Aut τ BB) f ∧
    (∀ p, SS (f p) ↔ nS p) ∧
    (∀ p q, RR (f p) (f q) ↔ (p = q ∧ nL p) ∨
      (p ≠ q ∧ (nS p → nL q → nE p q) ∧ (nL p → nS q → ¬ nE q p))) := by
  letI := mkT nS nL nE
  obtain ⟨f⟩ := embT (mkT_T nS nL nE nSL)
  refine ⟨toOp f, canon f ?_, pseudo f ?_, fun p => (emb_SS f p).trans Iff.rfl,
    fun p q => (emb_RR f p q).trans (mkT_RR _ _ _ _ _)⟩
  · intro h
    refine mkT_map nS nL nE nSL _ (coord_inj h) (fun x => ?_) (fun x => ?_) (fun x y => ?_)
    · simp only [nS, aSS]
    · simp only [nL, aRR]
    · simp only [nE, aRR]
  · refine mkT_map nS nL nE nSL _ rot_inj (fun x => ?_) (fun x => ?_) (fun x y => ?_)
    · simp only [nS, Function.comp, rot0, rot1]; exact and_comm
    · simp only [nL, Function.comp, rot0, rot1]; exact or_comm
    · simp only [nE, Function.comp, rot0, rot1]; exact and_comm

lemma prop_heart (Sp0 Sp1 Lp0 Lp1 Sq0 Sq1 Lq0 Lq1 a0 a1 A0 A1 : Prop)
    (q0 : ¬ (Sq0 ∧ Lq0)) (q1 : ¬ (Sq1 ∧ Lq1))
    (d0 : ¬ (Sq0 ∧ A0 ∧ a0 ∧ Lp0)) (d1 : ¬ (Sq1 ∧ A1 ∧ a1 ∧ Lp1)) :
    (a0 ∧ a1 →
      ((Sp0 ∨ Sp1 → Lq0 ∧ Lq1 → (Sp0 ∧ a0) ∨ (Sp1 ∧ a1)) ∧
        (Lp0 ∧ Lp1 → Sq0 ∨ Sq1 → ¬ ((Sq0 ∧ A0) ∨ (Sq1 ∧ A1)))) ∧
      ((Sp0 ∧ Sp1 → Lq0 ∨ Lq1 → (Lq0 → a0) ∧ (Lq1 → a1)) ∧
        (Lp0 ∨ Lp1 → Sq0 ∧ Sq1 → ¬ ((Lp0 → A0) ∧ (Lp1 → A1))))) ∧
    (a0 ∨ a1 →
      ((Sp0 ∨ Sp1 → Lq0 ∧ Lq1 → (Sp0 ∧ a0) ∨ (Sp1 ∧ a1)) ∧
        (Lp0 ∧ Lp1 → Sq0 ∨ Sq1 → ¬ ((Sq0 ∧ A0) ∨ (Sq1 ∧ A1)))) ∨
      ((Sp0 ∧ Sp1 → Lq0 ∨ Lq1 → (Lq0 → a0) ∧ (Lq1 → a1)) ∧
        (Lp0 ∨ Lp1 → Sq0 ∧ Sq1 → ¬ ((Lp0 → A0) ∧ (Lp1 → A1))))) := by
  refine ⟨fun ⟨h0, h1⟩ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h => ?_⟩
  · grind
  · grind
  · grind
  · grind
  · by_cases v : (Sp0 ∨ Sp1) ∧ (Lq0 ∧ Lq1)
    · by_cases w : (Sp0 ∧ a0) ∨ (Sp1 ∧ a1)
      · left; grind
      · right; grind
    · by_cases u : (Lp0 ∧ Lp1) ∧ ((Sq0 ∧ A0) ∨ (Sq1 ∧ A1))
      · right; grind
      · left; grind

/-- The combinatorial heart: the two product structures together satisfy at most as many
violations as the two coordinates. -/
lemma heart (p q : Fin 2 → BB) :
    (RR (p 0) (q 0) ∧ RR (p 1) (q 1) →
      ((p = q ∧ mL p) ∨ (p ≠ q ∧ (mS p → mL q → mE p q) ∧ (mL p → mS q → ¬ mE q p))) ∧
      ((p = q ∧ nL p) ∨ (p ≠ q ∧ (nS p → nL q → nE p q) ∧ (nL p → nS q → ¬ nE q p)))) ∧
    (RR (p 0) (q 0) ∨ RR (p 1) (q 1) →
      ((p = q ∧ mL p) ∨ (p ≠ q ∧ (mS p → mL q → mE p q) ∧ (mL p → mS q → ¬ mE q p))) ∨
      ((p = q ∧ nL p) ∨ (p ≠ q ∧ (nS p → nL q → nE p q) ∧ (nL p → nS q → ¬ nE q p)))) := by
  by_cases h : p = q
  · subst h
    refine ⟨fun h => ⟨Or.inl ⟨rfl, h⟩, Or.inl ⟨rfl, Or.inl h.1⟩⟩, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · obtain ⟨h1, h2⟩ := prop_heart (SS (p 0)) (SS (p 1)) (RR (p 0) (p 0)) (RR (p 1) (p 1))
      (SS (q 0)) (SS (q 1)) (RR (q 0) (q 0)) (RR (q 1) (q 1)) (RR (p 0) (q 0)) (RR (p 1) (q 1))
      (RR (q 0) (p 0)) (RR (q 1) (p 1)) (BB_SL _) (BB_SL _)
      (BB_T.t4 (q 0) (p 0)) (BB_T.t4 (q 1) (p 1))
    refine ⟨fun a => ⟨Or.inr ⟨h, (h1 a).1⟩, Or.inr ⟨h, (h1 a).2⟩⟩, fun a => ?_⟩
    rcases h2 a with h3 | h3
    · exact Or.inl (Or.inr ⟨h, h3⟩)
    · exact Or.inr (Or.inr ⟨h, h3⟩)

open Classical in
lemma pen (P Q P' Q' : Prop) (c : ℝ≥0∞) (h1 : P ∧ Q → P' ∧ Q') (h2 : P ∨ Q → P' ∨ Q') :
    (if P' then 0 else c) + (if Q' then 0 else c) ≤ (if P then 0 else c) + (if Q then 0 else c) := by
  by_cases a : P <;> by_cases b : Q <;> by_cases a' : P' <;> by_cases b' : Q' <;>
    simp_all

instance : MeasurableSingletonClass (Op BB 2) := by
  letI : TopologicalSpace BB := ⊥
  haveI : DiscreteTopology BB := ⟨rfl⟩
  haveI : T1Space (Op BB 2) := inferInstanceAs (T1Space ((Fin 2 → BB) → BB))
  haveI : BorelSpace (Op BB 2) := ⟨rfl⟩
  infer_instance

lemma BB_dual : IsDual BB query := by
  intro A _ _
  have hq : A ⊨ query ↔ ∃ x y : A, SS x ∧ RR x y ∧ RR y x ∧ RR y y := by
    simp only [Sentence.Realize, Formula.Realize, query, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂,
      and_assoc]
    rfl
  rw [hq]
  constructor
  · rintro ⟨f⟩ ⟨x, y, h1, h2, h3, h4⟩
    exact BB_T.t4 (f x) (f y) ⟨hom_SS f h1, hom_RR f h2, hom_RR f h3, hom_RR f h4⟩
  · intro h
    have h' : ∀ x y : A, ¬ (SS x ∧ RR x y ∧ RR y x ∧ RR y y) := fun x y h1 => h ⟨x, y, h1⟩
    let cS : A → Prop := fun x => SS x
    let cL : A → Prop := fun x => RR x x
    let cE : A → A → Prop := fun x y => RR x y ∨ ¬ RR y x
    have hSL : ∀ x, ¬ (cS x ∧ cL x) := fun x hx => h' x x ⟨hx.1, hx.2, hx.2, hx.2⟩
    obtain ⟨f⟩ := @embT A (mkT cS cL cE) _ (mkT_T cS cL cE hSL)
    have f1 : ∀ x, SS (f x) ↔ cS x := fun x => (@emb_SS A BB (mkT cS cL cE) _ f x).trans Iff.rfl
    have f2 := fun x y => (@emb_RR A BB (mkT cS cL cE) _ f x y).trans (mkT_RR _ _ _ _ _)
    refine ⟨mkHom (fun x => f x) (fun x hx => (f1 x).2 hx) (fun x y hxy => (f2 x y).2 ?_)⟩
    by_cases e : x = y
    · subst e; exact Or.inl ⟨rfl, hxy⟩
    · refine Or.inr ⟨e, fun _ _ => Or.inl hxy, fun h1 h2 h3 => ?_⟩
      rcases h3 with h3 | h3
      · exact h' y x ⟨h2, h3, hxy, h1⟩
      · exact h3 hxy

/-- The universal sentence axiomatising the age of the dual. -/
def ax : τ.Sentence :=
  ∀' ∀' (((∼(&0 =' &1)) ⟹ ((symR.boundedFormula₂ (&0) (&1) ⊓ symR.boundedFormula₂ (&1) (&0)) ⊔
      ((symS.boundedFormula₁ (&0) ⊓ symR.boundedFormula₂ (&1) (&1)) ⊔
      (symR.boundedFormula₂ (&0) (&0) ⊓ symS.boundedFormula₁ (&1))))) ⊓
    (((∼(&0 =' &1)) ⟹ (symR.boundedFormula₂ (&0) (&1) ⊔ symR.boundedFormula₂ (&1) (&0))) ⊓
    ∼(symS.boundedFormula₁ (&0) ⊓ (symR.boundedFormula₂ (&0) (&1) ⊓
      (symR.boundedFormula₂ (&1) (&0) ⊓ symR.boundedFormula₂ (&1) (&1))))))

lemma ax_univ : BoundedFormula.IsUniversal ax := by
  have hS : ∀ t : τ.Term (Empty ⊕ Fin 2), (symS.boundedFormula₁ t).IsQF := fun t =>
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hR : ∀ t t' : τ.Term (Empty ⊕ Fin 2), (symR.boundedFormula₂ t t').IsQF := fun t t' =>
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hE : ∀ t t' : τ.Term (Empty ⊕ Fin 2), (t =' t').IsQF := fun t t' =>
    (BoundedFormula.IsAtomic.equal _ _).isQF
  refine BoundedFormula.IsUniversal.all (BoundedFormula.IsUniversal.all
    (BoundedFormula.IsUniversal.of_isQF ?_))
  exact (((hE _ _).not.imp (((hR _ _).inf (hR _ _)).sup (((hS _).inf (hR _ _)).sup
    ((hR _ _).inf (hS _))))).inf (((hE _ _).not.imp ((hR _ _).sup (hR _ _))).inf
    ((hS _).inf ((hR _ _).inf ((hR _ _).inf (hR _ _)))).not))

lemma ax_iff (A : Type) [τ.Structure A] : A ⊨ ax ↔ T A := by
  have h1 : A ⊨ ax ↔ ∀ x y : A, (¬ x = y → (RR x y ∧ RR y x) ∨ ((SS x ∧ RR y y) ∨ (RR x x ∧ SS y)))
      ∧ ((¬ x = y → RR x y ∨ RR y x) ∧ ¬ (SS x ∧ (RR x y ∧ (RR y x ∧ RR y y)))) := by
    simp only [Sentence.Realize, Formula.Realize, ax, BoundedFormula.realize_all,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂]
    rfl
  rw [h1]
  exact ⟨fun h => ⟨fun x y => (h x y).1, fun x y => (h x y).2.1, fun x y => (h x y).2.2⟩,
    fun h x y => ⟨h.t2 x y, h.t3 x y, h.t4 x y⟩⟩

lemma BB_fb : FinitelyBounded τ BB := by
  refine ⟨ax, ax_univ, fun A _ _ => ?_⟩
  rw [ax_iff]
  exact ⟨fun ⟨f⟩ => BB_T.of_emb f, fun h => embT h⟩

lemma improves_of (f g : Op BB 2) {k : ℕ} (V : (Fin k → BB) → ℝ≥0∞)
    (h : ∀ a : Fin 2 → Fin k → BB, V (f.app a) + V (g.app a) ≤ V (a 0) + V (a 1)) :
    Improves ((2⁻¹ : ℝ≥0∞) • Measure.dirac f + (2⁻¹ : ℝ≥0∞) • Measure.dirac g) V := by
  intro a
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul, ← mul_add, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right (h a) _

end C2

open C2 OMA.S_arxiv_2309_15654_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_15654_c2.main := by
  obtain ⟨f, f1, f2, f3, f4⟩ := exM
  obtain ⟨g, g1, g2, g3, g4⟩ := exN
  have hae : ∀ P : Op BB 2 → Prop, P f → P g →
      ∀ᵐ h ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac f + (2⁻¹ : ℝ≥0∞) • Measure.dirac g), P h := by
    intro P hf hg
    rw [ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; exact hf
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; exact hg
  refine ⟨BB, inferInstance, inferInstance, BB_dual, BB_homog, BB_fb,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac f + (2⁻¹ : ℝ≥0∞) • Measure.dirac g, ⟨?_⟩,
    hae _ f1 g1, hae _ f2 g2, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · intro σ n r
    refine improves_of f g _ (fun a => ?_)
    unfold cost
    cases r with
    | S =>
      refine pen _ _ _ _ _ ?_ ?_ <;>
      · rw [relS, relS, relS, relS]
        change _ → (_ : Prop)
        intro h
        have h1 := f3 (fun j => a j 0)
        have h2 := g3 (fun j => a j 0)
        first
          | exact ⟨h1.2 (Or.inl h.1), h2.2 h⟩
          | exact Or.inl (h1.2 h)
    | R =>
      have h1 := f4 (fun j => a j 0) (fun j => a j 1)
      have h2 := g4 (fun j => a j 0) (fun j => a j 1)
      obtain ⟨h3, h4⟩ := heart (fun j => a j 0) (fun j => a j 1)
      refine pen _ _ _ _ _ ?_ ?_
      · rw [relR, relR, relR, relR]
        intro h
        exact ⟨h1.2 (h3 h).1, h2.2 (h3 h).2⟩
      · rw [relR, relR, relR, relR]
        intro h
        exact (h4 h).imp h1.2 h2.2
