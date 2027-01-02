-- Credit: @CainMinami
import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1_H2_R3

namespace OMA.P_bouchet_H1

open Finset

/-! ### Module 1: Bidirected graphs, flows, switching, connectivity, paths -/

structure BGraph where
  V : Type
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  src : E → V
  tgt : E → V
  s : E → Bool
  t : E → Bool

instance (G : BGraph) : Fintype G.V := G.fV
instance (G : BGraph) : DecidableEq G.V := G.dV
instance (G : BGraph) : Fintype G.E := G.fE
instance (G : BGraph) : DecidableEq G.E := G.dE

def sgnA {A : Type*} [AddCommGroup A] (b : Bool) (a : A) : A :=
  if b then a else -a

@[simp] lemma sgnA_true {A : Type*} [AddCommGroup A] (a : A) : sgnA true a = a := rfl
@[simp] lemma sgnA_false {A : Type*} [AddCommGroup A] (a : A) : sgnA false a = -a := rfl

lemma sgnA_not {A : Type*} [AddCommGroup A] (b : Bool) (a : A) :
    sgnA (!b) a = -sgnA b a := by
  cases b <;> simp

lemma sgnA_neg {A : Type*} [AddCommGroup A] (b : Bool) (a : A) :
    sgnA b (-a) = -sgnA b a := by
  cases b <;> simp

lemma sgnA_add {A : Type*} [AddCommGroup A] (b : Bool) (a₁ a₂ : A) :
    sgnA b (a₁ + a₂) = sgnA b a₁ + sgnA b a₂ := by
  cases b <;> simp [add_comm]

@[simp] lemma sgnA_zero {A : Type*} [AddCommGroup A] (b : Bool) :
    sgnA b (0 : A) = 0 := by
  cases b <;> simp

lemma sgnA_eq_zero {A : Type*} [AddCommGroup A] (b : Bool) (a : A) :
    sgnA b a = 0 ↔ a = 0 := by
  cases b <;> simp

lemma sgnA_ne_add {A : Type*} [AddCommGroup A] {b₁ b₂ : Bool} (h : b₁ ≠ b₂) (a : A) :
    sgnA b₁ a + sgnA b₂ a = 0 := by
  cases b₁ <;> cases b₂ <;> simp_all

lemma sgnA_idem {A : Type*} [AddCommGroup A] (b : Bool) (a : A) :
    sgnA b (sgnA b a) = a := by
  cases b <;> simp

lemma sgnA_zmod2 (b : Bool) (a : ZMod 2) : sgnA b a = a := by
  cases b
  · revert a; decide
  · rfl

lemma sgnA_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B] (b : Bool) (x : A × B) :
    (sgnA b x).1 = sgnA b x.1 := by
  cases b <;> rfl

lemma sgnA_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B] (b : Bool) (x : A × B) :
    (sgnA b x).2 = sgnA b x.2 := by
  cases b <;> rfl

def BGraph.boundary {A : Type*} [AddCommGroup A] (G : BGraph) (f : G.E → A) (v : G.V) : A :=
  (∑ e : G.E, if G.src e = v then sgnA (G.s e) (f e) else 0) +
  (∑ e : G.E, if G.tgt e = v then sgnA (G.t e) (f e) else 0)

def BGraph.deg (G : BGraph) (v : G.V) : ℕ :=
  (∑ e : G.E, if G.src e = v then 1 else 0) +
  (∑ e : G.E, if G.tgt e = v then 1 else 0)

def BGraph.IsFlow {A : Type*} [AddCommGroup A] (G : BGraph) (f : G.E → A) : Prop :=
  ∀ v : G.V, G.boundary f v = 0

def BGraph.IsNZF {A : Type*} [AddCommGroup A] (G : BGraph) (f : G.E → A) : Prop :=
  (∀ e : G.E, f e ≠ 0) ∧ G.IsFlow f

def BGraph.FlowAdmissible (G : BGraph) : Prop :=
  ∃ φ : G.E → ℤ, G.IsNZF φ

def BGraph.AllPos (G : BGraph) : Prop :=
  ∀ e : G.E, G.s e ≠ G.t e

lemma BGraph.boundary_zero {A : Type*} [AddCommGroup A] (G : BGraph) (v : G.V) :
    G.boundary (fun _ => (0 : A)) v = 0 := by
  simp [BGraph.boundary]

lemma BGraph.boundary_add {A : Type*} [AddCommGroup A] (G : BGraph) (f g : G.E → A) (v : G.V) :
    G.boundary (fun e => f e + g e) v = G.boundary f v + G.boundary g v := by
  simp only [BGraph.boundary, sgnA_add]
  have h1 : ∀ (p : G.E → Prop) [DecidablePred p] (a b : G.E → A),
      (∑ e : G.E, if p e then a e + b e else 0) =
      (∑ e : G.E, if p e then a e else 0) + (∑ e : G.E, if p e then b e else 0) := by
    intro p _ a b
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [h1, h1]
  abel

lemma BGraph.boundary_neg {A : Type*} [AddCommGroup A] (G : BGraph) (f : G.E → A) (v : G.V) :
    G.boundary (fun e => -f e) v = -G.boundary f v := by
  simp only [BGraph.boundary, sgnA_neg]
  have h1 : ∀ (p : G.E → Prop) [DecidablePred p] (a : G.E → A),
      (∑ e : G.E, if p e then -a e else 0) = -(∑ e : G.E, if p e then a e else 0) := by
    intro p _ a
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [h1, h1, neg_add]

lemma BGraph.boundary_sub {A : Type*} [AddCommGroup A] (G : BGraph) (f g : G.E → A) (v : G.V) :
    G.boundary (fun e => f e - g e) v = G.boundary f v - G.boundary g v := by
  have h : (fun e => f e - g e) = (fun e => f e + (-g e)) := by ext e; exact sub_eq_add_neg _ _
  rw [h, G.boundary_add, G.boundary_neg, sub_eq_add_neg]

lemma BGraph.boundary_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (G : BGraph) (f : G.E → A × B) (v : G.V) :
    (G.boundary f v).1 = G.boundary (fun e => (f e).1) v := by
  simp only [BGraph.boundary, Prod.fst_add, Prod.fst_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> split_ifs <;> simp [sgnA_fst]

lemma BGraph.boundary_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (G : BGraph) (f : G.E → A × B) (v : G.V) :
    (G.boundary f v).2 = G.boundary (fun e => (f e).2) v := by
  simp only [BGraph.boundary, Prod.snd_add, Prod.snd_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> split_ifs <;> simp [sgnA_snd]

lemma BGraph.boundary_single {A : Type*} [AddCommGroup A] (G : BGraph) (e₀ : G.E) (a : A) (v : G.V) :
    G.boundary (fun e => if e = e₀ then a else 0) v =
    (if G.src e₀ = v then sgnA (G.s e₀) a else 0) +
    (if G.tgt e₀ = v then sgnA (G.t e₀) a else 0) := by
  unfold BGraph.boundary
  congr 1
  · rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ e₀)).elim
  · rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ e₀)).elim

lemma BGraph.sum_boundary_finset {A : Type*} [AddCommGroup A] (G : BGraph)
    (f : G.E → A) (X : Finset G.V) :
    ∑ v ∈ X, G.boundary f v =
    ∑ e : G.E, ((if G.src e ∈ X then sgnA (G.s e) (f e) else 0) +
                (if G.tgt e ∈ X then sgnA (G.t e) (f e) else 0)) := by
  simp only [BGraph.boundary, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_ite_eq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_ite_eq]

lemma BGraph.sum_boundary_allPos {A : Type*} [AddCommGroup A] (G : BGraph)
    (hpos : G.AllPos) (f : G.E → A) :
    ∑ v : G.V, G.boundary f v = 0 := by
  rw [G.sum_boundary_finset f Finset.univ]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [sgnA_ne_add (hpos e)]

lemma BGraph.sum_deg_finset (G : BGraph) (X : Finset G.V) :
    ∑ v ∈ X, G.deg v =
    ∑ e : G.E, ((if G.src e ∈ X then 1 else 0) + (if G.tgt e ∈ X then 1 else 0)) := by
  simp only [BGraph.deg, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_ite_eq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_ite_eq]

abbrev BGraph.switch (G : BGraph) (σ : G.V → Bool) : BGraph where
  V := G.V
  E := G.E
  fV := G.fV
  dV := G.dV
  fE := G.fE
  dE := G.dE
  src := G.src
  tgt := G.tgt
  s := fun e => xor (G.s e) (σ (G.src e))
  t := fun e => xor (G.t e) (σ (G.tgt e))

lemma BGraph.boundary_switch {A : Type*} [AddCommGroup A] (G : BGraph) (σ : G.V → Bool)
    (f : G.E → A) (v : G.V) :
    (G.switch σ).boundary f v = sgnA (!σ v) (G.boundary f v) := by
  unfold BGraph.boundary
  dsimp only [BGraph.switch]
  rw [sgnA_add]
  have h1 : ∀ (endpt : G.E → G.V) (sgn0 : G.E → Bool),
      (∑ e : G.E, if endpt e = v then sgnA (xor (sgn0 e) (σ (endpt e))) (f e) else 0) =
      sgnA (!σ v) (∑ e : G.E, if endpt e = v then sgnA (sgn0 e) (f e) else 0) := by
    intro endpt sgn0
    cases hσ : σ v <;> simp only [Bool.not_false, Bool.not_true, sgnA_true, sgnA_false]
    · refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rw [h, hσ]; cases sgn0 e <;> rfl
      · rfl
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rw [h, hσ]; cases sgn0 e <;> simp
      · simp
  rw [h1 G.src G.s, h1 G.tgt G.t]

lemma BGraph.deg_switch (G : BGraph) (σ : G.V → Bool) (v : G.V) :
    (G.switch σ).deg v = G.deg v := rfl

lemma BGraph.isFlow_switch {A : Type*} [AddCommGroup A] (G : BGraph) (σ : G.V → Bool)
    (f : G.E → A) : (G.switch σ).IsFlow f ↔ G.IsFlow f := by
  change (∀ v : G.V, (G.switch σ).boundary f v = 0) ↔ ∀ v : G.V, G.boundary f v = 0
  simp only [BGraph.boundary_switch, sgnA_eq_zero]

lemma BGraph.isNZF_switch {A : Type*} [AddCommGroup A] (G : BGraph) (σ : G.V → Bool)
    (f : G.E → A) : (G.switch σ).IsNZF f ↔ G.IsNZF f := by
  change ((∀ e : G.E, f e ≠ 0) ∧ (G.switch σ).IsFlow f) ↔ ((∀ e : G.E, f e ≠ 0) ∧ G.IsFlow f)
  rw [BGraph.isFlow_switch]

abbrev BGraph.toPos (G : BGraph) : BGraph where
  V := G.V
  E := G.E
  fV := G.fV
  dV := G.dV
  fE := G.fE
  dE := G.dE
  src := G.src
  tgt := G.tgt
  s := fun _ => true
  t := fun _ => false

lemma BGraph.toPos_allPos (G : BGraph) : G.toPos.AllPos := fun _ => by simp

def BGraph.cutEdges (G : BGraph) (X : Finset G.V) : Finset G.E :=
  Finset.univ.filter (fun e => (G.src e ∈ X) ≠ (G.tgt e ∈ X))

def BGraph.Adj (G : BGraph) (u v : G.V) : Prop :=
  ∃ e : G.E, (G.src e = u ∧ G.tgt e = v) ∨ (G.src e = v ∧ G.tgt e = u)

lemma BGraph.adj_symm (G : BGraph) {u v : G.V} (h : G.Adj u v) : G.Adj v u := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

def BGraph.Reach (G : BGraph) (u v : G.V) : Prop :=
  Relation.ReflTransGen G.Adj u v

lemma BGraph.reach_symm (G : BGraph) {u v : G.V} (h : G.Reach u v) : G.Reach v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (G.adj_symm hadj) ih

def BGraph.Connected (G : BGraph) : Prop :=
  ∀ u v : G.V, G.Reach u v

def BGraph.TwoEdgeConnected (G : BGraph) : Prop :=
  ∀ X : Finset G.V, X.Nonempty → X ≠ Finset.univ → 2 ≤ (G.cutEdges X).card

lemma BGraph.connected_iff_cutEdges_nonempty (G : BGraph) :
    G.Connected ↔ ∀ X : Finset G.V, X.Nonempty → X ≠ Finset.univ → (G.cutEdges X).Nonempty := by
  classical
  constructor
  · intro hconn X hne hnu
    obtain ⟨u, hu⟩ := hne
    have hcomp : ∃ w : G.V, w ∉ X := by
      by_contra hall
      push Not at hall
      apply hnu
      ext v; simp [hall v]
    obtain ⟨w, hw'⟩ := hcomp
    have hreach := hconn u w
    revert hw'
    induction hreach with
    | refl => intro hw'; exact (hw' hu).elim
    | @tail b c _ hadj ih =>
      intro hc
      by_cases hb : b ∈ X
      · rcases hadj with ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
        · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
          rw [hs, ht]; simp [hb, hc]
        · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
          rw [hs, ht]; simp [hb, hc]
      · exact ih hb
  · intro hcut u v
    let X : Finset G.V := Finset.univ.filter (fun w => G.Reach u w)
    by_contra hnr
    have huX : u ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hvX : v ∉ X := by simp [X, hnr]
    have hnu : X ≠ Finset.univ := fun heq => hvX (by rw [heq]; exact Finset.mem_univ v)
    obtain ⟨e, he⟩ := hcut X ⟨u, huX⟩ hnu
    have hne := (Finset.mem_filter.mp he).2
    by_cases hs : G.src e ∈ X
    · have ht : G.tgt e ∉ X := fun ht => hne (by simp [hs, ht])
      have hrs : G.Reach u (G.src e) := (Finset.mem_filter.mp hs).2
      have hrt : G.Reach u (G.tgt e) := Relation.ReflTransGen.tail hrs ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩)
    · have ht : G.tgt e ∈ X := by
        by_contra ht; exact hne (by simp [hs, ht])
      have hrt : G.Reach u (G.tgt e) := (Finset.mem_filter.mp ht).2
      have hrs : G.Reach u (G.src e) := Relation.ReflTransGen.tail hrt ⟨e, Or.inr ⟨rfl, rfl⟩⟩
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩)

lemma BGraph.TwoEdgeConnected.connected {G : BGraph} (h : G.TwoEdgeConnected) : G.Connected := by
  rw [G.connected_iff_cutEdges_nonempty]
  intro X hne hnu
  exact Finset.card_pos.mp (by have := h X hne hnu; omega)

lemma BGraph.allPos_flowAdmissible_connected_twoEdgeConnected {G : BGraph}
    (hpos : G.AllPos) (hfa : G.FlowAdmissible) (hconn : G.Connected) :
    G.TwoEdgeConnected := by
  obtain ⟨φ, hφ_nz, hφ_fl⟩ := hfa
  intro X hne hnu
  have hpos_card : 1 ≤ (G.cutEdges X).card :=
    Finset.card_pos.mpr ((G.connected_iff_cutEdges_nonempty.mp hconn) X hne hnu)
  by_contra hlt
  have hcard1 : (G.cutEdges X).card = 1 := by omega
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
  have hsum0 : ∑ v ∈ X, G.boundary φ v = 0 :=
    Finset.sum_eq_zero fun v _ => hφ_fl v
  rw [G.sum_boundary_finset φ X] at hsum0
  have hterm : ∀ e : G.E,
      (if G.src e ∈ X then sgnA (G.s e) (φ e) else 0) +
      (if G.tgt e ∈ X then sgnA (G.t e) (φ e) else 0) =
      if e = e₀ then
        (if G.src e₀ ∈ X then sgnA (G.s e₀) (φ e₀) else sgnA (G.t e₀) (φ e₀))
      else 0 := by
    intro e
    by_cases he : e = e₀
    · subst he
      have hmem : e ∈ G.cutEdges X := by rw [he₀]; simp
      have hdiff := (Finset.mem_filter.mp hmem).2
      by_cases hs : G.src e ∈ X
      · have ht : G.tgt e ∉ X := fun ht => hdiff (by simp [hs, ht])
        simp [hs, ht]
      · have ht : G.tgt e ∈ X := by by_contra ht; exact hdiff (by simp [hs, ht])
        simp [hs, ht]
    · have hnot : e ∉ G.cutEdges X := by rw [he₀]; simp [he]
      have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
        by_contra hdiff
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hdiff⟩)
      by_cases hs : G.src e ∈ X
      · have ht : G.tgt e ∈ X := by rw [← hsame]; exact hs
        simp [hs, ht, he, sgnA_ne_add (hpos e)]
      · have ht : G.tgt e ∉ X := by rw [← hsame]; exact hs
        simp [hs, ht, he]
  simp_rw [hterm] at hsum0
  rw [Finset.sum_ite_eq' Finset.univ e₀] at hsum0
  simp only [Finset.mem_univ, ↓reduceIte] at hsum0
  split_ifs at hsum0 <;> exact hφ_nz e₀ ((sgnA_eq_zero _ _).mp hsum0)

/-! #### Walks and simple paths -/

def BGraph.stepSrc (G : BGraph) (st : G.E × Bool) : G.V :=
  if st.2 then G.src st.1 else G.tgt st.1

def BGraph.stepTgt (G : BGraph) (st : G.E × Bool) : G.V :=
  if st.2 then G.tgt st.1 else G.src st.1

inductive BGraph.IsWalk (G : BGraph) : G.V → G.V → List (G.E × Bool) → Prop where
  | nil (v : G.V) : BGraph.IsWalk G v v []
  | cons {u v w : G.V} {st : G.E × Bool} {l : List (G.E × Bool)}
      (hs : G.stepSrc st = u) (ht : G.stepTgt st = v) (hl : BGraph.IsWalk G v w l) :
      BGraph.IsWalk G u w (st :: l)

def BGraph.walkVerts (G : BGraph) (u : G.V) : List (G.E × Bool) → List G.V
  | [] => [u]
  | st :: l => u :: G.walkVerts (G.stepTgt st) l

lemma BGraph.start_mem_walkVerts (G : BGraph) (u : G.V) (l : List (G.E × Bool)) :
    u ∈ G.walkVerts u l := by
  cases l <;> simp [BGraph.walkVerts]

lemma BGraph.end_mem_walkVerts {G : BGraph} {u w : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk u w l) : w ∈ G.walkVerts u l := by
  induction hl with
  | nil _ => simp [BGraph.walkVerts]
  | cons _ ht _ ih => simp [BGraph.walkVerts, ht, ih]

lemma BGraph.isWalk_append {G : BGraph} {u v w : G.V} {l₁ l₂ : List (G.E × Bool)}
    (h₁ : G.IsWalk u v l₁) (h₂ : G.IsWalk v w l₂) : G.IsWalk u w (l₁ ++ l₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs ht _ ih => exact BGraph.IsWalk.cons hs ht (ih h₂)

lemma BGraph.reach_iff_exists_walk (G : BGraph) (u v : G.V) :
    G.Reach u v ↔ ∃ l, G.IsWalk u v l := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], BGraph.IsWalk.nil u⟩
    | @tail b c _ hadj ih =>
      obtain ⟨l, hl⟩ := ih
      rcases hadj with ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · exact ⟨l ++ [(e, true)], G.isWalk_append hl (BGraph.IsWalk.cons hs ht (BGraph.IsWalk.nil c))⟩
      · exact ⟨l ++ [(e, false)], G.isWalk_append hl (BGraph.IsWalk.cons ht hs (BGraph.IsWalk.nil c))⟩
  · rintro ⟨l, hl⟩
    induction hl with
    | nil _ => exact Relation.ReflTransGen.refl
    | @cons a b c st _ hs ht _ ih =>
      have hadj : G.Adj a b := by
        cases hdir : st.2
        · refine ⟨st.1, Or.inr ⟨?_, ?_⟩⟩
          · simpa [BGraph.stepTgt, hdir] using ht
          · simpa [BGraph.stepSrc, hdir] using hs
        · refine ⟨st.1, Or.inl ⟨?_, ?_⟩⟩
          · simpa [BGraph.stepSrc, hdir] using hs
          · simpa [BGraph.stepTgt, hdir] using ht
      exact Relation.ReflTransGen.head hadj ih

lemma BGraph.isWalk_split_at_vert {G : BGraph} {u w x : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk u w l) (hx : x ∈ G.walkVerts u l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ G.IsWalk u x l₁ ∧ G.IsWalk x w l₂ := by
  induction hl with
  | nil =>
    simp only [BGraph.walkVerts, List.mem_singleton] at hx
    subst hx
    exact ⟨[], [], rfl, BGraph.IsWalk.nil _, BGraph.IsWalk.nil _⟩
  | @cons a b c st tl hs ht htl ih =>
    simp only [BGraph.walkVerts, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨[], st :: tl, rfl, BGraph.IsWalk.nil _, BGraph.IsWalk.cons hs ht htl⟩
    · rw [ht] at hmem
      obtain ⟨l₁, l₂, heq, h1, h2⟩ := ih hmem
      exact ⟨st :: l₁, l₂, by simp [heq], BGraph.IsWalk.cons hs ht h1, h2⟩

lemma BGraph.exists_simple_walk_pred {G : BGraph} (P : G.E × Bool → Prop) {u w : G.V}
    (hex : ∃ l, G.IsWalk u w l ∧ ∀ st ∈ l, P st) :
    ∃ l, G.IsWalk u w l ∧ (G.walkVerts u l).Nodup ∧ ∀ st ∈ l, P st := by
  classical
  have hexn : ∃ n, ∃ l, l.length = n ∧ G.IsWalk u w l ∧ ∀ st ∈ l, P st := by
    obtain ⟨l, hl, hP⟩ := hex
    exact ⟨l.length, l, rfl, hl, hP⟩
  obtain ⟨l, hlen, hl, hP⟩ := Nat.find_spec hexn
  refine ⟨l, hl, ?_, hP⟩
  by_contra hnd
  have hdrop : ∀ {a b : G.V} {p : List (G.E × Bool)},
      G.IsWalk a b p → (∀ st ∈ p, P st) → ¬ (G.walkVerts a p).Nodup →
      ∃ q, q.length < p.length ∧ G.IsWalk a b q ∧ ∀ st ∈ q, P st := by
    intro a b p hp hPp hnp
    induction hp with
    | @nil v =>
      exact (hnp (by simp [BGraph.walkVerts])).elim
    | @cons a₀ b₀ c₀ st tl hs ht htl ih =>
      simp only [BGraph.walkVerts, List.nodup_cons] at hnp
      push Not at hnp
      by_cases hmem : a₀ ∈ G.walkVerts (G.stepTgt st) tl
      · rw [ht] at hmem
        obtain ⟨l₁, l₂, heq, _, h2⟩ := G.isWalk_split_at_vert htl hmem
        refine ⟨l₂, ?_, h2, fun s hs' => hPp s (by rw [List.mem_cons]; right; rw [heq]; exact List.mem_append_right l₁ hs')⟩
        simp only [List.length_cons, heq, List.length_append]
        omega
      · have htlP : ∀ s ∈ tl, P s := fun s hs' => hPp s (List.mem_cons_of_mem st hs')
        obtain ⟨q, hqlen, hq, hPq⟩ := ih htlP (by rw [← ht]; exact hnp hmem)
        refine ⟨st :: q, by simp; omega, BGraph.IsWalk.cons hs ht hq, fun s hs' => ?_⟩
        rcases List.mem_cons.mp hs' with rfl | hs''
        · exact hPp s (List.mem_cons_self ..)
        · exact hPq s hs''
  obtain ⟨q, hqlen, hq, hPq⟩ := hdrop hl hP hnd
  exact Nat.find_min hexn (by omega) ⟨q, rfl, hq, hPq⟩

lemma BGraph.exists_simple_walk {G : BGraph} {u w : G.V} (h : G.Reach u w) :
    ∃ l, G.IsWalk u w l ∧ (G.walkVerts u l).Nodup := by
  obtain ⟨l, hl⟩ := (G.reach_iff_exists_walk u w).mp h
  obtain ⟨q, hq, hnd, _⟩ := G.exists_simple_walk_pred (fun _ => True) ⟨l, hl, fun _ _ => trivial⟩
  exact ⟨q, hq, hnd⟩

lemma BGraph.step_mem_walkVerts {G : BGraph} {u w : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk u w l) {st : G.E × Bool} (hst : st ∈ l) :
    G.stepSrc st ∈ G.walkVerts u l ∧ G.stepTgt st ∈ G.walkVerts u l := by
  induction hl with
  | nil _ => simp at hst
  | @cons a b c st' tl hs ht htl ih =>
    simp only [List.mem_cons] at hst
    rcases hst with rfl | hmem
    · constructor
      · simp [BGraph.walkVerts, hs]
      · simp only [BGraph.walkVerts, List.mem_cons]
        right
        rw [ht]
        exact G.start_mem_walkVerts b tl
    · obtain ⟨h1, h2⟩ := ih hmem
      rw [← ht] at h1 h2
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

lemma BGraph.edge_ends_mem_walkVerts {G : BGraph} {u w : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk u w l) {st : G.E × Bool} (hst : st ∈ l) :
    G.src st.1 ∈ G.walkVerts u l ∧ G.tgt st.1 ∈ G.walkVerts u l := by
  obtain ⟨h1, h2⟩ := G.step_mem_walkVerts hl hst
  cases hd : st.2
  · exact ⟨by simpa [BGraph.stepTgt, hd] using h2, by simpa [BGraph.stepSrc, hd] using h1⟩
  · exact ⟨by simpa [BGraph.stepSrc, hd] using h1, by simpa [BGraph.stepTgt, hd] using h2⟩

lemma BGraph.walk_nodup_edges {G : BGraph} {u w : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk u w l) (hnd : (G.walkVerts u l).Nodup) :
    (l.map Prod.fst).Nodup := by
  induction hl with
  | nil _ => simp
  | @cons a b c st tl hs ht htl ih =>
    simp only [BGraph.walkVerts, List.nodup_cons] at hnd
    rw [ht] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    obtain ⟨st', hst', heq⟩ := List.mem_map.mp hmem
    obtain ⟨h1, h2⟩ := G.edge_ends_mem_walkVerts htl hst'
    have ha : a = G.src st'.1 ∨ a = G.tgt st'.1 := by
      rw [heq]
      cases hd1 : st.2
      · right; simpa [BGraph.stepSrc, hd1] using hs.symm
      · left; simpa [BGraph.stepSrc, hd1] using hs.symm
    rcases ha with ha | ha
    · exact hnd.1 (ha ▸ h1)
    · exact hnd.1 (ha ▸ h2)

lemma BGraph.walk_boundary_zmod2 {G : BGraph} {u w : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk u w l) (hnd : (l.map Prod.fst).Nodup) (v : G.V) :
    G.boundary (fun e => if e ∈ (l.map Prod.fst).toFinset then (1 : ZMod 2) else 0) v =
    (if u = v then (1 : ZMod 2) else 0) + (if w = v then (1 : ZMod 2) else 0) := by
  induction hl with
  | @nil x =>
    simp only [List.map_nil, List.toFinset_nil, Finset.notMem_empty, ↓reduceIte,
      G.boundary_zero]
    split_ifs <;> decide
  | @cons a b c st tl hs ht htl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot : st.1 ∉ (tl.map Prod.fst).toFinset := by simpa using hnd.1
    have hfn : (fun e => if e ∈ ((st :: tl).map Prod.fst).toFinset then (1 : ZMod 2) else 0) =
        (fun e => (if e = st.1 then (1 : ZMod 2) else 0) +
                  (if e ∈ (tl.map Prod.fst).toFinset then (1 : ZMod 2) else 0)) := by
      ext e
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
      by_cases he : e = st.1
      · subst he; simp [hnot]
      · simp [he]
    rw [hfn, G.boundary_add, G.boundary_single, ih hnd.2]
    have hst : (if G.src st.1 = v then sgnA (G.s st.1) (1 : ZMod 2) else 0) +
        (if G.tgt st.1 = v then sgnA (G.t st.1) (1 : ZMod 2) else 0) =
        (if a = v then (1 : ZMod 2) else 0) + (if b = v then (1 : ZMod 2) else 0) := by
      simp only [sgnA_zmod2]
      cases hd : st.2
      · rw [add_comm]
        have hs' : G.tgt st.1 = a := by simpa [BGraph.stepSrc, hd] using hs
        have ht' : G.src st.1 = b := by simpa [BGraph.stepTgt, hd] using ht
        rw [hs', ht']
      · have hs' : G.src st.1 = a := by simpa [BGraph.stepSrc, hd] using hs
        have ht' : G.tgt st.1 = b := by simpa [BGraph.stepTgt, hd] using ht
        rw [hs', ht']
    rw [hst]
    by_cases hb : b = v
    · simp only [hb, ↓reduceIte]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      calc (if a = v then (1 : ZMod 2) else 0) + 1 + (1 + if c = v then 1 else 0)
          = (if a = v then 1 else 0) + ((1 : ZMod 2) + 1) + (if c = v then 1 else 0) := by abel
        _ = (if a = v then 1 else 0) + (if c = v then 1 else 0) := by rw [h2, add_zero]
    · simp [hb]

/-! #### Pushing flow along a walk in an all-positive graph & zero-sum realization -/

lemma BGraph.allPos_push_step {A : Type*} [AddCommGroup A] (G : BGraph) (hpos : G.AllPos)
    (st : G.E × Bool) (a : A) :
    ∃ f : G.E → A,
      (∀ e, e ≠ st.1 → f e = 0) ∧
      ∀ v : G.V, G.boundary f v =
        (if G.stepSrc st = v then a else 0) + (if G.stepTgt st = v then -a else 0) := by
  let val : A := if st.2 then sgnA (G.s st.1) a else sgnA (G.t st.1) a
  refine ⟨fun e => if e = st.1 then val else 0, fun e hne => if_neg hne, fun v => ?_⟩
  rw [G.boundary_single st.1 val v]
  cases hd : st.2
  · simp only [BGraph.stepSrc, BGraph.stepTgt, hd, Bool.false_eq_true, ↓reduceIte, val]
    rw [sgnA_idem]
    have hne : G.s st.1 = !G.t st.1 := by
      cases hs : G.s st.1 <;> cases ht : G.t st.1
      · exact (hpos st.1 (hs.trans ht.symm)).elim
      · rfl
      · rfl
      · exact (hpos st.1 (hs.trans ht.symm)).elim
    rw [hne, sgnA_not, sgnA_idem, add_comm]
  · simp only [BGraph.stepSrc, BGraph.stepTgt, hd, ↓reduceIte, val]
    rw [sgnA_idem]
    have hne : G.t st.1 = !G.s st.1 := by
      cases hs : G.s st.1 <;> cases ht : G.t st.1
      · exact (hpos st.1 (hs.trans ht.symm)).elim
      · rfl
      · rfl
      · exact (hpos st.1 (hs.trans ht.symm)).elim
    rw [hne, sgnA_not, sgnA_idem]

lemma BGraph.allPos_push_walk {A : Type*} [AddCommGroup A] (G : BGraph) (hpos : G.AllPos)
    {u w : G.V} {l : List (G.E × Bool)} (hl : G.IsWalk u w l) (a : A) :
    ∃ f : G.E → A, ∀ v : G.V, G.boundary f v =
      (if u = v then a else 0) + (if w = v then -a else 0) := by
  induction hl with
  | nil v =>
    refine ⟨fun _ => 0, fun x => ?_⟩
    rw [G.boundary_zero]
    split_ifs <;> simp
  | @cons u₀ v₀ w₀ st tl hs ht _ ih =>
    obtain ⟨f₁, _, hf₁⟩ := G.allPos_push_step hpos st a
    obtain ⟨f₂, hf₂⟩ := ih
    refine ⟨fun e => f₁ e + f₂ e, fun x => ?_⟩
    rw [G.boundary_add, hf₁ x, hf₂ x, hs, ht]
    by_cases hv : v₀ = x <;> simp [hv]

lemma BGraph.connected_realize_zero_sum {A : Type*} [AddCommGroup A] (G : BGraph)
    (hpos : G.AllPos) (hconn : G.Connected) :
    ∀ β : G.V → A, (∑ v : G.V, β v = 0) → ∃ f : G.E → A, ∀ v : G.V, G.boundary f v = β v := by
  classical
  have aux : ∀ n : ℕ, ∀ β : G.V → A,
      (Finset.univ.filter (fun v => β v ≠ 0)).card ≤ n →
      (∑ v : G.V, β v = 0) → ∃ f : G.E → A, ∀ v : G.V, G.boundary f v = β v := by
    intro n
    induction n with
    | zero =>
      intro β hcard _
      refine ⟨fun _ => 0, fun v => ?_⟩
      rw [G.boundary_zero]
      by_contra hne
      have hmem : v ∈ Finset.univ.filter (fun v => β v ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, Ne.symm hne⟩
      have hpos_c := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    | succ k ih =>
      intro β hcard hsum
      by_cases hall : ∀ v, β v = 0
      · exact ⟨fun _ => 0, fun v => by rw [G.boundary_zero, hall v]⟩
      · push Not at hall
        obtain ⟨u, hu⟩ := hall
        have hexw : ∃ w, w ≠ u ∧ β w ≠ 0 := by
          by_contra hno
          push Not at hno
          have : ∑ v : G.V, β v = β u := by
            rw [Finset.sum_eq_single u]
            · intro v _ hne; exact hno v hne
            · intro h; exact (h (Finset.mem_univ u)).elim
          exact hu (this.symm.trans hsum)
        obtain ⟨w, hwu, hβw⟩ := hexw
        obtain ⟨l, hl⟩ := (G.reach_iff_exists_walk u w).mp (hconn u w)
        obtain ⟨f₁, hf₁⟩ := G.allPos_push_walk hpos hl (β u)
        let β' : G.V → A := fun v => β v - G.boundary f₁ v
        have hsum' : ∑ v : G.V, β' v = 0 := by
          simp only [β', Finset.sum_sub_distrib, hsum, G.sum_boundary_allPos hpos f₁, sub_zero]
        have hsub : Finset.univ.filter (fun v => β' v ≠ 0) ⊆
            (Finset.univ.filter (fun v => β v ≠ 0)).erase u := by
          intro v hv
          have hv' : β' v ≠ 0 := (Finset.mem_filter.mp hv).2
          have hne_u : v ≠ u := by
            intro hvu; subst hvu
            apply hv'
            simp [β', hf₁ v, hwu]
          refine Finset.mem_erase.mpr ⟨hne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
          intro hzv
          apply hv'
          have hnw : v ≠ w := fun hvw => hβw (hvw ▸ hzv)
          simp [β', hf₁ v, hzv, Ne.symm hne_u, Ne.symm hnw]
        have hcard' : (Finset.univ.filter (fun v => β' v ≠ 0)).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          have h2 : u ∈ Finset.univ.filter (fun v => β v ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
          rw [Finset.card_erase_of_mem h2] at h1
          omega
        obtain ⟨f₂, hf₂⟩ := ih β' hcard' hsum'
        refine ⟨fun e => f₁ e + f₂ e, fun v => ?_⟩
        rw [G.boundary_add, hf₂ v]
        simp [β']
  intro β hsum
  exact aux (Finset.univ.filter (fun v => β v ≠ 0)).card β le_rfl hsum

/-! #### Induced subgraph & Spanning-tree switching dichotomy -/

abbrev BGraph.subgraph (G : BGraph) (X : Finset G.V) (F : Finset G.E)
    (hFE : ∀ e ∈ F, G.src e ∈ X ∧ G.tgt e ∈ X) : BGraph where
  V := {v : G.V // v ∈ X}
  E := {e : G.E // e ∈ F}
  src := fun e => ⟨G.src e.1, (hFE e.1 e.2).1⟩
  tgt := fun e => ⟨G.tgt e.1, (hFE e.1 e.2).2⟩
  s := fun e => G.s e.1
  t := fun e => G.t e.1

lemma BGraph.connected_spanning_tree_switch (G : BGraph) (hconn : G.Connected) [Nonempty G.V] :
    ∃ (σ : G.V → Bool) (T : Finset G.E),
      (∀ e ∈ T, (G.switch σ).s e ≠ (G.switch σ).t e) ∧
      (G.subgraph Finset.univ T (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).Connected := by
  classical
  let r : G.V := Classical.arbitrary G.V
  have liftUniv : ∀ (S : Finset G.V) (T : Finset G.E)
      (hT : ∀ e ∈ T, G.src e ∈ S ∧ G.tgt e ∈ S) {a b : {x // x ∈ S}},
      (G.subgraph S T hT).Reach a b →
      (G.subgraph Finset.univ T (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).Reach
        ⟨a.1, Finset.mem_univ _⟩ ⟨b.1, Finset.mem_univ _⟩ := by
    intro S T hT a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have h1' : G.src e.1 = _ := congrArg Subtype.val h1
        have h2' : G.tgt e.1 = _ := congrArg Subtype.val h2
        exact ⟨e, Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
      · have h1' : G.src e.1 = _ := congrArg Subtype.val h1
        have h2' : G.tgt e.1 = _ := congrArg Subtype.val h2
        exact ⟨e, Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
  have grow : ∀ n : ℕ, ∀ (S : Finset G.V) (T : Finset G.E) (σ : G.V → Bool),
      S.Nonempty →
      Fintype.card G.V - S.card ≤ n →
      (hT : ∀ e ∈ T, G.src e ∈ S ∧ G.tgt e ∈ S) →
      (∀ e ∈ T, (G.switch σ).s e ≠ (G.switch σ).t e) →
      (G.subgraph S T hT).Connected →
      ∃ (σ' : G.V → Bool) (T' : Finset G.E),
        (∀ e ∈ T', (G.switch σ').s e ≠ (G.switch σ').t e) ∧
        (G.subgraph Finset.univ T' (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).Connected := by
    intro n
    induction n with
    | zero =>
      intro S T σ _ hcard hT hpos hTc
      have hSuniv : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Finset.card_le_univ S
        omega
      refine ⟨σ, T, hpos, fun u v => ?_⟩
      have hu : u.1 ∈ S := hSuniv ▸ Finset.mem_univ u.1
      have hv : v.1 ∈ S := hSuniv ▸ Finset.mem_univ v.1
      exact liftUniv S T hT (hTc ⟨u.1, hu⟩ ⟨v.1, hv⟩)
    | succ k ih =>
      intro S T σ hSne hcard hT hpos hTc
      by_cases hSuniv : S = Finset.univ
      · refine ⟨σ, T, hpos, fun u v => ?_⟩
        have hu : u.1 ∈ S := hSuniv ▸ Finset.mem_univ u.1
        have hv : v.1 ∈ S := hSuniv ▸ Finset.mem_univ v.1
        exact liftUniv S T hT (hTc ⟨u.1, hu⟩ ⟨v.1, hv⟩)
      · obtain ⟨e₀, he₀⟩ := (G.connected_iff_cutEdges_nonempty.mp hconn) S hSne hSuniv
        have hdiff := (Finset.mem_filter.mp he₀).2
        have hor : (G.src e₀ ∈ S ∧ G.tgt e₀ ∉ S) ∨ (G.tgt e₀ ∈ S ∧ G.src e₀ ∉ S) := by
          by_cases hs : G.src e₀ ∈ S
          · exact Or.inl ⟨hs, fun ht => hdiff (by simp [hs, ht])⟩
          · exact Or.inr ⟨by by_contra ht; exact hdiff (by simp [hs, ht]), hs⟩
        let vnew : G.V := if G.src e₀ ∈ S then G.tgt e₀ else G.src e₀
        let vold : G.V := if G.src e₀ ∈ S then G.src e₀ else G.tgt e₀
        have hvnew_not : vnew ∉ S := by
          rcases hor with ⟨hs, ht⟩ | ⟨ht, hs⟩
          · simp [vnew, hs, ht]
          · simp [vnew, hs]
        have hvold_in : vold ∈ S := by
          rcases hor with ⟨hs, _⟩ | ⟨ht, hs⟩
          · simp [vold, hs]
          · simp [vold, hs, ht]
        let S' : Finset G.V := insert vnew S
        let T' : Finset G.E := insert e₀ T
        let want : Bool :=
          if G.src e₀ ∈ S then
            xor (G.t e₀) (!(xor (G.s e₀) (σ (G.src e₀))))
          else
            xor (G.s e₀) (!(xor (G.t e₀) (σ (G.tgt e₀))))
        let σ' : G.V → Bool := fun v => if v = vnew then want else σ v
        have hT' : ∀ e ∈ T', G.src e ∈ S' ∧ G.tgt e ∈ S' := by
          intro e he
          rcases Finset.mem_insert.mp he with heq | heT
          · rw [heq]
            rcases hor with ⟨hs, _⟩ | ⟨ht, hs⟩
            · exact ⟨Finset.mem_insert_of_mem hs, by simp [S', vnew, hs]⟩
            · exact ⟨by simp [S', vnew, hs], Finset.mem_insert_of_mem ht⟩
          · exact ⟨Finset.mem_insert_of_mem (hT e heT).1, Finset.mem_insert_of_mem (hT e heT).2⟩
        have hpos' : ∀ e ∈ T', (G.switch σ').s e ≠ (G.switch σ').t e := by
          intro e he
          rcases Finset.mem_insert.mp he with heq | heT
          · rw [heq]
            rcases hor with ⟨hs, ht⟩ | ⟨ht, hs⟩
            · have hvnew_eq : vnew = G.tgt e₀ := by simp [vnew, hs]
              have hsrc_ne : G.src e₀ ≠ vnew := fun h => hvnew_not (h ▸ hs)
              simp only [σ', hvnew_eq, ↓reduceIte,
                if_neg (by simpa [hvnew_eq] using hsrc_ne), want, hs]
              cases G.s e₀ <;> cases G.t e₀ <;> cases σ (G.src e₀) <;> decide
            · have hvnew_eq : vnew = G.src e₀ := by simp [vnew, hs]
              have htgt_ne : G.tgt e₀ ≠ vnew := fun h => hvnew_not (h ▸ ht)
              simp only [σ', hvnew_eq, ↓reduceIte,
                if_neg (by simpa [hvnew_eq] using htgt_ne), want, hs]
              cases G.s e₀ <;> cases G.t e₀ <;> cases σ (G.tgt e₀) <;> decide
          · have h1 : G.src e ≠ vnew := fun h => hvnew_not (h ▸ (hT e heT).1)
            have h2 : G.tgt e ≠ vnew := fun h => hvnew_not (h ▸ (hT e heT).2)
            simpa [BGraph.switch, σ', h1, h2] using hpos e heT
        have hTc' : (G.subgraph S' T' hT').Connected := by
          have liftS : ∀ {a b : {x // x ∈ S}}, (G.subgraph S T hT).Reach a b →
              (G.subgraph S' T' hT').Reach ⟨a.1, Finset.mem_insert_of_mem a.2⟩
                ⟨b.1, Finset.mem_insert_of_mem b.2⟩ := by
            intro a b hab
            induction hab with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hadj ih' =>
              refine Relation.ReflTransGen.tail ih' ?_
              rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · have h1' : G.src e.1 = _ := congrArg Subtype.val h1
                have h2' : G.tgt e.1 = _ := congrArg Subtype.val h2
                exact ⟨⟨e.1, Finset.mem_insert_of_mem e.2⟩,
                  Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
              · have h1' : G.src e.1 = _ := congrArg Subtype.val h1
                have h2' : G.tgt e.1 = _ := congrArg Subtype.val h2
                exact ⟨⟨e.1, Finset.mem_insert_of_mem e.2⟩,
                  Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
          have hadj_new : (G.subgraph S' T' hT').Adj
              ⟨vold, Finset.mem_insert_of_mem hvold_in⟩
              ⟨vnew, Finset.mem_insert_self vnew S⟩ := by
            refine ⟨⟨e₀, Finset.mem_insert_self e₀ T⟩, ?_⟩
            rcases hor with ⟨hs, _⟩ | ⟨ht, hs⟩
            · left; exact ⟨Subtype.ext (by simp [vold, hs]),
                Subtype.ext (by simp [vnew, hs])⟩
            · right; exact ⟨Subtype.ext (by simp [vnew, hs]),
                Subtype.ext (by simp [vold, hs])⟩
          have to_old : ∀ x : {v // v ∈ S'},
              (G.subgraph S' T' hT').Reach ⟨vold, Finset.mem_insert_of_mem hvold_in⟩ x := by
            intro x
            rcases Finset.mem_insert.mp x.2 with hx | hx
            · have : x = ⟨vnew, Finset.mem_insert_self vnew S⟩ := Subtype.ext hx
              rw [this]
              exact Relation.ReflTransGen.single hadj_new
            · exact liftS (hTc ⟨vold, hvold_in⟩ ⟨x.1, hx⟩)
          intro u v
          exact Relation.ReflTransGen.trans ((G.subgraph S' T' hT').reach_symm (to_old u)) (to_old v)
        have hcard' : Fintype.card G.V - S'.card ≤ k := by
          rw [Finset.card_insert_of_notMem hvnew_not]
          have hlt : S.card < Fintype.card G.V := by
            have hle := Finset.card_le_univ S
            by_contra hge
            exact hSuniv (Finset.eq_univ_of_card S (by omega))
          omega
        exact ih S' T' σ' ⟨vnew, Finset.mem_insert_self vnew S⟩ hcard' hT' hpos' hTc'
  exact grow (Fintype.card G.V) {r} ∅ (fun _ => false) (Finset.singleton_nonempty r)
    (by omega) (by simp) (by simp) (fun u v => by
      have : u = v := Subtype.ext (by
        have hu := Finset.mem_singleton.mp u.2
        have hv := Finset.mem_singleton.mp v.2
        exact hu.trans hv.symm)
      rw [this]
      exact Relation.ReflTransGen.refl)

lemma BGraph.connected_balanced_or_unbalanced_cycle (G : BGraph) (hconn : G.Connected) [Nonempty G.V] :
    (∃ σ : G.V → Bool, (G.switch σ).AllPos) ∨
    ∃ (σ : G.V → Bool) (X : Finset G.V) (F : Finset G.E) (e₀ : G.E)
      (hFX : ∀ e ∈ F, G.src e ∈ X ∧ G.tgt e ∈ X),
      X.Nonempty ∧ e₀ ∈ F ∧
      (G.switch σ).s e₀ = (G.switch σ).t e₀ ∧
      (∀ e ∈ F.erase e₀, (G.switch σ).s e ≠ (G.switch σ).t e) ∧
      (∀ v : G.V, G.boundary (fun e => if e ∈ F then (1 : ZMod 2) else 0) v = 0) ∧
      ((G.switch σ).subgraph X (F.erase e₀) (fun e he => hFX e (Finset.mem_of_mem_erase he))).Connected := by
  classical
  obtain ⟨σ, T, hTpos, hTconn⟩ := G.connected_spanning_tree_switch hconn
  by_cases hall : (G.switch σ).AllPos
  · exact Or.inl ⟨σ, hall⟩
  · right
    unfold BGraph.AllPos at hall
    push Not at hall
    obtain ⟨e₀, he₀_neg⟩ := hall
    have he₀_notT : e₀ ∉ T := fun h => hTpos e₀ h he₀_neg
    let H := G.subgraph Finset.univ T (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    obtain ⟨l, hl, hnd⟩ := H.exists_simple_walk (hTconn ⟨G.src e₀, Finset.mem_univ _⟩ ⟨G.tgt e₀, Finset.mem_univ _⟩)
    let lG : List (G.E × Bool) := l.map (fun st => (st.1.1, st.2))
    have hlG : G.IsWalk (G.src e₀) (G.tgt e₀) lG := by
      have aux : ∀ {u w : H.V} {p : List (H.E × Bool)},
          H.IsWalk u w p → G.IsWalk u.1 w.1 (p.map (fun st => (st.1.1, st.2))) := by
        intro u w p hp
        induction hp with
        | @nil v => exact BGraph.IsWalk.nil v.1
        | @cons a b c st tl hs ht _ ih =>
          refine BGraph.IsWalk.cons ?_ ?_ ih
          · cases hd : st.2 <;> simpa [BGraph.stepSrc, H, BGraph.subgraph, hd] using congrArg Subtype.val hs
          · cases hd : st.2 <;> simpa [BGraph.stepTgt, H, BGraph.subgraph, hd] using congrArg Subtype.val ht
      exact aux hl
    have hverts_eq : (H.walkVerts ⟨G.src e₀, Finset.mem_univ _⟩ l).map Subtype.val =
        G.walkVerts (G.src e₀) lG := by
      have aux : ∀ (u : H.V) (p : List (H.E × Bool)),
          (H.walkVerts u p).map Subtype.val = G.walkVerts u.1 (p.map (fun st => (st.1.1, st.2))) := by
        intro u p
        induction p generalizing u with
        | nil => rfl
        | cons st tl ih =>
          simp only [BGraph.walkVerts, List.map_cons]
          congr 1
          have hst : (H.stepTgt st).1 = G.stepTgt (st.1.1, st.2) := by
            cases hd : st.2 <;> simp [H, BGraph.subgraph, BGraph.stepTgt, hd]
          rw [ih, hst]
      exact aux _ l
    have hndG : (G.walkVerts (G.src e₀) lG).Nodup := by
      rw [← hverts_eq]
      exact hnd.map Subtype.val_injective
    have hndE : (lG.map Prod.fst).Nodup := G.walk_nodup_edges hlG hndG
    let X : Finset G.V := (G.walkVerts (G.src e₀) lG).toFinset
    let Fp : Finset G.E := (lG.map Prod.fst).toFinset
    have hFp_sub_T : Fp ⊆ T := by
      intro e he
      have : e ∈ lG.map Prod.fst := List.mem_toFinset.mp he
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp this
      obtain ⟨stH, _, rfl⟩ := List.mem_map.mp hst
      exact stH.1.2
    have he₀_notFp : e₀ ∉ Fp := fun h => he₀_notT (hFp_sub_T h)
    let F : Finset G.E := insert e₀ Fp
    have hFer : F.erase e₀ = Fp := Finset.erase_insert he₀_notFp
    have hFX : ∀ e ∈ F, G.src e ∈ X ∧ G.tgt e ∈ X := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heFp
      · exact ⟨List.mem_toFinset.mpr (G.start_mem_walkVerts _ _),
               List.mem_toFinset.mpr (G.end_mem_walkVerts hlG)⟩
      · have : e ∈ lG.map Prod.fst := List.mem_toFinset.mp heFp
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp this
        obtain ⟨h1, h2⟩ := G.edge_ends_mem_walkVerts hlG hst
        exact ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2⟩
    refine ⟨σ, X, F, e₀, hFX, ⟨G.src e₀, List.mem_toFinset.mpr (G.start_mem_walkVerts _ _)⟩,
      Finset.mem_insert_self e₀ Fp, he₀_neg, ?_, ?_, ?_⟩
    · intro e he
      rw [hFer] at he
      exact hTpos e (hFp_sub_T he)
    · intro v
      have hfn : (fun e => if e ∈ F then (1 : ZMod 2) else 0) =
          (fun e => (if e = e₀ then (1 : ZMod 2) else 0) + (if e ∈ Fp then (1 : ZMod 2) else 0)) := by
        ext e
        by_cases he : e = e₀
        · subst he; simp [F, he₀_notFp]
        · simp [F, he]
      rw [hfn, G.boundary_add, G.boundary_single, G.walk_boundary_zmod2 hlG hndE v]
      simp only [sgnA_zmod2]
      by_cases h1 : G.src e₀ = v <;> by_cases h2 : G.tgt e₀ = v <;>
        simp [h1, h2] <;> decide
    · let Ssub := (G.switch σ).subgraph X (F.erase e₀) (fun e he => hFX e (Finset.mem_of_mem_erase he))
      have walk_reach : ∀ {a b : G.V} {p : List (G.E × Bool)},
          G.IsWalk a b p → (∀ st ∈ p, st.1 ∈ F.erase e₀) →
          (ha : a ∈ X) → (hb : b ∈ X) → Ssub.Reach ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b p hp hmem ha hb
        induction hp with
        | nil _ => exact Relation.ReflTransGen.refl
        | @cons u₁ u₂ u₃ st tl hs ht htl ih =>
          have hstF : st.1 ∈ F.erase e₀ := hmem st (List.mem_cons_self ..)
          have hu₂ : u₂ ∈ X := by
            have hend := hFX st.1 (Finset.mem_of_mem_erase hstF)
            cases hd : st.2
            · rw [← ht]; simpa [BGraph.stepTgt, hd] using hend.1
            · rw [← ht]; simpa [BGraph.stepTgt, hd] using hend.2
          have hadj : Ssub.Adj ⟨u₁, ha⟩ ⟨u₂, hu₂⟩ := by
            refine ⟨⟨st.1, hstF⟩, ?_⟩
            cases hd : st.2
            · right
              exact ⟨Subtype.ext (by simpa [Ssub, BGraph.subgraph, BGraph.switch, BGraph.stepTgt, hd] using ht),
                     Subtype.ext (by simpa [Ssub, BGraph.subgraph, BGraph.switch, BGraph.stepSrc, hd] using hs)⟩
            · left
              exact ⟨Subtype.ext (by simpa [Ssub, BGraph.subgraph, BGraph.switch, BGraph.stepSrc, hd] using hs),
                     Subtype.ext (by simpa [Ssub, BGraph.subgraph, BGraph.switch, BGraph.stepTgt, hd] using ht)⟩
          exact Relation.ReflTransGen.head hadj (ih (fun s hs' => hmem s (List.mem_cons_of_mem st hs')) hu₂ hb)
      have from_root : ∀ x : Ssub.V, Ssub.Reach ⟨G.src e₀, List.mem_toFinset.mpr (G.start_mem_walkVerts _ _)⟩ x := by
        intro x
        have hx : x.1 ∈ G.walkVerts (G.src e₀) lG := List.mem_toFinset.mp x.2
        obtain ⟨l₁, l₂, heq, h1, _⟩ := G.isWalk_split_at_vert hlG hx
        refine walk_reach h1 ?_ _ x.2
        intro st hst
        rw [hFer]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, heq ▸ List.mem_append_left l₂ hst, rfl⟩)
      intro u v
      exact Relation.ReflTransGen.trans (Ssub.reach_symm (from_root u)) (from_root v)

/-! ### Module 2: Edge-Menger for k = 2 (two edge-disjoint simple paths) -/

def BGraph.walkFlow (G : BGraph) (l : List (G.E × Bool)) (e : G.E) : ℤ :=
  (l.map (fun st => if st.1 = e then (if st.2 then (1 : ℤ) else -1) else 0)).sum

lemma BGraph.walkFlow_nil (G : BGraph) (e : G.E) : G.walkFlow [] e = 0 := rfl

lemma BGraph.walkFlow_cons (G : BGraph) (st : G.E × Bool) (l : List (G.E × Bool)) (e : G.E) :
    G.walkFlow (st :: l) e =
    (if st.1 = e then (if st.2 then (1 : ℤ) else -1) else 0) + G.walkFlow l e := rfl

lemma BGraph.walkFlow_eq_zero_of_not_mem (G : BGraph) {l : List (G.E × Bool)} {e : G.E}
    (h : e ∉ l.map Prod.fst) : G.walkFlow l e = 0 := by
  induction l with
  | nil => rfl
  | cons st tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [G.walkFlow_cons, if_neg (Ne.symm h.1), zero_add, ih h.2]

lemma BGraph.walkFlow_nodup_values (G : BGraph) {l : List (G.E × Bool)}
    (hnd : (l.map Prod.fst).Nodup) (e : G.E) :
    (G.walkFlow l e = 0 ∧ e ∉ l.map Prod.fst) ∨
    (G.walkFlow l e = 1 ∧ (e, true) ∈ l) ∨
    (G.walkFlow l e = -1 ∧ (e, false) ∈ l) := by
  induction l with
  | nil => left; exact ⟨rfl, by simp⟩
  | cons st tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases he : st.1 = e
    · rw [G.walkFlow_cons, if_pos he, G.walkFlow_eq_zero_of_not_mem (he ▸ hnd.1), add_zero]
      cases hd : st.2
      · right; right
        have hst : st = (e, false) := Prod.ext he hd
        exact ⟨rfl, hst ▸ List.mem_cons_self ..⟩
      · right; left
        have hst : st = (e, true) := Prod.ext he hd
        exact ⟨rfl, hst ▸ List.mem_cons_self ..⟩
    · rw [G.walkFlow_cons, if_neg he, zero_add]
      rcases ih hnd.2 with ⟨h0, hnm⟩ | ⟨h1, hm⟩ | ⟨hm1, hm⟩
      · left; exact ⟨h0, by simp [Ne.symm he, hnm]⟩
      · right; left; exact ⟨h1, List.mem_cons_of_mem st hm⟩
      · right; right; exact ⟨hm1, List.mem_cons_of_mem st hm⟩

lemma BGraph.walkFlow_boundary_toPos {G : BGraph} {a b : G.V} {l : List (G.E × Bool)}
    (hl : G.IsWalk a b l) (v : G.V) :
    G.toPos.boundary (G.walkFlow l) v =
    (if a = v then (1 : ℤ) else 0) + (if b = v then -1 else 0) := by
  induction hl with
  | @nil x =>
    have : G.walkFlow [] = fun _ => 0 := rfl
    rw [this, G.toPos.boundary_zero]
    split_ifs <;> omega
  | @cons u₁ u₂ u₃ st tl hs ht _ ih =>
    have hfn : G.walkFlow (st :: tl) = fun e =>
        (if e = st.1 then (if st.2 then (1 : ℤ) else -1) else 0) + G.walkFlow tl e := by
      ext e
      rw [G.walkFlow_cons]
      by_cases he : st.1 = e
      · subst he; simp
      · simp [he, Ne.symm he]
    rw [hfn, G.toPos.boundary_add, G.toPos.boundary_single, ih]
    have hst : (if G.toPos.src st.1 = v then sgnA (G.toPos.s st.1) (if st.2 then (1 : ℤ) else -1) else 0) +
        (if G.toPos.tgt st.1 = v then sgnA (G.toPos.t st.1) (if st.2 then (1 : ℤ) else -1) else 0) =
        (if u₁ = v then (1 : ℤ) else 0) + (if u₂ = v then -1 else 0) := by
      dsimp only [BGraph.toPos]
      cases hd : st.2
      · have hs' : G.tgt st.1 = u₁ := by simpa [BGraph.stepSrc, hd] using hs
        have ht' : G.src st.1 = u₂ := by simpa [BGraph.stepTgt, hd] using ht
        simp [hs', ht', add_comm]
      · have hs' : G.src st.1 = u₁ := by simpa [BGraph.stepSrc, hd] using hs
        have ht' : G.tgt st.1 = u₂ := by simpa [BGraph.stepTgt, hd] using ht
        simp [hs', ht']
    rw [hst]
    by_cases hv : u₂ = v <;> simp [hv]

lemma BGraph.peel_directed_path (G : BGraph) (a b : G.V) (f : G.E → ℤ)
    (hfval : ∀ e, f e = -1 ∨ f e = 0 ∨ f e = 1)
    (ha : 0 < G.toPos.boundary f a)
    (hother : ∀ v : G.V, v ≠ a → v ≠ b → 0 ≤ G.toPos.boundary f v) :
    ∃ l : List (G.E × Bool),
      G.IsWalk a b l ∧ (G.walkVerts a l).Nodup ∧
      ∀ st ∈ l, f st.1 = if st.2 then 1 else -1 := by
  classical
  let okStep : G.E × Bool → Prop := fun st => f st.1 = if st.2 then 1 else -1
  let DAdj : G.V → G.V → Prop := fun u v => ∃ st, G.stepSrc st = u ∧ G.stepTgt st = v ∧ okStep st
  have reach_iff : ∀ u v, Relation.ReflTransGen DAdj u v ↔
      ∃ l, G.IsWalk u v l ∧ ∀ st ∈ l, okStep st := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact ⟨[], BGraph.IsWalk.nil u, by simp⟩
      | tail _ hadj ih =>
        obtain ⟨l, hl, hok⟩ := ih
        obtain ⟨st, hs, ht, hst⟩ := hadj
        refine ⟨l ++ [st], G.isWalk_append hl (BGraph.IsWalk.cons hs ht (BGraph.IsWalk.nil _)), ?_⟩
        intro s hs'
        rcases List.mem_append.mp hs' with h1 | h2
        · exact hok s h1
        · rw [List.mem_singleton.mp h2]; exact hst
    · rintro ⟨l, hl, hok⟩
      induction hl with
      | nil _ => exact Relation.ReflTransGen.refl
      | cons hs ht _ ih =>
        exact Relation.ReflTransGen.head ⟨_, hs, ht, hok _ (List.mem_cons_self ..)⟩
          (ih (fun s hs' => hok s (List.mem_cons_of_mem _ hs')))
  have hb_reach : Relation.ReflTransGen DAdj a b := by
    by_contra hnb
    let S : Finset G.V := Finset.univ.filter (fun v => Relation.ReflTransGen DAdj a v)
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.ReflTransGen.refl⟩
    have hbS : b ∉ S := by simp [S, hnb]
    have hpos_sum : 0 < ∑ v ∈ S, G.toPos.boundary f v := by
      have h1 : ∑ v ∈ S, G.toPos.boundary f v =
          G.toPos.boundary f a + ∑ v ∈ S.erase a, G.toPos.boundary f v :=
        (Finset.add_sum_erase S (G.toPos.boundary f) haS).symm
      rw [h1]
      have h2 : 0 ≤ ∑ v ∈ S.erase a, G.toPos.boundary f v := by
        refine Finset.sum_nonneg fun v hv => ?_
        have hva : v ≠ a := (Finset.mem_erase.mp hv).1
        have hvb : v ≠ b := fun h => hbS (h ▸ Finset.mem_of_mem_erase hv)
        exact hother v hva hvb
      omega
    have hnonpos_sum : ∑ v ∈ S, G.toPos.boundary f v ≤ 0 := by
      rw [G.toPos.sum_boundary_finset f S]
      refine Finset.sum_nonpos fun e _ => ?_
      dsimp only [BGraph.toPos, sgnA]
      simp only [↓reduceIte, Bool.false_eq_true]
      by_cases hs : G.src e ∈ S <;> by_cases ht : G.tgt e ∈ S
      · simp [hs, ht]
      · simp only [hs, ht, ↓reduceIte, add_zero]
        have hne1 : f e ≠ 1 := by
          intro h1
          have hrs : Relation.ReflTransGen DAdj a (G.src e) := (Finset.mem_filter.mp hs).2
          have hrt : Relation.ReflTransGen DAdj a (G.tgt e) :=
            Relation.ReflTransGen.tail hrs ⟨(e, true), rfl, rfl, h1⟩
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩)
        rcases hfval e with h | h | h <;> omega
      · simp only [hs, ht, ↓reduceIte, zero_add]
        have hnem1 : f e ≠ -1 := by
          intro hm1
          have hrt : Relation.ReflTransGen DAdj a (G.tgt e) := (Finset.mem_filter.mp ht).2
          have hrs : Relation.ReflTransGen DAdj a (G.src e) :=
            Relation.ReflTransGen.tail hrt ⟨(e, false), rfl, rfl, hm1⟩
          exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩)
        rcases hfval e with h | h | h <;> omega
      · simp [hs, ht]
    omega
  exact G.exists_simple_walk_pred okStep ((reach_iff a b).mp hb_reach)

lemma BGraph.two_edge_disjoint_paths (G : BGraph) (h2 : G.TwoEdgeConnected)
    {a b : G.V} (hab : a ≠ b) :
    ∃ (l₁ l₂ : List (G.E × Bool)),
      G.IsWalk a b l₁ ∧ (G.walkVerts a l₁).Nodup ∧
      G.IsWalk a b l₂ ∧ (G.walkVerts a l₂).Nodup ∧
      Disjoint (l₁.map Prod.fst).toFinset (l₂.map Prod.fst).toFinset := by
  classical
  obtain ⟨P, hP, hPnd⟩ := G.exists_simple_walk (h2.connected a b)
  have hPndE : (P.map Prod.fst).Nodup := G.walk_nodup_edges hP hPnd
  let fP : G.E → ℤ := G.walkFlow P
  have hfPval : ∀ e, fP e = -1 ∨ fP e = 0 ∨ fP e = 1 := by
    intro e
    rcases G.walkFlow_nodup_values hPndE e with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨hm1, _⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hm1
  let ResStep : G.E × Bool → Prop :=
    fun st => fP st.1 = 0 ∨ fP st.1 = if st.2 then -1 else 1
  let ResAdj : G.V → G.V → Prop :=
    fun u v => ∃ st, G.stepSrc st = u ∧ G.stepTgt st = v ∧ ResStep st
  have res_reach_iff : ∀ u v, Relation.ReflTransGen ResAdj u v ↔
      ∃ l, G.IsWalk u v l ∧ ∀ st ∈ l, ResStep st := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact ⟨[], BGraph.IsWalk.nil u, by simp⟩
      | tail _ hadj ih =>
        obtain ⟨l, hl, hok⟩ := ih
        obtain ⟨st, hs, ht, hst⟩ := hadj
        refine ⟨l ++ [st], G.isWalk_append hl (BGraph.IsWalk.cons hs ht (BGraph.IsWalk.nil _)), ?_⟩
        intro s hs'
        rcases List.mem_append.mp hs' with h1 | h2
        · exact hok s h1
        · rw [List.mem_singleton.mp h2]; exact hst
    · rintro ⟨l, hl, hok⟩
      induction hl with
      | nil _ => exact Relation.ReflTransGen.refl
      | cons hs ht _ ih =>
        exact Relation.ReflTransGen.head ⟨_, hs, ht, hok _ (List.mem_cons_self ..)⟩
          (ih (fun s hs' => hok s (List.mem_cons_of_mem _ hs')))
  have hb_res : Relation.ReflTransGen ResAdj a b := by
    by_contra hnb
    let R : Finset G.V := Finset.univ.filter (fun v => Relation.ReflTransGen ResAdj a v)
    have haR : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.ReflTransGen.refl⟩
    have hbR : b ∉ R := by simp [R, hnb]
    have hnu : R ≠ Finset.univ := fun heq => hbR (by rw [heq]; exact Finset.mem_univ b)
    have hcut2 : 2 ≤ (G.cutEdges R).card := h2 R ⟨a, haR⟩ hnu
    have hsum1 : ∑ v ∈ R, G.toPos.boundary fP v = 1 := by
      have hbd : ∀ v ∈ R, G.toPos.boundary fP v = if a = v then 1 else 0 := by
        intro v hv
        rw [G.walkFlow_boundary_toPos hP v]
        have hbv : b ≠ v := fun h => hbR (h ▸ hv)
        simp [hbv]
      rw [Finset.sum_congr rfl hbd]
      simp [Finset.sum_ite_eq, haR]
    have hsum_card : ∑ v ∈ R, G.toPos.boundary fP v = ((G.cutEdges R).card : ℤ) := by
      rw [G.toPos.sum_boundary_finset fP R]
      have hterm : ∀ e : G.E,
          (if G.toPos.src e ∈ R then sgnA (G.toPos.s e) (fP e) else 0) +
          (if G.toPos.tgt e ∈ R then sgnA (G.toPos.t e) (fP e) else 0) =
          if e ∈ G.cutEdges R then (1 : ℤ) else 0 := by
        intro e
        dsimp only [BGraph.toPos, sgnA]
        simp only [↓reduceIte, Bool.false_eq_true]
        by_cases hs : G.src e ∈ R <;> by_cases ht : G.tgt e ∈ R
        · have hnc : e ∉ G.cutEdges R := by simp [BGraph.cutEdges, hs, ht]
          simp [hs, ht, hnc]
        · have hc : e ∈ G.cutEdges R := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [hs, ht]⟩
          simp only [hs, ht, ↓reduceIte, add_zero, hc]
          have hno : ¬ (fP e = 0 ∨ fP e = -1) := by
            intro hor
            have hrs : Relation.ReflTransGen ResAdj a (G.src e) := (Finset.mem_filter.mp hs).2
            have hrt : Relation.ReflTransGen ResAdj a (G.tgt e) :=
              Relation.ReflTransGen.tail hrs ⟨(e, true), rfl, rfl, hor⟩
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩)
          rcases hfPval e with h | h | h <;> simp_all
        · have hc : e ∈ G.cutEdges R := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [hs, ht]⟩
          simp only [hs, ht, ↓reduceIte, zero_add, hc]
          have hno : ¬ (fP e = 0 ∨ fP e = 1) := by
            intro hor
            have hrt : Relation.ReflTransGen ResAdj a (G.tgt e) := (Finset.mem_filter.mp ht).2
            have hrs : Relation.ReflTransGen ResAdj a (G.src e) :=
              Relation.ReflTransGen.tail hrt ⟨(e, false), rfl, rfl, hor⟩
            exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩)
          rcases hfPval e with h | h | h <;> simp_all
        · have hnc : e ∉ G.cutEdges R := by simp [BGraph.cutEdges, hs, ht]
          simp [hs, ht, hnc]
      simp_rw [hterm]
      simp
    omega
  obtain ⟨Q, hQ, hQnd, hQres⟩ := G.exists_simple_walk_pred ResStep ((res_reach_iff a b).mp hb_res)
  have hQndE : (Q.map Prod.fst).Nodup := G.walk_nodup_edges hQ hQnd
  let f : G.E → ℤ := fun e => fP e + G.walkFlow Q e
  have hfval : ∀ e, f e = -1 ∨ f e = 0 ∨ f e = 1 := by
    intro e
    rcases G.walkFlow_nodup_values hQndE e with ⟨h0, _⟩ | ⟨h1, hm⟩ | ⟨hm1, hm⟩
    · simp only [f, h0, add_zero]; exact hfPval e
    · have hr := hQres (e, true) hm
      simp only [ResStep, ↓reduceIte] at hr
      rcases hr with hp0 | hpm1
      · right; right; simp [f, hp0, h1]
      · right; left; simp [f, hpm1, h1]
    · have hr := hQres (e, false) hm
      simp only [ResStep, Bool.false_eq_true, ↓reduceIte] at hr
      rcases hr with hp0 | hp1
      · left; simp [f, hp0, hm1]
      · right; left; simp [f, hp1, hm1]
  have hfbd : ∀ v : G.V, G.toPos.boundary f v =
      (if a = v then (2 : ℤ) else 0) + (if b = v then -2 else 0) := by
    intro v
    change G.toPos.boundary (fun e => fP e + G.walkFlow Q e) v = _
    rw [G.toPos.boundary_add, G.walkFlow_boundary_toPos hP v, G.walkFlow_boundary_toPos hQ v]
    by_cases h1 : a = v <;> by_cases h2 : b = v <;> simp [h1, h2]
  obtain ⟨l₁, hl₁, hl₁nd, hl₁ok⟩ := G.peel_directed_path a b f hfval
    (by rw [hfbd a]; simp [Ne.symm hab])
    (fun v hva hvb => by rw [hfbd v]; simp [Ne.symm hva, Ne.symm hvb])
  have hl₁ndE : (l₁.map Prod.fst).Nodup := G.walk_nodup_edges hl₁ hl₁nd
  let f' : G.E → ℤ := fun e => f e - G.walkFlow l₁ e
  have hf'val : ∀ e, f' e = -1 ∨ f' e = 0 ∨ f' e = 1 := by
    intro e
    rcases G.walkFlow_nodup_values hl₁ndE e with ⟨h0, _⟩ | ⟨h1, hm⟩ | ⟨hm1, hm⟩
    · simp only [f', h0, sub_zero]; exact hfval e
    · have hfe := hl₁ok (e, true) hm
      right; left; simp [f', hfe, h1]
    · have hfe := hl₁ok (e, false) hm
      right; left; simp [f', hfe, hm1]
  have hf'zero : ∀ e ∈ (l₁.map Prod.fst).toFinset, f' e = 0 := by
    intro e he
    have hmem : e ∈ l₁.map Prod.fst := List.mem_toFinset.mp he
    rcases G.walkFlow_nodup_values hl₁ndE e with ⟨_, hnm⟩ | ⟨h1, hm⟩ | ⟨hm1, hm⟩
    · exact (hnm hmem).elim
    · have hfe := hl₁ok (e, true) hm; simp [f', hfe, h1]
    · have hfe := hl₁ok (e, false) hm; simp [f', hfe, hm1]
  have hf'bd : ∀ v : G.V, G.toPos.boundary f' v =
      (if a = v then (1 : ℤ) else 0) + (if b = v then -1 else 0) := by
    intro v
    change G.toPos.boundary (fun e => f e - G.walkFlow l₁ e) v = _
    rw [G.toPos.boundary_sub, hfbd v, G.walkFlow_boundary_toPos hl₁ v]
    by_cases h1 : a = v <;> by_cases h2 : b = v <;> simp [h1, h2]
  obtain ⟨l₂, hl₂, hl₂nd, hl₂ok⟩ := G.peel_directed_path a b f' hf'val
    (by rw [hf'bd a]; simp [Ne.symm hab])
    (fun v hva hvb => by rw [hf'bd v]; simp [Ne.symm hva, Ne.symm hvb])
  refine ⟨l₁, l₂, hl₁, hl₁nd, hl₂, hl₂nd, ?_⟩
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hmem₂ : e ∈ l₂.map Prod.fst := List.mem_toFinset.mp he₂
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hmem₂
  have hnz := hl₂ok st hst
  have hz := hf'zero st.1 he₁
  rw [hz] at hnz
  cases hd : st.2 <;> simp [hd] at hnz


/-! ### Module 3: DeVos-Nurse (ordinary Z2 x Z3 NZF) & Seymour flow extension -/

lemma zmod3_nonzero_eq_or_neg {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b ∨ a = -b := by
  revert a b ha hb; decide

lemma zmod3_sum_nonzero_ge_two_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (target : ZMod 3) :
    ∃ g : ι → ZMod 3, (∀ i, g i ≠ 0) ∧ (∑ i : ι, g i) = target := by
  have aux : ∀ n : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
      Fintype.card α = n + 2 → ∀ t : ZMod 3,
      ∃ g : α → ZMod 3, (∀ i, g i ≠ 0) ∧ (∑ i : α, g i) = t := by
    intro n
    induction n with
    | zero =>
      intro α _ _ hc t
      have h2 : (Finset.univ : Finset α).card = 2 := by simpa using hc
      obtain ⟨i₁, i₂, hne, huniv⟩ := Finset.card_eq_two.mp h2
      have hex : ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ a + b = t := by
        revert t; decide
      obtain ⟨a, b, ha, hb, hab⟩ := hex
      refine ⟨fun i => if i = i₁ then a else b, fun i => by dsimp only; split_ifs <;> assumption, ?_⟩
      change ∑ i ∈ (Finset.univ : Finset α), (if i = i₁ then a else b) = t
      rw [huniv, Finset.sum_pair hne]
      simp [hne.symm, hab]
    | succ k ih =>
      intro α _ _ hc t
      have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      let i₀ : α := Classical.arbitrary α
      have hc' : Fintype.card {i : α // i ≠ i₀} = k + 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      obtain ⟨g', hg'nz, hg'sum⟩ := ih {i : α // i ≠ i₀} hc' (t - 1)
      refine ⟨fun i => if h : i = i₀ then 1 else g' ⟨i, h⟩, ?_, ?_⟩
      · intro i
        by_cases h : i = i₀
        · simp [h]
        · simp [h, hg'nz]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp only [↓reduceDIte]
        have hsub : ∑ x : {i : α // i ≠ i₀}, g' x =
            ∑ x ∈ Finset.univ.erase i₀, (if h : x = i₀ then (1 : ZMod 3) else g' ⟨x, h⟩) := by
          refine Finset.sum_nbij (fun x => x.1) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by simp [x.2])
        rw [← hsub, hg'sum]
        ring
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hcard
  exact aux n ι hn target

lemma zmod3_sum_nonzero_ge_two {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (sgn : ι → Bool) (target : ZMod 3) :
    ∃ g : ι → ZMod 3, (∀ i, g i ≠ 0) ∧ (∑ i : ι, sgnA (sgn i) (g i)) = target := by
  obtain ⟨g₀, hnz, hsum⟩ := zmod3_sum_nonzero_ge_two_pos hcard target
  refine ⟨fun i => sgnA (sgn i) (g₀ i), fun i => by dsimp only; exact (sgnA_eq_zero _ _).not.mpr (hnz i), ?_⟩
  simpa only [sgnA_idem] using hsum

abbrev BGraph.contractOn (G : BGraph) (X : Finset G.V) (K : Finset G.E) : BGraph where
  V := Option {v : G.V // v ∉ X}
  E := {e : G.E // e ∈ K}
  src := fun e => if h : G.src e.1 ∈ X then none else some ⟨G.src e.1, h⟩
  tgt := fun e => if h : G.tgt e.1 ∈ X then none else some ⟨G.tgt e.1, h⟩
  s := fun e => G.s e.1
  t := fun e => G.t e.1

lemma BGraph.contractOn_card_V (G : BGraph) (X : Finset G.V) (K : Finset G.E) :
    Fintype.card (G.contractOn X K).V = (Fintype.card G.V - X.card) + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl]
  simp

lemma BGraph.contractOn_twoEdgeConnected' (G : BGraph) (h2 : G.TwoEdgeConnected)
    (X : Finset G.V) (hX : X.Nonempty) (K : Finset G.E)
    (hdrop : ∀ e : G.E, e ∉ K → G.src e ∈ X ∧ G.tgt e ∈ X) :
    (G.contractOn X K).TwoEdgeConnected := by
  intro Y hYne hYnu
  let q : G.V → (G.contractOn X K).V := fun v => if h : v ∈ X then none else some ⟨v, h⟩
  let W : Finset G.V := Finset.univ.filter (fun v => q v ∈ Y)
  have hWne : W.Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    cases y with
    | none =>
      obtain ⟨x, hx⟩ := hX
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [q, hx, hy]⟩⟩
    | some v =>
      exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, by simp [q, v.2, hy]⟩⟩
  have hWnu : W ≠ Finset.univ := by
    intro heq
    apply hYnu
    ext y
    simp only [Finset.mem_univ, iff_true]
    cases y with
    | none =>
      obtain ⟨x, hx⟩ := hX
      have hxW : x ∈ W := heq ▸ Finset.mem_univ x
      simpa [W, q, hx] using hxW
    | some v =>
      have hvW : v.1 ∈ W := heq ▸ Finset.mem_univ v.1
      simpa [W, q, v.2] using hvW
  have hcut := h2 W hWne hWnu
  have hle : (G.cutEdges W).card ≤ ((G.contractOn X K).cutEdges Y).card := by
    have hsub : G.cutEdges W ⊆ ((G.contractOn X K).cutEdges Y).image Subtype.val := by
      intro e he
      have hdiff := (Finset.mem_filter.mp he).2
      have heK : e ∈ K := by
        by_contra hnot
        have hend := hdrop e hnot
        apply hdiff
        simp [W, q, hend.1, hend.2]
      refine Finset.mem_image.mpr ⟨⟨e, heK⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [W, q] using hdiff
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

lemma BGraph.contractOn_boundary_some {A : Type*} [AddCommGroup A] (G : BGraph)
    (X : Finset G.V) (K : Finset G.E) (hdrop : ∀ e : G.E, e ∉ K → G.src e ∈ X ∧ G.tgt e ∈ X)
    (f : G.E → A) (v : G.V) (hv : v ∉ X) :
    (G.contractOn X K).boundary (fun e => f e.1) (some ⟨v, hv⟩) = G.boundary f v := by
  unfold BGraph.boundary
  congr 1
  · trans (∑ e ∈ K, if G.src e = v then sgnA (G.s e) (f e) else 0)
    · rw [← Finset.sum_attach K]
      refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
      by_cases hs : G.src e.1 ∈ X
      · have hne : G.src e.1 ≠ v := fun h => hv (h ▸ hs)
        simp [hs, hne]
      · simp [hs]
    · rw [← Finset.sum_subset (Finset.subset_univ K)]
      intro e _ heK
      have hne : G.src e ≠ v := fun h => hv (h ▸ (hdrop e heK).1)
      simp [hne]
  · trans (∑ e ∈ K, if G.tgt e = v then sgnA (G.t e) (f e) else 0)
    · rw [← Finset.sum_attach K]
      refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
      by_cases ht : G.tgt e.1 ∈ X
      · have hne : G.tgt e.1 ≠ v := fun h => hv (h ▸ ht)
        simp [ht, hne]
      · simp [ht]
    · rw [← Finset.sum_subset (Finset.subset_univ K)]
      intro e _ heK
      have hne : G.tgt e ≠ v := fun h => hv (h ▸ (hdrop e heK).2)
      simp [hne]

lemma BGraph.contractOn_boundary_none {A : Type*} [AddCommGroup A] (G : BGraph)
    (X : Finset G.V) (K : Finset G.E) (f : {e : G.E // e ∈ K} → A) :
    (G.contractOn X K).boundary f none =
    ∑ e : {e : G.E // e ∈ K},
      ((if G.src e.1 ∈ X then sgnA (G.s e.1) (f e) else 0) +
       (if G.tgt e.1 ∈ X then sgnA (G.t e.1) (f e) else 0)) := by
  unfold BGraph.boundary
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  · by_cases hs : G.src e.1 ∈ X <;> simp [hs]
  · by_cases ht : G.tgt e.1 ∈ X <;> simp [ht]

lemma BGraph.ordinary_has_Z2xZ3_NZF :
    ∀ n : ℕ, ∀ (G : BGraph), Fintype.card G.V ≤ n →
      G.AllPos → G.TwoEdgeConnected → ∀ u : G.V,
      ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f ∧
        ∀ e : G.E, (G.src e = u ∨ G.tgt e = u) → (f e).1 = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro G hcard _ _ u
    have := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  | succ k ih =>
    intro G hcard hpos h2 u
    by_cases hV1 : Fintype.card G.V ≤ 1
    · refine ⟨fun _ => (0, 1), ⟨fun _ => by change ((0 : ZMod 2), (1 : ZMod 3)) ≠ 0; decide, fun v => ?_⟩, fun _ _ => rfl⟩
      unfold BGraph.boundary
      have huniq : ∀ x : G.V, x = v := fun x => by
        have : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp hV1
        exact Subsingleton.elim x v
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [huniq (G.src e), huniq (G.tgt e), sgnA_ne_add (hpos e)]
    · have hV2 : 2 ≤ Fintype.card G.V := by omega
      -- Check if G - u has a 1-edge-cut
      let bridgeCut (V₁ : Finset G.V) : Finset G.E :=
        Finset.univ.filter (fun e =>
          (G.src e ∈ V₁ ∧ G.tgt e ≠ u ∧ G.tgt e ∉ V₁) ∨
          (G.tgt e ∈ V₁ ∧ G.src e ≠ u ∧ G.src e ∉ V₁))
      by_cases hcut1 : ∃ V₁ : Finset G.V, u ∉ V₁ ∧ V₁.Nonempty ∧
          (∃ w : G.V, w ≠ u ∧ w ∉ V₁) ∧ (bridgeCut V₁).card = 1
      · obtain ⟨V₁, hu1, hV1ne, ⟨w₀, hw₀u, hw₀1⟩, hbc1⟩ := hcut1
        obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hbc1
        let V₂ : Finset G.V := (Finset.univ.erase u) \ V₁
        have hu2 : u ∉ V₂ := by simp [V₂]
        have hV2ne : V₂.Nonempty := ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw₀u, Finset.mem_univ _⟩, hw₀1⟩⟩
        have hdisj : Disjoint V₁ V₂ := Finset.disjoint_sdiff
        have hmemV : ∀ v : G.V, v = u ∨ v ∈ V₁ ∨ v ∈ V₂ := by
          intro v
          by_cases hv : v = u
          · exact Or.inl hv
          · by_cases h1 : v ∈ V₁
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, h1⟩))
        let X₁ : Finset G.V := insert u V₁
        let X₂ : Finset G.V := insert u V₂
        let K₁ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ V₂ ∨ G.tgt e ∈ V₂)
        let K₂ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ V₁ ∨ G.tgt e ∈ V₁)
        have hdrop₁ : ∀ e : G.E, e ∉ K₁ → G.src e ∈ X₁ ∧ G.tgt e ∈ X₁ := by
          intro e he
          have hnot : ¬ (G.src e ∈ V₂ ∨ G.tgt e ∈ V₂) := by simpa [K₁] using he
          push Not at hnot
          constructor
          · rcases hmemV (G.src e) with h | h | h
            · exact h ▸ Finset.mem_insert_self u V₁
            · exact Finset.mem_insert_of_mem h
            · exact (hnot.1 h).elim
          · rcases hmemV (G.tgt e) with h | h | h
            · exact h ▸ Finset.mem_insert_self u V₁
            · exact Finset.mem_insert_of_mem h
            · exact (hnot.2 h).elim
        have hdrop₂ : ∀ e : G.E, e ∉ K₂ → G.src e ∈ X₂ ∧ G.tgt e ∈ X₂ := by
          intro e he
          have hnot : ¬ (G.src e ∈ V₁ ∨ G.tgt e ∈ V₁) := by simpa [K₂] using he
          push Not at hnot
          constructor
          · rcases hmemV (G.src e) with h | h | h
            · exact h ▸ Finset.mem_insert_self u V₂
            · exact (hnot.1 h).elim
            · exact Finset.mem_insert_of_mem h
          · rcases hmemV (G.tgt e) with h | h | h
            · exact h ▸ Finset.mem_insert_self u V₂
            · exact (hnot.2 h).elim
            · exact Finset.mem_insert_of_mem h
        let G₁ := G.contractOn X₁ K₁
        let G₂ := G.contractOn X₂ K₂
        have hX1card : 2 ≤ X₁.card := by
          rw [Finset.card_insert_of_notMem hu1]
          have := Finset.card_pos.mpr hV1ne; omega
        have hX2card : 2 ≤ X₂.card := by
          rw [Finset.card_insert_of_notMem hu2]
          have := Finset.card_pos.mpr hV2ne; omega
        have hc1 : Fintype.card G₁.V ≤ k := by
          rw [G.contractOn_card_V X₁ K₁]; omega
        have hc2 : Fintype.card G₂.V ≤ k := by
          rw [G.contractOn_card_V X₂ K₂]; omega
        obtain ⟨f₁, hf₁nzf, hf₁u⟩ := ih G₁ hc1 (fun e => hpos e.1)
          (G.contractOn_twoEdgeConnected' h2 X₁ (Finset.insert_nonempty u V₁) K₁ hdrop₁) none
        obtain ⟨f₂, hf₂nzf, hf₂u⟩ := ih G₂ hc2 (fun e => hpos e.1)
          (G.contractOn_twoEdgeConnected' h2 X₂ (Finset.insert_nonempty u V₂) K₂ hdrop₂) none
        have he₀_mem : e₀ ∈ bridgeCut V₁ := by rw [he₀_eq]; simp
        have he₀_ends := (Finset.mem_filter.mp he₀_mem).2
        have he₀K₁ : e₀ ∈ K₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases he₀_ends with ⟨_, htu, ht1⟩ | ⟨_, hsu, hs1⟩
          · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htu, Finset.mem_univ _⟩, ht1⟩
          · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hsu, Finset.mem_univ _⟩, hs1⟩
        have he₀K₂ : e₀ ∈ K₂ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases he₀_ends with ⟨hs1, _, _⟩ | ⟨ht1, _, _⟩
          · left; exact hs1
          · right; exact ht1
        have hK12 : ∀ e : G.E, e ∈ K₁ → e ∈ K₂ → e = e₀ := by
          intro e h1 h2'
          have hmem : e ∈ bridgeCut V₁ := by
            have h1' := (Finset.mem_filter.mp h1).2
            have h2'' := (Finset.mem_filter.mp h2').2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
            rcases h2'' with hs1 | ht1
            · rcases h1' with hs2 | ht2
              · exact (Finset.disjoint_left.mp hdisj hs1 hs2).elim
              · left
                exact ⟨hs1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp ht2).1).1,
                  (Finset.mem_sdiff.mp ht2).2⟩
            · rcases h1' with hs2 | ht2
              · right
                exact ⟨ht1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs2).1).1,
                  (Finset.mem_sdiff.mp hs2).2⟩
              · exact (Finset.disjoint_left.mp hdisj ht1 ht2).elim
          rw [he₀_eq] at hmem
          exact Finset.mem_singleton.mp hmem
        have hf₁e₀_fst : (f₁ ⟨e₀, he₀K₁⟩).1 = 0 := by
          apply hf₁u ⟨e₀, he₀K₁⟩
          rcases he₀_ends with ⟨hs1, _, _⟩ | ⟨ht1, _, _⟩
          · left; simp [G₁, X₁, hs1]
          · right; simp [G₁, X₁, ht1]
        have hf₂e₀_fst : (f₂ ⟨e₀, he₀K₂⟩).1 = 0 := by
          apply hf₂u ⟨e₀, he₀K₂⟩
          rcases he₀_ends with ⟨_, htu, ht1⟩ | ⟨_, hsu, hs1⟩
          · right
            have ht2 : G.tgt e₀ ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htu, Finset.mem_univ _⟩, ht1⟩
            simp [G₂, X₂, ht2]
          · left
            have hs2 : G.src e₀ ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hsu, Finset.mem_univ _⟩, hs1⟩
            simp [G₂, X₂, hs2]
        have hf₁e₀_snd : (f₁ ⟨e₀, he₀K₁⟩).2 ≠ 0 := by
          intro h0; exact hf₁nzf.1 ⟨e₀, he₀K₁⟩ (Prod.ext hf₁e₀_fst h0)
        have hf₂e₀_snd : (f₂ ⟨e₀, he₀K₂⟩).2 ≠ 0 := by
          intro h0; exact hf₂nzf.1 ⟨e₀, he₀K₂⟩ (Prod.ext hf₂e₀_fst h0)
        let f₁' : G₁.E → ZMod 2 × ZMod 3 :=
          if (f₁ ⟨e₀, he₀K₁⟩).2 = (f₂ ⟨e₀, he₀K₂⟩).2 then f₁ else fun e => -f₁ e
        have hf₁'nzf : G₁.IsNZF f₁' := by
          unfold f₁'
          split_ifs
          · exact hf₁nzf
          · exact ⟨fun e => neg_ne_zero.mpr (hf₁nzf.1 e),
                   fun v => by rw [G₁.boundary_neg, hf₁nzf.2 v, neg_zero]⟩
        have hf₁'u : ∀ e : G₁.E, (G₁.src e = none ∨ G₁.tgt e = none) → (f₁' e).1 = 0 := by
          intro e he
          unfold f₁'
          split_ifs
          · exact hf₁u e he
          · simp [hf₁u e he]
        have hmatch : f₁' ⟨e₀, he₀K₁⟩ = f₂ ⟨e₀, he₀K₂⟩ := by
          apply Prod.ext
          · rw [hf₁'u ⟨e₀, he₀K₁⟩ (by
              rcases he₀_ends with ⟨hs1, _, _⟩ | ⟨ht1, _, _⟩
              · left; simp [G₁, X₁, hs1]
              · right; simp [G₁, X₁, ht1]), hf₂e₀_fst]
          · unfold f₁'
            split_ifs with heq
            · exact heq
            · rcases zmod3_nonzero_eq_or_neg hf₁e₀_snd hf₂e₀_snd with h | h
              · exact (heq h).elim
              · simp [h]
        let f : G.E → ZMod 2 × ZMod 3 := fun e =>
          if h1 : e ∈ K₁ then f₁' ⟨e, h1⟩
          else if h2' : e ∈ K₂ then f₂ ⟨e, h2'⟩
          else (0, 1)
        have hf_on_K₁ : ∀ e : G₁.E, f e.1 = f₁' e := fun e => by simp [f, e.2]
        have hf_on_K₂ : ∀ e : G₂.E, f e.1 = f₂ e := by
          intro e
          by_cases h1 : e.1 ∈ K₁
          · have heq : e.1 = e₀ := hK12 e.1 h1 e.2
            have he1 : (⟨e.1, h1⟩ : G₁.E) = ⟨e₀, he₀K₁⟩ := Subtype.ext heq
            have he2 : e = ⟨e₀, he₀K₂⟩ := Subtype.ext heq
            change (if h : e.1 ∈ K₁ then f₁' ⟨e.1, h⟩ else if h2' : e.1 ∈ K₂ then f₂ ⟨e.1, h2'⟩ else (0, 1)) = f₂ e
            rw [dif_pos h1, he1, he2, hmatch]
          · simp [f, h1, e.2]
        refine ⟨f, ⟨?_, ?_⟩, ?_⟩
        · intro e
          unfold f
          split_ifs with h1 h2'
          · exact hf₁'nzf.1 ⟨e, h1⟩
          · exact hf₂nzf.1 ⟨e, h2'⟩
          · decide
        · have hbd_ne : ∀ v : G.V, v ≠ u → G.boundary f v = 0 := by
            intro v hvu
            rcases hmemV v with hv | hv1 | hv2
            · exact (hvu hv).elim
            · have hvX2 : v ∉ X₂ := by
                simp only [X₂, Finset.mem_insert, not_or]
                exact ⟨hvu, Finset.disjoint_left.mp hdisj hv1⟩
              rw [← G.contractOn_boundary_some X₂ K₂ hdrop₂ f v hvX2]
              have hfun : (fun e : G₂.E => f e.1) = f₂ := funext hf_on_K₂
              rw [hfun]
              exact hf₂nzf.2 (some ⟨v, hvX2⟩)
            · have hvX1 : v ∉ X₁ := by
                simp only [X₁, Finset.mem_insert, not_or]
                exact ⟨hvu, Finset.disjoint_right.mp hdisj hv2⟩
              rw [← G.contractOn_boundary_some X₁ K₁ hdrop₁ f v hvX1]
              have hfun : (fun e : G₁.E => f e.1) = f₁' := funext hf_on_K₁
              rw [hfun]
              exact hf₁'nzf.2 (some ⟨v, hvX1⟩)
          intro v
          by_cases hv : v = u
          · subst hv
            have htot := G.sum_boundary_allPos hpos f
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at htot
            have hrest : ∑ w ∈ Finset.univ.erase v, G.boundary f w = 0 :=
              Finset.sum_eq_zero fun w hw => hbd_ne w (Finset.mem_erase.mp hw).1
            rw [hrest, add_zero] at htot
            exact htot
          · exact hbd_ne v hv
        · intro e heu
          unfold f
          split_ifs with h1 h2'
          · apply hf₁'u ⟨e, h1⟩
            rcases heu with hs | ht
            · left; simp [G₁, X₁, hs]
            · right; simp [G₁, X₁, ht]
          · apply hf₂u ⟨e, h2'⟩
            rcases heu with hs | ht
            · left; simp [G₂, X₂, hs]
            · right; simp [G₂, X₂, ht]
          · rfl
      · -- Case 2: G - u has NO 1-edge-cut
        push Not at hcut1
        have hexv : ∃ v₀ : G.V, v₀ ≠ u := by
          by_contra hall
          push Not at hall
          have hsub : Subsingleton G.V := ⟨fun a b => (hall a).trans (hall b).symm⟩
          have := Fintype.card_le_one_iff_subsingleton.mpr hsub
          omega
        obtain ⟨v₀, hv₀u⟩ := hexv
        let Vu : Finset G.V := Finset.univ.erase u
        let Eu : Finset G.E := Finset.univ.filter (fun e => G.src e ≠ u ∧ G.tgt e ≠ u)
        have hEu : ∀ e ∈ Eu, G.src e ∈ Vu ∧ G.tgt e ∈ Vu := fun e he => by
          have := (Finset.mem_filter.mp he).2
          exact ⟨Finset.mem_erase.mpr ⟨this.1, Finset.mem_univ _⟩,
                 Finset.mem_erase.mpr ⟨this.2, Finset.mem_univ _⟩⟩
        let Gu := G.subgraph Vu Eu hEu
        have hv₀Vu : v₀ ∈ Vu := Finset.mem_erase.mpr ⟨hv₀u, Finset.mem_univ _⟩
        let C : Finset G.V := Vu.filter (fun w =>
          ∃ hw : w ∈ Vu, Gu.Reach ⟨v₀, hv₀Vu⟩ ⟨w, hw⟩)
        have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨hv₀Vu, hv₀Vu, Relation.ReflTransGen.refl⟩
        have huC : u ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hC_no_escape : ∀ e : G.E, G.src e ≠ u → G.tgt e ≠ u →
            ((G.src e ∈ C) = (G.tgt e ∈ C)) := by
          intro e hsu htu
          have heEu : e ∈ Eu := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hsu, htu⟩
          have hsVu : G.src e ∈ Vu := (hEu e heEu).1
          have htVu : G.tgt e ∈ Vu := (hEu e heEu).2
          have hadj : Gu.Adj ⟨G.src e, hsVu⟩ ⟨G.tgt e, htVu⟩ :=
            ⟨⟨e, heEu⟩, Or.inl ⟨rfl, rfl⟩⟩
          apply propext
          constructor
          · intro hsC
            obtain ⟨_, hrs⟩ := (Finset.mem_filter.mp hsC).2
            exact Finset.mem_filter.mpr ⟨htVu, htVu, Relation.ReflTransGen.tail hrs hadj⟩
          · intro htC
            obtain ⟨_, hrt⟩ := (Finset.mem_filter.mp htC).2
            exact Finset.mem_filter.mpr ⟨hsVu, hsVu, Relation.ReflTransGen.tail hrt (Gu.adj_symm hadj)⟩
        let FC : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ C ∧ G.tgt e ∈ C)
        have hFC : ∀ e ∈ FC, G.src e ∈ C ∧ G.tgt e ∈ C := fun e he => (Finset.mem_filter.mp he).2
        let GC := G.subgraph C FC hFC
        have hGC_conn : GC.Connected := by
          have liftC : ∀ {a b : Gu.V}, Gu.Reach a b → (ha : a.1 ∈ C) → (hb : b.1 ∈ C) →
              GC.Reach ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
            intro a b hab ha hb
            revert hb
            induction hab with
            | refl => intro _; exact Relation.ReflTransGen.refl
            | @tail x y _ hadj ih' =>
              intro hb
              have hxC : x.1 ∈ C := by
                rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · have hsu : G.src e.1 ≠ u := (Finset.mem_filter.mp e.2).2.1
                  have htu : G.tgt e.1 ≠ u := (Finset.mem_filter.mp e.2).2.2
                  have h1' : G.src e.1 = x.1 := congrArg Subtype.val h1
                  have h2' : G.tgt e.1 = y.1 := congrArg Subtype.val h2
                  rw [← h1', hC_no_escape e.1 hsu htu, h2']; exact hb
                · have hsu : G.src e.1 ≠ u := (Finset.mem_filter.mp e.2).2.1
                  have htu : G.tgt e.1 ≠ u := (Finset.mem_filter.mp e.2).2.2
                  have h1' : G.src e.1 = y.1 := congrArg Subtype.val h1
                  have h2' : G.tgt e.1 = x.1 := congrArg Subtype.val h2
                  rw [← h2', ← hC_no_escape e.1 hsu htu, h1']; exact hb
              refine Relation.ReflTransGen.tail (ih' hxC) ?_
              rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · have h1' : G.src e.1 = x.1 := congrArg Subtype.val h1
                have h2' : G.tgt e.1 = y.1 := congrArg Subtype.val h2
                have heFC : e.1 ∈ FC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1' ▸ hxC, h2' ▸ hb⟩
                exact ⟨⟨e.1, heFC⟩, Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
              · have h1' : G.src e.1 = y.1 := congrArg Subtype.val h1
                have h2' : G.tgt e.1 = x.1 := congrArg Subtype.val h2
                have heFC : e.1 ∈ FC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1' ▸ hb, h2' ▸ hxC⟩
                exact ⟨⟨e.1, heFC⟩, Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
          intro a b
          obtain ⟨haVu, hra⟩ := (Finset.mem_filter.mp a.2).2
          obtain ⟨hbVu, hrb⟩ := (Finset.mem_filter.mp b.2).2
          exact Relation.ReflTransGen.trans (GC.reach_symm (liftC hra hv₀C a.2)) (liftC hrb hv₀C b.2)
        have hGC_2 : GC.TwoEdgeConnected := by
          intro Y hYne hYnu
          have hpos1 : 1 ≤ (GC.cutEdges Y).card :=
            Finset.card_pos.mpr ((GC.connected_iff_cutEdges_nonempty.mp hGC_conn) Y hYne hYnu)
          by_contra hlt
          have hcard1 : (GC.cutEdges Y).card = 1 := by omega
          let V₁ : Finset G.V := Y.image Subtype.val
          have hu1 : u ∉ V₁ := by
            intro h
            obtain ⟨y, _, hyu⟩ := Finset.mem_image.mp h
            exact huC (hyu ▸ y.2)
          have hV1ne : V₁.Nonempty := hYne.image Subtype.val
          have hexw : ∃ w : G.V, w ≠ u ∧ w ∉ V₁ := by
            have hcomp : ∃ y : GC.V, y ∉ Y := by
              by_contra hall; push Not at hall
              apply hYnu; ext y; simp [hall y]
            obtain ⟨y, hy⟩ := hcomp
            refine ⟨y.1, fun h => huC (h ▸ y.2), fun h => ?_⟩
            obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp h
            exact hy (Subtype.ext hzy ▸ hz)
          have hbc_eq : (bridgeCut V₁).card = (GC.cutEdges Y).card := by
            refine Finset.card_bij (fun (e : G.E) (he : e ∈ bridgeCut V₁) => ⟨e, ?_⟩) ?_ ?_ ?_
            · have hcond := (Finset.mem_filter.mp he).2
              rcases hcond with ⟨hs1, htu, _⟩ | ⟨ht1, hsu, _⟩
              · obtain ⟨y, _, hsy⟩ := Finset.mem_image.mp hs1
                have hsC : G.src e ∈ C := hsy ▸ y.2
                have hsu : G.src e ≠ u := fun h => huC (h ▸ hsC)
                have htC : G.tgt e ∈ C := by rw [← hC_no_escape e hsu htu]; exact hsC
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC, htC⟩
              · obtain ⟨y, _, hty⟩ := Finset.mem_image.mp ht1
                have htC : G.tgt e ∈ C := hty ▸ y.2
                have htu : G.tgt e ≠ u := fun h => huC (h ▸ htC)
                have hsC : G.src e ∈ C := by rw [hC_no_escape e hsu htu]; exact htC
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC, htC⟩
            · intro e he
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hcond := (Finset.mem_filter.mp he).2
              rcases hcond with ⟨hs1, htu, ht1⟩ | ⟨ht1, hsu, hs1⟩
              · obtain ⟨y, hy, hsy⟩ := Finset.mem_image.mp hs1
                have hsC : G.src e ∈ C := hsy ▸ y.2
                have hsu : G.src e ≠ u := fun h => huC (h ▸ hsC)
                have htC : G.tgt e ∈ C := by rw [← hC_no_escape e hsu htu]; exact hsC
                have hsY : (⟨G.src e, hsC⟩ : GC.V) ∈ Y := by
                  have : (⟨G.src e, hsC⟩ : GC.V) = y := Subtype.ext hsy.symm
                  rw [this]; exact hy
                have htY : (⟨G.tgt e, htC⟩ : GC.V) ∉ Y := fun h =>
                  ht1 (Finset.mem_image.mpr ⟨⟨G.tgt e, htC⟩, h, rfl⟩)
                show ((⟨G.src e, hsC⟩ : GC.V) ∈ Y) ≠ ((⟨G.tgt e, htC⟩ : GC.V) ∈ Y)
                simp [hsY, htY]
              · obtain ⟨y, hy, hty⟩ := Finset.mem_image.mp ht1
                have htC : G.tgt e ∈ C := hty ▸ y.2
                have htu : G.tgt e ≠ u := fun h => huC (h ▸ htC)
                have hsC : G.src e ∈ C := by rw [hC_no_escape e hsu htu]; exact htC
                have htY : (⟨G.tgt e, htC⟩ : GC.V) ∈ Y := by
                  have : (⟨G.tgt e, htC⟩ : GC.V) = y := Subtype.ext hty.symm
                  rw [this]; exact hy
                have hsY : (⟨G.src e, hsC⟩ : GC.V) ∉ Y := fun h =>
                  hs1 (Finset.mem_image.mpr ⟨⟨G.src e, hsC⟩, h, rfl⟩)
                show ((⟨G.src e, hsC⟩ : GC.V) ∈ Y) ≠ ((⟨G.tgt e, htC⟩ : GC.V) ∈ Y)
                simp [hsY, htY]
            · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
            · intro e he
              have hdiff := (Finset.mem_filter.mp he).2
              refine ⟨e.1, ?_, Subtype.eta e e.2⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hsC : G.src e.1 ∈ C := (Finset.mem_filter.mp e.2).2.1
              have htC : G.tgt e.1 ∈ C := (Finset.mem_filter.mp e.2).2.2
              by_cases hsY : (⟨G.src e.1, hsC⟩ : GC.V) ∈ Y
              · have htY : (⟨G.tgt e.1, htC⟩ : GC.V) ∉ Y := fun h => hdiff (by
                  show ((⟨G.src e.1, hsC⟩ : GC.V) ∈ Y) = ((⟨G.tgt e.1, htC⟩ : GC.V) ∈ Y)
                  simp [hsY, h])
                left
                refine ⟨Finset.mem_image.mpr ⟨⟨G.src e.1, hsC⟩, hsY, rfl⟩,
                  fun h => huC (h ▸ htC), fun h => ?_⟩
                obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h
                have hzeq : z = ⟨G.tgt e.1, htC⟩ := Subtype.ext hze
                exact htY (hzeq ▸ hz)
              · have htY : (⟨G.tgt e.1, htC⟩ : GC.V) ∈ Y := by
                  by_contra h
                  exact hdiff (by
                    show ((⟨G.src e.1, hsC⟩ : GC.V) ∈ Y) = ((⟨G.tgt e.1, htC⟩ : GC.V) ∈ Y)
                    simp [hsY, h])
                right
                refine ⟨Finset.mem_image.mpr ⟨⟨G.tgt e.1, htC⟩, htY, rfl⟩,
                  fun h => huC (h ▸ hsC), fun h => ?_⟩
                obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h
                have hzeq : z = ⟨G.src e.1, hsC⟩ := Subtype.ext hze
                exact hsY (hzeq ▸ hz)
          exact hcut1 V₁ hu1 hV1ne hexw (hbc_eq.trans hcard1)
        -- Two distinct edges between u and C
        have hC_cut2 : 2 ≤ (G.cutEdges C).card :=
          h2 C ⟨v₀, hv₀C⟩ (fun h => huC (h ▸ Finset.mem_univ u))
        obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.cutEdges C).card)
        have hcut_u : ∀ e ∈ G.cutEdges C,
            (G.src e = u ∧ G.tgt e ∈ C) ∨ (G.tgt e = u ∧ G.src e ∈ C) := by
          intro e he
          have hdiff := (Finset.mem_filter.mp he).2
          by_cases hsu : G.src e = u
          · have hsC : G.src e ∉ C := hsu ▸ huC
            have htC : G.tgt e ∈ C := by by_contra h; exact hdiff (by simp [hsC, h])
            exact Or.inl ⟨hsu, htC⟩
          · by_cases htu : G.tgt e = u
            · have htC : G.tgt e ∉ C := htu ▸ huC
              have hsC : G.src e ∈ C := by by_contra h; exact hdiff (by simp [h, htC])
              exact Or.inr ⟨htu, hsC⟩
            · exact (hdiff (hC_no_escape e hsu htu)).elim
        let endC (e : G.E) : G.V := if G.src e ∈ C then G.src e else G.tgt e
        have hendC : ∀ e ∈ G.cutEdges C, endC e ∈ C ∧ (G.src e = u ∨ G.tgt e = u) := by
          intro e he
          rcases hcut_u e he with ⟨hsu, htC⟩ | ⟨htu, hsC⟩
          · exact ⟨by simp [endC, hsu, huC, htC], Or.inl hsu⟩
          · exact ⟨by simp [endC, hsC], Or.inr htu⟩
        let x₁ : G.V := endC e₁
        let x₂ : G.V := endC e₂
        have hx₁C : x₁ ∈ C := (hendC e₁ he₁).1
        have hx₂C : x₂ ∈ C := (hendC e₂ he₂).1
        -- Build connected even-degree subgraph (XH, FH) inside C containing x₁ and x₂
        have hH : ∃ (XH : Finset G.V) (FH : Finset G.E)
            (hFX : ∀ e ∈ FH, G.src e ∈ XH ∧ G.tgt e ∈ XH),
            XH ⊆ C ∧ x₁ ∈ XH ∧ x₂ ∈ XH ∧
            (G.subgraph XH FH hFX).Connected ∧
            ∀ v : G.V, G.boundary (fun e => if e ∈ FH then (1 : ZMod 2) else 0) v = 0 := by
          by_cases hxeq : x₁ = x₂
          · refine ⟨{x₁}, ∅, by simp, Finset.singleton_subset_iff.mpr hx₁C,
              Finset.mem_singleton_self x₁, hxeq ▸ Finset.mem_singleton_self x₁, ?_, ?_⟩
            · intro a b
              have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
              rw [this]; exact Relation.ReflTransGen.refl
            · intro v; simp [G.boundary_zero]
          · have hne : (⟨x₁, hx₁C⟩ : GC.V) ≠ ⟨x₂, hx₂C⟩ := fun h => hxeq (congrArg Subtype.val h)
            obtain ⟨l₁, l₂, hl₁, hl₁nd, hl₂, hl₂nd, hdisjE⟩ := GC.two_edge_disjoint_paths hGC_2 hne
            let l₁G : List (G.E × Bool) := l₁.map (fun st => (st.1.1, st.2))
            let l₂G : List (G.E × Bool) := l₂.map (fun st => (st.1.1, st.2))
            have liftW : ∀ {a b : GC.V} {p : List (GC.E × Bool)},
                GC.IsWalk a b p → G.IsWalk a.1 b.1 (p.map (fun st => (st.1.1, st.2))) := by
              intro a b p hp
              induction hp with
              | nil _ => exact BGraph.IsWalk.nil _
              | @cons u₁ u₂ u₃ st tl hs ht _ ih' =>
                refine BGraph.IsWalk.cons ?_ ?_ ih'
                · cases hd : st.2 <;> simpa [BGraph.stepSrc, GC, hd] using congrArg Subtype.val hs
                · cases hd : st.2 <;> simpa [BGraph.stepTgt, GC, hd] using congrArg Subtype.val ht
            have liftV : ∀ (a : GC.V) (p : List (GC.E × Bool)),
                (GC.walkVerts a p).map Subtype.val = G.walkVerts a.1 (p.map (fun st => (st.1.1, st.2))) := by
              intro a p
              induction p generalizing a with
              | nil => rfl
              | cons st tl ih' =>
                simp only [BGraph.walkVerts, List.map_cons]
                congr 1
                have hst : (GC.stepTgt st).1 = G.stepTgt (st.1.1, st.2) := by
                  cases hd : st.2 <;> simp [GC, BGraph.stepTgt, hd]
                rw [ih', hst]
            have hl₁G : G.IsWalk x₁ x₂ l₁G := liftW hl₁
            have hl₂G : G.IsWalk x₁ x₂ l₂G := liftW hl₂
            have hl₁ndG : (G.walkVerts x₁ l₁G).Nodup := by
              rw [← liftV ⟨x₁, hx₁C⟩ l₁]; exact hl₁nd.map Subtype.val_injective
            have hl₂ndG : (G.walkVerts x₁ l₂G).Nodup := by
              rw [← liftV ⟨x₁, hx₁C⟩ l₂]; exact hl₂nd.map Subtype.val_injective
            have hl₁ndE : (l₁G.map Prod.fst).Nodup := G.walk_nodup_edges hl₁G hl₁ndG
            have hl₂ndE : (l₂G.map Prod.fst).Nodup := G.walk_nodup_edges hl₂G hl₂ndG
            let F₁ : Finset G.E := (l₁G.map Prod.fst).toFinset
            let F₂ : Finset G.E := (l₂G.map Prod.fst).toFinset
            have hdisjF : Disjoint F₁ F₂ := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              obtain ⟨st₁, hst₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he1)
              obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hst₁
              obtain ⟨st₂, hst₂, heq2⟩ := List.mem_map.mp (List.mem_toFinset.mp he2)
              obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hst₂
              have heqs : s₁.1 = s₂.1 := Subtype.ext heq2.symm
              have hm1 : s₁.1 ∈ (l₁.map Prod.fst).toFinset :=
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨s₁, hs₁, rfl⟩)
              have hm2 : s₁.1 ∈ (l₂.map Prod.fst).toFinset :=
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨s₂, hs₂, heqs.symm⟩)
              exact Finset.disjoint_left.mp hdisjE hm1 hm2
            let XH : Finset G.V := (G.walkVerts x₁ l₁G).toFinset ∪ (G.walkVerts x₁ l₂G).toFinset
            let FH : Finset G.E := F₁ ∪ F₂
            have hXH_sub : XH ⊆ C := by
              intro v hv
              rcases Finset.mem_union.mp hv with hv1 | hv2
              · have hv' : v ∈ (GC.walkVerts ⟨x₁, hx₁C⟩ l₁).map Subtype.val := by
                  rw [liftV]; exact List.mem_toFinset.mp hv1
                obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv'; exact z.2
              · have hv' : v ∈ (GC.walkVerts ⟨x₁, hx₁C⟩ l₂).map Subtype.val := by
                  rw [liftV]; exact List.mem_toFinset.mp hv2
                obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv'; exact z.2
            have hFX : ∀ e ∈ FH, G.src e ∈ XH ∧ G.tgt e ∈ XH := by
              intro e he
              rcases Finset.mem_union.mp he with he1 | he2
              · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he1)
                obtain ⟨h1, h2'⟩ := G.edge_ends_mem_walkVerts hl₁G hst
                exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr h1),
                       Finset.mem_union_left _ (List.mem_toFinset.mpr h2')⟩
              · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he2)
                obtain ⟨h1, h2'⟩ := G.edge_ends_mem_walkVerts hl₂G hst
                exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr h1),
                       Finset.mem_union_right _ (List.mem_toFinset.mpr h2')⟩
            have hx₁XH : x₁ ∈ XH := Finset.mem_union_left _ (List.mem_toFinset.mpr (G.start_mem_walkVerts _ _))
            have hx₂XH : x₂ ∈ XH := Finset.mem_union_left _ (List.mem_toFinset.mpr (G.end_mem_walkVerts hl₁G))
            refine ⟨XH, FH, hFX, hXH_sub, hx₁XH, hx₂XH, ?_, ?_⟩
            · let Hsub := G.subgraph XH FH hFX
              have walk_reach : ∀ {a b : G.V} {p : List (G.E × Bool)},
                  G.IsWalk a b p → (∀ st ∈ p, st.1 ∈ FH) →
                  (ha : a ∈ XH) → (hb : b ∈ XH) → Hsub.Reach ⟨a, ha⟩ ⟨b, hb⟩ := by
                intro a b p hp hmem ha hb
                induction hp with
                | nil _ => exact Relation.ReflTransGen.refl
                | @cons u₁ u₂ u₃ st tl hs ht _ ih' =>
                  have hstF : st.1 ∈ FH := hmem st (List.mem_cons_self ..)
                  have hu₂ : u₂ ∈ XH := by
                    have hend := hFX st.1 hstF
                    cases hd : st.2
                    · rw [← ht]; simpa [BGraph.stepTgt, hd] using hend.1
                    · rw [← ht]; simpa [BGraph.stepTgt, hd] using hend.2
                  have hadj : Hsub.Adj ⟨u₁, ha⟩ ⟨u₂, hu₂⟩ := by
                    refine ⟨⟨st.1, hstF⟩, ?_⟩
                    cases hd : st.2
                    · right
                      exact ⟨Subtype.ext (by simpa [BGraph.stepTgt, hd] using ht),
                             Subtype.ext (by simpa [BGraph.stepSrc, hd] using hs)⟩
                    · left
                      exact ⟨Subtype.ext (by simpa [BGraph.stepSrc, hd] using hs),
                             Subtype.ext (by simpa [BGraph.stepTgt, hd] using ht)⟩
                  exact Relation.ReflTransGen.head hadj
                    (ih' (fun s hs' => hmem s (List.mem_cons_of_mem st hs')) hu₂ hb)
              have from_x1 : ∀ z : Hsub.V, Hsub.Reach ⟨x₁, hx₁XH⟩ z := by
                intro z
                rcases Finset.mem_union.mp z.2 with hz1 | hz2
                · obtain ⟨p₁, p₂, heq, hp1, _⟩ := G.isWalk_split_at_vert hl₁G (List.mem_toFinset.mp hz1)
                  refine walk_reach hp1 (fun st hst => Finset.mem_union_left _
                    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, heq ▸ List.mem_append_left p₂ hst, rfl⟩))) hx₁XH z.2
                · obtain ⟨p₁, p₂, heq, hp1, _⟩ := G.isWalk_split_at_vert hl₂G (List.mem_toFinset.mp hz2)
                  refine walk_reach hp1 (fun st hst => Finset.mem_union_right _
                    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, heq ▸ List.mem_append_left p₂ hst, rfl⟩))) hx₁XH z.2
              intro a b
              exact Relation.ReflTransGen.trans (Hsub.reach_symm (from_x1 a)) (from_x1 b)
            · intro v
              have hfn : (fun e => if e ∈ FH then (1 : ZMod 2) else 0) =
                  (fun e => (if e ∈ F₁ then (1 : ZMod 2) else 0) + (if e ∈ F₂ then (1 : ZMod 2) else 0)) := by
                ext e
                by_cases h1 : e ∈ F₁
                · have h2' : e ∉ F₂ := Finset.disjoint_left.mp hdisjF h1
                  simp [FH, h1, h2']
                · by_cases h2' : e ∈ F₂ <;> simp [FH, h1, h2']
              rw [hfn, G.boundary_add, G.walk_boundary_zmod2 hl₁G hl₁ndE v,
                G.walk_boundary_zmod2 hl₂G hl₂ndE v]
              by_cases h1 : x₁ = v <;> by_cases h2' : x₂ = v <;> simp [h1, h2'] <;> decide
        obtain ⟨XH, FH, hFX, hXH_sub, hx₁XH, hx₂XH, hHconn, hHbd2⟩ := hH
        have huXH : u ∉ XH := fun h => huC (hXH_sub h)
        let S : Finset G.E := Finset.univ.filter (fun e =>
          (G.src e = u ∧ G.tgt e ∈ XH) ∨ (G.tgt e = u ∧ G.src e ∈ XH))
        have he₁S : e₁ ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hcut_u e₁ he₁ with ⟨hsu, htC⟩ | ⟨htu, hsC⟩
          · left; exact ⟨hsu, by simpa [x₁, endC, hsu, huC] using hx₁XH⟩
          · right; exact ⟨htu, by simpa [x₁, endC, hsC] using hx₁XH⟩
        have he₂S : e₂ ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hcut_u e₂ he₂ with ⟨hsu, htC⟩ | ⟨htu, hsC⟩
          · left; exact ⟨hsu, by simpa [x₂, endC, hsu, huC] using hx₂XH⟩
          · right; exact ⟨htu, by simpa [x₂, endC, hsC] using hx₂XH⟩
        have hScard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨e₁, he₁S, e₂, he₂S, he12⟩
        have hdisj_SF : Disjoint S FH := by
          rw [Finset.disjoint_left]
          intro e heS heF
          rcases (Finset.mem_filter.mp heS).2 with ⟨hsu, _⟩ | ⟨htu, _⟩
          · exact huXH (hsu ▸ (hFX e heF).1)
          · exact huXH (htu ▸ (hFX e heF).2)
        let X₂ : Finset G.V := insert u XH
        let K₂ : Finset G.E := Finset.univ \ (FH ∪ S)
        have hdrop₂ : ∀ e : G.E, e ∉ K₂ → G.src e ∈ X₂ ∧ G.tgt e ∈ X₂ := by
          intro e he
          have hmem : e ∈ FH ∪ S := by by_contra hn; exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hn⟩)
          rcases Finset.mem_union.mp hmem with heF | heS
          · exact ⟨Finset.mem_insert_of_mem (hFX e heF).1, Finset.mem_insert_of_mem (hFX e heF).2⟩
          · rcases (Finset.mem_filter.mp heS).2 with ⟨hsu, ht⟩ | ⟨htu, hs⟩
            · exact ⟨hsu ▸ Finset.mem_insert_self u XH, Finset.mem_insert_of_mem ht⟩
            · exact ⟨Finset.mem_insert_of_mem hs, htu ▸ Finset.mem_insert_self u XH⟩
        let G₂ := G.contractOn X₂ K₂
        have hX2card : 2 ≤ X₂.card := by
          rw [Finset.card_insert_of_notMem huXH]
          have := Finset.card_pos.mpr ⟨x₁, hx₁XH⟩; omega
        have hc2 : Fintype.card G₂.V ≤ k := by
          rw [G.contractOn_card_V X₂ K₂]; omega
        obtain ⟨f₂, hf₂nzf, hf₂u⟩ := ih G₂ hc2 (fun e => hpos e.1)
          (G.contractOn_twoEdgeConnected' h2 X₂ (Finset.insert_nonempty u XH) K₂ hdrop₂) none
        -- Choose ZMod 3 values on S to balance vertex u
        let f₂_ext3 : G.E → ZMod 3 := fun e => if h : e ∈ K₂ then (f₂ ⟨e, h⟩).2 else 0
        let sgnU : {e : G.E // e ∈ S} → Bool := fun e => if G.src e.1 = u then G.s e.1 else G.t e.1
        obtain ⟨gS, hgSnz, hgSsum⟩ := zmod3_sum_nonzero_ge_two
          (by simpa [Fintype.card_coe] using hScard : 2 ≤ Fintype.card {e : G.E // e ∈ S})
          sgnU (-G.boundary f₂_ext3 u)
        let f_pre3 : G.E → ZMod 3 := fun e =>
          if h1 : e ∈ K₂ then (f₂ ⟨e, h1⟩).2
          else if h2' : e ∈ S then gS ⟨e, h2'⟩
          else 0
        have hf_pre3_u : G.boundary f_pre3 u = 0 := by
          have hsplit : f_pre3 = fun e => f₂_ext3 e + (if h : e ∈ S then gS ⟨e, h⟩ else 0) := by
            ext e
            by_cases h1 : e ∈ K₂
            · have hnS : e ∉ S := fun hS => by
                have := (Finset.mem_sdiff.mp h1).2
                exact this (Finset.mem_union_right FH hS)
              simp [f_pre3, f₂_ext3, h1, hnS]
            · by_cases h2' : e ∈ S <;> simp [f_pre3, f₂_ext3, h1, h2']
          rw [hsplit, G.boundary_add]
          have hSbd : G.boundary (fun e => if h : e ∈ S then gS ⟨e, h⟩ else 0) u =
              ∑ e : {e : G.E // e ∈ S}, sgnA (sgnU e) (gS e) := by
            unfold BGraph.boundary
            rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ S)]
            · rw [← Finset.sum_attach S]
              refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
              rcases (Finset.mem_filter.mp e.2).2 with ⟨hsu, htXH⟩ | ⟨htu, hsXH⟩
              · have htu : G.tgt e.1 ≠ u := fun h => huXH (h ▸ htXH)
                simp [e.2, hsu, htu, sgnU]
              · have hsu : G.src e.1 ≠ u := fun h => huXH (h ▸ hsXH)
                simp [e.2, hsu, htu, sgnU]
            · intro e _ heS; simp [heS]
          rw [hSbd, hgSsum, add_neg_cancel]
        have hf_pre3_out : ∀ v : G.V, v ∉ X₂ → G.boundary f_pre3 v = 0 := by
          intro v hv
          rw [← G.contractOn_boundary_some X₂ K₂ hdrop₂ f_pre3 v hv]
          have hfun : (fun e : G₂.E => f_pre3 e.1) = (fun e : G₂.E => (f₂ e).2) := by
            ext e; simp [f_pre3, e.2]
          rw [hfun, ← G₂.boundary_snd]
          exact congrArg Prod.snd (hf₂nzf.2 (some ⟨v, hv⟩))
        have hsum_XH : ∑ v : (G.subgraph XH FH hFX).V, (-G.boundary f_pre3 v.1) = 0 := by
          rw [Finset.sum_neg_distrib, neg_eq_zero]
          have htot := G.sum_boundary_allPos hpos f_pre3
          have hsub : ∑ v : G.V, G.boundary f_pre3 v =
              ∑ v ∈ X₂, G.boundary f_pre3 v := by
            rw [← Finset.sum_subset (Finset.subset_univ X₂)]
            intro v _ hv; exact hf_pre3_out v hv
          rw [hsub, Finset.sum_insert huXH, hf_pre3_u, zero_add] at htot
          rw [← Finset.sum_attach XH] at htot
          exact htot
        let Hsub := G.subgraph XH FH hFX
        obtain ⟨gH, hgH⟩ := Hsub.connected_realize_zero_sum (fun e => hpos e.1) hHconn
          (fun v => -G.boundary f_pre3 v.1) hsum_XH
        let f : G.E → ZMod 2 × ZMod 3 := fun e =>
          if h1 : e ∈ K₂ then f₂ ⟨e, h1⟩
          else if h2' : e ∈ S then (0, gS ⟨e, h2'⟩)
          else if h3 : e ∈ FH then (1, gH ⟨e, h3⟩)
          else (0, 1)
        have hpart : ∀ e : G.E, e ∈ K₂ ∨ e ∈ S ∨ e ∈ FH := by
          intro e
          by_cases h1 : e ∈ K₂
          · exact Or.inl h1
          · have : e ∈ FH ∪ S := by by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hn⟩)
            rcases Finset.mem_union.mp this with hF | hS
            · exact Or.inr (Or.inr hF)
            · exact Or.inr (Or.inl hS)
        refine ⟨f, ⟨?_, ?_⟩, ?_⟩
        · intro e
          unfold f
          split_ifs with h1 h2' h3
          · exact hf₂nzf.1 ⟨e, h1⟩
          · intro h0; exact hgSnz ⟨e, h2'⟩ (congrArg Prod.snd h0)
          · intro h0; exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h0)
          · decide
        · intro v
          apply Prod.ext
          · -- ZMod 2 component
            rw [G.boundary_fst]
            have hf1 : (fun e => (f e).1) =
                (fun e => (if h : e ∈ K₂ then (f₂ ⟨e, h⟩).1 else 0) +
                          (if e ∈ FH then (1 : ZMod 2) else 0)) := by
              ext e
              rcases hpart e with h1 | h2' | h3
              · have hnF : e ∉ FH := fun hF => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left S hF)
                dsimp only [f]
                rw [dif_pos h1, dif_pos h1, if_neg hnF, add_zero]
              · have hnK : e ∉ K₂ := fun hK => (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_right FH h2')
                have hnF : e ∉ FH := Finset.disjoint_left.mp hdisj_SF h2'
                dsimp only [f]
                rw [dif_neg hnK, dif_pos h2', dif_neg hnK, if_neg hnF, add_zero]
              · have hnK : e ∉ K₂ := fun hK => (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_left S h3)
                have hnS : e ∉ S := Finset.disjoint_right.mp hdisj_SF h3
                dsimp only [f]
                rw [dif_neg hnK, dif_neg hnS, dif_pos h3, dif_neg hnK, if_pos h3, zero_add]
            rw [hf1, G.boundary_add, hHbd2 v, add_zero]
            by_cases hv : v ∈ X₂
            · unfold BGraph.boundary
              have hsrc0 : (∑ e : G.E, if G.src e = v then sgnA (G.s e) (if h : e ∈ K₂ then (f₂ ⟨e, h⟩).1 else 0) else 0) = 0 := by
                refine Finset.sum_eq_zero fun e _ => ?_
                split_ifs with hev heK
                · have hzero : (f₂ ⟨e, heK⟩).1 = 0 := hf₂u ⟨e, heK⟩ (Or.inl (by simp [G₂, hev, hv]))
                  simp [hzero]
                · simp
                · rfl
              have htgt0 : (∑ e : G.E, if G.tgt e = v then sgnA (G.t e) (if h : e ∈ K₂ then (f₂ ⟨e, h⟩).1 else 0) else 0) = 0 := by
                refine Finset.sum_eq_zero fun e _ => ?_
                split_ifs with hev heK
                · have hzero : (f₂ ⟨e, heK⟩).1 = 0 := hf₂u ⟨e, heK⟩ (Or.inr (by simp [G₂, hev, hv]))
                  simp [hzero]
                · simp
                · rfl
              rw [hsrc0, htgt0, add_zero]; rfl
            · rw [← G.contractOn_boundary_some X₂ K₂ hdrop₂ (fun e => if h : e ∈ K₂ then (f₂ ⟨e, h⟩).1 else 0) v hv]
              have hfun : (fun e : G₂.E => if h : e.1 ∈ K₂ then (f₂ ⟨e.1, h⟩).1 else 0) =
                  (fun e : G₂.E => (f₂ e).1) := by ext e; simp [e.2]
              rw [hfun, ← G₂.boundary_fst]
              exact congrArg Prod.fst (hf₂nzf.2 (some ⟨v, hv⟩))
          · -- ZMod 3 component
            rw [G.boundary_snd]
            have hf3 : (fun e => (f e).2) =
                (fun e => f_pre3 e + (if h : e ∈ FH then gH ⟨e, h⟩ else 0)) := by
              ext e
              rcases hpart e with h1 | h2' | h3
              · have hnF : e ∉ FH := fun hF => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left S hF)
                dsimp only [f, f_pre3]
                rw [dif_pos h1, dif_pos h1, dif_neg hnF, add_zero]
              · have hnK : e ∉ K₂ := fun hK => (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_right FH h2')
                have hnF : e ∉ FH := Finset.disjoint_left.mp hdisj_SF h2'
                dsimp only [f, f_pre3]
                rw [dif_neg hnK, dif_pos h2', dif_neg hnK, dif_pos h2', dif_neg hnF, add_zero]
              · have hnK : e ∉ K₂ := fun hK => (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_left S h3)
                have hnS : e ∉ S := Finset.disjoint_right.mp hdisj_SF h3
                dsimp only [f, f_pre3]
                rw [dif_neg hnK, dif_neg hnS, dif_pos h3, dif_neg hnK, dif_neg hnS, dif_pos h3, zero_add]
            rw [hf3, G.boundary_add]
            by_cases hv : v ∈ XH
            · have hHbd3 : G.boundary (fun e => if h : e ∈ FH then gH ⟨e, h⟩ else 0) v =
                  Hsub.boundary gH ⟨v, hv⟩ := by
                unfold BGraph.boundary
                congr 1
                · rw [← Finset.sum_subset (Finset.subset_univ FH)]
                  · rw [← Finset.sum_attach FH]
                    refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
                    simp only [e.2, ↓reduceDIte]
                    by_cases hs : G.src e.1 = v
                    · simp [Hsub, hs]
                    · simp [Hsub, hs]
                  · intro e _ heF; simp [heF]
                · rw [← Finset.sum_subset (Finset.subset_univ FH)]
                  · rw [← Finset.sum_attach FH]
                    refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
                    simp only [e.2, ↓reduceDIte]
                    by_cases ht : G.tgt e.1 = v
                    · simp [Hsub, ht]
                    · simp [Hsub, ht]
                  · intro e _ heF; simp [heF]
              rw [hHbd3, hgH ⟨v, hv⟩, add_neg_cancel]; rfl
            · have hzeroH : G.boundary (fun e => if h : e ∈ FH then gH ⟨e, h⟩ else 0) v = 0 := by
                unfold BGraph.boundary
                have h1 : ∀ (endpt : G.E → G.V) (he : ∀ e ∈ FH, endpt e ∈ XH) (sgn0 : G.E → Bool),
                    (∑ e : G.E, if endpt e = v then sgnA (sgn0 e) (if h : e ∈ FH then gH ⟨e, h⟩ else 0) else 0) = 0 := by
                  intro endpt he sgn0
                  refine Finset.sum_eq_zero fun e _ => ?_
                  split_ifs with hv' hF
                  · exact (hv (hv' ▸ he e hF)).elim
                  · simp
                  · rfl
                rw [h1 G.src (fun e hF => (hFX e hF).1) G.s, h1 G.tgt (fun e hF => (hFX e hF).2) G.t, add_zero]
              rw [hzeroH, add_zero]
              by_cases hvu : v = u
              · rw [hvu]; exact hf_pre3_u
              · exact hf_pre3_out v (by simp [X₂, hvu, hv])
        · intro e heu
          rcases hpart e with h1 | h2' | h3
          · simp only [f, h1, ↓reduceDIte]
            apply hf₂u ⟨e, h1⟩
            rcases heu with hs | ht
            · left; simp [G₂, X₂, hs]
            · right; simp [G₂, X₂, ht]
          · have hnK : e ∉ K₂ := fun hK => (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_right FH h2')
            simp [f, hnK, h2']
          · exfalso
            rcases heu with hs | ht
            · exact huXH (hs ▸ (hFX e h3).1)
            · exact huXH (ht ▸ (hFX e h3).2)

/-! #### Seymour similarity lemma and degree <= 3 flow extension -/

def BGraph.cutSum {A : Type*} [AddCommGroup A] (G : BGraph) (T : Finset G.E)
    (γ : {e : G.E // e ∈ T} → A) (X : Finset G.V) : A :=
  ∑ e : {e : G.E // e ∈ T},
    ((if G.src e.1 ∈ X then sgnA (G.s e.1) (γ e) else 0) +
     (if G.tgt e.1 ∈ X then sgnA (G.t e.1) (γ e) else 0))

def BGraph.Similar {A : Type*} [AddCommGroup A] (G : BGraph) (T : Finset G.E)
    (γ₁ γ₂ : {e : G.E // e ∈ T} → A) : Prop :=
  ∀ X : Finset G.V, G.cutSum T γ₁ X = 0 ↔ G.cutSum T γ₂ X = 0

noncomputable def BGraph.nzfCount (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : BGraph) (T : Finset G.E) (γ : {e : G.E // e ∈ T} → A) : ℕ := by
  classical
  exact Fintype.card {f : G.E → A // G.IsNZF f ∧ ∀ e : {e : G.E // e ∈ T}, f e.1 = γ e}

lemma BGraph.seymour_similarity (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] :
    ∀ n : ℕ, ∀ (G : BGraph) (T : Finset G.E),
      (Finset.univ \ T).card ≤ n → G.AllPos →
      ∀ (γ₁ γ₂ : {e : G.E // e ∈ T} → A),
        (∀ e, γ₁ e ≠ 0) → (∀ e, γ₂ e ≠ 0) → G.Similar T γ₁ γ₂ →
        G.nzfCount A T γ₁ = G.nzfCount A T γ₂ := by
  classical
  intro n
  induction n with
  | zero =>
    intro G T hcard _ γ₁ γ₂ hnz₁ hnz₂ hsim
    have hTuniv : T = Finset.univ := by
      have hemp : Finset.univ \ T = ∅ := Finset.card_eq_zero.mp (by omega)
      ext e
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : e ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty e this
    have hcount : ∀ (γ : {e : G.E // e ∈ T} → A), (∀ e, γ e ≠ 0) →
        G.nzfCount A T γ = if ∀ v : G.V, G.cutSum T γ {v} = 0 then 1 else 0 := by
      intro γ hnz
      unfold BGraph.nzfCount
      let f₀ : G.E → A := fun e => γ ⟨e, hTuniv ▸ Finset.mem_univ e⟩
      have hbd : ∀ v : G.V, G.boundary f₀ v = G.cutSum T γ {v} := by
        intro v
        unfold BGraph.boundary BGraph.cutSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nbij (fun e => ⟨e, hTuniv ▸ Finset.mem_univ e⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e _ => ⟨e.1, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun e _ => by simp [f₀])
      split_ifs with hall
      · rw [Fintype.card_eq_one_iff]
        refine ⟨⟨f₀, ⟨fun e => hnz _, fun v => (hbd v).trans (hall v)⟩, fun e => rfl⟩, fun ⟨f, _, hf⟩ => ?_⟩
        apply Subtype.ext; ext e
        exact hf ⟨e, hTuniv ▸ Finset.mem_univ e⟩
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨f, hfl, hf⟩ => hall fun v => ?_⟩
        have hfeq : f = f₀ := by ext e; exact hf ⟨e, hTuniv ▸ Finset.mem_univ e⟩
        rw [← hbd v, ← hfeq]
        exact hfl.2 v
    rw [hcount γ₁ hnz₁, hcount γ₂ hnz₂]
    have hiff : (∀ v : G.V, G.cutSum T γ₁ {v} = 0) ↔ (∀ v : G.V, G.cutSum T γ₂ {v} = 0) :=
      forall_congr' fun v => hsim {v}
    simp [hiff]
  | succ k ih =>
    intro G T hcard hpos γ₁ γ₂ hnz₁ hnz₂ hsim
    by_cases hemp : Finset.univ \ T = ∅
    · exact ih G T (by rw [hemp]; simp) hpos γ₁ γ₂ hnz₁ hnz₂ hsim
    · obtain ⟨e₀, he₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have he₀T : e₀ ∉ T := (Finset.mem_sdiff.mp he₀_mem).2
      let E' : Finset G.E := Finset.univ.erase e₀
      let Gdel := G.subgraph Finset.univ E' (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      let T' : Finset Gdel.E := Finset.univ.filter (fun e => e.1 ∈ T)
      have hT'_card : (Finset.univ \ T').card ≤ k := by
        have hbij : (Finset.univ \ T').card = ((Finset.univ \ T).erase e₀).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            have heT : e.1 ∉ T := by simpa [T'] using (Finset.mem_sdiff.mp he).2
            have hene : e.1 ≠ e₀ := (Finset.mem_erase.mp e.2).1
            exact Finset.mem_erase.mpr ⟨hene, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heT⟩⟩
          · intro e he
            have hene : e ≠ e₀ := (Finset.mem_erase.mp he).1
            have heT : e ∉ T := (Finset.mem_sdiff.mp (Finset.mem_erase.mp he).2).2
            refine ⟨⟨e, Finset.mem_erase.mpr ⟨hene, Finset.mem_univ _⟩⟩, ?_, rfl⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [T'] using heT⟩
        rw [hbij, Finset.card_erase_of_mem he₀_mem]
        omega
      let liftγ (γ : {e : G.E // e ∈ T} → A) : {e : Gdel.E // e ∈ T'} → A :=
        fun e => γ ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      have hcut_del : ∀ (γ : {e : G.E // e ∈ T} → A) (Y : Finset Gdel.V),
          Gdel.cutSum T' (liftγ γ) Y = G.cutSum T γ (Y.image Subtype.val) := by
        intro γ Y
        unfold BGraph.cutSum
        refine Finset.sum_nbij (fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by rcases a with ⟨⟨a, _⟩, _⟩; rcases b with ⟨⟨b, _⟩, _⟩; simp only [Subtype.mk.injEq] at h; subst h; rfl)
          (fun e _ => ?_)
          (fun e _ => ?_)
        · have hene : e.1 ≠ e₀ := fun h => he₀T (h ▸ e.2)
          let ed : Gdel.E := ⟨e.1, Finset.mem_erase.mpr ⟨hene, Finset.mem_univ _⟩⟩
          exact ⟨⟨ed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · have hmem : ∀ (v : G.V), (⟨v, Finset.mem_univ v⟩ : Gdel.V) ∈ Y ↔ v ∈ Y.image Subtype.val := by
            intro v
            constructor
            · intro h; exact Finset.mem_image.mpr ⟨⟨v, Finset.mem_univ v⟩, h, rfl⟩
            · intro h; obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp h
              have hzeq : z = ⟨v, Finset.mem_univ v⟩ := Subtype.ext hzv
              exact hzeq ▸ hz
          simp only [liftγ]
          congr 1 <;> exact if_congr (hmem _) rfl rfl
      have hsim_del : Gdel.Similar T' (liftγ γ₁) (liftγ γ₂) := fun Y => by
        rw [hcut_del, hcut_del]; exact hsim (Y.image Subtype.val)
      have hih_del : Gdel.nzfCount A T' (liftγ γ₁) = Gdel.nzfCount A T' (liftγ γ₂) :=
        ih Gdel T' hT'_card (fun e => hpos e.1) (liftγ γ₁) (liftγ γ₂)
          (fun e => hnz₁ _) (fun e => hnz₂ _) hsim_del
      by_cases hloop : G.src e₀ = G.tgt e₀
      · -- Loop case: F(G) = (|A| - 1) * F(Gdel)
        have hmul : ∀ (γ : {e : G.E // e ∈ T} → A),
            G.nzfCount A T γ = Fintype.card {a : A // a ≠ 0} * Gdel.nzfCount A T' (liftγ γ) := by
          intro γ
          unfold BGraph.nzfCount
          rw [← Fintype.card_prod]
          refine Fintype.card_congr
            { toFun := fun ⟨f, hnzf, hfT⟩ =>
                (⟨f e₀, hnzf.1 e₀⟩,
                 ⟨fun e => f e.1,
                  ⟨fun e => hnzf.1 e.1, fun v => ?_⟩,
                  fun e => hfT ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩⟩)
              invFun := fun ⟨⟨a, ha⟩, ⟨g, hgnzf, hgT⟩⟩ =>
                ⟨fun e => if h : e = e₀ then a else g ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩,
                 ⟨fun e => by dsimp only; split_ifs; exact ha; exact hgnzf.1 _,
                  fun v => ?_⟩,
                 fun e => by
                   have hne : e.1 ≠ e₀ := fun h => he₀T (h ▸ e.2)
                   simp only [hne, ↓reduceDIte]
                   exact hgT ⟨⟨e.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩,
                     Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩⟩
              left_inv := fun ⟨f, _, _⟩ => by
                apply Subtype.ext; ext e; by_cases h : e = e₀ <;> simp [h]
              right_inv := fun ⟨⟨a, _⟩, ⟨g, _, _⟩⟩ => by
                apply Prod.ext
                · apply Subtype.ext; simp
                · apply Subtype.ext; ext e
                  have hne : e.1 ≠ e₀ := (Finset.mem_erase.mp e.2).1
                  simp [hne] }
          · -- Gdel.boundary = G.boundary since e₀ is a positive loop
            have hbd : Gdel.boundary (fun e => f e.1) v = G.boundary f v.1 := by
              unfold BGraph.boundary
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
              have hz : (if G.src e₀ = v.1 then sgnA (G.s e₀) (f e₀) else 0) +
                        (if G.tgt e₀ = v.1 then sgnA (G.t e₀) (f e₀) else 0) = 0 := by
                rw [hloop]; by_cases h : G.tgt e₀ = v.1 <;> simp [h, sgnA_ne_add (hpos e₀)]
              rw [hz, zero_add]
              rw [← Finset.sum_attach E']
              refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
              simp [Gdel, Subtype.ext_iff]
            rw [hbd]; exact hnzf.2 v.1
          · -- G.boundary = Gdel.boundary since e₀ is a positive loop
            let f' : G.E → A := fun e => if h : e = e₀ then a else g ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
            change G.boundary f' v = 0
            unfold BGraph.boundary
            rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
            have hz : (if G.src e₀ = v then sgnA (G.s e₀) (f' e₀) else 0) +
                      (if G.tgt e₀ = v then sgnA (G.t e₀) (f' e₀) else 0) = 0 := by
              rw [hloop]; by_cases h : G.tgt e₀ = v <;> simp [h, sgnA_ne_add (hpos e₀)]
            rw [hz, zero_add]
            have hbd : (∑ e ∈ E', ((if G.src e = v then sgnA (G.s e) (f' e) else 0) +
                (if G.tgt e = v then sgnA (G.t e) (f' e) else 0))) =
                Gdel.boundary g ⟨v, Finset.mem_univ v⟩ := by
              unfold BGraph.boundary
              rw [← Finset.sum_add_distrib, ← Finset.sum_attach E']
              refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
              have hne : e.1 ≠ e₀ := (Finset.mem_erase.mp e.2).1
              simp [f', hne, Gdel, Subtype.ext_iff]
            rw [hbd]; exact hgnzf.2 ⟨v, Finset.mem_univ v⟩
        rw [hmul γ₁, hmul γ₂, hih_del]
      · -- Non-loop case: F(G/e₀) = F(G-e₀) + F(G)
        let X₀ : Finset G.V := {G.src e₀, G.tgt e₀}
        let Gcon := G.contractOn X₀ E'
        let T'' : Finset Gcon.E := Finset.univ.filter (fun e => e.1 ∈ T)
        have hT''_card : (Finset.univ \ T'').card ≤ k := by
          -- Gcon.E and Gdel.E are literally identical!
          exact hT'_card
        let liftγ'' (γ : {e : G.E // e ∈ T} → A) : {e : Gcon.E // e ∈ T''} → A :=
          fun e => γ ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
        have hcut_con : ∀ (γ : {e : G.E // e ∈ T} → A) (Y : Finset Gcon.V),
            Gcon.cutSum T'' (liftγ'' γ) Y =
            G.cutSum T γ (Finset.univ.filter (fun v => (if h : v ∈ X₀ then none else some ⟨v, h⟩) ∈ Y)) := by
          intro γ Y
          unfold BGraph.cutSum
          refine Finset.sum_nbij (fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => by rcases a with ⟨⟨a, _⟩, _⟩; rcases b with ⟨⟨b, _⟩, _⟩; simp only [Subtype.mk.injEq] at h; subst h; rfl)
            (fun e _ => ?_)
            (fun e _ => ?_)
          · have hene : e.1 ≠ e₀ := fun h => he₀T (h ▸ e.2)
            let ec : Gcon.E := ⟨e.1, Finset.mem_erase.mpr ⟨hene, Finset.mem_univ _⟩⟩
            exact ⟨⟨ec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · simp [liftγ'', Gcon]
        have hsim_con : Gcon.Similar T'' (liftγ'' γ₁) (liftγ'' γ₂) := fun Y => by
          rw [hcut_con, hcut_con]; exact hsim _
        have hih_con : Gcon.nzfCount A T'' (liftγ'' γ₁) = Gcon.nzfCount A T'' (liftγ'' γ₂) :=
          ih Gcon T'' hT''_card (fun e => hpos e.1) (liftγ'' γ₁) (liftγ'' γ₂)
            (fun e => hnz₁ _) (fun e => hnz₂ _) hsim_con
        have hsplit : ∀ (γ : {e : G.E // e ∈ T} → A),
            Gcon.nzfCount A T'' (liftγ'' γ) =
            Gdel.nzfCount A T' (liftγ γ) + G.nzfCount A T γ := by
          intro γ
          unfold BGraph.nzfCount
          rw [← Fintype.card_sum]
          have hdel_eq_con_out : ∀ (g : Gcon.E → A) (v : G.V) (hv : v ∉ X₀),
              Gdel.boundary g ⟨v, Finset.mem_univ v⟩ = Gcon.boundary g (some ⟨v, hv⟩) := by
            intro g v hv
            unfold BGraph.boundary
            congr 1
            · refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hs : G.src e.1 ∈ X₀
              · have hne : G.src e.1 ≠ v := fun h => hv (h ▸ hs)
                simp [Gdel, Gcon, hs, hne, Subtype.ext_iff]
              · simp [Gdel, Gcon, hs, Subtype.ext_iff]
            · refine Finset.sum_congr rfl fun e _ => ?_
              by_cases ht : G.tgt e.1 ∈ X₀
              · have hne : G.tgt e.1 ≠ v := fun h => hv (h ▸ ht)
                simp [Gdel, Gcon, ht, hne, Subtype.ext_iff]
              · simp [Gdel, Gcon, ht, Subtype.ext_iff]
          have hdel_sum_none : ∀ (g : Gcon.E → A),
              Gdel.boundary g ⟨G.src e₀, Finset.mem_univ _⟩ +
              Gdel.boundary g ⟨G.tgt e₀, Finset.mem_univ _⟩ = Gcon.boundary g none := by
            intro g
            rw [G.contractOn_boundary_none X₀ E' g]
            unfold BGraph.boundary
            have h1 : ∀ (endpt : G.E → G.V) (sgn0 : G.E → Bool),
                (∑ e : Gdel.E, if endpt e.1 = G.src e₀ then sgnA (sgn0 e.1) (g e) else 0) +
                (∑ e : Gdel.E, if endpt e.1 = G.tgt e₀ then sgnA (sgn0 e.1) (g e) else 0) =
                ∑ e : Gdel.E, if endpt e.1 ∈ X₀ then sgnA (sgn0 e.1) (g e) else 0 := by
              intro endpt sgn0
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp only [X₀, Finset.mem_insert, Finset.mem_singleton]
              by_cases h1 : endpt e.1 = G.src e₀ <;> by_cases h2 : endpt e.1 = G.tgt e₀
              · exact (hloop (h1.symm.trans h2)).elim
              · simp only [h1, hloop, ↓reduceIte, add_zero, true_or]
              · simp only [h2, Ne.symm hloop, ↓reduceIte, zero_add, or_true]
              · simp only [h1, h2, ↓reduceIte, add_zero, or_self]
            simp only [Gdel, Subtype.ext_iff]
            have hsrc := h1 G.src G.s
            have htgt := h1 G.tgt G.t
            calc (∑ e : Gdel.E, if G.src e.1 = G.src e₀ then sgnA (G.s e.1) (g e) else 0) +
                  (∑ e : Gdel.E, if G.tgt e.1 = G.src e₀ then sgnA (G.t e.1) (g e) else 0) +
                  ((∑ e : Gdel.E, if G.src e.1 = G.tgt e₀ then sgnA (G.s e.1) (g e) else 0) +
                   (∑ e : Gdel.E, if G.tgt e.1 = G.tgt e₀ then sgnA (G.t e.1) (g e) else 0))
                = ((∑ e : Gdel.E, if G.src e.1 = G.src e₀ then sgnA (G.s e.1) (g e) else 0) +
                   (∑ e : Gdel.E, if G.src e.1 = G.tgt e₀ then sgnA (G.s e.1) (g e) else 0)) +
                  ((∑ e : Gdel.E, if G.tgt e.1 = G.src e₀ then sgnA (G.t e.1) (g e) else 0) +
                   (∑ e : Gdel.E, if G.tgt e.1 = G.tgt e₀ then sgnA (G.t e.1) (g e) else 0)) := by abel
              _ = (∑ e : Gdel.E, if G.src e.1 ∈ X₀ then sgnA (G.s e.1) (g e) else 0) +
                  (∑ e : Gdel.E, if G.tgt e.1 ∈ X₀ then sgnA (G.t e.1) (g e) else 0) := by rw [hsrc, htgt]
              _ = ∑ e : Gdel.E, ((if G.src e.1 ∈ X₀ then sgnA (G.s e.1) (g e) else 0) +
                  (if G.tgt e.1 ∈ X₀ then sgnA (G.t e.1) (g e) else 0)) := by rw [Finset.sum_add_distrib]
          have hG_bd_split : ∀ (f : G.E → A) (v : G.V),
              G.boundary f v =
              Gdel.boundary (fun e => f e.1) ⟨v, Finset.mem_univ v⟩ +
              (if G.src e₀ = v then sgnA (G.s e₀) (f e₀) else 0) +
              (if G.tgt e₀ = v then sgnA (G.t e₀) (f e₀) else 0) := by
            intro f v
            unfold BGraph.boundary
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
            have hrest : ∑ e ∈ E', ((if G.src e = v then sgnA (G.s e) (f e) else 0) +
                (if G.tgt e = v then sgnA (G.t e) (f e) else 0)) =
                ∑ e : Gdel.E, ((if Gdel.src e = ⟨v, Finset.mem_univ v⟩ then sgnA (Gdel.s e) (f e.1) else 0) +
                (if Gdel.tgt e = ⟨v, Finset.mem_univ v⟩ then sgnA (Gdel.t e) (f e.1) else 0)) := by
              rw [← Finset.sum_attach E']
              refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
              simp [Gdel, Subtype.ext_iff]
            rw [hrest]; abel
          refine Fintype.card_congr
            { toFun := fun ⟨g, hgnzf, hgT⟩ =>
                let c : A := -sgnA (G.s e₀) (Gdel.boundary g ⟨G.src e₀, Finset.mem_univ _⟩)
                if hc : c = 0 then
                  Sum.inl ⟨g, ⟨hgnzf.1, fun v => by
                    by_cases hv : v.1 ∈ X₀
                    · have hsrc0 : Gdel.boundary g ⟨G.src e₀, Finset.mem_univ _⟩ = 0 := by
                        simpa [c, sgnA_eq_zero] using hc
                      rcases Finset.mem_insert.mp hv with h1 | h2
                      · have : v = ⟨G.src e₀, Finset.mem_univ _⟩ := Subtype.ext h1
                        rw [this]; exact hsrc0
                      · have h2' : v.1 = G.tgt e₀ := Finset.mem_singleton.mp h2
                        have : v = ⟨G.tgt e₀, Finset.mem_univ _⟩ := Subtype.ext h2'
                        rw [this]
                        have hsum := hdel_sum_none g
                        rw [hsrc0, zero_add, hgnzf.2 none] at hsum
                        exact hsum
                    · rw [hdel_eq_con_out g v.1 hv]
                      exact hgnzf.2 (some ⟨v.1, hv⟩)⟩, hgT⟩
                else
                  Sum.inr ⟨fun e => if h : e = e₀ then c else g ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩,
                    ⟨fun e => by dsimp only; split_ifs; exact hc; exact hgnzf.1 _,
                     fun v => by
                       let f' : G.E → A := fun e => if h : e = e₀ then c else g ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
                       change G.boundary f' v = 0
                       rw [hG_bd_split f' v]
                       have hfun : (fun e : Gdel.E => f' e.1) = g := by
                         ext e; simp [f', (Finset.mem_erase.mp e.2).1]
                       rw [hfun]
                       have hf'e₀ : f' e₀ = c := by simp [f']
                       rw [hf'e₀]
                       by_cases h1 : G.src e₀ = v
                       · subst h1
                         have h2 : G.tgt e₀ ≠ G.src e₀ := Ne.symm hloop
                         simp only [↓reduceIte, h2, add_zero]
                         dsimp only [c]
                         rw [sgnA_neg, sgnA_idem, add_neg_cancel]
                       · by_cases h2 : G.tgt e₀ = v
                         · subst h2
                           simp only [h1, ↓reduceIte, add_zero]
                           have hsum := hdel_sum_none g
                           rw [hgnzf.2 none] at hsum
                           have htgt_eq : Gdel.boundary g ⟨G.tgt e₀, Finset.mem_univ _⟩ =
                               -Gdel.boundary g ⟨G.src e₀, Finset.mem_univ _⟩ :=
                             eq_neg_of_add_eq_zero_right hsum
                           have hne : G.t e₀ = !G.s e₀ := by
                             cases hs : G.s e₀ <;> cases ht : G.t e₀
                             · exact (hpos e₀ (hs.trans ht.symm)).elim
                             · rfl
                             · rfl
                             · exact (hpos e₀ (hs.trans ht.symm)).elim
                           rw [htgt_eq, hne, sgnA_not]
                           dsimp only [c]
                           rw [sgnA_neg, sgnA_idem, neg_neg, neg_add_cancel]
                         · simp only [h1, h2, ↓reduceIte, add_zero]
                           have hvX₀ : v ∉ X₀ := by simp [X₀, Ne.symm h1, Ne.symm h2]
                           rw [hdel_eq_con_out g v hvX₀]
                           exact hgnzf.2 (some ⟨v, hvX₀⟩)⟩,
                    fun e => by
                      have hne : e.1 ≠ e₀ := fun h => he₀T (h ▸ e.2)
                      simp only [hne, ↓reduceDIte]
                      exact hgT ⟨⟨e.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩⟩
              invFun := Sum.elim
                (fun ⟨g, hgnzf, hgT⟩ =>
                  ⟨g, ⟨hgnzf.1, fun v => by
                    cases v with
                    | none =>
                      rw [← hdel_sum_none g, hgnzf.2 _, hgnzf.2 _, add_zero]
                    | some w =>
                      rw [← hdel_eq_con_out g w.1 w.2]
                      exact hgnzf.2 _⟩, hgT⟩)
                (fun ⟨f, hfnzf, hfT⟩ =>
                  ⟨fun e => f e.1, ⟨fun e => hfnzf.1 e.1, fun v => by
                    cases v with
                    | none =>
                      rw [← hdel_sum_none]
                      have h1 := hfnzf.2 (G.src e₀)
                      have h2 := hfnzf.2 (G.tgt e₀)
                      rw [hG_bd_split f (G.src e₀)] at h1
                      rw [hG_bd_split f (G.tgt e₀)] at h2
                      simp only [↓reduceIte, if_neg hloop, if_neg (Ne.symm hloop), add_zero] at h1 h2
                      have hadd := congrArg₂ (· + ·) h1 h2
                      simp only [add_zero] at hadd
                      have hcan := sgnA_ne_add (hpos e₀) (f e₀)
                      calc Gdel.boundary (fun e => f e.1) ⟨G.src e₀, Finset.mem_univ _⟩ +
                            Gdel.boundary (fun e => f e.1) ⟨G.tgt e₀, Finset.mem_univ _⟩
                          = (Gdel.boundary (fun e => f e.1) ⟨G.src e₀, Finset.mem_univ _⟩ + sgnA (G.s e₀) (f e₀)) +
                            (Gdel.boundary (fun e => f e.1) ⟨G.tgt e₀, Finset.mem_univ _⟩ + sgnA (G.t e₀) (f e₀)) -
                            (sgnA (G.s e₀) (f e₀) + sgnA (G.t e₀) (f e₀)) := by abel
                        _ = 0 - 0 := by rw [hadd, hcan]
                        _ = 0 := sub_zero 0
                    | some w =>
                      rw [← hdel_eq_con_out _ w.1 w.2]
                      have h1 := hfnzf.2 w.1
                      rw [hG_bd_split f w.1] at h1
                      have hsne : G.src e₀ ≠ w.1 := fun h => w.2 (h ▸ Finset.mem_insert_self _ _)
                      have htne : G.tgt e₀ ≠ w.1 := fun h => w.2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                      simpa [hsne, htne] using h1⟩,
                   fun e => hfT ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩⟩)
              left_inv := fun ⟨g, _, _⟩ => by
                dsimp only
                by_cases hc : -sgnA (G.s e₀) (Gdel.boundary g ⟨G.src e₀, Finset.mem_univ _⟩) = 0
                · simp only [dif_pos hc, Sum.elim_inl]
                · simp only [dif_neg hc, Sum.elim_inr]
                  apply Subtype.ext; ext e
                  exact dif_neg (Finset.mem_erase.mp e.2).1
              right_inv := fun x => by
                rcases x with ⟨g, hgnzf, _⟩ | ⟨f, hfnzf, _⟩
                · have hc : -sgnA (G.s e₀) (Gdel.boundary g ⟨G.src e₀, Finset.mem_univ _⟩) = 0 := by
                    rw [hgnzf.2 _, sgnA_zero, neg_zero]
                  simp only [Sum.elim_inl, dif_pos hc]
                · have h1 := hfnzf.2 (G.src e₀)
                  rw [hG_bd_split f (G.src e₀)] at h1
                  simp only [↓reduceIte, if_neg (Ne.symm hloop), add_zero] at h1
                  have hceq : -sgnA (G.s e₀) (Gdel.boundary (fun e => f e.1) ⟨G.src e₀, Finset.mem_univ _⟩) = f e₀ := by
                    have : Gdel.boundary (fun e => f e.1) ⟨G.src e₀, Finset.mem_univ _⟩ = -sgnA (G.s e₀) (f e₀) :=
                      eq_neg_of_add_eq_zero_left h1
                    rw [this, sgnA_neg, sgnA_idem, neg_neg]
                  have hcnz : -sgnA (G.s e₀) (Gdel.boundary (fun e => f e.1) ⟨G.src e₀, Finset.mem_univ _⟩) ≠ 0 := by
                    rw [hceq]; exact hfnzf.1 e₀
                  simp only [Sum.elim_inr]; rw [dif_neg hcnz]
                  congr 1; apply Subtype.ext; ext e
                  by_cases he : e = e₀
                  · subst he; simp only [↓reduceDIte]; exact hceq
                  · simp [he] }
        have h1 := hsplit γ₁
        have h2 := hsplit γ₂
        omega

lemma BGraph.ordinary_extend_deg_le_three (G : BGraph) (hpos : G.AllPos)
    (hex : ∃ f₀ : G.E → ZMod 2 × ZMod 3, G.IsNZF f₀)
    (y : G.V) (hnoloop : ∀ e : G.E, ¬ (G.src e = y ∧ G.tgt e = y))
    (T : Finset G.E) (hT : T = Finset.univ.filter (fun e => G.src e = y ∨ G.tgt e = y))
    (hTcard : T.card ≤ 3)
    (γ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3)
    (hγnz : ∀ e, γ e ≠ 0) (hγbd : G.cutSum T γ {y} = 0) :
    ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f ∧ ∀ e : {e : G.E // e ∈ T}, f e.1 = γ e := by
  classical
  obtain ⟨f₀, hf₀⟩ := hex
  let γ₀ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3 := fun e => f₀ e.1
  have hγ₀nz : ∀ e, γ₀ e ≠ 0 := fun e => hf₀.1 e.1
  have hγ₀bd : G.cutSum T γ₀ {y} = 0 := by
    have hbd := hf₀.2 y
    rw [← hbd]
    unfold BGraph.cutSum BGraph.boundary
    rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ T)]
    · rw [← Finset.sum_attach T]
      refine Finset.sum_nbij (fun e => e) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => by simp [γ₀])
    · intro e _ heT
      have hnot : ¬ (G.src e = y ∨ G.tgt e = y) := by simpa [hT] using heT
      push Not at hnot
      simp [hnot.1, hnot.2]
  -- Define signed contribution at y for each edge in T
  let contrib (δ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3) (e : {e : G.E // e ∈ T}) : ZMod 2 × ZMod 3 :=
    if G.src e.1 = y then sgnA (G.s e.1) (δ e) else sgnA (G.t e.1) (δ e)
  have hcontrib_nz : ∀ (δ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3),
      (∀ e, δ e ≠ 0) → ∀ e, contrib δ e ≠ 0 := by
    intro δ hδ e
    unfold contrib
    split_ifs <;> exact (sgnA_eq_zero _ _).not.mpr (hδ e)
  have hcontrib_sum : ∀ (δ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3),
      G.cutSum T δ {y} = 0 → ∑ e : {e : G.E // e ∈ T}, contrib δ e = 0 := by
    intro δ hbd
    rw [← hbd]
    unfold BGraph.cutSum
    refine Finset.sum_congr rfl fun e _ => ?_
    have heT : G.src e.1 = y ∨ G.tgt e.1 = y := (Finset.mem_filter.mp (show e.1 ∈ Finset.univ.filter (fun e => G.src e = y ∨ G.tgt e = y) from hT ▸ e.2)).2
    by_cases hs : G.src e.1 = y
    · have ht : G.tgt e.1 ≠ y := fun h => hnoloop e.1 ⟨hs, h⟩
      simp [contrib, hs, ht]
    · have ht : G.tgt e.1 = y := heT.resolve_left hs
      simp [contrib, hs, ht]
  have hcut_eq : ∀ (δ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3) (X : Finset G.V),
      let S : Finset {e : G.E // e ∈ T} := Finset.univ.filter (fun e => (G.src e.1 ∈ X) ≠ (G.tgt e.1 ∈ X))
      G.cutSum T δ X = if y ∈ X then ∑ e ∈ S, contrib δ e else -(∑ e ∈ S, contrib δ e) := by
    intro δ X S
    unfold BGraph.cutSum
    have hterm : ∀ e : {e : G.E // e ∈ T},
        (if G.src e.1 ∈ X then sgnA (G.s e.1) (δ e) else 0) +
        (if G.tgt e.1 ∈ X then sgnA (G.t e.1) (δ e) else 0) =
        if e ∈ S then (if y ∈ X then contrib δ e else -contrib δ e) else 0 := by
      intro e
      have heT : G.src e.1 = y ∨ G.tgt e.1 = y := (Finset.mem_filter.mp (show e.1 ∈ Finset.univ.filter (fun e => G.src e = y ∨ G.tgt e = y) from hT ▸ e.2)).2
      by_cases hmem : e ∈ S
      · have hdiff := (Finset.mem_filter.mp hmem).2
        simp only [hmem, ↓reduceIte]
        by_cases hs : G.src e.1 = y
        · have ht : G.tgt e.1 ≠ y := fun h => hnoloop e.1 ⟨hs, h⟩
          simp only [contrib, hs, ↓reduceIte]
          by_cases hyX : y ∈ X
          · have hsX : G.src e.1 ∈ X := hs ▸ hyX
            have htX : G.tgt e.1 ∉ X := fun h => hdiff (by simp [hsX, h])
            simp [htX, hyX]
          · have hsX : G.src e.1 ∉ X := hs ▸ hyX
            have htX : G.tgt e.1 ∈ X := by by_contra h; exact hdiff (by simp [hsX, h])
            have hneg : sgnA (G.t e.1) (δ e) = -sgnA (G.s e.1) (δ e) :=
              eq_neg_of_add_eq_zero_right (sgnA_ne_add (hpos e.1) (δ e))
            simp [htX, hyX, hneg]
        · have ht : G.tgt e.1 = y := heT.resolve_left hs
          simp only [contrib, hs, ↓reduceIte]
          by_cases hyX : y ∈ X
          · have htX : G.tgt e.1 ∈ X := ht ▸ hyX
            have hsX : G.src e.1 ∉ X := fun h => hdiff (by simp [htX, h])
            simp [hsX, htX, hyX]
          · have htX : G.tgt e.1 ∉ X := ht ▸ hyX
            have hsX : G.src e.1 ∈ X := by by_contra h; exact hdiff (by simp [htX, h])
            have hneg : sgnA (G.s e.1) (δ e) = -sgnA (G.t e.1) (δ e) :=
              eq_neg_of_add_eq_zero_left (sgnA_ne_add (hpos e.1) (δ e))
            simp [hsX, htX, hyX, hneg]
      · have hsame : (G.src e.1 ∈ X) = (G.tgt e.1 ∈ X) := by
          by_contra hdiff; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hdiff⟩)
        simp only [hmem, ↓reduceIte]
        by_cases hsX : G.src e.1 ∈ X
        · have htX : G.tgt e.1 ∈ X := hsame ▸ hsX
          simp [hsX, htX, sgnA_ne_add (hpos e.1)]
        · have htX : G.tgt e.1 ∉ X := hsame ▸ hsX
          simp [hsX, htX]
    simp_rw [hterm]
    split_ifs
    · simp only [Finset.sum_ite_mem]
      congr 1; ext x; simp
    · simp only [Finset.sum_ite_mem, Finset.sum_neg_distrib]
      congr 1; congr 1; ext x; simp
  have hsub_zero_iff : ∀ (δ : {e : G.E // e ∈ T} → ZMod 2 × ZMod 3),
      (∀ e, δ e ≠ 0) → G.cutSum T δ {y} = 0 →
      ∀ S : Finset {e : G.E // e ∈ T},
        (∑ e ∈ S, contrib δ e = 0) ↔ (S = ∅ ∨ S = Finset.univ) := by
    intro δ hδ hbd S
    have htot := hcontrib_sum δ hbd
    have hSc : S.card ≤ T.card := by
      calc S.card ≤ Fintype.card {e : G.E // e ∈ T} := Finset.card_le_univ S
        _ = T.card := Fintype.card_coe T
    constructor
    · intro hsum
      by_contra hne
      push Not at hne
      have hposS : 1 ≤ S.card := Finset.card_pos.mpr hne.1
      have hltS : S.card < T.card := by
        by_contra hge
        apply hne.2
        apply Finset.eq_univ_of_card
        rw [Fintype.card_coe]; omega
      by_cases hc1 : S.card = 1
      · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc1
        rw [he, Finset.sum_singleton] at hsum
        exact hcontrib_nz δ hδ e hsum
      · have hc_compl : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
          omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc_compl
        have hadd : (∑ x ∈ S, contrib δ x) + (∑ x ∈ Finset.univ \ S, contrib δ x) =
            ∑ x : {e : G.E // e ∈ T}, contrib δ x := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
        rw [hsum, zero_add, he, Finset.sum_singleton, htot] at hadd
        exact hcontrib_nz δ hδ e hadd
    · rintro (rfl | rfl)
      · simp
      · exact htot
  have hsim : G.Similar T γ₀ γ := by
    intro X
    rw [hcut_eq γ₀ X, hcut_eq γ X]
    split_ifs
    · rw [hsub_zero_iff γ₀ hγ₀nz hγ₀bd, hsub_zero_iff γ hγnz hγbd]
    · simp only [neg_eq_zero, hsub_zero_iff γ₀ hγ₀nz hγ₀bd, hsub_zero_iff γ hγnz hγbd]
  have hcnt := BGraph.seymour_similarity (ZMod 2 × ZMod 3) (Finset.univ \ T).card G T le_rfl hpos
    γ₀ γ hγ₀nz hγnz hsim
  have hpos0 : 0 < G.nzfCount (ZMod 2 × ZMod 3) T γ₀ := by
    unfold BGraph.nzfCount
    exact Fintype.card_pos_iff.mpr ⟨⟨f₀, hf₀, fun _ => rfl⟩⟩
  rw [hcnt] at hpos0
  unfold BGraph.nzfCount at hpos0
  obtain ⟨⟨f, hfnzf, hfT⟩⟩ := Fintype.card_pos_iff.mp hpos0
  exact ⟨f, hfnzf, hfT⟩


/-! ### Module 4: Shrubberies and Nowhere-Zero Waterings -/

def BGraph.posChords (G : BGraph) (X : Finset G.V) (σ : G.V → Bool) : Finset G.E :=
  Finset.univ.filter (fun e => G.src e ∈ X ∧ G.tgt e ∈ X ∧ (G.switch σ).s e ≠ (G.switch σ).t e)

def BGraph.Shrubbery (G : BGraph) : Prop :=
  (∀ e : G.E, G.src e = G.tgt e → G.s e = G.t e) ∧
  (∀ v : G.V, G.deg v ≤ 3) ∧
  (∀ (X : Finset G.V) (σ : G.V → Bool), 2 ≤ X.card →
    (G.subgraph X (G.posChords X σ)
      (fun _ he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)).Connected →
    2 * (G.posChords X σ).card + 4 ≤ 3 * X.card)

lemma BGraph.Shrubbery.switch {G : BGraph} (hS : G.Shrubbery) (τ : G.V → Bool) :
    (G.switch τ).Shrubbery := by
  refine ⟨?_, hS.2.1, ?_⟩
  · intro e hloop
    have heq := hS.1 e hloop
    change xor (G.s e) (τ (G.src e)) = xor (G.t e) (τ (G.tgt e))
    rw [hloop, heq]
  · intro X σ hX hconn
    let σ' : G.V → Bool := fun v => xor (τ v) (σ v)
    have hpc : (G.switch τ).posChords X σ = G.posChords X σ' := by
      ext e
      simp only [BGraph.posChords, Finset.mem_filter, Finset.mem_univ, true_and, σ', Bool.xor_assoc]
    have hconn' : (G.subgraph X (G.posChords X σ')
        (fun _ he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)).Connected := by
      intro u v
      have hr := hconn u v
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hadj with ⟨e, h1 | h2⟩
        · exact ⟨⟨e.1, hpc ▸ e.2⟩, Or.inl h1⟩
        · exact ⟨⟨e.1, hpc ▸ e.2⟩, Or.inr h2⟩
    rw [hpc]
    exact hS.2.2 X σ' hX hconn'

lemma BGraph.Shrubbery.subgraph {G : BGraph} (hS : G.Shrubbery)
    (X : Finset G.V) (F : Finset G.E) (hFX : ∀ e ∈ F, G.src e ∈ X ∧ G.tgt e ∈ X) :
    (G.subgraph X F hFX).Shrubbery := by
  let H := G.subgraph X F hFX
  refine ⟨?_, ?_, ?_⟩
  · intro e hloop
    exact hS.1 e.1 (congrArg Subtype.val hloop)
  · intro v
    have hle : H.deg v ≤ G.deg v.1 := by
      unfold BGraph.deg
      have h1 : ∀ (endpt : G.E → G.V),
          (∑ e : H.E, if endpt e.1 = v.1 then (1 : ℕ) else 0) ≤
          (∑ e : G.E, if endpt e = v.1 then (1 : ℕ) else 0) := by
        intro endpt
        have heq : (∑ e : H.E, if endpt e.1 = v.1 then (1 : ℕ) else 0) =
            ∑ e ∈ F, if endpt e = v.1 then (1 : ℕ) else 0 := by
          rw [← Finset.sum_attach F]
          rfl
        rw [heq]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hs := h1 G.src
      have ht := h1 G.tgt
      have hsrc : (∑ e : H.E, if H.src e = v then (1 : ℕ) else 0) =
          (∑ e : H.E, if G.src e.1 = v.1 then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun e _ => by simp [H, Subtype.ext_iff]
      have htgt : (∑ e : H.E, if H.tgt e = v then (1 : ℕ) else 0) =
          (∑ e : H.E, if G.tgt e.1 = v.1 then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun e _ => by simp [H, Subtype.ext_iff]
      rw [hsrc, htgt]; omega
    exact hle.trans (hS.2.1 v.1)
  · intro Y σ' hY hconn
    let Y' : Finset G.V := Y.image Subtype.val
    have hY'card : Y'.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
    let σ : G.V → Bool := fun v => if h : v ∈ X then σ' ⟨v, h⟩ else false
    have hpc_sub : (H.posChords Y σ').image Subtype.val ⊆ G.posChords Y' σ := by
      intro e he
      obtain ⟨eH, heH, rfl⟩ := Finset.mem_image.mp he
      have hm := (Finset.mem_filter.mp heH).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨H.src eH, hm.1, rfl⟩,
        Finset.mem_image.mpr ⟨H.tgt eH, hm.2.1, rfl⟩, ?_⟩
      have h1 : σ (G.src eH.1) = σ' (H.src eH) := by simp [σ, H, (hFX eH.1 eH.2).1]
      have h2 : σ (G.tgt eH.1) = σ' (H.tgt eH) := by simp [σ, H, (hFX eH.1 eH.2).2]
      simpa [h1, h2] using hm.2.2
    have hpc_le : (H.posChords Y σ').card ≤ (G.posChords Y' σ).card := by
      rw [← Finset.card_image_of_injective (H.posChords Y σ') Subtype.val_injective]
      exact Finset.card_le_card hpc_sub
    have hconn' : (G.subgraph Y' (G.posChords Y' σ)
        (fun _ he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)).Connected := by
      intro u v
      obtain ⟨uH, huH, hu_eq⟩ := Finset.mem_image.mp u.2
      obtain ⟨vH, hvH, hv_eq⟩ := Finset.mem_image.mp v.2
      have hr := hconn ⟨uH, huH⟩ ⟨vH, hvH⟩
      have lift : ∀ {a b : {z : H.V // z ∈ Y}},
          (H.subgraph Y (H.posChords Y σ')
            (fun _ he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)).Reach a b →
          (G.subgraph Y' (G.posChords Y' σ)
            (fun _ he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)).Reach
              ⟨a.1.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
              ⟨b.1.1, Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩⟩ := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hadj ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have he' : e.1.1 ∈ G.posChords Y' σ :=
              hpc_sub (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)
            have h1' : G.src e.1.1 = _ := congrArg (fun z => z.1.1) h1
            have h2' : G.tgt e.1.1 = _ := congrArg (fun z => z.1.1) h2
            exact ⟨⟨e.1.1, he'⟩, Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
          · have he' : e.1.1 ∈ G.posChords Y' σ :=
              hpc_sub (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)
            have h1' : G.src e.1.1 = _ := congrArg (fun z => z.1.1) h1
            have h2' : G.tgt e.1.1 = _ := congrArg (fun z => z.1.1) h2
            exact ⟨⟨e.1.1, he'⟩, Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩⟩
      have hl := lift hr
      have hu' : (⟨uH.1, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩ : {z : G.V // z ∈ Y'}) = u := Subtype.ext hu_eq
      have hv' : (⟨vH.1, Finset.mem_image.mpr ⟨vH, hvH, rfl⟩⟩ : {z : G.V // z ∈ Y'}) = v := Subtype.ext hv_eq
      rw [hu', hv'] at hl
      exact hl
    have hbound := hS.2.2 Y' σ (by omega) hconn'
    dsimp only [H] at hpc_le
    omega

def BGraph.IsNZW (G : BGraph) (f : G.E → ZMod 2 × ZMod 3) : Prop :=
  (∀ e : G.E, f e ≠ 0) ∧
  (∀ v : G.V, (G.boundary f v).1 = 0) ∧
  (∀ v : G.V, (G.deg v = 0 ∨ G.deg v = 3) → (G.boundary f v).2 = 0) ∧
  (∀ v : G.V, (G.deg v = 1 ∨ G.deg v = 2) → (G.boundary f v).2 ≠ 0)

lemma BGraph.isNZW_switch {G : BGraph} (σ : G.V → Bool) (f : G.E → ZMod 2 × ZMod 3) :
    (G.switch σ).IsNZW f ↔ G.IsNZW f := by
  unfold BGraph.IsNZW
  have h1 : ∀ v : G.V, ((G.switch σ).boundary f v).1 = 0 ↔ (G.boundary f v).1 = 0 := fun v => by
    rw [G.boundary_switch, sgnA_fst, sgnA_eq_zero]
  have h2 : ∀ v : G.V, ((G.switch σ).boundary f v).2 = 0 ↔ (G.boundary f v).2 = 0 := fun v => by
    rw [G.boundary_switch, sgnA_snd, sgnA_eq_zero]
  have h2' : ∀ v : G.V, ((G.switch σ).boundary f v).2 ≠ 0 ↔ (G.boundary f v).2 ≠ 0 := fun v =>
    not_congr (h2 v)
  simp only [BGraph.deg_switch, h1, h2, h2']

lemma BGraph.isNZW_neg {G : BGraph} {f : G.E → ZMod 2 × ZMod 3} (hf : G.IsNZW f) :
    G.IsNZW (fun e => -f e) := by
  refine ⟨fun e => neg_ne_zero.mpr (hf.1 e), fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [G.boundary_neg, Prod.fst_neg, hf.2.1 v, neg_zero]
  · rw [G.boundary_neg, Prod.snd_neg, hf.2.2.1 v hv, neg_zero]
  · rw [G.boundary_neg, Prod.snd_neg]; exact neg_ne_zero.mpr (hf.2.2.2 v hv)

/-! #### Extending an NZW across a removable cycle (common helper) -/

lemma zmod3_cut_adjust (b₀ : ZMod 3) (d_in k : ℕ) (hsum : d_in + k ≤ 3)
    (hb0 : (d_in = 0 ∨ d_in = 3) → b₀ = 0)
    (hbnz : (d_in = 1 ∨ d_in = 2) → b₀ ≠ 0) :
    let c : ZMod 3 := if b₀ = 0 then 1 else if d_in + k = 3 ∧ k = 1 then -b₀ else b₀
    c ≠ 0 ∧
    ((d_in + k = 0 ∨ d_in + k = 3) → b₀ + (k : ZMod 3) * c = 0) ∧
    ((d_in + k = 1 ∨ d_in + k = 2) → b₀ + (k : ZMod 3) * c ≠ 0) := by
  intro c
  have hd : d_in = 0 ∨ d_in = 1 ∨ d_in = 2 ∨ d_in = 3 := by omega
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (have h0 : b₀ = 0 := hb0 (by decide)
       clear hsum hb0 hbnz
       subst h0
       dsimp only [c]
       decide)
    | (have hnz : b₀ ≠ 0 := hbnz (by decide)
       clear hsum hb0 hbnz
       dsimp only [c]
       rw [if_neg hnz]
       revert b₀ hnz; decide)

lemma BGraph.extend_NZW_from_complement (G : BGraph) (hΔ : ∀ v : G.V, G.deg v ≤ 3)
    (X : Finset G.V) (F : Finset G.E)
    (hFX : ∀ e ∈ F, G.src e ∈ X ∧ G.tgt e ∈ X)
    (hFbd2 : ∀ v : G.V, G.boundary (fun e => if e ∈ F then (1 : ZMod 2) else 0) v = 0)
    (f' : (G.subgraph Xᶜ (Finset.univ.filter (fun e => G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ))
      (fun _ he => (Finset.mem_filter.mp he).2)).E → ZMod 2 × ZMod 3)
    (hf' : (G.subgraph Xᶜ (Finset.univ.filter (fun e => G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ))
      (fun _ he => (Finset.mem_filter.mp he).2)).IsNZW f')
    (hrealize : ∀ r : {v : G.V // v ∈ X} → ZMod 3,
      ∃ (gF : {e : G.E // e ∈ F} → ZMod 3),
        let H := G.subgraph X F hFX
        (∀ v : H.V, (G.deg v.1 = 0 ∨ G.deg v.1 = 3) → r v + H.boundary gF v = 0) ∧
        (∀ v : H.V, (G.deg v.1 = 1 ∨ G.deg v.1 = 2) → r v + H.boundary gF v ≠ 0)) :
    ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZW f := by
  classical
  let Eout : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ)
  have hEout : ∀ e ∈ Eout, G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ := fun _ he => (Finset.mem_filter.mp he).2
  let Gout := G.subgraph Xᶜ Eout hEout
  let Ccut : Finset G.E := G.cutEdges X
  let Echord : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ X ∧ G.tgt e ∈ X ∧ e ∉ F)
  -- For each vertex v ∉ X, count edges in Ccut incident to v and compute c_v
  let incCut (v : G.V) : Finset G.E :=
    Finset.univ.filter (fun e => (G.src e = v ∧ G.tgt e ∈ X) ∨ (G.tgt e = v ∧ G.src e ∈ X))
  have hdeg_split : ∀ (v : G.V) (hv : v ∈ Xᶜ), Gout.deg ⟨v, hv⟩ + (incCut v).card = G.deg v := by
    intro v hv
    have hvX : v ∉ X := Finset.mem_compl.mp hv
    unfold BGraph.deg
    have h1 : (∑ e : Gout.E, if Gout.src e = ⟨v, hv⟩ then 1 else 0) =
        ∑ e : G.E, if G.src e = v ∧ G.tgt e ∉ X then 1 else 0 := by
      trans (∑ e ∈ Eout, if G.src e = v then 1 else 0)
      · rw [← Finset.sum_attach Eout]
        refine Finset.sum_congr rfl fun e _ => ?_; simp [Gout, Subtype.ext_iff]
      · rw [← Finset.sum_subset (Finset.subset_univ Eout)]
        · refine Finset.sum_congr rfl fun e he => ?_
          have ht : G.tgt e ∉ X := Finset.mem_compl.mp (hEout e he).2
          simp [ht]
        · intro e _ heE
          by_cases hs : G.src e = v
          · have ht : G.tgt e ∈ X := by
              by_contra hnt
              exact heE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr (hs ▸ hvX), Finset.mem_compl.mpr hnt⟩)
            simp [hs, ht]
          · simp [hs]
    have h2 : (∑ e : Gout.E, if Gout.tgt e = ⟨v, hv⟩ then 1 else 0) =
        ∑ e : G.E, if G.tgt e = v ∧ G.src e ∉ X then 1 else 0 := by
      trans (∑ e ∈ Eout, if G.tgt e = v then 1 else 0)
      · rw [← Finset.sum_attach Eout]
        refine Finset.sum_congr rfl fun e _ => ?_; simp [Gout, Subtype.ext_iff]
      · rw [← Finset.sum_subset (Finset.subset_univ Eout)]
        · refine Finset.sum_congr rfl fun e he => ?_
          have hs : G.src e ∉ X := Finset.mem_compl.mp (hEout e he).1
          simp [hs]
        · intro e _ heE
          by_cases ht : G.tgt e = v
          · have hs : G.src e ∈ X := by
              by_contra hns
              exact heE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hns, Finset.mem_compl.mpr (ht ▸ hvX)⟩)
            simp [ht, hs]
          · simp [ht]
    have h3 : (incCut v).card =
        (∑ e : G.E, if G.src e = v ∧ G.tgt e ∈ X then 1 else 0) +
        (∑ e : G.E, if G.tgt e = v ∧ G.src e ∈ X then 1 else 0) := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1' : G.src e = v ∧ G.tgt e ∈ X
      · have h2' : ¬ (G.tgt e = v ∧ G.src e ∈ X) := fun h => hvX (h1'.1 ▸ h.2)
        rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2']
      · by_cases h2' : G.tgt e = v ∧ G.src e ∈ X
        · rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2']
        · rw [if_neg (by tauto), if_neg h1', if_neg h2']
    rw [h1, h2, h3]
    have hsrc : (∑ e : G.E, if G.src e = v ∧ G.tgt e ∉ X then 1 else 0) +
        (∑ e : G.E, if G.src e = v ∧ G.tgt e ∈ X then 1 else 0) =
        ∑ e : G.E, if G.src e = v then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by by_cases hs : G.src e = v <;> by_cases ht : G.tgt e ∈ X <;> simp [hs, ht]
    have htgt : (∑ e : G.E, if G.tgt e = v ∧ G.src e ∉ X then 1 else 0) +
        (∑ e : G.E, if G.tgt e = v ∧ G.src e ∈ X then 1 else 0) =
        ∑ e : G.E, if G.tgt e = v then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by by_cases ht : G.tgt e = v <;> by_cases hs : G.src e ∈ X <;> simp [ht, hs]
    omega
  let cVal (v : G.V) (hv : v ∈ Xᶜ) : ZMod 3 :=
    let b₀ := (Gout.boundary f' ⟨v, hv⟩).2
    if b₀ = 0 then 1
    else if G.deg v = 3 ∧ (incCut v).card = 1 then -b₀
    else b₀
  have hcVal : ∀ (v : G.V) (hv : v ∈ Xᶜ),
      cVal v hv ≠ 0 ∧
      ((G.deg v = 0 ∨ G.deg v = 3) → (Gout.boundary f' ⟨v, hv⟩).2 + ((incCut v).card : ZMod 3) * cVal v hv = 0) ∧
      ((G.deg v = 1 ∨ G.deg v = 2) → (Gout.boundary f' ⟨v, hv⟩).2 + ((incCut v).card : ZMod 3) * cVal v hv ≠ 0) := by
    intro v hv
    have hds := hdeg_split v hv
    have hle : Gout.deg ⟨v, hv⟩ + (incCut v).card ≤ 3 := hds.symm ▸ hΔ v
    have h := zmod3_cut_adjust (Gout.boundary f' ⟨v, hv⟩).2 (Gout.deg ⟨v, hv⟩) (incCut v).card hle
      (hf'.2.2.1 ⟨v, hv⟩) (hf'.2.2.2 ⟨v, hv⟩)
    simpa only [cVal, hds] using h
  -- Cut edge assignment in ZMod 3
  let cutVal (e : G.E) (he : e ∈ Ccut) : ZMod 3 :=
    if hs : G.src e ∈ Xᶜ then sgnA (G.s e) (cVal (G.src e) hs)
    else sgnA (G.t e) (cVal (G.tgt e) (by
      have hdiff := (Finset.mem_filter.mp he).2
      have hsX : G.src e ∈ X := by by_contra h; exact hs (Finset.mem_compl.mpr h)
      exact Finset.mem_compl.mpr fun htX => hdiff (by simp [hsX, htX])))
  have hcutVal_nz : ∀ e (he : e ∈ Ccut), cutVal e he ≠ 0 := by
    intro e he
    unfold cutVal
    split_ifs with hs
    · exact (sgnA_eq_zero _ _).not.mpr (hcVal (G.src e) hs).1
    · exact (sgnA_eq_zero _ _).not.mpr (hcVal (G.tgt e) _).1
  -- Partial function on E \ F
  let fBase : G.E → ZMod 2 × ZMod 3 := fun e =>
    if h1 : e ∈ Eout then f' ⟨e, h1⟩
    else if h2 : e ∈ Ccut then (0, cutVal e h2)
    else if e ∈ Echord then (0, 1)
    else 0
  let H := G.subgraph X F hFX
  obtain ⟨gF, hgF03, hgF12⟩ := hrealize (fun v => (G.boundary fBase v.1).2)
  let f : G.E → ZMod 2 × ZMod 3 := fun e =>
    if hF : e ∈ F then (1, gF ⟨e, hF⟩) else fBase e
  have hpart : ∀ e : G.E, e ∈ F ∨ e ∈ Eout ∨ e ∈ Ccut ∨ e ∈ Echord := by
    intro e
    by_cases hF : e ∈ F
    · exact Or.inl hF
    · by_cases hs : G.src e ∈ X <;> by_cases ht : G.tgt e ∈ X
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht, hF⟩)))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs, ht]⟩)))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs, ht]⟩)))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr ht⟩))
  have hf_eq_sum : ∀ e : G.E, f e = fBase e + (if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0) := by
    intro e
    by_cases hF : e ∈ F
    · have h1 : e ∉ Eout := fun h => Finset.mem_compl.mp (hEout e h).1 (hFX e hF).1
      have h2 : e ∉ Ccut := fun h => (Finset.mem_filter.mp h).2 (by simp [(hFX e hF).1, (hFX e hF).2])
      have h3 : e ∉ Echord := fun h => (Finset.mem_filter.mp h).2.2.2 hF
      simp [f, fBase, hF, h1, h2, h3]
    · simp [f, hF]
  have hfBase_out_bd : ∀ (v : G.V) (hv : v ∈ Xᶜ),
      (G.boundary fBase v).1 = 0 ∧
      (G.boundary fBase v).2 = (Gout.boundary f' ⟨v, hv⟩).2 + ((incCut v).card : ZMod 3) * cVal v hv := by
    intro v hv
    have hvX : v ∉ X := Finset.mem_compl.mp hv
    have hsplit : ∀ e : G.E, (G.src e = v ∨ G.tgt e = v) →
        fBase e = (if h1 : e ∈ Eout then f' ⟨e, h1⟩ else 0) +
                  (if h2 : e ∈ incCut v then ((0 : ZMod 2), cutVal e (by
                    rcases (Finset.mem_filter.mp h2).2 with ⟨hs, ht⟩ | ⟨ht, hs⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs ▸ hvX, ht]⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht ▸ hvX, hs]⟩)) else 0) := by
      intro e hev
      by_cases h1 : e ∈ Eout
      · have hni : e ∉ incCut v := fun hi => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨_, ht⟩ | ⟨_, hs⟩
          · exact Finset.mem_compl.mp (hEout e h1).2 ht
          · exact Finset.mem_compl.mp (hEout e h1).1 hs
        simp [fBase, h1, hni]
      · by_cases h2 : e ∈ Ccut
        · have hi : e ∈ incCut v := by
            have hdiff := (Finset.mem_filter.mp h2).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hev with hs | ht
            · left; refine ⟨hs, ?_⟩
              by_contra hnt; exact hdiff (by simp [hs ▸ hvX, hnt])
            · right; refine ⟨ht, ?_⟩
              by_contra hns; exact hdiff (by simp [ht ▸ hvX, hns])
          simp [fBase, h1, h2, hi]
        · exfalso
          have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
            by_contra hd; exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
          rcases hev with hs | ht
          · have hsX : G.src e ∉ X := hs ▸ hvX
            have htX : G.tgt e ∉ X := hsame ▸ hsX
            exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hsX, Finset.mem_compl.mpr htX⟩)
          · have htX : G.tgt e ∉ X := ht ▸ hvX
            have hsX : G.src e ∉ X := by rw [hsame]; exact htX
            exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hsX, Finset.mem_compl.mpr htX⟩)
    let f1 : G.E → ZMod 2 × ZMod 3 := fun e => if h1 : e ∈ Eout then f' ⟨e, h1⟩ else 0
    let f2 : G.E → ZMod 2 × ZMod 3 := fun e =>
      if h2 : e ∈ incCut v then (0, cutVal e (by
        rcases (Finset.mem_filter.mp h2).2 with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs ▸ hvX, ht]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht ▸ hvX, hs]⟩))
      else 0
    have hbd_eq : G.boundary fBase v = G.boundary f1 v + G.boundary f2 v := by
      rw [← G.boundary_add]
      unfold BGraph.boundary
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with hs
        · rw [hsplit e (Or.inl hs)]
        · rfl
      · refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with ht
        · rw [hsplit e (Or.inr ht)]
        · rfl
    have hf1_bd : G.boundary f1 v = Gout.boundary f' ⟨v, hv⟩ := by
      unfold BGraph.boundary
      congr 1
      · rw [← Finset.sum_subset (Finset.subset_univ Eout)]
        · rw [← Finset.sum_attach Eout]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp [f1, e.2, Gout, Subtype.ext_iff]
        · intro e _ he; simp [f1, he]
      · rw [← Finset.sum_subset (Finset.subset_univ Eout)]
        · rw [← Finset.sum_attach Eout]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp [f1, e.2, Gout, Subtype.ext_iff]
        · intro e _ he; simp [f1, he]
    have hf2_bd1 : (G.boundary f2 v).1 = 0 := by
      rw [G.boundary_fst]
      unfold BGraph.boundary
      have hz : ∀ (endpt : G.E → G.V) (sgn0 : G.E → Bool),
          (∑ e : G.E, if endpt e = v then sgnA (sgn0 e) (f2 e).1 else 0) = 0 := by
        intro endpt sgn0
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs
        · have : (f2 e).1 = 0 := by unfold f2; split_ifs <;> rfl
          simp [this]
        · rfl
      rw [hz, hz, add_zero]
    have hf2_bd2 : (G.boundary f2 v).2 = ((incCut v).card : ZMod 3) * cVal v hv := by
      rw [G.boundary_snd]
      unfold BGraph.boundary
      rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ (incCut v))]
      · have hconst : ∀ e ∈ incCut v,
            (if G.src e = v then sgnA (G.s e) (f2 e).2 else 0) +
            (if G.tgt e = v then sgnA (G.t e) (f2 e).2 else 0) = cVal v hv := by
          intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨hs, ht⟩ | ⟨ht, hs⟩
          · have htn : G.tgt e ≠ v := fun h => hvX (h ▸ ht)
            simp only [hs, htn, ↓reduceIte, add_zero, f2, he, ↓reduceDIte, cutVal]
            rw [dif_pos hv, sgnA_idem]
          · have hsn : G.src e ≠ v := fun h => hvX (h ▸ hs)
            have hsc : G.src e ∉ Xᶜ := fun h => Finset.mem_compl.mp h hs
            simp only [hsn, ht, ↓reduceIte, zero_add, f2, he, ↓reduceDIte, cutVal]
            rw [dif_neg hsc, sgnA_idem]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      · intro e _ he; simp [f2, he]
    rw [hbd_eq, hf1_bd]
    constructor
    · rw [Prod.fst_add, hf'.2.1 ⟨v, hv⟩, hf2_bd1, add_zero]
    · rw [Prod.snd_add, hf2_bd2]
  -- Now verify G.IsNZW f
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e
    rcases hpart e with hF | h1 | h2 | h3
    · simp only [f, hF, ↓reduceDIte]
      intro h0; exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h0)
    · have hF : e ∉ F := fun h => Finset.mem_compl.mp (hEout e h1).1 (hFX e h).1
      simp only [f, hF, ↓reduceDIte, fBase, h1]
      exact hf'.1 ⟨e, h1⟩
    · have hF : e ∉ F := fun h => (Finset.mem_filter.mp h2).2 (by simp [(hFX e h).1, (hFX e h).2])
      have h1 : e ∉ Eout := fun h => (Finset.mem_filter.mp h2).2
        (by simp [Finset.mem_compl.mp (hEout e h).1, Finset.mem_compl.mp (hEout e h).2])
      simp only [f, hF, ↓reduceDIte, fBase, h1, h2]
      intro h0; exact hcutVal_nz e h2 (congrArg Prod.snd h0)
    · have hF : e ∉ F := (Finset.mem_filter.mp h3).2.2.2
      have h1 : e ∉ Eout := fun h => Finset.mem_compl.mp (hEout e h).1 (Finset.mem_filter.mp h3).2.1
      have h2 : e ∉ Ccut := fun h => (Finset.mem_filter.mp h).2
        (by simp [(Finset.mem_filter.mp h3).2.1, (Finset.mem_filter.mp h3).2.2.1])
      simp only [f, hF, ↓reduceDIte, fBase, h1, h2, h3]
      decide
  · intro v
    rw [funext hf_eq_sum, G.boundary_add, Prod.fst_add]
    have hF1 : (G.boundary (fun e => if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0) v).1 = 0 := by
      rw [G.boundary_fst]
      have hfn : (fun e => (if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0).1) =
          (fun e => if e ∈ F then (1 : ZMod 2) else 0) := by
        ext e; by_cases h : e ∈ F <;> simp [h]
      rw [hfn]; exact hFbd2 v
    rw [hF1, add_zero]
    by_cases hv : v ∈ X
    · rw [G.boundary_fst]
      unfold BGraph.boundary
      have hsrc0 : (∑ e : G.E, if G.src e = v then sgnA (G.s e) (fBase e).1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with hs
        · have hnot : e ∉ Eout := fun h => Finset.mem_compl.mp (hEout e h).1 (hs ▸ hv)
          have h1 : (fBase e).1 = 0 := by unfold fBase; rw [dif_neg hnot]; split_ifs <;> rfl
          simp [h1]
        · rfl
      have htgt0 : (∑ e : G.E, if G.tgt e = v then sgnA (G.t e) (fBase e).1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with ht
        · have hnot : e ∉ Eout := fun h => Finset.mem_compl.mp (hEout e h).2 (ht ▸ hv)
          have h1 : (fBase e).1 = 0 := by unfold fBase; rw [dif_neg hnot]; split_ifs <;> rfl
          simp [h1]
        · rfl
      rw [hsrc0, htgt0, add_zero]
    · exact (hfBase_out_bd v (Finset.mem_compl.mpr hv)).1
  · intro v hv03
    rw [funext hf_eq_sum, G.boundary_add, Prod.snd_add]
    by_cases hv : v ∈ X
    · have hF2 : (G.boundary (fun e => if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0) v).2 =
          H.boundary gF ⟨v, hv⟩ := by
        rw [G.boundary_snd]
        unfold BGraph.boundary
        congr 1
        · rw [← Finset.sum_subset (Finset.subset_univ F)]
          · rw [← Finset.sum_attach F]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [e.2, H, Subtype.ext_iff]
          · intro e _ he; simp [he]
        · rw [← Finset.sum_subset (Finset.subset_univ F)]
          · rw [← Finset.sum_attach F]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [e.2, H, Subtype.ext_iff]
          · intro e _ he; simp [he]
      rw [hF2]; exact hgF03 ⟨v, hv⟩ hv03
    · have hF0 : (G.boundary (fun e => if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0) v).2 = 0 := by
        rw [G.boundary_snd]
        unfold BGraph.boundary
        have hsrc : (∑ e : G.E, if G.src e = v then sgnA (G.s e) (if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0).2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hs : G.src e = v
          · have hF : e ∉ F := fun hF => hv (hs ▸ (hFX e hF).1)
            simp [hs, hF, Prod.snd_zero]
          · simp [hs]
        have htgt : (∑ e : G.E, if G.tgt e = v then sgnA (G.t e) (if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0).2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases ht : G.tgt e = v
          · have hF : e ∉ F := fun hF => hv (ht ▸ (hFX e hF).2)
            simp [ht, hF, Prod.snd_zero]
          · simp [ht]
        rw [hsrc, htgt, add_zero]
      rw [hF0, add_zero, (hfBase_out_bd v (Finset.mem_compl.mpr hv)).2]
      exact (hcVal v (Finset.mem_compl.mpr hv)).2.1 hv03
  · intro v hv12
    rw [funext hf_eq_sum, G.boundary_add, Prod.snd_add]
    by_cases hv : v ∈ X
    · have hF2 : (G.boundary (fun e => if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0) v).2 =
          H.boundary gF ⟨v, hv⟩ := by
        rw [G.boundary_snd]
        unfold BGraph.boundary
        congr 1
        · rw [← Finset.sum_subset (Finset.subset_univ F)]
          · rw [← Finset.sum_attach F]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [e.2, H, Subtype.ext_iff]
          · intro e _ he; simp [he]
        · rw [← Finset.sum_subset (Finset.subset_univ F)]
          · rw [← Finset.sum_attach F]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [e.2, H, Subtype.ext_iff]
          · intro e _ he; simp [he]
      rw [hF2]; exact hgF12 ⟨v, hv⟩ hv12
    · have hF0 : (G.boundary (fun e => if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0) v).2 = 0 := by
        rw [G.boundary_snd]
        unfold BGraph.boundary
        have hsrc : (∑ e : G.E, if G.src e = v then sgnA (G.s e) (if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0).2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hs : G.src e = v
          · have hF : e ∉ F := fun hF => hv (hs ▸ (hFX e hF).1)
            simp [hs, hF, Prod.snd_zero]
          · simp [hs]
        have htgt : (∑ e : G.E, if G.tgt e = v then sgnA (G.t e) (if hF : e ∈ F then ((1 : ZMod 2), gF ⟨e, hF⟩) else 0).2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases ht : G.tgt e = v
          · have hF : e ∉ F := fun hF => hv (ht ▸ (hFX e hF).2)
            simp [ht, hF, Prod.snd_zero]
          · simp [ht]
        rw [hsrc, htgt, add_zero]
      rw [hF0, add_zero, (hfBase_out_bd v (Finset.mem_compl.mpr hv)).2]
      exact (hcVal v (Finset.mem_compl.mpr hv)).2.2 hv12

/-! #### Main Module 4 Theorem: Every shrubbery admits an NZW -/

lemma zmod3_bridge_flip (d : ℕ) (b a : ZMod 3)
    (hd : d + 1 ≤ 3) (ha : a ≠ 0)
    (hb0 : (d = 0 ∨ d = 3) → b = 0) (hbnz : (d = 1 ∨ d = 2) → b ≠ 0) :
    let fl : Bool := if d + 1 = 3 then decide (b ≠ -a) else decide (b = -a)
    let b' : ZMod 3 := if fl then -b else b
    ((d + 1 = 0 ∨ d + 1 = 3) → b' + a = 0) ∧
    ((d + 1 = 1 ∨ d + 1 = 2) → b' + a ≠ 0) := by
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hdc with rfl | rfl | rfl
  · have h0 : b = 0 := hb0 (Or.inl rfl)
    subst h0
    dsimp only; split_ifs <;> simp [ha]
  · have hnz : b ≠ 0 := hbnz (Or.inl rfl)
    clear hd hb0 hbnz
    dsimp only; revert b a hnz ha; decide
  · have hnz : b ≠ 0 := hbnz (Or.inr rfl)
    clear hd hb0 hbnz
    dsimp only; revert b a hnz ha; decide

lemma BGraph.shrubbery_has_NZW :
    ∀ n : ℕ, ∀ (G : BGraph), Fintype.card G.V ≤ n → G.Shrubbery →
      ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZW f := by
  classical
  intro n
  induction n with
  | zero =>
    intro G hcard _
    have : IsEmpty G.V := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨fun e => (IsEmpty.false (G.src e)).elim,
      ⟨fun e => (IsEmpty.false (G.src e)).elim,
       fun v => (IsEmpty.false v).elim,
       fun v => (IsEmpty.false v).elim,
       fun v => (IsEmpty.false v).elim⟩⟩
  | succ k ih =>
    intro G hcard hS
    by_cases hV0 : Fintype.card G.V = 0
    · have : IsEmpty G.V := Fintype.card_eq_zero_iff.mp hV0
      exact ⟨fun e => (IsEmpty.false (G.src e)).elim,
        ⟨fun e => (IsEmpty.false (G.src e)).elim,
         fun v => (IsEmpty.false v).elim,
         fun v => (IsEmpty.false v).elim,
         fun v => (IsEmpty.false v).elim⟩⟩
    · have : Nonempty G.V := Fintype.card_pos_iff.mp (by omega)
      -- Case 1: G is disconnected
      by_cases hconn : G.Connected
      · -- Case 2: |V| = 1
        by_cases hV1 : Fintype.card G.V = 1
        · have : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          let v₀ : G.V := Classical.arbitrary G.V
          have hdeg_eq : G.deg v₀ = 2 * Fintype.card G.E := by
            unfold BGraph.deg
            have hs : ∀ e : G.E, G.src e = v₀ := fun e => Subsingleton.elim _ _
            have ht : ∀ e : G.E, G.tgt e = v₀ := fun e => Subsingleton.elim _ _
            simp [hs, ht, two_mul]
          have hE_le1 : Fintype.card G.E ≤ 1 := by have := hS.2.1 v₀; omega
          refine ⟨fun _ => (0, 1), ⟨fun _ => by change ((0 : ZMod 2), (1 : ZMod 3)) ≠ 0; decide,
            fun v => ?_, fun v hv03 => ?_, fun v hv12 => ?_⟩⟩
          · rw [G.boundary_fst]
            unfold BGraph.boundary; simp
          · have hv_eq : v = v₀ := Subsingleton.elim _ _
            subst hv_eq
            have hE0 : Fintype.card G.E = 0 := by omega
            have : IsEmpty G.E := Fintype.card_eq_zero_iff.mp hE0
            rw [G.boundary_snd]; unfold BGraph.boundary; simp
          · have hv_eq : v = v₀ := Subsingleton.elim _ _
            subst hv_eq
            have hE1 : Fintype.card G.E = 1 := by omega
            obtain ⟨e₀, he₀⟩ := Fintype.card_eq_one_iff.mp hE1
            rw [G.boundary_snd]; unfold BGraph.boundary
            have huniv : (Finset.univ : Finset G.E) = {e₀} := by
              ext e; simp [he₀ e]
            rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
            have hloop : G.src e₀ = G.tgt e₀ := Subsingleton.elim _ _
            have hs : G.src e₀ = v₀ := Subsingleton.elim _ _
            have ht : G.tgt e₀ = v₀ := Subsingleton.elim _ _
            have hst : G.s e₀ = G.t e₀ := hS.1 e₀ hloop
            simp only [hs, ht, ↓reduceIte, hst]
            cases G.t e₀ <;> decide
        · -- |V| >= 2 and connected
          have hV2 : 2 ≤ Fintype.card G.V := by omega
          -- Case 3: G has a cut-edge
          by_cases hbridge : ∃ X : Finset G.V, X.Nonempty ∧ X ≠ Finset.univ ∧ (G.cutEdges X).card = 1
          · obtain ⟨X, hXne, hXnu, hcut1⟩ := hbridge
            obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcut1
            have hXcne : Xᶜ.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp; apply hXnu; ext v
              simp only [Finset.mem_univ, iff_true]
              by_contra hv
              have : v ∈ Xᶜ := Finset.mem_compl.mpr hv
              rw [hemp] at this; exact Finset.notMem_empty v this
            let E₁ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ X ∧ G.tgt e ∈ X)
            let E₂ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ)
            let G₁ := G.subgraph X E₁ (fun _ he => (Finset.mem_filter.mp he).2)
            let G₂ := G.subgraph Xᶜ E₂ (fun _ he => (Finset.mem_filter.mp he).2)
            have hc1 : Fintype.card G₁.V ≤ k := by
              have h1 : Fintype.card G₁.V = X.card := Fintype.card_coe X
              have h2 : X.card + Xᶜ.card = Fintype.card G.V := Finset.card_add_card_compl X
              have h3 := Finset.card_pos.mpr hXcne
              omega
            have hc2 : Fintype.card G₂.V ≤ k := by
              have h1 : Fintype.card G₂.V = Xᶜ.card := Fintype.card_coe Xᶜ
              have h2 : X.card + Xᶜ.card = Fintype.card G.V := Finset.card_add_card_compl X
              have h3 := Finset.card_pos.mpr hXne
              omega
            obtain ⟨f₁, hf₁⟩ := ih G₁ hc1 (hS.subgraph X E₁ _)
            obtain ⟨f₂, hf₂⟩ := ih G₂ hc2 (hS.subgraph Xᶜ E₂ _)
            have he₀_mem : e₀ ∈ G.cutEdges X := by rw [he₀_eq]; simp
            have he₀_diff := (Finset.mem_filter.mp he₀_mem).2
            -- Identify the endpoint in X and endpoint in Xᶜ of e₀
            let u₁ : G.V := if G.src e₀ ∈ X then G.src e₀ else G.tgt e₀
            let u₂ : G.V := if G.src e₀ ∈ X then G.tgt e₀ else G.src e₀
            let s₁ : Bool := if G.src e₀ ∈ X then G.s e₀ else G.t e₀
            let s₂ : Bool := if G.src e₀ ∈ X then G.t e₀ else G.s e₀
            have hu₁X : u₁ ∈ X := by
              by_cases hs : G.src e₀ ∈ X
              · simp [u₁, hs]
              · have ht : G.tgt e₀ ∈ X := by by_contra h; exact he₀_diff (by simp [hs, h])
                simp [u₁, hs, ht]
            have hu₂Xc : u₂ ∈ Xᶜ := by
              by_cases hs : G.src e₀ ∈ X
              · have ht : G.tgt e₀ ∉ X := fun h => he₀_diff (by simp [hs, h])
                simp [u₂, hs, Finset.mem_compl.mpr ht]
              · simp [u₂, hs, Finset.mem_compl.mpr hs]
            have hdeg₁ : ∀ v : G₁.V, G.deg v.1 = G₁.deg v + (if v.1 = u₁ then 1 else 0) := by
              intro v
              have he_part : ∀ e : G.E, e = e₀ ∨ e ∈ E₁ ∨ e ∈ E₂ := by
                intro e
                by_cases he : e = e₀
                · exact Or.inl he
                · have hnot : e ∉ G.cutEdges X := by rw [he₀_eq]; simp [he]
                  have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
                    by_contra hd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
                  by_cases hs : G.src e ∈ X
                  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hsame ▸ hs⟩))
                  · have ht : G.tgt e ∉ X := hsame ▸ hs
                    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr ht⟩))
              unfold BGraph.deg
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
              have he₀_term : (if G.src e₀ = v.1 then 1 else 0) + (if G.tgt e₀ = v.1 then 1 else 0) =
                  if v.1 = u₁ then 1 else 0 := by
                by_cases hs : G.src e₀ ∈ X
                · have ht : G.tgt e₀ ∉ X := fun h => he₀_diff (by simp [hs, h])
                  have htn : G.tgt e₀ ≠ v.1 := fun h => ht (h ▸ v.2)
                  simp [u₁, hs, htn, eq_comm]
                · have ht : G.tgt e₀ ∈ X := by by_contra h; exact he₀_diff (by simp [hs, h])
                  have hsn : G.src e₀ ≠ v.1 := fun h => hs (h ▸ v.2)
                  simp [u₁, hs, hsn, eq_comm]
              have hrest : ∑ e ∈ Finset.univ.erase e₀,
                  ((if G.src e = v.1 then 1 else 0) + (if G.tgt e = v.1 then 1 else 0)) =
                  ∑ e : G₁.E, ((if G₁.src e = v then 1 else 0) + (if G₁.tgt e = v then 1 else 0)) := by
                have hE1_sub : E₁ ⊆ Finset.univ.erase e₀ := fun e he => by
                  refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
                  subst h
                  have hm := (Finset.mem_filter.mp he).2
                  exact he₀_diff (by simp [hm.1, hm.2])
                rw [← Finset.sum_subset hE1_sub]
                · rw [← Finset.sum_attach E₁]
                  refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
                · intro e he he1
                  rcases he_part e with h0 | h1 | h2
                  · exact ((Finset.mem_erase.mp he).1 h0).elim
                  · exact (he1 h1).elim
                  · have hsn : G.src e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1 (h ▸ v.2)
                    have htn : G.tgt e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2 (h ▸ v.2)
                    simp [hsn, htn]
              rw [he₀_term, hrest]; omega
            have hdeg₂ : ∀ v : G₂.V, G.deg v.1 = G₂.deg v + (if v.1 = u₂ then 1 else 0) := by
              intro v
              have hvX : v.1 ∉ X := Finset.mem_compl.mp v.2
              have he_part : ∀ e : G.E, e = e₀ ∨ e ∈ E₁ ∨ e ∈ E₂ := by
                intro e
                by_cases he : e = e₀
                · exact Or.inl he
                · have hnot : e ∉ G.cutEdges X := by rw [he₀_eq]; simp [he]
                  have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
                    by_contra hd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
                  by_cases hs : G.src e ∈ X
                  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hsame ▸ hs⟩))
                  · have ht : G.tgt e ∉ X := hsame ▸ hs
                    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr ht⟩))
              unfold BGraph.deg
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
              have he₀_term : (if G.src e₀ = v.1 then 1 else 0) + (if G.tgt e₀ = v.1 then 1 else 0) =
                  if v.1 = u₂ then 1 else 0 := by
                by_cases hs : G.src e₀ ∈ X
                · have hsn : G.src e₀ ≠ v.1 := fun h => hvX (h ▸ hs)
                  simp [u₂, hs, hsn, eq_comm]
                · have ht : G.tgt e₀ ∈ X := by by_contra h; exact he₀_diff (by simp [hs, h])
                  have htn : G.tgt e₀ ≠ v.1 := fun h => hvX (h ▸ ht)
                  simp [u₂, hs, htn, eq_comm]
              have hrest : ∑ e ∈ Finset.univ.erase e₀,
                  ((if G.src e = v.1 then 1 else 0) + (if G.tgt e = v.1 then 1 else 0)) =
                  ∑ e : G₂.E, ((if G₂.src e = v then 1 else 0) + (if G₂.tgt e = v then 1 else 0)) := by
                have hE2_sub : E₂ ⊆ Finset.univ.erase e₀ := fun e he => by
                  refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
                  subst h
                  have hm := (Finset.mem_filter.mp he).2
                  exact he₀_diff (by simp [Finset.mem_compl.mp hm.1, Finset.mem_compl.mp hm.2])
                rw [← Finset.sum_subset hE2_sub]
                · rw [← Finset.sum_attach E₂]
                  refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
                · intro e he he2
                  rcases he_part e with h0 | h1 | h2
                  · exact ((Finset.mem_erase.mp he).1 h0).elim
                  · have hsn : G.src e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.1)
                    have htn : G.tgt e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.2)
                    simp [hsn, htn]
                  · exact (he2 h2).elim
              rw [he₀_term, hrest]; omega
            -- Choose sign flip for f₁ and f₂ independently
            let flip1 : Bool :=
              let b := (G₁.boundary f₁ ⟨u₁, hu₁X⟩).2
              let a := sgnA s₁ (1 : ZMod 3)
              if G.deg u₁ = 3 then decide (b ≠ -a) else decide (b = -a)
            let flip2 : Bool :=
              let b := (G₂.boundary f₂ ⟨u₂, hu₂Xc⟩).2
              let a := sgnA s₂ (1 : ZMod 3)
              if G.deg u₂ = 3 then decide (b ≠ -a) else decide (b = -a)
            let f₁' : G₁.E → ZMod 2 × ZMod 3 := if flip1 then fun e => -f₁ e else f₁
            let f₂' : G₂.E → ZMod 2 × ZMod 3 := if flip2 then fun e => -f₂ e else f₂
            have hf₁' : G₁.IsNZW f₁' := by unfold f₁'; split_ifs; exact G₁.isNZW_neg hf₁; exact hf₁
            have hf₂' : G₂.IsNZW f₂' := by unfold f₂'; split_ifs; exact G₂.isNZW_neg hf₂; exact hf₂
            let f : G.E → ZMod 2 × ZMod 3 := fun e =>
              if h1 : e ∈ E₁ then f₁' ⟨e, h1⟩
              else if h2 : e ∈ E₂ then f₂' ⟨e, h2⟩
              else (0, 1)
            have he_part : ∀ e : G.E, e = e₀ ∨ e ∈ E₁ ∨ e ∈ E₂ := by
              intro e
              by_cases he : e = e₀
              · exact Or.inl he
              · have hnot : e ∉ G.cutEdges X := by rw [he₀_eq]; simp [he]
                have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
                  by_contra hd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
                by_cases hs : G.src e ∈ X
                · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hsame ▸ hs⟩))
                · have ht : G.tgt e ∉ X := hsame ▸ hs
                  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr ht⟩))
            have he₀_not1 : e₀ ∉ E₁ := fun h => he₀_diff (by simp [(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2])
            have he₀_not2 : e₀ ∉ E₂ := fun h => he₀_diff (by simp [Finset.mem_compl.mp (Finset.mem_filter.mp h).2.1, Finset.mem_compl.mp (Finset.mem_filter.mp h).2.2])
            have hbd₁ : ∀ v : G₁.V, G.boundary f v.1 =
                G₁.boundary f₁' v + (if v.1 = u₁ then ((0 : ZMod 2), sgnA s₁ (1 : ZMod 3)) else 0) := by
              intro v
              unfold BGraph.boundary
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
              have he₀_t : (if G.src e₀ = v.1 then sgnA (G.s e₀) (f e₀) else 0) +
                  (if G.tgt e₀ = v.1 then sgnA (G.t e₀) (f e₀) else 0) =
                  if v.1 = u₁ then ((0 : ZMod 2), sgnA s₁ (1 : ZMod 3)) else 0 := by
                have hfe0 : f e₀ = (0, 1) := by simp [f, he₀_not1, he₀_not2]
                rw [hfe0]
                by_cases hs : G.src e₀ ∈ X
                · have ht : G.tgt e₀ ∉ X := fun h => he₀_diff (by simp [hs, h])
                  have htn : G.tgt e₀ ≠ v.1 := fun h => ht (h ▸ v.2)
                  simp only [u₁, s₁, hs, ↓reduceIte, htn, add_zero, eq_comm]
                  by_cases hv : v.1 = G.src e₀
                  · simp only [hv, ↓reduceIte]; apply Prod.ext <;> simp [sgnA_fst, sgnA_snd]
                  · simp [hv]
                · have ht : G.tgt e₀ ∈ X := by by_contra h; exact he₀_diff (by simp [hs, h])
                  have hsn : G.src e₀ ≠ v.1 := fun h => hs (h ▸ v.2)
                  simp only [u₁, s₁, hs, ↓reduceIte, hsn, zero_add, eq_comm]
                  by_cases hv : v.1 = G.tgt e₀
                  · simp only [hv, ↓reduceIte]; apply Prod.ext <;> simp [sgnA_fst, sgnA_snd]
                  · simp [hv]
              have hrest : ∑ e ∈ Finset.univ.erase e₀,
                  ((if G.src e = v.1 then sgnA (G.s e) (f e) else 0) + (if G.tgt e = v.1 then sgnA (G.t e) (f e) else 0)) =
                  ∑ e : G₁.E, ((if G₁.src e = v then sgnA (G₁.s e) (f₁' e) else 0) +
                               (if G₁.tgt e = v then sgnA (G₁.t e) (f₁' e) else 0)) := by
                have hE1_sub : E₁ ⊆ Finset.univ.erase e₀ := fun e he =>
                  Finset.mem_erase.mpr ⟨fun h => he₀_not1 (h ▸ he), Finset.mem_univ _⟩
                rw [← Finset.sum_subset hE1_sub]
                · rw [← Finset.sum_attach E₁]
                  refine Finset.sum_congr rfl fun e _ => by simp [f, e.2, G₁, Subtype.ext_iff]
                · intro e he he1
                  rcases he_part e with h0 | h1 | h2
                  · exact ((Finset.mem_erase.mp he).1 h0).elim
                  · exact (he1 h1).elim
                  · have hsn : G.src e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1 (h ▸ v.2)
                    have htn : G.tgt e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2 (h ▸ v.2)
                    simp [hsn, htn]
              rw [he₀_t, hrest, add_comm]
            have hbd₂ : ∀ v : G₂.V, G.boundary f v.1 =
                G₂.boundary f₂' v + (if v.1 = u₂ then ((0 : ZMod 2), sgnA s₂ (1 : ZMod 3)) else 0) := by
              intro v
              have hvX : v.1 ∉ X := Finset.mem_compl.mp v.2
              unfold BGraph.boundary
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
              have he₀_t : (if G.src e₀ = v.1 then sgnA (G.s e₀) (f e₀) else 0) +
                  (if G.tgt e₀ = v.1 then sgnA (G.t e₀) (f e₀) else 0) =
                  if v.1 = u₂ then ((0 : ZMod 2), sgnA s₂ (1 : ZMod 3)) else 0 := by
                have hfe0 : f e₀ = (0, 1) := by simp [f, he₀_not1, he₀_not2]
                rw [hfe0]
                by_cases hs : G.src e₀ ∈ X
                · have hsn : G.src e₀ ≠ v.1 := fun h => hvX (h ▸ hs)
                  simp only [u₂, s₂, hs, ↓reduceIte, hsn, zero_add, eq_comm]
                  by_cases hv : v.1 = G.tgt e₀
                  · simp only [hv, ↓reduceIte]; apply Prod.ext <;> simp [sgnA_fst, sgnA_snd]
                  · simp [hv]
                · have ht : G.tgt e₀ ∈ X := by by_contra h; exact he₀_diff (by simp [hs, h])
                  have htn : G.tgt e₀ ≠ v.1 := fun h => hvX (h ▸ ht)
                  simp only [u₂, s₂, hs, ↓reduceIte, htn, add_zero, eq_comm]
                  by_cases hv : v.1 = G.src e₀
                  · simp only [hv, ↓reduceIte]; apply Prod.ext <;> simp [sgnA_fst, sgnA_snd]
                  · simp [hv]
              have hrest : ∑ e ∈ Finset.univ.erase e₀,
                  ((if G.src e = v.1 then sgnA (G.s e) (f e) else 0) + (if G.tgt e = v.1 then sgnA (G.t e) (f e) else 0)) =
                  ∑ e : G₂.E, ((if G₂.src e = v then sgnA (G₂.s e) (f₂' e) else 0) +
                               (if G₂.tgt e = v then sgnA (G₂.t e) (f₂' e) else 0)) := by
                have hE2_sub : E₂ ⊆ Finset.univ.erase e₀ := fun e he =>
                  Finset.mem_erase.mpr ⟨fun h => he₀_not2 (h ▸ he), Finset.mem_univ _⟩
                rw [← Finset.sum_subset hE2_sub]
                · rw [← Finset.sum_attach E₂]
                  refine Finset.sum_congr rfl fun e _ => ?_
                  have hn1 : e.1 ∉ E₁ := fun h1 => Finset.mem_compl.mp (Finset.mem_filter.mp e.2).2.1 (Finset.mem_filter.mp h1).2.1
                  simp [f, hn1, e.2, G₂, Subtype.ext_iff]
                · intro e he he2
                  rcases he_part e with h0 | h1 | h2
                  · exact ((Finset.mem_erase.mp he).1 h0).elim
                  · have hsn : G.src e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.1)
                    have htn : G.tgt e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.2)
                    simp [hsn, htn]
                  · exact (he2 h2).elim
              rw [he₀_t, hrest, add_comm]

            refine ⟨f, ⟨?_, ?_, ?_, ?_⟩⟩
            · intro e
              unfold f; split_ifs with h1 h2
              · exact hf₁'.1 ⟨e, h1⟩
              · exact hf₂'.1 ⟨e, h2⟩
              · decide
            · intro v
              by_cases hv : v ∈ X
              · rw [hbd₁ ⟨v, hv⟩, Prod.fst_add, hf₁'.2.1 ⟨v, hv⟩, zero_add]
                split_ifs <;> rfl
              · rw [hbd₂ ⟨v, Finset.mem_compl.mpr hv⟩, Prod.fst_add, hf₂'.2.1 ⟨v, Finset.mem_compl.mpr hv⟩, zero_add]
                split_ifs <;> rfl
            · intro v hv03
              by_cases hv : v ∈ X
              · rw [hbd₁ ⟨v, hv⟩, Prod.snd_add]
                have hd := hdeg₁ ⟨v, hv⟩
                by_cases hvu : v = u₁
                · subst hvu
                  simp only [↓reduceIte] at hd ⊢
                  have hle : G₁.deg ⟨u₁, hv⟩ + 1 ≤ 3 := hd ▸ hS.2.1 u₁
                  have ha : sgnA s₁ (1 : ZMod 3) ≠ 0 := (sgnA_eq_zero _ _).not.mpr (by decide)
                  have hok := (zmod3_bridge_flip (G₁.deg ⟨u₁, hv⟩) (G₁.boundary f₁ ⟨u₁, hv⟩).2 (sgnA s₁ 1) hle ha
                    (hf₁.2.2.1 ⟨u₁, hv⟩) (hf₁.2.2.2 ⟨u₁, hv⟩)).1 (hd ▸ hv03)
                  have hbe : (G₁.boundary f₁' ⟨u₁, hv⟩).2 = if flip1 then -(G₁.boundary f₁ ⟨u₁, hv⟩).2 else (G₁.boundary f₁ ⟨u₁, hv⟩).2 := by
                    unfold f₁'; split_ifs; rw [G₁.boundary_neg, Prod.snd_neg]; rfl
                  rw [hbe]; simpa only [flip1, hd] using hok
                · simp only [hvu, ↓reduceIte, Prod.snd_zero, add_zero] at hd ⊢
                  exact hf₁'.2.2.1 ⟨v, hv⟩ (hd ▸ hv03)
              · have hvc : v ∈ Xᶜ := Finset.mem_compl.mpr hv
                rw [hbd₂ ⟨v, hvc⟩, Prod.snd_add]
                have hd := hdeg₂ ⟨v, hvc⟩
                by_cases hvu : v = u₂
                · subst hvu
                  simp only [↓reduceIte] at hd ⊢
                  have hle : G₂.deg ⟨u₂, hvc⟩ + 1 ≤ 3 := hd ▸ hS.2.1 u₂
                  have ha : sgnA s₂ (1 : ZMod 3) ≠ 0 := (sgnA_eq_zero _ _).not.mpr (by decide)
                  have hok := (zmod3_bridge_flip (G₂.deg ⟨u₂, hvc⟩) (G₂.boundary f₂ ⟨u₂, hvc⟩).2 (sgnA s₂ 1) hle ha
                    (hf₂.2.2.1 ⟨u₂, hvc⟩) (hf₂.2.2.2 ⟨u₂, hvc⟩)).1 (hd ▸ hv03)
                  have hbe : (G₂.boundary f₂' ⟨u₂, hvc⟩).2 = if flip2 then -(G₂.boundary f₂ ⟨u₂, hvc⟩).2 else (G₂.boundary f₂ ⟨u₂, hvc⟩).2 := by
                    unfold f₂'; split_ifs; rw [G₂.boundary_neg, Prod.snd_neg]; rfl
                  rw [hbe]; simpa only [flip2, hd] using hok
                · simp only [hvu, ↓reduceIte, Prod.snd_zero, add_zero] at hd ⊢
                  exact hf₂'.2.2.1 ⟨v, hvc⟩ (hd ▸ hv03)
            · intro v hv12
              by_cases hv : v ∈ X
              · rw [hbd₁ ⟨v, hv⟩, Prod.snd_add]
                have hd := hdeg₁ ⟨v, hv⟩
                by_cases hvu : v = u₁
                · subst hvu
                  simp only [↓reduceIte] at hd ⊢
                  have hle : G₁.deg ⟨u₁, hv⟩ + 1 ≤ 3 := hd ▸ hS.2.1 u₁
                  have ha : sgnA s₁ (1 : ZMod 3) ≠ 0 := (sgnA_eq_zero _ _).not.mpr (by decide)
                  have hok := (zmod3_bridge_flip (G₁.deg ⟨u₁, hv⟩) (G₁.boundary f₁ ⟨u₁, hv⟩).2 (sgnA s₁ 1) hle ha
                    (hf₁.2.2.1 ⟨u₁, hv⟩) (hf₁.2.2.2 ⟨u₁, hv⟩)).2 (hd ▸ hv12)
                  have hbe : (G₁.boundary f₁' ⟨u₁, hv⟩).2 = if flip1 then -(G₁.boundary f₁ ⟨u₁, hv⟩).2 else (G₁.boundary f₁ ⟨u₁, hv⟩).2 := by
                    unfold f₁'; split_ifs; rw [G₁.boundary_neg, Prod.snd_neg]; rfl
                  rw [hbe]; simpa only [flip1, hd] using hok
                · simp only [hvu, ↓reduceIte, Prod.snd_zero, add_zero] at hd ⊢
                  exact hf₁'.2.2.2 ⟨v, hv⟩ (hd ▸ hv12)
              · have hvc : v ∈ Xᶜ := Finset.mem_compl.mpr hv
                rw [hbd₂ ⟨v, hvc⟩, Prod.snd_add]
                have hd := hdeg₂ ⟨v, hvc⟩
                by_cases hvu : v = u₂
                · subst hvu
                  simp only [↓reduceIte] at hd ⊢
                  have hle : G₂.deg ⟨u₂, hvc⟩ + 1 ≤ 3 := hd ▸ hS.2.1 u₂
                  have ha : sgnA s₂ (1 : ZMod 3) ≠ 0 := (sgnA_eq_zero _ _).not.mpr (by decide)
                  have hok := (zmod3_bridge_flip (G₂.deg ⟨u₂, hvc⟩) (G₂.boundary f₂ ⟨u₂, hvc⟩).2 (sgnA s₂ 1) hle ha
                    (hf₂.2.2.1 ⟨u₂, hvc⟩) (hf₂.2.2.2 ⟨u₂, hvc⟩)).2 (hd ▸ hv12)
                  have hbe : (G₂.boundary f₂' ⟨u₂, hvc⟩).2 = if flip2 then -(G₂.boundary f₂ ⟨u₂, hvc⟩).2 else (G₂.boundary f₂ ⟨u₂, hvc⟩).2 := by
                    unfold f₂'; split_ifs; rw [G₂.boundary_neg, Prod.snd_neg]; rfl
                  rw [hbe]; simpa only [flip2, hd] using hok
                · simp only [hvu, ↓reduceIte, Prod.snd_zero, add_zero] at hd ⊢
                  exact hf₂'.2.2.2 ⟨v, hvc⟩ (hd ▸ hv12)
          · -- Case 4: Connected, |V| >= 2, no cut-edge => TwoEdgeConnected!
            push Not at hbridge
            have h2 : G.TwoEdgeConnected := by
              intro X hXne hXnu
              have h1 : 1 ≤ (G.cutEdges X).card :=
                Finset.card_pos.mpr ((G.connected_iff_cutEdges_nonempty.mp hconn) X hXne hXnu)
              have hne1 := hbridge X hXne hXnu
              omega
            rcases G.connected_balanced_or_unbalanced_cycle hconn with ⟨σ, hallpos⟩ | ⟨σ, X, F, e₀, hFX, hXne, he₀F, he₀neg, hFpos, hFbd2, hFconn⟩
            · -- Subcase 4b: Balanced! Switch to all-positive.
              let Gs := G.switch σ
              have hSs : Gs.Shrubbery := hS.switch σ
              have h2s : Gs.TwoEdgeConnected := h2
              have hpc_univ : Gs.posChords Finset.univ (fun _ => false) = Finset.univ := by
                ext e
                simp only [BGraph.posChords, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa using hallpos e
              have hconn_univ : (Gs.subgraph Finset.univ (Gs.posChords Finset.univ (fun _ => false))
                  (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).Connected := by
                have lift : ∀ {x y : G.V}, G.Reach x y →
                    (Gs.subgraph Finset.univ (Gs.posChords Finset.univ (fun _ => false))
                      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).Reach
                      ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ := by
                  intro x y hxy
                  induction hxy with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ hadj ih' =>
                    refine Relation.ReflTransGen.tail ih' ?_
                    rcases hadj with ⟨e, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
                    · exact ⟨⟨e, hpc_univ ▸ Finset.mem_univ e⟩, Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩⟩
                    · exact ⟨⟨e, hpc_univ ▸ Finset.mem_univ e⟩, Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩⟩
                intro a b
                exact lift (hconn a.1 b.1)
              have hp3 := hSs.2.2 Finset.univ (fun _ => false) (by simpa using hV2) hconn_univ
              rw [hpc_univ, Finset.card_univ, Finset.card_univ] at hp3
              have hdeg23 : ∀ v : Gs.V, Gs.deg v = 2 ∨ Gs.deg v = 3 := by
                intro v
                have hle3 := hSs.2.1 v
                have hge2 : 2 ≤ Gs.deg v := by
                  have hcut := h2s {v} (Finset.singleton_nonempty v) (fun h => by
                    have hc : ({v} : Finset Gs.V).card = Fintype.card Gs.V := by rw [h, Finset.card_univ]
                    rw [Finset.card_singleton] at hc; omega)
                  have hle_deg : (Gs.cutEdges {v}).card ≤ Gs.deg v := by
                    have hsum : Gs.deg v = ∑ e : Gs.E, ((if Gs.src e = v then 1 else 0) + (if Gs.tgt e = v then 1 else 0)) := by
                      unfold BGraph.deg; rw [Finset.sum_add_distrib]
                    unfold BGraph.cutEdges; rw [hsum, Finset.card_filter]
                    refine Finset.sum_le_sum fun e _ => ?_
                    by_cases h1 : Gs.src e = v <;> by_cases h2' : Gs.tgt e = v <;> simp [h1, h2']
                  omega
                omega
              have hhand : ∑ v : Gs.V, Gs.deg v = 2 * Fintype.card Gs.E := by
                rw [Gs.sum_deg_finset Finset.univ]
                simp; omega
              let V2 : Finset Gs.V := Finset.univ.filter (fun v => Gs.deg v = 2)
              have hV2card : 4 ≤ V2.card := by
                have hsum_diff : ∑ v : Gs.V, (3 - Gs.deg v) = V2.card := by
                  rw [Finset.card_filter]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rcases hdeg23 v with h | h <;> simp [h]
                have hadd : (∑ v : Gs.V, Gs.deg v) + (∑ v : Gs.V, (3 - Gs.deg v)) = 3 * Fintype.card Gs.V := by
                  rw [← Finset.sum_add_distrib]
                  have : ∀ v : Gs.V, Gs.deg v + (3 - Gs.deg v) = 3 := fun v => by have := hSs.2.1 v; omega
                  simp [this, mul_comm]
                omega
              obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < V2.card)
              obtain ⟨l₁, l₂, hl₁, hl₁nd, hl₂, hl₂nd, hdisj⟩ := Gs.two_edge_disjoint_paths h2s hx12
              have hl₁ndE := Gs.walk_nodup_edges hl₁ hl₁nd
              have hl₂ndE := Gs.walk_nodup_edges hl₂ hl₂nd
              let X : Finset Gs.V := (Gs.walkVerts x₁ l₁).toFinset ∪ (Gs.walkVerts x₁ l₂).toFinset
              let F₁ : Finset Gs.E := (l₁.map Prod.fst).toFinset
              let F₂ : Finset Gs.E := (l₂.map Prod.fst).toFinset
              let F : Finset Gs.E := F₁ ∪ F₂
              have hFX : ∀ e ∈ F, Gs.src e ∈ X ∧ Gs.tgt e ∈ X := by
                intro e he
                rcases Finset.mem_union.mp he with he1 | he2
                · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he1)
                  obtain ⟨h1, h2'⟩ := Gs.edge_ends_mem_walkVerts hl₁ hst
                  exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr h1),
                         Finset.mem_union_left _ (List.mem_toFinset.mpr h2')⟩
                · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he2)
                  obtain ⟨h1, h2'⟩ := Gs.edge_ends_mem_walkVerts hl₂ hst
                  exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr h1),
                         Finset.mem_union_right _ (List.mem_toFinset.mpr h2')⟩
              have hx₁X : x₁ ∈ X := Finset.mem_union_left _ (List.mem_toFinset.mpr (Gs.start_mem_walkVerts _ _))
              have hx₂X : x₂ ∈ X := Finset.mem_union_left _ (List.mem_toFinset.mpr (Gs.end_mem_walkVerts hl₁))
              have hFbd2 : ∀ v : Gs.V, Gs.boundary (fun e => if e ∈ F then (1 : ZMod 2) else 0) v = 0 := by
                intro v
                have hfn : (fun e => if e ∈ F then (1 : ZMod 2) else 0) =
                    (fun e => (if e ∈ F₁ then (1 : ZMod 2) else 0) + (if e ∈ F₂ then (1 : ZMod 2) else 0)) := by
                  ext e
                  by_cases h1 : e ∈ F₁
                  · have h2' : e ∉ F₂ := Finset.disjoint_left.mp hdisj h1
                    simp [F, h1, h2']
                  · by_cases h2' : e ∈ F₂ <;> simp [F, h1, h2']
                rw [hfn, Gs.boundary_add, Gs.walk_boundary_zmod2 hl₁ hl₁ndE v,
                  Gs.walk_boundary_zmod2 hl₂ hl₂ndE v]
                by_cases h1 : x₁ = v <;> by_cases h2' : x₂ = v <;> simp [h1, h2'] <;> decide
              let Hsub := Gs.subgraph X F hFX
              have hHconn : Hsub.Connected := by
                have walk_reach : ∀ {a b : Gs.V} {p : List (Gs.E × Bool)},
                    Gs.IsWalk a b p → (∀ st ∈ p, st.1 ∈ F) →
                    (ha : a ∈ X) → (hb : b ∈ X) → Hsub.Reach ⟨a, ha⟩ ⟨b, hb⟩ := by
                  intro a b p hp hmem ha hb
                  induction hp with
                  | nil _ => exact Relation.ReflTransGen.refl
                  | @cons u₁ u₂ u₃ st tl hs ht _ ih' =>
                    have hstF : st.1 ∈ F := hmem st (List.mem_cons_self ..)
                    have hu₂ : u₂ ∈ X := by
                      have hend := hFX st.1 hstF
                      cases hd : st.2
                      · rw [← ht]; simpa [BGraph.stepTgt, hd] using hend.1
                      · rw [← ht]; simpa [BGraph.stepTgt, hd] using hend.2
                    have hadj : Hsub.Adj ⟨u₁, ha⟩ ⟨u₂, hu₂⟩ := by
                      refine ⟨⟨st.1, hstF⟩, ?_⟩
                      cases hd : st.2
                      · right
                        exact ⟨Subtype.ext (by simpa [BGraph.stepTgt, hd] using ht),
                               Subtype.ext (by simpa [BGraph.stepSrc, hd] using hs)⟩
                      · left
                        exact ⟨Subtype.ext (by simpa [BGraph.stepSrc, hd] using hs),
                               Subtype.ext (by simpa [BGraph.stepTgt, hd] using ht)⟩
                    exact Relation.ReflTransGen.head hadj
                      (ih' (fun s hs' => hmem s (List.mem_cons_of_mem st hs')) hu₂ hb)
                have from_x1 : ∀ z : Hsub.V, Hsub.Reach ⟨x₁, hx₁X⟩ z := by
                  intro z
                  rcases Finset.mem_union.mp z.2 with hz1 | hz2
                  · obtain ⟨p₁, p₂, heq, hp1, _⟩ := Gs.isWalk_split_at_vert hl₁ (List.mem_toFinset.mp hz1)
                    refine walk_reach hp1 (fun st hst => Finset.mem_union_left _
                      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, heq ▸ List.mem_append_left p₂ hst, rfl⟩))) hx₁X z.2
                  · obtain ⟨p₁, p₂, heq, hp1, _⟩ := Gs.isWalk_split_at_vert hl₂ (List.mem_toFinset.mp hz2)
                    refine walk_reach hp1 (fun st hst => Finset.mem_union_right _
                      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st, heq ▸ List.mem_append_left p₂ hst, rfl⟩))) hx₁X z.2
                intro a b
                exact Relation.ReflTransGen.trans (Hsub.reach_symm (from_x1 a)) (from_x1 b)
              let Eout : Finset Gs.E := Finset.univ.filter (fun e => Gs.src e ∈ Xᶜ ∧ Gs.tgt e ∈ Xᶜ)
              let Gout := Gs.subgraph Xᶜ Eout (fun _ he => (Finset.mem_filter.mp he).2)
              have hc_out : Fintype.card Gout.V ≤ k := by
                have h1 : Fintype.card Gout.V = Xᶜ.card := Fintype.card_coe Xᶜ
                have h2' : X.card + Xᶜ.card = Fintype.card G.V := Finset.card_add_card_compl X
                have h3 : 1 ≤ X.card := Finset.card_pos.mpr ⟨x₁, hx₁X⟩
                omega
              obtain ⟨f', hf'⟩ := ih Gout hc_out (hSs.subgraph Xᶜ Eout _)
              obtain ⟨fs, hfs⟩ := Gs.extend_NZW_from_complement hSs.2.1 X F hFX hFbd2 f' hf' (fun r => by
                let S2 : Finset Hsub.V := Finset.univ.filter (fun v => Gs.deg v.1 = 1 ∨ Gs.deg v.1 = 2)
                have hx1S2 : (⟨x₁, hx₁X⟩ : Hsub.V) ∈ S2 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hx₁).2⟩
                have hx2S2 : (⟨x₂, hx₂X⟩ : Hsub.V) ∈ S2 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hx₂).2⟩
                have hS2card : 2 ≤ Fintype.card {v : Hsub.V // v ∈ S2} := by
                  rw [Fintype.card_coe]
                  exact Finset.one_lt_card.mpr ⟨⟨x₁, hx₁X⟩, hx1S2, ⟨x₂, hx₂X⟩, hx2S2,
                    fun h => hx12 (congrArg Subtype.val h)⟩
                obtain ⟨β2, hβ2nz, hβ2sum⟩ := zmod3_sum_nonzero_ge_two_pos hS2card (∑ v : Hsub.V, r v)
                let β : Hsub.V → ZMod 3 := fun v => if h : v ∈ S2 then β2 ⟨v, h⟩ else 0
                have hβsum : ∑ v : Hsub.V, (β v - r v) = 0 := by
                  rw [Finset.sum_sub_distrib, sub_eq_zero]
                  rw [← hβ2sum, ← Finset.sum_subset (Finset.subset_univ S2)]
                  · rw [← Finset.sum_attach S2]
                    refine Finset.sum_congr rfl fun v _ => by simp [β, v.2]
                  · intro v _ hv; simp [β, hv]
                obtain ⟨gF, hgF⟩ := Hsub.connected_realize_zero_sum (fun e => hallpos e.1) hHconn
                  (fun v => β v - r v) hβsum
                refine ⟨gF, fun v hv03 => ?_, fun v hv12 => ?_⟩
                · rw [hgF v]
                  have hnot : v ∉ S2 := by simp [S2]; omega
                  simp [β, hnot]
                · rw [hgF v]
                  have hmem : v ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv12⟩
                  simpa [β, hmem] using hβ2nz ⟨v, hmem⟩)
              exact ⟨fs, (G.isNZW_switch σ fs).mp hfs⟩
            · -- Subcase 4a: Unbalanced cycle (X, F, e₀) after switching by σ!
              let Gs := G.switch σ
              have hSs : Gs.Shrubbery := hS.switch σ
              let Eout : Finset Gs.E := Finset.univ.filter (fun e => Gs.src e ∈ Xᶜ ∧ Gs.tgt e ∈ Xᶜ)
              let Gout := Gs.subgraph Xᶜ Eout (fun _ he => (Finset.mem_filter.mp he).2)
              have hc_out : Fintype.card Gout.V ≤ k := by
                have h1 : Fintype.card Gout.V = Xᶜ.card := Fintype.card_coe Xᶜ
                have h2' : X.card + Xᶜ.card = Fintype.card G.V := Finset.card_add_card_compl X
                have h3 : 1 ≤ X.card := Finset.card_pos.mpr hXne
                omega
              obtain ⟨f', hf'⟩ := ih Gout hc_out (hSs.subgraph Xᶜ Eout _)
              have hFbd2s : ∀ v : Gs.V, Gs.boundary (fun e => if e ∈ F then (1 : ZMod 2) else 0) v = 0 := by
                intro v
                rw [G.boundary_switch, sgnA_eq_zero]
                exact hFbd2 v
              obtain ⟨fs, hfs⟩ := Gs.extend_NZW_from_complement hSs.2.1 X F hFX hFbd2s f' hf' (fun r => by
                let H := Gs.subgraph X F hFX
                let Hp := Gs.subgraph X (F.erase e₀) (fun e he => hFX e (Finset.mem_of_mem_erase he))
                let β : H.V → ZMod 3 := fun v => if Gs.deg v.1 = 0 ∨ Gs.deg v.1 = 3 then 0 else 1
                let δ : H.V → ZMod 3 := fun v => β v - r v
                let val₀ : ZMod 3 := -sgnA (Gs.s e₀) (∑ v : H.V, δ v)
                let b₀ : H.V → ZMod 3 := fun v =>
                  (if Gs.src e₀ = v.1 then sgnA (Gs.s e₀) val₀ else 0) +
                  (if Gs.tgt e₀ = v.1 then sgnA (Gs.t e₀) val₀ else 0)
                have hb₀_sum : ∑ v : H.V, b₀ v = ∑ v : H.V, δ v := by
                  unfold b₀
                  rw [Finset.sum_add_distrib]
                  have hs_mem : (⟨Gs.src e₀, (hFX e₀ he₀F).1⟩ : H.V) ∈ Finset.univ := Finset.mem_univ _
                  have ht_mem : (⟨Gs.tgt e₀, (hFX e₀ he₀F).2⟩ : H.V) ∈ Finset.univ := Finset.mem_univ _
                  have h1 : (∑ v : H.V, if Gs.src e₀ = v.1 then sgnA (Gs.s e₀) val₀ else 0) = sgnA (Gs.s e₀) val₀ := by
                    rw [Finset.sum_eq_single ⟨Gs.src e₀, (hFX e₀ he₀F).1⟩]
                    · simp
                    · intro v _ hne; simp [show Gs.src e₀ ≠ v.1 from fun h => hne (Subtype.ext h.symm)]
                    · intro h; exact (h hs_mem).elim
                  have h2' : (∑ v : H.V, if Gs.tgt e₀ = v.1 then sgnA (Gs.t e₀) val₀ else 0) = sgnA (Gs.s e₀) val₀ := by
                    rw [Finset.sum_eq_single ⟨Gs.tgt e₀, (hFX e₀ he₀F).2⟩]
                    · simp only [↓reduceIte]; rw [← he₀neg]
                    · intro v _ hne; simp [show Gs.tgt e₀ ≠ v.1 from fun h => hne (Subtype.ext h.symm)]
                    · intro h; exact (h ht_mem).elim
                  rw [h1, h2']
                  dsimp only [val₀]
                  rw [sgnA_neg, sgnA_idem]
                  generalize (∑ v : H.V, δ v) = S
                  revert S; decide
                have hsum' : ∑ v : Hp.V, (δ v - b₀ v) = 0 := by
                  rw [Finset.sum_sub_distrib, hb₀_sum, sub_self]
                obtain ⟨gP, hgP⟩ := Hp.connected_realize_zero_sum (fun e => hFpos e.1 e.2) hFconn
                  (fun v => δ v - b₀ v) hsum'
                let gF : H.E → ZMod 3 := fun e =>
                  if h : e.1 = e₀ then val₀ else gP ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
                have hgF_bd : ∀ v : H.V, H.boundary gF v = δ v := by
                  intro v
                  have hsplit : H.boundary gF v = b₀ v + Hp.boundary gP v := by
                    unfold BGraph.boundary
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e₀, he₀F⟩ : H.E))]
                    have hhead : (if H.src ⟨e₀, he₀F⟩ = v then sgnA (H.s ⟨e₀, he₀F⟩) (gF ⟨e₀, he₀F⟩) else 0) +
                        (if H.tgt ⟨e₀, he₀F⟩ = v then sgnA (H.t ⟨e₀, he₀F⟩) (gF ⟨e₀, he₀F⟩) else 0) = b₀ v := by
                      simp [H, gF, b₀, Subtype.ext_iff]
                    have htail : ∑ e ∈ Finset.univ.erase (⟨e₀, he₀F⟩ : H.E),
                        ((if H.src e = v then sgnA (H.s e) (gF e) else 0) +
                         (if H.tgt e = v then sgnA (H.t e) (gF e) else 0)) =
                        ∑ e : Hp.E, ((if Hp.src e = v then sgnA (Hp.s e) (gP e) else 0) +
                                     (if Hp.tgt e = v then sgnA (Hp.t e) (gP e) else 0)) := by
                      symm
                      refine Finset.sum_nbij (fun e : Hp.E => (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : H.E))
                        (fun e _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
                        (fun a _ b _ h => by rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩; simp only [Subtype.mk.injEq] at h; subst h; rfl)
                        (fun e he => ⟨⟨e.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩,
                          Finset.mem_univ _, Subtype.ext rfl⟩)
                        (fun e _ => by
                          have hne : e.1 ≠ e₀ := (Finset.mem_erase.mp e.2).1
                          simp [H, Hp, gF, hne, Subtype.ext_iff])
                    rw [hhead, htail]
                  rw [hsplit, hgP v, add_sub_cancel]
                refine ⟨gF, fun v hv03 => ?_, fun v hv12 => ?_⟩
                · rw [hgF_bd v]; simp [δ, β, hv03]
                · rw [hgF_bd v]
                  have hnot : ¬ (Gs.deg v.1 = 0 ∨ Gs.deg v.1 = 3) := by omega
                  simp [δ, β, hnot])
              exact ⟨fs, (G.isNZW_switch σ fs).mp hfs⟩
      · -- Case 1: G is disconnected
        rw [G.connected_iff_cutEdges_nonempty] at hconn
        push Not at hconn
        obtain ⟨X, hXne, hXnu, hemp⟩ := hconn
        have hXcne : Xᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hXnu; ext v; simp only [Finset.mem_univ, iff_true]
          by_contra hv
          have : v ∈ Xᶜ := Finset.mem_compl.mpr hv
          rw [h] at this; exact Finset.notMem_empty v this
        let E₁ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ X ∧ G.tgt e ∈ X)
        let E₂ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ)
        let G₁ := G.subgraph X E₁ (fun _ he => (Finset.mem_filter.mp he).2)
        let G₂ := G.subgraph Xᶜ E₂ (fun _ he => (Finset.mem_filter.mp he).2)
        have hc1 : Fintype.card G₁.V ≤ k := by
          have h1 : Fintype.card G₁.V = X.card := Fintype.card_coe X
          have h2 : X.card + Xᶜ.card = Fintype.card G.V := Finset.card_add_card_compl X
          have h3 := Finset.card_pos.mpr hXcne
          omega
        have hc2 : Fintype.card G₂.V ≤ k := by
          have h1 : Fintype.card G₂.V = Xᶜ.card := Fintype.card_coe Xᶜ
          have h2 : X.card + Xᶜ.card = Fintype.card G.V := Finset.card_add_card_compl X
          have h3 := Finset.card_pos.mpr hXne
          omega
        obtain ⟨f₁, hf₁⟩ := ih G₁ hc1 (hS.subgraph X E₁ _)
        obtain ⟨f₂, hf₂⟩ := ih G₂ hc2 (hS.subgraph Xᶜ E₂ _)
        have hpart : ∀ e : G.E, e ∈ E₁ ∨ e ∈ E₂ := by
          intro e
          have hnot : e ∉ G.cutEdges X := by rw [hemp]; exact Finset.notMem_empty e
          have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
            by_contra hd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
          by_cases hs : G.src e ∈ X
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hsame ▸ hs⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr (hsame ▸ hs)⟩)
        let f : G.E → ZMod 2 × ZMod 3 := fun e =>
          if h1 : e ∈ E₁ then f₁ ⟨e, h1⟩
          else f₂ ⟨e, (hpart e).resolve_left h1⟩
        have hdeg₁ : ∀ v : G₁.V, G.deg v.1 = G₁.deg v := by
          intro v; unfold BGraph.deg; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.src e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1 (h ▸ v.2)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.tgt e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2 (h ▸ v.2)
              simp [hne]
        have hdeg₂ : ∀ v : G₂.V, G.deg v.1 = G₂.deg v := by
          intro v; have hvX := Finset.mem_compl.mp v.2; unfold BGraph.deg; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]; refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.src e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.1)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]; refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.tgt e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.2)
              simp [hne]
        have hbd₁ : ∀ v : G₁.V, G.boundary f v.1 = G₁.boundary f₁ v := by
          intro v; unfold BGraph.boundary; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [f, e.2, G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.src e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1 (h ▸ v.2)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [f, e.2, G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.tgt e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2 (h ▸ v.2)
              simp [hne]
        have hbd₂ : ∀ v : G₂.V, G.boundary f v.1 = G₂.boundary f₂ v := by
          intro v; have hvX := Finset.mem_compl.mp v.2; unfold BGraph.boundary; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]
              refine Finset.sum_congr rfl fun e _ => ?_
              have hn1 : e.1 ∉ E₁ := fun h1 => Finset.mem_compl.mp (Finset.mem_filter.mp e.2).2.1 (Finset.mem_filter.mp h1).2.1
              simp [f, hn1, G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.src e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.1)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]
              refine Finset.sum_congr rfl fun e _ => ?_
              have hn1 : e.1 ∉ E₁ := fun h1 => Finset.mem_compl.mp (Finset.mem_filter.mp e.2).2.1 (Finset.mem_filter.mp h1).2.1
              simp [f, hn1, G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.tgt e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.2)
              simp [hne]
        refine ⟨f, ⟨fun e => by dsimp only [f]; split_ifs; exact hf₁.1 _; exact hf₂.1 _,
          fun v => by
            by_cases hv : v ∈ X
            · rw [hbd₁ ⟨v, hv⟩]; exact hf₁.2.1 ⟨v, hv⟩
            · rw [hbd₂ ⟨v, Finset.mem_compl.mpr hv⟩]; exact hf₂.2.1 ⟨v, Finset.mem_compl.mpr hv⟩,
          fun v hv03 => by
            by_cases hv : v ∈ X
            · rw [hbd₁ ⟨v, hv⟩]; exact hf₁.2.2.1 ⟨v, hv⟩ (hdeg₁ ⟨v, hv⟩ ▸ hv03)
            · rw [hbd₂ ⟨v, Finset.mem_compl.mpr hv⟩]; exact hf₂.2.2.1 ⟨v, Finset.mem_compl.mpr hv⟩ (hdeg₂ ⟨v, Finset.mem_compl.mpr hv⟩ ▸ hv03),
          fun v hv12 => by
            by_cases hv : v ∈ X
            · rw [hbd₁ ⟨v, hv⟩]; exact hf₁.2.2.2 ⟨v, hv⟩ (hdeg₁ ⟨v, hv⟩ ▸ hv12)
            · rw [hbd₂ ⟨v, Finset.mem_compl.mpr hv⟩]; exact hf₂.2.2.2 ⟨v, Finset.mem_compl.mpr hv⟩ (hdeg₂ ⟨v, Finset.mem_compl.mpr hv⟩ ▸ hv12)⟩⟩


/-! ### Module 5: Beta-reduction from general flow-admissible graphs to cubic shrubberies -/

def BGraph.beta (G : BGraph) : ℕ :=
  ∑ v : G.V, Int.natAbs (2 * (G.deg v : ℤ) - 5)

lemma natAbs_two_mul_sub_five_pos (d : ℕ) : 1 ≤ Int.natAbs (2 * (d : ℤ) - 5) := by
  omega

/-- Half-edges incident to a vertex `v`. -/
abbrev BGraph.HalfEdges (G : BGraph) (v : G.V) : Type :=
  {e : G.E // G.src e = v} ⊕ {e : G.E // G.tgt e = v}

lemma BGraph.card_halfEdges (G : BGraph) (v : G.V) :
    Fintype.card (G.HalfEdges v) = G.deg v := by
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  unfold BGraph.deg
  rw [Finset.card_filter, Finset.card_filter]

lemma BGraph.boundary_eq_sum_halfEdges {A : Type*} [AddCommGroup A] (G : BGraph)
    (f : G.E → A) (v : G.V) :
    G.boundary f v =
    ∑ h : G.HalfEdges v,
      Sum.elim (fun e => sgnA (G.s e.1) (f e.1)) (fun e => sgnA (G.t e.1) (f e.1)) h := by
  unfold BGraph.boundary
  rw [Fintype.sum_sum_type]
  congr 1
  · trans (∑ e ∈ Finset.univ.filter (fun e : G.E => G.src e = v), sgnA (G.s e) (f e))
    · rw [Finset.sum_filter]
    · symm
      refine Finset.sum_nbij (fun e => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
  · trans (∑ e ∈ Finset.univ.filter (fun e : G.E => G.tgt e = v), sgnA (G.t e) (f e))
    · rw [Finset.sum_filter]
    · symm
      refine Finset.sum_nbij (fun e => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)

lemma BGraph.beta_step_deg1_absurd (G : BGraph) (hfa : G.FlowAdmissible) (v₀ : G.V) :
    G.deg v₀ ≠ 1 := by
  intro hdeg1
  obtain ⟨φ, hφnz, hφfl⟩ := hfa
  have hc : Fintype.card (G.HalfEdges v₀) = 1 := by rw [G.card_halfEdges, hdeg1]
  obtain ⟨h₀, hh₀⟩ := Fintype.card_eq_one_iff.mp hc
  have hbd := hφfl v₀
  rw [G.boundary_eq_sum_halfEdges] at hbd
  have huniv : (Finset.univ : Finset (G.HalfEdges v₀)) = {h₀} := by ext h; simp [hh₀ h]
  rw [huniv, Finset.sum_singleton] at hbd
  cases h₀ with
  | inl e => exact hφnz e.1 ((sgnA_eq_zero _ _).mp hbd)
  | inr e => exact hφnz e.1 ((sgnA_eq_zero _ _).mp hbd)

lemma BGraph.beta_step_pos_loop (G : BGraph) (hfa : G.FlowAdmissible) (hconn : G.Connected)
    (e₀ : G.E) (hloop : G.src e₀ = G.tgt e₀) (hpos : G.s e₀ ≠ G.t e₀) :
    (∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f) ∨
    (∃ G' : BGraph, G'.beta < G.beta ∧ G'.FlowAdmissible ∧
      ∀ f' : G'.E → ZMod 2 × ZMod 3, G'.IsNZF f' → ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f) := by
  classical
  obtain ⟨φ, hφnz, hφfl⟩ := hfa
  let v₀ : G.V := G.src e₀
  have htgt : G.tgt e₀ = v₀ := hloop.symm
  let E' : Finset G.E := Finset.univ.erase e₀
  let G' := G.subgraph Finset.univ E' (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hdeg' : ∀ v : G.V, G.deg v = G'.deg ⟨v, Finset.mem_univ v⟩ + (if v = v₀ then 2 else 0) := by
    intro v
    unfold BGraph.deg
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have hhead : (if G.src e₀ = v then 1 else 0) + (if G.tgt e₀ = v then 1 else 0) =
        if v = v₀ then 2 else 0 := by
      rw [htgt]; by_cases h : v = v₀ <;> simp [v₀, h, eq_comm]
    have hrest : ∑ e ∈ E', ((if G.src e = v then 1 else 0) + (if G.tgt e = v then 1 else 0)) =
        ∑ e : G'.E, ((if G'.src e = ⟨v, Finset.mem_univ v⟩ then 1 else 0) +
                     (if G'.tgt e = ⟨v, Finset.mem_univ v⟩ then 1 else 0)) := by
      rw [← Finset.sum_attach E']
      refine Finset.sum_congr rfl fun e _ => by simp [G', Subtype.ext_iff]
    rw [hhead, hrest]; omega
  have hbd' : ∀ {A : Type} [AddCommGroup A] (f : G.E → A) (v : G.V),
      G.boundary f v = G'.boundary (fun e => f e.1) ⟨v, Finset.mem_univ v⟩ := by
    intro A _ f v
    unfold BGraph.boundary
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have hz : (if G.src e₀ = v then sgnA (G.s e₀) (f e₀) else 0) +
              (if G.tgt e₀ = v then sgnA (G.t e₀) (f e₀) else 0) = 0 := by
      rw [hloop]; by_cases h : G.tgt e₀ = v <;> simp [h, sgnA_ne_add hpos]
    rw [hz, zero_add, ← Finset.sum_attach E']
    refine Finset.sum_congr rfl fun e _ => by simp [G', Subtype.ext_iff]
  have hfa' : G'.FlowAdmissible :=
    ⟨fun e => φ e.1, fun e => hφnz e.1, fun v => by change G'.boundary (fun e => φ e.1) ⟨v.1, Finset.mem_univ v.1⟩ = 0; rw [← hbd' φ v.1]; exact hφfl v.1⟩
  have hge2 : 2 ≤ G.deg v₀ := by have := hdeg' v₀; simp at this; omega
  by_cases hd2 : G.deg v₀ = 2
  · left
    have hV1 : Fintype.card G.V = 1 := by
      by_contra hne
      have hV2 : 2 ≤ Fintype.card G.V := by
        have := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega
      have hnu : ({v₀} : Finset G.V) ≠ Finset.univ := fun h => by
        have hc : ({v₀} : Finset G.V).card = Fintype.card G.V := by rw [h, Finset.card_univ]
        rw [Finset.card_singleton] at hc; omega
      obtain ⟨e, he⟩ := (G.connected_iff_cutEdges_nonempty.mp hconn) {v₀} (Finset.singleton_nonempty v₀) hnu
      have hdiff := (Finset.mem_filter.mp he).2
      have hne0 : e ≠ e₀ := fun h => by subst h; exact hdiff (by simp [v₀, htgt])
      have hd'0 : G'.deg ⟨v₀, Finset.mem_univ v₀⟩ = 0 := by have := hdeg' v₀; simp at this; omega
      have hge1 : 1 ≤ G'.deg ⟨v₀, Finset.mem_univ v₀⟩ := by
        have hm : e ∈ E' := Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
        unfold BGraph.deg
        rw [← Finset.sum_add_distrib]
        have hpos_t : 1 ≤ (if G'.src ⟨e, hm⟩ = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0) +
            (if G'.tgt ⟨e, hm⟩ = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0) := by
          by_cases hs : G.src e = v₀
          · simp [G', hs]
          · have ht : G.tgt e = v₀ := by
              by_contra ht; exact hdiff (by simp [hs, ht])
            simp [G', ht]
        exact hpos_t.trans (Finset.single_le_sum (f := fun x : G'.E => (if G'.src x = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0) + (if G'.tgt x = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨e, hm⟩ : G'.E)))
      omega
    have : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hE1 : ∀ e : G.E, e = e₀ := by
      intro e
      by_contra hne0
      have hm : e ∈ E' := Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
      have hd'0 : G'.deg ⟨v₀, Finset.mem_univ v₀⟩ = 0 := by have := hdeg' v₀; simp at this; omega
      have hge1 : 1 ≤ G'.deg ⟨v₀, Finset.mem_univ v₀⟩ := by
        unfold BGraph.deg
        rw [← Finset.sum_add_distrib]
        have hs : G'.src ⟨e, hm⟩ = ⟨v₀, Finset.mem_univ v₀⟩ := Subtype.ext (Subsingleton.elim _ _)
        have hpos_t : 1 ≤ (if G'.src ⟨e, hm⟩ = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0) +
            (if G'.tgt ⟨e, hm⟩ = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0) := by simp [hs]
        exact hpos_t.trans (Finset.single_le_sum (f := fun x : G'.E => (if G'.src x = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0) + (if G'.tgt x = ⟨v₀, Finset.mem_univ v₀⟩ then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨e, hm⟩ : G'.E)))
      omega
    refine ⟨fun _ => (0, 1), fun _ => by change ((0 : ZMod 2), (1 : ZMod 3)) ≠ 0; decide, fun v => ?_⟩
    rw [hbd' (fun _ => ((0 : ZMod 2), (1 : ZMod 3))) v]
    have : IsEmpty G'.E := ⟨fun e => (Finset.mem_erase.mp e.2).1 (hE1 e.1)⟩
    unfold BGraph.boundary; simp
  · by_cases hd3 : G.deg v₀ = 3
    · exfalso
      have hd'1 : G'.deg ⟨v₀, Finset.mem_univ v₀⟩ = 1 := by have := hdeg' v₀; simp at this; omega
      exact G'.beta_step_deg1_absurd hfa' ⟨v₀, Finset.mem_univ v₀⟩ hd'1
    · right
      have hd4 : 4 ≤ G.deg v₀ := by omega
      refine ⟨G', ?_, hfa', ?_⟩
      · unfold BGraph.beta
        have hGsum : ∑ v : G.V, Int.natAbs (2 * (G.deg v : ℤ) - 5) =
            ∑ v : G'.V, Int.natAbs (2 * (G.deg v.1 : ℤ) - 5) :=
          (Finset.sum_nbij (fun v : G'.V => v.1) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v _ => ⟨⟨v, Finset.mem_univ v⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hGsum]
        refine Finset.sum_lt_sum (fun v _ => ?_) ⟨⟨v₀, Finset.mem_univ v₀⟩, Finset.mem_univ _, ?_⟩
        · have hv := hdeg' v.1
          have hveq : (⟨v.1, Finset.mem_univ v.1⟩ : G'.V) = v := rfl
          rw [hveq] at hv
          by_cases h : v.1 = v₀
          · rw [h] at hv; simp at hv; rw [h]; omega
          · simp [h] at hv; rw [hv]
        · have hv := hdeg' v₀; simp at hv
          change Int.natAbs (2 * (G'.deg ⟨v₀, Finset.mem_univ v₀⟩ : ℤ) - 5) < Int.natAbs (2 * (G.deg v₀ : ℤ) - 5)
          omega
      · intro f' hf'
        let f : G.E → ZMod 2 × ZMod 3 := fun e =>
          if h : e = e₀ then (0, 1) else f' ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
        refine ⟨f, fun e => ?_, fun v => ?_⟩
        · dsimp only [f]; split_ifs
          · change ((0 : ZMod 2), (1 : ZMod 3)) ≠ 0; decide
          · exact hf'.1 _
        · rw [hbd' f v]
          have hfun : (fun e : G'.E => f e.1) = f' := by
            funext e; simp [f, (Finset.mem_erase.mp e.2).1]
          rw [hfun]; exact hf'.2 _

lemma BGraph.beta_step_deg2 (G : BGraph) (hfa : G.FlowAdmissible)
    (hnopos : ∀ e : G.E, G.src e = G.tgt e → G.s e = G.t e)
    (v₀ : G.V) (hdeg2 : G.deg v₀ = 2) :
    ∃ G' : BGraph, G'.beta < G.beta ∧ G'.FlowAdmissible ∧
      ∀ f' : G'.E → ZMod 2 × ZMod 3, G'.IsNZF f' → ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f := by
  classical
  obtain ⟨φ, hφnz, hφfl⟩ := hfa
  have hc2 : (Finset.univ : Finset (G.HalfEdges v₀)).card = 2 := by
    rw [Finset.card_univ, G.card_halfEdges, hdeg2]
  obtain ⟨h₁, h₂, hh12, hunivH⟩ := Finset.card_eq_two.mp hc2
  let edgeOf (h : G.HalfEdges v₀) : G.E := Sum.elim Subtype.val Subtype.val h
  let signAt (h : G.HalfEdges v₀) : Bool := Sum.elim (fun e => G.s e.1) (fun e => G.t e.1) h
  let otherV (h : G.HalfEdges v₀) : G.V := Sum.elim (fun e => G.tgt e.1) (fun e => G.src e.1) h
  let otherSign (h : G.HalfEdges v₀) : Bool := Sum.elim (fun e => G.t e.1) (fun e => G.s e.1) h
  let e₁ : G.E := edgeOf h₁
  let e₂ : G.E := edgeOf h₂
  have hbd_v0 : ∀ {A : Type} [AddCommGroup A] (f : G.E → A),
      G.boundary f v₀ = sgnA (signAt h₁) (f e₁) + sgnA (signAt h₂) (f e₂) := by
    intro A _ f
    rw [G.boundary_eq_sum_halfEdges, hunivH, Finset.sum_pair hh12]
    cases h₁ <;> cases h₂ <;> rfl
  have he12 : e₁ ≠ e₂ := by
    intro heq
    have hloop : G.src e₁ = G.tgt e₁ := by
      cases h₁ with
      | inl a =>
        cases h₂ with
        | inl b => exact (hh12 (congrArg Sum.inl (Subtype.ext heq))).elim
        | inr b =>
          have hab : a.1 = b.1 := heq
          have hb : G.tgt e₁ = v₀ := by simpa [e₁, edgeOf, hab] using b.2
          exact a.2.trans hb.symm
      | inr a =>
        cases h₂ with
        | inl b =>
          have hab : a.1 = b.1 := heq
          have hb : G.src e₁ = v₀ := by simpa [e₁, edgeOf, hab] using b.2
          exact hb.trans a.2.symm
        | inr b => exact (hh12 (congrArg Sum.inr (Subtype.ext heq))).elim
    have hst : G.s e₁ = G.t e₁ := hnopos e₁ hloop
    have hs12 : signAt h₁ = signAt h₂ := by
      cases h₁ with
      | inl a =>
        cases h₂ with
        | inl b => exact (hh12 (congrArg Sum.inl (Subtype.ext heq))).elim
        | inr b =>
          change G.s a.1 = G.t b.1
          have : a.1 = b.1 := heq
          rw [← this]; exact hst
      | inr a =>
        cases h₂ with
        | inl b =>
          change G.t a.1 = G.s b.1
          have : a.1 = b.1 := heq
          rw [← this]; exact hst.symm
        | inr b => exact (hh12 (congrArg Sum.inr (Subtype.ext heq))).elim
    have h0 := hφfl v₀
    rw [hbd_v0 φ, ← heq, ← hs12] at h0
    cases hs1 : signAt h₁ <;> rw [hs1] at h0 <;> simp only [sgnA_true, sgnA_false] at h0 <;> exact hφnz e₁ (by omega)
  have hother_ne : ∀ h : G.HalfEdges v₀, otherV h ≠ v₀ := by
    intro h heq
    have hmem : ∀ x : G.HalfEdges v₀, x = h₁ ∨ x = h₂ := fun x => by
      have : x ∈ ({h₁, h₂} : Finset _) := hunivH ▸ Finset.mem_univ x
      simpa using this
    cases h with
    | inl a =>
      have hoth : G.tgt a.1 = v₀ := heq
      let h' : G.HalfEdges v₀ := Sum.inr ⟨a.1, hoth⟩
      rcases hmem (Sum.inl a) with h1 | h1 <;> rcases hmem h' with h2 | h2
      · have hcontra : h' = Sum.inl a := h2.trans h1.symm; dsimp only [h'] at hcontra; cases hcontra
      · exact he12 (show edgeOf h₁ = edgeOf h₂ by rw [← h1, ← h2]; rfl)
      · exact he12 (show edgeOf h₁ = edgeOf h₂ by rw [← h2, ← h1]; rfl)
      · have hcontra : h' = Sum.inl a := h2.trans h1.symm; dsimp only [h'] at hcontra; cases hcontra
    | inr a =>
      have hoth : G.src a.1 = v₀ := heq
      let h' : G.HalfEdges v₀ := Sum.inl ⟨a.1, hoth⟩
      rcases hmem (Sum.inr a) with h1 | h1 <;> rcases hmem h' with h2 | h2
      · have hcontra : h' = Sum.inr a := h2.trans h1.symm; dsimp only [h'] at hcontra; cases hcontra
      · exact he12 (show edgeOf h₁ = edgeOf h₂ by rw [← h1, ← h2]; rfl)
      · exact he12 (show edgeOf h₁ = edgeOf h₂ by rw [← h2, ← h1]; rfl)
      · have hcontra : h' = Sum.inr a := h2.trans h1.symm; dsimp only [h'] at hcontra; cases hcontra
  have hrest_no_v0 : ∀ e : G.E, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v₀ ∧ G.tgt e ≠ v₀ := by
    intro e h1 h2
    have hmem : ∀ x : G.HalfEdges v₀, x = h₁ ∨ x = h₂ := fun x => by
      have : x ∈ ({h₁, h₂} : Finset _) := hunivH ▸ Finset.mem_univ x
      simpa using this
    constructor
    · intro hs
      rcases hmem (Sum.inl ⟨e, hs⟩) with hx | hx
      · exact h1 (by have := congrArg edgeOf hx; simpa [edgeOf, e₁] using this)
      · exact h2 (by have := congrArg edgeOf hx; simpa [edgeOf, e₂] using this)
    · intro ht
      rcases hmem (Sum.inr ⟨e, ht⟩) with hx | hx
      · exact h1 (by have := congrArg edgeOf hx; simpa [edgeOf, e₁] using this)
      · exact h2 (by have := congrArg edgeOf hx; simpa [edgeOf, e₂] using this)
  let sameSgn : Bool := decide (signAt h₁ = signAt h₂)
  let G' : BGraph :=
    { V := {v : G.V // v ≠ v₀}
      E := Option {e : G.E // e ≠ e₁ ∧ e ≠ e₂}
      src := Option.elim' ⟨otherV h₁, hother_ne h₁⟩ (fun e => ⟨G.src e.1, (hrest_no_v0 e.1 e.2.1 e.2.2).1⟩)
      tgt := Option.elim' ⟨otherV h₂, hother_ne h₂⟩ (fun e => ⟨G.tgt e.1, (hrest_no_v0 e.1 e.2.1 e.2.2).2⟩)
      s := Option.elim' (otherSign h₁) (fun e => G.s e.1)
      t := Option.elim' (if sameSgn then !(otherSign h₂) else otherSign h₂) (fun e => G.t e.1) }
  have hcontrib_e1 : ∀ {A : Type} [AddCommGroup A] (a : A) (v : G.V) (hv : v ≠ v₀),
      (if G.src e₁ = v then sgnA (G.s e₁) a else 0) + (if G.tgt e₁ = v then sgnA (G.t e₁) a else 0) =
      if otherV h₁ = v then sgnA (otherSign h₁) a else 0 := by
    intro A _ a v hv
    rcases hh : h₁ with x | x
    · have hsn : G.src x.1 ≠ v := x.2.symm ▸ hv.symm
      simp [e₁, edgeOf, otherV, otherSign, hh, hsn]; split_ifs with hc <;> simp [hc]
    · have htn : G.tgt x.1 ≠ v := x.2.symm ▸ hv.symm
      simp [e₁, edgeOf, otherV, otherSign, hh, htn]; split_ifs with hc <;> simp [hc]
  have hcontrib_e2 : ∀ {A : Type} [AddCommGroup A] (a : A) (v : G.V) (hv : v ≠ v₀),
      (if G.src e₂ = v then sgnA (G.s e₂) a else 0) + (if G.tgt e₂ = v then sgnA (G.t e₂) a else 0) =
      if otherV h₂ = v then sgnA (otherSign h₂) a else 0 := by
    intro A _ a v hv
    rcases hh : h₂ with x | x
    · have hsn : G.src x.1 ≠ v := x.2.symm ▸ hv.symm
      simp [e₂, edgeOf, otherV, otherSign, hh, hsn]; split_ifs with hc <;> simp [hc]
    · have htn : G.tgt x.1 ≠ v := x.2.symm ▸ hv.symm
      simp [e₂, edgeOf, otherV, otherSign, hh, htn]; split_ifs with hc <;> simp [hc]
  have hdeg_eq : ∀ v : G'.V, G'.deg v = G.deg v.1 := by
    intro v
    unfold BGraph.deg
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fintype.sum_option]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩)]
    have h1 : (if G.src e₁ = v.1 then (1 : ℕ) else 0) + (if G.tgt e₁ = v.1 then 1 else 0) =
        if otherV h₁ = v.1 then 1 else 0 := by
      rcases hh : h₁ with x | x
      · have hsn : G.src x.1 ≠ v.1 := x.2.symm ▸ v.2.symm
        simp [e₁, edgeOf, otherV, hh, hsn]; split_ifs with hc <;> simp [hc]
      · have htn : G.tgt x.1 ≠ v.1 := x.2.symm ▸ v.2.symm
        simp [e₁, edgeOf, otherV, hh, htn]; split_ifs with hc <;> simp [hc]
    have h2 : (if G.src e₂ = v.1 then (1 : ℕ) else 0) + (if G.tgt e₂ = v.1 then 1 else 0) =
        if otherV h₂ = v.1 then 1 else 0 := by
      rcases hh : h₂ with x | x
      · have hsn : G.src x.1 ≠ v.1 := x.2.symm ▸ v.2.symm
        simp [e₂, edgeOf, otherV, hh, hsn]; split_ifs with hc <;> simp [hc]
      · have htn : G.tgt x.1 ≠ v.1 := x.2.symm ▸ v.2.symm
        simp [e₂, edgeOf, otherV, hh, htn]; split_ifs with hc <;> simp [hc]
    have hrest : ∑ e : {e : G.E // e ≠ e₁ ∧ e ≠ e₂},
        ((if G'.src (some e) = v then (1 : ℕ) else 0) + (if G'.tgt (some e) = v then 1 else 0)) =
        ∑ e ∈ (Finset.univ.erase e₁).erase e₂,
          ((if G.src e = v.1 then (1 : ℕ) else 0) + (if G.tgt e = v.1 then 1 else 0)) := by
      refine Finset.sum_nbij (fun e => e.1)
        (fun e _ => Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩)
        (fun e _ => by simp [G', Subtype.ext_iff])
    rw [h1, h2, ← hrest]
    simp only [G', Option.elim'_none, Subtype.ext_iff]
    omega
  have hbd_rel : ∀ {A : Type} [AddCommGroup A] (f : G.E → A) (f' : G'.E → A),
      f e₁ = f' none → f e₂ = (if sameSgn then -(f' none) else f' none) →
      (∀ e : {e : G.E // e ≠ e₁ ∧ e ≠ e₂}, f e.1 = f' (some e)) →
      ∀ v : G'.V, G'.boundary f' v = G.boundary f v.1 := by
    intro A _ f f' hfe1 hfe2 hfest v
    unfold BGraph.boundary
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fintype.sum_option]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩)]
    rw [hcontrib_e1 (f e₁) v.1 v.2, hcontrib_e2 (f e₂) v.1 v.2, hfe1, hfe2]
    have hrest : ∑ e : {e : G.E // e ≠ e₁ ∧ e ≠ e₂},
        ((if G'.src (some e) = v then sgnA (G'.s (some e)) (f' (some e)) else 0) +
         (if G'.tgt (some e) = v then sgnA (G'.t (some e)) (f' (some e)) else 0)) =
        ∑ e ∈ (Finset.univ.erase e₁).erase e₂,
          ((if G.src e = v.1 then sgnA (G.s e) (f e) else 0) +
           (if G.tgt e = v.1 then sgnA (G.t e) (f e) else 0)) := by
      refine Finset.sum_nbij (fun e => e.1)
        (fun e _ => Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩)
        (fun e _ => by simp [G', hfest e, Subtype.ext_iff])
    rw [hrest]
    have ht2 : (if G'.tgt none = v then sgnA (G'.t none) (f' none) else 0) =
        if otherV h₂ = v.1 then sgnA (otherSign h₂) (if sameSgn then -f' none else f' none) else 0 := by
      simp only [G', Option.elim'_none, Subtype.ext_iff]
      cases sameSgn <;> simp [sgnA_not, sgnA_neg]
    rw [ht2]
    simp only [G', Option.elim'_none, Subtype.ext_iff]
    abel
  refine ⟨G', ?_, ?_, ?_⟩
  · unfold BGraph.beta
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have hrest : ∑ v : G'.V, Int.natAbs (2 * (G'.deg v : ℤ) - 5) =
        ∑ v ∈ Finset.univ.erase v₀, Int.natAbs (2 * (G.deg v : ℤ) - 5) := by
      refine Finset.sum_nbij (fun v => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ => by rw [hdeg_eq v])
    rw [hrest, hdeg2]
    have : Int.natAbs (2 * (2 : ℤ) - 5) = 1 := by decide
    omega
  · let φ' : G'.E → ℤ := Option.elim' (φ e₁) (fun e => φ e.1)
    refine ⟨φ', fun e => by cases e <;> exact hφnz _, fun v => ?_⟩
    have hφ2 : φ e₂ = if sameSgn then -φ e₁ else φ e₁ := by
      have h0 := hφfl v₀
      rw [hbd_v0 φ] at h0
      unfold sameSgn
      cases h1 : signAt h₁ <;> cases h2 : signAt h₂ <;> simp_all <;> omega
    rw [hbd_rel φ φ' rfl hφ2 (fun _ => rfl) v]
    exact hφfl v.1
  · intro f' hf'
    let f : G.E → ZMod 2 × ZMod 3 := fun e =>
      if h1 : e = e₁ then f' none
      else if h2 : e = e₂ then (if sameSgn then -f' none else f' none)
      else f' (some ⟨e, h1, h2⟩)
    refine ⟨f, fun e => ?_, fun v => ?_⟩
    · dsimp only [f]
      split_ifs
      · exact hf'.1 none
      · exact neg_ne_zero.mpr (hf'.1 none)
      · exact hf'.1 none
      · exact hf'.1 _
    · by_cases hv : v = v₀
      · subst hv
        rw [hbd_v0 f]
        have hfe1 : f e₁ = f' none := by simp [f]
        have hfe2 : f e₂ = if sameSgn then -f' none else f' none := by simp [f, he12.symm]
        rw [hfe1, hfe2]
        unfold sameSgn
        cases h1 : signAt h₁ <;> cases h2 : signAt h₂ <;> simp
      · rw [← hbd_rel f f' (by simp [f]) (by simp [f, he12.symm])
          (fun e => by simp [f, e.2.1, e.2.2]) ⟨v, hv⟩]
        exact hf'.2 ⟨v, hv⟩

lemma BGraph.beta_step_deg_ge4 (G : BGraph) (hfa : G.FlowAdmissible)
    (v₀ : G.V) (hdeg4 : 4 ≤ G.deg v₀) :
    ∃ G' : BGraph, G'.beta < G.beta ∧ G'.FlowAdmissible ∧
      ∀ f' : G'.E → ZMod 2 × ZMod 3, G'.IsNZF f' → ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f := by
  classical
  obtain ⟨φ, hφnz, hφfl⟩ := hfa
  have hc4 : 2 ≤ (Finset.univ : Finset (G.HalfEdges v₀)).card := by
    rw [Finset.card_univ, G.card_halfEdges]; omega
  obtain ⟨h₁, _, h₂, _, hh12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset (G.HalfEdges v₀)).card)
  let mvSrc (e : G.E) : Bool := decide (∃ hs : G.src e = v₀, Sum.inl ⟨e, hs⟩ = h₁ ∨ Sum.inl ⟨e, hs⟩ = h₂)
  let mvTgt (e : G.E) : Bool := decide (∃ ht : G.tgt e = v₀, Sum.inr ⟨e, ht⟩ = h₁ ∨ Sum.inr ⟨e, ht⟩ = h₂)
  have hmvSrc_imp : ∀ e, mvSrc e = true → G.src e = v₀ := fun e h => by
    obtain ⟨hs, _⟩ := of_decide_eq_true h; exact hs
  have hmvTgt_imp : ∀ e, mvTgt e = true → G.tgt e = v₀ := fun e h => by
    obtain ⟨ht, _⟩ := of_decide_eq_true h; exact ht
  have hmv_count : (∑ e : G.E, if mvSrc e then (1 : ℕ) else 0) +
      (∑ e : G.E, if mvTgt e then (1 : ℕ) else 0) = 2 := by
    have hbij : (Finset.univ.filter (fun h : G.HalfEdges v₀ => h = h₁ ∨ h = h₂)).card = 2 := by
      have : Finset.univ.filter (fun h : G.HalfEdges v₀ => h = h₁ ∨ h = h₂) = {h₁, h₂} := by
        ext h; simp
      rw [this, Finset.card_pair hh12]
    rw [← hbij, Finset.card_filter, Fintype.sum_sum_type]
    congr 1
    · trans (∑ e ∈ Finset.univ.filter (fun e : G.E => G.src e = v₀), if mvSrc e then (1 : ℕ) else 0)
      · rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro e _ he
        have hns : G.src e ≠ v₀ := by simpa using he
        have hmv : mvSrc e = false := by
          by_contra ht; exact hns (hmvSrc_imp e (Bool.eq_true_of_not_eq_false ht))
        simp [hmv]
      · symm
        refine Finset.sum_nbij (fun h : {e : G.E // G.src e = v₀} => h.1)
          (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun h _ => by
            by_cases hor : Sum.inl h = h₁ ∨ Sum.inl h = h₂
            · have hm : mvSrc h.1 = true := decide_eq_true ⟨h.2, hor⟩
              simp [hor, hm]
            · have hm : mvSrc h.1 = false := decide_eq_false fun ⟨hs, h'⟩ => hor h'
              simp [hor, hm])
    · trans (∑ e ∈ Finset.univ.filter (fun e : G.E => G.tgt e = v₀), if mvTgt e then (1 : ℕ) else 0)
      · rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro e _ he
        have hnt : G.tgt e ≠ v₀ := by simpa using he
        have hmv : mvTgt e = false := by
          by_contra ht; exact hnt (hmvTgt_imp e (Bool.eq_true_of_not_eq_false ht))
        simp [hmv]
      · symm
        refine Finset.sum_nbij (fun h : {e : G.E // G.tgt e = v₀} => h.1)
          (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun h _ => by
            by_cases hor : Sum.inr h = h₁ ∨ Sum.inr h = h₂
            · have hm : mvTgt h.1 = true := decide_eq_true ⟨h.2, hor⟩
              simp [hor, hm]
            · have hm : mvTgt h.1 = false := decide_eq_false fun ⟨ht, h'⟩ => hor h'
              simp [hor, hm])
  let D : ℤ :=
    (∑ e : G.E, if mvSrc e then sgnA (G.s e) (φ e) else 0) +
    (∑ e : G.E, if mvTgt e then sgnA (G.t e) (φ e) else 0)
  by_cases hD : D = 0
  · -- Subcase 6a: D = 0, no new edge needed
    let G' : BGraph :=
      { V := Option G.V
        E := G.E
        src := fun e => if mvSrc e then none else some (G.src e)
        tgt := fun e => if mvTgt e then none else some (G.tgt e)
        s := G.s
        t := G.t }
    have hdeg_none : G'.deg none = 2 := by
      unfold BGraph.deg
      have h1 : ∀ (endpt : G.E → G.V) (mv : G.E → Bool),
          (∑ e : G.E, if (if mv e then none else some (endpt e)) = (none : Option G.V) then 1 else 0) =
          ∑ e : G.E, if mv e then 1 else 0 := fun endpt mv =>
        Finset.sum_congr rfl fun e _ => by cases mv e <;> simp
      simpa [G', h1] using hmv_count
    have hdeg_v0 : G'.deg (some v₀) + 2 = G.deg v₀ := by
      rw [← hdeg_none]
      unfold BGraph.deg
      have h1 : ∀ (endpt : G.E → G.V) (mv : G.E → Bool) (himp : ∀ e, mv e = true → endpt e = v₀),
          (∑ e : G.E, if (if mv e then none else some (endpt e)) = some v₀ then 1 else 0) +
          (∑ e : G.E, if (if mv e then none else some (endpt e)) = (none : Option G.V) then 1 else 0) =
          ∑ e : G.E, if endpt e = v₀ then 1 else 0 := by
        intro endpt mv himp
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mv e
        · simp
        · simp [himp e hm]
      have hs := h1 G.src mvSrc hmvSrc_imp
      have ht := h1 G.tgt mvTgt hmvTgt_imp
      dsimp only [G']; omega
    have hdeg_other : ∀ v : G.V, v ≠ v₀ → G'.deg (some v) = G.deg v := by
      intro v hv
      unfold BGraph.deg
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvSrc e
        · simp [G', hm]
        · have : G.src e ≠ v := fun h => hv (h ▸ hmvSrc_imp e hm)
          simp [G', hm, this]
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvTgt e
        · simp [G', hm]
        · have : G.tgt e ≠ v := fun h => hv (h ▸ hmvTgt_imp e hm)
          simp [G', hm, this]
    have hbd_sum_v0 : ∀ {A : Type} [AddCommGroup A] (f : G.E → A),
        G'.boundary f (some v₀) + G'.boundary f none = G.boundary f v₀ := by
      intro A _ f
      unfold BGraph.boundary
      have h1 : ∀ (endpt : G.E → G.V) (sgn0 : G.E → Bool) (mv : G.E → Bool) (himp : ∀ e, mv e = true → endpt e = v₀),
          (∑ e : G.E, if (if mv e then none else some (endpt e)) = some v₀ then sgnA (sgn0 e) (f e) else 0) +
          (∑ e : G.E, if (if mv e then none else some (endpt e)) = (none : Option G.V) then sgnA (sgn0 e) (f e) else 0) =
          ∑ e : G.E, if endpt e = v₀ then sgnA (sgn0 e) (f e) else 0 := by
        intro endpt sgn0 mv himp
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mv e
        · simp
        · simp [himp e hm]
      have hs := h1 G.src G.s mvSrc hmvSrc_imp
      have ht := h1 G.tgt G.t mvTgt hmvTgt_imp
      dsimp only [G']
      calc _ = ((∑ e : G.E, if (if mvSrc e then none else some (G.src e)) = some v₀ then sgnA (G.s e) (f e) else 0) +
                (∑ e : G.E, if (if mvSrc e then none else some (G.src e)) = none then sgnA (G.s e) (f e) else 0)) +
               ((∑ e : G.E, if (if mvTgt e then none else some (G.tgt e)) = some v₀ then sgnA (G.t e) (f e) else 0) +
                (∑ e : G.E, if (if mvTgt e then none else some (G.tgt e)) = none then sgnA (G.t e) (f e) else 0)) := by abel
        _ = _ := by rw [hs, ht]
    have hbd_other : ∀ {A : Type} [AddCommGroup A] (f : G.E → A) (v : G.V), v ≠ v₀ →
        G'.boundary f (some v) = G.boundary f v := by
      intro A _ f v hv
      unfold BGraph.boundary
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvSrc e
        · simp [G', hm]
        · have : G.src e ≠ v := fun h => hv (h ▸ hmvSrc_imp e hm)
          simp [G', hm, this]
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvTgt e
        · simp [G', hm]
        · have : G.tgt e ≠ v := fun h => hv (h ▸ hmvTgt_imp e hm)
          simp [G', hm, this]
    refine ⟨G', ?_, ?_, ?_⟩
    · unfold BGraph.beta
      rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
        ← Finset.add_sum_erase Finset.univ (fun v : G.V => Int.natAbs (2 * (G.deg v : ℤ) - 5)) (Finset.mem_univ v₀)]
      have hrest : ∑ v ∈ Finset.univ.erase v₀, Int.natAbs (2 * (G'.deg (some v) : ℤ) - 5) =
          ∑ v ∈ Finset.univ.erase v₀, Int.natAbs (2 * (G.deg v : ℤ) - 5) :=
        Finset.sum_congr rfl fun v hv => by rw [hdeg_other v (Finset.mem_erase.mp hv).1]
      rw [hrest, hdeg_none]
      omega
    · refine ⟨φ, hφnz, fun v => ?_⟩
      cases v with
      | none =>
        have hnone : G'.boundary φ none = D := by
          unfold BGraph.boundary D
          congr 1
          · refine Finset.sum_congr rfl fun e _ => by cases hm : mvSrc e <;> simp [G', hm]
          · refine Finset.sum_congr rfl fun e _ => by cases hm : mvTgt e <;> simp [G', hm]
        rw [hnone, hD]
      | some w =>
        by_cases hw : w = v₀
        · subst hw
          have hnone : G'.boundary φ none = 0 := by
            have : G'.boundary φ none = D := by
              unfold BGraph.boundary D
              congr 1
              · refine Finset.sum_congr rfl fun e _ => by cases hm : mvSrc e <;> simp [G', hm]
              · refine Finset.sum_congr rfl fun e _ => by cases hm : mvTgt e <;> simp [G', hm]
            rw [this, hD]
          have hsum := hbd_sum_v0 φ
          rw [hnone, add_zero, hφfl w] at hsum; exact hsum
        · rw [hbd_other φ w hw]; exact hφfl w
    · intro f' hf'
      refine ⟨f', hf'.1, fun v => ?_⟩
      by_cases hv : v = v₀
      · subst hv; rw [← hbd_sum_v0 f', hf'.2 (some v), hf'.2 none, add_zero]
      · rw [← hbd_other f' v hv]; exact hf'.2 (some v)
  · -- Subcase 6b: D ≠ 0, add positive edge none between some v₀ and none
    let G' : BGraph :=
      { V := Option G.V
        E := Option G.E
        src := Option.elim' (some v₀) (fun e => if mvSrc e then none else some (G.src e))
        tgt := Option.elim' none (fun e => if mvTgt e then none else some (G.tgt e))
        s := Option.elim' true G.s
        t := Option.elim' false G.t }
    have hdeg_none : G'.deg none = 3 := by
      unfold BGraph.deg
      rw [Fintype.sum_option, Fintype.sum_option]
      have hs0 : (if G'.src none = (none : G'.V) then (1 : ℕ) else 0) = 0 := by simp [G']
      have ht0 : (if G'.tgt none = (none : G'.V) then (1 : ℕ) else 0) = 1 := by simp [G']
      have hss : (∑ e : G.E, if G'.src (some e) = (none : G'.V) then (1 : ℕ) else 0) =
          ∑ e : G.E, if mvSrc e then 1 else 0 :=
        Finset.sum_congr rfl fun e _ => by cases hm : mvSrc e <;> simp [G', hm]
      have htt : (∑ e : G.E, if G'.tgt (some e) = (none : G'.V) then (1 : ℕ) else 0) =
          ∑ e : G.E, if mvTgt e then 1 else 0 :=
        Finset.sum_congr rfl fun e _ => by cases hm : mvTgt e <;> simp [G', hm]
      rw [hs0, ht0, hss, htt]
      omega
    have hdeg_v0 : G'.deg (some v₀) + 1 = G.deg v₀ := by
      unfold BGraph.deg
      rw [Fintype.sum_option, Fintype.sum_option]
      have hs0 : (if G'.src none = (some v₀ : G'.V) then (1 : ℕ) else 0) = 1 := by simp [G']
      have ht0 : (if G'.tgt none = (some v₀ : G'.V) then (1 : ℕ) else 0) = 0 := by simp [G']
      have hss : (∑ e : G.E, if G'.src (some e) = (some v₀ : G'.V) then (1 : ℕ) else 0) +
          (∑ e : G.E, if mvSrc e then 1 else 0) =
          ∑ e : G.E, if G.src e = v₀ then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by
          cases hm : mvSrc e
          · simp [G', hm]
          · simp [G', hm, hmvSrc_imp e hm]
      have htt : (∑ e : G.E, if G'.tgt (some e) = (some v₀ : G'.V) then (1 : ℕ) else 0) +
          (∑ e : G.E, if mvTgt e then 1 else 0) =
          ∑ e : G.E, if G.tgt e = v₀ then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by
          cases hm : mvTgt e
          · simp [G', hm]
          · simp [G', hm, hmvTgt_imp e hm]
      rw [hs0, ht0]
      omega
    have hdeg_other : ∀ v : G.V, v ≠ v₀ → G'.deg (some v) = G.deg v := by
      intro v hv
      unfold BGraph.deg
      rw [Fintype.sum_option, Fintype.sum_option]
      have hs0 : (if G'.src none = (some v : G'.V) then (1 : ℕ) else 0) = 0 := by simp [G', hv.symm]
      have ht0 : (if G'.tgt none = (some v : G'.V) then (1 : ℕ) else 0) = 0 := by simp [G']
      rw [hs0, ht0, zero_add, zero_add]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvSrc e
        · simp [G', hm]
        · have : G.src e ≠ v := fun h => hv (h ▸ hmvSrc_imp e hm)
          simp [G', hm, this]
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvTgt e
        · simp [G', hm]
        · have : G.tgt e ≠ v := fun h => hv (h ▸ hmvTgt_imp e hm)
          simp [G', hm, this]
    have hbd_sum_v0 : ∀ {A : Type} [AddCommGroup A] (f' : G'.E → A),
        G'.boundary f' (some v₀) + G'.boundary f' none = G.boundary (fun e => f' (some e)) v₀ := by
      intro A _ f'
      unfold BGraph.boundary
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      have hs0a : (if G'.src none = (some v₀ : G'.V) then sgnA (G'.s none) (f' none) else 0) = f' none := by simp [G']
      have ht0a : (if G'.tgt none = (some v₀ : G'.V) then sgnA (G'.t none) (f' none) else 0) = 0 := by simp [G']
      have hs0b : (if G'.src none = (none : G'.V) then sgnA (G'.s none) (f' none) else 0) = 0 := by simp [G']
      have ht0b : (if G'.tgt none = (none : G'.V) then sgnA (G'.t none) (f' none) else 0) = -f' none := by simp [G']
      rw [hs0a, ht0a, hs0b, ht0b, zero_add, zero_add]
      have hs : (∑ e : G.E, if G'.src (some e) = (some v₀ : G'.V) then sgnA (G'.s (some e)) (f' (some e)) else 0) +
          (∑ e : G.E, if G'.src (some e) = (none : G'.V) then sgnA (G'.s (some e)) (f' (some e)) else 0) =
          ∑ e : G.E, if G.src e = v₀ then sgnA (G.s e) (f' (some e)) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by
          cases hm : mvSrc e
          · simp [G', hm]
          · simp [G', hm, hmvSrc_imp e hm]
      have ht : (∑ e : G.E, if G'.tgt (some e) = (some v₀ : G'.V) then sgnA (G'.t (some e)) (f' (some e)) else 0) +
          (∑ e : G.E, if G'.tgt (some e) = (none : G'.V) then sgnA (G'.t (some e)) (f' (some e)) else 0) =
          ∑ e : G.E, if G.tgt e = v₀ then sgnA (G.t e) (f' (some e)) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by
          cases hm : mvTgt e
          · simp [G', hm]
          · simp [G', hm, hmvTgt_imp e hm]
      calc (f' none + ∑ e : G.E, if G'.src (some e) = (some v₀ : G'.V) then sgnA (G'.s (some e)) (f' (some e)) else 0) +
            (∑ e : G.E, if G'.tgt (some e) = (some v₀ : G'.V) then sgnA (G'.t (some e)) (f' (some e)) else 0) +
            ((∑ e : G.E, if G'.src (some e) = (none : G'.V) then sgnA (G'.s (some e)) (f' (some e)) else 0) +
             (-f' none + ∑ e : G.E, if G'.tgt (some e) = (none : G'.V) then sgnA (G'.t (some e)) (f' (some e)) else 0))
          = (f' none + -f' none) +
            ((∑ e : G.E, if G'.src (some e) = (some v₀ : G'.V) then sgnA (G'.s (some e)) (f' (some e)) else 0) +
             (∑ e : G.E, if G'.src (some e) = (none : G'.V) then sgnA (G'.s (some e)) (f' (some e)) else 0)) +
            ((∑ e : G.E, if G'.tgt (some e) = (some v₀ : G'.V) then sgnA (G'.t (some e)) (f' (some e)) else 0) +
             (∑ e : G.E, if G'.tgt (some e) = (none : G'.V) then sgnA (G'.t (some e)) (f' (some e)) else 0)) := by abel
        _ = _ := by rw [add_neg_cancel, zero_add, hs, ht]
    have hbd_other : ∀ {A : Type} [AddCommGroup A] (f' : G'.E → A) (v : G.V), v ≠ v₀ →
        G'.boundary f' (some v) = G.boundary (fun e => f' (some e)) v := by
      intro A _ f' v hv
      unfold BGraph.boundary
      rw [Fintype.sum_option, Fintype.sum_option]
      have hs0 : (if G'.src none = (some v : G'.V) then sgnA (G'.s none) (f' none) else 0) = 0 := by simp [G', hv.symm]
      have ht0 : (if G'.tgt none = (some v : G'.V) then sgnA (G'.t none) (f' none) else 0) = 0 := by simp [G']
      rw [hs0, ht0, zero_add, zero_add]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvSrc e
        · simp [G', hm]
        · have : G.src e ≠ v := fun h => hv (h ▸ hmvSrc_imp e hm)
          simp [G', hm, this]
      · refine Finset.sum_congr rfl fun e _ => ?_
        cases hm : mvTgt e
        · simp [G', hm]
        · have : G.tgt e ≠ v := fun h => hv (h ▸ hmvTgt_imp e hm)
          simp [G', hm, this]
    refine ⟨G', ?_, ?_, ?_⟩
    · unfold BGraph.beta
      rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
        ← Finset.add_sum_erase Finset.univ (fun v : G.V => Int.natAbs (2 * (G.deg v : ℤ) - 5)) (Finset.mem_univ v₀)]
      have hrest : ∑ v ∈ Finset.univ.erase v₀, Int.natAbs (2 * (G'.deg (some v) : ℤ) - 5) =
          ∑ v ∈ Finset.univ.erase v₀, Int.natAbs (2 * (G.deg v : ℤ) - 5) :=
        Finset.sum_congr rfl fun v hv => by rw [hdeg_other v (Finset.mem_erase.mp hv).1]
      rw [hrest, hdeg_none]
      omega
    · let φ' : G'.E → ℤ := Option.elim' D φ
      have hnone : G'.boundary φ' none = 0 := by
        unfold BGraph.boundary
        rw [Fintype.sum_option, Fintype.sum_option]
        have hs0 : (if G'.src none = (none : G'.V) then sgnA (G'.s none) (φ' none) else 0) = 0 := by simp [G']
        have ht0 : (if G'.tgt none = (none : G'.V) then sgnA (G'.t none) (φ' none) else 0) = -D := by simp [G', φ']
        have hs : (∑ e : G.E, if G'.src (some e) = (none : G'.V) then sgnA (G'.s (some e)) (φ' (some e)) else 0) =
            ∑ e : G.E, if mvSrc e then sgnA (G.s e) (φ e) else 0 :=
          Finset.sum_congr rfl fun e _ => by cases hm : mvSrc e <;> simp [G', φ', hm]
        have ht : (∑ e : G.E, if G'.tgt (some e) = (none : G'.V) then sgnA (G'.t (some e)) (φ' (some e)) else 0) =
            ∑ e : G.E, if mvTgt e then sgnA (G.t e) (φ e) else 0 :=
          Finset.sum_congr rfl fun e _ => by cases hm : mvTgt e <;> simp [G', φ', hm]
        rw [hs0, ht0, hs, ht, zero_add]
        dsimp only [D]; abel
      refine ⟨φ', fun e => by cases e; exact hD; exact hφnz _, fun v => ?_⟩
      cases v with
      | none => exact hnone
      | some w =>
        by_cases hw : w = v₀
        · subst hw
          have hsum := hbd_sum_v0 φ'
          rw [hnone, add_zero] at hsum
          exact hsum.trans (hφfl w)
        · rw [hbd_other φ' w hw]; exact hφfl w
    · intro f' hf'
      refine ⟨fun e => f' (some e), fun e => hf'.1 (some e), fun v => ?_⟩
      by_cases hv : v = v₀
      · subst hv; rw [← hbd_sum_v0 f', hf'.2 (some v), hf'.2 none, add_zero]
      · rw [← hbd_other f' v hv]; exact hf'.2 (some v)

lemma BGraph.beta_step_not_shrubbery (G : BGraph) (hfa : G.FlowAdmissible) (hconn : G.Connected)
    (hnopos : ∀ e : G.E, G.src e = G.tgt e → G.s e = G.t e)
    (hcubic : ∀ v : G.V, G.deg v = 3) (hnotS : ¬ G.Shrubbery) :
    (∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f) ∨
    (∃ G' : BGraph, G'.beta < G.beta ∧ G'.FlowAdmissible ∧
      ∀ f' : G'.E → ZMod 2 × ZMod 3, G'.IsNZF f' → ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f) := by
  classical
  have hex : ∃ (X : Finset G.V) (σ : G.V → Bool), 2 ≤ X.card ∧
      (G.subgraph X (G.posChords X σ)
        (fun _ he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)).Connected ∧
      3 * X.card < 2 * (G.posChords X σ).card + 4 := by
    by_contra hno
    push Not at hno
    exact hnotS ⟨hnopos, fun v => (hcubic v).le, hno⟩
  obtain ⟨X, σ, hX2, hHconn, hlt⟩ := hex
  let Gs := G.switch σ
  have hfa_s : Gs.FlowAdmissible := by
    obtain ⟨φ, hφ⟩ := hfa
    exact ⟨φ, (G.isNZF_switch σ φ).mpr hφ⟩
  obtain ⟨φ, hφnz, hφfl⟩ := hfa_s
  let Ein : Finset Gs.E := G.posChords X σ
  have hEin_mem : ∀ e : Gs.E, e ∈ Ein ↔ Gs.src e ∈ X ∧ Gs.tgt e ∈ X ∧ Gs.s e ≠ Gs.t e := by
    intro e; simp [Ein, BGraph.posChords, Gs]
  let K : Finset Gs.E := Finset.univ \ Ein
  have hK_mem : ∀ e : Gs.E, e ∈ K ↔ e ∉ Ein := by intro e; simp [K]
  -- Handshaking on X: 3 * |X| = 2 * |Ein| + d
  let d : ℕ := ∑ e ∈ K, ((if Gs.src e ∈ X then 1 else 0) + (if Gs.tgt e ∈ X then 1 else 0))
  have hhand : 3 * X.card = 2 * Ein.card + d := by
    have h1 : ∑ v ∈ X, Gs.deg v = 3 * X.card := by
      have : ∀ v ∈ X, Gs.deg v = 3 := fun v _ => hcubic v
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← h1, Gs.sum_deg_finset X]
    have hpart : Finset.univ = Ein ∪ K := by ext e; simp [K]
    have hdisj : Disjoint Ein K := disjoint_sdiff_self_right
    rw [hpart, Finset.sum_union hdisj]
    have hEin_sum : ∑ e ∈ Ein, ((if Gs.src e ∈ X then 1 else 0) + (if Gs.tgt e ∈ X then 1 else 0)) = 2 * Ein.card := by
      have : ∀ e ∈ Ein, (if Gs.src e ∈ X then 1 else 0) + (if Gs.tgt e ∈ X then 1 else 0) = 2 := by
        intro e he
        have hm := (hEin_mem e).mp he
        simp [hm.1, hm.2.1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hEin_sum]
  have hd_le3 : d ≤ 3 := by dsimp only [Ein] at hhand; omega
  have hsum_X : ∀ {A : Type} [AddCommGroup A] (f : Gs.E → A),
      ∑ v ∈ X, Gs.boundary f v =
      ∑ e ∈ K, ((if Gs.src e ∈ X then sgnA (Gs.s e) (f e) else 0) +
                (if Gs.tgt e ∈ X then sgnA (Gs.t e) (f e) else 0)) := by
    intro A _ f
    rw [Gs.sum_boundary_finset f X]
    have hpart : Finset.univ = Ein ∪ K := by ext e; simp [K]
    rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
    have h0 : ∑ e ∈ Ein, ((if Gs.src e ∈ X then sgnA (Gs.s e) (f e) else 0) +
        (if Gs.tgt e ∈ X then sgnA (Gs.t e) (f e) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hm := (hEin_mem e).mp he
      simp [hm.1, hm.2.1, sgnA_ne_add hm.2.2]
    rw [h0, zero_add]
  by_cases hd0 : d = 0
  · -- d = 0: X = univ, Gs is AllPos & TwoEdgeConnected -> DeVos-Nurse!
    left
    have hno_K : ∀ e ∈ K, Gs.src e ∉ X ∧ Gs.tgt e ∉ X := by
      intro e he
      have h0 : (if Gs.src e ∈ X then 1 else 0) + (if Gs.tgt e ∈ X then 1 else 0) = 0 := by
        have hle := Finset.single_le_sum (f := fun e => (if Gs.src e ∈ X then 1 else 0) + (if Gs.tgt e ∈ X then 1 else 0))
          (fun _ _ => Nat.zero_le _) he
        omega
      by_cases hs : Gs.src e ∈ X <;> by_cases ht : Gs.tgt e ∈ X <;> simp_all
    have hXuniv : X = Finset.univ := by
      by_contra hnu
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := (G.connected_iff_cutEdges_nonempty.mp hconn) X hXne hnu
      have hdiff := (Finset.mem_filter.mp he).2
      by_cases hEin : e ∈ Ein
      · have hm := (hEin_mem e).mp hEin
        have h1 : G.src e ∈ X := hm.1; have h2 : G.tgt e ∈ X := hm.2.1; exact hdiff (by simp [h1, h2])
      · have hK : e ∈ K := (hK_mem e).mpr hEin
        have hn := hno_K e hK
        have h1 : G.src e ∉ X := hn.1; have h2 : G.tgt e ∉ X := hn.2; exact hdiff (by simp [h1, h2])
    have hallpos : Gs.AllPos := by
      intro e
      by_cases hEin : e ∈ Ein
      · exact ((hEin_mem e).mp hEin).2.2
      · exfalso
        have hn := hno_K e ((hK_mem e).mpr hEin)
        exact hn.1 (hXuniv ▸ Finset.mem_univ _)
    have h2s : Gs.TwoEdgeConnected :=
      Gs.allPos_flowAdmissible_connected_twoEdgeConnected hallpos ⟨φ, hφnz, hφfl⟩ hconn
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, _⟩ := hXne
    obtain ⟨fs, hfs, _⟩ := BGraph.ordinary_has_Z2xZ3_NZF (Fintype.card Gs.V) Gs le_rfl hallpos h2s u
    exact ⟨fs, (G.isNZF_switch σ fs).mp hfs⟩
  · -- d >= 1
    let H_X := {e : {e : Gs.E // e ∈ K} // Gs.src e.1 ∈ X} ⊕ {e : {e : Gs.E // e ∈ K} // Gs.tgt e.1 ∈ X}
    have hHX_card : Fintype.card H_X = d := by
      rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype,
        Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      dsimp only [d]
      rw [← Finset.sum_attach K]
      rfl
    by_cases hd1 : d = 1
    · exfalso
      have hc1 : Fintype.card H_X = 1 := hHX_card.trans hd1
      obtain ⟨h₀, hh₀⟩ := Fintype.card_eq_one_iff.mp hc1
      have h0 : ∑ v ∈ X, Gs.boundary φ v = 0 := Finset.sum_eq_zero fun v _ => hφfl v
      rw [hsum_X φ] at h0
      have hsum_HX : (∑ e ∈ K, ((if Gs.src e ∈ X then sgnA (Gs.s e) (φ e) else 0) +
          (if Gs.tgt e ∈ X then sgnA (Gs.t e) (φ e) else 0))) =
          ∑ h : H_X, Sum.elim (fun e => sgnA (Gs.s e.1.1) (φ e.1.1)) (fun e => sgnA (Gs.t e.1.1) (φ e.1.1)) h := by
        rw [Fintype.sum_sum_type, Finset.sum_add_distrib, ← Finset.sum_attach K, ← Finset.sum_attach K]
        congr 1
        · rw [← Finset.sum_filter]
          symm
          refine Finset.sum_nbij (fun e => e.1)
            (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        · rw [← Finset.sum_filter]
          symm
          refine Finset.sum_nbij (fun e => e.1)
            (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
      rw [hsum_HX] at h0
      have huniv : (Finset.univ : Finset H_X) = {h₀} := by ext h; simp [hh₀ h]
      rw [huniv, Finset.sum_singleton] at h0
      cases h₀ with
      | inl e => exact hφnz e.1.1 ((sgnA_eq_zero _ _).mp h0)
      | inr e => exact hφnz e.1.1 ((sgnA_eq_zero _ _).mp h0)
    · -- d = 2 or d = 3: contract X to G₁, lift on ordinary G₂ via DeVos-Nurse + Seymour extension!
      right
      have hd23 : d = 2 ∨ d = 3 := by omega
      have hdropK : ∀ e : Gs.E, e ∉ K → Gs.src e ∈ X ∧ Gs.tgt e ∈ X := fun e he => by
        have hEin : e ∈ Ein := by by_contra hn; exact he ((hK_mem e).mpr hn)
        exact ⟨((hEin_mem e).mp hEin).1, ((hEin_mem e).mp hEin).2.1⟩
      let G₁ := Gs.contractOn X K
      have hG₁_deg_none : G₁.deg none = d := by
        unfold BGraph.deg
        rw [← Finset.sum_add_distrib]
        dsimp only [d]
        rw [← Finset.sum_attach K]
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        · by_cases hs : Gs.src e.1 ∈ X <;> simp [G₁, hs]
        · by_cases ht : Gs.tgt e.1 ∈ X <;> simp [G₁, ht]
      have hG₁_deg_some : ∀ v : {v : Gs.V // v ∉ X}, G₁.deg (some v) = 3 := by
        intro v
        have heq : G₁.deg (some v) = Gs.deg v.1 := by
          unfold BGraph.deg
          congr 1
          · trans (∑ e ∈ K, if Gs.src e = v.1 then 1 else 0)
            · rw [← Finset.sum_attach K]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hs : Gs.src e.1 ∈ X
              · have hne : Gs.src e.1 ≠ v.1 := fun h => v.2 (h ▸ hs)
                simp [G₁, hs, hne]
              · simp [G₁, hs, Subtype.ext_iff]
            · rw [← Finset.sum_subset (Finset.subset_univ K)]
              intro e _ heK
              have hne : Gs.src e ≠ v.1 := fun h => v.2 (h ▸ (hdropK e heK).1)
              simp [hne]
          · trans (∑ e ∈ K, if Gs.tgt e = v.1 then 1 else 0)
            · rw [← Finset.sum_attach K]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases ht : Gs.tgt e.1 ∈ X
              · have hne : Gs.tgt e.1 ≠ v.1 := fun h => v.2 (h ▸ ht)
                simp [G₁, ht, hne]
              · simp [G₁, ht, Subtype.ext_iff]
            · rw [← Finset.sum_subset (Finset.subset_univ K)]
              intro e _ heK
              have hne : Gs.tgt e ≠ v.1 := fun h => v.2 (h ▸ (hdropK e heK).2)
              simp [hne]
        exact heq.trans (hcubic v.1)
      have hG₁_beta : G₁.beta < G.beta := by
        unfold BGraph.beta
        have hGbeta : ∑ v : G.V, Int.natAbs (2 * (G.deg v : ℤ) - 5) = Fintype.card G.V := by
          have : ∀ v : G.V, Int.natAbs (2 * (G.deg v : ℤ) - 5) = 1 := fun v => by rw [hcubic v]; decide
          simp [this]
        have hG1beta : ∑ v : G₁.V, Int.natAbs (2 * (G₁.deg v : ℤ) - 5) = Fintype.card G₁.V := by
          have : ∀ v : G₁.V, Int.natAbs (2 * (G₁.deg v : ℤ) - 5) = 1 := fun v => by
            cases v with
            | none => rw [hG₁_deg_none]; rcases hd23 with h | h <;> rw [h] <;> decide
            | some w => rw [hG₁_deg_some w]; decide
          simp [this]
        rw [hGbeta, hG1beta, Gs.contractOn_card_V X K]
        change (Fintype.card G.V - X.card) + 1 < Fintype.card G.V
        have hle := Finset.card_le_univ X
        omega
      have hG₁_fa : G₁.FlowAdmissible := by
        refine ⟨fun e => φ e.1, fun e => hφnz e.1, fun v => ?_⟩
        cases v with
        | none =>
          rw [Gs.contractOn_boundary_none X K]
          have h0 : ∑ v ∈ X, Gs.boundary φ v = 0 := Finset.sum_eq_zero fun v _ => hφfl v
          rw [hsum_X φ, ← Finset.sum_attach K] at h0
          exact h0
        | some w =>
          rw [Gs.contractOn_boundary_some X K hdropK φ w.1 w.2]
          exact hφfl w.1
      refine ⟨G₁, hG₁_beta, hG₁_fa, fun f₁ hf₁ => ?_⟩
      -- Construct ordinary graph G₂ on Option {v // v ∈ X}
      let G₂ : BGraph :=
        { V := Option {v : Gs.V // v ∈ X}
          E := {e : Gs.E // e ∈ Ein} ⊕ H_X
          src := Sum.elim
            (fun e => some ⟨Gs.src e.1, ((hEin_mem e.1).mp e.2).1⟩)
            (Sum.elim (fun h => some ⟨Gs.src h.1.1, h.2⟩) (fun h => some ⟨Gs.tgt h.1.1, h.2⟩))
          tgt := Sum.elim
            (fun e => some ⟨Gs.tgt e.1, ((hEin_mem e.1).mp e.2).2.1⟩)
            (fun _ => none)
          s := Sum.elim
            (fun e => Gs.s e.1)
            (Sum.elim (fun h => Gs.s h.1.1) (fun h => Gs.t h.1.1))
          t := Sum.elim
            (fun e => Gs.t e.1)
            (Sum.elim (fun h => !Gs.s h.1.1) (fun h => !Gs.t h.1.1)) }
      have hG₂_pos : G₂.AllPos := by
        intro e
        rcases e with e | (h | h)
        · exact ((hEin_mem e.1).mp e.2).2.2
        · cases hs : Gs.s h.1.1 <;> simp [G₂, hs]
        · cases ht : Gs.t h.1.1 <;> simp [G₂, ht]
      have hG₂_bd_some : ∀ {A : Type} [AddCommGroup A] (fG : Gs.E → A) (f₂ : G₂.E → A),
          (∀ e : {e : Gs.E // e ∈ Ein}, f₂ (Sum.inl e) = fG e.1) →
          (∀ h : {e : G₁.E // Gs.src e.1 ∈ X}, f₂ (Sum.inr (Sum.inl h)) = fG h.1.1) →
          (∀ h : {e : G₁.E // Gs.tgt e.1 ∈ X}, f₂ (Sum.inr (Sum.inr h)) = fG h.1.1) →
          ∀ v : {v : Gs.V // v ∈ X}, G₂.boundary f₂ (some v) = Gs.boundary fG v.1 := by
        intro A _ fG f₂ h1 h2 h3 v
        unfold BGraph.boundary
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have htgt_inr : (∑ x : {e : G₁.E // Gs.src e.1 ∈ X},
              if G₂.tgt (Sum.inr (Sum.inl x)) = some v then sgnA (G₂.t (Sum.inr (Sum.inl x))) (f₂ (Sum.inr (Sum.inl x))) else 0) +
            (∑ x : {e : G₁.E // Gs.tgt e.1 ∈ X},
              if G₂.tgt (Sum.inr (Sum.inr x)) = some v then sgnA (G₂.t (Sum.inr (Sum.inr x))) (f₂ (Sum.inr (Sum.inr x))) else 0) = 0 := by
          simp [G₂]
        rw [htgt_inr, add_zero]
        have hpart : Finset.univ = Ein ∪ K := by ext e; simp [K]
        have hsrc_split : (∑ e : Gs.E, if Gs.src e = v.1 then sgnA (Gs.s e) (fG e) else 0) =
            (∑ e : {e : Gs.E // e ∈ Ein}, if G₂.src (Sum.inl e) = some v then sgnA (G₂.s (Sum.inl e)) (f₂ (Sum.inl e)) else 0) +
            (∑ h : {e : G₁.E // Gs.src e.1 ∈ X}, if G₂.src (Sum.inr (Sum.inl h)) = some v then sgnA (G₂.s (Sum.inr (Sum.inl h))) (f₂ (Sum.inr (Sum.inl h))) else 0) := by
          rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
          congr 1
          · rw [← Finset.sum_attach Ein]
            refine Finset.sum_congr rfl fun e _ => by simp [G₂, h1 e, Subtype.ext_iff]
          · rw [← Finset.sum_attach K]
            trans (∑ e ∈ Finset.univ.filter (fun e : G₁.E => Gs.src e.1 ∈ X),
                if Gs.src e.1 = v.1 then sgnA (Gs.s e.1) (fG e.1) else 0)
            · change (∑ e : G₁.E, if Gs.src e.1 = v.1 then sgnA (Gs.s e.1) (fG e.1) else 0) = _
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro e _ he
              have hns : Gs.src e.1 ∉ X := by simpa using he
              have hne : Gs.src e.1 ≠ v.1 := fun h => hns (h ▸ v.2)
              simp [hne]
            · symm
              refine Finset.sum_nbij (fun h : {e : G₁.E // Gs.src e.1 ∈ X} => h.1)
                (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
                (fun _ _ _ _ heq => Subtype.ext heq)
                (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
                (fun h _ => by simp [G₂, h2 h, Subtype.ext_iff])
        have htgt_split : (∑ e : Gs.E, if Gs.tgt e = v.1 then sgnA (Gs.t e) (fG e) else 0) =
            (∑ e : {e : Gs.E // e ∈ Ein}, if G₂.tgt (Sum.inl e) = some v then sgnA (G₂.t (Sum.inl e)) (f₂ (Sum.inl e)) else 0) +
            (∑ h : {e : G₁.E // Gs.tgt e.1 ∈ X}, if G₂.src (Sum.inr (Sum.inr h)) = some v then sgnA (G₂.s (Sum.inr (Sum.inr h))) (f₂ (Sum.inr (Sum.inr h))) else 0) := by
          rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
          congr 1
          · rw [← Finset.sum_attach Ein]
            refine Finset.sum_congr rfl fun e _ => by simp [G₂, h1 e, Subtype.ext_iff]
          · rw [← Finset.sum_attach K]
            trans (∑ e ∈ Finset.univ.filter (fun e : G₁.E => Gs.tgt e.1 ∈ X),
                if Gs.tgt e.1 = v.1 then sgnA (Gs.t e.1) (fG e.1) else 0)
            · change (∑ e : G₁.E, if Gs.tgt e.1 = v.1 then sgnA (Gs.t e.1) (fG e.1) else 0) = _
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro e _ he
              have hnt : Gs.tgt e.1 ∉ X := by simpa using he
              have hne : Gs.tgt e.1 ≠ v.1 := fun h => hnt (h ▸ v.2)
              simp [hne]
            · symm
              refine Finset.sum_nbij (fun h : {e : G₁.E // Gs.tgt e.1 ∈ X} => h.1)
                (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
                (fun _ _ _ _ heq => Subtype.ext heq)
                (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
                (fun h _ => by simp [G₂, h3 h, Subtype.ext_iff])
        rw [hsrc_split, htgt_split]
        abel
      have hG₂_bd_none : ∀ {A : Type} [AddCommGroup A] (g : G₁.E → A) (f₂ : G₂.E → A),
          (∀ h : {e : G₁.E // Gs.src e.1 ∈ X}, f₂ (Sum.inr (Sum.inl h)) = g h.1) →
          (∀ h : {e : G₁.E // Gs.tgt e.1 ∈ X}, f₂ (Sum.inr (Sum.inr h)) = g h.1) →
          G₂.boundary f₂ none = -G₁.boundary g none := by
        intro A _ g f₂ h2 h3
        rw [Gs.contractOn_boundary_none X K g]
        unfold BGraph.boundary
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hsrc0 : (∑ e : {e : Gs.E // e ∈ Ein}, if G₂.src (Sum.inl e) = none then sgnA (G₂.s (Sum.inl e)) (f₂ (Sum.inl e)) else 0) +
            ((∑ h : {e : G₁.E // Gs.src e.1 ∈ X}, if G₂.src (Sum.inr (Sum.inl h)) = none then sgnA (G₂.s (Sum.inr (Sum.inl h))) (f₂ (Sum.inr (Sum.inl h))) else 0) +
             (∑ h : {e : G₁.E // Gs.tgt e.1 ∈ X}, if G₂.src (Sum.inr (Sum.inr h)) = none then sgnA (G₂.s (Sum.inr (Sum.inr h))) (f₂ (Sum.inr (Sum.inr h))) else 0)) = 0 := by
          simp [G₂]
        have htgt_inl0 : (∑ e : {e : Gs.E // e ∈ Ein}, if G₂.tgt (Sum.inl e) = none then sgnA (G₂.t (Sum.inl e)) (f₂ (Sum.inl e)) else 0) = 0 := by
          simp [G₂]
        rw [hsrc0, zero_add, htgt_inl0, zero_add, Finset.sum_add_distrib, neg_add]
        congr 1
        · trans -(∑ e ∈ Finset.univ.filter (fun e : G₁.E => Gs.src e.1 ∈ X), sgnA (Gs.s e.1) (g e))
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_nbij (fun h : {e : G₁.E // Gs.src e.1 ∈ X} => h.1)
              (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
              (fun _ _ _ _ heq => Subtype.ext heq)
              (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
              (fun h _ => by simp [G₂, h2 h, sgnA_not])
          · congr 1
            rw [Finset.sum_filter]
        · trans -(∑ e ∈ Finset.univ.filter (fun e : G₁.E => Gs.tgt e.1 ∈ X), sgnA (Gs.t e.1) (g e))
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_nbij (fun h : {e : G₁.E // Gs.tgt e.1 ∈ X} => h.1)
              (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
              (fun _ _ _ _ heq => Subtype.ext heq)
              (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
              (fun h _ => by simp [G₂, h3 h, sgnA_not])
          · congr 1
            rw [Finset.sum_filter]
      have hG₂_conn : G₂.Connected := by
        have hX_reach : ∀ a b : {v : Gs.V // v ∈ X}, G₂.Reach (some a) (some b) := by
          intro a b
          have hr := hHconn a b
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hadj ih' =>
            refine Relation.ReflTransGen.tail ih' ?_
            rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · refine ⟨Sum.inl e, Or.inl ⟨?_, ?_⟩⟩
              · exact congrArg some h1
              · exact congrArg some h2
            · refine ⟨Sum.inl e, Or.inr ⟨?_, ?_⟩⟩
              · exact congrArg some h1
              · exact congrArg some h2
        have hHX_ne : Nonempty H_X := Fintype.card_pos_iff.mp (by omega)
        let h₀ : H_X := Classical.arbitrary H_X
        let x₀ : {v : Gs.V // v ∈ X} :=
          Sum.elim (fun h => ⟨Gs.src h.1.1, h.2⟩) (fun h => ⟨Gs.tgt h.1.1, h.2⟩) h₀
        have hadj_none : G₂.Adj (some x₀) none := by
          refine ⟨Sum.inr h₀, Or.inl ⟨?_, rfl⟩⟩
          rcases hh : h₀ with h | h <;> simp [x₀, G₂, hh]
        have hto_none : ∀ z : G₂.V, G₂.Reach z none := by
          intro z
          cases z with
          | none => exact Relation.ReflTransGen.refl
          | some v => exact Relation.ReflTransGen.tail (hX_reach v x₀) hadj_none
        intro u v
        exact Relation.ReflTransGen.trans (hto_none u) (G₂.reach_symm (hto_none v))
      have hG₂_fa : G₂.FlowAdmissible := by
        let φ₂ : G₂.E → ℤ := Sum.elim (fun e => φ e.1) (Sum.elim (fun h => φ h.1.1) (fun h => φ h.1.1))
        refine ⟨φ₂, fun e => by rcases e with e | (h | h) <;> exact hφnz _, fun v => ?_⟩
        cases v with
        | none =>
          rw [hG₂_bd_none (fun e => φ e.1) φ₂ (fun _ => rfl) (fun _ => rfl)]
          have h0 : G₁.boundary (fun e => φ e.1) none = 0 := by
            rw [Gs.contractOn_boundary_none X K]
            have hsum0 : ∑ v ∈ X, Gs.boundary φ v = 0 := Finset.sum_eq_zero fun v _ => hφfl v
            rw [hsum_X φ, ← Finset.sum_attach K] at hsum0
            exact hsum0
          rw [h0, neg_zero]
        | some w =>
          rw [hG₂_bd_some φ φ₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) w]
          exact hφfl w.1
      have hG₂_2 : G₂.TwoEdgeConnected :=
        G₂.allPos_flowAdmissible_connected_twoEdgeConnected hG₂_pos hG₂_fa hG₂_conn
      obtain ⟨f₂₀, hf₂₀, _⟩ := BGraph.ordinary_has_Z2xZ3_NZF (Fintype.card G₂.V) G₂ le_rfl hG₂_pos hG₂_2 none
      let T : Finset G₂.E := Finset.univ.filter (fun e => G₂.src e = none ∨ G₂.tgt e = none)
      have hT_mem : ∀ e : G₂.E, e ∈ T ↔ ∃ h : H_X, e = Sum.inr h := by
        intro e
        cases e with
        | inl e => simp [T, G₂]
        | inr h => simp [T, G₂]
      have hT_card : T.card ≤ 3 := by
        have hbij : T.card = Fintype.card H_X := by
          symm
          refine Finset.card_bij (fun h _ => Sum.inr h)
            (fun h _ => (hT_mem (Sum.inr h)).mpr ⟨h, rfl⟩)
            (fun _ _ _ _ heq => Sum.inr.inj heq)
            (fun e he => by obtain ⟨h, rfl⟩ := (hT_mem e).mp he; exact ⟨h, Finset.mem_univ _, rfl⟩)
        omega
      let γ : {e : G₂.E // e ∈ T} → ZMod 2 × ZMod 3 := fun e =>
        Sum.elim (fun _ => (0, 1)) (Sum.elim (fun x => f₁ x.1) (fun x => f₁ x.1)) e.1
      have hγnz : ∀ e : {e : G₂.E // e ∈ T}, γ e ≠ 0 := by
        intro e
        rcases he : e.1 with x | (x | x)
        · exfalso; obtain ⟨h, hh⟩ := (hT_mem e.1).mp e.2; rw [he] at hh; cases hh
        · simp only [γ, he, Sum.elim_inr, Sum.elim_inl]; exact hf₁.1 x.1
        · simp only [γ, he, Sum.elim_inr]; exact hf₁.1 x.1
      have hγbd : G₂.cutSum T γ {none} = 0 := by
        let f_tmp : G₂.E → ZMod 2 × ZMod 3 :=
          Sum.elim (fun _ => 0) (Sum.elim (fun x => f₁ x.1) (fun x => f₁ x.1))
        have hcut_eq_bd : G₂.cutSum T γ {none} = G₂.boundary f_tmp none := by
          unfold BGraph.cutSum BGraph.boundary
          rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ T)]
          · rw [← Finset.sum_attach T]
            refine Finset.sum_congr rfl fun e _ => ?_
            rcases he : e.1 with x | (x | x)
            · exfalso; obtain ⟨h, hh⟩ := (hT_mem e.1).mp e.2; rw [he] at hh; cases hh
            · simp only [γ, f_tmp, he, Sum.elim_inr, Sum.elim_inl, Finset.mem_singleton]
            · simp only [γ, f_tmp, he, Sum.elim_inr, Finset.mem_singleton]
          · intro e _ heT
            have hnot : ¬ (G₂.src e = none ∨ G₂.tgt e = none) := by simpa [T] using heT
            push Not at hnot
            simp [hnot.1, hnot.2]
        rw [hcut_eq_bd, hG₂_bd_none f₁ f_tmp (fun _ => rfl) (fun _ => rfl), hf₁.2 none, neg_zero]
      have hnoloop : ∀ e : G₂.E, ¬ (G₂.src e = none ∧ G₂.tgt e = none) := by
        intro e ⟨hs, _⟩
        rcases e with x | (x | x) <;> simp [G₂] at hs
      obtain ⟨f₂, hf₂nzf, hf₂T⟩ := G₂.ordinary_extend_deg_le_three hG₂_pos ⟨f₂₀, hf₂₀⟩
        none hnoloop T rfl hT_card γ hγnz hγbd
      let fs : Gs.E → ZMod 2 × ZMod 3 := fun e =>
        if h : e ∈ Ein then f₂ (Sum.inl ⟨e, h⟩) else f₁ ⟨e, (hK_mem e).mpr h⟩
      have hfs_nzf : Gs.IsNZF fs := by
        refine ⟨fun e => ?_, fun v => ?_⟩
        · dsimp only [fs]; split_ifs; exact hf₂nzf.1 _; exact hf₁.1 _
        · by_cases hv : v ∈ X
          · have h1 : ∀ e : {e : Gs.E // e ∈ Ein}, f₂ (Sum.inl e) = fs e.1 := fun e => by simp [fs, e.2]
            have h2 : ∀ h : {e : G₁.E // Gs.src e.1 ∈ X}, f₂ (Sum.inr (Sum.inl h)) = fs h.1.1 := by
              intro h
              have hmem : Sum.inr (Sum.inl h) ∈ T := (hT_mem _).mpr ⟨Sum.inl h, rfl⟩
              have heq := hf₂T ⟨Sum.inr (Sum.inl h), hmem⟩
              have hnEin : h.1.1 ∉ Ein := (hK_mem h.1.1).mp h.1.2
              simpa [γ, fs, hnEin] using heq
            have h3 : ∀ h : {e : G₁.E // Gs.tgt e.1 ∈ X}, f₂ (Sum.inr (Sum.inr h)) = fs h.1.1 := by
              intro h
              have hmem : Sum.inr (Sum.inr h) ∈ T := (hT_mem _).mpr ⟨Sum.inr h, rfl⟩
              have heq := hf₂T ⟨Sum.inr (Sum.inr h), hmem⟩
              have hnEin : h.1.1 ∉ Ein := (hK_mem h.1.1).mp h.1.2
              simpa [γ, fs, hnEin] using heq
            rw [← hG₂_bd_some fs f₂ h1 h2 h3 ⟨v, hv⟩]
            exact hf₂nzf.2 (some ⟨v, hv⟩)
          · rw [← Gs.contractOn_boundary_some X K hdropK fs v hv]
            have hfun : (fun e : G₁.E => fs e.1) = f₁ := by
              funext e; have hnEin : e.1 ∉ Ein := (hK_mem e.1).mp e.2
              simp [fs, hnEin]
            rw [hfun]; exact hf₁.2 (some ⟨v, hv⟩)
      exact ⟨fs, (G.isNZF_switch σ fs).mp hfs_nzf⟩

/-! #### Main Theorem: Every flow-admissible bidirected graph has a Z2 x Z3 NZF -/

lemma BGraph.flow_admissible_has_Z2xZ3_NZF :
    ∀ n : ℕ, ∀ (G : BGraph), G.beta ≤ n → G.FlowAdmissible →
      ∃ f : G.E → ZMod 2 × ZMod 3, G.IsNZF f := by
  classical
  intro n
  induction n with
  | zero =>
    intro G hbeta _
    have hV0 : IsEmpty G.V := ⟨fun v => by
      have h1 : 1 ≤ Int.natAbs (2 * (G.deg v : ℤ) - 5) := natAbs_two_mul_sub_five_pos (G.deg v)
      have hle : Int.natAbs (2 * (G.deg v : ℤ) - 5) ≤ G.beta :=
        Finset.single_le_sum (f := fun v => Int.natAbs (2 * (G.deg v : ℤ) - 5))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega⟩
    exact ⟨fun e => (hV0.false (G.src e)).elim, fun e => (hV0.false (G.src e)).elim, fun v => (hV0.false v).elim⟩
  | succ k ih =>
    intro G hbeta hfa
    by_cases hV0 : Fintype.card G.V = 0
    · have : IsEmpty G.V := Fintype.card_eq_zero_iff.mp hV0
      exact ⟨fun e => (IsEmpty.false (G.src e)).elim, fun e => (IsEmpty.false (G.src e)).elim, fun v => (IsEmpty.false v).elim⟩
    · -- Case 1: Disconnected
      by_cases hconn : G.Connected
      · -- Case 2: vertex of degree 0
        by_cases hdeg0 : ∃ v₀ : G.V, G.deg v₀ = 0
        · obtain ⟨v₀, hv₀⟩ := hdeg0
          have hno_inc : ∀ e : G.E, G.src e ≠ v₀ ∧ G.tgt e ≠ v₀ := by
            intro e
            constructor
            · intro hs
              have h1 : 1 ≤ G.deg v₀ := by
                unfold BGraph.deg
                rw [← Finset.sum_add_distrib]
                exact (by simp [hs] : 1 ≤ (if G.src e = v₀ then 1 else 0) + (if G.tgt e = v₀ then 1 else 0)).trans
                  (Finset.single_le_sum (f := fun x : G.E => (if G.src x = v₀ then 1 else 0) + (if G.tgt x = v₀ then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
              omega
            · intro ht
              have h1 : 1 ≤ G.deg v₀ := by
                unfold BGraph.deg
                rw [← Finset.sum_add_distrib]
                exact (by simp [ht] : 1 ≤ (if G.src e = v₀ then 1 else 0) + (if G.tgt e = v₀ then 1 else 0)).trans
                  (Finset.single_le_sum (f := fun x : G.E => (if G.src x = v₀ then 1 else 0) + (if G.tgt x = v₀ then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
              omega
          let G' := G.subgraph (Finset.univ.erase v₀) Finset.univ
            (fun e _ => ⟨Finset.mem_erase.mpr ⟨(hno_inc e).1, Finset.mem_univ _⟩,
                         Finset.mem_erase.mpr ⟨(hno_inc e).2, Finset.mem_univ _⟩⟩)
          have hdeg' : ∀ v : G'.V, G'.deg v = G.deg v.1 := fun v => by
            unfold BGraph.deg; congr 1
            · refine Finset.sum_nbij (fun e : G'.E => e.1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext h) (fun e _ => ⟨⟨e, Finset.mem_univ e⟩, Finset.mem_univ _, rfl⟩)
                (fun e _ => by simp [G', Subtype.ext_iff])
            · refine Finset.sum_nbij (fun e : G'.E => e.1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext h) (fun e _ => ⟨⟨e, Finset.mem_univ e⟩, Finset.mem_univ _, rfl⟩)
                (fun e _ => by simp [G', Subtype.ext_iff])
          have hbd' : ∀ {A : Type} [AddCommGroup A] (f : G.E → A) (v : G'.V),
              G'.boundary (fun e => f e.1) v = G.boundary f v.1 := fun f v => by
            unfold BGraph.boundary; congr 1
            · refine Finset.sum_nbij (fun e : G'.E => e.1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext h) (fun e _ => ⟨⟨e, Finset.mem_univ e⟩, Finset.mem_univ _, rfl⟩)
                (fun e _ => by simp [G', Subtype.ext_iff])
            · refine Finset.sum_nbij (fun e : G'.E => e.1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext h) (fun e _ => ⟨⟨e, Finset.mem_univ e⟩, Finset.mem_univ _, rfl⟩)
                (fun e _ => by simp [G', Subtype.ext_iff])
          have hbeta' : G'.beta ≤ k := by
            have h1 : G.beta = Int.natAbs (2 * (G.deg v₀ : ℤ) - 5) + G'.beta := by
              unfold BGraph.beta
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
              congr 1
              symm
              refine Finset.sum_nbij (fun v : G'.V => v.1) (fun v _ => v.2)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
                (fun v _ => by rw [hdeg' v])
            have hpos := natAbs_two_mul_sub_five_pos (G.deg v₀)
            omega
          obtain ⟨φ, hφnz, hφfl⟩ := hfa
          obtain ⟨f', hf'⟩ := ih G' hbeta' ⟨fun e => φ e.1, fun e => hφnz e.1, fun v => by rw [hbd']; exact hφfl v.1⟩
          let f : G.E → ZMod 2 × ZMod 3 := fun e => f' ⟨e, Finset.mem_univ e⟩
          refine ⟨f, fun e => hf'.1 ⟨e, Finset.mem_univ e⟩, fun v => ?_⟩
          by_cases hv : v = v₀
          · subst hv; unfold BGraph.boundary
            have hs : ∀ e : G.E, G.src e ≠ v := fun e => (hno_inc e).1
            have ht : ∀ e : G.E, G.tgt e ≠ v := fun e => (hno_inc e).2
            simp [hs, ht]
          · have hmem : v ∈ Finset.univ.erase v₀ := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
            rw [← hbd' f ⟨v, hmem⟩]
            exact hf'.2 ⟨v, hmem⟩
        · -- Case 3: positive loop
          by_cases hploop : ∃ e₀ : G.E, G.src e₀ = G.tgt e₀ ∧ G.s e₀ ≠ G.t e₀
          · obtain ⟨e₀, hloop, hpos⟩ := hploop
            rcases G.beta_step_pos_loop hfa hconn e₀ hloop hpos with hex | ⟨G', hlt, hfa', hlift⟩
            · exact hex
            · obtain ⟨f', hf'⟩ := ih G' (by omega) hfa'
              exact hlift f' hf'
          · push Not at hploop
            -- Case 4: degree 2 vertex
            by_cases hdeg2 : ∃ v₀ : G.V, G.deg v₀ = 2
            · obtain ⟨v₀, hv₀⟩ := hdeg2
              obtain ⟨G', hlt, hfa', hlift⟩ := G.beta_step_deg2 hfa hploop v₀ hv₀
              obtain ⟨f', hf'⟩ := ih G' (by omega) hfa'
              exact hlift f' hf'
            · -- Case 5: degree >= 4 vertex
              by_cases hdeg4 : ∃ v₀ : G.V, 4 ≤ G.deg v₀
              · obtain ⟨v₀, hv₀⟩ := hdeg4
                obtain ⟨G', hlt, hfa', hlift⟩ := G.beta_step_deg_ge4 hfa v₀ hv₀
                obtain ⟨f', hf'⟩ := ih G' (by omega) hfa'
                exact hlift f' hf'
              · -- Case 6: G is cubic, connected, no positive loops!
                push Not at hdeg0 hdeg2 hdeg4
                have hcubic : ∀ v : G.V, G.deg v = 3 := by
                  intro v
                  have h0 := hdeg0 v
                  have h1 := G.beta_step_deg1_absurd hfa v
                  have h2 := hdeg2 v
                  have h4 := hdeg4 v
                  omega
                by_cases hS : G.Shrubbery
                · obtain ⟨f, hf⟩ := BGraph.shrubbery_has_NZW (Fintype.card G.V) G le_rfl hS
                  refine ⟨f, hf.1, fun v => Prod.ext (hf.2.1 v) (hf.2.2.1 v (Or.inr (hcubic v)))⟩
                · rcases G.beta_step_not_shrubbery hfa hconn hploop hcubic hS with hex | ⟨G', hlt, hfa', hlift⟩
                  · exact hex
                  · obtain ⟨f', hf'⟩ := ih G' (by omega) hfa'
                    exact hlift f' hf'
      · -- Disconnected case: split into X and Xᶜ
        rw [G.connected_iff_cutEdges_nonempty] at hconn
        push Not at hconn
        obtain ⟨X, hXne, hXnu, hemp⟩ := hconn
        have hXcne : Xᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hXnu; ext v; simp only [Finset.mem_univ, iff_true]
          by_contra hv
          have : v ∈ Xᶜ := Finset.mem_compl.mpr hv
          rw [h] at this; exact Finset.notMem_empty v this
        let E₁ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ X ∧ G.tgt e ∈ X)
        let E₂ : Finset G.E := Finset.univ.filter (fun e => G.src e ∈ Xᶜ ∧ G.tgt e ∈ Xᶜ)
        let G₁ := G.subgraph X E₁ (fun _ he => (Finset.mem_filter.mp he).2)
        let G₂ := G.subgraph Xᶜ E₂ (fun _ he => (Finset.mem_filter.mp he).2)
        have hpart : ∀ e : G.E, e ∈ E₁ ∨ e ∈ E₂ := by
          intro e
          have hnot : e ∉ G.cutEdges X := by rw [hemp]; exact Finset.notMem_empty e
          have hsame : (G.src e ∈ X) = (G.tgt e ∈ X) := by
            by_contra hd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
          by_cases hs : G.src e ∈ X
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hsame ▸ hs⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr (hsame ▸ hs)⟩)
        have hdeg₁ : ∀ v : G₁.V, G.deg v.1 = G₁.deg v := by
          intro v; unfold BGraph.deg; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.src e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1 (h ▸ v.2)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.tgt e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2 (h ▸ v.2)
              simp [hne]
        have hdeg₂ : ∀ v : G₂.V, G.deg v.1 = G₂.deg v := by
          intro v; have hvX := Finset.mem_compl.mp v.2; unfold BGraph.deg; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]; refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.src e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.1)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]; refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.tgt e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.2)
              simp [hne]
        have hbd₁ : ∀ {A : Type} [AddCommGroup A] (f : G.E → A) (v : G₁.V),
            G.boundary f v.1 = G₁.boundary (fun e => f e.1) v := by
          intro A _ f v; unfold BGraph.boundary; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.src e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1 (h ▸ v.2)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₁)]
            · rw [← Finset.sum_attach E₁]; refine Finset.sum_congr rfl fun e _ => by simp [G₁, Subtype.ext_iff]
            · intro e _ he1
              have h2 := (hpart e).resolve_left he1
              have hne : G.tgt e ≠ v.1 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2 (h ▸ v.2)
              simp [hne]
        have hbd₂ : ∀ {A : Type} [AddCommGroup A] (f : G.E → A) (v : G₂.V),
            G.boundary f v.1 = G₂.boundary (fun e => f e.1) v := by
          intro A _ f v; have hvX := Finset.mem_compl.mp v.2; unfold BGraph.boundary; congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]; refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.src e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.1)
              simp [hne]
          · rw [← Finset.sum_subset (Finset.subset_univ E₂)]
            · rw [← Finset.sum_attach E₂]; refine Finset.sum_congr rfl fun e _ => by simp [G₂, Subtype.ext_iff]
            · intro e _ he2
              have h1 := (hpart e).resolve_right he2
              have hne : G.tgt e ≠ v.1 := fun h => hvX (h ▸ (Finset.mem_filter.mp h1).2.2)
              simp [hne]
        have hbeta_add : G₁.beta + G₂.beta = G.beta := by
          unfold BGraph.beta
          have hsumX : ∑ v : G₁.V, Int.natAbs (2 * (G₁.deg v : ℤ) - 5) =
              ∑ v ∈ X, Int.natAbs (2 * (G.deg v : ℤ) - 5) := by
            rw [← Finset.sum_attach X]
            refine Finset.sum_congr rfl fun v _ => by rw [hdeg₁ v]
          have hsumXc : ∑ v : G₂.V, Int.natAbs (2 * (G₂.deg v : ℤ) - 5) =
              ∑ v ∈ Xᶜ, Int.natAbs (2 * (G.deg v : ℤ) - 5) := by
            rw [← Finset.sum_attach Xᶜ]
            refine Finset.sum_congr rfl fun v _ => by rw [hdeg₂ v]
          rw [hsumX, hsumXc, Finset.sum_add_sum_compl]
        have hbeta1_pos : 1 ≤ G₁.beta := by
          obtain ⟨x, hx⟩ := hXne
          have h1 := natAbs_two_mul_sub_five_pos (G₁.deg ⟨x, hx⟩)
          exact h1.trans (Finset.single_le_sum (f := fun v : G₁.V => Int.natAbs (2 * (G₁.deg v : ℤ) - 5))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨x, hx⟩ : G₁.V)))
        have hbeta2_pos : 1 ≤ G₂.beta := by
          obtain ⟨x, hx⟩ := hXcne
          have h1 := natAbs_two_mul_sub_five_pos (G₂.deg ⟨x, hx⟩)
          exact h1.trans (Finset.single_le_sum (f := fun v : G₂.V => Int.natAbs (2 * (G₂.deg v : ℤ) - 5))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨x, hx⟩ : G₂.V)))
        obtain ⟨φ, hφnz, hφfl⟩ := hfa
        obtain ⟨f₁, hf₁⟩ := ih G₁ (by omega) ⟨fun e => φ e.1, fun e => hφnz e.1, fun v => by rw [← hbd₁]; exact hφfl v.1⟩
        obtain ⟨f₂, hf₂⟩ := ih G₂ (by omega) ⟨fun e => φ e.1, fun e => hφnz e.1, fun v => by rw [← hbd₂]; exact hφfl v.1⟩
        let f : G.E → ZMod 2 × ZMod 3 := fun e =>
          if h1 : e ∈ E₁ then f₁ ⟨e, h1⟩ else f₂ ⟨e, (hpart e).resolve_left h1⟩
        refine ⟨f, fun e => by dsimp only [f]; split_ifs; exact hf₁.1 _; exact hf₂.1 _, fun v => ?_⟩
        by_cases hv : v ∈ X
        · rw [hbd₁ f ⟨v, hv⟩]
          have hfun : (fun e : G₁.E => f e.1) = f₁ := by funext e; simp [f, e.2]
          rw [hfun]; exact hf₁.2 ⟨v, hv⟩
        · have hvc := Finset.mem_compl.mpr hv
          rw [hbd₂ f ⟨v, hvc⟩]
          have hfun : (fun e : G₂.E => f e.1) = f₂ := by
            funext e
            have hn1 : e.1 ∉ E₁ := fun h1 => Finset.mem_compl.mp (Finset.mem_filter.mp e.2).2.1 (Finset.mem_filter.mp h1).2.1
            simp [f, hn1]
          rw [hfun]; exact hf₂.2 ⟨v, hvc⟩

/-! #### CRT conversion from ZMod 2 × ZMod 3 to residues 1..5 mod 6 -/

def crt6 (x : ZMod 2 × ZMod 3) : ℤ :=
  ((3 * x.1.val + 4 * x.2.val) % 6 : ℕ)

lemma crt6_bounds (x : ZMod 2 × ZMod 3) (hx : x ≠ 0) :
    1 ≤ crt6 x ∧ crt6 x ≤ 5 := by
  rcases x with ⟨a, b⟩
  revert a b hx
  decide

lemma crt6_mod2 (b : Bool) (x : ZMod 2 × ZMod 3) :
    ((if b then crt6 x else 6 - crt6 x : ℤ) : ZMod 2) = sgnA b x.1 := by
  rcases x with ⟨a, c⟩
  revert b a c
  decide

lemma crt6_mod3 (b : Bool) (x : ZMod 2 × ZMod 3) :
    ((if b then crt6 x else 6 - crt6 x : ℤ) : ZMod 3) = sgnA b x.2 := by
  rcases x with ⟨a, c⟩
  revert b a c
  decide

end OMA.P_bouchet_H1

theorem OMA.solution : OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R3.H1 := by
  classical
  intro V E _ _ _ src tgt s t _ _ ⟨k, φ, _, hφ⟩
  let G : OMA.P_bouchet_H1.BGraph :=
    { V := V, E := E, src := src, tgt := tgt, s := s, t := t }
  have hfa : G.FlowAdmissible := by
    refine ⟨φ, fun e => (hφ.1 e).1, fun v => ?_⟩
    have hv := hφ.2 v
    rw [← hv]
    unfold OMA.P_bouchet_H1.BGraph.boundary OMA.S_opg_bouchets_6_flow_conjecture.sgn
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hs : src e = v
      · simp only [hs, ↓reduceIte, G]
        cases s e <;> simp [OMA.P_bouchet_H1.sgnA]
      · simp [hs, G]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ht : tgt e = v
      · simp only [ht, ↓reduceIte, G]
        cases t e <;> simp [OMA.P_bouchet_H1.sgnA]
      · simp [ht, G]
  obtain ⟨f, hfnzf⟩ := OMA.P_bouchet_H1.BGraph.flow_admissible_has_Z2xZ3_NZF G.beta G le_rfl hfa
  let r : E → ℤ := fun e => OMA.P_bouchet_H1.crt6 (f e)
  have hr_bd : ∀ e : E, 1 ≤ r e ∧ r e ≤ 5 := fun e => OMA.P_bouchet_H1.crt6_bounds (f e) (hfnzf.1 e)
  let rawSum (v : V) : ℤ :=
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), if s e then r e else 6 - r e) +
    (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), if t e then r e else 6 - r e)
  have hraw_nonneg : ∀ v : V, 0 ≤ rawSum v := fun v =>
    add_nonneg
      (Finset.sum_nonneg fun e _ => by have := hr_bd e; split_ifs <;> omega)
      (Finset.sum_nonneg fun e _ => by have := hr_bd e; split_ifs <;> omega)
  have hraw_dvd6 : ∀ v : V, (6 : ℤ) ∣ rawSum v := by
    intro v
    have hmod2 : (rawSum v : ZMod 2) = 0 := by
      unfold rawSum
      push_cast
      rw [Finset.sum_filter, Finset.sum_filter]
      have heq : (∑ e : E, if src e = v then ((if s e then r e else 6 - r e : ℤ) : ZMod 2) else 0) +
          (∑ e : E, if tgt e = v then ((if t e then r e else 6 - r e : ℤ) : ZMod 2) else 0) =
          (G.boundary f v).1 := by
        rw [G.boundary_fst]
        unfold OMA.P_bouchet_H1.BGraph.boundary
        congr 1
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hs : src e = v
          · simp only [hs, ↓reduceIte, G]; exact OMA.P_bouchet_H1.crt6_mod2 (s e) (f e)
          · simp [hs, G]
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases ht : tgt e = v
          · simp only [ht, ↓reduceIte, G]; exact OMA.P_bouchet_H1.crt6_mod2 (t e) (f e)
          · simp [ht, G]
      have hcast : (∑ e : E, if src e = v then (if s e then (r e : ZMod 2) else (6 : ZMod 2) - (r e : ZMod 2)) else 0) +
          (∑ e : E, if tgt e = v then (if t e then (r e : ZMod 2) else (6 : ZMod 2) - (r e : ZMod 2)) else 0) =
          (G.boundary f v).1 := by
        rw [← heq]
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> split_ifs <;> simp
      rw [hcast, hfnzf.2 v]; rfl
    have hmod3 : (rawSum v : ZMod 3) = 0 := by
      unfold rawSum
      push_cast
      rw [Finset.sum_filter, Finset.sum_filter]
      have heq : (∑ e : E, if src e = v then ((if s e then r e else 6 - r e : ℤ) : ZMod 3) else 0) +
          (∑ e : E, if tgt e = v then ((if t e then r e else 6 - r e : ℤ) : ZMod 3) else 0) =
          (G.boundary f v).2 := by
        rw [G.boundary_snd]
        unfold OMA.P_bouchet_H1.BGraph.boundary
        congr 1
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hs : src e = v
          · simp only [hs, ↓reduceIte, G]; exact OMA.P_bouchet_H1.crt6_mod3 (s e) (f e)
          · simp [hs, G]
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases ht : tgt e = v
          · simp only [ht, ↓reduceIte, G]; exact OMA.P_bouchet_H1.crt6_mod3 (t e) (f e)
          · simp [ht, G]
      have hcast : (∑ e : E, if src e = v then (if s e then (r e : ZMod 3) else (6 : ZMod 3) - (r e : ZMod 3)) else 0) +
          (∑ e : E, if tgt e = v then (if t e then (r e : ZMod 3) else (6 : ZMod 3) - (r e : ZMod 3)) else 0) =
          (G.boundary f v).2 := by
        rw [← heq]
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> split_ifs <;> simp
      rw [hcast, hfnzf.2 v]; rfl
    have hd2 : (2 : ℤ) ∣ rawSum v := (ZMod.intCast_zmod_eq_zero_iff_dvd (rawSum v) 2).mp hmod2
    have hd3 : (3 : ℤ) ∣ rawSum v := (ZMod.intCast_zmod_eq_zero_iff_dvd (rawSum v) 3).mp hmod3
    obtain ⟨q2, hq2⟩ := hd2
    obtain ⟨q3, hq3⟩ := hd3
    refine ⟨q2 - q3, by omega⟩
  refine ⟨r, fun v => (rawSum v / 6).toNat, hr_bd, fun v => ?_⟩
  change rawSum v = 6 * (((rawSum v / 6).toNat : ℕ) : ℤ)
  obtain ⟨q, hq⟩ := hraw_dvd6 v
  have hq0 : 0 ≤ q := by have := hraw_nonneg v; omega
  rw [hq, Int.mul_ediv_cancel_left q (by norm_num : (6 : ℤ) ≠ 0), Int.toNat_of_nonneg hq0]
