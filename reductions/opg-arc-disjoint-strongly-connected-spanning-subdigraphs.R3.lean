import OMAStatements.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs

-- Credit: @Qwert-ly

/-!
# Reduction to oriented bipartite blowups with a matching between blocks

Replace each vertex by two shores of size `N`, indexed cyclically. In layer `i` the
two steps from `L j` are to `R (j + 2i)` and then to `L (j + 1)`. Thus the left
indices run through the whole cycle and the right indices are their translate.
The forward offsets are even and the reverse arcs would have offsets `2i - 1`.
For `N ≥ 2k` the two lists are disjoint modulo `N`, including the offset `-1`.
H1 isolates these elementary facts. Strong connectivity of a successor map on
a finite set says that its arcs form a single Hamiltonian cycle.

H2 asks for a strong two-coloring only on oriented unions of these blocks with
a left-to-right matching and at most one link per ordered pair of blocks.
For an arc from `u` to `v` use port `v` on the left of block `u` and port `u`
on the right of block `v`. Fewer than `k` deletions leave an intact layer in
each block. Project the deletions to block pairs and lift the surviving paths,
using intact layers to change ports. Conversely, collapsing each block in a
monochromatic path leaves a path of the same color on the original vertices.
-/

namespace OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)
open Relation (ReflTransGen)

private def links {V A : Type} (D : V → V → Prop) (L R : V → A) (x y : V × A) : Prop :=
  D x.1 y.1 ∧ x.2 = L y.1 ∧ y.2 = R x.1

private def blowup {V A : Type} {k : ℕ} (jump : Fin k → A → A)
    (M : V × A → V × A → Prop) (x y : V × A) : Prop :=
  (x.1 = y.1 ∧ ∃ i, jump i x.2 = y.2) ∨ M x y

private lemma uniqueLink {V A : Type} {D : V → V → Prop} {L R : V → A}
    {x y z w : V × A} (h : links D L R x y) (g : links D L R z w)
    (hs : x.1 = z.1) (ht : y.1 = w.1) : x = z ∧ y = w :=
  ⟨Prod.ext hs (h.2.1.trans ((congrArg L ht).trans g.2.1.symm)),
   Prod.ext ht (h.2.2.trans ((congrArg R hs).trans g.2.2.symm))⟩

private lemma oriented {V A : Type} {k : ℕ} (jump : Fin k → A → A)
    (D : V → V → Prop) (L R : V → A) (hloop : ∀ u, ¬ D u u) (hLR : ∀ u, L u ≠ R u)
    (hrev : ∀ i j a, jump j (jump i a) ≠ a) :
    ∀ x y, blowup jump (links D L R) x y → ¬ blowup jump (links D L R) y x := by
  intro x y h g
  rcases h with ⟨he, i, hi⟩ | ⟨hd, hl, _⟩
  · rcases g with ⟨_, j, hj⟩ | ⟨hd, _, _⟩
    · exact hrev i j x.2 ((congrArg (jump j) hi).trans hj)
    · rw [he] at hd
      exact hloop y.1 hd
  · rcases g with ⟨he, _⟩ | ⟨_, _, hr⟩
    · rw [he] at hd
      exact hloop x.1 hd
    · exact hLR y.1 (hl.symm.trans hr)

-- If every layer were hit, choosing one deleted arc per layer would give
-- two different layers with the same source and the same successor there.
private lemma intactLayer {V A : Type} {k : ℕ} (jump : Fin k → A → A)
    (hsep : ∀ a, Function.Injective fun i => jump i a)
    (F : Finset ((V × A) × (V × A))) (hF : F.card < k) (u : V) :
    ∃ i, ∀ a, ((u, a), (u, jump i a)) ∉ F := by
  by_contra! h
  choose a ha using h
  let hit : Fin k → ↥F := fun i => ⟨((u, a i), (u, jump i (a i))), ha i⟩
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt hit
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using hF)
  have he : ((u, a i), (u, jump i (a i))) = ((u, a j), (u, jump j (a j))) :=
    congrArg Subtype.val hij
  have hs : a i = a j := congrArg Prod.snd (congrArg Prod.fst he)
  have ht : jump i (a i) = jump j (a j) := congrArg Prod.snd (congrArg Prod.snd he)
  exact hne (hsep (a i) (ht.trans (congrArg (jump j) hs.symm)))

private lemma liftSurviving {V A : Type} [DecidableEq V] {k : ℕ}
    (jump : Fin k → A → A) (D : V → V → Prop) (L R : V → A)
    (hcycle : ∀ i, IsStrong fun a b => jump i a = b)
    (hsep : ∀ a, Function.Injective fun i => jump i a)
    (hD : ∀ G : Finset (V × V), G.card < k → IsStrong fun u v => D u v ∧ (u, v) ∉ G)
    (F : Finset ((V × A) × (V × A))) (hF : F.card < k) :
    IsStrong fun x y => blowup jump (links D L R) x y ∧ (x, y) ∉ F := by
  let E := fun x y => blowup jump (links D L R) x y ∧ (x, y) ∉ F
  have inside (u : V) (a b : A) : ReflTransGen E (u, a) (u, b) := by
    obtain ⟨i, hi⟩ := intactLayer jump hsep F hF u
    refine ReflTransGen.lift (r := fun s t => jump i s = t) (p := E)
      (fun s => (u, s)) ?_ a b (hcycle i a b)
    rintro s t rfl
    exact ⟨Or.inl ⟨rfl, i, rfl⟩, hi s⟩
  -- Projecting all deletions may also delete loops or nonarcs, which is harmless.
  let G := F.image fun e : (V × A) × (V × A) => (e.1.1, e.2.1)
  have hG : G.card < k := lt_of_le_of_lt Finset.card_image_le hF
  rintro ⟨u, a⟩ ⟨v, b⟩
  change ReflTransGen E (u, a) (v, b)
  have path := hD G hG u v
  induction path generalizing b with
  | refl => exact inside u a b
  | @tail v w _ arc ih =>
    have bridge : E (v, L w) (w, R v) := by
      refine ⟨Or.inr ⟨arc.1, rfl, rfl⟩, ?_⟩
      intro h
      exact arc.2 (Finset.mem_image.mpr ⟨((v, L w), (w, R v)), h, rfl⟩)
    exact ((ih (L w)).tail bridge).trans (inside w (R v) b)

private lemma projectColor {V A : Type} {k : ℕ} (jump : Fin k → A → A)
    (D : V → V → Prop) (L R : V → A) (c : V × A → V × A → Fin 2) (i : Fin 2)
    (hc : IsStrong fun x y => blowup jump (links D L R) x y ∧ c x y = i) :
    IsStrong fun u v => D u v ∧ c (u, L v) (v, R u) = i := by
  let E := fun x y => blowup jump (links D L R) x y ∧ c x y = i
  let B := fun u v => D u v ∧ c (u, L v) (v, R u) = i
  have collapse : ∀ x y, E x y → ReflTransGen B x.1 y.1 := by
    rintro x y ⟨h, hcolor⟩
    rcases h with ⟨he, _⟩ | ⟨hd, hl, hr⟩
    · exact (congrArg (ReflTransGen B x.1) he).mp ReflTransGen.refl
    · apply ReflTransGen.single
      refine ⟨hd, ?_⟩
      rw [← hl, ← hr]
      exact hcolor
  intro u v
  exact ReflTransGen.lift' (r := E) (p := B) Prod.fst collapse
    (u, L u) (v, L v) (hc (u, L u) (v, L v))

def H1 : Prop :=
  ∀ (k N : ℕ) [NeZero N], 2 ≤ k → 2 * k ≤ N →
    let jump (i : Fin k) (a : Bool × Fin N) : Bool × Fin N :=
      let d := Fin.ofNat N (2 * i.val)
      if a.1 then (false, a.2 - d + 1) else (true, a.2 + d)
    (∀ i, IsStrong fun a b => jump i a = b) ∧
    (∀ a, Function.Injective fun i => jump i a) ∧
    (∀ i j a, jump j (jump i a) ≠ a)

def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Fintype V] (N : ℕ) [NeZero N],
    max (2 * k) (Fintype.card V) ≤ N →
    let W := V × Bool × Fin N
    let jump (i : Fin k) (a : Bool × Fin N) : Bool × Fin N :=
      let d := Fin.ofNat N (2 * i.val)
      if a.1 then (false, a.2 - d + 1) else (true, a.2 + d)
    ∀ M : W → W → Prop,
      (∀ x y, M x y → x.1 ≠ y.1 ∧ x.2.1 = false ∧ y.2.1 = true) →
      (∀ x y z, M x y → M x z → y = z) →
      (∀ x y z, M x z → M y z → x = y) →
      (∀ x y z w, M x y → M z w → x.1 = z.1 → y.1 = w.1 → x = z ∧ y = w) →
      let E := fun x y : W => (x.1 = y.1 ∧ ∃ i, jump i x.2 = y.2) ∨ M x y
      (∀ x y, E x y → ¬ E y x) →
      (∀ F : Finset (W × W), F.card < k → IsStrong fun x y => E x y ∧ (x, y) ∉ F) →
      ∃ c : W → W → Fin 2, ∀ i : Fin 2, IsStrong fun x y => E x y ∧ c x y = i

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.main := by
  rintro layers ⟨k, hk, core⟩
  refine ⟨k, ?_⟩
  intro V _ _ D hloop hD
  let N := max (2 * k) (Fintype.card V)
  have hn : 2 * k ≤ N := le_max_left _ _
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin N)
    (by rw [Fintype.card_fin]; exact le_max_right _ _)
  let L := fun u => (false, p u)
  let R := fun u => (true, p u)
  let jump (i : Fin k) (a : Bool × Fin N) : Bool × Fin N :=
    let d := Fin.ofNat N (2 * i.val)
    if a.1 then (false, a.2 - d + 1) else (true, a.2 + d)
  obtain ⟨hcycle, hsep, hrev⟩ := layers k N hk hn
  have hLR : ∀ u, L u ≠ R u := by
    intro u he
    have h : false = true := congrArg Prod.fst he
    cases h
  have split := core V N le_rfl (links D L R)
  have result : ∃ c : V × (Bool × Fin N) → V × (Bool × Fin N) → Fin 2,
      ∀ i : Fin 2, IsStrong fun x y => blowup jump (links D L R) x y ∧ c x y = i := by
    refine split ?_ ?_ ?_ (fun _ _ _ _ h g => uniqueLink h g)
      (oriented jump D L R hloop hLR hrev) (liftSurviving jump D L R hcycle hsep hD)
    · intro x y h
      refine ⟨?_, congrArg Prod.fst h.2.1, congrArg Prod.fst h.2.2⟩
      intro he
      have hd := h.1
      rw [he] at hd
      exact hloop y.1 hd
    · intro x y z h g
      have he : y.1 = z.1 := p.injective (congrArg Prod.snd (h.2.1.symm.trans g.2.1))
      exact (uniqueLink h g rfl he).2
    · intro x y z h g
      have he : x.1 = y.1 := p.injective (congrArg Prod.snd (h.2.2.symm.trans g.2.2))
      exact (uniqueLink h g he rfl).1
  obtain ⟨c, hc⟩ := result
  exact ⟨fun u v => c (u, L v) (v, R u), fun i => projectColor jump D L R c i (hc i)⟩

end OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3
