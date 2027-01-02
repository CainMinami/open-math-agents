import OMAReductions.R_opg_behzads_conjecture_R1_H2_R1_H1_R1

/-!
# Total colorings from two matching classes

Source: https://www.openproblemgarden.org/op/behzads_conjecture

`MatchingPalette.small` handles any finite simple graph supplied with
a proper d-edge-coloring, for 2 ≤ d ≤ 5. In particular, regularity and
the conditions on components and cuts are unnecessary here.

* For d ≤ 4, group the edge classes in pairs. Each pair determines a
  vertex bit by Hall's theorem. Recolor one pair within the four vertex
  colors, keeping the remaining classes.
* For d = 5, first handle the case without five-cliques. Use a partial
  four-coloring on the vertices. Assign each remaining vertex a distinct
  neighbor and move their edge color to the vertex. Recolor these edges
  and two whole matching classes by `AlternatingLists.listColor`. This
  finite-sum argument works with arbitrary lists of the specified sizes.
  At most |V|/5 edges outside those two classes change color.
* The deletion-set argument, palette assembly and clique filling adapt
  the proof of `maxDegree_le_five.R2.H3` in the FC version. The relevant
  sections below give the precise source. The circuit argument here uses
  the two matchings supplied by the hypothesis.

The result is known. The total coloring conjecture was proved for maximum
degree 3 by Rosenfeld and by Vijayaditya (1971), and for 4 and 5 by Kostochka
(Discrete Math. 17 (1977) 161-163 and 162 (1996) 199-214). Smaller degrees
are elementary. No priority is claimed. The general conjecture is outside
this result.
-/

namespace MatchingPalette

open Finset SimpleGraph OMA.S_opg_behzads_conjecture

/-- Hall's theorem on a relation of valency two on both sides. -/
private theorem assign {A E : Type*} [Fintype A] [DecidableEq E]
    (F : A → Finset E) (left : ∀ x, (F x).card = 2)
    (right : ∀ x, ∀ y ∈ F x, (univ.filter (fun z => y ∈ F z)).card = 2) :
    ∃ p : A → E, Function.Injective p ∧ (∀ x, p x ∈ F x) ∧
      ∀ x, ∀ y ∈ F x, ∃ z, p z = y := by
  classical
  have hall (S : Finset A) : S.card ≤ (S.biUnion F).card := by
    have bound := card_mul_le_card_mul (fun x y => y ∈ F x)
      (s := S) (t := S.biUnion F) (m := 2) (n := 2)
      (fun x hx => by
        rw [← left x]
        exact card_le_card fun y hy => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩, hy⟩)
      (fun y hy => by
        obtain ⟨x,_,h⟩ := mem_biUnion.mp hy
        rw [← right x y h]
        exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
    omega
  obtain ⟨p,hp,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  have bound := card_mul_le_card_mul (fun y x => y ∈ F x)
    (s := univ.biUnion F) (t := univ) (m := 2) (n := 2)
    (fun y hy => by
      obtain ⟨x,_,h⟩ := mem_biUnion.mp hy
      exact (right x y h).ge)
    (fun x _ => by
      rw [← left x]
      exact card_le_card fun y hy => (mem_filter.mp hy).2)
  have eq : univ.image p = univ.biUnion F :=
    eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨x,hx,hf x⟩)
      (by rw [card_image_of_injective _ hp]; omega)
  refine ⟨p,hp,hf,fun x y h => ?_⟩
  obtain ⟨z,_,hz⟩ := mem_image.mp
    (eq.symm ▸ (show y ∈ univ.biUnion F from mem_biUnion.mpr ⟨x,mem_univ _,h⟩) :
      y ∈ univ.image p)
  exact ⟨z,hz⟩

/-- Two fixed-point-free involutions act by flipping the same bit.
The tags distinguish the two copies even if some pairs coincide. -/
theorem flips {A : Type*} [Fintype A] (s : Bool → A → A)
    (inv : ∀ i, Function.Involutive (s i)) (free : ∀ i x, s i x ≠ x) :
    ∃ b : A → Bool, ∀ i x, b x ≠ b (s i x) := by
  classical
  let e (i : Bool) (x : A) := (i, s(x,s i x))
  let F (x : A) := ({e false x, e true x} : Finset _)
  have same (i x) : e i (s i x) = e i x := by
    simp only [e,inv i x,Sym2.eq_swap (a := s i x) (b := x)]
  have mem (x a) : a ∈ F x ↔ a = e a.1 x := by
    rcases a with ⟨i,z⟩
    cases i <;> simp [F,e]
  have right (x : A) (a) (ha : a ∈ F x) :
      (univ.filter (fun z => a ∈ F z)).card = 2 := by
    have h : ∀ i, (univ.filter (fun z => e i x ∈ F z)) = {x,s i x} := by
      intro i
      ext z
      rw [mem_filter, mem, mem_insert,mem_singleton]
      change (_ ∧ (i, s(x,s i x)) = (i,s(z,s i z))) ↔ _
      simp only [mem_univ, true_and, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro (⟨eq,_⟩|⟨_,eq⟩)
        · exact Or.inl eq.symm
        · exact Or.inr eq.symm
      · rintro (rfl|rfl)
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨(inv i x).symm,rfl⟩
    rw [(mem x a).mp ha,h]
    simp [(free _ _).symm]
  obtain ⟨p,hp,hf,onto⟩ := assign F (by intro x; simp [F,e]) right
  have key (x) := (mem x _).mp (hf x)
  refine ⟨fun x => (p x).1, fun i x h => ?_⟩
  change (p x).1 = (p (s i x)).1 at h
  by_cases hi : (p x).1 = i
  · have h₁ := key x
    have h₂ := key (s i x)
    rw [hi] at h₁
    rw [← h,hi,same] at h₂
    exact free i x (hp (h₂.trans h₁.symm))
  · obtain ⟨z,hz⟩ := onto x (e i x) ((mem x _).mpr rfl)
    have col : (p z).1 = i := congrArg Prod.fst hz
    have eq : e i z = e i x := by
      have k := key z
      rw [col] at k
      exact k.symm.trans hz
    rcases Sym2.eq_iff.mp (congrArg Prod.snd eq) with hv|hv
    · exact hi (hv.1 ▸ col)
    · exact hi (h.trans (by rw [← hv.1]; exact col))

/-- Orient two matchings around alternating circuits. An unmatched vertex
is paired with its twin for the missing color. -/
theorem orient {V : Type*} [Fintype V] (R : Bool → V → V → Prop)
    (sym : ∀ i x y, R i x y → R i y x) (irr : ∀ i x, ¬ R i x x)
    (uniq : ∀ i x y z, R i x y → R i x z → y = z) :
    ∃ (σ : Equiv.Perm (V × Bool)) (b : V × Bool → Bool),
      (∀ v, b (σ v) ≠ b v) ∧
      (∀ x y, σ (x,false) = (y,false) ↔ R (b (x,false)) x y) ∧
      ∀ i x y, R i x y → b (x,false) ≠ b (y,false) := by
  classical
  let s (i : Bool) (p : V × Bool) : V × Bool :=
    if h : ∃ y, R i p.1 y then (h.choose, p.2) else (p.1,!p.2)
  have hit (i x y t) (h : R i x y) : s i (x,t) = (y,t) := by
    have he : ∃ y, R i x y := ⟨y,h⟩
    simp only [s,dif_pos he, uniq i x _ _ he.choose_spec h]
  have miss (i x t) (h : ¬ ∃ y, R i x y) : s i (x,t) = (x,!t) := by
    simp only [s,dif_neg h]
  have inv (i) : Function.Involutive (s i) := by
    rintro ⟨x,t⟩
    by_cases h : ∃ y, R i x y
    · obtain ⟨y,hy⟩ := h
      rw [hit _ _ _ _ hy,hit _ _ _ _ (sym i x y hy)]
    · rw [miss _ _ _ h,miss _ _ _ h,Bool.not_not]
  have free (i) (p : V × Bool) : s i p ≠ p := by
    obtain ⟨x,t⟩ := p
    by_cases h : ∃ y, R i x y
    · obtain ⟨y,hy⟩ := h
      rw [hit _ _ _ _ hy]
      intro h'
      have eq : y = x := congrArg Prod.fst h'
      exact irr i x (eq ▸ hy)
    · rw [miss _ _ _ h]
      cases t <;> simp
  obtain ⟨b,hb⟩ := flips s inv free
  have changeSide (i v) : b (s i v) = !(b v) := by
    have h := hb i v
    cases h₁ : b v <;> cases h₂ : b (s i v) <;> simp_all
  let σ : Equiv.Perm (V × Bool) :=
    { toFun := fun v => s (b v) v
      invFun := fun v => s (!b v) v
      left_inv := fun v => by dsimp only; rw [changeSide,Bool.not_not,inv _ v]
      right_inv := fun v => by dsimp only; rw [changeSide,inv _ v] }
  refine ⟨σ,b,fun v => (hb _ v).symm,fun x y => ⟨?_,fun e => hit _ _ _ _ e⟩,?_⟩
  · change s (b (x,false)) (x,false) = (y,false) → _
    by_cases h : ∃ z, R (b (x,false)) x z
    · obtain ⟨z,hz⟩ := h
      rw [hit _ _ _ _ hz]
      exact fun eq => (show z = y from congrArg Prod.fst eq) ▸ hz
    · simp [miss _ _ false h]
  · intro i x y h
    simpa only [hit i x y false h] using hb i (x,false)

/-- Two matchings need not be perfect. On two copies, pair the unmatched
vertices with their twins, then restrict the resulting bit to one copy. -/
theorem two_matchings {V : Type*} [Fintype V] (R : Bool → V → V → Prop)
    (sym : ∀ i x y, R i x y → R i y x) (irr : ∀ i x, ¬ R i x x)
    (uniq : ∀ i x y z, R i x y → R i x z → y = z) :
    ∃ b : V → Bool, ∀ i x y, R i x y → b x ≠ b y := by
  obtain ⟨_,b,_,_,h⟩ := orient R sym irr uniq
  exact ⟨fun x => b (x,false),h⟩

variable {V : Type} {G : SimpleGraph V}

def edgeOf {x y : V} (h : G.Adj x y) : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr h⟩

lemma edge_swap {x y : V} (h : G.Adj x y) : edgeOf h = edgeOf h.symm :=
  Subtype.ext Sym2.eq_swap

/-- Read the two selected colors as matchings. The selection need not
be surjective and it can ignore one of the two slots. -/
theorem bit [Fintype V] {α : Type} (c : G.lineGraph.Coloring α)
    (select : α → Bool → Prop)
    (single : ∀ a b i, select a i → select b i → a = b) :
    ∃ b : V → Bool, ∀ {x y} (h : G.Adj x y) (i), select (c (edgeOf h)) i → b x ≠ b y := by
  let R (i : Bool) (x y : V) := ∃ h : G.Adj x y, select (c (edgeOf h)) i
  have sym (i x y) : R i x y → R i y x := by
    rintro ⟨h,hi⟩
    exact ⟨h.symm,by rwa [← edge_swap h]⟩
  have irr (i x) : ¬ R i x x := fun ⟨h,_⟩ => h.ne rfl
  have uniq (i x y z) : R i x y → R i x z → y = z := by
    rintro ⟨h,a⟩ ⟨k,b⟩
    by_contra ne
    have line : G.lineGraph.Adj (edgeOf h) (edgeOf k) :=
      lineGraph_adj_iff_exists.mpr ⟨fun eq => ne (Sym2.congr_right.mp (congrArg Subtype.val eq)),
        x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    exact c.valid line (single _ _ i a b)
  obtain ⟨b,h⟩ := two_matchings R sym irr uniq
  exact ⟨b, fun {_ _} e i hi => h i _ _ ⟨e,hi⟩⟩

/-- A pair of matchings can use the four vertex colors, even when the
other matching classes have been prescribed. The first bit distinguishes
the ends of these two matchings and the second handles the rest. -/
theorem paint_pair [Fintype V] {α : Type} (c : G.lineGraph.Coloring (Bool ⊕ α))
    (b : V → Bool)
    (tail : ∀ {x y} (h : G.Adj x y) t, c (edgeOf h) = .inr t → b x ≠ b y) :
    ∃ (cv : V → ((Bool × Bool) ⊕ α)) (ce : G.edgeSet → ((Bool × Bool) ⊕ α)),
      IsTotalColoring G cv ce ∧
      (∀ e t, c e = .inr t → ce e = .inr t) ∧ ∀ x, ∃ i, cv x = .inl (i, b x) := by
  obtain ⟨a,ha⟩ := bit c (fun t i => t = .inl i) (by rintro _ _ i rfl rfl; rfl)
  let v (x : V) : ((Bool × Bool) ⊕ α) := .inl (a x, b x)
  have adj {x y : V} (h : G.Adj x y) : v x ≠ v y := by
    intro eq
    have ab : (a x,b x) = (a y,b y) := Sum.inl.inj eq
    cases ht : c (edgeOf h) with
    | inl i => exact ha h i ht (congrArg Prod.fst ab)
    | inr t => exact tail h t ht (congrArg Prod.snd ab)
  have pick (e : G.edgeSet) :
      ∃ z : ((Bool × Bool) ⊕ α), Sum.map Prod.fst id z = c e ∧
        ∀ x ∈ (e.val : Sym2 V), z ≠ v x := by
    rcases e with ⟨⟨x,y⟩,h⟩
    have xy := G.mem_edgeSet.mp h
    change ∃ z : ((Bool × Bool) ⊕ α), Sum.map Prod.fst id z = c (edgeOf xy) ∧
      ∀ w ∈ s(x,y), z ≠ v w
    cases he : c (edgeOf xy) with
    | inr t => exact ⟨.inr t, rfl, by simp [v]⟩
    | inl i =>
      have hn := ha xy i he
      refine ⟨.inl (i, !(if a x = i then b x else b y)), rfl, ?_⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · by_cases ht : a w = i
        · simp [v,ht]
        · simp [v,Ne.symm ht]
      · by_cases ht : a x = i
        · have hi : i ≠ a w := ht ▸ hn
          simp [v,hi]
        · simp [v,ht]
  choose e proj av using pick
  refine ⟨v,e,⟨fun _ _ => adj,?_,av⟩,?_,?_⟩
  · intro f g ne meet eq
    apply c.valid (lineGraph_adj_iff_exists.mpr ⟨ne,meet⟩)
    rw [← proj, ← proj g,eq]
  · intro f t ht
    have h := (proj f).trans ht
    cases he : e f <;> simp [he] at h ⊢
    assumption
  · exact fun x => ⟨a x, rfl⟩

theorem transfer {α β : Type} (g : α ≃ β)
    {cv : V → α} {ce : G.edgeSet → α} (h : IsTotalColoring G cv ce) :
    IsTotalColoring G (g ∘ cv) (g ∘ ce) :=
  ⟨fun x y a => g.injective.ne (h.1 x y a),
   fun e f ne m => g.injective.ne (h.2.1 e f ne m),
   fun e x m => g.injective.ne (h.2.2 e x m)⟩

/-- At most four edge colors suffice for this construction. -/
theorem four [Fintype V] {d : ℕ} (h : 2 ≤ d) (h' : d ≤ 4)
    (edge : G.lineGraph.Coloring (Fin d)) :
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce := by
  let α := Fin (d - 2)
  have hc : Fintype.card (Bool ⊕ α) = d := by simp [α]; omega
  let c := G.lineGraph.recolorOfEquiv (Fintype.equivFinOfCardEq hc).symm edge
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card Bool by simp [α]; omega)
  let pick : Bool ⊕ α → Bool → Prop := fun t i => ∃ j, t = .inr j ∧ f j = i
  have single : ∀ x y i, pick x i → pick y i → x = y := by
    rintro x y i ⟨j,rfl,hj⟩ ⟨k,rfl,hk⟩
    exact congrArg Sum.inr (f.injective (hj.trans hk.symm))
  obtain ⟨b,hb⟩ := bit c pick single
  obtain ⟨cv,ce,col,_,_⟩ :=
    paint_pair c b (fun {x y} e t he => hb e (f t) ⟨t,he,rfl⟩)
  have ht : Fintype.card ((Bool × Bool) ⊕ α) = d + 2 := by simp [α]; omega
  exact ⟨_,_,transfer (Fintype.equivFinOfCardEq ht) col⟩

end MatchingPalette


namespace MatchingPalette

open SimpleGraph OMA.S_opg_behzads_conjecture

/-- Descend a symmetric color function to the actual unordered edges.
Discard the values assigned to nonedges. -/
theorem descend {V α : Type} (G : SimpleGraph V) (v : V → α) (e : V → V → α)
    (sym : ∀ x y, e x y = e y x)
    (proper : ∀ x y, G.Adj x y → v x ≠ v y ∧ v x ≠ e x y)
    (inj : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → e x y ≠ e x z) :
    ∃ ce : G.edgeSet → α, IsTotalColoring G v ce := by
  let raw : Sym2 V → α := Sym2.lift ⟨e,sym⟩
  let ce (f : G.edgeSet) := raw f.val
  have atEnd (f : G.edgeSet) (x : V) (hx : x ∈ f.val) :
      ∃ y, ∃ h : G.Adj x y, f = edgeOf h ∧ ce f = e x y := by
    rcases f with ⟨⟨u,w⟩,hf⟩
    have h := G.mem_edgeSet.mp hf
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact ⟨w,h,rfl,rfl⟩
    · exact ⟨u,h.symm,edge_swap h,sym u x⟩
  refine ⟨ce,fun x y h => (proper x y h).1,?_,?_⟩
  · rintro f g ne ⟨x,hx,kx⟩
    obtain ⟨y,h,hf,cf⟩ := atEnd f x hx
    obtain ⟨z,k,hg,cg⟩ := atEnd g x kx
    rw [cf,cg]
    apply inj x y z h k
    rintro rfl
    exact ne (hf.trans hg.symm)
  · intro f x hx
    obtain ⟨y,h,_,cf⟩ := atEnd f x hx
    rw [cf]
    exact (proper x y h).2.symm

end MatchingPalette

namespace MatchingPalette

open Finset SimpleGraph

variable {V α : Type} [Fintype V] {G : SimpleGraph V}

/-- The first two matching colors induce an alternating union of paths
and cycles. Missing colors are completed only on the auxiliary copies. -/
theorem splitOff (G : SimpleGraph V) (c : G.lineGraph.Coloring (Bool ⊕ α)) [Inhabited α] :
    ∃ (Q : SimpleGraph V) (m : V → V → α)
      (σ : Equiv.Perm (V × Bool)) (b : V × Bool → Bool),
      Q ≤ G ∧ (∀ v, b (σ v) ≠ b v) ∧
      (∀ x y, Q.Adj x y ↔ σ (x,false) = (y,false) ∨ σ (y,false) = (x,false)) ∧
      (∀ x y, σ (x,false) = (y,false) → σ (y,false) ≠ (x,false)) ∧
      (∀ u v, m u v = m v u) ∧
      (∀ x y z, G.Adj x y → ¬ Q.Adj x y → G.Adj x z → ¬ Q.Adj x z →
        m x y = m x z → y = z) ∧
      (∀ x y (h : G.Adj x y) i, c (edgeOf h) = Sum.inl i → Q.Adj x y) ∧
      (∀ x y (h : G.Adj x y) t, c (edgeOf h) = Sum.inr t → ¬ Q.Adj x y ∧ m x y = t) := by
  classical
  let R (i : Bool) (x y : V) := ∃ h : G.Adj x y, c (edgeOf h) = Sum.inl i
  have sym (i x y) : R i x y → R i y x := by
    rintro ⟨h,hi⟩
    exact ⟨h.symm,by rwa [← edge_swap h]⟩
  have irr (i x) : ¬ R i x x := fun ⟨h,_⟩ => h.ne rfl
  have proper {x y z : V} (h : G.Adj x y) (k : G.Adj x z) (eq : c (edgeOf h) = c (edgeOf k)) :
      y = z := by
    by_contra ne
    exact c.valid (lineGraph_adj_iff_exists.mpr ⟨fun e =>
      ne (Sym2.congr_right.mp (congrArg Subtype.val e)),x,Sym2.mem_mk_left _ _,
      Sym2.mem_mk_left _ _⟩) eq
  have uniq (i x y z) : R i x y → R i x z → y = z := by
    rintro ⟨h,a⟩ ⟨k,b⟩
    exact proper h k (a.trans b.symm)
  obtain ⟨σ,b,flip,eq,diff⟩ := orient R sym irr uniq
  let Q : SimpleGraph V := {
    Adj := fun x y => ∃ i, R i x y
    symm := ⟨fun _ _ ⟨i,h⟩ => ⟨i,sym i _ _ h⟩⟩
    loopless := ⟨fun _ ⟨i,h⟩ => irr i _ h⟩ }
  let m (x y : V) := if h : G.Adj x y then Sum.elim (fun _ => default) id (c (edgeOf h)) else default
  have right {x y : V} (h : G.Adj x y) (hq : ¬ Q.Adj x y) :
      c (edgeOf h) = .inr (m x y) := by
    cases he : c (edgeOf h) with
    | inl i => exact (hq ⟨i,h,he⟩).elim
    | inr i => simp [m,h,he]
  refine ⟨Q,m,σ,b,fun _ _ ⟨_,h,_⟩ => h,flip,?_,?_,?_,?_,fun _ _ h i e => ⟨i,h,e⟩,?_⟩
  · intro x y
    rw [eq,eq]
    constructor
    · rintro ⟨i,h⟩
      have ne := diff i x y h
      have : i = b (x,false) ∨ i = b (y,false) := by
        cases i <;> cases h₁ : b (x,false) <;> cases h₂ : b (y,false) <;> grind
      rcases this with e|e
      · exact .inl (e ▸ h)
      · exact .inr (e ▸ sym i x y h)
    · exact fun h => h.elim (fun a => ⟨_,a⟩) (fun a => ⟨_,sym _ _ _ a⟩)
  · intro x y h k
    obtain ⟨p,u⟩ := (eq _ _).mp h
    obtain ⟨_,v⟩ := sym _ _ _ ((eq _ _).mp k)
    exact diff _ _ _ ⟨p,u⟩ (Sum.inl.inj (u.symm.trans v))
  · intro x y
    by_cases h : G.Adj x y
    · simp [m,h,h.symm,← edge_swap h]
    · simp [m,h,show ¬ G.Adj y x from fun k => h k.symm]
  · intro x y z h a k b e
    exact proper h k (by rw [right h a,right k b,e])
  · intro x y h t ht
    constructor
    · rintro ⟨i,_,eq⟩
      rw [ht] at eq
      cases eq
    · simp [m,h,ht]

theorem twoBound (Q : SimpleGraph V) [DecidableRel Q.Adj] (σ : Equiv.Perm (V × Bool))
    (arcs : ∀ x y, Q.Adj x y ↔ σ (x,false) = (y,false) ∨ σ (y,false) = (x,false))
    (v) : Q.degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (card_le_card (t := {(σ (v,false)).1,(σ.symm (v,false)).1}) ?_) card_le_two
  intro u hu
  rcases (arcs v u).mp ((Q.mem_neighborFinset _ _).mp hu) with h|h
  · exact mem_insert.mpr (.inl (congrArg Prod.fst h.symm))
  · exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Prod.fst (σ.eq_symm_apply.mpr h))))

end MatchingPalette

/-!
# Edge lists on alternating cycles with extra matching edges

An elementary coefficient argument using finite sums over integer weights.
Each extra edge joins a marked vertex to an unmarked partner. At a marked
vertex we allow an extra option on each of its cycle edges. The partners
can be chosen in an order so any marked cycle neighbor of a partner comes
strictly earlier than the corresponding mark.
-/

namespace AlternatingLists

open Finset

variable {V E I C : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype C]

/-- Expand a product of local determinants, then group the finite sums by
edge. A weight with zero moments below the required exponent kills terms
that fall short on even one edge. -/
private theorem extract (z : C → ℤ) (L : E → Finset C) (b : E → ℕ)
    (w : E → C → ℤ) (sup : ∀ e c, w e c ≠ 0 → c ∈ L e)
    (low : ∀ e k, k < b e → ∑ c, w e c * z c ^ k = 0)
    (pos : ∀ e, 0 < ∑ c, w e c * z c ^ b e)
    (A : V → I → E → ℕ) (s : V → I → ℤ)
    (good : ∀ j : V → I, (∀ v, s v (j v) ≠ 0) → (∀ e, b e ≤ ∑ v, A v (j v) e) →
      (∀ e, ∑ v, A v (j v) e = b e) ∧ 0 < ∏ v, s v (j v))
    (exists_term : ∃ j : V → I, (∀ v, s v (j v) ≠ 0) ∧ (∀ e, b e ≤ ∑ v, A v (j v) e)) :
    ∃ c : E → C, (∀ e, c e ∈ L e) ∧
      ∀ v, (∑ i, s v i * ∏ e, z (c e) ^ A v i e) ≠ 0 := by
  classical
  let B (j : V → I) (e : E) := ∑ v, A v (j v) e
  let T (j : V → I) := (∏ v, s v (j v)) * ∏ e, ∑ a, w e a * z a ^ B j e
  have yes (j : V → I) (ne : ∀ v, s v (j v) ≠ 0) (ge : ∀ e, b e ≤ B j e) :
      0 < T j := by
    obtain ⟨eq,sg⟩ := good j ne ge
    exact mul_pos sg (prod_pos fun e _ => by simpa only [B,eq e] using pos e)
  have ht : 0 < ∑ j, T j := by
    apply sum_pos'
    · intro j _
      by_cases ne : ∀ v, s v (j v) ≠ 0
      · by_cases ge : ∀ e, b e ≤ B j e
        · exact (yes j ne ge).le
        push Not at ge
        obtain ⟨e,he⟩ := ge
        have hz : (∏ i, ∑ a, w i a * z a ^ B j i) = 0 :=
          prod_eq_zero (mem_univ e) (low e _ he)
        simp [T,hz]
      push Not at ne
      obtain ⟨v,hv⟩ := ne
      have hz : (∏ i, s i (j i)) = 0 := prod_eq_zero (mem_univ v) hv
      simp [T,hz]
    · obtain ⟨j,ne,ge⟩ := exists_term
      exact ⟨j,mem_univ _,yes j ne ge⟩
  let H (c : E → C) (j : V → I) := (∏ e, w e (c e)) *
    ∏ v, s v (j v) * ∏ e, z (c e) ^ A v (j v) e
  have expand (j) : T j = ∑ c, H c j := by
    unfold T
    rw [Fintype.prod_sum (fun e a => w e a * z a ^ B j e),mul_sum]
    refine sum_congr rfl fun c _ => ?_
    unfold H
    rw [prod_mul_distrib,prod_mul_distrib,
      prod_comm (f := fun v e => z (c e) ^ A v (j v) e)]
    simp only [B,← Finset.prod_pow_eq_pow_sum]
    ring
  simp_rw [expand] at ht
  rw [sum_comm] at ht
  have ex : ∃ c, 0 < ∑ j, H c j := by
    by_contra! non
    exact ht.not_ge (sum_nonpos fun c _ => non c)
  obtain ⟨c,hc⟩ := ex
  have eq : (∑ j, H c j) = (∏ e, w e (c e)) *
      ∏ v, ∑ i, s v i * ∏ e, z (c e) ^ A v i e := by
    rw [Fintype.prod_sum (fun v i => s v i * ∏ e, z (c e) ^ A v i e),mul_sum]
  rw [eq] at hc
  refine ⟨c,fun e => sup e _ ?_,fun v => ?_⟩
  · intro he
    rw [prod_eq_zero (mem_univ e) he, zero_mul] at hc
    exact lt_irrefl _ hc
  · intro hv
    rw [prod_eq_zero (mem_univ v) hv, mul_zero] at hc
    exact lt_irrefl _ hc

/-- Two or three list elements give the requisite cancellation, without
division or any assumption on the color set besides finiteness. -/
private theorem weights (z : C → ℤ) (inj : Function.Injective z)
    (S : Finset C) (k : ℕ) (range : k = 1 ∨ k = 2) (sz : k < S.card) :
    ∃ w : C → ℤ, (∀ c, w c ≠ 0 → c ∈ S) ∧ (∀ t, t < k → ∑ c, w c * z c ^ t = 0) ∧
      0 < ∑ c, w c * z c ^ k := by
  classical
  rcases range with rfl | rfl
  · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp sz
    let w (c : C) := (if c = a then z a - z b else 0) + (if c = b then z b - z a else 0)
    have val (i : ℕ) : ∑ c, w c * z c ^ i =
        (z a - z b) * z a ^ i + (z b - z a) * z b ^ i := by
      simp [w,add_mul,ite_mul,sum_add_distrib]
    refine ⟨w,?_,?_,?_⟩
    · intro c hc
      by_contra hn
      exact hc (by simp [w,show c ≠ a by grind,show c ≠ b by grind])
    · intro t ht
      rw [show t = 0 by omega,val]
      ring
    · rw [val]
      apply lt_of_lt_of_eq (sq_pos_of_ne_zero (sub_ne_zero.mpr (inj.ne ab)))
      ring
  · obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp sz
    let d := (z a - z b) * (z a - z c) * (z b - z c)
    have nd : d ≠ 0 := mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (inj.ne ab)) (sub_ne_zero.mpr (inj.ne ac)))
      (sub_ne_zero.mpr (inj.ne bc))
    let w (u : C) := (if u = a then d * (z b - z c) else 0) +
      (if u = b then d * (z c - z a) else 0) + (if u = c then d * (z a - z b) else 0)
    have val (i : ℕ) : ∑ u, w u * z u ^ i =
        d * (z b - z c) * z a ^ i + d * (z c - z a) * z b ^ i +
        d * (z a - z b) * z c ^ i := by
      simp [w,add_mul,ite_mul,sum_add_distrib]
    refine ⟨w,?_,?_,?_⟩
    · intro u hu
      by_contra hn
      exact hu (by simp [w,show u ≠ a by grind,show u ≠ b by grind,show u ≠ c by grind])
    · intro t ht
      rw [val]
      interval_cases t <;> ring
    · rw [val]
      apply lt_of_lt_of_eq (sq_pos_of_ne_zero nd)
      unfold d
      ring

/-- Three exponents and the sign in the Vandermonde expansion. -/
private def p : Fin 6 → ℕ := ![2,1,2,0,1,0]
private def q : Fin 6 → ℕ := ![1,2,0,2,0,1]
private def r : Fin 6 → ℕ := ![0,0,1,1,2,2]
private def sign : Fin 6 → ℤ := ![1,-1,-1,1,1,-1]

variable {X : Type} [Fintype X] [DecidableEq V] [DecidableEq X]

private def coeff (site : V → Option X) (v : V) (i : Fin 6) : ℤ :=
  if site v = none ∧ r i ≠ 2 then 0 else sign i

private def expo (σ : Equiv.Perm V) (site : V → Option X) (v : V) (i : Fin 6) :
    V ⊕ X → ℕ
  | .inl u => (if v = u then p i else 0) + (if v = σ u then q i else 0)
  | .inr x => if site v = some x then r i else 0

private theorem row (σ : Equiv.Perm V) (site : V → Option X) (v : V)
    (g : V ⊕ X → ℤ) :
    (∑ i, coeff site v i * ∏ e, g e ^ expo σ site v i e) =
      (g (.inl v) - g (.inl (σ.symm v))) *
        match site v with
        | none => 1
        | some x => (g (.inl v) - g (.inr x)) * (g (.inl (σ.symm v)) - g (.inr x)) := by
  have cycle (i : Fin 6) : (∏ u, g (.inl u) ^ expo σ site v i (.inl u)) =
      g (.inl v) ^ p i * g (.inl (σ.symm v)) ^ q i := by
    simp only [expo,← Equiv.symm_apply_eq σ,pow_add,prod_mul_distrib]
    simp
  simp_rw [Fintype.prod_sum_type,cycle]
  cases hv : site v with
  | none =>
    simp [coeff,expo,hv,Fin.sum_univ_succ,sign,p,q,r]
    ring
  | some x =>
    have extra (i : Fin 6) : (∏ y, g (.inr y) ^ expo σ site v i (.inr y)) =
        g (.inr x) ^ r i := by
      simp only [expo,hv,Option.some.injEq]
      simp
    simp_rw [extra]
    simp [coeff,hv,Fin.sum_univ_succ,sign,p,q,r]
    ring

omit [Fintype X] in
private theorem cols (σ : Equiv.Perm V) (site : V → Option X) (a b : X → V)
    (whereAt : ∀ v x, site v = some x ↔ v = a x ∨ v = b x) (apart : ∀ x y, a x ≠ b y)
    (j : V → Fin 6) :
    (∀ v, ∑ u, expo σ site u (j u) (.inl v) = p (j v) + q (j (σ v))) ∧
    ∀ x, ∑ u, expo σ site u (j u) (.inr x) = r (j (a x)) + r (j (b x)) := by
  constructor
  · intro v
    simp [expo,sum_add_distrib]
  · intro x
    have split (u : V) : expo σ site u (j u) (.inr x) =
        (if u = a x then r (j u) else 0) + if u = b x then r (j u) else 0 := by
      by_cases hu : u = a x <;> simp [expo,whereAt,hu,apart]
    simp [split,sum_add_distrib]

private def flag (a : X → V) (v : V) : ℕ := if ∃ x, v = a x then 1 else 0

omit [Fintype V] [DecidableEq X] in
private lemma flagged (a : X → V) (x : X) : flag a (a x) = 1 :=
  if_pos ⟨x,rfl⟩

private def need (σ : Equiv.Perm V) (a : X → V) : V ⊕ X → ℕ
  | .inl v => 1 + flag a v + flag a (σ v)
  | .inr _ => 2

omit [Fintype V] [DecidableEq X] in
/-- At every mark the special edge has exponent zero. If not, take the
last exception. Both neighboring vertices have ordinary cycle exponents
(at most one), forcing two nonzero exponents at the mark. -/
private lemma force (σ : Equiv.Perm V) (a b : X → V) (site : V → Option X)
    (whereAt : ∀ v x, site v = some x ↔ v = a x ∨ v = b x)
    (sep : ∀ x y, σ (a x) ≠ a y)
    (rank : X → ℕ) (earlier : ∀ x y, σ (b x) = a y ∨ σ (a y) = b x → rank y < rank x)
    (j : V → Fin 6) (valid : ∀ v, coeff site v (j v) ≠ 0)
    (cycle : ∀ v, 1 + flag a v + flag a (σ v) ≤ p (j v) + q (j (σ v)))
    (mate : ∀ x, 2 ≤ r (j (a x)) + r (j (b x))) :
    ∀ v, (flag a v = 1 ∧ r (j v) = 0) ∨ (flag a v = 0 ∧ r (j v) = 2) := by
  have hi : ∀ i, r i ≤ 2 := by decide
  have normal (v) (hv : site v = none) : r (j v) = 2 := by
    by_contra h
    exact valid v (by simp [coeff,hv,h])
  have zero (x) : r (j (a x)) = 0 := by
    by_contra h
    let D := univ.filter (fun y => r (j (a y)) ≠ 0)
    obtain ⟨u,hu,ma⟩ := exists_max_image D rank ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have small (v : V) (near : σ v = a u ∨ σ (a u) = v) :
        p (j v) ≤ 1 ∧ q (j v) ≤ 1 := by
      apply (show ∀ i, r i = 2 → p i ≤ 1 ∧ q i ≤ 1 by decide)
      cases hv : site v with
      | none => exact normal v hv
      | some y =>
        rcases (whereAt v y).mp hv with rfl | rfl
        · exact (near.elim (sep y u) (sep u y)).elim
        · have hz : r (j (a y)) = 0 := by
            by_contra e
            exact (earlier _ _ near).not_ge (ma y (mem_filter.mpr ⟨mem_univ _,e⟩))
          have hm := mate y
          have := hi (j (b y))
          omega
    have bad : ∀ i, r i ≠ 0 → p i = 0 ∨ q i = 0 := by decide
    rcases bad _ (mem_filter.mp hu).2 with e|e
    · have hm := cycle (a u)
      rw [flagged,e] at hm
      have := (small (σ (a u)) (.inr rfl)).2
      omega
    · have hm := cycle (σ.symm (a u))
      rw [Equiv.apply_symm_apply,flagged,e] at hm
      have := (small (σ.symm (a u)) (.inl (σ.apply_symm_apply _))).1
      omega
  intro v
  by_cases hv : ∃ x, v = a x
  · obtain ⟨x,rfl⟩ := hv
    exact Or.inl ⟨flagged a x, zero x⟩
  refine Or.inr ⟨if_neg hv,?_⟩
  cases h : site v with
  | none => exact normal v h
  | some x =>
    have : v = b x := ((whereAt v x).mp h).resolve_left (fun e => hv ⟨x,e⟩)
    subst v
    have := mate x
    rw [zero] at this
    exact le_antisymm (hi _) (by omega)

omit [DecidableEq X] in
/-- The surviving terms orient every alternating circuit consistently.
The two sides of each circuit therefore contribute identical signs. -/
private lemma coherent (σ : Equiv.Perm V) (a b : X → V) (site : V → Option X)
    (apart : ∀ x y, a x ≠ b y) (side : V → Bool) (flip : ∀ v, side (σ v) ≠ side v)
    (j : V → Fin 6) (valid : ∀ v, coeff site v (j v) ≠ 0)
    (cycle : ∀ v, 1 + flag a v + flag a (σ v) ≤ p (j v) + q (j (σ v)))
    (form : ∀ v, (flag a v = 1 ∧ r (j v) = 0) ∨ (flag a v = 0 ∧ r (j v) = 2)) :
    (∀ v, p (j v) + q (j (σ v)) = 1 + flag a v + flag a (σ v)) ∧
    (∀ x, r (j (a x)) + r (j (b x)) = 2) ∧ 0 < ∏ v, coeff site v (j v) := by
  let h (v) := p (j v) - flag a v
  have rule (v) : h v ≤ 1 ∧ p (j v) = flag a v + h v ∧
      q (j v) + h v = flag a v + 1 ∧ coeff site v (j v) = if h v = 1 then 1 else -1 := by
    have eq : coeff site v (j v) = sign (j v) := by
      unfold coeff
      split
      · exact (valid v (by unfold coeff; rw [if_pos ‹_›])).elim
      · rfl
    unfold h
    rw [eq]
    rcases form v with ⟨ha,hr⟩|⟨ha,hr⟩ <;> rw [ha] <;> revert hr <;> generalize j v = i <;>
      fin_cases i <;> decide
  have dec (v) : h (σ v) ≤ h v := by
    have := cycle v
    have := (rule v).2.1
    have := (rule (σ v)).2.2.1
    omega
  have fixed (v) : h (σ v) = h v := by
    refine (dec v).eq_or_lt.resolve_right fun lt => ?_
    exact (sum_lt_sum (s := univ) (fun w _ => dec w)
      ⟨v,mem_univ _,lt⟩).ne (Equiv.sum_comp σ h)
  refine ⟨fun v => ?_,fun x => ?_,?_⟩
  · have := (rule v).2.1
    have := (rule (σ v)).2.2.1
    have := fixed v
    omega
  · have f₀ : flag a (b x) = 0 := if_neg (by
      rintro ⟨y,hy⟩
      exact apart y x hy.symm)
    have := flagged a x
    have := form (a x)
    have := form (b x)
    omega
  · let k (v) := coeff site v (j v)
    let g (v) := if side v then k v else 1
    have split (v) : k v = g v * g (σ v) := by
      have h' : k (σ v) = k v := by
        unfold k
        rw [(rule (σ v)).2.2.2,(rule v).2.2.2,fixed]
      unfold g
      have hh := flip v
      cases e : side v <;> cases f : side (σ v) <;> simp_all only [mul_one,one_mul,
        Bool.false_eq_true,ite_false,ite_true,ne_eq,not_true_eq_false]
    change 0 < ∏ v, k v
    simp_rw [split]
    rw [prod_mul_distrib,Equiv.prod_comp σ g,← sq]
    apply sq_pos_of_ne_zero
    exact prod_ne_zero_iff.mpr fun v _ => by unfold g; split <;> [exact valid v; exact one_ne_zero]

private theorem winner (σ : Equiv.Perm V) (a b : X → V) (site : V → Option X)
    (whereAt : ∀ v x, site v = some x ↔ v = a x ∨ v = b x) (apart : ∀ x y, a x ≠ b y) :
    ∃ j : V → Fin 6, (∀ v, coeff site v (j v) ≠ 0) ∧
      (∀ e, need σ a e ≤ ∑ v, expo σ site v (j v) e) := by
  let j (v) : Fin 6 := if ∃ x, v = a x then 0 else 4
  have info (v) : coeff site v (j v) ≠ 0 ∧ p (j v) = 1 + flag a v ∧
      q (j v) = flag a v ∧ r (j v) = 2 - 2 * flag a v := by
    by_cases hv : ∃ x, v = a x
    · obtain ⟨x,hx⟩ := hv
      have hv := (whereAt v x).mpr (.inl hx)
      simp [j,flag,show ∃ x, v = a x from ⟨x,hx⟩,coeff,hv,sign,p,q,r]
    · simp [j,flag,hv,coeff,sign,p,q,r]
  obtain ⟨P,R⟩ := cols σ site a b whereAt apart j
  refine ⟨j,fun v => (info v).1,?_⟩
  rintro (v|x)
  · rw [P,(info v).2.1,(info (σ v)).2.2.1]
    exact le_rfl
  · have f₀ : flag a (b x) = 0 := if_neg (by
      rintro ⟨y,hy⟩
      exact apart y x hy.symm)
    rw [R,(info (a x)).2.2.2,(info (b x)).2.2.2,f₀,flagged]
    exact le_rfl

private theorem chooseLists (σ : Equiv.Perm V) (a b : X → V) (site : V → Option X)
    (whereAt : ∀ v x, site v = some x ↔ v = a x ∨ v = b x) (apart : ∀ x y, a x ≠ b y)
    (side : V → Bool) (flip : ∀ v, side (σ v) ≠ side v)
    (sep : ∀ x y, σ (a x) ≠ a y)
    (rank : X → ℕ) (earlier : ∀ x y, σ (b x) = a y ∨ σ (a y) = b x → rank y < rank x)
    (L : V ⊕ X → Finset C) (sz : ∀ e, need σ a e < (L e).card) :
    ∃ c : V ⊕ X → C, (∀ e, c e ∈ L e) ∧ (∀ v, c (.inl v) ≠ c (.inl (σ.symm v))) ∧
      ∀ v x, site v = some x → c (.inl v) ≠ c (.inr x) ∧ c (.inl (σ.symm v)) ≠ c (.inr x) := by
  let z : C → ℤ := fun i => ((Fintype.equivFin C i).val : ℤ)
  have zi : Function.Injective z := fun u v h =>
    (Fintype.equivFin C).injective (Fin.ext (Int.ofNat_injective h))
  have bd : ∀ e, need σ a e = 1 ∨ need σ a e = 2 := by
    rintro (v | x)
    · by_cases hv : ∃ x, v = a x
      · obtain ⟨x,rfl⟩ := hv
        rw [need,flagged,show flag a (σ (a x)) = 0 from
          if_neg (by rintro ⟨y,h⟩; exact sep x y h)]
        exact .inr rfl
      · simp only [need,flag,hv,ite_false]
        split <;> decide
    · exact .inr rfl
  choose w sup low pos using fun e => weights z zi (L e) _ (bd e) (sz e)
  have good (j : V → Fin 6) (ne : ∀ v, coeff site v (j v) ≠ 0)
      (ge : ∀ e, need σ a e ≤ ∑ v, expo σ site v (j v) e) :
      (∀ e, ∑ v, expo σ site v (j v) e = need σ a e) ∧ 0 < ∏ v, coeff site v (j v) := by
    obtain ⟨P,R⟩ := cols σ site a b whereAt apart j
    have cy (v) := (ge (.inl v)).trans_eq (P v)
    have ma (x) := (ge (.inr x)).trans_eq (R x)
    obtain ⟨h,k,s⟩ := coherent σ a b site apart side flip j ne cy
      (force σ a b site whereAt sep rank earlier j ne cy ma)
    refine ⟨?_,s⟩
    rintro (v|x)
    · exact (P v).trans (h v)
    · exact (R x).trans (k x)
  obtain ⟨c,hc,hn⟩ := extract z L _ w sup low pos (expo σ site) (coeff site) good
    (winner σ a b site whereAt apart)
  have val (v) := (row σ site v (z ∘ c)) ▸ hn v
  refine ⟨c,hc,fun v e => ?_,fun v x hv => ?_⟩
  · have h := val v
    simp [e] at h
  · have h := val v
    rw [hv] at h
    simp only [Function.comp_apply,ne_eq,mul_eq_zero,sub_eq_zero,not_or] at h
    exact ⟨fun e => h.2.1 (congrArg z e),fun e => h.2.2 (congrArg z e)⟩

omit [DecidableEq V] [DecidableEq X] in
/-- On disjoint even circuits add a matching from independent marks `a`
to partners `b`. Each partner has only earlier marks as cycle neighbors.
Lists of size three suffice on edges meeting a mark, and lists of size two
suffice elsewhere. The cycle edge indexed by `v` joins `v` to `σ v`. -/
theorem listColor (σ : Equiv.Perm V) (side : V → Bool) (flip : ∀ v, side (σ v) ≠ side v)
    (a b : X → V) (ia : Function.Injective a) (ib : Function.Injective b)
    (apart : ∀ x y, a x ≠ b y) (sep : ∀ x y, σ (a x) ≠ a y)
    (rank : X → ℕ) (earlier : ∀ x y, σ (b x) = a y ∨ σ (a y) = b x → rank y < rank x)
    (L : V → Finset C) (M : X → Finset C) (basic : ∀ v, 2 ≤ (L v).card)
    (more : ∀ v x, v = a x ∨ σ v = a x → 3 ≤ (L v).card)
    (extra : ∀ x, 3 ≤ (M x).card) :
    ∃ (c : V → C) (d : X → C), (∀ v, c v ∈ L v) ∧ (∀ x, d x ∈ M x) ∧
      (∀ v, c v ≠ c (σ.symm v)) ∧
      ∀ x v, v = a x ∨ v = b x → c v ≠ d x ∧ c (σ.symm v) ≠ d x := by
  classical
  have ex (v : V) : ∃ i : Option X, ∀ x, i = some x ↔ v = a x ∨ v = b x := by
    by_cases h : ∃ y, v = a y ∨ v = b y
    · obtain ⟨y,hy⟩ := h
      refine ⟨some y,fun x => ⟨fun h => Option.some.inj h ▸ hy,fun k => congrArg some ?_⟩⟩
      rcases hy with rfl|rfl <;> rcases k with h|h
      · exact ia h
      · exact (apart _ _ h).elim
      · exact (apart _ _ h.symm).elim
      · exact ib h
    · exact ⟨none,fun x => ⟨by simp,fun k => (h ⟨x,k⟩).elim⟩⟩
  choose site whereAt using ex
  have sz (e) : need σ a e < (Sum.elim L M e).card := by
    rcases e with v|x
    · change 1 + flag a v + flag a (σ v) < (L v).card
      by_cases h : ∃ x, v = a x
      · obtain ⟨x,rfl⟩ := h
        rw [flagged,show flag a (σ (a x)) = 0 from if_neg (by rintro ⟨y,he⟩; exact sep x y he)]
        exact more _ x (.inl rfl)
      rw [flag,if_neg h]
      by_cases k : ∃ x, σ v = a x
      · rw [flag,if_pos k]
        obtain ⟨x,hx⟩ := k
        exact more _ x (.inr hx)
      · rw [flag,if_neg k]
        exact basic v
    · exact extra x
  obtain ⟨c,hc,hv,he⟩ := chooseLists σ a b site whereAt apart side flip sep rank earlier
    (Sum.elim L M) sz
  exact ⟨fun v => c (.inl v),fun x => c (.inr x),fun v => hc (.inl v),fun x => hc (.inr x),
    hv,fun x v h => he v x ((whereAt v x).mpr h)⟩

end AlternatingLists

namespace MatchingPalette
open Finset SimpleGraph

variable {V : Type} [Fintype V]

/-- Lift the two matchings to circuits, solve the list instance, and
restrict to the original vertices. Extra edges get colors `h x`. -/
theorem paint (Q : SimpleGraph V) (σ : Equiv.Perm (V × Bool)) (side : V × Bool → Bool)
    (flip : ∀ v, side (σ v) ≠ side v)
    (arcs : ∀ x y, Q.Adj x y ↔ σ (x,false) = (y,false) ∨ σ (y,false) = (x,false))
    (one : ∀ x y, σ (x,false) = (y,false) → σ (y,false) ≠ (x,false))
    (X : Finset V) (t : V → V) (f : V → Fin 4)
    (out : ∀ x ∈ X, t x ∉ X) (inj : Set.InjOn t ↑X)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ Q.Adj x y) (r : V → ℕ)
    (lt : ∀ x ∈ X, ∀ y ∈ X, Q.Adj y (t x) → r y < r x) :
    ∃ (h : V → Fin 4) (e : V → V → Fin 4),
      (∀ u v, e u v = e v u) ∧
      (∀ u v w, Q.Adj u v → Q.Adj u w → v ≠ w → e u v ≠ e u w) ∧
      (∀ u v, Q.Adj u v → u ∉ X → f u ≠ e u v) ∧
      (∀ x ∈ X, h x ≠ f (t x)) ∧
      (∀ x ∈ X, ∀ y, Q.Adj x y → h x ≠ e x y) ∧
      (∀ x ∈ X, ∀ y, Q.Adj (t x) y → h x ≠ e (t x) y) := by
  classical
  let a (x : X) := (x.val,false)
  let b (x : X) := (t x.val,false)
  have ia : Function.Injective a := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
  have ib : Function.Injective b := fun x y e =>
    Subtype.ext (inj x.property y.property (congrArg Prod.fst e))
  have apart (x y : X) : a x ≠ b y := fun eq =>
    out _ y.property ((show x.val = t y.val from congrArg Prod.fst eq) ▸ x.property)
  have sep (x y : X) : σ (a x) ≠ a y := fun eq =>
    ind _ x.property _ y.property ((arcs _ _).mpr (.inl eq))
  have early (x y : X) (k : σ (b x) = a y ∨ σ (a y) = b x) : r y.val < r x.val :=
    lt _ x.property _ y.property ((arcs _ _).mpr k.symm)
  let ban (v : V × Bool) : Finset (Fin 4) := if v.1 ∈ X then ∅ else {f v.1}
  let L (v) := univ \ (ban v ∪ ban (σ v))
  let M (x : X) := univ.erase (f (t x.val))
  have cost (v) : (ban v).card ≤ 1 := by unfold ban; split <;> simp
  have none (x) : ban (a x) = ∅ := if_pos x.property
  have size (v) : 4 - ((ban v).card + (ban (σ v)).card) ≤ (L v).card := by
    apply le_trans (Nat.sub_le_sub_left (card_union_le _ _) 4)
    simpa only [card_univ,Fintype.card_fin] using le_card_sdiff
      (ban v ∪ ban (σ v)) (univ : Finset (Fin 4))
  have basic (v) : 2 ≤ (L v).card := by
    have := size v
    have := cost v
    have := cost (σ v)
    omega
  have more (v x) (eq : v = a x ∨ σ v = a x) : 3 ≤ (L v).card := by
    have hs := size v
    have := cost v
    have := cost (σ v)
    rcases eq with e|e
    · rw [show ban v = ∅ by rw [e,none],card_empty] at hs
      omega
    · rw [e,none,card_empty] at hs
      omega
  obtain ⟨c,d,cl,dm,ci,extra⟩ := AlternatingLists.listColor σ side flip a b ia ib apart sep
    (fun x => r x.val) early L M basic more (by intro x; simp [M,card_erase_of_mem])
  let h (x : V) := if hx : x ∈ X then d ⟨x,hx⟩ else 0
  let e (u v : V) := if σ (u,false) = (v,false) then c (u,false) else
    if σ (v,false) = (u,false) then c (v,false) else 0
  have fw {u v : V} (a : σ (u,false) = (v,false)) : e u v = c (u,false) := if_pos a
  have bw {u v : V} (a : σ (v,false) = (u,false)) : e u v = c (σ.symm (u,false)) := by
    rw [← σ.eq_symm_apply.mpr a]
    simp only [e,if_neg (one _ _ a),if_pos a]
  have avoid (x : X) (u y : V) (site : (u,false) = a x ∨ (u,false) = b x)
      (q : Q.Adj u y) : d x ≠ e u y := by
    obtain ⟨first,second⟩ := extra x _ site
    rcases (arcs _ _).mp q with k|k
    · exact (fw k ▸ first.symm : d x ≠ e u y)
    · rw [bw k]
      exact second.symm
  refine ⟨h,e,?_,?_,?_,?_,?_,?_⟩
  · intro u v
    by_cases k : σ (u,false) = (v,false)
    · simp [e,k,one _ _ k]
    · simp [e,k]
  · intro u v w uv uw ne
    rcases (arcs _ _).mp uv with a|a <;> rcases (arcs _ _).mp uw with b|b
    · exact (ne (congrArg Prod.fst (a.symm.trans b))).elim
    · rw [fw a,bw b]
      exact ci _
    · rw [bw a,fw b]
      exact (ci _).symm
    · exact (ne (congrArg Prod.fst (σ.injective (a.trans b.symm)))).elim
  · intro u v uv hu
    have mem : f u ∈ ban (u,false) := by simp [ban,hu]
    rcases (arcs _ _).mp uv with k|k
    · rw [fw k]
      exact fun eq => (mem_sdiff.mp (cl (u,false))).2 (mem_union_left _ (eq ▸ mem))
    · rw [bw k]
      intro eq
      apply (mem_sdiff.mp (cl (σ.symm (u,false)))).2
      rw [Equiv.apply_symm_apply,← eq]
      exact mem_union_right _ mem
  · intro x hx
    rw [show h x = d ⟨x,hx⟩ from dif_pos hx]
    exact (mem_erase.mp (dm ⟨x,hx⟩)).1
  · intro x hx y xy
    rw [show h x = d ⟨x,hx⟩ from dif_pos hx]
    exact avoid ⟨x,hx⟩ _ _ (.inl rfl) xy
  · intro x hx y xy
    rw [show h x = d ⟨x,hx⟩ from dif_pos hx]
    exact avoid ⟨x,hx⟩ _ _ (.inr rfl) xy

end MatchingPalette

private theorem spareIndex {n : ℕ} (s : Finset (Fin n)) (h : s.card < n) :
    ∃ i, i ∉ s := by
  by_contra! ha
  have := Finset.card_le_card (show Finset.univ ⊆ s from fun x _ => ha x)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/- The next section adapts the cited deletion-set argument from the
   FC variant. Its inspiration is the method of Peiwei Wu and Qian Peng,
   https://hexagonmath.org/pdf/2612.00547v2, sections 2–5. Here a degree
   upper bound suffices, and the ordering uses only three representatives.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f41fe6a0e31260854c07b636047cfe0fe6a3153/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R2.H3.lean (via LTS Wiki)
/- Selection of the deletion set and the four representatives. -/

namespace Astra
open SimpleGraph
namespace Root
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → Prop)

def Good (D : Finset V) (f : V → Fin 4) : Prop :=
  ∀ ⦃u v⦄, u ∈ D → v ∈ D → G.Adj u v → f u ≠ f v

def wt (D : Finset V) : ℕ := ∑ u ∈ D, (D.filter (G.Adj u)).card

lemma wt_erase (A : Finset V) {x : V} (hx : x ∈ A) :
    wt G (A.erase x) + 2 * (A.filter (G.Adj x)).card = wt G A := by
  let D := A.erase x
  have hd : x ∉ D := Finset.notMem_erase _ _
  have he : insert x D = A := Finset.insert_erase hx
  have step (u : V) :
      (A.filter (G.Adj u)).card = (D.filter (G.Adj u)).card + (if G.Adj x u then 1 else 0) := by
    rw [← he, Finset.filter_insert]
    by_cases h : G.Adj x u
    · rw [if_pos h.symm, if_pos h, Finset.card_insert_of_notMem]
      exact fun t => hd (Finset.mem_filter.mp t).1
    · rw [if_neg (fun h' => h h'.symm), if_neg h, add_zero]
  have ht : (A.filter (G.Adj x)).card = (D.filter (G.Adj x)).card := by
    simpa using step x
  change wt G D + _ = _
  unfold wt
  conv => rhs; arg 1; rw [← he]
  rw [Finset.sum_insert hd]
  have ss : ∑ u ∈ D, (A.filter (G.Adj u)).card =
      ∑ u ∈ D, ((D.filter (G.Adj u)).card + (if G.Adj x u then 1 else 0)) :=
    Finset.sum_congr rfl (fun u _ => step u)
  rw [ss, Finset.sum_add_distrib,Finset.sum_boole, Nat.cast_id, ht]
  generalize (∑ u ∈ D, (D.filter (G.Adj u)).card) = m
  change m + 2 * (D.filter (G.Adj x)).card = (D.filter (G.Adj x)).card +
    (m + (D.filter (G.Adj x)).card)
  omega

def Best (D : Finset V) : Prop :=
  ∀ (E : Finset V) (g : V → Fin 4), (∀ v ∈ E, ¬W v) → Good G E g →
    E.card ≤ D.card ∧ (D.card = E.card → wt G D ≤ wt G E)

structure Hole (A : Finset V) (x : V) (f : V → Fin 4) : Prop where
  inside : x ∈ A
  free : ∀ v ∈ A, ¬ W v
  ok : Good G (A.erase x) f
  best : Best G W (A.erase x)
  small : (A.filter (G.Adj x)).card ≤ 4

variable {G W} {A : Finset V} {x y z : V} {f : V → Fin 4}

lemma rainbow (_hx : x ∈ A) (ok : Good G (A.erase x) f)
    (bad : ∀ g, ¬ Good G A g) (hs : (A.filter (G.Adj x)).card ≤ 4) :
    (A.filter (G.Adj x)).card = 4 ∧ Set.InjOn f ↑(A.filter (G.Adj x)) ∧
      ∀ c, ∃ v ∈ A, G.Adj x v ∧ f v = c := by
  have surj (c : Fin 4) : ∃ v ∈ A, G.Adj x v ∧ f v = c := by
    by_contra! absent
    let g (u : V) := if u = x then c else f u
    apply bad g
    intro p q hp hq hpq
    dsimp [g]
    split_ifs with pe qe qe
    · exact (hpq.ne (pe.trans qe.symm)).elim
    · subst p
      exact (absent q hq hpq).symm
    · subst q
      exact absent p hp hpq.symm
    · exact ok (Finset.mem_erase.mpr ⟨pe,hp⟩) (Finset.mem_erase.mpr ⟨qe,hq⟩) hpq
  have he : (A.filter (G.Adj x)).image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro c
    obtain ⟨v,hv,hxv,eq⟩ := surj c
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,hxv⟩, eq⟩
  have h4 : ((A.filter (G.Adj x)).image f).card = 4 := by simp [he]
  have eq := le_antisymm hs (h4 ▸ Finset.card_image_le (s := A.filter (G.Adj x)) (f := f))
  exact ⟨eq, Finset.card_image_iff.mp (h4.trans eq.symm), surj⟩

lemma Hole.bad (h : Hole G W A x f) (g : V → Fin 4) : ¬ Good G A g :=
  fun h' => (Finset.card_erase_lt_of_mem h.inside).not_ge (h.best A g h.free h').1

lemma Hole.uniq (h : Hole G W A x f) (hy : y ∈ A) (hz : z ∈ A)
    (xy : G.Adj x y) (xz : G.Adj x z) (e : f y = f z) : y = z :=
  (rainbow h.inside h.ok h.bad h.small).2.1
    (Finset.mem_filter.mpr ⟨hy,xy⟩) (Finset.mem_filter.mpr ⟨hz,xz⟩) e

lemma Hole.move (h : Hole G W A x f) (hy : y ∈ A) (xy : G.Adj x y) :
    Hole G W A y (fun v => if v = x then f y else f v) := by
  let g (v : V) := if v = x then f y else f v
  have ok : Good G (A.erase y) g := by
    intro u v hu hv uv
    obtain ⟨uy,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨vy,hv⟩ := Finset.mem_erase.mp hv
    dsimp [g]
    split_ifs with ux vx vx
    · exact (uv.ne (ux.trans vx.symm)).elim
    · subst u
      exact fun e => vy (h.uniq hv hy uv xy e.symm)
    · subst v
      exact fun e => uy (h.uniq hu hy uv.symm xy e)
    · exact h.ok (Finset.mem_erase.mpr ⟨ux,hu⟩) (Finset.mem_erase.mpr ⟨vx,hv⟩) uv
  have eq : (A.erase x).card = (A.erase y).card := by
    rw [Finset.card_erase_of_mem h.inside, Finset.card_erase_of_mem hy]
  have le := (h.best _ g (fun v hv => h.free _ (Finset.mem_erase.mp hv).2) ok).2 eq
  have ex := wt_erase G A h.inside
  have ey := wt_erase G A hy
  have sx := h.small
  have small : (A.filter (G.Adj y)).card ≤ 4 := by omega
  have sy := (rainbow hy ok h.bad small).1
  refine ⟨hy,h.free,ok,?_,small⟩
  intro E g' free ok'
  obtain ⟨hl, hw⟩ := h.best E g' free ok'
  refine ⟨hl.trans_eq eq, fun he => ?_⟩
  have hh := hw (eq.trans he)
  omega

inductive Ch (G : SimpleGraph V) (D : Finset V) (f : V → Fin 4)
    (i j : Fin 4) (u : V) : V → Prop where
  | start : u ∈ D → (f u = i ∨ f u = j) → Ch G D f i j u u
  | step {p q} : Ch G D f i j u p → q ∈ D → G.Adj p q →
      (f q = i ∨ f q = j) → Ch G D f i j u q

variable {i j k : Fin 4} {u v p q : V} {D : Finset V}

lemma Ch.mem {V : Type} {G : SimpleGraph V} {D : Finset V} {f : V → Fin 4} {u v : V}
    (h : Ch G D f i j u v) : v ∈ D ∧ (f v = i ∨ f v = j) := by
  cases h with
  | start a b => exact ⟨a,b⟩
  | step _ a _ b => exact ⟨a,b⟩

lemma Hole.switch (h : Hole G W A x f) (i j : Fin 4) (u : V) :
    ∃ g, Hole G W A x g ∧
      ∀ v, (Ch G (A.erase x) f i j u v → g v = Equiv.swap i j (f v)) ∧
        (¬ Ch G (A.erase x) f i j u v → g v = f v) := by
  classical
  let P := Ch G (A.erase x) f i j u
  let g (v : V) := if P v then Equiv.swap i j (f v) else f v
  have mixed (v w : V) (hw : w ∈ A.erase x) (vw : G.Adj v w)
      (hp : P v) (hn : ¬ P w) : Equiv.swap i j (f v) ≠ f w := by
    intro e
    apply hn
    refine .step hp hw vw ?_
    rw [← e]
    rcases hp.mem.2 with he|he <;> simp [he]
  refine ⟨g, ⟨h.inside,h.free,?_,h.best,h.small⟩,
    fun v => ⟨fun hv => if_pos hv, fun hv => if_neg hv⟩⟩
  intro v w hv hw vw
  dsimp [g]
  split_ifs with pv pw pw
  · exact (Equiv.swap i j).injective.ne (h.ok hv hw vw)
  · exact mixed v w hw vw pv pw
  · exact (mixed w v hv vw.symm pw pv).symm
  · exact h.ok hv hw vw

lemma Hole.link (h : Hole G W A x f) (hu : u ∈ A) (hv : v ∈ A)
    (xu : G.Adj x u) (xv : G.Adj x v) :
    Ch G (A.erase x) f (f u) (f v) u v := by
  by_cases eq : u = v
  · subst v
    exact .start (Finset.mem_erase.mpr ⟨xu.ne.symm,hu⟩) (.inl rfl)
  obtain ⟨g, hg, switch⟩ := h.switch (f u) (f v) u
  have gu : g u = f v := by
    rw [(switch u).1 (.start (Finset.mem_erase.mpr ⟨xu.ne.symm,hu⟩) (.inl rfl)),
      Equiv.swap_apply_left]
  by_contra hn
  exact eq (hg.uniq hu hv xu xv (gu.trans ((switch v).2 hn).symm))

lemma Hole.slide (h : Hole G W A x f) (xu : G.Adj x u)
    (hv : Ch G (A.erase x) f i j u v) :
    ∃ g, Hole G W A v g ∧ ∀ w c, c ≠ i → c ≠ j → (g w = c ↔ w ≠ x ∧ f w = c) := by
  induction hv with
  | start hu hc =>
    refine ⟨_, h.move (Finset.mem_erase.mp hu).2 xu, ?_⟩
    intro w c ci cj
    split_ifs <;> grind
  | @step p q hp hq pq hqf ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_, hg.move (Finset.mem_erase.mp hq).2 pq, ?_⟩
    intro w c ci cj
    have := he q c ci cj
    have := he w c ci cj
    have := hp.mem.2
    split_ifs <;> grind

lemma Hole.sep (h : Hole G W A x f) (xu : G.Adj x u) (xv : G.Adj x v)
    (ij : i ≠ j) (_ik : i ≠ k) (jk : j ≠ k)
    (l : Ch G (A.erase x) f j i u p) (r : Ch G (A.erase x) f i k v p) : G.Adj x p := by
  by_contra nx
  have peq : f p = i := by
    have := l.mem.2
    have := r.mem.2
    grind
  obtain ⟨g,hg,ge⟩ := h.slide xu l
  obtain ⟨t,ht,pt,te⟩ := (rainbow hg.inside hg.ok hg.bad hg.small).2.2 j
  obtain ⟨s,hs,ps,se⟩ := (rainbow hg.inside hg.ok hg.bad hg.small).2.2 i
  have other (w : V) (hw : w ∈ A) (pw : G.Adj p w) (e : g w = i ∨ g w = j) :
      w ≠ x ∧ f w = j := by
    have wx : w ≠ x := fun e => nx (e ▸ pw.symm)
    have ne : f w ≠ i := fun e' =>
      h.ok (Finset.mem_erase.mpr ⟨wx,hw⟩) l.mem.1 pw.symm (e'.trans peq.symm)
    refine ⟨wx,?_⟩
    by_contra e'
    have eq := (ge w (f w) e' ne).mpr ⟨wx,rfl⟩
    grind
  obtain ⟨g',hg',ge'⟩ := h.slide xv r
  have e₁ := (ge' t j ij.symm jk).mpr (other t ht pt (.inr te))
  have e₂ := (ge' s j ij.symm jk).mpr (other s hs ps (.inl se))
  have he := hg'.uniq ht hs pt ps (e₁.trans e₂.symm)
  exact ij (se.symm.trans (he ▸ te))

lemma Hole.clique (h : Hole G W A x f) (hu : u ∈ A) (hv : v ∈ A)
    (xu : G.Adj x u) (xv : G.Adj x v) (uv : u ≠ v) : G.Adj u v := by
  by_contra non
  have ne : f u ≠ f v := fun e => uv (h.uniq hu hv xu xv e)
  obtain ⟨k,hk⟩ :=
    spareIndex
      ({f u, f v} : Finset (Fin 4)) (lt_of_le_of_lt Finset.card_le_two (by decide))
  have uk : f u ≠ k := fun e => hk (by simp [e])
  have vk : f v ≠ k := fun e => hk (by simp [e])
  have hh := h.move hu xu
  obtain ⟨t,ht,ut,ft⟩ := (rainbow hh.inside hh.ok hh.bad hh.small).2.2 (f v)
  have tx : t ≠ x := by intro e; rw [if_pos e] at ft; exact ne ft
  rw [if_neg tx] at ft
  have ntx : ¬ G.Adj x t := fun e => non ((h.uniq ht hv e xv ft) ▸ ut)
  obtain ⟨g,hg,sw⟩ := h.switch (f u) k u
  have hu' := Finset.mem_erase.mpr ⟨xu.ne.symm,hu⟩
  have ht' := Finset.mem_erase.mpr ⟨tx,ht⟩
  have gu : g u = k := by
    rw [(sw u).1 (.start hu' (.inl rfl)), Equiv.swap_apply_left]
  have gt : g t = f v := by
    refine ((sw t).2 (fun e => ?_)).trans ft
    have := e.mem.2
    grind
  have through : Ch G (A.erase x) g (f v) (f u) v t := by
    have keep {p : V} (lp : Ch G (A.erase x) f (f v) (f u) v p) (pu : p ≠ u) :
        g p = f v ∨ g p = f u := by
      have out : ¬ Ch G (A.erase x) f (f u) k u p := by
        intro pp
        have xp := h.sep xv xu ne uk vk lp pp
        have eq : f p = f u := by
          have := pp.mem.2
          have := lp.mem.2
          grind
        exact pu (h.uniq (Finset.mem_erase.mp lp.mem.1).2 hu xp xu eq)
      rw [(sw p).2 out]
      exact lp.mem.2
    have lift {p : V} (lp : Ch G (A.erase x) f (f v) (f u) v p) :
        Ch G (A.erase x) g (f v) (f u) v t ∨
          (p ≠ u ∧ Ch G (A.erase x) g (f v) (f u) v p) := by
      induction lp with
      | start a b => exact .inr ⟨uv.symm,.start a (keep (.start a b) uv.symm)⟩
      | @step p q hp hq pq fq ih =>
        rcases ih with e|⟨_,e⟩
        · exact .inl e
        by_cases eq : q = u
        · subst q
          have fp := hp.mem.2.resolve_right (h.ok hp.mem.1 hq pq)
          have pe := Finset.mem_erase.mp hp.mem.1
          have eq' : p = t := hh.uniq pe.2 ht pq.symm ut (by simp [pe.1,tx,fp,ft])
          exact .inl (eq' ▸ e)
        exact .inr ⟨eq,.step e hq pq (keep (.step hp hq pq fq) eq)⟩
    exact (lift (h.link hv hu xv xu)).resolve_right (fun e => e.1 rfl)
  have here : Ch G (A.erase x) g (f v) k u t :=
    .step (.start hu' (.inr gu)) ht' ut (.inl gt)
  have flip {w : V} (e : Ch G (A.erase x) g (f v) (f u) v w) :
      Ch G (A.erase x) g (f u) (f v) v w := by
    induction e with
    | start a b => exact .start a b.symm
    | step _ a b c ih => exact .step ih a b c.symm
  exact ntx (hg.sep xv xu ne.symm vk uk (flip through) here)

lemma Hole.forbidden (h : Hole G W A x f) (no : G.CliqueFree 5) : False := by
  let N := A.filter (G.Adj x)
  have nx : x ∉ N := fun e => (Finset.mem_filter.mp e).2.ne rfl
  have hc : G.IsNClique 5 (insert x N) := by
    rw [isNClique_iff]
    refine ⟨?_, by rw [Finset.card_insert_of_notMem nx,
      (rainbow h.inside h.ok h.bad h.small).1]⟩
    intro u hu v hv uv
    simp only [Finset.mem_coe,N,Finset.mem_insert,Finset.mem_filter] at hu hv
    rcases hu with rfl|⟨hu,xu⟩ <;> rcases hv with rfl|⟨hv,xv⟩
    · exact (uv rfl).elim
    · exact xv
    · exact xu.symm
    · exact h.clique hu hv xu xv uv
  exact hc.not_cliqueFree no

lemma representatives (X : Finset V) (good : Good G D f)
    (free : ∀ v ∈ D, ¬ W v) (best : Best G W D)
    (xd : ∀ x ∈ X, x ∉ D ∧ ¬ W x)
    (indep : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (i : Fin 4) : ∃ s : X → V, Function.Injective s ∧ ∀ x, G.Adj x.val (s x) ∧ f (s x) = i := by
  classical
  let N (x : X) := D.filter (fun v => G.Adj x.val v ∧ f v = i)
  have matchable (S : Finset X) : S.card ≤ (S.biUnion N).card := by
    let B := S.image (fun x => x.val)
    let T := S.biUnion N
    let E := D \ T
    let g (v : V) := if v ∈ B then i else f v
    have bX : B ⊆ X := by
      intro u hu
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      exact x.property
    have dis : Disjoint E B := by
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      exact (xd x (bX hxb)).1 (Finset.mem_sdiff.mp hx).1
    have mixed (u v : V) (hu : u ∈ B) (hv : v ∈ E) (uv : G.Adj u v) : g u ≠ g v := by
      rw [show g u = i from if_pos hu,
        show g v = f v from if_neg (Finset.disjoint_left.mp dis hv)]
      intro e
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hd,ht⟩ := Finset.mem_sdiff.mp hv
      exact ht (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hd,uv,e.symm⟩⟩)
    have ag : Good G (E ∪ B) g := by
      intro u v hu hv uv
      rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
      · rw [show g u = f u from if_neg (Finset.disjoint_left.mp dis hu),
          show g v = f v from if_neg (Finset.disjoint_left.mp dis hv)]
        exact good (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 uv
      · exact (mixed _ _ hv hu uv.symm).symm
      · exact mixed _ _ hu hv uv
      · exact (indep u (bX hu) v (bX hv) uv).elim
    have af : ∀ v ∈ E ∪ B, ¬W v := by
      intro v hv
      rcases Finset.mem_union.mp hv with e|e
      · exact free v (Finset.mem_sdiff.mp e).1
      · exact (xd v (bX e)).2
    have h₁ := (best _ g af ag).1
    have hb : B.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [Finset.card_union_of_disjoint dis, hb] at h₁
    have h₂ : D.card - T.card ≤ E.card := Finset.le_card_sdiff _ _
    change S.card ≤ T.card
    omega
  obtain ⟨s,hs,hN⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp matchable
  exact ⟨s,hs,fun x => (Finset.mem_filter.mp (hN x)).2⟩

end Root
open Root

theorem roots {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ v, G.degree v ≤ 5) (no : G.CliqueFree 5)
    (W : V → Prop) :
    ∃ (X : Finset V) (f : V → Fin 4) (R : V → Finset V),
      (∀ x ∈ X, ¬ W x) ∧ (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X ∧ ¬ W y) ∧
      (∀ u v, u ∉ X → v ∉ X → ¬ W u → ¬ W v → G.Adj u v → f u ≠ f v) ∧
      (∀ x ∈ X, R x ⊆ G.neighborFinset x ∧ 4 ≤ (R x).card) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ R x, z ∈ R y → x = y) := by
  classical
  let U := Finset.univ.filter (fun D : Finset V => (∀ v ∈ D, ¬ W v) ∧
    ∃ f : V → Fin 4, Good G D f)
  have ue : (∅ : Finset V) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun _ => 0,
      by intro u v h; exact (Finset.notMem_empty u h).elim⟩
  obtain ⟨B,hB,max⟩ := Finset.exists_max_image U Finset.card ⟨∅,ue⟩
  obtain ⟨D,hD,min⟩ := Finset.exists_min_image (U.filter (fun S => S.card = B.card))
    (wt G) ⟨B,Finset.mem_filter.mpr ⟨hB,rfl⟩⟩
  obtain ⟨hD,de⟩ := Finset.mem_filter.mp hD
  obtain ⟨free,f,good⟩ := (Finset.mem_filter.mp hD).2
  have best : Best G W D := by
    intro E g hE hg
    have e : E ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE,g,hg⟩
    exact ⟨(max _ e).trans_eq de.symm, fun eq =>
      min _ (Finset.mem_filter.mpr ⟨e,eq.symm.trans de⟩)⟩
  let X := Finset.univ.filter (fun v => v ∉ D ∧ ¬ W v)
  have xd (x : V) (h : x ∈ X) : x ∉ D ∧ ¬ W x := (Finset.mem_filter.mp h).2
  have near (x : V) (hx : x ∈ X) (y : V) (xy : G.Adj x y) : y ∈ D := by
    by_contra ny
    let A := insert x D
    have eq : A.erase x = D := Finset.erase_insert (xd _ hx).1
    have hy : y ∉ A := fun h => ny ((Finset.mem_insert.mp h).resolve_left xy.ne.symm)
    have sub : A.filter (G.Adj x) ⊆ (G.neighborFinset x).erase y := by
      intro u hu
      obtain ⟨ha,hxu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨fun e => hy (e ▸ ha), (G.mem_neighborFinset _ _).mpr hxu⟩
    have hs := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr xy),
      card_neighborFinset_eq_degree] at hs
    have hh : Hole G W A x f := by
      refine ⟨Finset.mem_insert_self _ _,?_,by rwa [eq],by rwa [eq],by have := reg x; omega⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|h
      · exact (xd _ hx).2
      · exact free _ h
    exact hh.forbidden no
  have ind : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y :=
    fun x hx y hy e => (xd _ hy).1 (near x hx y e)
  choose s hs sg using representatives X good free best xd ind
  let T (x : X) := Finset.univ.image (fun i => s i x)
  let R (x : V) := if h : x ∈ X then T ⟨x,h⟩ else ∅
  have din (v : V) (h : v ∉ X) (e : ¬ W v) : v ∈ D := by
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,e⟩)
  refine ⟨X,f,R,fun x hx => (xd x hx).2,?_,?_,?_,?_⟩
  · intro x hx y xy
    exact ⟨fun hy => ind x hx y hy xy, free _ (near x hx y xy)⟩
  · exact fun u v hu hv eu ev uv => good (din _ hu eu) (din _ hv ev) uv
  · intro x hx
    have eq : R x = T ⟨x,hx⟩ := dif_pos hx
    rw [eq]
    constructor
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (G.mem_neighborFinset _ _).mpr (sg i ⟨x,hx⟩).1
    · unfold T
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i j e
      exact (sg i ⟨x,hx⟩).2.symm.trans ((congrArg f e).trans (sg j ⟨x,hx⟩).2)
  · intro x hx y hy z hz hw
    have ex : R x = T ⟨x,hx⟩ := dif_pos hx
    have ey : R y = T ⟨y,hy⟩ := dif_pos hy
    rw [ex] at hz
    rw [ey] at hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hw
    have ij : j = i := (sg j ⟨y,hy⟩).2.symm.trans ((congrArg f e).trans (sg i ⟨x,hx⟩).2)
    subst j
    exact congrArg Subtype.val (hs i e.symm)

theorem order {V : Type} [Fintype V] [DecidableEq V] (G Q : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (_sub : Q ≤ G)
    (X : Finset V) (dq : ∀ x ∈ X, Q.degree x ≤ 2) (R : V → Finset V)
    (rep : ∀ x ∈ X, R x ⊆ G.neighborFinset x ∧ 3 ≤ (R x).card)
    (uniq : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ R x, z ∈ R y → x = y) :
    ∃ (t : V → V) (r : V → ℕ), (∀ x ∈ X, t x ∈ R x ∧ ¬Q.Adj x (t x)) ∧
      (∀ x ∈ X, ∀ y ∈ X, Q.Adj y (t x) → r y < r x) ∧ Set.InjOn r ↑X := by
  classical
  induction X using Finset.strongInduction with
  | H U ih =>
    by_cases empty : U = ∅
    · subst U
      exact ⟨id, fun _ => 0, by simp⟩
    have dis : (U : Set V).PairwiseDisjoint R := by
      intro u hu v hv uv
      exact Finset.disjoint_left.mpr (fun {z} h k => uv (uniq _ hu _ hv z h k))
    have large : U.card * 3 ≤ (U.biUnion R).card := by
      rw [Finset.card_biUnion dis]
      have h := Finset.sum_le_sum (s := U) (fun x hx => (rep _ hx).2)
      simpa only [Finset.sum_const,smul_eq_mul] using h
    have small := Finset.card_biUnion_le_card_mul U (fun v => Q.neighborFinset v) 2
      (fun x hx => by rw [card_neighborFinset_eq_degree]; exact dq _ hx)
    have fail : ¬ U.biUnion R ⊆ U.biUnion (fun v => Q.neighborFinset v) := by
      intro h
      have := Finset.card_le_card h
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨z,hz,nz⟩ := Finset.not_subset.mp fail
    obtain ⟨a,ha,haz⟩ := Finset.mem_biUnion.mp hz
    have na (y : V) (hy : y ∈ U) : ¬ Q.Adj y z :=
      fun e => nz (Finset.mem_biUnion.mpr ⟨y,hy,(Q.mem_neighborFinset y z).mpr e⟩)
    have ss := Finset.erase_ssubset ha
    obtain ⟨t,r,tok,lt,inj⟩ := ih (U.erase a) ss (fun x hx => dq _ (ss.1 hx))
      (fun x hx => rep x (ss.1 hx))
      (fun x hx y hy => uniq x (ss.1 hx) y (ss.1 hy))
    refine ⟨fun x => if x = a then z else t x, fun x => if x = a then 0 else r x + 1,
      ?_, ?_, ?_⟩
    · intro x hx
      by_cases e : x = a
      · subst x
        simp [haz,na a ha]
      · simpa only [if_neg e] using tok x (Finset.mem_erase.mpr ⟨e,hx⟩)
    · intro x hx y hy e
      dsimp only at e ⊢
      by_cases xa : x = a
      · rw [if_pos xa] at e
        exact (na _ hy e).elim
      rw [if_neg xa] at e ⊢
      by_cases ya : y = a
      · rw [if_pos ya]; exact Nat.succ_pos _
      rw [if_neg ya]
      exact Nat.succ_lt_succ (lt x (Finset.mem_erase.mpr ⟨xa,hx⟩)
        y (Finset.mem_erase.mpr ⟨ya,hy⟩) e)
    · intro x hx y hy e
      dsimp only at e
      by_cases xa : x = a
      · subst x
        by_cases ya : y = a
        · exact ya.symm
        · simp [ya] at e
      by_cases ya : y = a
      · subst y; simp [xa] at e
      rw [if_neg xa,if_neg ya] at e
      exact inj (Finset.mem_erase.mpr ⟨xa,hx⟩) (Finset.mem_erase.mpr ⟨ya,hy⟩)
        (Nat.succ.inj e)

end Astra

/- Generalized palette assembly adapted from the cited proof, with arbitrary
   tail colors and no missed matching vertices to treat. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f41fe6a0e31260854c07b636047cfe0fe6a3153/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R2.H3.lean (via LTS Wiki)
namespace Astra
open SimpleGraph
namespace Palettes
abbrev Ink (α : Type) := Fin 4 ⊕ α
variable {V α : Type} [DecidableEq V] {G Q : SimpleGraph V} [DecidableRel Q.Adj]
    (X : Finset V) (t : V → V) (m : V → V → α)
    (f h : V → Fin 4) (e : V → V → Fin 4)

def vertex (u : V) : Ink α :=
  if u ∈ X then .inr (m u (t u))
  else .inl (f u)

def arc (Q : SimpleGraph V) [DecidableRel Q.Adj] (u v : V) : Ink α :=
  if Q.Adj u v then .inl (e u v)
  else if u ∈ X ∧ v = t u then .inl (h u)
  else if v ∈ X ∧ u = t v then .inl (h v)
  else .inr (m u v)

lemma vertex_ne (roots : ∀ u ∈ X, ∀ v, G.Adj u v → v ∉ X)
    (proper : ∀ u v, u ∉ X → v ∉ X → G.Adj u v → f u ≠ f v)
    {u v : V} (uv : G.Adj u v) :
    vertex X t m f u ≠ vertex X t m f v := by
  by_cases hu : u ∈ X
  · simp [vertex,hu,roots _ hu _ uv]
  by_cases hv : v ∈ X
  · simp [vertex,hu,hv]
  simp [vertex,hu,hv,proper u v hu hv uv]

lemma arc_symm (tm : ∀ u ∈ X, t u ∉ X) (sm : ∀ u v, m u v = m v u)
    (se : ∀ u v, e u v = e v u) (u v : V) :
    arc X t m h e Q u v = arc X t m h e Q v u := by
  by_cases adj : Q.Adj u v
  · simp only [arc, if_pos adj, if_pos adj.symm, se u v]
  have na : ¬ Q.Adj v u := fun eq => adj eq.symm
  simp only [arc, if_neg adj, if_neg na, sm u v]
  by_cases hu : u ∈ X ∧ v = t u
  · have hv : v ∉ X := hu.2.symm ▸ tm u hu.1
    rw [if_pos hu,if_neg (show ¬(v ∈ X ∧ u = t v) from fun e => hv e.1),if_pos hu]
  · simp [hu]

lemma point_arc (roots : ∀ u ∈ X, ∀ v, G.Adj u v → v ∉ X)
    (site : ∀ x ∈ X, G.Adj x (t x) ∧ ¬ Q.Adj x (t x))
    (minj : ∀ u v z, G.Adj u v → ¬ Q.Adj u v → G.Adj u z → ¬ Q.Adj u z →
      m u v = m u z → v = z)
    (he : ∀ x ∈ X, h x ≠ f (t x))
    (pe : ∀ u v, Q.Adj u v → u ∉ X → f u ≠ e u v)
    {u v : V} (uv : G.Adj u v) :
    vertex X t m f u ≠ arc X t m h e Q u v := by
  by_cases hu : u ∈ X
  · have hv := roots u hu v uv
    by_cases q : Q.Adj u v
    · simp [vertex,arc,hu,q]
    by_cases eq : v = t u
    · subst v
      simp [vertex,arc,hu,q]
    have ne : m u (t u) ≠ m u v := fun em =>
      eq (minj u _ _ (site u hu).1 (site u hu).2 uv q em).symm
    simp [vertex,arc,hu,hv,q,eq,ne]
  by_cases q : Q.Adj u v
  · simp [vertex,arc,hu,q,pe u v q hu]
  by_cases hv : v ∈ X ∧ u = t v
  · have ne : f u ≠ h v := by rw [hv.2]; exact (he v hv.1).symm
    simp only [vertex,arc,if_neg q,if_pos hv,hu,false_and,if_false]
    exact fun eq => ne (Sum.inl.inj eq)
  simp [vertex,arc,hu,q,hv]

lemma arc_inj (tm : ∀ u ∈ X, t u ∉ X)
    (ti : Set.InjOn t ↑X)
    (minj : ∀ u v z, G.Adj u v → ¬ Q.Adj u v → G.Adj u z → ¬ Q.Adj u z →
      m u v = m u z → v = z)
    (eij : ∀ u v z, Q.Adj u v → Q.Adj u z → v ≠ z → e u v ≠ e u z)
    (he : ∀ x ∈ X, ∀ y, Q.Adj (t x) y → h x ≠ e (t x) y)
    (root : ∀ x ∈ X, ∀ y, Q.Adj x y → h x ≠ e x y)
    (u v z : V) (uv : G.Adj u v) (uz : G.Adj u z) (vz : v ≠ z) :
    arc X t m h e Q u v ≠ arc X t m h e Q u z := by
  have qn (y w : V) (qy : Q.Adj u y) (nw : ¬ Q.Adj u w) :
      arc X t m h e Q u w ≠ arc X t m h e Q u y := by
    simp only [arc, if_neg nw, if_pos qy]
    split_ifs with p r
    · exact fun eq => root u p.1 y qy (Sum.inl.inj eq)
    · exact fun eq => he w r.1 y (r.2 ▸ qy) (by rw [← r.2]; exact Sum.inl.inj eq)
    · simp
  by_cases qv : Q.Adj u v
  · by_cases qz : Q.Adj u z
    · simp [arc,qv,qz,eij _ _ _ qv qz vz]
    · exact (qn _ _ qv qz).symm
  by_cases qz : Q.Adj u z
  · exact qn _ _ qz qv
  by_cases hu : u ∈ X
  · have out (x : V) : ¬(x ∈ X ∧ u = t x) :=
      fun eq => tm _ eq.1 (eq.2 ▸ hu)
    simp only [arc, if_neg qv, if_neg qz,if_neg (out v),if_neg (out z),hu,true_and]
    split_ifs with a b
    · exact (vz (a.trans b.symm)).elim
    · simp
    · simp
    · exact fun eq => vz (minj _ _ _ uv qv uz qz (Sum.inr.inj eq))
  simp only [arc, if_neg qv, if_neg qz,hu,false_and,if_false]
  split_ifs with a b
  · exact (vz (ti a.1 b.1 (a.2.symm.trans b.2))).elim
  · simp
  · simp
  · exact fun eq => vz (minj _ _ _ uv qv uz qz (Sum.inr.inj eq))

end Palettes

end Astra

namespace MatchingPalette
open SimpleGraph Finset

variable {V α : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Symmetric pair version of a total coloring. -/
def Total (G : SimpleGraph V) (v : V → α) (e : V → V → α) : Prop :=
    (∀ i j, e i j = e j i) ∧
    (∀ x y, G.Adj x y → v x ≠ v y ∧ v x ≠ e x y) ∧
    (∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → e x y ≠ e x z)

/-- The three-neighbor packing criterion. Keep the four colors outside
the independent set. Release just one tail edge per marked vertex,
transferring its old color to that vertex. All remaining tail edges
stay fixed, with no bound on the number of tail colors. -/
theorem extend [Inhabited α] (c : G.lineGraph.Coloring (Bool ⊕ α))
    (X : Finset V) (f : V → Fin 4) (R : V → Finset V)
    (ind : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X)
    (proper : ∀ x y, x ∉ X → y ∉ X → G.Adj x y → f x ≠ f y)
    (rep : ∀ x ∈ X, R x ⊆ G.neighborFinset x ∧ 3 ≤ (R x).card)
    (uniq : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ R x, z ∈ R y → x = y) :
    ∃ (v : V → Fin 4 ⊕ α) (e : V → V → Fin 4 ⊕ α) (t : V → V),
      Total G v e ∧ (∀ x, x ∉ X → v x = .inl (f x)) ∧
      Set.InjOn t ↑X ∧ (∀ x ∈ X, t x ∈ R x ∧ t x ∉ X ∧ ∃ h : G.Adj x (t x),
        ∃ i, c (edgeOf h) = .inr i ∧ v x = .inr i ∧ ∃ j, e x (t x) = .inl j) ∧
      ∀ x y (h : G.Adj x y) i, c (edgeOf h) = .inr i →
        (x ∈ X ∧ y = t x) ∨ (y ∈ X ∧ x = t y) ∨ e x y = .inr i := by
  classical
  obtain ⟨Q,m,σ,side,sub,flip,arcs,one,sm,mi,left,col⟩ := splitOff G c
  obtain ⟨t,r,tok,lt,_⟩ := Astra.order G Q sub X (fun x _ => twoBound Q σ arcs x) R rep uniq
  have ti : Set.InjOn t ↑X := fun x hx y hy e =>
    uniq _ hx _ hy _ (tok _ hx).1 (e.symm ▸ (tok _ hy).1)
  have site (x : V) (hx : x ∈ X) : G.Adj x (t x) ∧ ¬ Q.Adj x (t x) :=
    ⟨(G.mem_neighborFinset _ _).mp ((rep _ hx).1 (tok _ hx).1), (tok _ hx).2⟩
  have tm (x : V) (hx : x ∈ X) := ind x hx _ (site x hx).1
  obtain ⟨h,e,es,ei,pe,he,rx,rt⟩ := paint Q σ side flip arcs one X t f tm ti
    (fun x hx y hy xy => ind x hx y (sub xy) hy) r lt
  let v := Astra.Palettes.vertex X t m f
  let a := Astra.Palettes.arc X t m h e Q
  refine ⟨v,a,t,⟨Astra.Palettes.arc_symm X t m h e tm sm es,
    fun _ _ uv => ⟨Astra.Palettes.vertex_ne X t m f ind proper uv,
      Astra.Palettes.point_arc X t m f h e ind site mi he pe uv⟩,
    Astra.Palettes.arc_inj X t m h e tm ti mi ei rt rx⟩,?_,ti,?_,?_⟩
  · exact fun x hx => if_neg hx
  · intro x hx
    obtain ⟨ad,nq⟩ := site x hx
    refine ⟨(tok _ hx).1,tm _ hx,ad,?_⟩
    cases hc : c (edgeOf ad) with
    | inl k => exact (nq (left _ _ ad _ hc)).elim
    | inr i =>
      obtain ⟨_,eq⟩ := col _ _ ad _ hc
      exact ⟨i,rfl,by simp [v,Astra.Palettes.vertex,hx,eq],
        h x,by simp [a,Astra.Palettes.arc,nq,hx]⟩
  · intro x y adj i hc
    obtain ⟨nq,eq⟩ := col _ _ adj _ hc
    by_cases first : x ∈ X ∧ y = t x
    · exact .inl first
    by_cases second : y ∈ X ∧ x = t y
    · exact .inr (.inl second)
    exact .inr (.inr (by simp [a,Astra.Palettes.arc,nq,first,second,eq]))

end MatchingPalette

namespace MatchingPalette
open SimpleGraph Finset

variable {V α : Type} [Fintype V] {G : SimpleGraph V}

/-- Two arbitrarily chosen matching classes can be recolored around a
prescribed proper four-coloring while every other edge retains its color. -/
theorem keep [Inhabited α] (c : G.lineGraph.Coloring (Bool ⊕ α))
    (f : G.Coloring (Fin 4)) :
    ∃ e : V → V → (Fin 4 ⊕ α), Total G (fun x => .inl (f x)) e ∧
      ∀ x y (h : G.Adj x y) i, c (edgeOf h) = .inr i → e x y = .inr i := by
  classical
  obtain ⟨v,e,t,ht,hv,_,_,he⟩ := extend c ∅ f (fun _ => ∅) (by simp)
    (fun x y _ _ h => f.valid h) (by simp) (by simp)
  have eq : v = fun x => .inl (f x) := funext fun x => hv x (notMem_empty _)
  refine ⟨e,eq ▸ ht,fun x y h i hi => ?_⟩
  simpa using he x y h i hi

/-- In a graph of maximum degree at most five without a five-clique,
at most |V|/5 disjoint extra edges need to be recolored. -/
theorem sparse [Inhabited α] [DecidableRel G.Adj]
    (c : G.lineGraph.Coloring (Bool ⊕ α)) (dg : ∀ v, G.degree v ≤ 5) (free : G.CliqueFree 5) :
    ∃ (v : V → Fin 4 ⊕ α) (e : V → V → Fin 4 ⊕ α) (X : Finset V) (t : V → V),
      Total G v e ∧ 5 * X.card ≤ Fintype.card V ∧ Set.InjOn t ↑X ∧
      (∀ x ∈ X, t x ∉ X ∧ ∃ h : G.Adj x (t x), ∃ i,
        c (edgeOf h) = .inr i ∧ v x = .inr i ∧ ∃ j, e x (t x) = .inl j) ∧
      ∀ x y (h : G.Adj x y) i, c (edgeOf h) = .inr i →
        (x ∈ X ∧ y = t x) ∨ (y ∈ X ∧ x = t y) ∨ e x y = .inr i := by
  classical
  obtain ⟨X,f,R,_,ind,proper,rep,uniq⟩ := Astra.roots G dg free (fun _ => False)
  obtain ⟨v,e,t,ht,_,ti,sites,rest⟩ := extend c X f R
    (fun x hx y h => (ind x hx y h).1) (fun x y nx ny => proper x y nx ny id id)
    (fun x hx => ⟨(rep x hx).1,le_trans (by decide : 3 ≤ 4) (rep x hx).2⟩) uniq
  refine ⟨v,e,X,t,ht,?_,ti,fun x hx => (sites x hx).2,rest⟩
  have dis : (X : Set V).PairwiseDisjoint R := fun x hx y hy ne =>
    disjoint_left.mpr fun z h k => ne (uniq _ hx _ hy _ h k)
  have large : X.card * 4 ≤ (X.biUnion R).card := by
    rw [card_biUnion dis]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := X) fun x hx => (rep x hx).2)
  have clear : Disjoint X (X.biUnion R) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨y,hy,hx'⟩ := mem_biUnion.mp h
    exact (ind _ hy _ ((G.mem_neighborFinset _ _).mp ((rep _ hy).1 hx'))).1 hx
  have count := card_le_univ (X ∪ X.biUnion R)
  rw [card_union_of_disjoint clear] at count
  omega

end MatchingPalette

/- The finite tables, boundary argument and five-clique filling lemma
   in the following section come from the proof cited below. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f41fe6a0e31260854c07b636047cfe0fe6a3153/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R2.H3.lean (via LTS Wiki)
/- Filling a clique of order five subject to one boundary edge per vertex. -/

namespace Astra
namespace CliqueFive

abbrev Table := Fin 5 → Fin 5 → Fin 7

def Good (b : Fin 5 → Fin 7) (c : Table) : Prop :=
  (∀ i j, c i j = c j i) ∧
  (∀ i j, c i j ≠ b i) ∧
  (∀ i j, i ≠ j → c i i ≠ c j j) ∧
  (∀ i j k, j ≠ k → c i j ≠ c i k)

def Family (b : Fin 5 → Fin 7) : Prop :=
  ∃ C : Fin 6 → Table, (∀ a, Good b (C a)) ∧
    (∀ i a d, a ≠ d → C a i i ≠ C d i i)

lemma pick {b : Fin 5 → Fin 7} (h : Family b) (n : Fin 5 → Fin 7) :
    ∃ c, Good b c ∧ ∀ i, c i i ≠ n i := by
  obtain ⟨C,hc,hi⟩ := h
  by_contra h
  have bad (a : Fin 6) : ∃ i, C a i i = n i := by
    by_contra hn
    exact h ⟨_, hc a, not_exists.mp hn⟩
  choose r hr using bad
  have inj : Function.Injective r := by
    intro a d had
    by_contra hne
    apply hi (r d) _ _ hne
    have e := hr a
    rw [had] at e
    exact e.trans (hr d).symm
  have := Fintype.card_le_of_injective _ inj
  simp at this

lemma same {a b : Fin 5 → Fin 7} (he : ∀ i j, a i = a j ↔ b i = b j) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, σ (a i) = b i := by
  have lift (x : Set.range a) : ∃ i, a i = x.val := x.property
  choose r hr using lift
  have inj : Function.Injective (fun x => b (r x)) := by
    intro x y h
    exact Subtype.ext ((hr x).symm.trans (((he _ _).mpr h).trans (hr y)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : Set.range a => x.val) _ Subtype.val_injective inj
  refine ⟨σ, fun i => ?_⟩
  let x : Set.range a := ⟨a i, i, rfl⟩
  exact (hσ x).trans ((he _ _).mp (hr x))

lemma liftFamily {a b : Fin 5 → Fin 7} (h : Family a)
    (he : ∀ i j, a i = a j ↔ b i = b j) : Family b := by
  obtain ⟨σ,hs⟩ := same he
  obtain ⟨C,hc,hi⟩ := h
  refine ⟨fun d i j => σ (C d i j), fun d => ?_, fun i a d h => σ.injective.ne (hi i a d h)⟩
  obtain ⟨sym,av,vert,edge⟩ := hc d
  exact ⟨fun i j => congrArg σ (sym i j), fun i j => by
    rw [← hs]
    exact σ.injective.ne (av i j), fun i j h => σ.injective.ne (vert i j h),
    fun i j k h => σ.injective.ne (edge i j k h)⟩

-- A symmetric table is determined by its fifteen entries on and below
-- the diagonal. Read rows of lengths 1 through 5 from the units digit up.
def tri (N : ℕ) (i j : Fin 5) : Fin 7 :=
  let m := max i.val j.val
  Fin.ofNat 7 (N / 10 ^ (m * (m+1) / 2 + min i.val j.val) % 10)

lemma tables (b : Fin 5 → Fin 7) (N : Fin 6 → ℕ)
    (valid : (∀ a, Good b (tri (N a))) ∧
      ∀ i a d, a ≠ d → tri (N a) i i ≠ tri (N d) i i) : Family b :=
  ⟨fun a => tri (N a),valid⟩

-- Up to permutations of colours and vertices only the partition of five matters.
lemma family0 : Family ![0,0,0,0,0] :=
  tables _ ![521644615342231,613453654421132,134656124532413,
    243655123642314,316242543132615,461251532243516] (by unfold Good; decide +kernel)

lemma family1 : Family ![0,1,1,1,1] :=
  tables _ ![426353054243021,634255206053342,520366305452243,
    245360265603524,25364653304625,302652634503426] (by unfold Good; decide +kernel)

lemma family2 : Family ![0,0,1,1,1] :=
  tables _ ![403653654042231,632455026354132,543266032254413,
    260450423632514,365242043432615,63544023542316] (by unfold Good; decide +kernel)

lemma family3 : Family ![0,1,2,2,2] :=
  tables _ ![561434035354021,645031356061342,403566435501243,
    164350543601524,15433654401625,306545431103426] (by unfold Good; decide +kernel)

lemma family5 : Family ![0,1,1,2,2] :=
  tables _ ![416353054243021,604535361025342,540366301452243,
    164350541603524,56434031354625,304511634503426] (by unfold Good; decide +kernel)

lemma family7 : Family ![0,1,2,3,3] :=
  tables _ ![410622645354031,641255601053342,541026051435243,
    125460465601524,26544501143625,204651654501426] (by unfold Good; decide +kernel)

lemma family15 : Family ![0,1,2,3,4] :=
  tables _ ![510632645354021,625031456061342,13566405561423,
    163055042651234,205364651103625,316050564431526] (by unfold Good; decide +kernel)

def run (g : Fin 4 → Bool) (i j : Fin 5) : Prop :=
  ∀ k : Fin 4, min i j ≤ k.castSucc → k.succ ≤ max i j → g k = true

lemma runs (b : Fin 5 → Fin 7) (hb : Monotone b) (g : Fin 4 → Bool)
    (hg : ∀ k, g k = decide (b k.castSucc = b k.succ)) (i j : Fin 5) :
    run g i j ↔ b i = b j := by
  have ordered (x y : Fin 5) (xy : x ≤ y) :
      (∀ k : Fin 4, x ≤ k.castSucc → k.succ ≤ y → g k = true) ↔ b x = b y := by
    simp only [hg,decide_eq_true_eq]
    constructor
    · induction y using Fin.induction with
      | zero => exact fun _ => congrArg b (by omega)
      | succ k ih =>
        intro h
        rcases xy.eq_or_lt with e | e
        · exact congrArg b e
        have lt : x ≤ k.castSucc := Nat.le_of_lt_succ e
        exact (ih lt fun r hr hr' => h r hr (hr'.trans k.castSucc_le_succ)).trans (h k lt le_rfl)
    · exact fun h k l r => le_antisymm (hb k.castSucc_le_succ) (by
        exact (hb r).trans (h.ge.trans (hb l)))
  unfold run
  rw [ordered _ _ min_le_max]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,eq_comm]

lemma sorted (b : Fin 5 → Fin 7) (hb : Monotone b) : Family b := by
  let g (k : Fin 4) := decide (b k.castSucc = b k.succ)
  have hr := runs b hb g (fun _ => rfl)
  obtain ⟨w,x,y,z,h⟩ : ∃ w x y z, g = ![w,x,y,z] :=
    ⟨g 0,g 1,g 2,g 3,by funext i; fin_cases i <;> rfl⟩
  rw [h] at hr
  have useCase {a : Fin 5 → Fin 7} (f : Family a) (p : Fin 5 → Fin 5)
      (t : (∀ i j, p i = p j → i = j) ∧
        ∀ i j, a (p i) = a (p j) ↔ run ![w,x,y,z] i j) : Family b := by
    have hp : Function.Injective p := fun i j => t.1 i j
    refine liftFamily (a := a ∘ p) ?_ (fun i j => (t.2 i j).trans (hr i j))
    obtain ⟨C,hc,hi⟩ := f
    refine ⟨fun d i j => C d (p i) (p j), fun d => ?_, fun i => hi (p i)⟩
    obtain ⟨sym,av,vert,edge⟩ := hc d
    exact ⟨fun _ _ => sym _ _, fun _ _ => av _ _,
      fun _ _ e => vert _ _ (hp.ne e), fun _ _ _ e => edge _ _ _ (hp.ne e)⟩
  cases z <;> cases y <;> cases x <;> cases w
  · exact useCase family15 ![0,1,2,3,4] (by unfold run; decide +kernel)
  · exact useCase family7 ![3,4,0,1,2] (by unfold run; decide +kernel)
  · exact useCase family7 ![0,3,4,1,2] (by unfold run; decide +kernel)
  · exact useCase family3 ![2,3,4,0,1] (by unfold run; decide +kernel)
  · exact useCase family7 ![0,1,3,4,2] (by unfold run; decide +kernel)
  · exact useCase family5 ![1,2,3,4,0] (by unfold run; decide +kernel)
  · exact useCase family3 ![0,2,3,4,1] (by unfold run; decide +kernel)
  · exact useCase family1 ![1,2,3,4,0] (by unfold run; decide +kernel)
  · exact useCase family7 ![0,1,2,3,4] (by unfold run; decide +kernel)
  · exact useCase family5 ![1,2,0,3,4] (by unfold run; decide +kernel)
  · exact useCase family5 ![0,1,2,3,4] (by unfold run; decide +kernel)
  · exact useCase family2 ![2,3,4,0,1] (by unfold run; decide +kernel)
  · exact useCase family3 ![0,1,2,3,4] (by unfold run; decide +kernel)
  · exact useCase family2 ![0,1,2,3,4] (by unfold run; decide +kernel)
  · exact useCase family1 ![0,1,2,3,4] (by unfold run; decide +kernel)
  · exact useCase family0 ![0,1,2,3,4] (by unfold run; decide +kernel)

lemma arbitrary (b : Fin 5 → Fin 7) : Family b := by
  let σ := Tuple.sort b
  obtain ⟨C,hc,hi⟩ := sorted (b ∘ σ) (Tuple.monotone_sort b)
  refine ⟨fun d i j => C d (σ.symm i) (σ.symm j), fun d => ?_,
    fun i a d h => hi _ _ _ h⟩
  obtain ⟨sym,av,vert,edge⟩ := hc d
  exact ⟨fun _ _ => sym _ _, fun i j => by
    simpa using av (σ.symm i) (σ.symm j), fun _ _ h => vert _ _ (σ.symm.injective.ne h),
    fun _ _ _ h => edge _ _ _ (σ.symm.injective.ne h)⟩

end CliqueFive

theorem five (b n : Fin 5 → Fin 7) :
    ∃ v : Fin 5 → Fin 7, ∃ e : Fin 5 → Fin 5 → Fin 7,
      (∀ i, v i ≠ b i ∧ v i ≠ n i) ∧ (∀ i j, e i j = e j i) ∧
      (∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ e i j ∧ b i ≠ e i j) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → e i j ≠ e i k) := by
  obtain ⟨c,⟨hs,ha,hv,he⟩,hn⟩ := CliqueFive.pick (CliqueFive.arbitrary b) n
  exact ⟨fun i => c i i, c, fun i => ⟨ha i i, hn i⟩, hs,
    fun i j hij => ⟨hv i j hij, he i i j hij, (ha i j).symm⟩,
    fun i j k _ _ => he i j k⟩

end Astra

namespace Astra
open SimpleGraph

def Col {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v : V → Fin 7, ∃ e : V → V → Fin 7,
    (∀ i j, e i j = e j i) ∧
    (∀ u v', G.Adj u v' → v u ≠ v v' ∧ v u ≠ e u v') ∧
    (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e u v ≠ e u w)

namespace CliqueFive
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V}

lemma boundaryUnique (dg : ∀ v, G.degree v ≤ 5) (hK : G.IsNClique 5 K)
    {x y z : V} (hx : x ∈ K) (hy : y ∉ K) (hz : z ∉ K)
    (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra hne
  have hsub : insert y (insert z (K.erase x)) ⊆ G.neighborFinset x := by
    intro u hu
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_erase] at hu
    rcases hu with rfl | rfl | ⟨h,h'⟩
    · exact xy
    · exact xz
    · exact hK.isClique hx h' h.symm
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne,hy]),
    Finset.card_insert_of_notMem (by simp [hz]), Finset.card_erase_of_mem hx,
    hK.card_eq, card_neighborFinset_eq_degree] at h
  have := dg x
  omega

lemma boundary (dg : ∀ v, G.degree v ≤ 5) (hK : G.IsNClique 5 K)
    (v : V → Fin 7) (e : V → V → Fin 7) (x : V) :
    ∃ b n : Fin 7, x ∈ K → ∀ y, y ∉ K → G.Adj x y → e x y = b ∧ v y = n := by
  by_cases h : ∃ y, y ∉ K ∧ G.Adj x y
  · obtain ⟨y,hy,xy⟩ := h
    refine ⟨e x y,v y,fun hx z hz xz => ?_⟩
    rw [boundaryUnique dg hK hx hz hy xz xy]
    exact ⟨rfl,rfl⟩
  · exact ⟨0,0,fun _ y hy xy => (h ⟨y,hy,xy⟩).elim⟩

/-- Remove exactly the ten internal edges, keeping all boundary colours. -/
lemma fill (dg : ∀ v, G.degree v ≤ 5) (hK : G.IsNClique 5 K)
    (ih : ∀ H < G, Col H) : Col G := by
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ¬(x ∈ K ∧ y ∈ K)
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 k.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let r : K ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hK.card_eq])
  let pt (i : Fin 5) : V := (r.symm i).val
  let ix (x : V) := if hx : x ∈ K then r ⟨x,hx⟩ else 0
  have mem (i) : pt i ∈ K := (r.symm i).property
  have rect (x) (h : x ∈ K) : pt (ix x) = x := by simp [ix, h, pt]
  have sep {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) : ix x ≠ ix y :=
    fun h => hne ((rect x hx).symm.trans ((congrArg pt h).trans (rect y hy)))
  have lt : H < G := by
    refine ⟨fun _ _ h => h.1, fun h => ?_⟩
    have hne : pt 0 ≠ pt 1 := fun h => (show (0 : Fin 5) ≠ 1 by decide)
      (r.symm.injective (Subtype.ext h))
    exact (h _ _ (hK.isClique (mem 0) (mem 1) hne)).2 ⟨mem 0,mem 1⟩
  obtain ⟨v,e,sym,av,inc⟩ := ih _ lt
  choose b n out using boundary dg hK v e
  obtain ⟨w,d,avoid,sd,ad,id'⟩ := five (b ∘ pt) (n ∘ pt)
  have own {x} (hx : x ∈ K) : w (ix x) ≠ b x ∧ w (ix x) ≠ n x := by
    simpa only [Function.comp_apply, rect x hx] using avoid (ix x)
  have inner {x y} (hx : x ∈ K) (hy : y ∈ K) (xy : G.Adj x y) :
      w (ix x) ≠ w (ix y) ∧ w (ix x) ≠ d (ix x) (ix y) ∧ b x ≠ d (ix x) (ix y) := by
    simpa only [Function.comp_apply, rect x hx] using ad _ _ (sep hx hy xy.ne)
  refine ⟨fun x => if x ∈ K then w (ix x) else v x,
    fun x y => if x ∈ K ∧ y ∈ K then d (ix x) (ix y) else e x y, ?_, ?_, ?_⟩
  · intro x y
    simp only [and_comm, sd (ix x) (ix y), sym x y]
  · intro x y xy
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [hx, hy]
    · exact ⟨(inner hx hy xy).1,(inner hx hy xy).2.1⟩
    · obtain ⟨hb,hn⟩ := out x hx y hy xy
      rw [hb,hn]
      exact (own hx).symm
    · obtain ⟨_,hn⟩ := out y hy x hx xy.symm
      exact ⟨hn.symm ▸ (own hy).2.symm, (av x y ⟨xy,fun h => hx h.1⟩).2⟩
    · exact av x y ⟨xy,fun h => hx h.1⟩
  · intro x y z xy xz yz
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K <;> by_cases hz : z ∈ K <;> simp only [hx,hy,hz,true_and,
        if_true,if_false]
      · exact id' _ _ _ (sep hx hy xy.ne) (sep hx hz xz.ne) (sep hy hz yz)
      · rw [(out x hx z hz xz).1]
        exact (inner hx hy xy).2.2.symm
      · rw [(out x hx y hy xy).1]
        exact (inner hx hz xz).2.2
      · exact (yz (boundaryUnique dg hK hx hy hz xy xz)).elim
    · simp only [hx, false_and, if_false]
      exact inc x y z ⟨xy,fun h => hx h.1⟩ ⟨xz,fun h => hx h.1⟩ yz

end CliqueFive

end Astra

namespace MatchingPalette
open SimpleGraph OMA.S_opg_behzads_conjecture

theorem pairFive {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [decG : DecidableRel G.Adj] (dg : ∀ v, G.degree v ≤ 5)
    (edge : G.lineGraph.Coloring (Bool ⊕ Fin 3)) : Astra.Col G := by
  classical
  revert dg decG
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    intro decG dg
    by_cases free : G.CliqueFree 5
    · obtain ⟨v,e,_,_,⟨sym,prop,inj⟩,_⟩ := sparse edge dg free
      let k : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv
      refine ⟨k ∘ v,fun u w => k (e u w),fun u w => congrArg k (sym u w),?_,?_⟩
      · intro u w h
        exact ⟨k.injective.ne (prop _ _ h).1,k.injective.ne (prop _ _ h).2⟩
      · exact fun u w x h g ne => k.injective.ne (inj _ _ _ h g ne)
    · unfold CliqueFree at free
      push Not at free
      obtain ⟨K,hK⟩ := free
      apply Astra.CliqueFive.fill dg hK
      intro H lt
      exact @ih H lt (edge.comp (Copy.ofLE _ _ lt.le).toLineGraphEmbedding)
        (fun _ _ => Classical.propDecidable _)
        (fun x => (degree_le_of_le lt.le).trans (dg x))

theorem five {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dg : ∀ v, G.degree v ≤ 5) (edge : G.lineGraph.Coloring (Fin 5)) :
    ∃ (cv : V → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce := by
  classical
  let k : Bool ⊕ Fin 3 ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨v,e,sym,hv,he⟩ := pairFive G dg (G.lineGraph.recolorOfEquiv k.symm edge)
  exact ⟨v,descend G v e sym hv he⟩

/-- The edge coloring supplies the only hypothesis needed on the graph. -/
theorem small {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (lo : 2 ≤ d) (hi : d ≤ 5) (edge : G.lineGraph.Coloring (Fin d)) :
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce := by
  classical
  by_cases hd : d ≤ 4
  · exact four lo hd edge
  have : d = 5 := by omega
  subst d
  apply five G _ edge
  intro x
  let atX (y : G.neighborSet x) := edge (edgeOf ((G.mem_neighborSet _ _).mp y.property))
  have inj : Function.Injective atX := by
    intro y z eq
    by_contra ne
    apply edge.valid (lineGraph_adj_iff_exists.mpr
      ⟨?_,x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩) eq
    exact fun h => ne (Subtype.ext (Sym2.congr_right.mp (congrArg Subtype.val h)))
  simpa only [G.card_neighborSet_eq_degree,Fintype.card_fin] using
    Fintype.card_le_of_injective atX inj

end MatchingPalette

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ d lo hi _ _ _ edge _ _
  exact MatchingPalette.small lo hi edge.some

