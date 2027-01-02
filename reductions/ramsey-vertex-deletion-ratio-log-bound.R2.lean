import OMAStatements.S_ramsey_vertex_deletion_ratio_log_bound

/-!
# Vertex deletion via one open expansion test

The target is Li and Li, arXiv 2612.21986, Conjecture 3 (upper bound).
Proposal by @bigdegenenergy, statement by @cenyejinxi. The elementary
Ramsey facts, local reduction, smoothing, expansion extraction and
necessity below are taken from Astra's R1 (OpenAI Codex, computing
resources from @JohnnyHBomb). See also Wigderson, arXiv 2208.11181,
and the notes by @Harry-Jing and @perturbedmuffin on mixed neighbourhoods.

H1 is verbatim R1.H1. The former two-host test is eliminated.
The second OMA step here is a sparse graph lemma proved unconditionally
in this file. See main_iff_H1 for the exact equivalence. The argument
adapts Astra's expansion construction to a finite count of functions.
-/

namespace OMA.R_ramsey_vertex_deletion_ratio_log_bound_R2

open OMA.S_ramsey_vertex_deletion_ratio_log_bound
open Finset SimpleGraph

namespace ZRam

theorem two_colours {V : Type} (P : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (hs : (a+b).choose a ≤ s.card) :
    (∃ A ⊆ s, a < A.card ∧ P.IsClique A) ∨ (∃ B ⊆ s, b < B.card ∧ Pᶜ.IsClique B) := by
  classical
  have h0 := Nat.choose_pos (show a ≤ a+b by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (h0.trans_le hs)
  induction a generalizing b s x with
  | zero => exact Or.inl ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | succ a iha =>
    induction b generalizing s x with
    | zero => exact Or.inr ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ b ihb =>
      let S := s.erase x
      let R := S.filter (P.Adj x)
      let B := S.filter (fun y => ¬ P.Adj x y)
      have hR : R ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hB : B ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have h : R.card+B.card=s.card-1 :=
        (card_filter_add_card_filter_not (s := S) (P.Adj x)).trans (card_erase_of_mem hx)
      change (a+1+b).succ.choose a.succ ≤ s.card at hs
      rw [Nat.choose_succ_succ,Nat.succ_eq_add_one] at hs
      by_cases hr : (a+(b+1)).choose a ≤ R.card
      · have pr := Nat.choose_pos (show a ≤ a+(b+1) by omega)
        obtain ⟨y,hy⟩ := card_pos.mp (pr.trans_le hr)
        rcases iha (b+1) R hr pr y hy with ⟨C,sub,hc,cl⟩|⟨C,sub,hc,cl⟩
        · have e : x ∉ C := fun h => ((mem_filter.mp (sub h)).2).ne rfl
          refine Or.inl ⟨insert x C,insert_subset hx (sub.trans hR),by rw [card_insert_of_notMem e]; omega,?_⟩
          rw [coe_insert]
          exact cl.insert (fun y hy _ => (mem_filter.mp (sub hy)).2)
        · exact Or.inr ⟨C,sub.trans hR,hc,cl⟩
      · have hb : (a+1+b).choose (a+1) ≤ B.card := by
          rw [show a+1+b = a+(b+1) by omega] at hs ⊢
          omega
        have pb := Nat.choose_pos (show a+1 ≤ a+1+b by omega)
        obtain ⟨y,hy⟩ := card_pos.mp (pb.trans_le hb)
        rcases ihb B hb pb y hy with ⟨C,sub,hc,cl⟩|⟨C,sub,hc,cl⟩
        · exact Or.inl ⟨C,sub.trans hB,hc,cl⟩
        · have e : x ∉ C := fun h => notMem_erase _ _ (mem_filter.mp (sub h)).1
          refine Or.inr ⟨insert x C,insert_subset hx (sub.trans hB),by rw [card_insert_of_notMem e]; omega,?_⟩
          rw [coe_insert]
          exact cl.insert (fun y hy hne => (P.compl_adj _ _).mpr ⟨hne,(mem_filter.mp (sub hy)).2⟩)

theorem from_clique {V W : Type} [Fintype V] {P : SimpleGraph W} (G : SimpleGraph V)
    {A : Finset W} (h : Fintype.card V ≤ A.card) (hc : P.IsClique A) : G ⊑ P := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card ↥A by simpa using h)
  let hi := e.trans (Function.Embedding.subtype (· ∈ A))
  refine ⟨⟨⟨hi,?_⟩,hi.injective⟩⟩
  intro x y hxy
  exact hc (e x).property (e y).property (hi.injective.ne hxy.ne)

theorem finite_ramsey {V : Type} [Fintype V] (G : SimpleGraph V) :
    {N : ℕ | ∀ P : SimpleGraph (Fin N), G ⊑ P ∨ G ⊑ Pᶜ}.Nonempty := by
  let a := Fintype.card V
  refine ⟨(a+a).choose a,fun P => ?_⟩
  rcases two_colours P a a univ (by simp) with ⟨A,_,ha,h⟩|⟨A,_,ha,h⟩
  · exact Or.inl (from_clique G ha.le h)
  · exact Or.inr (from_clique G ha.le h)

theorem at_threshold {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ P : SimpleGraph (Fin (ramseyNumber G)), G ⊑ P ∨ G ⊑ Pᶜ :=
  Nat.sInf_mem (finite_ramsey G)

theorem lower {V : Type} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ ramseyNumber G := by
  rcases at_threshold G ⊥ with h|h <;> simpa using Fintype.card_le_of_embedding h.some.toEmbedding

end ZRam

namespace ZRam

theorem on_set {V W : Type} [Fintype V] (H : SimpleGraph V) (P : SimpleGraph W)
    {s : Finset W} (h : ramseyNumber H ≤ s.card) :
    (∃ e : H.Copy P, ∀ x, e x ∈ s) ∨ (∃ e : H.Copy Pᶜ, ∀ x, e x ∈ s) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (ramseyNumber H)) ≤ Fintype.card ↥s by simpa using h)
  let g := j.trans (Function.Embedding.subtype (· ∈ s))
  rcases at_threshold H (P.comap g) with r|b
  · let e := r.some
    let f : (P.comap g).Copy P := ⟨⟨g,fun a => comap_adj.mp a⟩,g.injective⟩
    exact Or.inl ⟨f.comp e,fun x => (j (e x)).property⟩
  · let e := b.some
    let f : (P.comap g)ᶜ.Copy Pᶜ := ⟨⟨g,fun a =>
      (P.compl_adj _ _).mpr ⟨g.injective.ne a.ne,((P.comap g).compl_adj _ _ |>.mp a).2⟩⟩,g.injective⟩
    exact Or.inr ⟨f.comp e,fun x => (j (e x)).property⟩

theorem on_host {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph V) (P : SimpleGraph W)
    (h : ramseyNumber H ≤ Fintype.card W) : H ⊑ P ∨ H ⊑ Pᶜ := by
  rcases on_set H P (s := univ) (by simpa using h) with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inl ⟨e⟩
  · exact Or.inr ⟨e⟩

theorem subgraph_le {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    (s : H ⊑ G) : ramseyNumber H ≤ ramseyNumber G := by
  apply Nat.sInf_le
  intro P
  exact (at_threshold G P).imp s.trans s.trans

theorem witness {V : Type} {G : SimpleGraph V} {n : ℕ} (h : n < ramseyNumber G) :
    ∃ P : SimpleGraph (Fin n), ¬ G ⊑ P ∧ ¬ G ⊑ Pᶜ := by
  by_contra! hn
  exact h.not_ge (Nat.sInf_le (show ∀ P : SimpleGraph (Fin n), G ⊑ P ∨ G ⊑ Pᶜ from
    fun P => or_iff_not_imp_left.mpr (fun hP => hn P ⟨fun g => hP ⟨g⟩⟩)))

theorem add_apex {V W : Type} {G : SimpleGraph V} {v : V} {P : SimpleGraph W}
    (x : W) (e : (G.induce ({v}ᶜ : Set V)).Copy P) (h : ∀ y, P.Adj x (e y)) :
    G ⊑ P := by
  classical
  let g : V → W := fun a => if ha : a = v then x else e ⟨a,ha⟩
  have hx : g v = x := dif_pos rfl
  have hg : ∀ a, ∀ ha : a ≠ v, g a = e ⟨a,ha⟩ := by
    intro a ha
    exact dif_neg ha
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · intro a b hab
    by_cases ha : a=v
    · subst a
      rw [hx,hg b hab.ne.symm]
      exact h _
    by_cases hb : b=v
    · subst b
      rw [hx,hg a ha]
      exact (h _).symm
    rw [hg a ha,hg b hb]
    exact e.toHom.map_adj (induce_adj.mpr hab)
  · intro a b ht
    change g a = g b at ht
    by_cases ha : a=v
    · subst a
      by_contra hn
      rw [hx,hg b (Ne.symm hn)] at ht
      exact (h _).ne ht
    by_cases hb : b=v
    · subst b
      rw [hx,hg a ha] at ht
      exact ((h _).ne ht.symm).elim
    rw [hg a ha,hg b hb] at ht
    exact congrArg Subtype.val (e.injective ht)

theorem residual_size {n : ℕ} (v : Fin (n+1)) :
    Fintype.card ↥({v}ᶜ : Set (Fin (n+1))) = n := by
  change Fintype.card {x : Fin (n+1) // ¬x ∈ ({v} : Set (Fin (n+1)))} = n
  rw [Fintype.card_subtype_compl]
  simp

end ZRam

namespace ZRam

theorem red_neighbourhood {U V W : Type} {G : SimpleGraph U} {P : SimpleGraph W}
    {v : U} (h : ¬ G ⊑ P) {j : V ↪ W} {x : W} (hj : ∀ y, P.Adj x (j y)) :
    ¬ G.induce ({v}ᶜ : Set U) ⊑ P.comap j := by
  intro hc
  let f : (P.comap j).Copy P := ⟨⟨j,fun a => comap_adj.mp a⟩,j.injective⟩
  exact h (add_apex x (f.comp hc.some) (fun y => hj _))

theorem local_obstruction {U V W : Type} {G : SimpleGraph U} {P : SimpleGraph W}
    {v : U} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) {j : V ↪ W} {x : W}
    (hj : ∀ y, Pᶜ.Adj x (j y)) :
    let H := G.induce ({v}ᶜ : Set U)
    ¬ H ⊑ (P.comap j)ᶜ ∧ ∀ e : H.Copy (P.comap j), ∀ z : V, ¬ ∀ i, (P.comap j).Adj z (e i) := by
  intro H
  constructor
  · have u : (P.comap j)ᶜ = Pᶜ.comap j := by
      ext a b
      simp only [compl_adj,comap_adj,j.injective.ne_iff]
    rw [u]
    exact red_neighbourhood hb hj
  · intro e z hz
    let f : (P.comap j).Copy P := ⟨⟨j,fun a => comap_adj.mp a⟩,j.injective⟩
    exact h (add_apex (j z) (f.comp e) hz)

theorem select_host {U W : Type} [Fintype W] [Nonempty W]
    {G : SimpleGraph U} (v : U) {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) :
    let H := G.induce ({v}ᶜ : Set U)
    ∃ m : ℕ, Fintype.card W ≤ 2*m+1 ∧ ∃ Q : SimpleGraph (Fin m),
      ¬ H ⊑ Qᶜ ∧ ∀ e : H.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i) := by
  classical
  intro H
  let x := Classical.arbitrary W
  let B := (univ.erase x).filter (fun y => ¬ P.Adj x y)
  let R := (univ.erase x).filter (P.Adj x)
  have h0 : R.card+B.card=Fintype.card W - 1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ x)]
    exact card_filter_add_card_filter_not _
  rcases le_total R.card B.card with e|e
  · let j := (Fintype.equivFin ↥B).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
    have hj : ∀ y, Pᶜ.Adj x (j y) := by
      intro y
      obtain ⟨h1,h2⟩ := mem_filter.mp ((Fintype.equivFin ↥B).symm y).property
      exact (P.compl_adj _ _).mpr ⟨(mem_erase.mp h1).1.symm,h2⟩
    exact ⟨Fintype.card ↥B,by rw [Fintype.card_coe]; omega,P.comap j,local_obstruction h hb hj⟩
  · let j := (Fintype.equivFin ↥R).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
    have hj : ∀ y, Pᶜᶜ.Adj x (j y) := by
      rw [compl_compl]
      exact fun y => (mem_filter.mp ((Fintype.equivFin ↥R).symm y).property).2
    exact ⟨Fintype.card ↥R,by rw [Fintype.card_coe]; omega,Pᶜ.comap j,
      local_obstruction hb (by rwa [compl_compl]) hj⟩

theorem small_star {V W : Type} [Fintype V] {H : SimpleGraph V} {P : SimpleGraph W}
    (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    {s : Finset W} {x : W} (h : ∀ y ∈ s, P.Adj x y) : s.card < ramseyNumber H := by
  by_contra! he
  rcases on_set H P he with ⟨f,hf⟩|⟨f,_⟩
  · exact hr f x fun y => h (f y) (hf y)
  exact hb ⟨f⟩

end ZRam

namespace ZRam

theorem mixed {U W : Type} [Fintype U] {G : SimpleGraph U} (v : U)
    {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ)
    {s : Finset W} {x y : W} (hr : ∀ z ∈ s, P.Adj x z) (hu : ∀ z ∈ s, Pᶜ.Adj y z) :
    s.card < ramseyNumber (G.induce ({v}ᶜ : Set U)) := by
  classical
  by_contra! he
  rcases on_set _ P he with ⟨f,hf⟩|⟨f,hf⟩
  · exact h (add_apex x f (fun i => hr _ (hf i)))
  · exact hb (add_apex y f (fun i => hu _ (hf i)))

theorem crossing {U W : Type} [Fintype U] {G : SimpleGraph U} (v : U) {P : SimpleGraph W}
    (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) {R B : Finset W} {x : W}
    (hr : ∀ y ∈ R, P.Adj x y) (hu : ∀ z ∈ B, Pᶜ.Adj x z) :
    R.card*B.card ≤ (R.card+B.card)*(ramseyNumber (G.induce ({v}ᶜ : Set U))-1) := by
  classical
  let t := ramseyNumber (G.induce ({v}ᶜ : Set U))-1
  let f : W → W → ℕ := fun y z => if P.Adj y z then 1 else 0
  let g : W → W → ℕ := fun y z => if Pᶜ.Adj z y then 1 else 0
  have a : ∑ y ∈ R, ∑ z ∈ B, f y z ≤ R.card * t := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y _
    change ∑ z ∈ B, (if P.Adj y z then 1 else 0 : ℕ) ≤ t
    rw [← card_filter]
    have hi := mixed v h hb (x := y) (y := x) (s := B.filter (P.Adj y))
      (fun _ hz => (mem_filter.mp hz).2) (fun z hz => hu z (mem_filter.mp hz).1)
    exact Nat.le_sub_one_of_lt hi
  have b : ∑ y ∈ R, ∑ z ∈ B, g y z ≤ B.card * t := by
    rw [sum_comm,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro z _
    change ∑ y ∈ R, (if Pᶜ.Adj z y then 1 else 0 : ℕ) ≤ t
    rw [← card_filter]
    have hi := mixed v h hb (x := x) (y := z) (s := R.filter (Pᶜ.Adj z))
      (fun y hy => hr y (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2)
    exact Nat.le_sub_one_of_lt hi
  have e : ∀ y ∈ R, ∀ z ∈ B, f y z + g y z = 1 := by
    intro y hy z hz
    have ne : z ≠ y := fun eq => ((P.compl_adj x z).mp (hu z hz)).2 (eq.symm ▸ hr y hy)
    have he : P.Adj z y ↔ P.Adj y z := ⟨Adj.symm,Adj.symm⟩
    unfold f g
    by_cases j : P.Adj y z <;> simp [compl_adj,he,ne,j]
  calc
    _ = ∑ _ ∈ R, ∑ _ ∈ B, (1:ℕ) := by simp
    _ = ∑ y ∈ R, ∑ z ∈ B, (f y z + g y z) :=
      sum_congr rfl fun y hy => sum_congr rfl fun z hz => (e y hy z hz).symm
    _ ≤ _ := by simp only [sum_add_distrib,add_mul]; exact Nat.add_le_add a b

theorem small_side {a b d : ℕ} (h : a*b ≤ (a+b)*d) (he : b ≤ a) : b ≤ 2*d := by
  rcases eq_zero_or_pos a with e|e
  · omega
  apply Nat.le_of_mul_le_mul_left _ e
  calc
    a*b ≤ (a+b)*d := h
    _ ≤ (a+a)*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem split_host {U W : Type} [Fintype U] [Fintype W] [Nonempty W]
    {G : SimpleGraph U} (v : U) {P : SimpleGraph W} (h : ¬ G ⊑ P) (hb : ¬ G ⊑ Pᶜ) :
    let H := G.induce ({v}ᶜ : Set U)
    ∃ m l : ℕ, l ≤ m ∧ Fintype.card W = m+l+1 ∧
      m*l ≤ (m+l)*(ramseyNumber H-1) ∧ ∃ Q : SimpleGraph (Fin m),
      ¬ H ⊑ Qᶜ ∧ ∀ e : H.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i) := by
  classical
  intro H
  let x := Classical.arbitrary W
  let B := (univ.erase x).filter (fun y => ¬ P.Adj x y)
  let R := (univ.erase x).filter (P.Adj x)
  have h0 : R.card+B.card=Fintype.card W - 1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ x)]
    exact card_filter_add_card_filter_not _
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hh : R.card*B.card ≤ (R.card+B.card)*(ramseyNumber H-1) :=
    crossing v h hb (x := x) (fun _ hy => (mem_filter.mp hy).2)
      (fun z hz => (P.compl_adj _ _).mpr ⟨(mem_erase.mp (mem_filter.mp hz).1).1.symm,(mem_filter.mp hz).2⟩)
  rcases le_total R.card B.card with e|e
  · let j := (Fintype.equivFin ↥B).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
    have hj : ∀ y, Pᶜ.Adj x (j y) := by
      intro y
      obtain ⟨h1,h2⟩ := mem_filter.mp ((Fintype.equivFin ↥B).symm y).property
      exact (P.compl_adj _ _).mpr ⟨(mem_erase.mp h1).1.symm,h2⟩
    refine ⟨Fintype.card ↥B,R.card,?_,?_,?_,P.comap j,local_obstruction h hb hj⟩
    · rwa [Fintype.card_coe]
    · rw [Fintype.card_coe]; omega
    · rwa [Fintype.card_coe,mul_comm B.card,add_comm B.card]
  · let j := (Fintype.equivFin ↥R).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
    have hj : ∀ y, Pᶜᶜ.Adj x (j y) := by
      rw [compl_compl]
      exact fun y => (mem_filter.mp ((Fintype.equivFin ↥R).symm y).property).2
    refine ⟨Fintype.card ↥R,B.card,?_,?_,?_,Pᶜ.comap j,
      local_obstruction hb (by rwa [compl_compl]) hj⟩
    · rwa [Fintype.card_coe]
    · rw [Fintype.card_coe]; omega
    · rwa [Fintype.card_coe]

end ZRam

namespace ZRam

theorem extend_one {V W : Type} [DecidableEq V] {H : SimpleGraph V} {P : SimpleGraph W}
    {s : Finset V} {x : V} {f : V → W} (inj : Set.InjOn f (↑(s.erase x) : Set V))
    (hf : ∀ a ∈ s.erase x, ∀ b ∈ s.erase x, H.Adj a b → Pᶜ.Adj (f a) (f b))
    {y : W} (fresh : ∀ b ∈ s.erase x, y ≠ f b)
    (free : ∀ b ∈ s, H.Adj x b → ¬ P.Adj y (f b)) :
    ∃ g : V → W, Set.InjOn g (↑s : Set V) ∧
      ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → Pᶜ.Adj (g a) (g b) := by
  let g : V → W := fun a => if a=x then y else f a
  have h : ∀ b ∈ s, H.Adj x b → Pᶜ.Adj y (g b) := by
    intro b hb hxb
    rw [show g b = f b from if_neg hxb.ne.symm]
    exact (P.compl_adj _ _).mpr ⟨fresh b (mem_erase.mpr ⟨hxb.ne.symm,hb⟩),free b hb hxb⟩
  refine ⟨g,?_,?_⟩
  · intro a ha b hb e
    unfold g at e
    by_cases ha' : a=x
    · by_cases hb' : b=x
      · exact ha'.trans hb'.symm
      rw [if_pos ha',if_neg hb'] at e
      exact (fresh b (mem_erase.mpr ⟨hb',hb⟩) e).elim
    by_cases hb' : b=x
    · rw [if_neg ha',if_pos hb'] at e
      exact (fresh a (mem_erase.mpr ⟨ha',ha⟩) e.symm).elim
    rw [if_neg ha',if_neg hb'] at e
    exact inj (mem_erase.mpr ⟨ha',ha⟩) (mem_erase.mpr ⟨hb',hb⟩) e
  · intro a ha b hb hab
    by_cases ha' : a=x
    · subst a
      rw [show g x = y from if_pos rfl]
      exact h b hb hab
    by_cases hb' : b=x
    · subst b
      rw [show g x = y from if_pos rfl]
      exact (h a ha hab.symm).symm
    rw [show g a = f a from if_neg ha',show g b = f b from if_neg hb']
    exact hf a (mem_erase.mpr ⟨ha',ha⟩) b (mem_erase.mpr ⟨hb',hb⟩) hab

theorem critical_set {V W : Type} [Fintype V] [Nonempty W] [DecidableEq V]
    {H : SimpleGraph V} {P : SimpleGraph W} (hb : ¬ H ⊑ Pᶜ) :
    let Good := fun (s : Finset V) (f : V → W) => Set.InjOn f (↑s : Set V) ∧
      ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → Pᶜ.Adj (f a) (f b)
    ∃ s : Finset V, s.Nonempty ∧ (¬ ∃ f, Good s f) ∧
      (∀ u : Finset V, u.card < s.card → ∃ f, Good u f) ∧
      ∀ x ∈ s, ∀ f, Good (s.erase x) f → ∀ y : W,
        (∀ b ∈ s.erase x, y ≠ f b) → ∃ b ∈ s, H.Adj x b ∧ P.Adj y (f b) := by
  classical
  intro Good
  let A := univ.filter (fun s : Finset V => ¬∃ f, Good s f)
  have hu : univ ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨f,hi,he⟩
    exact hb ⟨⟨⟨f,fun h => he _ (mem_univ _) _ (mem_univ _) h⟩,fun _ _ h =>
      hi (mem_univ _) (mem_univ _) h⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image A Finset.card ⟨_,hu⟩
  have hbad := (mem_filter.mp hs).2
  refine ⟨s,?_,hbad,?_,?_⟩
  · by_contra! he
    rw [he] at hbad
    exact hbad ⟨fun _ => Classical.arbitrary W,by simp [Good]⟩
  · intro u h
    by_contra he
    exact h.not_ge (hmin u (mem_filter.mpr ⟨mem_univ _,he⟩))
  · intro x _ f hf y hy
    by_contra! he
    exact hbad (extend_one (H := H) (P := P) hf.1 hf.2 hy he)

theorem core_degree {V W : Type} [Fintype V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : SimpleGraph W}
    (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    ∃ s : Finset V, s.Nonempty ∧ ∀ x ∈ s,
      Fintype.card W < s.card + (s.filter (H.Adj x)).card*(ramseyNumber H - 1) := by
  classical
  obtain ⟨s,hs,_,hm,h⟩ := critical_set hb
  refine ⟨s,hs,?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hm (s.erase x) (card_lt_card (erase_ssubset hx))
  let N : V → Finset W := fun b => univ.filter (P.Adj (f b))
  let T := s.filter (H.Adj x)
  have hn : ∀ b ∈ T, (N b).card ≤ ramseyNumber H - 1 :=
    fun b _ => Nat.le_sub_one_of_lt (small_star hb hr (x := f b) (fun _ hy => (mem_filter.mp hy).2))
  have sub : univ ⊆ (s.erase x).image f ∪ T.biUnion N := by
    intro y _
    by_cases hy : y ∈ (s.erase x).image f
    · exact mem_union_left _ hy
    have h1 : ∀ b ∈ s.erase x, y ≠ f b := fun b hh e => hy (mem_image.mpr ⟨b,hh,e.symm⟩)
    obtain ⟨b,hb,hxb,hyb⟩ := h x hx f hf y h1
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hxb⟩,
      mem_filter.mpr ⟨mem_univ _,hyb.symm⟩⟩)
  apply lt_of_le_of_lt (b := ((s.erase x).image f ∪ T.biUnion N).card)
    (by rw [← card_univ]; exact card_le_card sub)
  exact lt_of_le_of_lt (card_union_le _ _)
    (Nat.add_lt_add_of_lt_of_le (lt_of_le_of_lt card_image_le (card_lt_card (erase_ssubset hx)))
      (card_biUnion_le_card_mul T N _ hn))

end ZRam

namespace ZRam

theorem core_witness {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) (v : U)
    (hG : 2 < ramseyNumber G) :
    let H := G.induce ({v}ᶜ : Set U)
    ∃ m l : ℕ, l ≤ m ∧ ramseyNumber G = m+l+2 ∧
      m*l ≤ (m+l)*(ramseyNumber H-1) ∧
      ∃ Q : SimpleGraph (Fin m), (¬ H ⊑ Qᶜ) ∧
        (∀ e : H.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) ∧ 0 < m := by
  intro H
  let g := ramseyNumber G - 1
  have hg : 1 < g := by unfold g; omega
  have : NeZero g := ⟨by omega⟩
  obtain ⟨P,h,hb⟩ := witness (G := G) (n := g) (by unfold g; omega)
  obtain ⟨m,l,hl,he,hp,Q,h1,h2⟩ := split_host v h hb
  rw [Fintype.card_fin] at he
  have hgg : ramseyNumber G = g+1 := by unfold g; omega
  exact ⟨m,l,hl,by omega,hp,Q,h1,h2,by omega⟩

theorem pointwise_le {n : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) :
    (ramseyNumber G : ℝ) / (ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) : ℝ) ≤ f n := by
  classical
  let F := fun (P : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) =>
    (ramseyNumber P : ℝ) / (ramseyNumber (P.induce ({x}ᶜ : Set (Fin (n+1)))) : ℝ)
  exact (le_ciSup (Finite.bddAbove_range (F G)) v).trans
    (le_ciSup (Finite.bddAbove_range (fun P => ⨆ x, F P x)) G)

end ZRam

namespace ZRam

theorem overwrite_bound {I E K : Type} [Fintype I] [Fintype E] [Fintype K] (g : K → E → I)
    (h : ∀ c : I → Bool, ∃ k : K, ∃ b : Bool,
      Function.Injective (g k) ∧ ∀ e, c (g k e) = b) :
    2 ^ Fintype.card E ≤ Fintype.card K * 2 := by
  classical
  choose k b hi he using h
  let w : ((E → Bool) × (I → Bool)) → (K × Bool) × (I → Bool) :=
    fun p => ((k p.2,b p.2),Function.extend (g (k p.2)) p.1 p.2)
  have hin : Function.Injective w := by
    rintro ⟨a,c⟩ ⟨a',c'⟩ hw
    obtain ⟨e,r⟩ := Prod.mk.inj hw
    obtain ⟨ek,eb⟩ := Prod.mk.inj e
    change k c = k c' at ek
    change b c = b c' at eb
    change Function.extend (g (k c)) a c = Function.extend (g (k c')) a' c' at r
    rw [← ek] at r
    refine Prod.ext ?_ ?_
    · funext x
      exact ((hi c).extend_apply a c x).symm.trans
        ((congrFun r (g (k c) x)).trans ((hi c).extend_apply a' c' x))
    · funext y
      change c y = c' y
      by_cases hy : ∃ x, g (k c) x = y
      · obtain ⟨x,rfl⟩ := hy
        rw [he c x,ek,he c' x,eb]
      · exact (Function.extend_apply' a c y hy).symm.trans
          ((congrFun r y).trans (Function.extend_apply' a' c' y hy))
  have hc := Fintype.card_le_of_injective w hin
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] at hc
  exact Nat.le_of_mul_le_mul_right hc (by positivity)

theorem colour_count {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    2 ^ H.edgeFinset.card ≤ ramseyNumber H ^ Fintype.card V * 2 := by
  classical
  let W := Fin (ramseyNumber H)
  let g := fun (f : V → W) (e : ↥H.edgeFinset) => Sym2.map f e.val
  have h : ∀ c : Sym2 W → Bool, ∃ f : V → W, ∃ b : Bool,
      Function.Injective (g f) ∧ ∀ e, c (g f e) = b := by
    intro c
    let P : SimpleGraph W :=
      { Adj := fun a b => a ≠ b ∧ c s(a,b) = true
        symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    rcases at_threshold H P with hf|hf
    · let f := hf.some
      refine ⟨f,true,(Sym2.map.injective f.injective).comp Subtype.val_injective,?_⟩
      rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact (f.toHom.map_adj (show H.Adj x y from mem_edgeFinset.mp he)).2
    · let f := hf.some
      refine ⟨f,false,(Sym2.map.injective f.injective).comp Subtype.val_injective,?_⟩
      rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨ne,hp⟩ := (P.compl_adj _ _).mp (f.toHom.map_adj (show H.Adj x y from mem_edgeFinset.mp he))
        exact Bool.eq_false_iff.mpr (fun h => hp ⟨ne,h⟩)
  simpa only [Fintype.card_coe,Fintype.card_fun,W,Fintype.card_fin] using overwrite_bound g h

theorem small_degree_at {V : Type} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hr : ramseyNumber H < 2^k) :
    ∃ x, H.degree x ≤ 2*k := by
  have hp := Nat.pow_lt_pow_left hr (Fintype.card_pos (α := V)).ne'
  have h := (colour_count H).trans_lt (Nat.mul_lt_mul_of_pos_right hp (by decide : 0 < 2))
  rw [← pow_mul,← pow_succ] at h
  have he : H.edgeFinset.card ≤ k*Fintype.card V := by
    by_contra! hh
    exact h.not_ge (Nat.pow_le_pow_right (by decide) hh)
  by_contra! h
  have hx := sum_lt_sum_of_nonempty univ_nonempty (fun x (_ : x ∈ univ) => h x)
  rw [H.sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul] at hx
  nlinarith only [he,hx]

theorem induced_small {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (hr : ramseyNumber H < 2^k) (s : Finset V) (hs : s.Nonempty) :
    ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ 2*k := by
  classical
  let J := H.induce (↑s : Set V)
  have : Nonempty ↥s := hs.to_subtype
  have hj : J ⊑ H := ⟨⟨⟨Subtype.val,fun h => h⟩,Subtype.val_injective⟩⟩
  obtain ⟨x,hx⟩ := small_degree_at J ((subgraph_le hj).trans_lt hr)
  refine ⟨x.val,x.property,le_trans (le_of_eq ?_) hx⟩
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  symm
  apply card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    exact ⟨⟨a,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩,rfl⟩

end ZRam

namespace ZRam

theorem choose_dense {V W : Type} [Fintype V] [DecidableEq W]
    (P : SimpleGraph W) [DecidableRel P.Adj] {T : Finset W} {L : ℕ}
    (h : ∀ A ⊆ T, ∀ B ⊆ T, L ≤ A.card → L ≤ B.card →
      ∃ a ∈ A, 15*B.card ≤ 16*(B.filter (P.Adj a)).card)
    {U : Finset W} (hu : U ⊆ T) (hs : Fintype.card V * (L+1) < U.card)
    {C : V → Finset W} (hc : ∀ v, C v ⊆ T) (f : V → W) :
    ∃ a ∈ U, (∀ x, a ≠ f x) ∧
      ∀ v, L ≤ (C v).card → 15*(C v).card ≤ 16*((C v).filter (P.Adj a)).card := by
  classical
  let Bad := fun v => U.filter (fun a => L ≤ (C v).card ∧
    16*((C v).filter (P.Adj a)).card < 15*(C v).card)
  have hb : ∀ v ∈ univ, (Bad v).card ≤ L := by
    intro v _
    by_contra! he
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt he)
    have hl := (mem_filter.mp ha).2.1
    obtain ⟨b,hb,ht⟩ := h (Bad v) ((filter_subset _ _).trans hu) (C v) (hc v) he.le hl
    exact ht.not_gt (mem_filter.mp hb).2.2
  have hi : (univ.image f ∪ univ.biUnion Bad).card < U.card := by
    apply lt_of_le_of_lt _ hs
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le (card_biUnion_le_card_mul _ _ L hb)).trans
    rw [card_univ,mul_add,mul_one,add_comm]
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hi
  obtain ⟨hf,hb⟩ := not_or.mp (mt mem_union.mpr hn)
  refine ⟨a,ha,fun x e => hf (mem_image.mpr ⟨x,mem_univ _,e.symm⟩),?_⟩
  intro v hl
  by_contra! he
  exact hb (mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨ha,hl,he⟩⟩)

theorem dense_step {u v : ℕ} (h : 15*u ≤ 16*v) {a : ℝ} (ha : a ≤ u) :
    a*(15/16) ≤ v := by
  have h' : (15:ℝ)*(u:ℝ) ≤ 16*(v:ℝ) := by exact_mod_cast h
  linarith

end ZRam

namespace ZRam

theorem dense_embed {V W : Type} [Fintype V] [Nonempty W]
    (H : SimpleGraph V) [DecidableRel H.Adj] (P : SimpleGraph W) [DecidableRel P.Adj]
    {T : Finset W} {L D : ℕ}
    (h : ∀ A ⊆ T, ∀ B ⊆ T, L ≤ A.card → L ≤ B.card →
      ∃ a ∈ A, 15*B.card ≤ 16*(B.filter (P.Adj a)).card)
    (hd : ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ D)
    (hp : (↑((Fintype.card V+1)*(L+1) : ℕ) : ℝ) ≤ T.card*(15/16:ℝ)^D) : H ⊑ P := by
  classical
  let d (s : Finset V) (x : V) := (s.filter (H.Adj x)).card
  let m (j : ℕ) := (T.card:ℝ)*(15/16:ℝ)^j
  have hm : ∀ {j a : ℕ}, j ≤ D → m j ≤ a → (Fintype.card V+1)*(L+1) ≤ a := by
    intro j a hj ha
    have he : m D ≤ m j := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by positivity)
    exact_mod_cast hp.trans (he.trans ha)
  have aux : ∀ s : Finset V, ∃ (f : V → W) (C : V → Finset W),
      Set.InjOn f (↑s : Set V) ∧ (∀ x ∈ s, ∀ y ∈ s, H.Adj x y → P.Adj (f x) (f y)) ∧
      (∀ y, C y ⊆ T) ∧
      (∀ y, ∀ z ∈ C y, ∀ x ∈ s, H.Adj y x → P.Adj z (f x)) ∧
      (∀ y, d s y ≤ D → m (d s y) ≤ (C y).card) := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with h0|hs
      · subst s
        exact ⟨fun _ => Classical.arbitrary W,fun _ => T,by simp [d,m]⟩
      obtain ⟨x,hx,hx'⟩ := hd s hs
      let t := s.erase x
      obtain ⟨f,C,hi,hf,hc,ha,hb⟩ := ih t (erase_ssubset hx)
      have hle : ∀ v, d t v ≤ d s v := fun _ =>
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have ht := (hle x).trans hx'
      have hu := hm ht (hb x ht)
      rw [add_mul,one_mul] at hu
      obtain ⟨a,ha0,hn,had⟩ := choose_dense P h (hc x) (by omega) hc f
      let g := fun v => if v=x then a else f v
      let B := fun v => if H.Adj v x then (C v).filter (P.Adj a) else C v
      have hsub : ∀ v, B v ⊆ C v := by
        intro v
        unfold B
        split
        · exact filter_subset _ _
        · exact Subset.rfl
      have hy : ∀ v ∈ s, H.Adj x v → P.Adj a (g v) := by
        intro v hv he
        rw [show g v = f v from if_neg he.ne.symm]
        exact ha x a ha0 v (mem_erase.mpr ⟨he.ne.symm,hv⟩) he
      refine ⟨g,B,?_,?_,fun v => (hsub v).trans (hc v),?_,?_⟩
      · intro v hv w hw e
        unfold g at e
        split at e <;> split at e
        · grind
        · exact (hn _ e).elim
        · exact (hn _ e.symm).elim
        · exact hi (mem_erase.mpr ⟨by assumption,hv⟩) (mem_erase.mpr ⟨by assumption,hw⟩) e
      · intro v hv w hw he
        by_cases hv' : v=x
        · subst v
          rw [show g x = a from if_pos rfl]
          exact hy w hw he
        by_cases hw' : w=x
        · subst w
          rw [show g x = a from if_pos rfl]
          exact (hy v hv he.symm).symm
        rw [show g v = f v from if_neg hv',show g w = f w from if_neg hw']
        exact hf v (mem_erase.mpr ⟨hv',hv⟩) w (mem_erase.mpr ⟨hw',hw⟩) he
      · intro y z hz v hv he
        by_cases hv' : v=x
        · subst v
          rw [show g x = a from if_pos rfl]
          unfold B at hz
          rw [if_pos he] at hz
          exact (mem_filter.mp hz).2.symm
        rw [show g v = f v from if_neg hv']
        exact ha y z (hsub _ hz) v (mem_erase.mpr ⟨hv',hv⟩) he
      · intro y hd'
        have hy' := (hle y).trans hd'
        have hyc := hb y hy'
        have he : d s y = d (insert x t) y := by rw [show insert x t = s from insert_erase hx]
        have hn' : x ∉ t.filter (H.Adj y) := fun h => notMem_erase _ _ (mem_filter.mp h).1
        unfold d at he
        rw [filter_insert] at he
        unfold B
        by_cases hyx : H.Adj y x
        · rw [if_pos hyx,card_insert_of_notMem hn'] at he
          change d s y = d t y + 1 at he
          rw [if_pos hyx,he,show m (d t y + 1) = m (d t y)*(15/16) by unfold m; rw [pow_succ,mul_assoc]]
          have hlo := hm hy' hyc
          rw [add_mul,one_mul] at hlo
          exact dense_step (had y (by omega)) hyc
        · rw [if_neg hyx] at he
          change d s y = d t y at he
          rw [if_neg hyx,he]
          exact hyc
  obtain ⟨f,_,hi,hf,_⟩ := aux univ
  exact ⟨⟨⟨f,fun e => hf _ (mem_univ _) _ (mem_univ _) e⟩,fun _ _ e =>
    hi (mem_univ _) (mem_univ _) e⟩⟩

end ZRam

namespace ZRam

theorem choose_compare {n m b : ℕ} (h : n+64*b ≤ 64*m) :
    n.choose b ≤ 64^b * m.choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [Nat.choose_succ_right_eq, mul_assoc (64^_),Nat.choose_succ_right_eq,pow_succ]
    calc
      _ ≤ (64^b*m.choose b)*(64*(m-b)) :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = 64^b*64*(m.choose b*(m-b)) := by ring

theorem common_set {W : Type} {A B : Finset W} {N : W → Finset W} {b p : ℕ}
    (hb : b ≤ B.card) (ha : 64^b*p < A.card)
    (h : ∀ x ∈ A, N x ⊆ B ∧ B.card+64*b ≤ 64*(N x).card) :
    ∃ Y ⊆ B, Y.card = b ∧ ∃ X ⊆ A, p < X.card ∧
      ∀ x ∈ X, Y ⊆ N x := by
  classical
  let r := fun x (Y : Finset W) => Y ⊆ N x
  let F := B.powersetCard b
  by_contra! hn
  have hs : ∑ x ∈ A, (bipartiteAbove r F x).card ≤ F.card * p := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro Y hY
    obtain ⟨hu,hb⟩ := mem_powersetCard.mp hY
    by_contra! ht
    obtain ⟨x,hx,he⟩ := hn Y hu hb _ (filter_subset _ _) ht
    exact he (mem_filter.mp hx).2
  have hl : A.card * B.card.choose b ≤ 64^b * ∑ x ∈ A, (bipartiteAbove r F x).card := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    apply (choose_compare (h x hx).2).trans
    apply Nat.mul_le_mul_left
    rw [← card_powersetCard]
    apply card_le_card
    intro Y hY
    obtain ⟨ht,he⟩ := mem_powersetCard.mp hY
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (h x hx).1,he⟩,ht⟩
  have he := hl.trans (Nat.mul_le_mul_left _ hs)
  unfold F at he
  rw [card_powersetCard] at he
  nlinarith only [he,Nat.mul_lt_mul_of_pos_right ha (Nat.choose_pos hb)]

theorem bad_dense {W : Type} (P : SimpleGraph W) [DecidableRel P.Adj] [DecidableRel Pᶜ.Adj]
    {b M L : ℕ} (h1 : 64*(M+b+1) ≤ L) (h2 : 64^b*(M+b) < L)
    {T : Finset W}
    (bad : ∀ x ∈ T, ∃ D : Finset W, x ∉ D ∧ D.card ≤ M ∧
      ¬∃ A B : Finset W, x ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
        (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, P.Adj y z)) :
    ∀ A ⊆ T, ∀ B ⊆ T, L ≤ A.card → L ≤ B.card →
      ∃ a ∈ A, 15*B.card ≤ 16*(B.filter (Pᶜ.Adj a)).card := by
  classical
  intro A hA B _ ha hh
  choose! D hd hm hbad using bad
  by_contra! h
  let N := fun x => (B.filter (P.Adj x)) \ D x
  have hN : ∀ x ∈ A, N x ⊆ B ∧ B.card+64*b ≤ 64*(N x).card := by
    intro x hx
    refine ⟨(sdiff_subset).trans (filter_subset _ _),?_⟩
    have hsub : B ⊆ B.filter (P.Adj x) ∪ B.filter (Pᶜ.Adj x) ∪ {x} := by
      intro y hy
      by_cases he : y=x
      · exact mem_union_right _ (mem_singleton.mpr he)
      apply mem_union_left
      by_cases e : P.Adj x y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,(P.compl_adj _ _).mpr ⟨Ne.symm he,e⟩⟩)
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at ht
    have ho := card_union_le (B.filter (P.Adj x)) (B.filter (Pᶜ.Adj x))
    have hw := h x hx
    have hq := hm _ (hA hx)
    have hk := le_card_sdiff (D x) (B.filter (P.Adj x))
    unfold N
    omega
  obtain ⟨Y,_,hy,X,hx,hc,he⟩ := common_set (b := b) (p := M+b) (by omega) (h2.trans_le ha) hN
  obtain ⟨x,hx'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hc)
  have xt := hA (hx hx')
  refine hbad x xt ⟨X \ D x,Y,mem_sdiff.mpr ⟨hx',hd x xt⟩,?_,hy.ge,
    fun _ hz => (mem_sdiff.mp hz).2,fun _ hz => (mem_sdiff.mp (he x hx' hz)).2,?_⟩
  · have h := le_card_sdiff (D x) X
    have h' := hm x xt
    omega
  · exact fun _ hz _ hw => (mem_filter.mp (mem_sdiff.mp (he _ (mem_sdiff.mp hz).1 hw)).1).2

end ZRam

namespace ZRam

theorem simultaneous {V I W : Type} [Fintype V] [Fintype I]
    {e : V → W} (he : Function.Injective e) (o : I) (p : (I → W) → Prop)
    (h : ∀ v, ∀ D : Finset W, e v ∉ D → D.card ≤ Fintype.card (V × I) →
      ∃ f : I → W, f o = e v ∧ p f ∧ (∀ i, f i ∉ D)) :
    ∃ g : V × I → W, (∀ x, g (x,o) = e x) ∧ (∀ x, p (fun i => g (x,i))) ∧
      (∀ a b : V × I, a.1 ≠ b.1 → g a ≠ g b) := by
  classical
  suffices hs : ∀ s : Finset V, ∃ g : V × I → W, (∀ x, g (x,o) = e x) ∧
      (∀ x ∈ s, p (fun i => g (x,i))) ∧ (∀ a b : V × I, a.1 ≠ b.1 → g a ≠ g b) by
    obtain ⟨g,h1,h2,h3⟩ := hs univ
    exact ⟨g,h1,fun x => h2 x (mem_univ _),h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun z => e z.1,fun _ => rfl,by simp,fun _ _ h => he.ne h⟩
  | @insert x s hx ih =>
    obtain ⟨g,hg,hp,hj⟩ := ih
    let D := (univ.image g).erase (e x)
    obtain ⟨f,hf,hfp,ha⟩ := h x D (notMem_erase _ _)
      ((card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq card_univ))
    have hav : ∀ i, ∀ z : V × I, z.1 ≠ x → f i ≠ g z := by
      intro i z hz heq
      apply ha i
      rw [heq]
      exact mem_erase.mpr ⟨by rw [← hg]; exact hj z (x,o) hz,mem_image_of_mem _ (mem_univ z)⟩
    let r := fun z : V × I => if z.1=x then f z.2 else g z
    refine ⟨r,?_,?_,?_⟩
    · intro v
      by_cases hv : v=x
      · subst v
        exact (if_pos rfl).trans hf
      exact (if_neg hv).trans (hg v)
    · intro v hv
      rcases mem_insert.mp hv with he|he
      · subst v
        simpa only [r,if_true] using hfp
      have hne : v ≠ x := fun e => hx (e ▸ he)
      simpa only [r,if_neg hne] using hp v he
    · intro a b hn
      unfold r
      split <;> split
      · grind
      · exact hav _ b (by assumption)
      · exact (hav _ a (by assumption)).symm
      · exact hj _ _ hn

theorem rooted_selection {W : Type} {b : ℕ} (o : Fin b) {A : Finset W}
    {x : W} (hx : x ∈ A) (hb : b ≤ A.card) :
    ∃ f : Fin b ↪ W, f o = x ∧ ∀ i, f i ∈ A := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card ↥A by simpa using hb)
  let f := g.trans (Equiv.swap (g o) ⟨x,hx⟩).toEmbedding
  exact ⟨f.trans (Function.Embedding.subtype (· ∈ A)),
    congrArg Subtype.val (Equiv.swap_apply_left _ _),fun i => (f i).property⟩

theorem rooted_biclique {W : Type} {b : ℕ} (o : Fin b) {P : SimpleGraph W}
    {x : W} {A B D : Finset W} (hx : x ∈ A) (ha : b ≤ A.card) (hb : b ≤ B.card)
    (hA : ∀ y ∈ A, y ∉ D) (hB : ∀ y ∈ B, y ∉ D)
    (hr : ∀ y ∈ A, ∀ z ∈ B, P.Adj y z) :
    ∃ f : Fin b × Bool → W, f (o,false) = x ∧
      (Function.Injective f ∧ (∀ i j : Fin b × Bool, i.2 ≠ j.2 → P.Adj (f i) (f j))) ∧
      ∀ i, f i ∉ D := by
  obtain ⟨u,hu,hu'⟩ := rooted_selection o hx ha
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.zero_le o.val |>.trans_lt o.isLt) hb)
  obtain ⟨v,_,hv⟩ := rooted_selection o hy hb
  let f := fun z : Fin b × Bool => if z.2 then v z.1 else u z.1
  have hp : ∀ i j, P.Adj (u i) (v j) := fun i j => hr _ (hu' i) _ (hv j)
  have he : ∀ i j : Fin b × Bool, i.2 ≠ j.2 → P.Adj (f i) (f j) := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ ne
    · exact (ne rfl).elim
    · exact hp _ _
    · exact (hp _ _).symm
    · exact (ne rfl).elim
  refine ⟨f,hu,⟨?_,he⟩,?_⟩
  · intro i j h
    have eq : i.2 = j.2 := by by_contra! ht; exact (he i j ht).ne h
    refine Prod.ext ?_ eq
    unfold f at h
    rw [eq] at h
    split at h
    · exact v.injective h
    · exact u.injective h
  · rintro ⟨i,_|_⟩
    · exact hA _ (hu' i)
    · exact hB _ (hv i)

theorem wing_lift {V W : Type} [Fintype V] {b : ℕ} (o : Fin b)
    {H : SimpleGraph V} {P : SimpleGraph W} (e : H.Copy P)
    {J : SimpleGraph (V × (Fin b × Bool))}
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (h : ∀ v, ∀ D : Finset W, e v ∉ D → D.card ≤ Fintype.card (V × (Fin b × Bool)) →
      ∃ A B : Finset W, e v ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
        (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, P.Adj y z)) : J ⊑ P := by
  let p := fun f : Fin b × Bool → W =>
    Function.Injective f ∧ (∀ i j : Fin b × Bool, i.2 ≠ j.2 → P.Adj (f i) (f j))
  have good : ∀ v, ∀ D : Finset W, e v ∉ D → D.card ≤ Fintype.card (V × (Fin b × Bool)) →
      ∃ f : Fin b × Bool → W, f (o,false) = e v ∧ p f ∧ (∀ i, f i ∉ D) := by
    intro v D hd hm
    obtain ⟨A,B,hx,ha,hb,hA,hB,hr⟩ := h v D hd hm
    exact rooted_biclique o hx ha hb hA hB hr
  obtain ⟨g,hg,hp,hi⟩ := simultaneous e.injective (o,false) p good
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    rcases hJ _ _ he with ⟨he,h⟩|⟨h1,h2,h⟩
    · change x = y at he
      subst y
      exact (hp x).2 i j h
    · change i = _ at h1
      change j = _ at h2
      subst i j
      rw [hg,hg]
      exact e.toHom.map_adj h
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    have eq : x = y := by by_contra! hn; exact hi (x,i) (y,j) hn he
    subst y
    exact Prod.ext rfl ((hp x).1 he)

end ZRam

namespace ZRam

theorem wing_small {V : Type} [Fintype V] {b D : ℕ} (o : Fin b) (hD : 2*b ≤ D)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {J : SimpleGraph (V × (Fin b × Bool))} [DecidableRel J.Adj]
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (hd : ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ D)
    (s : Finset (V × (Fin b × Bool))) (hs : s.Nonempty) :
    ∃ x ∈ s, (s.filter (J.Adj x)).card ≤ D := by
  classical
  by_cases ha : ∃ x ∈ s, x.2 ≠ (o,false)
  · obtain ⟨x,hx,ne⟩ := ha
    have h : ∀ y ∈ s.filter (J.Adj x), x.1 = y.1 := by
      intro y hy
      exact (hJ x y (mem_filter.mp hy).2).resolve_right (fun t => ne t.1) |>.1
    refine ⟨x,hx,le_trans (b := (univ : Finset (Fin b × Bool)).card) ?_ (by simpa [mul_comm] using hD)⟩
    exact card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      (fun u hu v hv he => Prod.ext ((h u hu).symm.trans (h v hv)) he)
  push Not at ha
  obtain ⟨x,hx,ht⟩ := hd (s.image Prod.fst) (hs.image _)
  obtain ⟨a,h0,rfl⟩ := mem_image.mp hx
  refine ⟨a,h0,le_trans ?_ ht⟩
  apply card_le_card_of_injOn Prod.fst
  · intro c hc
    obtain ⟨h1,h2⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_image_of_mem _ h1,?_⟩
    rcases hJ _ _ h2 with ⟨_,h⟩|⟨_,_,h⟩
    · rw [ha a h0,ha c h1] at h
      exact (h rfl).elim
    · exact h
  · intro u hu v hv e
    exact Prod.ext e ((ha u (mem_filter.mp hu).1).trans (ha v (mem_filter.mp hv).1).symm)

theorem wing_cost {V : Type} [Fintype V] {b L D K : ℕ} (o : Fin b)
    {H : SimpleGraph V} {J : SimpleGraph (V × (Fin b × Bool))} [DecidableRel J.Adj]
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (hd : ∀ s : Finset (V × (Fin b × Bool)), s.Nonempty →
      ∃ x ∈ s, (s.filter (J.Adj x)).card ≤ D)
    (hK : 0 < K) :
    let M := Fintype.card (V × (Fin b × Bool))
    64*(M+b+1) ≤ L → 64^b*(M+b) < L →
    (↑((M+1)*(L+1) : ℕ) : ℝ) ≤ K*(15/16:ℝ)^D →
    ramseyNumber J ≤ ramseyNumber H + 2*K := by
  classical
  intro M h1 h2 hp
  apply Nat.sInf_le
  intro P
  by_contra hn
  obtain ⟨h,hu⟩ := not_or.mp hn
  let W := Fin (ramseyNumber H + 2*K)
  have : NeZero (ramseyNumber H+2*K) := ⟨by omega⟩
  let Good := fun (Q : SimpleGraph W) (x : W) => ∀ D : Finset W, x ∉ D → D.card ≤ M →
      ∃ A B : Finset W, x ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
        (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, Q.Adj y z)
  let Bad := fun Q => univ.filter (fun x => ¬Good Q x)
  have small : ∀ Q : SimpleGraph W, ¬ J ⊑ Qᶜ → (Bad Q).card < K := by
    intro Q hn
    by_contra! he
    have ha : ∀ x ∈ Bad Q, ∃ D : Finset W, x ∉ D ∧ D.card ≤ M ∧
        ¬∃ A B : Finset W, x ∈ A ∧ b ≤ A.card ∧ b ≤ B.card ∧
          (∀ y ∈ A, y ∉ D) ∧ (∀ y ∈ B, y ∉ D) ∧ (∀ y ∈ A, ∀ z ∈ B, Q.Adj y z) := by
      intro x hx
      have h' := (mem_filter.mp hx).2
      unfold Good at h'
      simp only [not_forall,exists_prop] at h'
      exact h'
    exact hn (dense_embed J Qᶜ (bad_dense Q h1 h2 ha) hd
      (hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity))))
  let U := univ \ (Bad P ∪ Bad Pᶜ)
  have hU : ramseyNumber H ≤ U.card := by
    have hc := small P hu
    have he := small Pᶜ (by rwa [compl_compl])
    have ht := (card_le_card_sdiff_add_card (s := univ) (t := Bad P ∪ Bad Pᶜ)).trans
      (Nat.add_le_add_left (card_union_le _ _) _)
    rw [card_univ,Fintype.card_fin] at ht
    unfold U
    omega
  have hok : ∀ Q : SimpleGraph W, ∀ x, x ∉ Bad Q → Good Q x := by
    intro Q x hx
    by_contra hn'
    exact hx (mem_filter.mpr ⟨mem_univ _,hn'⟩)
  rcases on_set H P hU with ⟨e,he⟩|⟨e,he⟩
  · exact h (wing_lift o e hJ (fun v => hok P (e v)
      (fun hv => (mem_sdiff.mp (he v)).2 (mem_union_left _ hv))))
  · exact hu (wing_lift o e hJ (fun v => hok Pᶜ (e v)
      (fun hv => (mem_sdiff.mp (he v)).2 (mem_union_right _ hv))))

end ZRam

namespace ZRam

theorem scales {M b : ℕ} (hb : 1 ≤ b) (ht : M + b + 1 ≤ 2^(4*b)) :
    64*(M+b+1) ≤ 2^(12*b) ∧ 64^b*(M+b) < 2^(12*b) ∧
    (↑((M+1)*(2^(12*b)+1) : ℕ) : ℝ) ≤ (↑(2^(57*b) : ℕ) : ℝ)*(15/16:ℝ)^(320*b) := by
  have h2 : 64^b*(M+b) < 2^(12*b) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (show M+b < 2^(4*b) by omega) (by positivity : 0 < 64^b))
    rw [show 64=2^6 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,h2,?_⟩
  · apply (Nat.mul_le_mul_left _ ht).trans
    rw [show 64=2^6 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 2^(12*b)+1 ≤ 2^(13*b) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12*b+1 ≤ 13*b)
    rw [pow_succ] at h
    have : 0 < 2^(12*b) := by positivity
    omega
  have hm := Nat.mul_le_mul (show M+1 ≤ 2^(4*b) by omega) hc
  rw [← pow_add,show 4*b+13*b=17*b by omega] at hm
  apply le_trans (b := (2:ℝ)^(17*b)) (by exact_mod_cast hm)
  rw [Nat.cast_pow,Nat.cast_ofNat,show 57*b = 17*b+40*b by omega,pow_add,
    show 320*b = 8*(40*b) by omega,pow_mul (15/16:ℝ),mul_assoc,← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem smooth_cost {V : Type} [Fintype V] {b : ℕ} (o : Fin b) (hb : 4 ≤ b)
    {H : SimpleGraph V} {J : SimpleGraph (V × (Fin b × Bool))}
    (hJ : ∀ a c, J.Adj a c →
      (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1))
    (hn : Fintype.card V ≤ 2^b)
    (hl : 2^(128*b) ≤ ramseyNumber H) (hu : ramseyNumber H < 2^(128*(b+1))) :
    ramseyNumber J ≤ ramseyNumber H + Nat.sqrt (ramseyNumber H) := by
  classical
  let M := Fintype.card (V × (Fin b × Bool))
  have ht : M+b+1 ≤ 2^(4*b) := by
    have hb' := (Nat.lt_two_pow_self (n := b))
    have h2 : 2 ≤ 2^b := by omega
    have hm : M ≤ 2^(3*b) := by
      unfold M
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      apply (Nat.mul_le_mul hn (Nat.mul_le_mul hb'.le h2)).trans
      rw [← pow_add,← pow_add,show b+(b+b)=3*b by omega]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 3*b)
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*b+1 ≤ 4*b)
    rw [pow_succ] at hu
    omega
  obtain ⟨h1,h2,h3⟩ := scales (by omega : 1 ≤ b) ht
  have hd : ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ 320*b := by
    intro s hs
    obtain ⟨x,hx,h⟩ := induced_small H hu s hs
    exact ⟨x,hx,by omega⟩
  have hd' := wing_small o (by omega : 2*b ≤ 320*b) hJ hd
  apply (wing_cost o hJ hd' (by positivity : 0 < 2^(57*b)) h1 h2 h3).trans
  apply Nat.add_le_add_left
  rw [Nat.le_sqrt,← pow_succ',← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl

end ZRam

namespace ZRam

theorem expand_set {W : Type} [Fintype W] (P : SimpleGraph W)
    (h : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) →
      16*A.card < Fintype.card W ∨ 16*B.card < Fintype.card W) :
    ∃ S : Finset W, 3*Fintype.card W ≤ 4*S.card ∧
      ∀ A ⊆ S, ∀ B ⊆ S, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) →
        (A.Nonempty → 5*A.card ≤ S.card → 4*A.card + B.card < S.card) ∧
        (8*A.card < S.card ∨ 8*B.card < S.card) := by
  classical
  let m := Fintype.card W
  let K := univ.filter (fun p : Finset W × Finset W =>
    Disjoint p.1 p.2 ∧ (∀ x ∈ p.1, ∀ y ∈ p.2, ¬P.Adj x y) ∧
      16*p.1.card ≤ m ∧ m ≤ 4*p.1.card+p.2.card)
  have hk : (∅,univ) ∈ K := by simp [K,m]
  obtain ⟨⟨X,S⟩,hx,hmax⟩ := exists_max_image K (fun p => p.1.card) ⟨_,hk⟩
  obtain ⟨hd,hp,hc,he⟩ := (mem_filter.mp hx).2
  change Disjoint X S at hd
  change 16*X.card ≤ Fintype.card W at hc
  change Fintype.card W ≤ 4*X.card+S.card at he
  have hs : 3*Fintype.card W ≤ 4*S.card := by omega
  refine ⟨S,hs,?_⟩
  intro A ha B hb hd' hp'
  constructor
  · intro hn hl
    by_contra! hu
    have heq := card_union_of_disjoint (disjoint_of_subset_right ha hd)
    have hd'' : Disjoint (X ∪ A) B :=
      disjoint_union_left.mpr ⟨disjoint_of_subset_right hb hd,hd'⟩
    have hp'' : ∀ x ∈ X ∪ A, ∀ y ∈ B, ¬ P.Adj x y := by
      intro x hx y hy
      rcases mem_union.mp hx with j|j
      · exact hp x j y (hb hy)
      · exact hp' x j y hy
    have hj : 16*(X ∪ A).card ≤ Fintype.card W := by
      have hh := h (X ∪ A) B hd'' hp''
      omega
    have hm := hmax (X ∪ A,B) (mem_filter.mpr ⟨mem_univ _,hd'',hp'',hj,
      show Fintype.card W ≤ 4*(X ∪ A).card+B.card by omega⟩)
    change (X ∪ A).card ≤ X.card at hm
    have ha0 := card_pos.mpr hn
    omega
  · have hh := h A B hd' hp'
    omega

theorem expand_host {W : Type} [Fintype W] (P : SimpleGraph W)
    (h : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) →
      16*A.card < Fintype.card W ∨ 16*B.card < Fintype.card W) :
    ∃ S : Finset W, 3*Fintype.card W ≤ 4*S.card ∧
      ∀ A B : Finset ↥S, Disjoint A B →
        (∀ a ∈ A, ∀ c ∈ B, ¬(P.induce (↑S : Set W)).Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card ↥S → 4*A.card+B.card < Fintype.card ↥S) ∧
        (8*A.card < Fintype.card ↥S ∨ 8*B.card < Fintype.card ↥S) := by
  classical
  obtain ⟨S,hs,he⟩ := expand_set P h
  refine ⟨S,hs,?_⟩
  intro A B hd hp
  let f := Function.Embedding.subtype (· ∈ S)
  have hf : ∀ T : Finset ↥S, T.map f ⊆ S := by
    intro T x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact a.property
  have hg : ∀ a ∈ A.map f, ∀ c ∈ B.map f, ¬ P.Adj a c := by
    intro a ha c hc
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hc
    exact hp u hu v hv
  have hdm : Disjoint (A.map f) (B.map f) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,h⟩ := mem_map.mp hb
    exact Finset.disjoint_left.mp hd hx (f.injective h ▸ hy)
  simpa only [card_map,map_nonempty,Fintype.card_coe] using
    he _ (hf A) _ (hf B) hdm hg

end ZRam

namespace ZRam

theorem star_restrict {V W : Type} {H : SimpleGraph V} {P : SimpleGraph W}
    (h : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) (A : Set W) :
    ∀ e : H.Copy (P.induce A), ∀ z, ¬ ∀ i, (P.induce A).Adj z (e i) :=
  fun e z he => h ((Copy.induce P A).comp e) z.val he

theorem blue_restrict {V W : Type} {H : SimpleGraph V} {P : SimpleGraph W}
    (h : ¬ H ⊑ Pᶜ) (A : Set W) : ¬ H ⊑ (P.induce A)ᶜ := by
  intro he
  apply h
  apply he.trans
  refine ⟨⟨⟨Subtype.val,?_⟩,Subtype.val_injective⟩⟩
  intro u v e
  exact (P.compl_adj _ _).mpr ⟨mt Subtype.ext e.ne,((P.induce A).compl_adj _ _ |>.mp e).2⟩

end ZRam

namespace ZRam

theorem size_upper {V : Type} [Fintype V] (H : SimpleGraph V) :
    ramseyNumber H ≤ 2^(2*Fintype.card V) := by
  let a := Fintype.card V
  rw [two_mul]
  apply le_trans _ (Nat.choose_le_two_pow _ a)
  apply Nat.sInf_le
  intro P
  rcases two_colours P a a univ (by simp [a]) with ⟨A,_,ha,h⟩|⟨A,_,ha,h⟩
  · exact Or.inl (from_clique H ha.le h)
  · exact Or.inr (from_clique H ha.le h)

theorem high_scale {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : 8 ≤ Fintype.card V)
    (hl : 2^(128*(Nat.log 2 (Fintype.card V)+1)) ≤ ramseyNumber H) :
    ∃ b : ℕ, 4 ≤ b ∧ b ≤ Fintype.card V ∧ Fintype.card V ≤ 2^b ∧
      2^(128*b) ≤ ramseyNumber H ∧ ramseyNumber H < 2^(128*(b+1)) := by
  let b := Nat.log 2 (ramseyNumber H) / 128
  have hs := Nat.le_log_of_pow_le (by decide : 1<2) hl
  have h3 := Nat.le_log_of_pow_le (x := 3) (by decide : 1<2) hn
  have hb : Nat.log 2 (Fintype.card V)+1 ≤ b := by unfold b; omega
  have hr : ramseyNumber H ≠ 0 := by have := lower H; omega
  have he : 2^(128*b) ≤ ramseyNumber H :=
    (Nat.le_log_iff_pow_le (by decide) hr).mp (by unfold b; omega)
  have h0 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans (size_upper H))
  refine ⟨b,by omega,by omega,?_,he,?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le.trans
      (Nat.pow_le_pow_right (by decide) hb)
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold b; omega))

theorem smooth_extension {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : 8 ≤ Fintype.card V)
    (hl : 2^(128*(Nat.log 2 (Fintype.card V)+1)) ≤ ramseyNumber H) :
    ∃ (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      4 ≤ b ∧ b ≤ Fintype.card V ∧ Fintype.card V ≤ 2^b ∧
      2^(128*b) ≤ ramseyNumber J ∧ ramseyNumber J ≤ 2^(161*b) ∧
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) ∧
      H ⊑ J ∧ ramseyNumber J ≤ ramseyNumber H + Nat.sqrt (ramseyNumber H) := by
  obtain ⟨b,hb,hn',hs,h0,h1⟩ := high_scale H hn hl
  let o : Fin b := ⟨0,by omega⟩
  let J : SimpleGraph (V × (Fin b × Bool)) :=
    { Adj := fun a c => (a.1 = c.1 ∧ a.2.2 ≠ c.2.2) ∨
        (a.2 = (o,false) ∧ c.2 = (o,false) ∧ H.Adj a.1 c.1)
      symm := ⟨by
        rintro a c (⟨e,h⟩|⟨e,e',h⟩)
        · exact Or.inl ⟨e.symm,h.symm⟩
        · exact Or.inr ⟨e',e,h.symm⟩⟩
      loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) (fun h => h.2.2.ne rfl)⟩ }
  have he : H ⊑ J := ⟨⟨⟨fun x => (x,o,false),fun h => Or.inr ⟨rfl,rfl,h⟩⟩,
    fun _ _ e => congrArg Prod.fst e⟩⟩
  have hc := smooth_cost (H := H) (J := J) o hb (fun _ _ h => h) hs h0 h1
  refine ⟨b,J,hb,hn',hs,h0.trans (subgraph_le he),?_,fun _ _ e h => Or.inl ⟨e,h⟩,he,hc⟩
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 128*(b+1)+1 ≤ 161*b)
  rw [pow_succ] at ht
  have := Nat.sqrt_le_self (ramseyNumber H)
  omega

end ZRam

namespace ZRam

theorem local_bound {C : ℕ} (hh : ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W), (¬ J ⊑ Pᶜ) →
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) → Fintype.card W ≤ B)
    {V W : Type} [Fintype V] [Fintype W] [Nonempty W] (H : SimpleGraph V) (P : SimpleGraph W)
    (hn : 8 ≤ Fintype.card V) (hb : ¬ H ⊑ Pᶜ) (hr : ∀ e : H.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    Fintype.card W ≤ (2*C+257)*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber H := by
  classical
  let L := Nat.log 2 (Fintype.card V)+1
  let R := ramseyNumber H
  by_cases he : 2^(128*L) ≤ R
  · obtain ⟨b,J,hb',hn',hs,h0,h1,hJ,hc,hk⟩ := smooth_extension H hn he
    have hbu : ¬ J ⊑ Pᶜ := fun e => hb (hc.trans e)
    have hru : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i) :=
      fun e z h => hr (e.comp hc.some) z (fun i => h (hc.some i))
    have h := hh V b J hn hb' hn' hs h0 h1 hJ W P hbu hru
    have hr' : ramseyNumber J ≤ 2*R := by
      have := Nat.sqrt_le_self R
      unfold R at *
      omega
    apply (h.trans (Nat.mul_le_mul_left _ hr')).trans
    change C*L*(2*R) ≤ (2*C+257)*L*R
    rw [add_mul,add_mul]
    exact le_trans (le_of_eq (by ring : C*L*(2*R)=2*C*L*R)) (Nat.le_add_right _ _)
  obtain ⟨s,hs,hc⟩ := core_degree hb hr
  obtain ⟨x,hx,hdeg⟩ := induced_small H (lt_of_not_ge he) s hs
  have hp : Fintype.card V ≤ L*R := (lower H).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  apply (hc x hx).le.trans
  apply (Nat.add_le_add ((card_le_univ _).trans hp)
    (Nat.mul_le_mul hdeg (Nat.sub_le _ _))).trans
  change L*R+2*(128*L)*R ≤ (2*C+257)*L*R
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.mul_le_mul_right L (Nat.le_add_left 257 (2*C))))
  exact le_of_eq (by ring)

theorem to_discrete {C : ℕ} (hh : ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W), (¬ J ⊑ Pᶜ) →
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) → Fintype.card W ≤ B) :
    ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ (4*C+516) * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) := by
  intro n hn G v
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  let L := Nat.log 2 n + 1
  let R := ramseyNumber H
  have ht : 1 ≤ L*R := by
    have hr : n ≤ R := by simpa only [residual_size] using lower H
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (by omega))
  change ramseyNumber G ≤ (4*C+516)*L*R
  have h : ramseyNumber G ≤ 2*((2*C+257)*L*R)+2 := by
    by_cases hG : 2 < ramseyNumber G
    · obtain ⟨m,l,hl,he,_,P,hb,hr,hm⟩ := core_witness G v hG
      have : NeZero m := ⟨hm.ne'⟩
      have h := local_bound hh H P (by rw [residual_size]; exact hn) hb hr
      rw [Fintype.card_fin,residual_size] at h
      change m ≤ (2*C+257)*L*R at h
      omega
    · omega
  nlinarith only [h,ht]

end ZRam

namespace ZRam

theorem log_bracket {n : ℕ} (hn : 8 ≤ n) :
    Real.log n ≤ (↑(Nat.log 2 n + 1) : ℝ) * Real.log 2 ∧
    (↑(Nat.log 2 n + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log n := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤n by omega))
  constructor
  · rw [← Real.log_pow]
    apply Real.log_le_log h0
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  · have h : Real.log ((2:ℝ)^(Nat.log 2 n)) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
    rw [Real.log_pow] at h
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem discrete_suffices {C : ℕ} (hd : ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ C * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1))))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ≤ C * Real.log (n : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((C:ℝ)+1)*2 / Real.log 2,by positivity,8,?_⟩
  intro n hn
  unfold f
  apply ciSup_le
  intro G
  apply ciSup_le
  intro v
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  let L : ℝ := ↑(Nat.log 2 n + 1)
  have hR : n ≤ ramseyNumber H := by simpa only [residual_size] using lower H
  have hr : (0:ℝ) < ramseyNumber H := by exact_mod_cast (show 0 < ramseyNumber H by omega)
  have hu : (ramseyNumber G:ℝ) / ramseyNumber H ≤ C*L :=
    (div_le_iff₀ hr).mpr (by unfold L; exact_mod_cast hd n hn G v)
  apply hu.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h2).mpr
  have h := mul_le_mul_of_nonneg_left (log_bracket hn).2 (Nat.cast_nonneg C (α := ℝ))
  have h₀ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
  unfold L
  linarith

theorem discrete_necessary (h : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ≤ C * Real.log (n : ℝ)) :
    ∃ C : ℕ, ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ C * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))) := by
  obtain ⟨c,hc,N,hN⟩ := h
  obtain ⟨a,ha⟩ := exists_nat_gt (c * Real.log 2)
  let C := a+2^(2*N)
  refine ⟨C,?_⟩
  intro n hn G v
  let L := Nat.log 2 n + 1
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  have hR : n ≤ ramseyNumber H := by simpa only [residual_size] using lower H
  have hR' : 0 < ramseyNumber H := by omega
  by_cases he : N ≤ n
  · have hr : (0:ℝ) < ramseyNumber H := by exact_mod_cast hR'
    have h0 := (pointwise_le G v).trans (hN n he)
    have h1 : (ramseyNumber G:ℝ) / ramseyNumber H ≤ (C:ℝ)*L := by
      apply h0.trans
      apply (mul_le_mul_of_nonneg_left (log_bracket hn).1 hc.le).trans
      rw [mul_comm (L:ℝ) (Real.log 2),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (ha.le.trans (by exact_mod_cast Nat.le_add_right a (2^(2*N)))) (by positivity)
    have h2 := (div_le_iff₀ hr).mp h1
    exact_mod_cast h2
  · have h0 : ramseyNumber G ≤ C := by
      apply (size_upper G).trans
      apply le_trans _ (Nat.le_add_left _ _)
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h0.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ hR'))

end ZRam

namespace ZRam

theorem cone_forces_blue {C : ℕ} (hd : ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ C * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1)))))
    {V W : Type} [Fintype V] [Fintype W] (J : SimpleGraph V) (hn : 8 ≤ Fintype.card V)
    (P : SimpleGraph W) (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (hm : C*(Nat.log 2 (Fintype.card V)+1)*ramseyNumber J ≤ Fintype.card W) : J ⊑ Pᶜ := by
  classical
  let n := Fintype.card V
  let v : Fin (n+1) := 0
  let e := Fintype.equivOfCardEq
    (show Fintype.card ↥({v}ᶜ : Set (Fin (n+1))) = Fintype.card V from residual_size v)
  let G : SimpleGraph (Fin (n+1)) :=
    { Adj := fun x y => x ≠ y ∧ ∀ (hx : x ≠ v) (hy : y ≠ v), J.Adj (e ⟨x,hx⟩) (e ⟨y,hy⟩)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun _ _ => (h.2 _ _).symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let H := G.induce ({v}ᶜ : Set (Fin (n+1)))
  have h : H ⊑ J := ⟨⟨⟨e,fun {x y} h => h.2 x.property y.property⟩,e.injective⟩⟩
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set (Fin (n+1)))))
  have hJ : ∀ x y, J.Adj x y → G.Adj (f x) (f y) := by
    intro x y h
    refine ⟨f.injective.ne h.ne,?_⟩
    intro hx hy
    change J.Adj (e (e.symm x)) (e (e.symm y))
    simpa only [Equiv.apply_symm_apply] using h
  let u : J.Copy G := ⟨⟨f,fun h => hJ _ _ h⟩,f.injective⟩
  have ha : ∀ x, G.Adj v (u x) :=
    fun x => ⟨Ne.symm (show f x ≠ v from (e.symm x).property),fun h => (h rfl).elim⟩
  have he : ramseyNumber G ≤ Fintype.card W :=
    (hd n hn G v).trans ((Nat.mul_le_mul_left _ (subgraph_le h)).trans hm)
  rcases on_host G P he with h|h
  · exact (hr (h.some.comp u) (h.some v) (fun x => h.some.toHom.map_adj (ha x))).elim
  · exact ⟨h.some.comp u⟩

theorem measure_blocks {n b : ℕ} (hn : 8 ≤ n) (hb : 4 ≤ b) (hu : b ≤ n) :
    8 ≤ n*(b*2) ∧ Nat.log 2 (n*(b*2))+1 ≤ 3*(Nat.log 2 n+1) := by
  have h : 8 ≤ n*(b*2) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  let k := Nat.log 2 n+1
  have ht : n < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have hp : n*(b*2) < 2^(3*k) := by
    rw [show 3*k=k+(k+k) by omega,pow_add 2 k (k+k),pow_add 2 k k]
    exact Nat.mul_lt_mul_of_lt_of_le ht (Nat.mul_le_mul (by omega) (by omega)) (by positivity)
  exact ⟨h,Nat.log_lt_of_lt_pow (by omega) hp⟩

theorem tests_necessary {c : ℕ} (hd : ∀ n : ℕ, 8 ≤ n → ∀ (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)),
    ramseyNumber G ≤ c * (Nat.log 2 n+1) * ramseyNumber (G.induce ({v}ᶜ : Set (Fin (n+1))))) :
    let C := 3*c
    ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W), (¬ J ⊑ Pᶜ) →
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) → Fintype.card W ≤ B := by
  intro C V inst b J hn hb hu _ _ _ _ B W inst' P hp hr
  obtain ⟨h1,h2⟩ := measure_blocks hn hb hu
  have hJ : 8 ≤ Fintype.card (V × (Fin b × Bool)) := by simpa using h1
  have hle : c*(Nat.log 2 (Fintype.card (V × (Fin b × Bool)))+1)*ramseyNumber J ≤ B := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    apply Nat.mul_le_mul_right
    unfold C
    rw [mul_comm 3 c,mul_assoc]
    exact Nat.mul_le_mul_left _ h2
  by_contra! h
  exact hp (cone_forces_blue hd J hJ P hr (hle.trans h.le))

end ZRam

open ZRam

/-- The expander test. Each fibre contains all edges of a balanced biclique.
A small red set has more than three times its size in external red neighbours.
Any two disjoint sets of at least an eighth of the host have a red edge between them. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
      8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
      2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
      (∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c) →
      let B := C * (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
      ∀ (W : Type) [Fintype W] (P : SimpleGraph W),
      (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
      (∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬P.Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card W → 4*A.card + B.card < Fintype.card W) ∧
        (8*A.card < Fintype.card W ∨ 8*B.card < Fintype.card W)) →
      B < Fintype.card W → J ⊑ Pᶜ

/-- Finite sparse overlay step. Each source has a small forbidden list.
The sampled edges hit all large rectangles outside the lists. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X], 0 < Fintype.card X →
    ∀ E : X → Finset X, (∀ x, 64*(E x).card ≤ Fintype.card X) →
    ∃ f : X → Fin 8192 → X, ∀ A B : Finset X,
      Fintype.card X ≤ 32*A.card → Fintype.card X ≤ 32*B.card →
      ∃ x ∈ A, ∃ i, f x i ∈ B ∧ f x i ∉ E x

namespace Overlay

theorem row_estimate {c n : ℕ} (h : 64*c ≤ 63*n) :
    2^128 * c^8192 ≤ n^8192 := by
  have ht : 2*c^64 ≤ n^64 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64^64)
    calc
      _ = 2*(64*c)^64 := by rw [mul_pow]; ac_rfl
      _ ≤ 2*(63*n)^64 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide : 2*63^64 ≤ 64^64)
  have hh := Nat.pow_le_pow_left ht 128
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  rw [show (8192:ℕ) = 64*128 by decide]
  exact hh

theorem bad_count {X : Type} [Fintype X] [DecidableEq X] (E : X → Finset X)
    (he : ∀ x, 64*(E x).card ≤ Fintype.card X)
    (A B : Finset X) (ha : Fintype.card X ≤ 32*A.card) (hb : Fintype.card X ≤ 32*B.card)
    (T : Finset (X → Fin 8192 → X))
    (ht : ∀ f ∈ T, ∀ x ∈ A, ∀ i, f x i ∈ B → f x i ∈ E x) :
    8^Fintype.card X * T.card ≤ Fintype.card (X → Fin 8192 → X) := by
  classical
  let n := Fintype.card X
  let C : X → Finset X := fun x => if x ∈ A then (B \ E x)ᶜ else univ
  let D : X → Finset (Fin 8192 → X) := fun x =>
    Fintype.piFinset (fun _ => C x)
  have hs : T ⊆ Fintype.piFinset D := by
    intro f hf
    refine Fintype.mem_piFinset.mpr ?_
    intro x
    unfold D
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hx : x ∈ A
    · rw [show C x = (B \ E x)ᶜ from if_pos hx,mem_compl]
      exact fun h => (mem_sdiff.mp h).2 (ht f hf x hx i (mem_sdiff.mp h).1)
    · rw [show C x = univ from if_neg hx]
      exact mem_univ _
  let w : X → ℕ := fun x => if x ∈ A then 2^128 else 1
  have hw : 8^Fintype.card X ≤ ∏ x, w x := by
    unfold w
    rw [prod_ite_mem univ A (fun _ => (2:ℕ)^128),univ_inter,prod_const,← pow_mul,
      show (8:ℕ) = 2^3 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul hw (card_le_card hs)).trans
  rw [Fintype.card_piFinset,← prod_mul_distrib,Fintype.card_pi]
  apply prod_le_prod'
  intro x _
  rw [show (D x).card = (C x).card^8192 by
        simp only [D,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin],
      Fintype.card_pi_const]
  unfold w C
  split_ifs with hx
  · apply row_estimate
    rw [card_compl]
    have := card_le_card_sdiff_add_card (s := B) (t := E x)
    have := he x
    omega
  · rw [one_mul,card_univ]

end Overlay

theorem overlay_exists : H2 := by
  classical
  intro X inst hn E he
  let n := Fintype.card X
  let I := (univ : Finset (Finset X × Finset X)).filter (fun p =>
    n ≤ 32*p.1.card ∧ n ≤ 32*p.2.card)
  let T : Finset X × Finset X → Finset (X → Fin 8192 → X) := fun p =>
    univ.filter (fun f => ∀ x ∈ p.1, ∀ i, f x i ∈ p.2 → f x i ∈ E x)
  let M := Fintype.card (X → Fin 8192 → X)
  have hi : I.card < 8^n := by
    apply (card_le_univ _).trans_lt
    rw [Fintype.card_prod,Fintype.card_finset,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  have hm : 0 < M := by
    unfold M
    rw [Fintype.card_fun,Fintype.card_fun]
    exact pow_pos (pow_pos hn _) _
  have hu : (I.biUnion T).card < M := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (8^n))
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt
    rw [mul_sum]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hi hm)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    obtain ⟨ha,hb⟩ := (mem_filter.mp hp).2
    exact Overlay.bad_count E he p.1 p.2 ha hb (T p) (fun _ hf => (mem_filter.mp hf).2)
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card
    (show (I.biUnion T).card < univ.card by rw [card_univ]; exact hu)
  refine ⟨f,?_⟩
  intro A B ha hb
  by_contra! h
  exact hf (mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,ha,hb⟩,
    mem_filter.mpr ⟨mem_univ _,h⟩⟩)

namespace Overlay

/-- After trimming vertices with high indegree, both ends of every
sampled arc have a short list containing all their incident partners. -/
theorem trim {X I : Type} [Fintype X] [Fintype I] (f : X → I → X)
    (hi : Fintype.card I = 8192) :
    ∃ (S : Finset X) (U : X → Finset X), Fintype.card X ≤ 2*S.card ∧
      (∀ x ∈ S, (U x).card ≤ 24576) ∧
      ∀ x y, ((∃ i, f x i = y) ∨ (∃ i, f y i = x)) → y ∈ U x := by
  classical
  let g := fun p : X × I => f p.1 p.2
  let D := fun x => univ.filter (fun p => g p = x)
  let S := univ.filter (fun x => (D x).card ≤ 16384)
  let U := fun x => univ.image (f x) ∪ (D x).image Prod.fst
  refine ⟨S,U,?_,?_,?_⟩
  · have hs : Sᶜ.card*16384 ≤ Fintype.card X*8192 := by
      calc
        _ ≤ ∑ x ∈ Sᶜ, (D x).card := by
          rw [← smul_eq_mul,← sum_const]
          apply sum_le_sum
          intro x hx
          have h : ¬ (D x).card ≤ 16384 :=
            fun he => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,he⟩)
          omega
        _ ≤ _ := by
          unfold D
          rw [sum_card_fiberwise_eq_card_filter univ Sᶜ g]
          apply (card_le_univ _).trans
          rw [Fintype.card_prod,hi]
    rw [card_compl] at hs
    omega
  · intro x hx
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    rw [card_univ,hi]
    exact Nat.add_le_add_left (mem_filter.mp hx).2 _
  · rintro x y (⟨i,rfl⟩|⟨i,e⟩)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    · exact mem_union_right _ (mem_image.mpr
        ⟨(y,i),mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)

end Overlay

namespace Overlay

theorem force_cut {V W : Type} {J : SimpleGraph V} {P : SimpleGraph W}
    {K : ℕ} (test : ∀ (Y : Type) [Fintype Y] (Q : SimpleGraph Y),
      (∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) →
      (∀ A B : Finset Y, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬Q.Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card Y → 4*A.card + B.card < Fintype.card Y) ∧
        (8*A.card < Fintype.card Y ∨ 8*B.card < Fintype.card Y)) →
      K < Fintype.card Y → J ⊑ Qᶜ)
    (hp : ¬ J ⊑ Pᶜ) (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (S : Finset W) (hs : 2*K < S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) ∧
      S.card ≤ 16*A.card ∧ S.card ≤ 16*B.card := by
  classical
  let Q : SimpleGraph ↥S := P.induce (S : Set W)
  have he : ¬ ∀ A B : Finset ↥S, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬ Q.Adj a c) →
      16*A.card < Fintype.card ↥S ∨ 16*B.card < Fintype.card ↥S := by
    intro h
    obtain ⟨T,ht,hx⟩ := expand_host Q h
    have hk : K < Fintype.card ↥T := by
      rw [Fintype.card_coe] at ht ⊢
      omega
    exact blue_restrict (blue_restrict hp S) T
      (test ↥T _ (star_restrict (star_restrict hr S) T) hx hk)
  push Not at he
  obtain ⟨A,B,hd,hp',ha,hb⟩ := he
  let g := Function.Embedding.subtype (· ∈ S)
  have hg : ∀ T : Finset ↥S, T.map g ⊆ S := by
    intro T x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact a.property
  refine ⟨_,hg A,_,hg B,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,h,rfl⟩ := mem_map.mp hx
    obtain ⟨b,h',e⟩ := mem_map.mp hx'
    exact Finset.disjoint_left.mp hd h (g.injective e ▸ h')
  · intro a ha' b hb'
    obtain ⟨x,h,rfl⟩ := mem_map.mp ha'
    obtain ⟨y,h',rfl⟩ := mem_map.mp hb'
    exact hp' x h y h'
  · simpa only [card_map,Fintype.card_coe] using ha
  · simpa only [card_map,Fintype.card_coe] using hb

end Overlay

namespace Overlay

/-- Repeated cuts give a set in which every two-step walk starts and
ends in the same small part. Only this walk property will be needed. -/
theorem split_parts {W : Type} (P : SimpleGraph W) (K : ℕ)
    (cut : ∀ S : Finset W, 2*K < S.card →
      ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (∀ a ∈ A, ∀ c ∈ B, ¬ P.Adj a c) ∧
        S.card ≤ 16*A.card ∧ S.card ≤ 16*B.card)
    (k : ℕ) (U : Finset W) (hu : 16^k*(K+1) ≤ U.card) :
    ∃ S ⊆ U, S.card = 2^k*(K+1) ∧ ∀ x ∈ S, ∃ T : Finset W,
      T.card ≤ K+1 ∧ x ∈ T ∧ ∀ z ∈ S, P.Adj x z → ∀ y ∈ S, P.Adj z y → y ∈ T := by
  classical
  induction k generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hu ⊢
    obtain ⟨S,hs,h⟩ := exists_subset_card_eq hu
    exact ⟨S,hs,h,fun _ hx => ⟨S,h.le,hx,fun _ _ _ _ hy _ => hy⟩⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hu
    have hk : 1 ≤ 16^k := Nat.one_le_pow _ _ (by decide)
    have hu' : 2*K < U.card := by
      have := Nat.mul_le_mul_right (K+1) hk
      omega
    obtain ⟨A,ha,B,hb,hd,hp,hA,hB⟩ := cut U hu'
    obtain ⟨X,hX,hx,ex⟩ := ih A (by omega)
    obtain ⟨Y,hY,hy,ey⟩ := ih B (by omega)
    have hf : ∀ a ∈ X, ∀ b ∈ Y, ¬ P.Adj a b :=
      fun a h b g => hp a (hX h) b (hY g)
    have left : ∀ a ∈ X, ∀ b ∈ X ∪ Y, P.Adj a b → b ∈ X := by
      intro a h b g e
      exact (mem_union.mp g).resolve_right (fun w => hf a h b w e)
    have right : ∀ b ∈ Y, ∀ a ∈ X ∪ Y, P.Adj b a → a ∈ Y := by
      intro b h a g e
      exact (mem_union.mp g).resolve_left (fun w => hf a w b h e.symm)
    refine ⟨X ∪ Y,union_subset (hX.trans ha) (hY.trans hb),?_,?_⟩
    · rw [card_union_of_disjoint (Disjoint.mono hX hY hd),hx,hy,pow_succ',mul_assoc,two_mul]
    intro x h
    rcases mem_union.mp h with h|h
    · obtain ⟨T,ht,ht',ht''⟩ := ex x h
      refine ⟨T,ht,ht',?_⟩
      intro z hz e y hy e'
      have g := left x h z hz e
      exact ht'' z g e y (left z g y hy e') e'
    · obtain ⟨T,ht,ht',ht''⟩ := ey x h
      refine ⟨T,ht,ht',?_⟩
      intro z hz e y hy e'
      have g := right x h z hz e
      exact ht'' z g e y (right z g y hy e') e'

end Overlay

namespace Overlay

theorem lists {W : Type} {P : SimpleGraph W} (S : Finset W) (m : ℕ)
    (hs : S.card = 64*m)
    (ht : ∀ x ∈ S, ∃ T : Finset W, T.card ≤ m ∧ x ∈ T ∧
      ∀ z ∈ S, P.Adj x z → ∀ y ∈ S, P.Adj z y → y ∈ T) :
    ∃ E : ↥S → Finset ↥S, (∀ x, 64*(E x).card ≤ Fintype.card ↥S) ∧
      (∀ x, x ∈ E x) ∧ ∀ x y z : ↥S, P.Adj x.val z.val → P.Adj y.val z.val → y ∈ E x := by
  classical
  choose T hT using fun x : ↥S => ht x.val x.property
  let E : ↥S → Finset ↥S := fun x => univ.filter (fun y => y.val ∈ T x)
  refine ⟨E,?_,fun x => mem_filter.mpr ⟨mem_univ _,(hT x).2.1⟩,?_⟩
  · intro x
    rw [Fintype.card_coe,hs]
    apply Nat.mul_le_mul_left
    apply le_trans _ (hT x).1
    exact card_le_card_of_injOn Subtype.val
      (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => Subtype.ext h)
  · intro x y z h g
    exact mem_filter.mpr ⟨mem_univ _,(hT x).2.2 _ z.property h _ y.property g.symm⟩

/-- Any new spoke of the cone would have at least b common red neighbours.
Every such neighbour is incident with another added edge at one of its ends. -/
theorem preserve {V X : Type} {b : ℕ} (hb : 49152 < b)
    {J : SimpleGraph (V × (Fin b × Bool))}
    (hf : ∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c)
    {P Q : SimpleGraph X}
    (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (ho : ∀ x y z, Q.Adj x y → P.Adj z x → P.Adj z y → P.Adj x y)
    (hc : ∀ x y, Q.Adj x y → ¬ P.Adj x y →
      ∃ T : Finset X, T.card ≤ 49152 ∧ ∀ z, Q.Adj x z → Q.Adj y z → z ∈ T) :
    ∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i) := by
  classical
  intro e z hz
  have h : ∀ i, P.Adj z (e i) := by
    intro i
    by_contra hn
    obtain ⟨T,ht,ht'⟩ := hc _ _ (hz i) hn
    let g := fun j : Fin b => (i.1,j,!i.2.2)
    have hg : ∀ j, J.Adj i (g j) := by
      intro j
      exact hf _ _ rfl (by simp [g])
    let u : Fin b → ↥T := fun j =>
      ⟨e (g j),ht' _ (hz _) (e.toHom.map_adj (hg j))⟩
    have hi : Function.Injective u := by
      intro a c eq
      exact congrArg (fun p => p.2.1) (e.injective (congrArg Subtype.val eq))
    have hu := Fintype.card_le_of_injective u hi
    rw [Fintype.card_fin,Fintype.card_coe] at hu
    omega
  let e' : J.Copy P := ⟨⟨e,fun {a c} g =>
    ho _ _ z (e.toHom.map_adj g) (h a) (h c)⟩,e.injective⟩
  exact hr e' z h

theorem augment (step : H2) {X : Type} [Fintype X] (hn : 0 < Fintype.card X)
    (P : SimpleGraph X) {E : X → Finset X} (he : ∀ x, 64*(E x).card ≤ Fintype.card X)
    (hx : ∀ x, x ∈ E x)
    (hz : ∀ x y z, P.Adj x z → P.Adj y z → y ∈ E x) :
    ∃ (S : Finset X) (Q : SimpleGraph ↥S), Fintype.card X ≤ 2*S.card ∧
      (∀ x y : ↥S, P.Adj x.val y.val → Q.Adj x y) ∧
      (∀ x y z : ↥S, Q.Adj x y → P.Adj z.val x.val → P.Adj z.val y.val → P.Adj x.val y.val) ∧
      (∀ x y : ↥S, Q.Adj x y → ¬ P.Adj x.val y.val →
        ∃ T : Finset ↥S, T.card ≤ 49152 ∧ ∀ z, Q.Adj x z → Q.Adj y z → z ∈ T) ∧
      (∀ A B : Finset ↥S, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬Q.Adj a c) →
        16*A.card < Fintype.card ↥S ∨ 16*B.card < Fintype.card ↥S) := by
  classical
  obtain ⟨f,hf⟩ := step X hn E he
  obtain ⟨S,U,hs,hu,hi⟩ := trim f (Fintype.card_fin _)
  let arc := fun x y => (∃ i, f x i = y) ∧ y ∉ E x
  let Q : SimpleGraph ↥S :=
    { Adj := fun x y => P.Adj x.val y.val ∨ arc x.val y.val ∨ arc y.val x.val
      symm := ⟨fun _ _ h => h.imp Adj.symm Or.symm⟩
      loopless := ⟨fun x h => h.elim (fun e => e.ne rfl)
        (fun g => (g.elim id id).2 (hx _))⟩ }
  have old : ∀ x y z : ↥S, Q.Adj x y → P.Adj z.val x.val → P.Adj z.val y.val →
      P.Adj x.val y.val := by
    rintro x y z (h|h|h) u v
    · exact h
    · exact (h.2 (hz _ _ _ u.symm v.symm)).elim
    · exact (h.2 (hz _ _ _ v.symm u.symm)).elim
  have partner : ∀ x y : ↥S, Q.Adj x y → ¬ P.Adj x.val y.val → y.val ∈ U x.val := by
    intro x y h g
    exact hi _ _ ((Or.resolve_left h g).imp And.left And.left)
  refine ⟨S,Q,hs,fun _ _ h => Or.inl h,old,?_,?_⟩
  · intro x y h g
    let T := U x.val ∪ U y.val
    refine ⟨univ.filter (fun z : ↥S => z.val ∈ T),?_,?_⟩
    · have hc : T.card ≤ 49152 := (card_union_le _ _).trans
        (Nat.add_le_add (hu _ x.property) (hu _ y.property))
      exact (card_le_card_of_injOn Subtype.val (t := T) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ e => Subtype.ext e)).trans hc
    intro z u v
    refine mem_filter.mpr ⟨mem_univ _,mem_union.mpr ?_⟩
    by_cases a : P.Adj x.val z.val
    · exact Or.inr (partner y z v (fun b => g (old x y z h a.symm b.symm)))
    · exact Or.inl (partner x z u a)
  · intro A B _ hp
    by_contra! h
    rw [Fintype.card_coe] at h
    let g := Function.Embedding.subtype (· ∈ S)
    obtain ⟨x,ha,i,hb,hx⟩ := hf (A.map g) (B.map g)
      (by rw [card_map]; omega) (by rw [card_map]; omega)
    obtain ⟨a,h1,rfl⟩ := mem_map.mp ha
    obtain ⟨c,h2,e⟩ := mem_map.mp hb
    rw [← e] at hx
    exact hp a h1 c h2 (Or.inr (Or.inl ⟨⟨i,e.symm⟩,hx⟩))

end Overlay

open Overlay

theorem large_fibres (step : H2) {V W : Type} [Fintype W] {b : ℕ} (hb : 49152 < b)
    {J : SimpleGraph (V × (Fin b × Bool))}
    (hf : ∀ a c : V × (Fin b × Bool), a.1 = c.1 → a.2.2 ≠ c.2.2 → J.Adj a c)
    {K : ℕ} (test : ∀ (Y : Type) [Fintype Y] (Q : SimpleGraph Y),
      (∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) →
      (∀ A B : Finset Y, Disjoint A B → (∀ a ∈ A, ∀ c ∈ B, ¬Q.Adj a c) →
        (A.Nonempty → 5*A.card ≤ Fintype.card Y → 4*A.card + B.card < Fintype.card Y) ∧
        (8*A.card < Fintype.card Y ∨ 8*B.card < Fintype.card Y)) →
      K < Fintype.card Y → J ⊑ Qᶜ)
    {P : SimpleGraph W} (hp : ¬ J ⊑ Pᶜ) (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    Fintype.card W < 16777216*(K+1) := by
  classical
  by_contra! h
  obtain ⟨S,_,hs,ht⟩ := split_parts P K (force_cut test hp hr) 6 univ (by
    rw [card_univ]; exact h)
  obtain ⟨E,he,hx,hz⟩ := lists (P := P) S (K+1) hs ht
  let P' : SimpleGraph ↥S := P.induce (S : Set W)
  have hN : Fintype.card ↥S = 64*(K+1) := by rw [Fintype.card_coe]; exact hs
  obtain ⟨T,Q,hT,hq,ho,hc,cut⟩ := augment step (by rw [hN]; omega) P' he hx hz
  have hrQ : ∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i) :=
    preserve hb hf (P := P'.induce (T : Set ↥S)) (star_restrict (star_restrict hr S) T) ho hc
  have hpQ : ¬ J ⊑ Qᶜ := by
    intro h
    apply blue_restrict (blue_restrict hp S) T
    apply h.trans
    refine ⟨⟨⟨id,?_⟩,Function.injective_id⟩⟩
    intro x y e
    exact (compl_adj _ _ _).mpr ⟨e.ne,fun g => ((Q.compl_adj _ _).mp e).2 (hq x y g)⟩
  obtain ⟨U,hu,hU⟩ := expand_host Q cut
  have hk : K < Fintype.card ↥U := by
    rw [Fintype.card_coe] at hu ⊢
    omega
  exact blue_restrict hpQ U (test ↥U _ (star_restrict hrQ U) hU hk)

theorem small_fibres {V W : Type} [Fintype V] [Fintype W] {b : ℕ} (hb : b ≤ 49152)
    (J : SimpleGraph V) (hu : ramseyNumber J ≤ 2^(161*b))
    {P : SimpleGraph W} (hp : ¬ J ⊑ Pᶜ) (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) :
    Fintype.card W ≤ 16777216 * ramseyNumber J := by
  classical
  cases isEmpty_or_nonempty W with
  | inl h => simp
  | inr h =>
    obtain ⟨s,hs,hc⟩ := core_degree hp hr
    have hl := hu.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    obtain ⟨x,hx,hd⟩ := induced_small J hl s hs
    apply (hc x hx).le.trans
    have hd' : (s.filter (J.Adj x)).card ≤ 16777215 := by omega
    apply (Nat.add_le_add ((card_le_univ _).trans (lower J))
      (Nat.mul_le_mul hd' (Nat.sub_le _ _))).trans
    omega

theorem necessity (h : type_of% @OMA.S_ramsey_vertex_deletion_ratio_log_bound.main) :
    H1 := by
  obtain ⟨c,hc⟩ := discrete_necessary h
  refine ⟨3*c,?_⟩
  intro V inst b J hn hb hu hs h0 h1 hf B W iw P hp _ hm
  by_contra h'
  exact hm.not_ge (tests_necessary hc V b J hn hb hu hs h0 h1 hf W P h' hp)

theorem main : H1 → H2 → type_of% @OMA.S_ramsey_vertex_deletion_ratio_log_bound.main := by
  rintro ⟨c,hc⟩ step
  apply discrete_suffices
  apply to_discrete (C := 16777216*(c+1))
  intro V inst b J hn hb hu hs hl hr hf B W iw P hp ht
  let L := Nat.log 2 (Fintype.card V)+1
  let R := ramseyNumber J
  have hL : 1 ≤ L := Nat.succ_pos _
  have hR : 1 ≤ R := by
    apply le_trans _ (lower J)
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hB : B = 16777216*(c*L*R + L*R) := by unfold B L R; ring
  rw [hB]
  by_cases h : 49152 < b
  · have hh := large_fibres step h hf (hc V b J hn hb hu hs hl hr hf) hp ht
    exact hh.le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) _))
  · exact (small_fibres (by omega : b ≤ 49152) J hr hp ht).trans
      (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ hL).trans (Nat.le_add_left _ _)))

theorem sufficiency : H1 → type_of% @OMA.S_ramsey_vertex_deletion_ratio_log_bound.main :=
  fun h => main h overlay_exists

theorem main_iff_H1 : (type_of% @OMA.S_ramsey_vertex_deletion_ratio_log_bound.main) ↔ H1 :=
  ⟨necessity, sufficiency⟩

end OMA.R_ramsey_vertex_deletion_ratio_log_bound_R2
