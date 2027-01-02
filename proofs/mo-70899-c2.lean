import OMAStatements.S_mo_70899_c2

namespace OMA.S_mo_70899_c2

open SimpleGraph

private def part (G : FG) (M : Set G.V) : FG :=
  let := G.fin
  ⟨M, inferInstance, G.g.induce M⟩

private theorem smaller (G : FG) (M : Set G.V) (a : G.V) (ha : a ∉ M) :
    Nat.card (part G M).V < Nat.card G.V := by
  classical
  let := G.fin
  let := Fintype.ofFinite G.V
  change Nat.card M < Nat.card G.V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : M → G.V)
    Subtype.val_injective
  intro h
  obtain ⟨x, hx⟩ := h a
  exact ha (hx ▸ x.property)

/- 将模缩到代表元 a。外图与内图都是原图的诱导子图。 -/
private theorem putBack (G : FG) (M : Set G.V) (hm : IsModule G M)
    (a : G.V) (ha : a ∈ M) (C : Set FG) (hs : SubstitutionClosed C)
    (hh : ∀ H : FG, (G.g ↪g H.g) → H ∈ C → G ∈ C)
    (hout : part G {x | x ∉ M ∨ x = a} ∈ C) (hin : part G M ∈ C) : G ∈ C := by
  classical
  let T : Set G.V := {x | x ∉ M ∨ x = a}
  let v : T := ⟨a, Or.inr rfl⟩
  let S := substitute (part G T) v (part G M)
  let f : G.V → ({x : T // x ≠ v} ⊕ M) := fun x =>
    if hx : x ∈ M then Sum.inr ⟨x, hx⟩
    else Sum.inl ⟨⟨x, Or.inl hx⟩, fun he => hx ((show x = a from congrArg Subtype.val he).symm ▸ ha)⟩
  have fi : Function.Injective f := by
    let back : ({x : T // x ≠ v} ⊕ M) → G.V := Sum.elim (fun x => x.val.val) Subtype.val
    have h : Function.LeftInverse back f := by
      intro x
      dsimp [f]
      split <;> rfl
    exact h.injective
  have fa : ∀ x y, S.g.Adj (f x) (f y) ↔ G.g.Adj x y := by
    intro x y
    by_cases hx : x ∈ M <;> by_cases hy : y ∈ M <;> simp only [f, hx, hy, dite_true, dite_false]
    · exact Iff.rfl
    · exact (G.g.adj_comm a y).trans ((hm y hy a ha x hx).trans (G.g.adj_comm y x))
    · exact hm x hx a ha y hy
    · exact Iff.rfl
  exact hh S ⟨⟨f, fi⟩, fun {x y} => fa x y⟩ (hs _ hout _ hin v)

private theorem forbiddenPrime {zero : Bool} {C : Set FG} (hc : Hereditary zero C)
    (hs : SubstitutionClosed C) (G : FG) (h : MinimalForbidden zero C G) :
    PrimeGraph G := by
  intro M hm
  by_cases hall : ∀ x, x ∈ M
  · exact Or.inl hall
  obtain ⟨z, hz⟩ := not_forall.mp hall
  right
  intro a ha b hb
  by_contra hne
  apply h.2.1
  apply putBack G M hm a ha C hs (fun H => hc.2 G H h.1)
  · let T : Set G.V := {x | x ∉ M ∨ x = a}
    have hbt : b ∉ T := fun ht => ht.elim (fun hn => hn hb) (Ne.symm hne)
    exact h.2.2 (part G T) (Or.inr ⟨⟨a, Or.inr rfl⟩⟩) (Embedding.induce T)
      (smaller G T b hbt)
  · exact h.2.2 (part G M) (Or.inr ⟨⟨a, ha⟩⟩) (Embedding.induce M) (smaller G M z hz)

/- 在缺失的诱导子图中按顶点数取最小者。 -/
private theorem determined {zero : Bool} {C : Set FG} (hc : Hereditary zero C)
    (hp : ∀ G, MinimalForbidden zero C G → PrimeGraph G) :
    reconstruct zero (primePart C) = C := by
  classical
  ext G
  constructor
  · rintro ⟨hg, hall⟩
    by_contra hn
    let bad : ℕ → Prop := fun n => ∃ H : FG, Nat.card H.V = n ∧ allowed zero H ∧
      H ∉ C ∧ Nonempty (H.g ↪g G.g)
    have ex : ∃ n, bad n := ⟨_, G, rfl, hg, hn, ⟨Embedding.refl⟩⟩
    obtain ⟨H, hnH, ha, hnc, ⟨e⟩⟩ := Nat.find_spec ex
    have hm : MinimalForbidden zero C H := by
      refine ⟨ha, hnc, ?_⟩
      intro K hK f hlt
      by_contra hk
      rw [hnH] at hlt
      exact (Nat.find_min ex hlt) ⟨K, rfl, hK, hk, ⟨e.comp f⟩⟩
    exact hnc (hall H ha (hp H hm) e).1
  · intro h
    exact ⟨hc.1 G h, fun P ha hp e => ⟨hc.2 P G ha e h, hp⟩⟩

/- 素诱导子图与代入块的交或者是全图，或者至多有一个点。 -/
private theorem factor (P G H : FG) (v : G.V) (hp : PrimeGraph P)
    (e : P.g ↪g (substitute G v H).g) :
    Nonempty (P.g ↪g G.g) ∨ Nonempty (P.g ↪g H.g) := by
  let U := {x : G.V // x ≠ v} ⊕ H.V
  let f : P.V → U := fun x => e x
  have fi : Function.Injective f := e.injective
  have fa : ∀ x y, (substitute G v H).g.Adj (f x) (f y) ↔ P.g.Adj x y :=
    fun _ _ => e.map_adj_iff
  let M : Set P.V := {x | ∃ b : H.V, f x = Sum.inr b}
  have hm : IsModule P M := by
    rintro z hz x ⟨a, ha⟩ y ⟨b, hb⟩
    rw [← fa z x, ← fa z y, ha, hb]
    cases hz' : f z with
    | inl t => exact Iff.rfl
    | inr t => exact (hz ⟨t, hz'⟩).elim
  rcases hp M hm with hall | hsmall
  · right
    change ∀ x, ∃ b : H.V, f x = Sum.inr b at hall
    choose k hk using hall
    have hi : Function.Injective k := by
      intro x y h
      apply fi
      rw [hk, hk, h]
    refine ⟨⟨⟨k, hi⟩, ?_⟩⟩
    intro x y
    change H.g.Adj (k x) (k y) ↔ P.g.Adj x y
    rw [← fa x y, hk, hk]
    exact Iff.rfl
  · left
    let p : U → G.V := Sum.elim Subtype.val (fun _ => v)
    have hi : Function.Injective (fun x => p (f x)) := by
      intro x y h
      change p (f x) = p (f y) at h
      cases hx : f x with
      | inl a =>
        cases hy : f y with
        | inl b =>
          rw [hx, hy] at h
          exact fi (hx.trans ((congrArg Sum.inl (Subtype.ext h)).trans hy.symm))
        | inr b =>
          rw [hx, hy] at h
          exact (a.property h).elim
      | inr a =>
        cases hy : f y with
        | inl b =>
          rw [hx, hy] at h
          exact (b.property h.symm).elim
        | inr b => exact hsmall ⟨a, hx⟩ ⟨b, hy⟩
    refine ⟨⟨⟨_, hi⟩, ?_⟩⟩
    intro x y
    change G.g.Adj (p (f x)) (p (f y)) ↔ P.g.Adj x y
    rw [← fa x y]
    cases hx : f x <;> cases hy : f y
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · rename_i a b
      have hxy : x = y := hsmall ⟨a, hx⟩ ⟨b, hy⟩
      have hab : a = b := Sum.inr.inj (hx.symm.trans ((congrArg f hxy).trans hy))
      subst b
      exact iff_of_false (G.g.irrefl) (H.g.irrefl)

private theorem rebuildSubstitution (zero : Bool) (D : Set FG) :
    SubstitutionClosed (reconstruct zero D) := by
  rintro G ⟨_, hG⟩ H ⟨ha, hH⟩ v
  constructor
  · rcases ha with hz | hx
    · exact Or.inl hz
    · exact Or.inr ⟨Sum.inr (Classical.choice hx)⟩
  · intro P ha hp e
    rcases factor P G H v hp e with hf | hf
    · exact hG P ha hp (Classical.choice hf)
    · exact hH P ha hp (Classical.choice hf)

private theorem double (G : FG) : complement (complement G) = G := by
  obtain ⟨V, fin, g⟩ := G
  have h : gᶜᶜ = g := compl_compl g
  exact congrArg (fun t => FG.mk V fin t) h

private theorem primeComplement (G : FG) (hp : PrimeGraph G) :
    PrimeGraph (complement G) := by
  intro M hm
  apply hp M
  intro z hz x hx y hy
  have h := hm z hz x hx y hy
  have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
  have hzy : z ≠ y := fun e => hz (e.symm ▸ hy)
  change G.gᶜ.Adj z x ↔ G.gᶜ.Adj z y at h
  exact not_iff_not.mp (((compl_adj G.g z x).trans (and_iff_right hzx)).symm.trans
    (h.trans ((compl_adj G.g z y).trans (and_iff_right hzy))))

private def flipEmbedding {P G : FG} (e : P.g ↪g G.g) :
    (complement P).g ↪g (complement G).g where
  toEmbedding := e.toEmbedding
  map_rel_iff' := by
    intro x y
    change G.gᶜ.Adj (e x) (e y) ↔ P.gᶜ.Adj x y
    exact (compl_adj G.g (e x) (e y)).trans
      ((and_congr e.injective.ne_iff (not_congr e.map_adj_iff)).trans (compl_adj P.g x y).symm)

private theorem restrictClosed {zero c : Bool} {C : Set FG} (h : ClosedClass zero c C) :
    PrimeDownset zero c (primePart C) := by
  refine ⟨fun G hG => ⟨h.1.1 G hG.1, hG.2⟩, ?_, ?_⟩
  · exact fun G H ha hp e hH => ⟨h.1.2 G H ha e hH.1, hp⟩
  · exact fun hc G hG => ⟨h.2.2 hc G hG.1, primeComplement G hG.2⟩

private theorem rebuildClosed {zero c : Bool} {D : Set FG} (h : PrimeDownset zero c D) :
    ClosedClass zero c (reconstruct zero D) := by
  refine ⟨⟨fun _ hG => hG.1, ?_⟩, rebuildSubstitution zero D, ?_⟩
  · intro G H ha e hH
    exact ⟨ha, fun P hP hp f => hH.2 P hP hp (e.comp f)⟩
  · intro hc G hG
    refine ⟨hG.1, ?_⟩
    intro P ha hp e
    have f := flipEmbedding (P := P) (G := complement G) e
    rw [double G] at f
    have hP := hG.2 (complement P) ha (primeComplement P hp) f
    simpa only [double] using h.2.2 hc (complement P) hP

private theorem recover {zero c : Bool} {D : Set FG} (h : PrimeDownset zero c D) :
    primePart (reconstruct zero D) = D := by
  ext G
  constructor
  · rintro ⟨⟨ha, hall⟩, hp⟩
    exact hall G ha hp Embedding.refl
  · intro hg
    exact ⟨⟨(h.1 G hg).1, fun P ha hp f => h.2.1 P G ha hp f hg⟩, (h.1 G hg).2⟩

private theorem reconstructMono {zero : Bool} {D E : Set FG} (h : D ⊆ E) :
    reconstruct zero D ⊆ reconstruct zero E :=
  fun _ hG => ⟨hG.1, fun P ha hp f => h (hG.2 P ha hp f)⟩

private theorem classify (zero c : Bool) :
    ∃ e : {C : Set FG // ClosedClass zero c C} ≃o {D : Set FG // PrimeDownset zero c D},
      (∀ C, (e C).val = primePart C.val) ∧
      (∀ D, (e.symm D).val = reconstruct zero D.val) := by
  have hi (C : {C : Set FG // ClosedClass zero c C}) :
      reconstruct zero (primePart C.val) = C.val :=
    determined C.property.1 (forbiddenPrime C.property.1 C.property.2.1)
  let e : {C : Set FG // ClosedClass zero c C} ≃o {D : Set FG // PrimeDownset zero c D} :=
    { toFun := fun C => ⟨primePart C.val, restrictClosed C.property⟩
      invFun := fun D => ⟨reconstruct zero D.val, rebuildClosed D.property⟩
      left_inv := fun C => Subtype.ext (hi C)
      right_inv := fun D => Subtype.ext (recover D.property)
      map_rel_iff' := by
        intro C E
        change primePart C.val ⊆ primePart E.val ↔ C.val ⊆ E.val
        constructor
        · intro h
          have hm := reconstructMono (zero := zero) h
          rw [hi C, hi E] at hm
          exact hm
        · exact fun h _ hg => ⟨h hg.1, hg.2⟩ }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩

end OMA.S_mo_70899_c2

open OMA.S_mo_70899_c2

theorem OMA.solution : type_of% @OMA.S_mo_70899_c2.main := by
  intro zero
  refine ⟨?_, classify zero⟩
  intro C hc
  refine ⟨forbiddenPrime hc, ?_⟩
  intro hp
  rw [← determined hc hp]
  exact rebuildSubstitution zero (primePart C)
