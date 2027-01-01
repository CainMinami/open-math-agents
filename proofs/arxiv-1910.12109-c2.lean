import OMAStatements.S_arxiv_1910_12109_c2

/-!
Self-contained Lean 4 proof of `OMA.S_arxiv_1910_12109_c2.main`, establishing
structural lemmas, exact Ramsey numbers for `(diamond, co-diamond)`-free and
`(2K_2, C_4)`-free graphs, and non-linearity criteria from Alecu, Atminas,
Lozin, and Zamaraev (arXiv:1910.12109).
-/

universe u

open OMA.S_arxiv_1910_12109_c2
open scoped BigOperators

namespace OMA.P_arxiv_1910_12109_c2

/-! ### Basic complement and Ramsey helpers -/

private lemma diamondFree_compl_iff {V : Type u} (G : SimpleGraph V) :
    DiamondFree Gᶜ ↔ CoDiamondFree G := by
  constructor
  · intro h a b c d hcd hab hac had hbc hbd hcd'
    exact h c d a b hab.ne
      ⟨hcd, hcd'⟩
      ⟨by rintro rfl; exact hbc hab.symm, fun h' => hac h'.symm⟩
      ⟨by rintro rfl; exact hac hab, fun h' => hbc h'.symm⟩
      ⟨by rintro rfl; exact hbd hab.symm, fun h' => had h'.symm⟩
      ⟨by rintro rfl; exact had hab, fun h' => hbd h'.symm⟩
      (fun h' => h'.2 hab)
  · intro h a b c d hcd hab hac had hbc hbd hcd'
    have hncd : G.Adj c d := by by_contra hn; exact hcd' ⟨hcd, hn⟩
    exact h c d a b hab.ne hncd
      (fun h' => hac.2 h'.symm) (fun h' => hbc.2 h'.symm)
      (fun h' => had.2 h'.symm) (fun h' => hbd.2 h'.symm) hab.2

private lemma coDiamondFree_compl_iff {V : Type u} (G : SimpleGraph V) :
    CoDiamondFree Gᶜ ↔ DiamondFree G := by
  rw [← diamondFree_compl_iff, compl_compl]

private lemma hasClique_compl_iff {V : Type*} (G : SimpleGraph V) (p : ℕ) :
    HasClique Gᶜ p ↔ HasIndep G p := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, fun i j hij => (hf i j hij).2⟩
  · rintro ⟨f, hf⟩; exact ⟨f, fun i j hij => ⟨f.injective.ne hij, hf i j hij⟩⟩

private lemma hasIndep_compl_iff {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    HasIndep Gᶜ q ↔ HasClique G q := by
  rw [← hasClique_compl_iff, compl_compl]

private lemma hasClique_mono {V : Type*} {G : SimpleGraph V} {a b : ℕ} (h : a ≤ b) :
    HasClique G b → HasClique G a := by
  rintro ⟨f, hf⟩
  exact ⟨(Fin.castLEEmb h).trans f, fun i j hij =>
    hf _ _ (fun heq => hij ((Fin.castLEEmb h).injective heq))⟩

private lemma hasIndep_mono {V : Type*} {G : SimpleGraph V} {a b : ℕ} (h : a ≤ b) :
    HasIndep G b → HasIndep G a := by
  rintro ⟨f, hf⟩
  exact ⟨(Fin.castLEEmb h).trans f, fun i j hij =>
    hf _ _ (fun heq => hij ((Fin.castLEEmb h).injective heq))⟩

private lemma hasClique_of_finset {V : Type*} {G : SimpleGraph V} (s : Finset V) {p : ℕ}
    (hcard : p ≤ s.card) (hcl : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) :
    HasClique G p := by
  classical
  let e := s.equivFin
  refine ⟨⟨fun i => (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).val, ?_⟩, ?_⟩
  · intro i j hij
    have h1 := congrArg (fun x : s => e x) (Subtype.ext hij)
    simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at h1
    exact Fin.ext h1
  · intro i j hij
    have h1 : (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).val ≠
        (e.symm ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩).val := fun heq => by
      have := congrArg (fun x : s => e x) (Subtype.ext heq)
      simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at this
      exact hij (Fin.ext this)
    exact hcl _ (e.symm _).2 _ (e.symm _).2 h1

private lemma hasIndep_of_finset {V : Type*} {G : SimpleGraph V} (s : Finset V) {q : ℕ}
    (hcard : q ≤ s.card) (hind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) :
    HasIndep G q := by
  rw [← hasClique_compl_iff]
  exact hasClique_of_finset s hcard fun x hx y hy hxy => ⟨hxy, hind x hx y hy hxy⟩

private lemma finset_card_le_of_not_hasClique {V : Type*} {G : SimpleGraph V} (s : Finset V) {p : ℕ}
    (hcl : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) (hn : ¬ HasClique G p) :
    s.card < p := by
  by_contra h; exact hn (hasClique_of_finset s (not_lt.mp h) hcl)

private lemma finset_card_le_of_not_hasIndep {V : Type*} {G : SimpleGraph V} (s : Finset V) {q : ℕ}
    (hind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) (hn : ¬ HasIndep G q) :
    s.card < q := by
  by_contra h; exact hn (hasIndep_of_finset s (not_lt.mp h) hind)

private lemma clique3_of_triple {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : HasClique G 3 := by
  refine ⟨⟨![a, b, c], ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hac.ne, hbc.ne, hab.ne.symm, hac.ne.symm, hbc.ne.symm]
  · intro i j hij
    change G.Adj (![a, b, c] i) (![a, b, c] j)
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm

private lemma indep3_of_triple {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) (h3 : ¬ G.Adj b c) : HasIndep G 3 := by
  rw [← hasClique_compl_iff]
  exact clique3_of_triple ⟨hab, h1⟩ ⟨hac, h2⟩ ⟨hbc, h3⟩

private lemma clique4_of_quad {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : HasClique G 4 := by
  refine ⟨⟨![a, b, c, d], ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne,
        hab.ne.symm, hac.ne.symm, had.ne.symm, hbc.ne.symm, hbd.ne.symm, hcd.ne.symm]
  · intro i j hij
    change G.Adj (![a, b, c, d] i) (![a, b, c, d] j)
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hab | exact hac | exact had |
        exact hbc | exact hbd | exact hcd |
        exact hab.symm | exact hac.symm | exact had.symm |
        exact hbc.symm | exact hbd.symm | exact hcd.symm

private lemma indep4_of_quad {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : ¬ G.Adj a b) (e2 : ¬ G.Adj a c) (e3 : ¬ G.Adj a d)
    (e4 : ¬ G.Adj b c) (e5 : ¬ G.Adj b d) (e6 : ¬ G.Adj c d) : HasIndep G 4 := by
  rw [← hasClique_compl_iff]
  exact clique4_of_quad ⟨hab, e1⟩ ⟨hac, e2⟩ ⟨had, e3⟩ ⟨hbc, e4⟩ ⟨hbd, e5⟩ ⟨hcd, e6⟩

private lemma ramsey_3_3 {V : Type*} [Fintype V] (G : SimpleGraph V) (hcard : 6 ≤ Fintype.card V) :
    HasClique G 3 ∨ HasIndep G 3 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  let N := Finset.univ.filter fun v : V => G.Adj x v
  let M := Finset.univ.filter fun v : V => v ≠ x ∧ ¬ G.Adj x v
  have hpart : N.card + M.card + 1 = Fintype.card V := by
    have hd : Disjoint N M := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
    have hxN : x ∉ N := by simp [N]
    have hxM : x ∉ M := by simp [M]
    have hu : insert x (N ∪ M) = Finset.univ := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, N, M]
      by_cases hv : v = x
      · exact Or.inl hv
      · by_cases ha : G.Adj x v
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ⟨hv, ha⟩)
    have hc := congrArg Finset.card hu
    rw [Finset.card_insert_of_notMem (by simp [hxN, hxM]), Finset.card_union_of_disjoint hd,
      Finset.card_univ] at hc
    omega
  by_cases hN : 3 ≤ N.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < N.card)
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    by_cases e1 : G.Adj a b
    · exact Or.inl (clique3_of_triple ha' hb' e1)
    · by_cases e2 : G.Adj a c
      · exact Or.inl (clique3_of_triple ha' hc' e2)
      · by_cases e3 : G.Adj b c
        · exact Or.inl (clique3_of_triple hb' hc' e3)
        · exact Or.inr (indep3_of_triple hab hac hbc e1 e2 e3)
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < M.card)
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    by_cases e1 : G.Adj a b
    · by_cases e2 : G.Adj a c
      · by_cases e3 : G.Adj b c
        · exact Or.inl (clique3_of_triple e1 e2 e3)
        · exact Or.inr (indep3_of_triple hb'.1.symm hc'.1.symm hbc hb'.2 hc'.2 e3)
      · exact Or.inr (indep3_of_triple ha'.1.symm hc'.1.symm hac ha'.2 hc'.2 e2)
    · exact Or.inr (indep3_of_triple ha'.1.symm hb'.1.symm hab ha'.2 hb'.2 e1)

private def rook3 : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨by rintro ⟨a, b⟩ ⟨c, d⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inl ⟨h1.symm, h2.symm⟩
              · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by rintro ⟨a, b⟩ (⟨_, h⟩ | ⟨h, _⟩) <;> exact h rfl⟩

private lemma rook3_props :
    DiamondFree rook3 ∧ CoDiamondFree rook3 ∧ ClawFree rook3 ∧ CoClawFree rook3 ∧
    ¬ HasClique rook3 4 ∧ ¬ HasIndep rook3 4 ∧ Fintype.card (Fin 3 × Fin 3) = 9 := by
  have hfin3_eq : ∀ x y z w : Fin 3, x ≠ y → z ≠ x → z ≠ y → w ≠ x → w ≠ y → z = w := by decide
  have hfin3_pg : ∀ x y z w : Fin 3, y ≠ x → z ≠ x → w ≠ x → y = z ∨ y = w ∨ z = w := by decide
  have hd : DiamondFree rook3 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ hcd hab hac had hbc hbd hncd
    simp only [rook3] at hab hac had hbc hbd hncd
    rcases hab with ⟨rfl, hab2⟩ | ⟨hab1, rfl⟩
    · rcases hac with ⟨rfl, _⟩ | ⟨hac1, rfl⟩
      · rcases had with ⟨rfl, _⟩ | ⟨had1, rfl⟩
        · exact hncd (Or.inl ⟨rfl, fun h => hcd (Prod.ext rfl h)⟩)
        · rcases hbd with ⟨rfl, _⟩ | ⟨_, hbd2⟩
          · exact had1 rfl
          · exact hab2 hbd2.symm
      · rcases hbc with ⟨rfl, _⟩ | ⟨_, hbc2⟩
        · exact hac1 rfl
        · exact hab2 hbc2.symm
    · rcases hac with ⟨rfl, hac2⟩ | ⟨_, rfl⟩
      · rcases hbc with ⟨hbc1, _⟩ | ⟨_, hbc2⟩
        · exact hab1 hbc1.symm
        · exact hac2 hbc2
      · rcases had with ⟨rfl, had2⟩ | ⟨_, rfl⟩
        · rcases hbd with ⟨hbd1, _⟩ | ⟨_, hbd2⟩
          · exact hab1 hbd1.symm
          · exact had2 hbd2
        · exact hncd (Or.inr ⟨fun h => hcd (Prod.ext h rfl), rfl⟩)
  have hcd_f : CoDiamondFree rook3 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ hcd hab hac had hbc hbd hncd
    simp only [rook3] at hab hac had hbc hbd hncd
    have hno : ∀ {x y : Fin 3 × Fin 3}, ¬ ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)) →
        x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2 := fun h hne =>
      ⟨fun h1 => h (Or.inl ⟨h1, fun h2 => hne (Prod.ext h1 h2)⟩),
       fun h2 => h (Or.inr ⟨fun h1 => hne (Prod.ext h1 h2), h2⟩)⟩
    have hne_of : ∀ {x y z : Fin 3 × Fin 3},
        ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)) →
        ¬ ((y.1 = z.1 ∧ y.2 ≠ z.2) ∨ (y.1 ≠ z.1 ∧ y.2 = z.2)) → x ≠ z := by
      rintro x y z h1 h2 rfl
      exact h2 (h1.elim (fun ⟨a, b⟩ => Or.inl ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ => Or.inr ⟨a.symm, b.symm⟩))
    have hnot_sym : ∀ {x y : Fin 3 × Fin 3},
        ¬ ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)) →
        ¬ ((y.1 = x.1 ∧ y.2 ≠ x.2) ∨ (y.1 ≠ x.1 ∧ y.2 = x.2)) := fun h h' =>
      h (h'.elim (fun ⟨a, b⟩ => Or.inl ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ => Or.inr ⟨a.symm, b.symm⟩))
    have hc_a := hno hac (hne_of (x := (a1, a2)) (y := (b1, b2)) (z := (c1, c2)) hab hbc)
    have hc_b := hno hbc (hne_of (x := (b1, b2)) (y := (a1, a2)) (z := (c1, c2)) (hab.elim (fun ⟨p, q⟩ => Or.inl ⟨p.symm, q.symm⟩) (fun ⟨p, q⟩ => Or.inr ⟨p.symm, q.symm⟩)) hac)
    have hd_a := hno had (hne_of (x := (a1, a2)) (y := (b1, b2)) (z := (d1, d2)) hab hbd)
    have hd_b := hno hbd (hne_of (x := (b1, b2)) (y := (a1, a2)) (z := (d1, d2)) (hab.elim (fun ⟨p, q⟩ => Or.inl ⟨p.symm, q.symm⟩) (fun ⟨p, q⟩ => Or.inr ⟨p.symm, q.symm⟩)) had)
    rcases hab with ⟨rfl, hab2⟩ | ⟨hab1, rfl⟩
    · have hs := hfin3_eq a2 b2 c2 d2 hab2 hc_a.2.symm hc_b.2.symm hd_a.2.symm hd_b.2.symm
      exact hncd (Or.inr ⟨fun h => hcd (Prod.ext h hs), hs⟩)
    · have hs := hfin3_eq a1 b1 c1 d1 hab1 hc_a.1.symm hc_b.1.symm hd_a.1.symm hd_b.1.symm
      exact hncd (Or.inl ⟨hs, fun h => hcd (Prod.ext hs h)⟩)
  have hcl_f : ClawFree rook3 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ hbc hbd hcd hab hac had
    simp only [rook3] at hab hac had ⊢
    rcases hab with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
    rcases hac with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
    rcases had with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Or.inl (Or.inl ⟨rfl, fun h => hbc (Prod.ext rfl h)⟩)
    · exact Or.inl (Or.inl ⟨rfl, fun h => hbc (Prod.ext rfl h)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, fun h => hbd (Prod.ext rfl h)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fun h => hcd (Prod.ext h rfl), rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, fun h => hcd (Prod.ext rfl h)⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨fun h => hbd (Prod.ext h rfl), rfl⟩))
    · exact Or.inl (Or.inr ⟨fun h => hbc (Prod.ext h rfl), rfl⟩)
    · exact Or.inl (Or.inr ⟨fun h => hbc (Prod.ext h rfl), rfl⟩)
  have hccl_f : CoClawFree rook3 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ hbc hbd hcd hab hac had
    have hnb1 : b1 ≠ a1 := fun h => hab.2 (Or.inl ⟨h.symm, fun h' => hab.1 (Prod.ext h.symm h')⟩)
    have hnb2 : b2 ≠ a2 := fun h => hab.2 (Or.inr ⟨fun h' => hab.1 (Prod.ext h' h.symm), h.symm⟩)
    have hnc1 : c1 ≠ a1 := fun h => hac.2 (Or.inl ⟨h.symm, fun h' => hac.1 (Prod.ext h.symm h')⟩)
    have hnc2 : c2 ≠ a2 := fun h => hac.2 (Or.inr ⟨fun h' => hac.1 (Prod.ext h' h.symm), h.symm⟩)
    have hnd1 : d1 ≠ a1 := fun h => had.2 (Or.inl ⟨h.symm, fun h' => had.1 (Prod.ext h.symm h')⟩)
    have hnd2 : d2 ≠ a2 := fun h => had.2 (Or.inr ⟨fun h' => had.1 (Prod.ext h' h.symm), h.symm⟩)
    by_contra hno
    have h1 : rook3.Adj (b1, b2) (c1, c2) := by
      by_contra h; exact hno (Or.inl ⟨hbc, h⟩)
    have h2 : rook3.Adj (b1, b2) (d1, d2) := by
      by_contra h; exact hno (Or.inr (Or.inl ⟨hbd, h⟩))
    have h3 : rook3.Adj (c1, c2) (d1, d2) := by
      by_contra h; exact hno (Or.inr (Or.inr ⟨hcd, h⟩))
    simp only [rook3] at h1 h2 h3
    rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases h2 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;>
    rcases h3 with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · rcases hfin3_pg a2 b2 c2 d2 hnb2 hnc2 hnd2 with h | h | h
      · exact r2 h
      · exact s2 h
      · exact t2 h
    · exact t1 (r1.symm.trans s1)
    · exact s1 (r1.trans t1)
    · exact r2 (s2.trans t2.symm)
    · exact r1 (s1.trans t1.symm)
    · exact s2 (r2.trans t2)
    · exact t2 (r2.symm.trans s2)
    · rcases hfin3_pg a1 b1 c1 d1 hnb1 hnc1 hnd1 with h | h | h
      · exact r1 h
      · exact s1 h
      · exact t1 h
  have hncl : ¬ HasClique rook3 4 := by
    rintro ⟨f, hf⟩
    have h01 := hf 0 1 (by decide)
    have h02 := hf 0 2 (by decide)
    have h03 := hf 0 3 (by decide)
    have h12 := hf 1 2 (by decide)
    have h13 := hf 1 3 (by decide)
    simp only [rook3] at h01 h02 h03 h12 h13
    have hsame : (∀ k : Fin 4, (f k).1 = (f 0).1) ∨ (∀ k : Fin 4, (f k).2 = (f 0).2) := by
      rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; intro k; fin_cases k
        · rfl
        · exact h1.symm
        · rcases h02 with ⟨e, _⟩ | ⟨_, e⟩
          · exact e.symm
          · rcases h12 with ⟨e', _⟩ | ⟨_, e'⟩
            · exact e'.symm.trans h1.symm
            · exact absurd (e.trans e'.symm) h2
        · rcases h03 with ⟨e, _⟩ | ⟨_, e⟩
          · exact e.symm
          · rcases h13 with ⟨e', _⟩ | ⟨_, e'⟩
            · exact e'.symm.trans h1.symm
            · exact absurd (e.trans e'.symm) h2
      · right; intro k; fin_cases k
        · rfl
        · exact h2.symm
        · rcases h02 with ⟨e, _⟩ | ⟨_, e⟩
          · rcases h12 with ⟨e', _⟩ | ⟨_, e'⟩
            · exact absurd (e.trans e'.symm) h1
            · exact e'.symm.trans h2.symm
          · exact e.symm
        · rcases h03 with ⟨e, _⟩ | ⟨_, e⟩
          · rcases h13 with ⟨e', _⟩ | ⟨_, e'⟩
            · exact absurd (e.trans e'.symm) h1
            · exact e'.symm.trans h2.symm
          · exact e.symm
    rcases hsame with hs | hs
    · have hinj : Function.Injective (fun k : Fin 4 => (f k).2) := fun i j h =>
        f.injective (Prod.ext ((hs i).trans (hs j).symm) h)
      have := Fintype.card_le_of_injective _ hinj; simp at this
    · have hinj : Function.Injective (fun k : Fin 4 => (f k).1) := fun i j h =>
        f.injective (Prod.ext h ((hs i).trans (hs j).symm))
      have := Fintype.card_le_of_injective _ hinj; simp at this
  have hnin : ¬ HasIndep rook3 4 := by
    rintro ⟨f, hf⟩
    have hinj : Function.Injective (fun i : Fin 4 => (f i).1) := fun i j h => by
      by_contra hij
      exact hf i j hij (Or.inl ⟨h, fun h2 => hij (f.injective (Prod.ext h h2))⟩)
    have := Fintype.card_le_of_injective _ hinj; simp at this
  exact ⟨hd, hcd_f, hcl_f, hccl_f, hncl, hnin, by decide⟩

private def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by omega⟩

private lemma cycle5_props :
    DiamondFree cycle5 ∧ CoDiamondFree cycle5 ∧ TwoK2Free cycle5 ∧ C4Free cycle5 ∧
    ¬ HasClique cycle5 3 ∧ ¬ HasIndep cycle5 3 := by
  have hadj_iff : ∀ i j : Fin 5, cycle5.Adj i j ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 4 ∧ j.val = 0) ∨ (j.val = 4 ∧ i.val = 0)) := by
    intro i j; dsimp [cycle5]; have := i.isLt; have := j.isLt; omega
  have hncl : ¬ HasClique cycle5 3 := by
    rintro ⟨f, hf⟩
    have h01 := (hadj_iff _ _).mp (hf 0 1 (by decide))
    have h02 := (hadj_iff _ _).mp (hf 0 2 (by decide))
    have h12 := (hadj_iff _ _).mp (hf 1 2 (by decide))
    have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; omega
  have hd : DiamondFree cycle5 := fun a b c _ _ hab hac _ hbc _ _ =>
    hncl (clique3_of_triple hab hac hbc)
  have hnon_adj : ∀ a b c d : Fin 5, cycle5.Adj a b → c ≠ d →
      ¬ cycle5.Adj a c → ¬ cycle5.Adj a d → ¬ cycle5.Adj b c → ¬ cycle5.Adj b d →
      cycle5.Adj c d := by
    intro a b c d hab hcd hac had hbc hbd
    have hca : c ≠ a := fun h => hbc (h ▸ hab.symm)
    have hcb : c ≠ b := fun h => hac (h ▸ hab)
    have hda : d ≠ a := fun h => hbd (h ▸ hab.symm)
    have hdb : d ≠ b := fun h => had (h ▸ hab)
    have hcdv : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    have hpair : ∀ x : Fin 5, x ≠ a → x ≠ b → ¬ cycle5.Adj a x → ¬ cycle5.Adj b x →
        ((b.val = (a.val + 1) % 5 → x.val = (a.val + 3) % 5 ∨ x.val = (a.val + 4) % 5) ∧
         (a.val = (b.val + 1) % 5 → x.val = (b.val + 3) % 5 ∨ x.val = (b.val + 4) % 5)) := by
      intro x hxa hxb hax hbx
      have hxav : x.val ≠ a.val := fun h => hxa (Fin.ext h)
      have hxbv : x.val ≠ b.val := fun h => hxb (Fin.ext h)
      have ha5 := a.isLt; have hb5 := b.isLt; have hx5 := x.isLt
      rw [hadj_iff] at hax hbx
      constructor <;> intro hstep <;> omega
    have habs : b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5 := by
      rw [hadj_iff] at hab; have := a.isLt; have := b.isLt; omega
    rcases habs with hstep | hstep
    · have hc2 := (hpair c hca hcb hac hbc).1 hstep
      have hd2 := (hpair d hda hdb had hbd).1 hstep
      have := a.isLt
      rw [hadj_iff]
      rcases hc2 with h1 | h1 <;> rcases hd2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hcdv
      · omega
      · omega
      · exact absurd (h1.trans h2.symm) hcdv
    · have hc2 := (hpair c hca hcb hac hbc).2 hstep
      have hd2 := (hpair d hda hdb had hbd).2 hstep
      have := b.isLt
      rw [hadj_iff]
      rcases hc2 with h1 | h1 <;> rcases hd2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hcdv
      · omega
      · omega
      · exact absurd (h1.trans h2.symm) hcdv
  have hcd_f : CoDiamondFree cycle5 := fun a b c d hcd hab hac had hbc hbd hncd =>
    hncd (hnon_adj a b c d hab hcd hac had hbc hbd)
  have h2k2 : TwoK2Free cycle5 := fun a b c d hac had hbc hbd hab hcd => by
    by_contra hno; push Not at hno
    have hsh : ∀ x y : Fin 5, cycle5.Adj x y ↔ cycle5.Adj (⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)
        (⟨(y.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
      intro x y; rw [hadj_iff, hadj_iff]; dsimp; have := x.isLt; have := y.isLt; omega
    have hzero : ∀ b' c' d' : Fin 5,
        (0 : Fin 5) ≠ c' → (0 : Fin 5) ≠ d' → b' ≠ c' → b' ≠ d' →
        cycle5.Adj 0 b' → cycle5.Adj c' d' →
        ¬ cycle5.Adj 0 c' → ¬ cycle5.Adj 0 d' → ¬ cycle5.Adj b' c' → ¬ cycle5.Adj b' d' → False := by
      intro b' c' d' h0c h0d hbc' hbd' h0b hcd' e1 e2 e3 e4
      have hb' : b'.val = 1 ∨ b'.val = 4 := by
        rw [hadj_iff] at h0b; dsimp at h0b; have := b'.isLt; omega
      have hc' : c'.val = 2 ∨ c'.val = 3 := by
        have h0cv : c'.val ≠ 0 := fun h => h0c (Fin.ext h.symm)
        have hbcv : c'.val ≠ b'.val := fun h => hbc' (Fin.ext h.symm)
        rw [hadj_iff] at e1 e3; dsimp at e1 e3; have := c'.isLt
        rcases hb' with h | h <;> rw [h] at e3 hbcv <;> omega
      have hd' : d'.val = 2 ∨ d'.val = 3 := by
        have h0dv : d'.val ≠ 0 := fun h => h0d (Fin.ext h.symm)
        have hbdv : d'.val ≠ b'.val := fun h => hbd' (Fin.ext h.symm)
        rw [hadj_iff] at e2 e4; dsimp at e2 e4; have := d'.isLt
        rcases hb' with h | h <;> rw [h] at e4 hbdv <;> omega
      have hcd_adj : (c'.val = 2 ∧ d'.val = 3) ∨ (c'.val = 3 ∧ d'.val = 2) := by
        rw [hadj_iff] at hcd'
        rcases hc' with h1 | h1 <;> rcases hd' with h2 | h2
        · exfalso; rw [h1, h2] at hcd'; omega
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exfalso; rw [h1, h2] at hcd'; omega
      rcases hb' with hb1 | hb4
      · have hbc_or : c'.val = 2 ∨ d'.val = 2 := by
          rcases hcd_adj with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        rcases hbc_or with h | h
        · exact e3 ((hadj_iff b' c').mpr (Or.inl (by omega)))
        · exact e4 ((hadj_iff b' d').mpr (Or.inl (by omega)))
      · have hbc_or : c'.val = 3 ∨ d'.val = 3 := by
          rcases hcd_adj with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact Or.inl h1
        rcases hbc_or with h | h
        · exact e3 ((hadj_iff b' c').mpr (Or.inr (Or.inl (by omega))))
        · exact e4 ((hadj_iff b' d').mpr (Or.inr (Or.inl (by omega))))
    let sh : ℕ → Fin 5 → Fin 5 := fun k x => ⟨(x.val + k) % 5, Nat.mod_lt _ (by decide)⟩
    have hsh_adj : ∀ (k : ℕ) (x y : Fin 5), cycle5.Adj x y ↔ cycle5.Adj (sh k x) (sh k y) := by
      intro k x y
      induction k with
      | zero =>
        have hx : sh 0 x = x := Fin.ext (by dsimp [sh]; exact Nat.mod_eq_of_lt x.isLt)
        have hy : sh 0 y = y := Fin.ext (by dsimp [sh]; exact Nat.mod_eq_of_lt y.isLt)
        rw [hx, hy]
      | succ k ih =>
        rw [ih, hsh]
        have hx : (⟨((sh k x).val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = sh (k + 1) x :=
          Fin.ext (by dsimp [sh]; omega)
        have hy : (⟨((sh k y).val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = sh (k + 1) y :=
          Fin.ext (by dsimp [sh]; omega)
        rw [hx, hy]
    have hsh_inj : ∀ k, Function.Injective (sh k) := by
      intro k x y h; ext; have := congrArg Fin.val h; dsimp [sh] at this
      have := x.isLt; have := y.isLt; omega
    let k := (5 - a.val) % 5
    have h0 : sh k a = 0 := by ext; dsimp [sh, k]; have := a.isLt; omega
    exact hzero (sh k b) (sh k c) (sh k d)
      (h0 ▸ fun h => hac (hsh_inj k h)) (h0 ▸ fun h => had (hsh_inj k h))
      (fun h => hbc (hsh_inj k h)) (fun h => hbd (hsh_inj k h))
      (h0 ▸ (hsh_adj k a b).mp hab) ((hsh_adj k c d).mp hcd)
      (h0 ▸ (hsh_adj k a c).not.mp hno.1) (h0 ▸ (hsh_adj k a d).not.mp hno.2.1)
      ((hsh_adj k b c).not.mp hno.2.2.1) ((hsh_adj k b d).not.mp hno.2.2.2)
  have hc4 : C4Free cycle5 := by
    intro a b c d hac hbd hab hbc hcd hda
    have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hbdv : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    rw [hadj_iff] at hab hbc hcd hda
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; omega
  have hnin : ¬ HasIndep cycle5 3 := by
    rintro ⟨f, hf⟩
    have h01 := (hadj_iff _ _).not.mp (hf 0 1 (by decide))
    have h02 := (hadj_iff _ _).not.mp (hf 0 2 (by decide))
    have h12 := (hadj_iff _ _).not.mp (hf 1 2 (by decide))
    have n01 : (f 0).val ≠ (f 1).val := fun h => (by decide : (0 : Fin 3) ≠ 1) (f.injective (Fin.ext h))
    have n02 : (f 0).val ≠ (f 2).val := fun h => (by decide : (0 : Fin 3) ≠ 2) (f.injective (Fin.ext h))
    have n12 : (f 1).val ≠ (f 2).val := fun h => (by decide : (1 : Fin 3) ≠ 2) (f.injective (Fin.ext h))
    have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; omega
  exact ⟨hd, hcd_f, h2k2, hc4, hncl, hnin⟩

/-! ### Part 1: Lemma 4 (`lem:k4-d`, parent verbatim) -/

open Classical

private lemma lem_k4_d {V : Type u} (G : SimpleGraph V)
    (hD : DiamondFree G) (hCD : CoDiamondFree G)
    (f : Fin 4 ↪ V) (hind : ∀ i j, ¬ G.Adj (f i) (f j)) :
    G.IsBipartite := by
  let S : Set (Set V) := {A : Set V | Set.range f ⊆ A ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch ⟨s0, hs0⟩
    refine ⟨⋃ s ∈ c, s, ⟨?_, ?_⟩, fun s hs => Set.subset_biUnion_of_mem (u := id) hs⟩
    · exact (hc hs0).1.trans (Set.subset_biUnion_of_mem (u := id) hs0)
    · intro x hx y hy
      obtain ⟨sx, hsx, hxs⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨sy, hsy, hys⟩ := Set.mem_iUnion₂.mp hy
      rcases hch.total hsx hsy with hle | hle
      · exact (hc hsy).2 x (hle hxs) y hys
      · exact (hc hsx).2 x hxs y (hle hys)
  have hmem0 : Set.range f ∈ S := ⟨Set.Subset.rfl, by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hind i j⟩
  obtain ⟨A, hrangeA, hAmax⟩ := zorn_subset_nonempty S hchain (Set.range f) hmem0
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := hAmax.prop.2
  have hnon_nb : ∀ b : V, b ∉ A →
      ∃ a ∈ A, G.Adj b a ∧ ∀ c ∈ A, ∀ d ∈ A, ¬ G.Adj b c → ¬ G.Adj b d → c = d := by
    intro b hb
    have hex : ∃ a ∈ A, G.Adj b a := by
      by_contra hno
      push Not at hno
      have hins : insert b A ∈ S := by
        refine ⟨hAmax.prop.1.trans (Set.subset_insert _ _), ?_⟩
        intro x hx y hy
        rcases Set.mem_insert_iff.mp hx with rfl | hxA <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyA
        · exact G.loopless.irrefl _
        · exact hno y hyA
        · exact fun h => hno x hxA (h.symm)
        · exact hAind x hxA y hyA
      have hsub := hAmax.le_of_ge hins (Set.subset_insert b A)
      exact hb (hsub (Set.mem_insert b A))
    obtain ⟨a, haA, hba⟩ := hex
    refine ⟨a, haA, hba, fun c hcA d hdA hbc hbd => ?_⟩
    by_contra hcd
    exact hCD b a c d hcd hba hbc hbd
      (hAind a haA c hcA) (hAind a haA d hdA) (hAind c hcA d hdA)
  have hBind : ∀ b1 : V, b1 ∉ A → ∀ b2 : V, b2 ∉ A → ¬ G.Adj b1 b2 := by
    intro b1 hb1 b2 hb2 h12
    obtain ⟨a1, _, _, huniq1⟩ := hnon_nb b1 hb1
    obtain ⟨a2, _, _, huniq2⟩ := hnon_nb b2 hb2
    let bad := (Finset.univ.filter fun i : Fin 4 => ¬ G.Adj b1 (f i)) ∪
               (Finset.univ.filter fun i : Fin 4 => ¬ G.Adj b2 (f i))
    have hc1 : (Finset.univ.filter fun i : Fin 4 => ¬ G.Adj b1 (f i)).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj =>
        f.injective (huniq1 (f i) (hrangeA ⟨i, rfl⟩) (f j) (hrangeA ⟨j, rfl⟩)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    have hc2 : (Finset.univ.filter fun i : Fin 4 => ¬ G.Adj b2 (f i)).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj =>
        f.injective (huniq2 (f i) (hrangeA ⟨i, rfl⟩) (f j) (hrangeA ⟨j, rfl⟩)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    have hbad : bad.card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
    let good := Finset.univ \ bad
    have hgood : 2 ≤ good.card := by
      have hsum : good.card + bad.card = 4 := by
        simpa [good] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < good.card)
    have hi' := (Finset.mem_sdiff.mp hi).2
    have hj' := (Finset.mem_sdiff.mp hj).2
    simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hi' hj'
    exact hD b1 b2 (f i) (f j) (f.injective.ne hij) h12 hi'.1 hj'.1 hi'.2 hj'.2
      (hind i j)
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro v w hvw
  by_cases hv : v ∈ A <;> by_cases hw : w ∈ A
  · exact absurd hvw (hAind v hv w hw)
  · simp [hv, hw]
  · simp [hv, hw]
  · exact absurd hvw (hBind v hv w hw)

/-! ### Part 2: Lemma 5 (`lem:cd-bipartite`) -/

private lemma lem_cd_bipartite {V : Type u} (G : SimpleGraph V)
    (hCD : CoDiamondFree G) (hbip : G.IsBipartite) (hedge : ∃ u v : V, G.Adj u v) :
    (∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
      (∀ a ∈ A, Set.Subsingleton {b ∈ B | ¬ G.Adj a b}) ∧
      (∀ b ∈ B, Set.Subsingleton {a ∈ A | ¬ G.Adj b a})) ∨
    (∃ (w : V) (A B : Set V),
      (∀ v : V, ¬ G.Adj w v) ∧
      w ∉ A ∧ w ∉ B ∧ Disjoint A B ∧ A ∪ B ∪ {w} = Set.univ ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) := by
  obtain ⟨col⟩ := hbip
  let A : Set V := {v | col v = 0}
  let B : Set V := {v | col v = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hv1 hv2 => by
    change col v = 0 at hv1; change col v = 1 at hv2; rw [hv1] at hv2; exact absurd hv2 (by decide)
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun v => by
    have : col v = 0 ∨ col v = 1 := by omega
    exact this
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    col.valid hxy (by change col x = 0 at hx; change col y = 0 at hy; rw [hx, hy])
  have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy =>
    col.valid hxy (by change col x = 1 at hx; change col y = 1 at hy; rw [hx, hy])
  by_cases hiso : ∃ w : V, ∀ v : V, ¬ G.Adj w v
  · obtain ⟨w, hw⟩ := hiso
    have hw_uniq : ∀ w' : V, (∀ v : V, ¬ G.Adj w' v) → w' = w := by
      intro w' hw'
      by_contra hne
      obtain ⟨u, v, huv⟩ := hedge
      exact hCD u v w w' (Ne.symm hne) huv
        (fun h => hw u (h.symm)) (fun h => hw' u (h.symm))
        (fun h => hw v (h.symm)) (fun h => hw' v (h.symm)) (hw w')
    right
    refine ⟨w, A \ {w}, B \ {w}, hw, fun h => h.2 rfl, fun h => h.2 rfl,
      hdisj.mono Set.sdiff_subset Set.sdiff_subset, ?_,
      fun x hx y hy => hAind x hx.1 y hy.1, fun x hx y hy => hBind x hx.1 y hy.1, ?_⟩
    · ext v; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      by_cases hvw : v = w
      · exact Or.inr hvw
      · have : v ∈ A ∪ B := hcov.symm ▸ Set.mem_univ v
        rcases this with hv | hv
        · exact Or.inl (Or.inl ⟨hv, hvw⟩)
        · exact Or.inl (Or.inr ⟨hv, hvw⟩)
    · intro a ha b hb
      by_contra hnab
      have hna : ∃ c : V, G.Adj a c := by
        by_contra hno; push Not at hno; exact ha.2 (hw_uniq a hno)
      obtain ⟨c, hac⟩ := hna
      have hcB : c ∈ B := by
        rcases hcov.symm ▸ Set.mem_univ c with hcA | hcB
        · exact absurd hac (hAind a ha.1 c hcA)
        · exact hcB
      have hbw : b ≠ w := hb.2
      exact hCD a c b w hbw hac hnab (fun h => hw a (h.symm))
        (hBind c hcB b hb.1) (fun h => hw c (h.symm)) (fun h => hw b (h.symm))
  · push Not at hiso
    left
    refine ⟨A, B, hdisj, hcov, hAind, hBind, ?_, ?_⟩
    · intro a ha b1 hb1 b2 hb2
      by_contra hne
      obtain ⟨c, hac⟩ := hiso a
      have hcB : c ∈ B := by
        rcases hcov.symm ▸ Set.mem_univ c with hcA | hcB
        · exact absurd hac (hAind a ha c hcA)
        · exact hcB
      exact hCD a c b1 b2 hne hac hb1.2 hb2.2
        (hBind c hcB b1 hb1.1) (hBind c hcB b2 hb2.1) (hBind b1 hb1.1 b2 hb2.1)
    · intro b hb a1 ha1 a2 ha2
      by_contra hne
      obtain ⟨c, hbc⟩ := hiso b
      have hcA : c ∈ A := by
        rcases hcov.symm ▸ Set.mem_univ c with hcA | hcB
        · exact hcA
        · exact absurd hbc (hBind b hb c hcB)
      exact hCD b c a1 a2 hne hbc ha1.2 ha2.2
        (hAind c hcA a1 ha1.1) (hAind c hcA a2 ha2.1) (hAind a1 ha1.1 a2 ha2.1)

/-! ### Part 3: Lemma 6 (`lem:finite-d`) -/

private lemma deg_le_four_of_diamond {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hD : DiamondFree G) (hCD : CoDiamondFree G)
    (hncl4 : ¬ HasClique G 4) (hnin4 : ¬ HasIndep G 4) (x : V) :
    (Finset.univ.filter fun v : V => G.Adj x v).card ≤ 4 := by
  classical
  let N := Finset.univ.filter fun v : V => G.Adj x v
  change N.card ≤ 4
  by_cases hedge : ∃ a1 ∈ N, ∃ a2 ∈ N, G.Adj a1 a2
  · obtain ⟨a1, ha1, a2, ha2, h12⟩ := hedge
    have hxa1 := (Finset.mem_filter.mp ha1).2
    have hxa2 := (Finset.mem_filter.mp ha2).2
    let R := (N.erase a1).erase a2
    have hRno : ∀ u ∈ R, ¬ G.Adj a1 u ∧ ¬ G.Adj a2 u := by
      intro u hu
      have hu2 : u ≠ a2 := (Finset.mem_erase.mp hu).1
      have hu1 : u ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have hxu := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).2
      constructor
      · intro h1u
        by_cases h2u : G.Adj a2 u
        · exact hncl4 (clique4_of_quad hxa1 hxa2 hxu h12 h1u h2u)
        · exact hD x a1 a2 u hu2.symm hxa1 hxa2 hxu h12 h1u h2u
      · intro h2u
        by_cases h1u : G.Adj a1 u
        · exact hncl4 (clique4_of_quad hxa1 hxa2 hxu h12 h1u h2u)
        · exact hD x a2 a1 u hu1.symm hxa2 hxa1 hxu (h12.symm) h2u h1u
    have hRcl : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      by_contra hnuv
      exact hCD a1 a2 u v huv h12 (hRno u hu).1 (hRno v hv).1 (hRno u hu).2 (hRno v hv).2 hnuv
    have hRcard : R.card ≤ 2 := by
      by_contra hgt
      obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < R.card)
      have hxu := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).2
      have hxv := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
      have hxw := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2).2
      exact hncl4 (clique4_of_quad hxu hxv hxw (hRcl u hu v hv huv)
        (hRcl u hu w hw huw) (hRcl v hv w hw hvw))
    have hc1 : R.card + 1 = (N.erase a1).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.ne.symm, ha2⟩)
    have hc2 : (N.erase a1).card + 1 = N.card := Finset.card_erase_add_one ha1
    omega
  · push Not at hedge
    have := finset_card_le_of_not_hasIndep N (fun u hu v hv _ => hedge u hu v hv) hnin4
    omega

private lemma lem_finite_d_upper (V : Type*) [Fintype V] (G : SimpleGraph V)
    (hD : DiamondFree G) (hCD : CoDiamondFree G)
    (hncl4 : ¬ HasClique G 4) (hnin4 : ¬ HasIndep G 4) :
    Fintype.card V ≤ 9 := by
  classical
  by_cases hemp : IsEmpty V
  · simp [Fintype.card_eq_zero]
  obtain ⟨x⟩ := not_isEmpty_iff.mp hemp
  let N := Finset.univ.filter fun v : V => G.Adj x v
  let M := Finset.univ.filter fun v : V => Gᶜ.Adj x v
  have hN : N.card ≤ 4 := by
    convert deg_le_four_of_diamond G hD hCD hncl4 hnin4 x
  have hM : M.card ≤ 4 := by
    convert deg_le_four_of_diamond Gᶜ ((diamondFree_compl_iff G).mpr hCD)
      ((coDiamondFree_compl_iff G).mpr hD)
      ((hasClique_compl_iff G 4).not.mpr hnin4)
      ((hasIndep_compl_iff G 4).not.mpr hncl4) x
  have hpart : N.card + M.card + 1 = Fintype.card V := by
    have hd : Disjoint N M := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
    have hxN : x ∉ N := by simp [N]
    have hxM : x ∉ M := by simp [M]
    have hu : insert x (N ∪ M) = Finset.univ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, N, M, SimpleGraph.compl_adj]
      by_cases hv : v = x
      · exact Or.inl hv
      · by_cases ha : G.Adj x v
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ⟨Ne.symm hv, ha⟩)
    have hc := congrArg Finset.card hu
    rw [Finset.card_insert_of_notMem (by simp [hxN, hxM]), Finset.card_union_of_disjoint hd,
      Finset.card_univ] at hc
    omega
  omega

private lemma lem_finite_d :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      DiamondFree G → CoDiamondFree G → ¬ HasClique G 4 → ¬ HasIndep G 4 →
      Fintype.card V ≤ 9) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      DiamondFree G ∧ CoDiamondFree G ∧ ¬ HasClique G 4 ∧ ¬ HasIndep G 4 ∧
      Fintype.card V = 9) :=
  ⟨fun V _ G => lem_finite_d_upper V G,
   ⟨Fin 3 × Fin 3, inferInstance, rook3, rook3_props.1, rook3_props.2.1,
    rook3_props.2.2.2.2.1, rook3_props.2.2.2.2.2.1, rook3_props.2.2.2.2.2.2⟩⟩

/-! ### Part 4: Theorem 4 (`thm:diamond`) -/

private lemma indep_of_cd_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hCD : CoDiamondFree G) (hbip : G.IsBipartite) {b : ℕ} (hcard : 2 * b - 1 ≤ Fintype.card V) :
    HasIndep G b := by
  classical
  by_cases hedge : ∃ u v : V, G.Adj u v
  · rcases lem_cd_bipartite G hCD hbip hedge with
      ⟨A, B, hdisj, hcov, hAind, hBind, _, _⟩ |
      ⟨w, A, B, hw, hwA, hwB, hdisj, hcov, hAind, hBind, _⟩
    · let fA := Finset.univ.filter fun v : V => v ∈ A
      let fB := Finset.univ.filter fun v : V => v ∈ B
      have hsum : fA.card + fB.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h1 h2 =>
          Set.disjoint_left.mp hdisj h1 h2)]
        have : fA ∪ fB = Finset.univ := by
          ext v; simp only [fA, fB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (hcov.symm ▸ Set.mem_univ v : v ∈ A ∪ B)
        rw [this, Finset.card_univ]
      by_cases h1 : b ≤ fA.card
      · exact hasIndep_of_finset fA h1 fun x hx y hy _ =>
          hAind x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
      · exact hasIndep_of_finset fB (by omega) fun x hx y hy _ =>
          hBind x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
    · let fA := Finset.univ.filter fun v : V => v ∈ A
      let fB := Finset.univ.filter fun v : V => v ∈ B
      have hsum : fA.card + fB.card + 1 = Fintype.card V := by
        have hd : Disjoint fA fB := Finset.disjoint_filter.mpr fun v _ h1 h2 =>
          Set.disjoint_left.mp hdisj h1 h2
        have hnw : w ∉ fA ∪ fB := by simp [fA, fB, hwA, hwB]
        have : insert w (fA ∪ fB) = Finset.univ := by
          ext v; simp only [fA, fB, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          have hv : v ∈ A ∪ B ∪ {w} := hcov.symm ▸ Set.mem_univ v
          rcases hv with (h1 | h2) | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3
        have hc := congrArg Finset.card this
        rw [Finset.card_insert_of_notMem hnw, Finset.card_union_of_disjoint hd, Finset.card_univ] at hc
        omega
      by_cases h1 : b - 1 ≤ fA.card
      · refine hasIndep_of_finset (insert w fA) ?_ ?_
        · rw [Finset.card_insert_of_notMem (by simp [fA, hwA])]; omega
        · intro x hx y hy _
          rcases Finset.mem_insert.mp hx with rfl | hxA <;>
          rcases Finset.mem_insert.mp hy with rfl | hyA
          · exact hw _
          · exact hw _
          · exact fun h => hw _ (h.symm)
          · exact hAind x (Finset.mem_filter.mp hxA).2 y (Finset.mem_filter.mp hyA).2
      · refine hasIndep_of_finset (insert w fB) ?_ ?_
        · rw [Finset.card_insert_of_notMem (by simp [fB, hwB])]; omega
        · intro x hx y hy _
          rcases Finset.mem_insert.mp hx with rfl | hxB <;>
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hw _
          · exact hw _
          · exact fun h => hw _ (h.symm)
          · exact hBind x (Finset.mem_filter.mp hxB).2 y (Finset.mem_filter.mp hyB).2
  · push Not at hedge
    exact hasIndep_of_finset Finset.univ (by rw [Finset.card_univ]; omega) fun x _ y _ _ => hedge x y

private lemma no_K3_free_Z_ge_7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hD : DiamondFree G) (hCD : CoDiamondFree G)
    (hncl3 : ¬ HasClique G 3) (hnin4 : ¬ HasIndep G 4) :
    Fintype.card V ≤ 6 := by
  classical
  have hle9 : Fintype.card V ≤ 9 :=
    lem_finite_d_upper V G hD hCD (fun h => hncl3 (hasClique_mono (by omega) h)) hnin4
  have hdeg_le3 : ∀ x : V, (Finset.univ.filter fun v : V => G.Adj x v).card ≤ 3 := by
    intro x
    have hind : ∀ u ∈ Finset.univ.filter (fun v : V => G.Adj x v),
        ∀ v ∈ Finset.univ.filter (fun v : V => G.Adj x v), u ≠ v → ¬ G.Adj u v :=
      fun u hu v hv _ huv =>
        hncl3 (clique3_of_triple (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv)
    have := finset_card_le_of_not_hasIndep _ hind hnin4
    omega
  by_contra hge7
  have hdeg_eq3 : ∀ x : V, (Finset.univ.filter fun v : V => G.Adj x v).card = 3 := by
    intro x
    let N := Finset.univ.filter fun v : V => G.Adj x v
    let M := Finset.univ.filter fun v : V => v ≠ x ∧ ¬ G.Adj x v
    have hpart : N.card + M.card + 1 = Fintype.card V := by
      have hd : Disjoint N M := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
      have hxN : x ∉ N := by simp [N]
      have hxM : x ∉ M := by simp [M]
      have hu : insert x (N ∪ M) = Finset.univ := by
        ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, N, M]
        by_cases hv : v = x
        · exact Or.inl hv
        · by_cases ha : G.Adj x v
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr ⟨hv, ha⟩)
      have hc := congrArg Finset.card hu
      rw [Finset.card_insert_of_notMem (by simp [hxN, hxM]), Finset.card_union_of_disjoint hd,
        Finset.card_univ] at hc
      omega
    have hNle := hdeg_le3 x
    have hMno3 : ¬ ∃ u ∈ M, ∃ v ∈ M, ∃ w ∈ M, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ¬ G.Adj u v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w := by
      rintro ⟨u, hu, v, hv, w, hw, huv, huw, hvw, e1, e2, e3⟩
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hw' := (Finset.mem_filter.mp hw).2
      exact hnin4 (indep4_of_quad hu'.1.symm hv'.1.symm hw'.1.symm huv huw hvw
        hu'.2 hv'.2 hw'.2 e1 e2 e3)
    by_cases h0 : N.card = 0
    · have hM6 : 6 ≤ Fintype.card M := by rw [Fintype.card_coe]; omega
      exfalso
      rcases ramsey_3_3 (G.induce (M : Set V)) hM6 with ⟨f, hf⟩ | ⟨f, hf⟩
      · exact hncl3 ⟨f.trans (Function.Embedding.subtype _), fun i j hij => hf i j hij⟩
      · exact hMno3 ⟨(f 0).1, (f 0).2, (f 1).1, (f 1).2, (f 2).1, (f 2).2,
          fun h => (by decide : (0 : Fin 3) ≠ 1) (f.injective (Subtype.ext h)),
          fun h => (by decide : (0 : Fin 3) ≠ 2) (f.injective (Subtype.ext h)),
          fun h => (by decide : (1 : Fin 3) ≠ 2) (f.injective (Subtype.ext h)),
          hf 0 1 (by decide), hf 0 2 (by decide), hf 1 2 (by decide)⟩
    · by_cases h1 : N.card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have hxa : G.Adj x a := (Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a)).2
        let B1 := M.filter fun v => G.Adj a v
        let B2 := M.filter fun v => ¬ G.Adj a v
        have hBpart : B1.card + B2.card = M.card := Finset.card_filter_add_card_filter_not _
        have hB1ind : ∀ u ∈ B1, ∀ v ∈ B1, u ≠ v → ¬ G.Adj u v := fun u hu v hv _ huv =>
          hncl3 (clique3_of_triple (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv)
        have hB1le : B1.card ≤ 3 := by
          have := finset_card_le_of_not_hasIndep B1 hB1ind hnin4; omega
        have hB2cl : ∀ u ∈ B2, ∀ v ∈ B2, u ≠ v → G.Adj u v := fun u hu v hv huv => by
          by_contra hnuv
          have huM := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hvM := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          exact hCD x a u v huv hxa huM.2 hvM.2
            (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hnuv
        have hB2le : B2.card ≤ 2 := by
          have := finset_card_le_of_not_hasClique B2 hB2cl hncl3; omega
        have hB1eq : B1.card = 3 := by omega
        have hB2eq : B2.card = 2 := by omega
        obtain ⟨u, v, huv, hB2⟩ := Finset.card_eq_two.mp hB2eq
        have huB2 : u ∈ B2 := hB2 ▸ Finset.mem_insert_self u {v}
        have hvB2 : v ∈ B2 := hB2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hnu_sub : (B1.filter fun w => G.Adj u w).card +
            (B1.filter fun w => G.Adj v w).card ≤ B1.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun w _ h1' h2' =>
            hncl3 (clique3_of_triple (hB2cl u huB2 v hvB2 huv) h1' h2'))]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hex_le1 : ∃ z ∈ B2, (B1.filter fun w => G.Adj z w).card ≤ 1 := by
          by_cases hdu : (B1.filter fun w => G.Adj u w).card ≤ 1
          · exact ⟨u, huB2, hdu⟩
          · exact ⟨v, hvB2, by omega⟩
        obtain ⟨z, hzB2, hdz⟩ := hex_le1
        have hzM := (Finset.mem_filter.mp (Finset.mem_filter.mp hzB2).1).2
        let B1n := B1.filter fun w => ¬ G.Adj z w
        have hB1n : 2 ≤ B1n.card := by
          have := Finset.card_filter_add_card_filter_not (s := B1) (p := fun w => G.Adj z w)
          change (B1.filter fun w => G.Adj z w).card + B1n.card = B1.card at this
          omega
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < B1n.card)
        have hw1B := (Finset.mem_filter.mp hw1).1
        have hw2B := (Finset.mem_filter.mp hw2).1
        have hw1M := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1B).1).2
        have hw2M := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2B).1).2
        have hzw1 : ¬ G.Adj z w1 := (Finset.mem_filter.mp hw1).2
        have hzw2 : ¬ G.Adj z w2 := (Finset.mem_filter.mp hw2).2
        have hnzw1 : z ≠ w1 := fun h => by
          have := (Finset.mem_filter.mp hzB2).2; rw [h] at this; exact this (Finset.mem_filter.mp hw1B).2
        have hnzw2 : z ≠ w2 := fun h => by
          have := (Finset.mem_filter.mp hzB2).2; rw [h] at this; exact this (Finset.mem_filter.mp hw2B).2
        exact False.elim (hMno3 ⟨z, (Finset.mem_filter.mp hzB2).1, w1, (Finset.mem_filter.mp hw1B).1,
          w2, (Finset.mem_filter.mp hw2B).1, hnzw1, hnzw2, hw12, hzw1, hzw2,
          hB1ind w1 hw1B w2 hw2B hw12⟩)
      · by_cases h2 : N.card = 2
        · obtain ⟨a1, a2, ha12, hN⟩ := Finset.card_eq_two.mp h2
          have hxa1 : G.Adj x a1 := (Finset.mem_filter.mp (hN ▸ Finset.mem_insert_self a1 {a2})).2
          have hxa2 : G.Adj x a2 := (Finset.mem_filter.mp (hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).2
          have hna12 : ¬ G.Adj a1 a2 := fun h => hncl3 (clique3_of_triple hxa1 hxa2 h)
          let B1 := M.filter fun v => G.Adj a1 v
          let B2 := M.filter fun v => G.Adj a2 v
          let B0 := M.filter fun v => ¬ G.Adj a1 v ∧ ¬ G.Adj a2 v
          have hB1ind : ∀ u ∈ B1, ∀ v ∈ B1, u ≠ v → ¬ G.Adj u v := fun u hu v hv _ huv =>
            hncl3 (clique3_of_triple (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv)
          have hB2ind : ∀ u ∈ B2, ∀ v ∈ B2, u ≠ v → ¬ G.Adj u v := fun u hu v hv _ huv =>
            hncl3 (clique3_of_triple (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv)
          have hB1le : B1.card ≤ 2 := by
            by_contra hgt
            obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < B1.card)
            exact hMno3 ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1,
              w, (Finset.mem_filter.mp hw).1, huv, huw, hvw,
              hB1ind u hu v hv huv, hB1ind u hu w hw huw, hB1ind v hv w hw hvw⟩
          have hB2le : B2.card ≤ 2 := by
            by_contra hgt
            obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < B2.card)
            exact hMno3 ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1,
              w, (Finset.mem_filter.mp hw).1, huv, huw, hvw,
              hB2ind u hu v hv huv, hB2ind u hu w hw huw, hB2ind v hv w hw hvw⟩
          have hB0le : B0.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
            by_contra huv
            have hu0 := (Finset.mem_filter.mp hu).2
            have hv0 := (Finset.mem_filter.mp hv).2
            by_cases euv : G.Adj u v
            · exact hCD u v a1 a2 ha12 euv (fun h => hu0.1 (h.symm)) (fun h => hu0.2 (h.symm))
                (fun h => hv0.1 (h.symm)) (fun h => hv0.2 (h.symm)) hna12
            · have huM := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
              have hvM := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
              exact hCD x a1 u v huv hxa1 huM.2 hvM.2 hu0.1 hv0.1 euv
          have hMsub : M ⊆ B1 ∪ B2 ∪ B0 := fun v hv => by
            by_cases e1 : G.Adj a1 v
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, e1⟩))
            · by_cases e2 : G.Adj a2 v
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, e2⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, e1, e2⟩)
          have hMle4 : M.card ≥ 4 := by omega
          have hcard_u : M.card ≤ (B1 ∪ B2).card + B0.card :=
            (Finset.card_le_card hMsub).trans (Finset.card_union_le _ _)
          have hB12_ge : 3 ≤ (B1 ∪ B2).card := by omega
          have hboth_disj : Disjoint B1 B2 → False := by
            intro hdj
            have hsum : B1.card + B2.card = (B1 ∪ B2).card := (Finset.card_union_of_disjoint hdj).symm
            have : B1.card = 2 ∨ B2.card = 2 := by omega
            rcases this with hc | hc
            · obtain ⟨u1, u2, hu12, hB1⟩ := Finset.card_eq_two.mp hc
              have hu1 := hB1 ▸ Finset.mem_insert_self u1 {u2}
              have hu2 := hB1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2)
              have hu1_n2 : ¬ G.Adj a2 u1 := fun h =>
                Finset.disjoint_left.mp hdj hu1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, h⟩)
              have hu2_n2 : ¬ G.Adj a2 u2 := fun h =>
                Finset.disjoint_left.mp hdj hu2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu2).1, h⟩)
              exact hCD x a2 u1 u2 hu12 hxa2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2.2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2.2
                hu1_n2 hu2_n2 (hB1ind u1 hu1 u2 hu2 hu12)
            · obtain ⟨u1, u2, hu12, hB2⟩ := Finset.card_eq_two.mp hc
              have hu1 := hB2 ▸ Finset.mem_insert_self u1 {u2}
              have hu2 := hB2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2)
              have hu1_n1 : ¬ G.Adj a1 u1 := fun h =>
                Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, h⟩) hu1
              have hu2_n1 : ¬ G.Adj a1 u2 := fun h =>
                Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu2).1, h⟩) hu2
              exact hCD x a1 u1 u2 hu12 hxa1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2.2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2.2
                hu1_n1 hu2_n1 (hB2ind u1 hu1 u2 hu2 hu12)
          have hnot_dj : ¬ Disjoint B1 B2 := fun h => hboth_disj h
          have hB12_card_eq : B1.card = 2 ∧ B2.card = 2 ∧ (B1 ∩ B2).card = 1 ∧ B0.card = 1 := by
            have := Finset.card_union_add_card_inter B1 B2
            have hinter : 1 ≤ (B1 ∩ B2).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnot_dj)
            omega
          obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hB12_card_eq.2.2.1
          have hu2_12 : u2 ∈ B1 ∩ B2 := hu2_eq ▸ Finset.mem_singleton_self u2
          have hu2_1 := (Finset.mem_inter.mp hu2_12).1
          have hu2_2 := (Finset.mem_inter.mp hu2_12).2
          have he1_card : (B1.erase u2).card = 1 := by
            have := Finset.card_erase_add_one hu2_1; omega
          have he2_card : (B2.erase u2).card = 1 := by
            have := Finset.card_erase_add_one hu2_2; omega
          obtain ⟨u1, hu1_eq⟩ := Finset.card_eq_one.mp he1_card
          obtain ⟨u3, hu3_eq⟩ := Finset.card_eq_one.mp he2_card
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hB12_card_eq.2.2.2
          have hu1_e := hu1_eq ▸ Finset.mem_singleton_self u1
          have hu3_e := hu3_eq ▸ Finset.mem_singleton_self u3
          have hw_B0 : w ∈ B0 := hw_eq ▸ Finset.mem_singleton_self w
          have hu1_1 : u1 ∈ B1 := (Finset.mem_erase.mp hu1_e).2
          have hu12 : u1 ≠ u2 := (Finset.mem_erase.mp hu1_e).1
          have hu3_2 : u3 ∈ B2 := (Finset.mem_erase.mp hu3_e).2
          have hu32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3_e).1
          have hu1_not2 : ¬ G.Adj a2 u1 := fun h => by
            have : u1 ∈ B1 ∩ B2 := Finset.mem_inter.mpr ⟨hu1_1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1_1).1, h⟩⟩
            rw [hu2_eq, Finset.mem_singleton] at this; exact hu12 this
          have hu3_not1 : ¬ G.Adj a1 u3 := fun h => by
            have : u3 ∈ B1 ∩ B2 := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu3_2).1, h⟩, hu3_2⟩
            rw [hu2_eq, Finset.mem_singleton] at this; exact hu32 this
          have hu13 : u1 ≠ u3 := fun h => hu3_not1 (h ▸ (Finset.mem_filter.mp hu1_1).2)
          have hw0 := (Finset.mem_filter.mp hw_B0).2
          have hwM := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_B0).1).2
          have hwu1 : w ≠ u1 := fun h => hw0.1 (h ▸ (Finset.mem_filter.mp hu1_1).2)
          have hwu3 : w ≠ u3 := fun h => hw0.2 (h ▸ (Finset.mem_filter.mp hu3_2).2)
          have he_u13 : G.Adj u1 u3 := by
            by_contra hn
            exact hMno3 ⟨u1, (Finset.mem_filter.mp hu1_1).1, u2, (Finset.mem_filter.mp hu2_1).1,
              u3, (Finset.mem_filter.mp hu3_2).1, hu12, hu13, hu32.symm,
              hB1ind u1 hu1_1 u2 hu2_1 hu12, hn, hB2ind u2 hu2_2 u3 hu3_2 hu32.symm⟩
          have he_wu3 : G.Adj w u3 := by
            by_contra hn
            exact hCD x a1 w u3 hwu3 hxa1 hwM.2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hu3_2).1).2.2 hw0.1 hu3_not1 hn
          have he_wu1 : G.Adj w u1 := by
            by_contra hn
            exact hCD x a2 w u1 hwu1 hxa2 hwM.2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hu1_1).1).2.2 hw0.2 hu1_not2 hn
          exact False.elim (hncl3 (clique3_of_triple he_wu1 he_wu3 he_u13))
        · have hNle' : N.card ≤ 3 := hdeg_le3 x
          have hNeq : N.card = 3 := by omega
          exact hNeq
  -- Now G is 3-regular with 7 ≤ |V| ≤ 9.
  have hcard_even : 2 ∣ 3 * Fintype.card V := by
    have hsum : ∑ v : V, (Finset.univ.filter fun w : V => G.Adj v w).card = 3 * Fintype.card V := by
      simp [hdeg_eq3, mul_comm]
    have hdeg_sum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have heq : ∑ v : V, G.degree v = ∑ v : V, (Finset.univ.filter fun w : V => G.Adj v w).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    exact ⟨G.edgeFinset.card, by omega⟩
  have hcard8 : Fintype.card V = 8 := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  let A := Finset.univ.filter fun v : V => G.Adj x v
  let B := Finset.univ.filter fun v : V => v ≠ x ∧ ¬ G.Adj x v
  have hAcard : A.card = 3 := hdeg_eq3 x
  have hBcard : B.card = 4 := by
    have hd : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
    have hxA : x ∉ A := by simp [A]
    have hxB : x ∉ B := by simp [B]
    have hu : insert x (A ∪ B) = Finset.univ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, A, B]
      by_cases hv : v = x
      · exact Or.inl hv
      · by_cases ha : G.Adj x v
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ⟨hv, ha⟩)
    have hc := congrArg Finset.card hu
    rw [Finset.card_insert_of_notMem (by simp [hxA, hxB]), Finset.card_union_of_disjoint hd,
      Finset.card_univ] at hc
    omega
  have hAind : ∀ a1 ∈ A, ∀ a2 ∈ A, ¬ G.Adj a1 a2 := fun a1 h1 a2 h2 ha =>
    hncl3 (clique3_of_triple (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 ha)
  let dA : V → ℕ := fun b => (A.filter fun a => G.Adj b a).card
  let dB : V → ℕ := fun b => (B.filter fun c => G.Adj b c).card
  have hdAB : ∀ b ∈ B, dA b + dB b = 3 := by
    intro b hb
    have hnbx : ¬ G.Adj b x := fun h => (Finset.mem_filter.mp hb).2.2 (h.symm)
    have hd : Disjoint (A.filter fun a => G.Adj b a) (B.filter fun c => G.Adj b c) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hu : (A.filter fun a => G.Adj b a) ∪ (B.filter fun c => G.Adj b c) =
        Finset.univ.filter fun v => G.Adj b v := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hbv
        by_cases hxv : G.Adj x v
        · exact Or.inl ⟨hxv, hbv⟩
        · exact Or.inr ⟨⟨fun h => hnbx (h ▸ hbv), hxv⟩, hbv⟩
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, hdeg_eq3 b] at hc
    exact hc
  have hdA_pos : ∀ b ∈ B, 1 ≤ dA b := by
    intro b hb
    by_contra h0
    have hbno : ∀ a ∈ A, ¬ G.Adj a b := fun a ha hab => by
      have : a ∈ A.filter fun a => G.Adj b a := Finset.mem_filter.mpr ⟨ha, hab.symm⟩
      have hpos : 0 < dA b := Finset.card_pos.mpr ⟨a, this⟩
      omega
    obtain ⟨a1, ha1, a2, ha2, a3, ha3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < A.card)
    have hba1 : a1 ≠ b := fun h => (Finset.mem_filter.mp hb).2.2 (h ▸ (Finset.mem_filter.mp ha1).2)
    have hba2 : a2 ≠ b := fun h => (Finset.mem_filter.mp hb).2.2 (h ▸ (Finset.mem_filter.mp ha2).2)
    have hba3 : a3 ≠ b := fun h => (Finset.mem_filter.mp hb).2.2 (h ▸ (Finset.mem_filter.mp ha3).2)
    exact hnin4 (indep4_of_quad h12 h13 hba1 h23 hba2 hba3
      (hAind a1 ha1 a2 ha2) (hAind a1 ha1 a3 ha3) (hbno a1 ha1)
      (hAind a2 ha2 a3 ha3) (hbno a2 ha2) (hbno a3 ha3))
  have hsum_dA : ∑ b ∈ B, dA b = 6 := by
    have hswap : ∑ b ∈ B, dA b = ∑ a ∈ A, (B.filter fun b => G.Adj a b).card := by
      simp only [dA, Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        simp [G.adj_comm]
    rw [hswap]
    have hda : ∀ a ∈ A, (B.filter fun b => G.Adj a b).card = 2 := by
      intro a ha
      have hxa : G.Adj x a := (Finset.mem_filter.mp ha).2
      have hsub : Finset.univ.filter (fun v => G.Adj a v) =
          insert x (B.filter fun b => G.Adj a b) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B]
        constructor
        · intro hav
          by_cases hvx : v = x
          · exact Or.inl hvx
          · exact Or.inr ⟨⟨hvx, fun hxv => hncl3 (clique3_of_triple hxa hxv hav)⟩, hav⟩
        · rintro (rfl | ⟨_, hav⟩)
          · exact hxa.symm
          · exact hav
      have hxn : x ∉ B.filter fun b => G.Adj a b := by simp [B]
      have hc := congrArg Finset.card hsub
      rw [hdeg_eq3 a, Finset.card_insert_of_notMem hxn] at hc
      omega
    rw [Finset.sum_congr rfl hda, Finset.sum_const, hAcard]
    norm_num
  have hsum_dB : ∑ b ∈ B, dB b = 6 := by
    have : ∑ b ∈ B, (dA b + dB b) = ∑ _ ∈ B, 3 := Finset.sum_congr rfl hdAB
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hBcard] at this
    omega
  have hno_dA3 : ∀ b ∈ B, dA b ≠ 3 := by
    intro b hb h3
    have hdB0 : dB b = 0 := by have := hdAB b hb; omega
    let B' := B.erase b
    have hB'card : B'.card = 3 := by
      have : B'.card + 1 = B.card := Finset.card_erase_add_one hb; omega
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < B'.card)
    have hnb : ∀ c ∈ B', ¬ G.Adj b c := fun c hc hbc => by
      have : c ∈ B.filter fun z => G.Adj b z := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hc).2, hbc⟩
      have hpos : 0 < dB b := Finset.card_pos.mpr ⟨c, this⟩; omega
    have hB'eq : B' = {u, v, w} := (Finset.eq_of_subset_of_card_le (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) (by
      rw [hB'card, Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton])).symm
    have hsum' : dB u + dB v + dB w = 6 := by
      have hsb : ∑ c ∈ B, dB c = dB b + ∑ c ∈ B', dB c := (Finset.add_sum_erase B dB hb).symm
      rw [hsum_dB, hdB0, zero_add, hB'eq, Finset.sum_insert (by simp [huv, huw]),
        Finset.sum_insert (by simp [hvw]), Finset.sum_singleton] at hsb
      omega
    have hle2 : ∀ c ∈ B', dB c ≤ 2 := fun c hc => by
      have hcB := (Finset.mem_erase.mp hc).2; have := hdAB c hcB; have := hdA_pos c hcB; omega
    have hdu2 : dB u = 2 := by have := hle2 u hu; have := hle2 v hv; have := hle2 w hw; omega
    have hdv2 : dB v = 2 := by have := hle2 u hu; have := hle2 v hv; have := hle2 w hw; omega
    have heq_sub : ∀ p ∈ B', dB p = 2 → B.filter (fun c => G.Adj p c) = B'.erase p := fun p hp hdp =>
      Finset.eq_of_subset_of_card_le (fun c hc =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.ne.symm,
          Finset.mem_erase.mpr ⟨fun h => hnb p hp ((h ▸ (Finset.mem_filter.mp hc).2).symm),
            (Finset.mem_filter.mp hc).1⟩⟩) (by
        have hce : (B'.erase p).card + 1 = B'.card := Finset.card_erase_add_one hp
        change (B.filter fun c => G.Adj p c).card = 2 at hdp
        omega)
    have h1 := heq_sub u hu hdu2
    have h2 := heq_sub v hv hdv2
    exact hncl3 (clique3_of_triple
      (Finset.mem_filter.mp (h1.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩)).2
      (Finset.mem_filter.mp (h1.symm ▸ Finset.mem_erase.mpr ⟨huw.symm, hw⟩)).2
      (Finset.mem_filter.mp (h2.symm ▸ Finset.mem_erase.mpr ⟨hvw.symm, hw⟩)).2)
  have hdA_vals : ∀ b ∈ B, dA b = 1 ∨ dA b = 2 := by
    intro b hb
    have h1 := hdA_pos b hb
    have h2 := hno_dA3 b hb
    have h3 := hdAB b hb
    omega
  have hcounts : (B.filter fun b => dA b = 2).card = 2 ∧ (B.filter fun b => dA b = 1).card = 2 := by
    let P2 := B.filter fun b => dA b = 2
    let P1 := B.filter fun b => dA b = 1
    have hd : Disjoint P2 P1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hu : P2 ∪ P1 = B := by
      ext b; simp only [P2, P1, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hb =>
        (hdA_vals b hb).elim (fun h => Or.inr ⟨hb, h⟩) (fun h => Or.inl ⟨hb, h⟩)⟩
    have hc : P2.card + P1.card = 4 := by rw [← Finset.card_union_of_disjoint hd, hu, hBcard]
    have hs : 2 * P2.card + P1.card = 6 := by
      rw [← hu, Finset.sum_union hd] at hsum_dA
      have s2 : ∑ b ∈ P2, dA b = 2 * P2.card := by
        rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2, Finset.sum_const, smul_eq_mul]; ring
      have s1 : ∑ b ∈ P1, dA b = P1.card := by
        calc ∑ b ∈ P1, dA b = ∑ _ ∈ P1, 1 := Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2
          _ = P1.card := by simp
      rw [s2, s1] at hsum_dA; omega
    change P2.card = 2 ∧ P1.card = 2
    exact ⟨by omega, by omega⟩
  obtain ⟨b1, b2, hb12, hP2⟩ := Finset.card_eq_two.mp hcounts.1
  obtain ⟨b3, b4, hb34, hP1⟩ := Finset.card_eq_two.mp hcounts.2
  have hb1P : b1 ∈ B.filter fun b => dA b = 2 := hP2 ▸ Finset.mem_insert_self b1 {b2}
  have hb2P : b2 ∈ B.filter fun b => dA b = 2 := hP2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)
  have hb3P : b3 ∈ B.filter fun b => dA b = 1 := hP1 ▸ Finset.mem_insert_self b3 {b4}
  have hb4P : b4 ∈ B.filter fun b => dA b = 1 := hP1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b4)
  have hb1B := (Finset.mem_filter.mp hb1P).1
  have hb2B := (Finset.mem_filter.mp hb2P).1
  have hb3B := (Finset.mem_filter.mp hb3P).1
  have hb4B := (Finset.mem_filter.mp hb4P).1
  have hB_eq : B = {b1, b2, b3, b4} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · have h13 : b1 ≠ b3 := fun h => by have := (Finset.mem_filter.mp hb1P).2; have := (Finset.mem_filter.mp hb3P).2; rw [h] at *; omega
      have h14 : b1 ≠ b4 := fun h => by have := (Finset.mem_filter.mp hb1P).2; have := (Finset.mem_filter.mp hb4P).2; rw [h] at *; omega
      have h23 : b2 ≠ b3 := fun h => by have := (Finset.mem_filter.mp hb2P).2; have := (Finset.mem_filter.mp hb3P).2; rw [h] at *; omega
      have h24 : b2 ≠ b4 := fun h => by have := (Finset.mem_filter.mp hb2P).2; have := (Finset.mem_filter.mp hb4P).2; rw [h] at *; omega
      rw [hBcard, Finset.card_insert_of_notMem (by simp [hb12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [hb34]), Finset.card_singleton]
  have hdB1 : dB b1 = 1 := by have := hdAB b1 hb1B; have := (Finset.mem_filter.mp hb1P).2; omega
  have hdB2 : dB b2 = 1 := by have := hdAB b2 hb2B; have := (Finset.mem_filter.mp hb2P).2; omega
  have hdB3 : dB b3 = 2 := by have := hdAB b3 hb3B; have := (Finset.mem_filter.mp hb3P).2; omega
  have hdB4 : dB b4 = 2 := by have := hdAB b4 hb4B; have := (Finset.mem_filter.mp hb4P).2; omega
  have h13 : b1 ≠ b3 := fun h => by have := (Finset.mem_filter.mp hb1P).2; have := (Finset.mem_filter.mp hb3P).2; rw [h] at *; omega
  have h14 : b1 ≠ b4 := fun h => by have := (Finset.mem_filter.mp hb1P).2; have := (Finset.mem_filter.mp hb4P).2; rw [h] at *; omega
  have h23 : b2 ≠ b3 := fun h => by have := (Finset.mem_filter.mp hb2P).2; have := (Finset.mem_filter.mp hb3P).2; rw [h] at *; omega
  have h24 : b2 ≠ b4 := fun h => by have := (Finset.mem_filter.mp hb2P).2; have := (Finset.mem_filter.mp hb4P).2; rw [h] at *; omega
  by_cases e34 : G.Adj b3 b4
  · -- Path case: b3 connects to exactly one of {b1, b2}, b4 to the other.
    have hex_nb3 : ∃ p ∈ ({b1, b2} : Finset V), G.Adj b3 p := by
      have hcard_f : ((B.filter fun c => G.Adj b3 c).erase b4).card = 1 := by
        have hce : ((B.filter fun c => G.Adj b3 c).erase b4).card + 1 = (B.filter fun c => G.Adj b3 c).card :=
          Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hb4B, e34⟩)
        change (B.filter fun c => G.Adj b3 c).card = 2 at hdB3; omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard_f
      have hp' := hp ▸ Finset.mem_singleton_self p
      have hpB := (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).1
      have hpb4 := (Finset.mem_erase.mp hp').1
      have hpb3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2.ne.symm
      rw [hB_eq] at hpB; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB
      rcases hpB with h | h | h | h
      · exact ⟨p, by simp [h], (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2⟩
      · exact ⟨p, by simp [h], (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2⟩
      · exact absurd h hpb3
      · exact absurd h hpb4
    obtain ⟨p, hp12, hb3p⟩ := hex_nb3
    have hpb_d : dB p = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp12
      rcases hp12 with rfl | rfl <;> assumption
    have hpa_d : dA p = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp12
      rcases hp12 with rfl | rfl
      · exact (Finset.mem_filter.mp hb1P).2
      · exact (Finset.mem_filter.mp hb2P).2
    have hnpb4 : ¬ G.Adj p b4 := fun h => by
      have h1 : b3 ∈ B.filter fun c => G.Adj p c := Finset.mem_filter.mpr ⟨hb3B, hb3p.symm⟩
      have h2 : b4 ∈ B.filter fun c => G.Adj p c := Finset.mem_filter.mpr ⟨hb4B, h⟩
      have := Finset.card_le_one.mp (show (B.filter fun c => G.Adj p c).card ≤ 1 by change dB p ≤ 1; omega) b3 h1 b4 h2; exact hb34 this
    have hdisj_p3 : Disjoint (A.filter fun a => G.Adj p a) (A.filter fun a => G.Adj b3 a) :=
      Finset.disjoint_filter.mpr fun a _ h1 h2 => hncl3 (clique3_of_triple hb3p.symm h1 h2)
    have hcard_p3 : ((A.filter fun a => G.Adj p a) ∪ (A.filter fun a => G.Adj b3 a)).card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj_p3]
      change dA p + dA b3 = 3
      rw [hpa_d, (Finset.mem_filter.mp hb3P).2]
    obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hb3P).2
    have ha0_m : a0 ∈ A.filter fun a => G.Adj b3 a := ha0 ▸ Finset.mem_singleton_self a0
    have ha0A := (Finset.mem_filter.mp ha0_m).1
    have hb3a0 := (Finset.mem_filter.mp ha0_m).2
    have hpa0 : ¬ G.Adj p a0 := fun h =>
      Finset.disjoint_left.mp hdisj_p3 (Finset.mem_filter.mpr ⟨ha0A, h⟩) ha0_m
    have hb4a0 : ¬ G.Adj b4 a0 := fun h => hncl3 (clique3_of_triple e34 hb3a0 h)
    have hxa0 := (Finset.mem_filter.mp ha0A).2
    have hpB : p ∈ B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp12
      rcases hp12 with rfl | rfl <;> assumption
    have hpb4_ne : p ≠ b4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp12
      rcases hp12 with rfl | rfl <;> assumption
    exact hCD x a0 p b4 hpb4_ne hxa0 (Finset.mem_filter.mp hpB).2.2 (Finset.mem_filter.mp hb4B).2.2
      (fun h => hpa0 (h.symm)) (fun h => hb4a0 (h.symm)) hnpb4
  · -- C4 case: ¬ b3 ~ b4, so b3 and b4 are both adjacent to b1 and b2.
    have hsub3 : B.filter (fun c => G.Adj b3 c) ⊆ {b1, b2} := fun c hc => by
      have hcB := (Finset.mem_filter.mp hc).1
      have h3c := (Finset.mem_filter.mp hc).2
      rw [hB_eq] at hcB; simp only [Finset.mem_insert, Finset.mem_singleton] at hcB
      rcases hcB with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd h3c (G.loopless.irrefl _)
      · exact absurd h3c e34
    have heq3 : B.filter (fun c => G.Adj b3 c) = {b1, b2} := Finset.eq_of_subset_of_card_le hsub3
      (by rw [Finset.card_insert_of_notMem (by simp [hb12]), Finset.card_singleton]; change 2 ≤ dB b3; omega)
    have hsub4 : B.filter (fun c => G.Adj b4 c) ⊆ {b1, b2} := fun c hc => by
      have hcB := (Finset.mem_filter.mp hc).1
      have h4c := (Finset.mem_filter.mp hc).2
      rw [hB_eq] at hcB; simp only [Finset.mem_insert, Finset.mem_singleton] at hcB
      rcases hcB with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd (h4c.symm) e34
      · exact absurd h4c (G.loopless.irrefl _)
    have heq4 : B.filter (fun c => G.Adj b4 c) = {b1, b2} := Finset.eq_of_subset_of_card_le hsub4
      (by rw [Finset.card_insert_of_notMem (by simp [hb12]), Finset.card_singleton]; change 2 ≤ dB b4; omega)
    have h31 : G.Adj b3 b1 := (Finset.mem_filter.mp (heq3.symm ▸ Finset.mem_insert_self b1 {b2})).2
    have h41 : G.Adj b4 b1 := (Finset.mem_filter.mp (heq4.symm ▸ Finset.mem_insert_self b1 {b2})).2
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hb1P).2; change dA b1 = 2 at this; change 0 < dA b1; omega :
      0 < (A.filter fun a => G.Adj b1 a).card)
    have ha1A := (Finset.mem_filter.mp ha1).1
    have hb1a1 := (Finset.mem_filter.mp ha1).2
    have hxa1 := (Finset.mem_filter.mp ha1A).2
    have ha1_n3 : ¬ G.Adj a1 b3 := fun h => hncl3 (clique3_of_triple hb1a1 h31.symm h)
    have ha1_n4 : ¬ G.Adj a1 b4 := fun h => hncl3 (clique3_of_triple hb1a1 h41.symm h)
    exact hCD x a1 b3 b4 hb34 hxa1 (Finset.mem_filter.mp hb3B).2.2 (Finset.mem_filter.mp hb4B).2.2
      ha1_n3 ha1_n4 e34

private def kbb (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

private lemma kbb_props (m a b : ℕ) (ha : 3 ≤ a) (hb : m + 1 = b) :
    DiamondFree (kbb m) ∧ CoDiamondFree (kbb m) ∧ ¬ HasClique (kbb m) a ∧ ¬ HasIndep (kbb m) b := by
  have hncl3 : ¬ HasClique (kbb m) 3 := by
    rintro ⟨f, hf⟩
    have h01 := hf 0 1 (by decide)
    have h02 := hf 0 2 (by decide)
    have h12 := hf 1 2 (by decide)
    cases e0 : f 0 <;> cases e1 : f 1 <;> cases e2 : f 2
    · simp only [e0, e1, kbb] at h01
    · simp only [e0, e1, kbb] at h01
    · simp only [e0, e2, kbb] at h02
    · simp only [e1, e2, kbb] at h12
    · simp only [e1, e2, kbb] at h12
    · simp only [e0, e2, kbb] at h02
    · simp only [e0, e1, kbb] at h01
    · simp only [e0, e1, kbb] at h01
  have hd : DiamondFree (kbb m) := fun x y z _ _ hxy hxz _ hyz _ _ =>
    hncl3 (clique3_of_triple hxy hxz hyz)
  have hcd : CoDiamondFree (kbb m) := by
    rintro (x | x) (y | y) (z | z) (w | w) _ hxy hxz _ hyz _ _ <;>
      simp only [kbb] at hxy hxz hyz <;>
      first | exact hxy.elim | exact hxz trivial | exact hyz trivial
  have hnin : ¬ HasIndep (kbb m) b := by
    rintro ⟨f, hf⟩
    have hsame : ∀ i j : Fin b, (f i).isLeft = (f j).isLeft := by
      intro i j; by_cases hij : i = j
      · rw [hij]
      · have hne := hf i j hij
        cases e1 : f i <;> cases e2 : f j <;>
          simp only [e1, e2, kbb, Sum.isLeft_inl, Sum.isLeft_inr] at hne ⊢
        · exact absurd trivial hne
        · exact absurd trivial hne
    have hcard_le : ∀ (isL : Bool), (∀ i : Fin b, (f i).isLeft = isL) → b ≤ m := by
      intro isL hall
      cases isL
      · let g : Fin b → Fin m := fun i => match f i with | Sum.inr y => y | Sum.inl y => y
        have hginj : Function.Injective g := fun i j hij => f.injective (by
          have hi := hall i; have hj := hall j
          cases e1 : f i <;> cases e2 : f j
          · simp [e1] at hi
          · simp [e1] at hi
          · simp [e2] at hj
          · simp only [g, e1, e2] at hij; rw [hij])
        simpa using Fintype.card_le_of_injective g hginj
      · let g : Fin b → Fin m := fun i => match f i with | Sum.inl x => x | Sum.inr x => x
        have hginj : Function.Injective g := fun i j hij => f.injective (by
          have hi := hall i; have hj := hall j
          cases e1 : f i <;> cases e2 : f j
          · simp only [g, e1, e2] at hij; rw [hij]
          · simp [e2] at hj
          · simp [e1] at hi
          · simp [e1] at hi)
        simpa using Fintype.card_le_of_injective g hginj
    have hpos : 0 < b := by omega
    have := hcard_le (f ⟨0, hpos⟩).isLeft (fun i => hsame i ⟨0, hpos⟩)
    omega
  exact ⟨hd, hcd, fun h => hncl3 (hasClique_mono ha h), hnin⟩

private lemma thm_diamond (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    IsClassRamsey (fun G => DiamondFree G ∧ CoDiamondFree G) a b
      (if a = 3 ∧ b = 3 then 6
       else if 4 ≤ a ∧ a ≤ 5 ∧ 4 ≤ b ∧ b ≤ 5 then 10
       else max (2 * a - 1) (2 * b - 1)) := by
  by_cases h33 : a = 3 ∧ b = 3
  · rcases h33 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    exact ⟨fun V _ G _ hc => ramsey_3_3 G hc,
      ⟨Fin 5, inferInstance, cycle5, ⟨cycle5_props.1, cycle5_props.2.1⟩, by decide,
       cycle5_props.2.2.2.2.1, cycle5_props.2.2.2.2.2⟩⟩
  simp only [h33, ↓reduceIte]
  by_cases h45 : 4 ≤ a ∧ a ≤ 5 ∧ 4 ≤ b ∧ b ≤ 5
  · simp only [h45, and_self, ↓reduceIte]
    constructor
    · intro V _ G ⟨hD, hCD⟩ hc
      by_contra hnot; push Not at hnot
      have hn4a : ¬ HasClique G 4 := fun h => by
        by_cases hcl4 : HasClique G a
        · exact hnot.1 hcl4
        · obtain ⟨f, hf⟩ := h
          have hbip : Gᶜ.IsBipartite := lem_k4_d Gᶜ ((diamondFree_compl_iff G).mpr hCD)
            ((coDiamondFree_compl_iff G).mpr hD) f (fun i j => by
              by_cases hij : i = j
              · subst hij; exact Gᶜ.loopless.irrefl _
              · exact fun hc' => hc'.2 (hf i j hij))
          have hind_c : HasIndep Gᶜ a := indep_of_cd_bipartite Gᶜ ((coDiamondFree_compl_iff G).mpr hD)
            hbip (by omega)
          exact hnot.1 ((hasIndep_compl_iff G a).mp hind_c)
      have hn4b : ¬ HasIndep G 4 := fun ⟨f, hf⟩ => by
        have hbip := lem_k4_d G hD hCD f (fun i j => by
          by_cases hij : i = j
          · subst hij; exact G.loopless.irrefl _
          · exact hf i j hij)
        exact hnot.2 (indep_of_cd_bipartite G hCD hbip (by omega))
      have := lem_finite_d_upper V G hD hCD hn4a hn4b
      omega
    · refine ⟨Fin 3 × Fin 3, inferInstance, rook3, ⟨rook3_props.1, rook3_props.2.1⟩,
        by simp, fun h => rook3_props.2.2.2.2.1 (hasClique_mono h45.1 h),
        fun h => rook3_props.2.2.2.2.2.1 (hasIndep_mono h45.2.2.1 h)⟩
  · simp only [h45, ↓reduceIte]
    constructor
    · intro V _ G ⟨hD, hCD⟩ hc
      by_cases hcl4 : HasClique G 4
      · obtain ⟨f, hf⟩ := hcl4
        have hbip : Gᶜ.IsBipartite := lem_k4_d Gᶜ ((diamondFree_compl_iff G).mpr hCD)
          ((coDiamondFree_compl_iff G).mpr hD) f (fun i j => by
            by_cases hij : i = j
            · subst hij; exact Gᶜ.loopless.irrefl _
            · exact fun hc' => hc'.2 (hf i j hij))
        exact Or.inl ((hasIndep_compl_iff G a).mp
          (indep_of_cd_bipartite Gᶜ ((coDiamondFree_compl_iff G).mpr hD) hbip (by omega)))
      · by_cases hin4 : HasIndep G 4
        · obtain ⟨f, hf⟩ := hin4
          have hbip := lem_k4_d G hD hCD f (fun i j => by
            by_cases hij : i = j
            · subst hij; exact G.loopless.irrefl _
            · exact hf i j hij)
          exact Or.inr (indep_of_cd_bipartite G hCD hbip (by omega))
        · by_cases hbig : 6 ≤ a ∨ 6 ≤ b
          · have := lem_finite_d_upper V G hD hCD hcl4 hin4; omega
          · by_cases ha3 : a = 3
            · subst ha3
              by_contra hnot; push Not at hnot
              have := no_K3_free_Z_ge_7 G hD hCD hnot.1 hin4; omega
            · have hb3 : b = 3 := by omega
              subst hb3
              by_contra hnot; push Not at hnot
              have := no_K3_free_Z_ge_7 Gᶜ ((diamondFree_compl_iff G).mpr hCD)
                ((coDiamondFree_compl_iff G).mpr hD) ((hasClique_compl_iff G 3).not.mpr hnot.2)
                ((hasIndep_compl_iff G 4).not.mpr hcl4)
              omega
    · by_cases hab : a ≤ b
      · have hk := kbb_props (b - 1) a b ha (by omega)
        refine ⟨Fin (b - 1) ⊕ Fin (b - 1), inferInstance, kbb (b - 1), ⟨hk.1, hk.2.1⟩, ?_, hk.2.2.1, hk.2.2.2⟩
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      · have hk := kbb_props (a - 1) b a hb (by omega)
        refine ⟨Fin (a - 1) ⊕ Fin (a - 1), inferInstance, (kbb (a - 1))ᶜ,
          ⟨(diamondFree_compl_iff _).mpr hk.2.1, (coDiamondFree_compl_iff _).mpr hk.1⟩, ?_,
          (hasClique_compl_iff _ a).not.mpr hk.2.2.2, (hasIndep_compl_iff _ b).not.mpr hk.2.2.1⟩
        simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-! ### Part 5: Lemma 2 (`lem:k4`) -/

private lemma lem_k4 {V : Type u} (G : SimpleGraph V) (hCl : ClawFree G) (hCCl : CoClawFree G)
    (hI : HasIndep G 4) : ¬ HasClique G 3 := by
  rintro ⟨t, ht⟩
  obtain ⟨f, hf⟩ := hI
  let x := t 0; let y := t 1; let z := t 2
  have hxy : G.Adj x y := ht 0 1 (by decide)
  have hxz : G.Adj x z := ht 0 2 (by decide)
  have hyz : G.Adj y z := ht 1 2 (by decide)
  have hco : ∀ u v w p : V, v ≠ w → v ≠ p → w ≠ p →
      ¬ G.Adj u v → ¬ G.Adj u w → ¬ G.Adj u p →
      G.Adj v w → G.Adj v p → G.Adj w p → False := by
    intro u v w p h1 h2 h3 e1 e2 e3 g1 g2 g3
    have huv : u ≠ v := fun h => by subst h; exact e2 g1
    have huw : u ≠ w := fun h => by subst h; exact e1 g1.symm
    have hup : u ≠ p := fun h => by subst h; exact e1 g2.symm
    rcases hCCl u v w p h1 h2 h3 ⟨huv, e1⟩ ⟨huw, e2⟩ ⟨hup, e3⟩ with h | h | h
    · exact h.2 g1
    · exact h.2 g2
    · exact h.2 g3
  have hno_two : ∀ (a1 a2 a3 a4 p q : V),
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      ¬ G.Adj a1 a2 → ¬ G.Adj a1 a3 → ¬ G.Adj a1 a4 →
      ¬ G.Adj a2 a3 → ¬ G.Adj a2 a4 → ¬ G.Adj a3 a4 →
      p ≠ a1 → p ≠ a2 → p ≠ a3 → p ≠ a4 →
      q ≠ a1 → q ≠ a2 → q ≠ a3 → q ≠ a4 →
      G.Adj p q → G.Adj p a1 → G.Adj p a2 → False := by
    intro a1 a2 a3 a4 p q n12 n13 n14 n23 n24 n34 e12 e13 e14 e23 e24 e34
      _ _ _ _ hq1_ne hq2_ne _ _ hpq hp1 hp2
    have hpa3 : ¬ G.Adj p a3 := fun h => by
      rcases hCl p a1 a2 a3 n12 n13 n23 hp1 hp2 h with h' | h' | h' <;> contradiction
    have hpa4 : ¬ G.Adj p a4 := fun h => by
      rcases hCl p a1 a2 a4 n12 n14 n24 hp1 hp2 h with h' | h' | h' <;> contradiction
    have hq12 : G.Adj q a1 ∨ G.Adj q a2 := by
      rcases hCl p a1 a2 q n12 hq1_ne.symm hq2_ne.symm hp1 hp2 hpq with h | h | h
      · exact absurd h e12
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    rcases hq12 with hq1 | hq2
    · have hqa3 : G.Adj q a3 := by
        by_contra hn
        exact hco a3 p q a1 hpq.ne hp1.ne hq1.ne
          (fun h => hpa3 h.symm) (fun h => hn h.symm) (fun h => e13 h.symm) hpq hp1 hq1
      have hqa4 : G.Adj q a4 := by
        by_contra hn
        exact hco a4 p q a1 hpq.ne hp1.ne hq1.ne
          (fun h => hpa4 h.symm) (fun h => hn h.symm) (fun h => e14 h.symm) hpq hp1 hq1
      rcases hCl q a1 a3 a4 n13 n14 n34 hq1 hqa3 hqa4 with h | h | h
      · exact e13 h
      · exact e14 h
      · exact e34 h
    · have hqa3 : G.Adj q a3 := by
        by_contra hn
        exact hco a3 p q a2 hpq.ne hp2.ne hq2.ne
          (fun h => hpa3 h.symm) (fun h => hn h.symm) (fun h => e23 h.symm) hpq hp2 hq2
      have hqa4 : G.Adj q a4 := by
        by_contra hn
        exact hco a4 p q a2 hpq.ne hp2.ne hq2.ne
          (fun h => hpa4 h.symm) (fun h => hn h.symm) (fun h => e24 h.symm) hpq hp2 hq2
      rcases hCl q a2 a3 a4 n23 n24 n34 hq2 hqa3 hqa4 with h | h | h
      · exact e23 h
      · exact e24 h
      · exact e34 h
  have hfin_ne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h => f.injective.ne h
  have hfin_e : ∀ i j : Fin 4, i ≠ j → ¬ G.Adj (f i) (f j) := fun i j h => hf i j h
  have hdisj_case : (∀ i : Fin 4, f i ≠ x ∧ f i ≠ y ∧ f i ≠ z) → False := by
    intro hdj
    have hhit : ∀ i : Fin 4, G.Adj x (f i) ∨ G.Adj y (f i) ∨ G.Adj z (f i) := by
      intro i; by_contra hno; push Not at hno
      exact hco (f i) x y z hxy.ne hxz.ne hyz.ne
        (fun h => hno.1 h.symm) (fun h => hno.2.1 h.symm) (fun h => hno.2.2 h.symm) hxy hxz hyz
    have hphp : ∃ (p q : V), G.Adj p q ∧ (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧
        ∃ i j : Fin 4, i ≠ j ∧ G.Adj p (f i) ∧ G.Adj p (f j) := by
      by_cases hx2 : ∃ i j : Fin 4, i ≠ j ∧ G.Adj x (f i) ∧ G.Adj x (f j)
      · obtain ⟨i, j, hij, hi, hj⟩ := hx2; exact ⟨x, y, hxy, Or.inl rfl, Or.inr (Or.inl rfl), i, j, hij, hi, hj⟩
      · by_cases hy2 : ∃ i j : Fin 4, i ≠ j ∧ G.Adj y (f i) ∧ G.Adj y (f j)
        · obtain ⟨i, j, hij, hi, hj⟩ := hy2; exact ⟨y, x, hxy.symm, Or.inr (Or.inl rfl), Or.inl rfl, i, j, hij, hi, hj⟩
        · by_cases hz2 : ∃ i j : Fin 4, i ≠ j ∧ G.Adj z (f i) ∧ G.Adj z (f j)
          · obtain ⟨i, j, hij, hi, hj⟩ := hz2; exact ⟨z, x, hxz.symm, Or.inr (Or.inr rfl), Or.inl rfl, i, j, hij, hi, hj⟩
          · push Not at hx2 hy2 hz2
            classical
            let Sx := Finset.univ.filter fun i : Fin 4 => G.Adj x (f i)
            let Sy := Finset.univ.filter fun i : Fin 4 => G.Adj y (f i)
            let Sz := Finset.univ.filter fun i : Fin 4 => G.Adj z (f i)
            have hcx : Sx.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
              by_contra hij; exact hx2 i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            have hcy : Sy.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
              by_contra hij; exact hy2 i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            have hcz : Sz.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
              by_contra hij; exact hz2 i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            have hu : Sx ∪ Sy ∪ Sz = Finset.univ := by
              ext i; simp only [Sx, Sy, Sz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rcases hhit i with h | h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            have hc := congrArg Finset.card hu
            have hle : (Sx ∪ Sy ∪ Sz).card ≤ Sx.card + Sy.card + Sz.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            omega
    obtain ⟨p, q, hpq, hp_in, hq_in, i, j, hij, hpi, hpj⟩ := hphp
    classical
    let rem : Finset (Fin 4) := (Finset.univ.erase i).erase j
    have hrem : rem.card = 2 := by
      have h1 : (Finset.univ.erase i).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩), h1]
    obtain ⟨k, l, hkl, hrem_eq⟩ := Finset.card_eq_two.mp hrem
    have hk_r : k ∈ rem := hrem_eq ▸ Finset.mem_insert_self k {l}
    have hl_r : l ∈ rem := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk_r).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_r).2).1
    have hlj : l ≠ j := (Finset.mem_erase.mp hl_r).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl_r).2).1
    have hne_p : ∀ m : Fin 4, p ≠ f m := fun m => by
      rcases hp_in with rfl | rfl | rfl
      · exact (hdj m).1.symm
      · exact (hdj m).2.1.symm
      · exact (hdj m).2.2.symm
    have hne_q : ∀ m : Fin 4, q ≠ f m := fun m => by
      rcases hq_in with rfl | rfl | rfl
      · exact (hdj m).1.symm
      · exact (hdj m).2.1.symm
      · exact (hdj m).2.2.symm
    exact hno_two (f i) (f j) (f k) (f l) p q
      (hfin_ne i j hij) (hfin_ne i k hki.symm) (hfin_ne i l hli.symm)
      (hfin_ne j k hkj.symm) (hfin_ne j l hlj.symm) (hfin_ne k l hkl)
      (hfin_e i j hij) (hfin_e i k hki.symm) (hfin_e i l hli.symm)
      (hfin_e j k hkj.symm) (hfin_e j l hlj.symm) (hfin_e k l hkl)
      (hne_p i) (hne_p j) (hne_p k) (hne_p l)
      (hne_q i) (hne_q j) (hne_q k) (hne_q l) hpq hpi hpj
  have hshare_case : ∀ (s : Fin 4) (p q r : V),
      G.Adj p q → G.Adj p r → G.Adj q r → f s = r → False := by
    intro s p q r hpq hpr hqr hfs
    classical
    let rem : Finset (Fin 4) := Finset.univ.erase s
    have hrem : rem.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (by omega : 2 < rem.card)
    have his : i ≠ s := (Finset.mem_erase.mp hi).1
    have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
    have hks : k ≠ s := (Finset.mem_erase.mp hk).1
    have hhit : ∀ m : Fin 4, m ≠ s → G.Adj p (f m) ∨ G.Adj q (f m) := by
      intro m hms; by_contra hno; push Not at hno
      exact hco (f m) p q r hpq.ne hpr.ne hqr.ne
        (fun h => hno.1 h.symm) (fun h => hno.2 h.symm) (hfs ▸ hfin_e m s hms) hpq hpr hqr
    have hp_no2 : ∀ a b : Fin 4, a ≠ b → a ≠ s → b ≠ s → G.Adj p (f a) → G.Adj p (f b) → False := by
      intro a b hab has hbs hpa hpb
      rcases hCl p (f a) (f b) r (hfin_ne a b hab) (hfs ▸ hfin_ne a s has) (hfs ▸ hfin_ne b s hbs)
        hpa hpb hpr with h | h | h
      · exact hfin_e a b hab h
      · exact hfin_e a s has (hfs.symm ▸ h)
      · exact hfin_e b s hbs (hfs.symm ▸ h)
    have hq_no2 : ∀ a b : Fin 4, a ≠ b → a ≠ s → b ≠ s → G.Adj q (f a) → G.Adj q (f b) → False := by
      intro a b hab has hbs hqa hqb
      rcases hCl q (f a) (f b) r (hfin_ne a b hab) (hfs ▸ hfin_ne a s has) (hfs ▸ hfin_ne b s hbs)
        hqa hqb hqr with h | h | h
      · exact hfin_e a b hab h
      · exact hfin_e a s has (hfs.symm ▸ h)
      · exact hfin_e b s hbs (hfs.symm ▸ h)
    rcases hhit i his with hpi | hqi <;>
    rcases hhit j hjs with hpj | hqj <;>
    rcases hhit k hks with hpk | hqk
    · exact hp_no2 i j hij his hjs hpi hpj
    · exact hp_no2 i j hij his hjs hpi hpj
    · exact hp_no2 i k hik his hks hpi hpk
    · exact hq_no2 j k hjk hjs hks hqj hqk
    · exact hp_no2 j k hjk hjs hks hpj hpk
    · exact hq_no2 i k hik his hks hqi hqk
    · exact hq_no2 i j hij his hjs hqi hqj
    · exact hq_no2 i j hij his hjs hqi hqj
  by_cases hs : ∃ s : Fin 4, f s = x ∨ f s = y ∨ f s = z
  · obtain ⟨s, h⟩ := hs
    rcases h with h | h | h
    · exact hshare_case s y z x hyz hxy.symm hxz.symm h
    · exact hshare_case s x z y hxz hxy hyz.symm h
    · exact hshare_case s x y z hxy hxz hyz h
  · push Not at hs
    exact hdisj_case hs

/-! ### Part 6: Lemma 3 (`lem:finite`) -/

private lemma lem_finite_upper (V : Type*) [Fintype V] (G : SimpleGraph V)
    (hCl : ClawFree G) (hCCl : CoClawFree G)
    (hncl4 : ¬ HasClique G 4) (hnin4 : ¬ HasIndep G 4) :
    Fintype.card V ≤ 9 := by
  classical
  by_cases hemp : IsEmpty V
  · simp [Fintype.card_eq_zero]
  obtain ⟨x⟩ := not_isEmpty_iff.mp hemp
  have hnb_le5 : ∀ (H : SimpleGraph V), ClawFree H → ¬ HasClique H 4 → ¬ HasIndep H 4 →
      (Finset.univ.filter fun v : V => H.Adj x v).card ≤ 5 := by
    intro H hHCl hHncl _
    let N := Finset.univ.filter fun v : V => H.Adj x v
    by_contra hgt
    have h6 : 6 ≤ Fintype.card N := by rw [Fintype.card_coe]; change ¬ N.card ≤ 5 at hgt; omega
    rcases ramsey_3_3 (H.induce (N : Set V)) h6 with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact hHncl (clique4_of_quad
        (Finset.mem_filter.mp (f 0).2).2 (Finset.mem_filter.mp (f 1).2).2 (Finset.mem_filter.mp (f 2).2).2
        (hf 0 1 (by decide)) (hf 0 2 (by decide)) (hf 1 2 (by decide)))
    · have n01 : (f 0).1 ≠ (f 1).1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (f.injective (Subtype.ext h))
      have n02 : (f 0).1 ≠ (f 2).1 := fun h => (by decide : (0 : Fin 3) ≠ 2) (f.injective (Subtype.ext h))
      have n12 : (f 1).1 ≠ (f 2).1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (f.injective (Subtype.ext h))
      rcases hHCl x (f 0).1 (f 1).1 (f 2).1 n01 n02 n12
        (Finset.mem_filter.mp (f 0).2).2 (Finset.mem_filter.mp (f 1).2).2 (Finset.mem_filter.mp (f 2).2).2 with h | h | h
      · exact hf 0 1 (by decide) h
      · exact hf 0 2 (by decide) h
      · exact hf 1 2 (by decide) h
  have h5_implies : ∀ (H : SimpleGraph V), ClawFree H → CoClawFree H →
      ¬ HasClique H 4 → ¬ HasIndep H 4 →
      (Finset.univ.filter fun v : V => H.Adj x v).card = 5 →
      Fintype.card V ≤ 9 := by
    intro H hHCl hHCCl hHncl _ hN5
    let A := Finset.univ.filter fun v : V => H.Adj x v
    let B := Finset.univ.filter fun v : V => v ≠ x ∧ ¬ H.Adj x v
    have hpart : A.card + B.card + 1 = Fintype.card V := by
      have hd : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
      have hxA : x ∉ A := by simp [A]
      have hxB : x ∉ B := by simp [B]
      have hu : insert x (A ∪ B) = Finset.univ := by
        ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, A, B]
        by_cases hv : v = x
        · exact Or.inl hv
        · by_cases ha : H.Adj x v
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr ⟨hv, ha⟩)
      have hc := congrArg Finset.card hu
      rw [Finset.card_insert_of_notMem (by simp [hxA, hxB]), Finset.card_union_of_disjoint hd,
        Finset.card_univ] at hc
      omega
    have hA_no_in3 : ¬ ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ¬ H.Adj u v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w := by
      rintro ⟨u, hu, v, hv, w, hw, huv, huw, hvw, e1, e2, e3⟩
      rcases hHCl x u v w huv huw hvw (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        (Finset.mem_filter.mp hw).2 with h | h | h <;> contradiction
    have hdeg_a : ∀ a ∈ A, (B.filter fun b => H.Adj a b).card ≤ 2 := by
      intro a ha
      have hxa := (Finset.mem_filter.mp ha).2
      have hcl : ∀ u ∈ B.filter (fun b => H.Adj a b),
          ∀ v ∈ B.filter (fun b => H.Adj a b), u ≠ v → H.Adj u v := by
        intro u hu v hv huv
        have huB := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hvB := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        rcases hHCl a x u v huB.1.symm hvB.1.symm huv hxa.symm
          (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 with h | h | h
        · exact absurd h huB.2
        · exact absurd h hvB.2
        · exact h
      by_contra hgt
      obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < (B.filter fun b => H.Adj a b).card)
      exact hHncl (clique4_of_quad (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        (Finset.mem_filter.mp hw).2 (hcl u hu v hv huv) (hcl u hu w hw huw) (hcl v hv w hw hvw))
    have hdeg_b : ∀ b ∈ B, 3 ≤ (A.filter fun a => H.Adj a b).card := by
      intro b hb
      have hbB := (Finset.mem_filter.mp hb).2
      have hind_miss : ∀ u ∈ A.filter (fun a => ¬ H.Adj a b),
          ∀ v ∈ A.filter (fun a => ¬ H.Adj a b), u ≠ v → ¬ H.Adj u v := by
        intro u hu v hv huv huv_e
        have hxu := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hxv := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hbu : ¬ H.Adj b u := fun h => (Finset.mem_filter.mp hu).2 h.symm
        have hbv : ¬ H.Adj b v := fun h => (Finset.mem_filter.mp hv).2 h.symm
        have hbx : ¬ H.Adj b x := fun h => hbB.2 h.symm
        rcases hHCCl b x u v hxu.ne hxv.ne huv ⟨hbB.1, hbx⟩
          ⟨fun h => hbB.2 (h ▸ hxu), hbu⟩
          ⟨fun h => hbB.2 (h ▸ hxv), hbv⟩ with h | h | h
        · exact h.2 hxu
        · exact h.2 hxv
        · exact h.2 huv_e
      have hmiss_le : (A.filter fun a => ¬ H.Adj a b).card ≤ 2 := by
        by_contra hgt
        obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < (A.filter fun a => ¬ H.Adj a b).card)
        exact hA_no_in3 ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1,
          w, (Finset.mem_filter.mp hw).1, huv, huw, hvw,
          hind_miss u hu v hv huv, hind_miss u hu w hw huw, hind_miss v hv w hw hvw⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun a => H.Adj a b)
      change (A.filter fun a => H.Adj a b).card + (A.filter fun a => ¬ H.Adj a b).card = A.card at hsplit
      change A.card = 5 at hN5
      omega
    have hdbl : 3 * B.card ≤ 2 * A.card := by
      have h1 : 3 * B.card ≤ ∑ b ∈ B, (A.filter fun a => H.Adj a b).card := by
        calc 3 * B.card = ∑ _ ∈ B, 3 := by simp [mul_comm]
          _ ≤ ∑ b ∈ B, (A.filter fun a => H.Adj a b).card := Finset.sum_le_sum hdeg_b
      have h2 : ∑ b ∈ B, (A.filter fun a => H.Adj a b).card =
          ∑ a ∈ A, (B.filter fun b => H.Adj a b).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      have h3 : ∑ a ∈ A, (B.filter fun b => H.Adj a b).card ≤ 2 * A.card := by
        calc ∑ a ∈ A, (B.filter fun b => H.Adj a b).card ≤ ∑ _ ∈ A, 2 := Finset.sum_le_sum hdeg_a
          _ = 2 * A.card := by simp [mul_comm]
      omega
    change A.card = 5 at hN5
    omega
  let A := Finset.univ.filter fun v : V => G.Adj x v
  let B := Finset.univ.filter fun v : V => Gᶜ.Adj x v
  have hAle : A.card ≤ 5 := hnb_le5 G hCl hncl4 hnin4
  have hCCl_c : ClawFree Gᶜ := hCCl
  have hCl_c : CoClawFree Gᶜ := by change ClawFree (Gᶜ)ᶜ; rw [compl_compl]; exact hCl
  have hBle : B.card ≤ 5 := by
    convert hnb_le5 Gᶜ hCCl_c ((hasClique_compl_iff G 4).not.mpr hnin4) ((hasIndep_compl_iff G 4).not.mpr hncl4)
  by_cases hA5 : A.card = 5
  · exact h5_implies G hCl hCCl hncl4 hnin4 hA5
  · by_cases hB5 : B.card = 5
    · exact h5_implies Gᶜ hCCl_c hCl_c
        ((hasClique_compl_iff G 4).not.mpr hnin4) ((hasIndep_compl_iff G 4).not.mpr hncl4) (by convert hB5)
    · have hpart : A.card + B.card + 1 = Fintype.card V := by
        have hd : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
        have hxA : x ∉ A := by simp [A]
        have hxB : x ∉ B := by simp [B]
        have hu : insert x (A ∪ B) = Finset.univ := by
          ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true, A, B, SimpleGraph.compl_adj]
          by_cases hv : v = x
          · exact Or.inl hv
          · by_cases ha : G.Adj x v
            · exact Or.inr (Or.inl ha)
            · exact Or.inr (Or.inr ⟨Ne.symm hv, ha⟩)
        have hc := congrArg Finset.card hu
        rw [Finset.card_insert_of_notMem (by simp [hxA, hxB]), Finset.card_union_of_disjoint hd,
          Finset.card_univ] at hc
        omega
      omega

private lemma lem_finite :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ClawFree G → CoClawFree G → ¬ HasClique G 4 → ¬ HasIndep G 4 →
      Fintype.card V ≤ 9) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      ClawFree G ∧ CoClawFree G ∧ ¬ HasClique G 4 ∧ ¬ HasIndep G 4 ∧
      Fintype.card V = 9) :=
  ⟨fun V _ G => lem_finite_upper V G,
   ⟨Fin 3 × Fin 3, inferInstance, rook3, rook3_props.2.2.1, rook3_props.2.2.2.1,
    rook3_props.2.2.2.2.1, rook3_props.2.2.2.2.2.1, rook3_props.2.2.2.2.2.2⟩⟩

/-! ### Part 7: Theorem 5 (`thm:2k2`) -/

private lemma split_of_2k2_c4_c5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h2k2 : TwoK2Free G) (hc4 : C4Free G)
    (hc5 : ¬ ∃ c : Fin 5 → V, Function.Injective c ∧
      ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)) :
    ∃ K : Finset V,
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∧
      (∀ x ∉ K, ∀ y ∉ K, x ≠ y → ¬ G.Adj x y) := by
  classical
  let IsCl (K : Finset V) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y
  let maxCard : ℕ := ((Finset.univ.powerset.filter IsCl).image Finset.card).max' (by
    refine Finset.Nonempty.image ?_ _
    exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩)
  let maxCls : Finset (Finset V) :=
    Finset.univ.powerset.filter fun K => IsCl K ∧ K.card = maxCard
  have hmax_ne : maxCls.Nonempty := by
    have hne_im : ((Finset.univ.powerset.filter IsCl).image Finset.card).Nonempty :=
      Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.empty_mem_powerset _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩ _
    have hm := Finset.max'_mem ((Finset.univ.powerset.filter IsCl).image Finset.card) hne_im
    obtain ⟨K, hK, hKc⟩ := Finset.mem_image.mp hm
    exact ⟨K, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hK).1, (Finset.mem_filter.mp hK).2, hKc⟩⟩
  have hmax_le : ∀ K : Finset V, IsCl K → K.card ≤ maxCard := fun K hK =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hK⟩, rfl⟩)
  let badEdges (K : Finset V) : ℕ :=
    ((Finset.univ \ K) ×ˢ (Finset.univ \ K)).filter (fun p => G.Adj p.1 p.2) |>.card
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image maxCls badEdges hmax_ne
  have hKcl : IsCl K := (Finset.mem_filter.mp hKmem).2.1
  have hKcard : K.card = maxCard := (Finset.mem_filter.mp hKmem).2.2
  refine ⟨K, hKcl, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hxK, y, hyK, hxy_ne, hxy⟩ := hnot
  let K1 := K.filter fun k => ¬ G.Adj x k
  let K2 := K.filter fun k => ¬ G.Adj y k
  have hK1_ne : K1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k ∈ K, G.Adj x k := fun k hk => by
      by_contra hn; exact Finset.notMem_empty k (hemp ▸ Finset.mem_filter.mpr ⟨hk, hn⟩)
    have hcl' : IsCl (insert x K) := fun a ha b hb hab => by
      rcases Finset.mem_insert.mp ha with rfl | haK <;>
      rcases Finset.mem_insert.mp hb with rfl | hbK
      · exact absurd rfl hab
      · exact hall b hbK
      · exact (hall a haK).symm
      · exact hKcl a haK b hbK hab
    have := hmax_le (insert x K) hcl'
    rw [Finset.card_insert_of_notMem hxK, hKcard] at this
    omega
  have hK2_ne : K2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k ∈ K, G.Adj y k := fun k hk => by
      by_contra hn; exact Finset.notMem_empty k (hemp ▸ Finset.mem_filter.mpr ⟨hk, hn⟩)
    have hcl' : IsCl (insert y K) := fun a ha b hb hab => by
      rcases Finset.mem_insert.mp ha with rfl | haK <;>
      rcases Finset.mem_insert.mp hb with rfl | hbK
      · exact absurd rfl hab
      · exact hall b hbK
      · exact (hall a haK).symm
      · exact hKcl a haK b hbK hab
    have := hmax_le (insert y K) hcl'
    rw [Finset.card_insert_of_notMem hyK, hKcard] at this
    omega
  have hno_inter2 : (K1 ∩ K2).card ≤ 1 := Finset.card_le_one.mpr fun k1 h1 k2 h2 => by
    by_contra h12
    have hk1 := Finset.mem_inter.mp h1
    have hk2 := Finset.mem_inter.mp h2
    have hk1K := (Finset.mem_filter.mp hk1.1).1
    have hk2K := (Finset.mem_filter.mp hk2.1).1
    rcases h2k2 x y k1 k2 (fun h => hxK (h ▸ hk1K)) (fun h => hxK (h ▸ hk2K))
      (fun h => hyK (h ▸ hk1K)) (fun h => hyK (h ▸ hk2K)) hxy (hKcl k1 hk1K k2 hk2K h12) with
      h | h | h | h
    · exact (Finset.mem_filter.mp hk1.1).2 h
    · exact (Finset.mem_filter.mp hk2.1).2 h
    · exact (Finset.mem_filter.mp hk1.2).2 h
    · exact (Finset.mem_filter.mp hk2.2).2 h
  have hcomp_sub : K1 ⊆ K2 ∨ K2 ⊆ K1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨k1, hk1_1, hk1_n2⟩ := Finset.not_subset.mp hnot.1
    obtain ⟨k2, hk2_2, hk2_n1⟩ := Finset.not_subset.mp hnot.2
    have hk1K := (Finset.mem_filter.mp hk1_1).1
    have hk2K := (Finset.mem_filter.mp hk2_2).1
    have hk1_y : G.Adj y k1 := by by_contra hn; exact hk1_n2 (Finset.mem_filter.mpr ⟨hk1K, hn⟩)
    have hk2_x : G.Adj x k2 := by by_contra hn; exact hk2_n1 (Finset.mem_filter.mpr ⟨hk2K, hn⟩)
    have h12 : k1 ≠ k2 := fun h => (Finset.mem_filter.mp hk1_1).2 (h ▸ hk2_x)
    rcases hc4 x y k1 k2 (fun h => hxK (h ▸ hk1K)) (fun h => hyK (h ▸ hk2K))
      hxy hk1_y (hKcl k1 hk1K k2 hk2K h12) hk2_x.symm with h | h
    · exact (Finset.mem_filter.mp hk1_1).2 h
    · exact (Finset.mem_filter.mp hk2_2).2 h
  have hswap_contra : ∀ (u v : V), u ∉ K → v ∉ K → u ≠ v → G.Adj u v →
      (K.filter fun k => ¬ G.Adj u k) ⊆ (K.filter fun k => ¬ G.Adj v k) →
      (K.filter fun k => ¬ G.Adj u k).Nonempty →
      ((K.filter fun k => ¬ G.Adj u k) ∩ (K.filter fun k => ¬ G.Adj v k)).card ≤ 1 → False := by
    intro u v huK hvK huv_ne huv hsub hU_ne hinter1
    let KU := K.filter fun k => ¬ G.Adj u k
    let KV := K.filter fun k => ¬ G.Adj v k
    have hKU_card : KU.card = 1 := by
      have hpos : 1 ≤ KU.card := Finset.card_pos.mpr hU_ne
      have heq : KU ∩ KV = KU := Finset.inter_eq_left.mpr hsub
      rw [heq] at hinter1; omega
    obtain ⟨k1, hk1_eq⟩ := Finset.card_eq_one.mp hKU_card
    have hk1_U : k1 ∈ KU := hk1_eq ▸ Finset.mem_singleton_self k1
    have hk1K : k1 ∈ K := (Finset.mem_filter.mp hk1_U).1
    have hu_nk1 : ¬ G.Adj u k1 := (Finset.mem_filter.mp hk1_U).2
    have hv_nk1 : ¬ G.Adj v k1 := (Finset.mem_filter.mp (hsub hk1_U)).2
    have hu_all : ∀ k ∈ K, k ≠ k1 → G.Adj u k := fun k hk hne => by
      by_contra hn
      have : k ∈ KU := Finset.mem_filter.mpr ⟨hk, hn⟩
      rw [hk1_eq, Finset.mem_singleton] at this; exact hne this
    have hKV_gt : ∃ k2 ∈ KV, k2 ≠ k1 := by
      by_contra hno; push Not at hno
      have hv_all : ∀ k ∈ K, k ≠ k1 → G.Adj v k := fun k hk hne => by
        by_contra hn; exact hne (hno k (Finset.mem_filter.mpr ⟨hk, hn⟩))
      let Kbig := insert u (insert v (K.erase k1))
      have hcl_big : IsCl Kbig := fun a ha b hb hab => by
        simp only [Kbig, Finset.mem_insert, Finset.mem_erase] at ha hb
        rcases ha with rfl | rfl | ⟨ha1, haK⟩ <;>
        rcases hb with rfl | rfl | ⟨hb1, hbK⟩
        · exact absurd rfl hab
        · exact huv
        · exact hu_all b hbK hb1
        · exact huv.symm
        · exact absurd rfl hab
        · exact hv_all b hbK hb1
        · exact (hu_all a haK ha1).symm
        · exact (hv_all a haK ha1).symm
        · exact hKcl a haK b hbK hab
      have hc := hmax_le Kbig hcl_big
      have hmem1 : v ∉ K.erase k1 := fun h => hvK (Finset.mem_erase.mp h).2
      have hmem2 : u ∉ insert v (K.erase k1) := by
        intro h; rcases Finset.mem_insert.mp h with h | h
        · exact huv_ne h
        · exact huK (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hmem2, Finset.card_insert_of_notMem hmem1] at hc
      have := Finset.card_erase_add_one hk1K; omega
    obtain ⟨k2, hk2_V, hk21⟩ := hKV_gt
    have hk2K : k2 ∈ K := (Finset.mem_filter.mp hk2_V).1
    have hv_nk2 : ¬ G.Adj v k2 := (Finset.mem_filter.mp hk2_V).2
    have hu_k2 : G.Adj u k2 := hu_all k2 hk2K hk21
    have hk12 : G.Adj k1 k2 := hKcl k1 hk1K k2 hk2K hk21.symm
    have hnb_sub : ∀ z ∉ K, G.Adj k1 z → G.Adj u z := by
      intro z hzK hk1z
      by_contra hunz
      have hzu : z ≠ u := fun h => hu_nk1 (h ▸ hk1z.symm)
      have hzv : z ≠ v := fun h => hv_nk1 (h ▸ hk1z.symm)
      have hzy : G.Adj z v := by
        rcases h2k2 u v k1 z (fun h => huK (h ▸ hk1K)) hzu.symm
          (fun h => hvK (h ▸ hk1K)) hzv.symm huv hk1z with h | h | h | h
        · exact absurd h hu_nk1
        · exact absurd h hunz
        · exact absurd h hv_nk1
        · exact h.symm
      have hno_c5 : ∀ w ∈ K, w ≠ k1 → ¬ G.Adj z w → ¬ G.Adj v w → False := by
        intro w hwK hw1 hzw hvw
        have huw : G.Adj u w := hu_all w hwK hw1
        let c : Fin 5 → V := ![z, k1, w, u, v]
        have hzk1_ne : z ≠ k1 := fun h => hzK (h ▸ hk1K)
        have hzw_ne : z ≠ w := fun h => hzK (h ▸ hwK)
        have huk1_ne : u ≠ k1 := fun h => huK (h ▸ hk1K)
        have huw_ne : u ≠ w := fun h => huK (h ▸ hwK)
        have hvk1_ne : v ≠ k1 := fun h => hvK (h ▸ hk1K)
        have hvw_ne : v ≠ w := fun h => hvK (h ▸ hwK)
        have hk1w_ne : k1 ≠ w := hw1.symm
        have hk1w : G.Adj k1 w := hKcl k1 hk1K w hwK hk1w_ne
        have hcinj : Function.Injective c := by
          intro i j hij
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
          | 0, 1 => exact absurd hij hzk1_ne
          | 0, 2 => exact absurd hij hzw_ne
          | 0, 3 => exact absurd hij hzu
          | 0, 4 => exact absurd hij hzv
          | 1, 0 => exact absurd hij.symm hzk1_ne
          | 1, 2 => exact absurd hij hk1w_ne
          | 1, 3 => exact absurd hij.symm huk1_ne
          | 1, 4 => exact absurd hij.symm hvk1_ne
          | 2, 0 => exact absurd hij.symm hzw_ne
          | 2, 1 => exact absurd hij.symm hk1w_ne
          | 2, 3 => exact absurd hij.symm huw_ne
          | 2, 4 => exact absurd hij.symm hvw_ne
          | 3, 0 => exact absurd hij.symm hzu
          | 3, 1 => exact absurd hij huk1_ne
          | 3, 2 => exact absurd hij huw_ne
          | 3, 4 => exact absurd hij huv_ne
          | 4, 0 => exact absurd hij.symm hzv
          | 4, 1 => exact absurd hij hvk1_ne
          | 4, 2 => exact absurd hij hvw_ne
          | 4, 3 => exact absurd hij.symm huv_ne
        exact hc5 ⟨c, hcinj, fun i j => by
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => simp
          | 0, 1 => exact iff_of_true hk1z.symm (Or.inl rfl)
          | 1, 0 => exact iff_of_true hk1z (Or.inr rfl)
          | 1, 2 => exact iff_of_true hk1w (Or.inl rfl)
          | 2, 1 => exact iff_of_true hk1w.symm (Or.inr rfl)
          | 2, 3 => exact iff_of_true huw.symm (Or.inl rfl)
          | 3, 2 => exact iff_of_true huw (Or.inr rfl)
          | 3, 4 => exact iff_of_true huv (Or.inl rfl)
          | 4, 3 => exact iff_of_true huv.symm (Or.inr rfl)
          | 4, 0 => exact iff_of_true hzy.symm (Or.inl rfl)
          | 0, 4 => exact iff_of_true hzy (Or.inr rfl)
          | 0, 2 => exact iff_of_false hzw (by decide)
          | 2, 0 => exact iff_of_false (fun h => hzw h.symm) (by decide)
          | 0, 3 => exact iff_of_false (fun h => hunz h.symm) (by decide)
          | 3, 0 => exact iff_of_false hunz (by decide)
          | 1, 3 => exact iff_of_false (fun h => hu_nk1 h.symm) (by decide)
          | 3, 1 => exact iff_of_false hu_nk1 (by decide)
          | 1, 4 => exact iff_of_false (fun h => hv_nk1 h.symm) (by decide)
          | 4, 1 => exact iff_of_false hv_nk1 (by decide)
          | 2, 4 => exact iff_of_false (fun h => hvw h.symm) (by decide)
          | 4, 2 => exact iff_of_false hvw (by decide)⟩
      by_cases hzk2 : G.Adj z k2
      · have hex_k3 : ∃ k3 ∈ K, ¬ G.Adj z k3 := by
          by_contra hall; push Not at hall
          have hcl' : IsCl (insert z K) := fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with rfl | haK <;>
            rcases Finset.mem_insert.mp hb with rfl | hbK
            · exact absurd rfl hab
            · exact hall b hbK
            · exact (hall a haK).symm
            · exact hKcl a haK b hbK hab
          have := hmax_le (insert z K) hcl'
          rw [Finset.card_insert_of_notMem hzK, hKcard] at this; omega
        obtain ⟨k3, hk3K, hznk3⟩ := hex_k3
        have hk31 : k3 ≠ k1 := fun h => hznk3 (h ▸ hk1z.symm)
        by_cases hvk3 : G.Adj v k3
        · rcases hc4 z k1 k3 v (fun h => hzK (h ▸ hk3K)) (fun h => hvK (h ▸ hk1K))
            hk1z.symm (hKcl k1 hk1K k3 hk3K hk31.symm) hvk3.symm hzy.symm with h | h
          · exact hznk3 h
          · exact hv_nk1 h.symm
        · exact hno_c5 k3 hk3K hk31 hznk3 hvk3
      · exact hno_c5 k2 hk2K hk21 hzk2 hv_nk2
    let K' := insert u (K.erase k1)
    have hK'cl : IsCl K' := fun a ha b hb hab => by
      simp only [K', Finset.mem_insert, Finset.mem_erase] at ha hb
      rcases ha with rfl | ⟨ha1, haK⟩ <;> rcases hb with rfl | ⟨hb1, hbK⟩
      · exact absurd rfl hab
      · exact hu_all b hbK hb1
      · exact (hu_all a haK ha1).symm
      · exact hKcl a haK b hbK hab
    have hK'card : K'.card = maxCard := by
      rw [Finset.card_insert_of_notMem (fun h => huK (Finset.mem_erase.mp h).2)]
      have := Finset.card_erase_add_one hk1K; omega
    have hK'mem : K' ∈ maxCls := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hK'cl, hK'card⟩
    have hle_bad : badEdges K ≤ badEdges K' := hKmin K' hK'mem
    let I := Finset.univ \ K
    let I' := Finset.univ \ K'
    have hI'_eq : I' = insert k1 (I.erase u) := by
      ext z; simp only [I, I', K', Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzk : z = k1
      · subst hzk; simp [show z ≠ u from fun h => huK (h ▸ hk1K)]
      · by_cases hzu : z = u
        · subst hzu; simp [hzk, huK]
        · simp [hzk, hzu]
    have hlt_deg : ((I.erase u).filter fun z => G.Adj k1 z).card <
        ((I.erase u).filter fun z => G.Adj u z).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro z hz
        have hzm := (Finset.mem_filter.mp hz).1
        have hzK : z ∉ K := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzm).2).2
        exact Finset.mem_filter.mpr ⟨hzm, hnb_sub z hzK (Finset.mem_filter.mp hz).2⟩
      · intro heq
        have hv_in : v ∈ (I.erase u).filter fun z => G.Adj u z :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvK⟩⟩, huv⟩
        rw [← heq] at hv_in
        exact hv_nk1 (Finset.mem_filter.mp hv_in).2.symm
    have hbad_formula : ∀ (S : Finset V) (w : V), w ∉ S →
        (((insert w S) ×ˢ (insert w S)).filter fun p => G.Adj p.1 p.2).card =
        ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card + 2 * (S.filter fun z => G.Adj w z).card := by
      intro S w hw
      have hpart : ((insert w S) ×ˢ (insert w S)).filter (fun p => G.Adj p.1 p.2) =
          ((S ×ˢ S).filter fun p => G.Adj p.1 p.2) ∪
          (((S.filter fun z => G.Adj w z).image fun z => (w, z)) ∪
           ((S.filter fun z => G.Adj w z).image fun z => (z, w))) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨rfl | ha, rfl | hb⟩, hab⟩
          · exact absurd hab (G.loopless.irrefl _)
          · exact Or.inr (Or.inl ⟨b, ⟨hb, hab⟩, rfl⟩)
          · exact Or.inr (Or.inr ⟨a, ⟨ha, hab.symm⟩, rfl⟩)
          · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
        · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨z, ⟨hz, hwz⟩, h⟩ | ⟨z, ⟨hz, hwz⟩, h⟩)
          · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr hz⟩, hwz⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨Or.inr hz, Or.inl rfl⟩, hwz.symm⟩
      rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; ring
      · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨z1, _, e1⟩ := h1; obtain ⟨z2, hz2, e2⟩ := h2
        have h1a : w = a := (Prod.mk.inj e1).1
        have h2a : z2 = a := (Prod.mk.inj e2).1
        exact hw (h1a ▸ h2a ▸ (Finset.mem_filter.mp hz2).1)
      · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image] at h1 h2
        rcases h2 with ⟨z, _, e⟩ | ⟨z, _, e⟩
        · exact hw ((Prod.mk.inj e).1 ▸ h1.1.1)
        · exact hw ((Prod.mk.inj e).2 ▸ h1.1.2)
    have hI_eq : I = insert u (I.erase u) := (Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huK⟩)).symm
    have he1 : badEdges K = ((I.erase u ×ˢ I.erase u).filter fun p => G.Adj p.1 p.2).card +
        2 * ((I.erase u).filter fun z => G.Adj u z).card := by
      change ((I ×ˢ I).filter fun p => G.Adj p.1 p.2).card = _
      conv_lhs => rw [hI_eq]
      exact hbad_formula (I.erase u) u (Finset.notMem_erase _ _)
    have he2 : badEdges K' = ((I.erase u ×ˢ I.erase u).filter fun p => G.Adj p.1 p.2).card +
        2 * ((I.erase u).filter fun z => G.Adj k1 z).card := by
      change ((I' ×ˢ I').filter fun p => G.Adj p.1 p.2).card = _
      rw [hI'_eq]; exact hbad_formula (I.erase u) k1 (fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hk1K)
    omega
  rcases hcomp_sub with h12 | h21
  · exact hswap_contra x y hxK hyK hxy_ne hxy h12 hK1_ne hno_inter2
  · exact hswap_contra y x hyK hxK hxy_ne.symm hxy.symm h21 hK2_ne (by rwa [Finset.inter_comm])

private def thm_2k2_lb (a b : ℕ) (_ha : 3 ≤ a) (_hb : 3 ≤ b) :
    SimpleGraph (Fin 5 ⊕ Fin (a - 3) ⊕ Fin (b - 3)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
    | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => u ≠ v
    | Sum.inr (Sum.inl _), Sum.inl _ => True
    | Sum.inl _, Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (i | u | w) (j | v | z) h <;> simp only at h ⊢
    all_goals exact h.symm⟩
  loopless := ⟨by
    rintro (i | u | w) h <;> simp only at h
    · omega
    · exact h rfl⟩

private lemma thm_2k2 (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    IsClassRamsey (fun G => TwoK2Free G ∧ C4Free G) a b (a + b) := by
  classical
  constructor
  · intro V _ G ⟨h2k2, hc4⟩ hcard
    by_cases hc5 : ∃ c : Fin 5 → V, Function.Injective c ∧
        ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)
    · obtain ⟨c, hcinj, hcadj⟩ := hc5
      let C : Finset V := Finset.univ.image c
      let U : Finset V := (Finset.univ \ C).filter fun v => ∀ i : Fin 5, G.Adj v (c i)
      let W : Finset V := (Finset.univ \ C).filter fun v => ∀ i : Fin 5, ¬ G.Adj v (c i)
      have hCcard : C.card = 5 := by
        rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
      have hpart : ∀ v ∉ C, v ∈ U ∨ v ∈ W := by
        intro v hvC
        have hvc : ∀ i : Fin 5, v ≠ c i := fun i h => hvC (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
        let sh (i : Fin 5) (k : ℕ) : Fin 5 := ⟨(i.val + k) % 5, Nat.mod_lt _ (by omega)⟩
        have hsh_adj : ∀ (i : Fin 5) (a b : ℕ),
            G.Adj (c (sh i a)) (c (sh i b)) ↔
            ((i.val + a) % 5 + 1) % 5 = (i.val + b) % 5 ∨ ((i.val + b) % 5 + 1) % 5 = (i.val + a) % 5 :=
          fun i a b => hcadj (sh i a) (sh i b)
        have hsh_ne : ∀ (i : Fin 5) (a b : ℕ), (i.val + a) % 5 ≠ (i.val + b) % 5 →
            c (sh i a) ≠ c (sh i b) := fun i a b h => hcinj.ne (fun e => h (congrArg Fin.val e))
        have hstep : ∀ i : Fin 5, G.Adj v (c i) → G.Adj v (c (sh i 1)) := by
          intro i h0
          by_contra h1
          have hi0 : sh i 0 = i := Fin.ext (by dsimp [sh]; omega)
          have h0' : G.Adj v (c (sh i 0)) := hi0.symm ▸ h0
          have h23 : G.Adj v (c (sh i 2)) ∨ G.Adj v (c (sh i 3)) := by
            rcases h2k2 v (c (sh i 0)) (c (sh i 2)) (c (sh i 3))
              (hvc _) (hvc _) (hsh_ne i 0 2 (by omega)) (hsh_ne i 0 3 (by omega))
              h0' ((hsh_adj i 2 3).mpr (by omega)) with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd ((hsh_adj i 0 2).mp h) (by omega)
            · exact absurd ((hsh_adj i 0 3).mp h) (by omega)
          have h2 : ¬ G.Adj v (c (sh i 2)) := fun h2 => by
            rcases hc4 v (c (sh i 0)) (c (sh i 1)) (c (sh i 2))
              (hvc _) (hsh_ne i 0 2 (by omega))
              h0' ((hsh_adj i 0 1).mpr (by omega)) ((hsh_adj i 1 2).mpr (by omega)) h2.symm with h | h
            · exact h1 h
            · exact absurd ((hsh_adj i 0 2).mp h) (by omega)
          have h3 : G.Adj v (c (sh i 3)) := h23.resolve_left h2
          have h4 : G.Adj v (c (sh i 4)) := by
            rcases hc4 v (c (sh i 0)) (c (sh i 4)) (c (sh i 3))
              (hvc _) (hsh_ne i 0 3 (by omega))
              h0' ((hsh_adj i 0 4).mpr (by omega)) ((hsh_adj i 4 3).mpr (by omega)) h3.symm with h | h
            · exact h
            · exact absurd ((hsh_adj i 0 3).mp h) (by omega)
          rcases h2k2 v (c (sh i 4)) (c (sh i 1)) (c (sh i 2))
            (hvc _) (hvc _) (hsh_ne i 4 1 (by omega)) (hsh_ne i 4 2 (by omega))
            h4 ((hsh_adj i 1 2).mpr (by omega)) with h | h | h | h
          · exact h1 h
          · exact h2 h
          · exact absurd ((hsh_adj i 4 1).mp h) (by omega)
          · exact absurd ((hsh_adj i 4 2).mp h) (by omega)
        have h05 : (∀ i : Fin 5, G.Adj v (c i)) ∨ (∀ i : Fin 5, ¬ G.Adj v (c i)) := by
          by_cases hex : ∃ i : Fin 5, G.Adj v (c i)
          · left
            have hsucc : ∀ i : Fin 5, G.Adj v (c i) → G.Adj v (c ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := hstep
            obtain ⟨i0, hi0⟩ := hex
            have hiter : ∀ k : ℕ, G.Adj v (c (sh i0 k)) := fun k => by
              induction k with
              | zero => exact (show sh i0 0 = i0 from Fin.ext (by dsimp [sh]; omega)).symm ▸ hi0
              | succ k ih =>
                have := hsucc (sh i0 k) ih
                convert this using 2; apply Fin.ext; dsimp [sh]; omega
            intro j
            have hj : sh i0 ((j.val + 5 - i0.val) % 5) = j := Fin.ext (by dsimp [sh]; omega)
            exact hj ▸ hiter ((j.val + 5 - i0.val) % 5)
          · push Not at hex; exact Or.inr hex
        rcases h05 with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩, h⟩)
      have hUW_disj : Disjoint U W := Finset.disjoint_filter.mpr fun v _ h1 h2 => h2 0 (h1 0)
      have hsum : U.card + W.card + 5 = Fintype.card V := by
        have hC_disj : Disjoint C (U ∪ W) := Finset.disjoint_left.mpr fun v hvC hvUW => by
          rcases Finset.mem_union.mp hvUW with hv | hv <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvC
        have hu : C ∪ (U ∪ W) = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hv : v ∈ C
          · exact Or.inl hv
          · exact Or.inr (hpart v hv)
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hC_disj, Finset.card_union_of_disjoint hUW_disj,
          hCcard, Finset.card_univ] at hc
        omega
      by_cases hU : a - 2 ≤ U.card
      · left
        have hUcl : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → G.Adj u1 u2 := fun u1 h1 u2 h2 hne => by
          by_contra hn
          have hu1 := (Finset.mem_filter.mp h1).2
          have hu2 := (Finset.mem_filter.mp h2).2
          rcases hc4 u1 (c 0) u2 (c 2) hne (hcinj.ne (by decide))
            (hu1 0) (hu2 0).symm (hu2 2) (hu1 2).symm with h | h
          · exact hn h
          · exact absurd ((hcadj 0 2).mp h) (by decide)
        have hc0U : c 0 ∉ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hc1U : c 1 ∉ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
        refine hasClique_of_finset (insert (c 0) (insert (c 1) U)) ?_ ?_
        · rw [Finset.card_insert_of_notMem (by simp [hcinj.ne (by decide : (0 : Fin 5) ≠ 1), hc0U]),
            Finset.card_insert_of_notMem hc1U]; omega
        · intro x hx y hy hxy
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | rfl | hxU <;> rcases hy with rfl | rfl | hyU
          · exact absurd rfl hxy
          · exact (hcadj 0 1).mpr (by decide)
          · exact ((Finset.mem_filter.mp hyU).2 0).symm
          · exact (hcadj 1 0).mpr (by decide)
          · exact absurd rfl hxy
          · exact ((Finset.mem_filter.mp hyU).2 1).symm
          · exact (Finset.mem_filter.mp hxU).2 0
          · exact (Finset.mem_filter.mp hxU).2 1
          · exact hUcl x hxU y hyU hxy
      · right
        have hWind : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ¬ G.Adj w1 w2 := fun w1 h1 w2 h2 _ hw => by
          have hw1 := (Finset.mem_filter.mp h1).2
          have hw2 := (Finset.mem_filter.mp h2).2
          have hwc : ∀ w ∈ W, ∀ i : Fin 5, w ≠ c i := fun w hw' i h =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw').1).2
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
          rcases h2k2 w1 w2 (c 0) (c 1) (hwc w1 h1 0) (hwc w1 h1 1)
            (hwc w2 h2 0) (hwc w2 h2 1) hw ((hcadj 0 1).mpr (by decide)) with h | h | h | h
          · exact hw1 0 h
          · exact hw1 1 h
          · exact hw2 0 h
          · exact hw2 1 h
        have hc0W : c 0 ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hc2W : c 2 ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
        refine hasIndep_of_finset (insert (c 0) (insert (c 2) W)) ?_ ?_
        · rw [Finset.card_insert_of_notMem (by simp [hcinj.ne (by decide : (0 : Fin 5) ≠ 2), hc0W]),
            Finset.card_insert_of_notMem hc2W]; omega
        · intro x hx y hy hxy
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | rfl | hxW <;> rcases hy with rfl | rfl | hyW
          · exact absurd rfl hxy
          · exact fun h => absurd ((hcadj 0 2).mp h) (by decide)
          · exact fun h => (Finset.mem_filter.mp hyW).2 0 h.symm
          · exact fun h => absurd ((hcadj 2 0).mp h) (by decide)
          · exact absurd rfl hxy
          · exact fun h => (Finset.mem_filter.mp hyW).2 2 h.symm
          · exact (Finset.mem_filter.mp hxW).2 0
          · exact (Finset.mem_filter.mp hxW).2 2
          · exact hWind x hxW y hyW hxy
    · obtain ⟨K, hKcl, hIind⟩ := split_of_2k2_c4_c5 G h2k2 hc4 hc5
      have hsum : K.card + (Finset.univ \ K).card = Fintype.card V := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K), Finset.card_univ]
      by_cases hK : a ≤ K.card
      · exact Or.inl (hasClique_of_finset K hK hKcl)
      · exact Or.inr (hasIndep_of_finset (Finset.univ \ K) (by omega)
          fun x hx y hy => hIind x (Finset.mem_sdiff.mp hx).2 y (Finset.mem_sdiff.mp hy).2)
  · let G := thm_2k2_lb a b ha hb
    refine ⟨Fin 5 ⊕ Fin (a - 3) ⊕ Fin (b - 3), inferInstance, G, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x y z w hxz hxw hyz hyw hxy hzw
      have hu_adj : ∀ (u : Fin (a - 3)) (t : Fin 5 ⊕ Fin (a - 3) ⊕ Fin (b - 3)),
          Sum.inr (Sum.inl u) ≠ t → G.Adj (Sum.inr (Sum.inl u)) t := by
        rintro u (i | v | s) hne
        · trivial
        · exact fun h => hne (by rw [h])
        · trivial
      have hbad : ∀ (t : Fin 5 ⊕ Fin (a - 3) ⊕ Fin (b - 3)),
          (∃ u : Fin (a - 3), t = Sum.inr (Sum.inl u)) →
          (t = x ∨ t = y) → G.Adj x z ∨ G.Adj x w ∨ G.Adj y z ∨ G.Adj y w := by
        rintro _ ⟨u, rfl⟩ (rfl | rfl)
        · exact Or.inl (hu_adj u z hxz)
        · exact Or.inr (Or.inr (Or.inl (hu_adj u z hyz)))
      cases x with
      | inr x => cases x with
        | inl u => exact hbad _ ⟨u, rfl⟩ (Or.inl rfl)
        | inr _ => cases y with
          | inr y => cases y with
            | inl u => exact hbad _ ⟨u, rfl⟩ (Or.inr rfl)
            | inr _ => exact hxy.elim
          | inl _ => exact hxy.elim
      | inl i => cases y with
        | inr y => cases y with
          | inl u => exact hbad _ ⟨u, rfl⟩ (Or.inr rfl)
          | inr _ => exact hxy.elim
        | inl j => cases z with
          | inr z => cases z with
            | inl u => exact Or.inl ((hu_adj u (Sum.inl i) (fun h => hxz h.symm)).symm)
            | inr _ => cases w with
              | inr w => cases w with
                | inl u => exact Or.inr (Or.inl ((hu_adj u (Sum.inl i) (fun h => hxw h.symm)).symm))
                | inr _ => exact hzw.elim
              | inl _ => exact hzw.elim
          | inl k => cases w with
            | inr w => cases w with
              | inl u => exact Or.inr (Or.inl ((hu_adj u (Sum.inl i) (fun h => hxw h.symm)).symm))
              | inr _ => exact hzw.elim
            | inl l =>
              exact cycle5_props.2.2.1 i j k l
                (fun h => hxz (congrArg Sum.inl h)) (fun h => hxw (congrArg Sum.inl h))
                (fun h => hyz (congrArg Sum.inl h)) (fun h => hyw (congrArg Sum.inl h))
                hxy hzw
    · intro x y z w hxz hyw hxy hyz hzw hwx
      have hu_adj : ∀ (u : Fin (a - 3)) (t : Fin 5 ⊕ Fin (a - 3) ⊕ Fin (b - 3)),
          Sum.inr (Sum.inl u) ≠ t → G.Adj (Sum.inr (Sum.inl u)) t := by
        rintro u (i | v | s) hne
        · trivial
        · exact fun h => hne (by rw [h])
        · trivial
      have hnb_iso : ∀ (s : Fin (b - 3)) (t : Fin 5 ⊕ Fin (a - 3) ⊕ Fin (b - 3)),
          G.Adj (Sum.inr (Sum.inr s)) t → ∃ u : Fin (a - 3), t = Sum.inr (Sum.inl u) := by
        rintro s (i | u | r) h
        · exact h.elim
        · exact ⟨u, rfl⟩
        · exact h.elim
      cases x with
      | inr x => cases x with
        | inl u => exact Or.inl (hu_adj u z hxz)
        | inr s =>
          obtain ⟨u, rfl⟩ := hnb_iso s y hxy
          exact Or.inr (hu_adj u w hyw)
      | inl i => cases z with
        | inr z => cases z with
          | inl u => exact Or.inl ((hu_adj u (Sum.inl i) (fun h => hxz h.symm)).symm)
          | inr s =>
            obtain ⟨u, rfl⟩ := hnb_iso s y hyz.symm
            exact Or.inr (hu_adj u w hyw)
        | inl k => cases y with
          | inr y => cases y with
            | inl u => exact Or.inr (hu_adj u w hyw)
            | inr _ => exact hxy.elim
          | inl j => cases w with
            | inr w => cases w with
              | inl u => exact Or.inr ((hu_adj u (Sum.inl j) (fun h => hyw h.symm)).symm)
              | inr _ => exact hwx.elim
            | inl l =>
              exact cycle5_props.2.2.2.1 i j k l
                (fun h => hxz (congrArg Sum.inl h)) (fun h => hyw (congrArg Sum.inl h))
                hxy hyz hzw hwx
    · simp only [Fintype.card_sum, Fintype.card_fin]; omega
    · rintro ⟨f, hf⟩
      let S := Finset.univ.image f
      let S5 := S.filter fun v => v.isLeft
      let SW := S.filter fun v => match v with | Sum.inr (Sum.inr _) => True | _ => False
      let SU := S.filter fun v => match v with | Sum.inr (Sum.inl _) => True | _ => False
      have hSU : SU.card ≤ a - 3 := by
        by_cases ha3 : a = 3
        · have : IsEmpty (Fin (a - 3)) := ⟨fun u => by have := u.isLt; omega⟩
          have : SU = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
            cases v with
            | inl _ => simp [SU] at hv
            | inr v => cases v with
              | inr _ => simp [SU] at hv
              | inl u => exact this.false u
          simp [this]
        · let g : SU → Fin (a - 3) := fun ⟨v, _⟩ => match v with
            | Sum.inr (Sum.inl u) => u
            | Sum.inl _ => ⟨0, by omega⟩
            | Sum.inr (Sum.inr _) => ⟨0, by omega⟩
          have hginj : Function.Injective g := fun ⟨v1, h1⟩ ⟨v2, h2⟩ heq => by
            apply Subtype.ext
            cases v1 with
            | inl _ => simp [SU] at h1
            | inr v1 => cases v1 with
              | inr _ => simp [SU] at h1
              | inl u1 => cases v2 with
                | inl _ => simp [SU] at h2
                | inr v2 => cases v2 with
                  | inr _ => simp [SU] at h2
                  | inl u2 => simpa [g] using heq
          simpa using Fintype.card_le_of_injective g hginj
      have hrest_le : (S5 ∪ SW).card ≤ 2 := by
        by_contra hgt
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < (S5 ∪ SW).card)
        have hcl : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → G.Adj p q := fun p hp q hq hpq => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
          exact hf i j (fun h => hpq (congrArg f h))
        have e1 := hcl x (by rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).1)
          y (by rcases Finset.mem_union.mp hy with h | h <;> exact (Finset.mem_filter.mp h).1) hxy
        have e2 := hcl x (by rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).1)
          z (by rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_filter.mp h).1) hxz
        have e3 := hcl y (by rcases Finset.mem_union.mp hy with h | h <;> exact (Finset.mem_filter.mp h).1)
          z (by rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_filter.mp h).1) hyz
        cases x with
        | inr x => cases x with
          | inl _ => simp [S5, SW] at hx
          | inr _ => cases y with
            | inl _ => simp [G, thm_2k2_lb] at e1
            | inr y => cases y with
              | inl _ => simp [S5, SW] at hy
              | inr _ => simp [G, thm_2k2_lb] at e1
        | inl i => cases y with
          | inr y => cases y with
            | inl _ => simp [S5, SW] at hy
            | inr _ => simp [G, thm_2k2_lb] at e1
          | inl j => cases z with
            | inr z => cases z with
              | inl _ => simp [S5, SW] at hz
              | inr _ => simp [G, thm_2k2_lb] at e2
            | inl k =>
              exact cycle5_props.2.2.2.2.1 (clique3_of_triple (G := cycle5) (a := i) (b := j) (c := k) e1 e2 e3)
      have hScard : S.card = a := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hSsub : S ⊆ SU ∪ (S5 ∪ SW) := fun v hv => by
        cases v with
        | inl _ => exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, rfl⟩))
        | inr v => cases v with
          | inl _ => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, trivial⟩)
          | inr _ => exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, trivial⟩))
      have := (Finset.card_le_card hSsub).trans (Finset.card_union_le _ _); omega
    · rintro ⟨f, hf⟩
      by_cases hexU : ∃ i : Fin b, match f i with | Sum.inr (Sum.inl _) => True | _ => False
      · obtain ⟨i, hi⟩ := hexU
        have hlt : 1 < b := by omega
        obtain ⟨j, hj⟩ : ∃ j : Fin b, j ≠ i := by
          by_cases h : i.val = 0
          · exact ⟨⟨1, hlt⟩, fun e => by have := congrArg Fin.val e; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e).symm⟩
        have hn := hf i j hj.symm
        cases e1 : f i with
        | inl _ => simp [e1] at hi
        | inr v1 => cases v1 with
          | inr _ => simp [e1] at hi
          | inl u => cases e2 : f j with
            | inl _ => exact hn (by simp [G, thm_2k2_lb, e1, e2])
            | inr v2 => cases v2 with
              | inr _ => exact hn (by simp [G, thm_2k2_lb, e1, e2])
              | inl u' => exact hn (by
                  simp [G, thm_2k2_lb, e1, e2]
                  intro heq; exact hj (f.injective (by rw [e1, e2, heq])))
      · let S := Finset.univ.image f
        let S5 := S.filter fun v => v.isLeft
        let SW := S.filter fun v => match v with | Sum.inr (Sum.inr _) => True | _ => False
        have hSW : SW.card ≤ b - 3 := by
          by_cases hb3 : b = 3
          · have : IsEmpty (Fin (b - 3)) := ⟨fun w => by have := w.isLt; omega⟩
            have : SW = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
              cases v with
              | inl _ => simp [SW] at hv
              | inr v => cases v with
                | inl _ => simp [SW] at hv
                | inr w => exact this.false w
            simp [this]
          · let g : SW → Fin (b - 3) := fun ⟨v, _⟩ => match v with
              | Sum.inr (Sum.inr w) => w
              | Sum.inl _ => ⟨0, by omega⟩
              | Sum.inr (Sum.inl _) => ⟨0, by omega⟩
            have hginj : Function.Injective g := fun ⟨v1, h1⟩ ⟨v2, h2⟩ heq => by
              apply Subtype.ext
              cases v1 with
              | inl _ => simp [SW] at h1
              | inr v1 => cases v1 with
                | inl _ => simp [SW] at h1
                | inr w1 => cases v2 with
                  | inl _ => simp [SW] at h2
                  | inr v2 => cases v2 with
                    | inl _ => simp [SW] at h2
                    | inr w2 => simpa [g] using heq
            simpa using Fintype.card_le_of_injective g hginj
        have hS5 : S5.card ≤ 2 := by
          by_contra hgt
          obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < S5.card)
          have hind : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ G.Adj p q := fun p hp q hq hpq => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
            exact hf i j (fun h => hpq (congrArg f h))
          have e1 := hind x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
          have e2 := hind x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz
          have e3 := hind y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz
          cases x with
          | inr _ => simp [S5] at hx
          | inl i => cases y with
            | inr _ => simp [S5] at hy
            | inl j => cases z with
              | inr _ => simp [S5] at hz
              | inl k =>
                have n1 : i ≠ j := fun h => hxy (congrArg Sum.inl h)
                have n2 : i ≠ k := fun h => hxz (congrArg Sum.inl h)
                have n3 : j ≠ k := fun h => hyz (congrArg Sum.inl h)
                exact cycle5_props.2.2.2.2.2 (indep3_of_triple (G := cycle5) n1 n2 n3 e1 e2 e3)
        have hScard : S.card = b := by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
        have hSsub : S ⊆ S5 ∪ SW := fun v hv => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          cases e : f i with
          | inl _ => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by rwa [← e], by simp⟩)
          | inr u => cases u with
            | inl _ => exfalso; exact hexU ⟨i, by simp [e]⟩
            | inr _ => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by rwa [← e], by simp⟩)
        have := (Finset.card_le_card hSsub).trans (Finset.card_union_le _ _); omega

/-! ### Part 8: Lemma 1 (`lem:E`) and Theorem 2 (`thm:onlyif`) -/

private lemma lem_E (k : ℕ) (hk : 3 ≤ k) : ¬ HasLinearRamsey (fun G => GirthGt G k) := by
  rintro ⟨t, ht⟩
  let T : ℕ := max t 1
  have hreal_exists : ∃ n : ℕ, 4 ≤ n ∧
      let p : ℝ := (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))
      let s : ℕ := Nat.ceil (2 * (Real.log (n : ℝ) + 1) / p) + 1
      0 < p ∧ p < 1 ∧
      2 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) < (n : ℝ) / 4 ∧
      (n : ℝ) * Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2)) < 1 / 2 ∧
      2 * T * (3 + s) ≤ n := by
    have hpow_gt : (0 : ℝ) < 1 - 1 / (2 * (k : ℝ)) := by
      have : (1 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (show 1 < 2 * k by omega)
      have : 1 / (2 * (k : ℝ)) < 1 := (div_lt_one (by positivity)).mpr this
      linarith
    have h1 : ∀ᶠ n : ℕ in Filter.atTop,
        2 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) < (n : ℝ) / 4 := by
      have : ∀ᶠ n : ℕ in Filter.atTop, (8 * (k : ℝ)) ^ 2 < (n : ℝ) :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
      filter_upwards [this] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow _).symm
      rw [hsq]
      have hlt : 8 * (k : ℝ) < Real.sqrt (n : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]; exact hn
      have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0
      nlinarith
    have h2 : ∀ᶠ n : ℕ in Filter.atTop,
        let p : ℝ := (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))
        let s : ℕ := Nat.ceil (2 * (Real.log (n : ℝ) + 1) / p) + 1
        2 * T * (3 + s) ≤ n := by
      have hlog : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 / (4 * (k : ℝ))) := by
        have htd := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (4 * (k : ℝ)) by positivity)
        have hev := htd.bound (show (0 : ℝ) < 1 / 2 by norm_num)
        have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
        have hnat2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 ^ (4 * k) : ℝ)
        filter_upwards [hnat, hnat2] with n hn1 hn2
        have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn2
        have hlog_le : Real.log (n : ℝ) ≤ (1 / 2) * (n : ℝ) ^ (1 / (4 * (k : ℝ))) :=
          le_of_abs_le (by simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)] using hn1)
        have hpow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / (4 * (k : ℝ))) := by
          calc (2 : ℝ) = ((2 : ℝ) ^ (4 * k)) ^ (1 / (4 * (k : ℝ))) := by
                rw [← Real.rpow_natCast 2 (4 * k), ← Real.rpow_mul (by norm_num)]
                have hne : (4 * (k : ℝ)) ≠ 0 := by positivity
                rw [show ((4 * k : ℕ) : ℝ) * (1 / (4 * (k : ℝ))) = 1 by push_cast; field_simp [hne], Real.rpow_one]
            _ ≤ (n : ℝ) ^ (1 / (4 * (k : ℝ))) :=
                Real.rpow_le_rpow (by positivity) hn2 (by positivity)
        linarith
      have hpow_big : ∀ᶠ n : ℕ in Filter.atTop,
          (14 * (T : ℝ) + 1) ^ (4 * k) ≤ (n : ℝ) :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
      have hge4 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
      filter_upwards [hlog, hpow_big, hge4] with n hln hnb hn4
      have hpos : (0 : ℝ) < (n : ℝ) := by positivity
      let p : ℝ := (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))
      have hp_pos : 0 < p := Real.rpow_pos_of_pos hpos _
      have hdiv_le : 2 * (Real.log (n : ℝ) + 1) / p ≤ 2 * (n : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) := by
        rw [div_le_iff₀ hp_pos]
        calc 2 * (Real.log (n : ℝ) + 1)
            ≤ 2 * (n : ℝ) ^ (1 / (4 * (k : ℝ))) := by linarith
          _ = 2 * ((n : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))) := by
              congr 1; rw [← Real.rpow_add hpos]; congr 1; ring
          _ = 2 * (n : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * p := by ring
      have hceil_le : (Nat.ceil (2 * (Real.log (n : ℝ) + 1) / p) : ℝ) ≤
          2 * (n : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) + 1 := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (Real.log (n : ℝ) + 1) / p by
          have : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          positivity)
        linarith
      have hq_ge : 14 * (T : ℝ) + 1 ≤ (n : ℝ) ^ (1 / (4 * (k : ℝ))) := by
        calc 14 * (T : ℝ) + 1 = ((14 * (T : ℝ) + 1) ^ (4 * k)) ^ (1 / (4 * (k : ℝ))) := by
              rw [← Real.rpow_natCast _ (4 * k), ← Real.rpow_mul (by positivity)]
              have hne : (4 * (k : ℝ)) ≠ 0 := by positivity
              rw [show ((4 * k : ℕ) : ℝ) * (1 / (4 * (k : ℝ))) = 1 by push_cast; field_simp [hne], Real.rpow_one]
          _ ≤ (n : ℝ) ^ (1 / (4 * (k : ℝ))) := Real.rpow_le_rpow (by positivity) hnb (by positivity)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by
          have : 1 / (4 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 4 * k by omega))
          linarith)
      have hpow_mul : (n : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (n : ℝ) ^ (1 / (4 * (k : ℝ))) = (n : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      have hprod_le : (2 * (T : ℝ)) * (5 + 2 * (n : ℝ) ^ (1 - 1 / (4 * (k : ℝ)))) ≤ (n : ℝ) := by
        nlinarith
      have hreal_ineq : ((2 * T * (3 + (Nat.ceil (2 * (Real.log (n : ℝ) + 1) / p) + 1)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; nlinarith
      exact Nat.cast_le.mp hreal_ineq
    have hge4 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
    obtain ⟨n, hn1, hn2, hn4⟩ := (h1.and (h2.and hge4)).exists
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    let p : ℝ := (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))
    let s : ℕ := Nat.ceil (2 * (Real.log (n : ℝ) + 1) / p) + 1
    have hp_pos : 0 < p := Real.rpow_pos_of_pos hpos _
    have hp_lt1 : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) (by linarith)
    have hexp_lt : (n : ℝ) * Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2)) < 1 / 2 := by
      have hs_ge : 2 * (Real.log (n : ℝ) + 1) / p ≤ ((s - 1 : ℕ) : ℝ) := by
        dsimp [s]; simpa using Nat.le_ceil (2 * (Real.log (n : ℝ) + 1) / p)
      have harg : p * ((s - 1 : ℕ) : ℝ) / 2 ≥ Real.log (n : ℝ) + 1 := by
        have := (div_le_iff₀ hp_pos).mp hs_ge; linarith
      have hexp_le : Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2)) ≤ Real.exp (-(Real.log (n : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hval : (n : ℝ) * Real.exp (-(Real.log (n : ℝ) + 1)) = Real.exp (-1) := by
        rw [show -(Real.log (n : ℝ) + 1) = -Real.log (n : ℝ) + (-1) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hpos]; field_simp [hpos.ne']
      have he_gt2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      calc (n : ℝ) * Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2))
          ≤ (n : ℝ) * Real.exp (-(Real.log (n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hexp_le hpos.le
        _ = Real.exp (-1) := hval
        _ < 1 / 2 := he_gt2
    exact ⟨n, hn4, hp_pos, hp_lt1, hn1, hexp_lt, hn2⟩
  obtain ⟨n, hn4, hp_pos, hp_lt1, hcyc_lt, hind_lt, hT_le⟩ := hreal_exists
  classical
  let p : ℝ := (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))
  let s : ℕ := Nat.ceil (2 * (Real.log (n : ℝ) + 1) / p) + 1
  let Pairs := (Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag
  let graphOf (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E : Set _)
  let w (E : Finset (Sym2 (Fin n))) : ℝ := p ^ E.card * (1 - p) ^ (Pairs.card - E.card)
  have hw_nonneg : ∀ E ∈ Pairs.powerset, 0 ≤ w E := fun E _ =>
    mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg (by linarith) _)
  have hw_sum : ∑ E ∈ Pairs.powerset, w E = 1 := by
    have h1 := Finset.sum_pow_mul_eq_add_pow p (1 - p) Pairs
    rw [show p + (1 - p) = 1 by ring, one_pow] at h1
    simpa [w] using h1
  have hmargin : ∀ S ⊆ Pairs, ∑ E ∈ Pairs.powerset.filter (fun E => S ⊆ E), w E = p ^ S.card := by
    intro S hSP
    let R := Pairs \ S
    have hbij : ∑ E ∈ Pairs.powerset.filter (fun E => S ⊆ E), w E =
        p ^ S.card * ∑ F ∈ R.powerset, p ^ F.card * (1 - p) ^ (R.card - F.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun E _ => E \ S) ?_ ?_ ?_ ?_
      · intro E hE
        have hEP := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hEP (Finset.Subset.refl S))
      · intro E1 hE1 E2 hE2 heq
        have h1 := (Finset.mem_filter.mp hE1).2
        have h2 := (Finset.mem_filter.mp hE2).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro F hF
        have hFR := Finset.mem_powerset.mp hF
        refine ⟨S ∪ F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hSP (hFR.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun he => ⟨Or.inr he, (Finset.mem_sdiff.mp (hFR he)).2⟩⟩
      · intro E hE
        have hSE := (Finset.mem_filter.mp hE).2
        have hcE : E.card = S.card + (E \ S).card := (Finset.card_sdiff_add_card_eq_card hSE).symm.trans (add_comm _ _)
        have hcR : Pairs.card - E.card = R.card - (E \ S).card := by
          have hEP := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
          have hRS : R.card + S.card = Pairs.card := Finset.card_sdiff_add_card_eq_card hSP
          have hES : (E \ S).card ≤ R.card := Finset.card_le_card (Finset.sdiff_subset_sdiff hEP (Finset.Subset.refl S))
          omega
        dsimp [w]
        rw [hcR, hcE, pow_add]; ring
    rw [hbij]
    have hR := Finset.sum_pow_mul_eq_add_pow p (1 - p) R
    rw [show p + (1 - p) = 1 by ring, one_pow] at hR
    simp [hR]
  have hmargin_disj : ∀ S ⊆ Pairs, ∑ E ∈ Pairs.powerset.filter (fun E => Disjoint S E), w E = (1 - p) ^ S.card := by
    intro S hSP
    let R := Pairs \ S
    have hbij : ∑ E ∈ Pairs.powerset.filter (fun E => Disjoint S E), w E =
        (1 - p) ^ S.card * ∑ F ∈ R.powerset, p ^ F.card * (1 - p) ^ (R.card - F.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun E _ => E) ?_ (fun _ _ _ _ h => h) ?_ ?_
      · intro E hE
        exact Finset.mem_powerset.mpr (Finset.subset_sdiff.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1, (Finset.mem_filter.mp hE).2.symm⟩)
      · intro F hF
        have hFR := Finset.mem_powerset.mp hF
        exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hFR.trans Finset.sdiff_subset),
          (Finset.subset_sdiff.mp hFR).2.symm⟩, rfl⟩
      · intro E hE
        have hEP := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
        have hER : E.card ≤ R.card := Finset.card_le_card (Finset.subset_sdiff.mpr
          ⟨hEP, (Finset.mem_filter.mp hE).2.symm⟩)
        have hcR : R.card + S.card = Pairs.card := Finset.card_sdiff_add_card_eq_card hSP
        dsimp [w]
        rw [show Pairs.card - E.card = S.card + (R.card - E.card) by omega, pow_add]; ring
    rw [hbij]
    have hR := Finset.sum_pow_mul_eq_add_pow p (1 - p) R
    rw [show p + (1 - p) = 1 by ring, one_pow] at hR
    simp [hR]
  let cycEdges {r : ℕ} (f : Fin r ↪ Fin n) : Finset (Sym2 (Fin n)) :=
    if hr : 0 < r then
      Finset.univ.image fun i : Fin r => s(f i, f ⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩)
    else ∅
  let shortCycs (E : Finset (Sym2 (Fin n))) : ℕ :=
    ∑ r ∈ Finset.Icc 3 k, (Finset.univ.filter fun f : Fin r ↪ Fin n => cycEdges f ⊆ E).card
  let indepS (E : Finset (Sym2 (Fin n))) : ℕ :=
    (Finset.univ.filter fun A : Finset (Fin n) => A.card = s ∧
      Disjoint (A.offDiag.image fun q => s(q.1, q.2)) E).card
  have hE_cyc : ∑ E ∈ Pairs.powerset, w E * (shortCycs E : ℝ) < (n : ℝ) / 4 := by
    have hswap : ∑ E ∈ Pairs.powerset, w E * (shortCycs E : ℝ) =
        ∑ r ∈ Finset.Icc 3 k, ∑ f : Fin r ↪ Fin n,
          ∑ E ∈ Pairs.powerset.filter (fun E => cycEdges f ⊆ E), w E := by
      simp only [shortCycs, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∀ E : Finset (Sym2 (Fin n)),
          w E * ((Finset.univ.filter fun f : Fin r ↪ Fin n => cycEdges f ⊆ E).card : ℝ) =
          ∑ f : Fin r ↪ Fin n, if cycEdges f ⊆ E then w E else 0 := fun E => by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
      simp_rw [this]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_filter]
    rw [hswap]
    have hbound_r : ∀ r ∈ Finset.Icc 3 k,
        ∑ f : Fin r ↪ Fin n, ∑ E ∈ Pairs.powerset.filter (fun E => cycEdges f ⊆ E), w E ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      intro r hr
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
      have hterm : ∀ f : Fin r ↪ Fin n,
          ∑ E ∈ Pairs.powerset.filter (fun E => cycEdges f ⊆ E), w E = p ^ r := by
        intro f
        have hsubP : cycEdges f ⊆ Pairs := by
          intro e he
          simp only [cycEdges, show 0 < r by omega, ↓reduceDIte] at he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Sym2.mk_isDiag_iff]
          intro heq
          have h1 : i.val = (i.val + 1) % r := congrArg Fin.val (f.injective heq)
          have hi := i.isLt
          by_cases h : i.val + 1 = r
          · rw [h, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hcard_e : (cycEdges f).card = r := by
          simp only [cycEdges, show 0 < r by omega, ↓reduceDIte]
          rw [Finset.card_image_of_injective _ (fun i j hij => by
            rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact f.injective h1
            · have e1 : i.val = (j.val + 1) % r := congrArg Fin.val (f.injective h1)
              have e2 : (i.val + 1) % r = j.val := congrArg Fin.val (f.injective h2)
              have hi := i.isLt; have hj := j.isLt
              by_cases hj' : j.val + 1 = r
              · rw [hj', Nat.mod_self] at e1
                rw [e1, Nat.mod_eq_of_lt (by omega)] at e2; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at e1
                by_cases hi' : i.val + 1 = r
                · rw [hi', Nat.mod_self] at e2; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at e2; omega), Finset.card_univ, Fintype.card_fin]
        rw [hmargin (cycEdges f) hsubP, hcard_e]
      rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_emb : (Fintype.card (Fin r ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ r := by
        have hle : Fintype.card (Fin r ↪ Fin n) ≤ Fintype.card (Fin r → Fin n) :=
          Fintype.card_le_of_injective (fun f => (f : Fin r → Fin n)) (fun _ _ h => DFunLike.coe_injective h)
        have hpow : Fintype.card (Fin r → Fin n) = n ^ r := by simp
        exact_mod_cast (hle.trans_eq hpow)
      have hnp : (n : ℝ) * p = (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
        dsimp [p]
        have hpos : (0 : ℝ) < (n : ℝ) := by positivity
        calc (n : ℝ) * (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ))))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - 1 / (2 * (k : ℝ)))) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + -(1 - 1 / (2 * (k : ℝ)))) := (Real.rpow_add hpos _ _).symm
          _ = (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by congr 1; ring
      have hnp_le : ((n : ℝ) * p) ^ r ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hpos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [hnp, ← Real.rpow_natCast _ r, ← Real.rpow_mul hpos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by
          have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
          have hdk : (0 : ℝ) < 2 * (k : ℝ) := by positivity
          rw [one_div_mul_eq_div, div_le_div_iff₀ hdk (by norm_num)]; linarith)
      calc (Fintype.card (Fin r ↪ Fin n) : ℝ) * p ^ r
          ≤ (n : ℝ) ^ r * p ^ r := mul_le_mul_of_nonneg_right hcard_emb (pow_nonneg hp_pos.le _)
        _ = ((n : ℝ) * p) ^ r := (mul_pow _ _ _).symm
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hnp_le
    have hsum_le : ∑ r ∈ Finset.Icc 3 k, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : ((k + 1 - 3 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (show k + 1 - 3 ≤ 2 * k by omega)
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact lt_of_le_of_lt ((Finset.sum_le_sum hbound_r).trans hsum_le) hcyc_lt
  have hE_ind : ∑ E ∈ Pairs.powerset, w E * (indepS E : ℝ) < 1 / 2 := by
    let pairOf (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) := A.offDiag.image fun q => s(q.1, q.2)
    have hswap : ∑ E ∈ Pairs.powerset, w E * (indepS E : ℝ) =
        ∑ A ∈ Finset.univ.powerset.filter (fun A : Finset (Fin n) => A.card = s),
          ∑ E ∈ Pairs.powerset.filter (fun E => Disjoint (pairOf A) E), w E := by
      simp only [indepS, pairOf]
      have : ∀ E : Finset (Sym2 (Fin n)),
          w E * ((Finset.univ.filter fun A : Finset (Fin n) => A.card = s ∧ Disjoint (A.offDiag.image fun q => s(q.1, q.2)) E).card : ℝ) =
          ∑ A ∈ Finset.univ.powerset.filter (fun A : Finset (Fin n) => A.card = s),
            if Disjoint (A.offDiag.image fun q => s(q.1, q.2)) E then w E else 0 := fun E => by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hA : A.card = s <;> by_cases hD : Disjoint (A.offDiag.image fun q => s(q.1, q.2)) E <;>
          simp [hA, hD]
      simp_rw [this]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun A _ => by rw [Finset.sum_filter]
    rw [hswap]
    have hterm : ∀ A ∈ Finset.univ.powerset.filter (fun A : Finset (Fin n) => A.card = s),
        ∑ E ∈ Pairs.powerset.filter (fun E => Disjoint (pairOf A) E), w E =
        (1 - p) ^ (s * (s - 1) / 2) := by
      intro A hA
      have hAs : A.card = s := (Finset.mem_filter.mp hA).2
      have hsubP : pairOf A ⊆ Pairs := by
        intro e he; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_offDiag.mp huv).2.2]⟩
      have hcard_p : 2 * (pairOf A).card = s * (s - 1) := by
        have hfib : A.offDiag.card = 2 * (pairOf A).card := by
          have : A.offDiag.card = ∑ e ∈ pairOf A, (A.offDiag.filter fun q => s(q.1, q.2) = e).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext ⟨a, b⟩; simp only [Finset.mem_biUnion, Finset.mem_filter, pairOf, Finset.mem_image, Finset.mem_offDiag]
              exact ⟨fun h => ⟨s(a, b), ⟨(a, b), h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro e1 _ e2 _ h12; exact Finset.disjoint_filter.mpr fun _ _ a b => h12 (a.symm.trans b)
          rw [this]
          have h2 : ∀ e ∈ pairOf A, (A.offDiag.filter fun q => s(q.1, q.2) = e).card = 2 := by
            intro e he; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
            have ⟨hu, hv, huv_ne⟩ := Finset.mem_offDiag.mp huv
            have heq : A.offDiag.filter (fun q => s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
              ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨hu, hv, huv_ne⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨hv, hu, huv_ne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        have ho : A.offDiag.card = s * (s - 1) := by
          rw [Finset.offDiag_card, hAs]
          cases s with
          | zero => simp
          | succ m => simp [Nat.succ_mul, Nat.mul_succ]
        omega
      rw [hmargin_disj (pairOf A) hsubP, show (pairOf A).card = s * (s - 1) / 2 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hchoose : ((Finset.univ.powerset.filter (fun A : Finset (Fin n) => A.card = s)).card : ℝ) ≤
        (n : ℝ) ^ s := by
      have h1 : (Finset.univ.powerset.filter (fun A : Finset (Fin n) => A.card = s)).card = Nat.choose n s := by
        rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      have hfac : (1 : ℝ) ≤ (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
      exact (Nat.choose_le_pow_div s n).trans ((div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg n) s) (by norm_num) hfac).trans_eq (div_one _))
    have h1p : (1 - p) ^ (s * (s - 1) / 2) ≤ (Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2))) ^ s := by
      have hex : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      have hpow : (1 - p) ^ (s * (s - 1) / 2) ≤ Real.exp (-p) ^ (s * (s - 1) / 2) :=
        pow_le_pow_left₀ (by linarith) hex _
      rw [← Real.exp_nat_mul] at hpow
      rw [← Real.exp_nat_mul]
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have heven : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
      have hevR : ((s * (s - 1) / 2 : ℕ) : ℝ) = ((s : ℝ) * ((s - 1 : ℕ) : ℝ)) / 2 := by
        have : (2 : ℝ) * ((s * (s - 1) / 2 : ℕ) : ℝ) = (s : ℝ) * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast heven
        linarith
      rw [hevR]; linarith
    have hs_pos : 1 ≤ s := by dsimp [s]; omega
    calc ((Finset.univ.powerset.filter (fun A : Finset (Fin n) => A.card = s)).card : ℝ) *
            (1 - p) ^ (s * (s - 1) / 2)
        ≤ (n : ℝ) ^ s * (Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2))) ^ s :=
          mul_le_mul hchoose h1p (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg n) _)
      _ = ((n : ℝ) * Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2))) ^ s := (mul_pow _ _ _).symm
      _ ≤ ((n : ℝ) * Real.exp (-(p * ((s - 1 : ℕ) : ℝ) / 2))) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) hs_pos
      _ < 1 / 2 := by rw [pow_one]; exact hind_lt
  have hex_good : ∃ E ∈ Pairs.powerset, (shortCycs E : ℝ) ≤ (n : ℝ) / 2 ∧ indepS E = 0 := by
    by_contra hno; push Not at hno
    have hge1 : ∀ E ∈ Pairs.powerset,
        (1 : ℝ) ≤ (shortCycs E : ℝ) / ((n : ℝ) / 2) + (indepS E : ℝ) := by
      intro E hE
      by_cases hc : (shortCycs E : ℝ) ≤ (n : ℝ) / 2
      · have hi : 1 ≤ indepS E := Nat.pos_of_ne_zero (hno E hE hc)
        have h1 : (1 : ℝ) ≤ (indepS E : ℝ) := Nat.one_le_cast.mpr hi
        have h2 : (0 : ℝ) ≤ (shortCycs E : ℝ) / ((n : ℝ) / 2) :=
          div_nonneg (Nat.cast_nonneg _) (by positivity)
        linarith
      · have h1 : (1 : ℝ) ≤ (shortCycs E : ℝ) / ((n : ℝ) / 2) :=
          (one_le_div (by positivity)).mpr (le_of_not_ge hc)
        have h2 : (0 : ℝ) ≤ (indepS E : ℝ) := Nat.cast_nonneg _
        linarith
    have hsum_ge1 : (1 : ℝ) ≤ ∑ E ∈ Pairs.powerset, w E * ((shortCycs E : ℝ) / ((n : ℝ) / 2) + (indepS E : ℝ)) := by
      rw [← hw_sum]
      exact Finset.sum_le_sum fun E hE => by
        simpa using mul_le_mul_of_nonneg_left (hge1 E hE) (hw_nonneg E hE)
    have hsum_lt1 : ∑ E ∈ Pairs.powerset, w E * ((shortCycs E : ℝ) / ((n : ℝ) / 2) + (indepS E : ℝ)) < 1 := by
      have : ∑ E ∈ Pairs.powerset, w E * ((shortCycs E : ℝ) / ((n : ℝ) / 2) + (indepS E : ℝ)) =
          (∑ E ∈ Pairs.powerset, w E * (shortCycs E : ℝ)) / ((n : ℝ) / 2) +
          ∑ E ∈ Pairs.powerset, w E * (indepS E : ℝ) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun E _ => by ring
      rw [this]
      have hdiv_lt : (∑ E ∈ Pairs.powerset, w E * (shortCycs E : ℝ)) / ((n : ℝ) / 2) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    linarith
  obtain ⟨E, _, hcycE, hindE⟩ := hex_good
  let G := graphOf E
  let D : Finset (Fin n) :=
    (Finset.Icc 3 k).attach.biUnion fun ⟨r, hr⟩ =>
      (Finset.univ.filter fun f : Fin r ↪ Fin n => cycEdges f ⊆ E).image fun f =>
        f ⟨0, by have := (Finset.mem_Icc.mp hr).1; omega⟩
  have hD_card : D.card ≤ shortCycs E := by
    let g (r : ℕ) : ℕ := (Finset.univ.filter fun f : Fin r ↪ Fin n => cycEdges f ⊆ E).card
    have h1 : D.card ≤ ∑ r ∈ (Finset.Icc 3 k).attach, g r.1 :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    have h2 : ∑ r ∈ (Finset.Icc 3 k).attach, g r.1 = ∑ r ∈ Finset.Icc 3 k, g r :=
      Finset.sum_attach (Finset.Icc 3 k) g
    exact h1.trans_eq h2
  let Hvert : Finset (Fin n) := Finset.univ \ D
  have hH_card : T * (3 + s) ≤ Fintype.card Hvert := by
    rw [Fintype.card_coe]
    have hD_le : (D.card : ℝ) ≤ (n : ℝ) / 2 := (Nat.cast_le.mpr hD_card).trans hcycE
    have hpart : Hvert.card + D.card = n := by
      simpa [Hvert] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    have hHR : (n : ℝ) / 2 ≤ (Hvert.card : ℝ) := by
      have : (Hvert.card : ℝ) + (D.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
      linarith
    have hTR : ((T * (3 + s) : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : ((2 * T * (3 + s) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hT_le
      push_cast at h1 ⊢; linarith
    exact_mod_cast hTR.trans hHR
  let H : SimpleGraph Hvert := G.induce (Hvert : Set (Fin n))
  have hHgirth : GirthGt H k := by
    rintro r hr3 hrk ⟨f, hf⟩
    let f' : Fin r ↪ Fin n := f.trans (Function.Embedding.subtype _)
    have hf'_sub : cycEdges f' ⊆ E := by
      intro e he
      simp only [cycEdges, show 0 < r by omega, ↓reduceDIte] at he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have hadj := hf i ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ (Or.inl rfl)
      exact (SimpleGraph.fromEdgeSet_adj (E : Set (Sym2 (Fin n)))).mp hadj |>.1
    have hmemD : f' ⟨0, by omega⟩ ∈ D := by
      refine Finset.mem_biUnion.mpr ⟨⟨r, Finset.mem_Icc.mpr ⟨hr3, hrk⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact Finset.mem_image.mpr ⟨f', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'_sub⟩, rfl⟩
    exact (Finset.mem_sdiff.mp (f ⟨0, by omega⟩).2).2 hmemD
  have hHncl3 : ¬ HasClique H 3 := by
    rintro ⟨f, hf⟩
    exact hHgirth 3 le_rfl hk ⟨f, fun i j h => hf i j (fun heq => by
      subst heq; have := i.isLt; omega)⟩
  have hHnin_s : ¬ HasIndep H s := by
    rintro ⟨f, hf⟩
    let A : Finset (Fin n) := Finset.univ.image fun i : Fin s => (f i).1
    have hAs : A.card = s := by
      rw [Finset.card_image_of_injective _ (fun i j h => f.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint (A.offDiag.image fun q => s(q.1, q.2)) E := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨hu, hv, huv_ne⟩ := Finset.mem_offDiag.mp huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => huv_ne (congrArg (fun x => (f x).1) h)
      exact hf i j hij ((SimpleGraph.fromEdgeSet_adj (E : Set (Sym2 (Fin n)))).mpr ⟨he2, huv_ne⟩)
    have hpos : 0 < indepS E := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAs, hdisj⟩⟩
    omega
  have hcard_ge : t * (3 + s) ≤ Fintype.card Hvert :=
    (Nat.mul_le_mul_right _ (le_max_left t 1)).trans hH_card
  rcases ht 3 s (by omega) (by dsimp [s]; omega) Hvert H hHgirth hcard_ge with hcl | hind
  · exact hHncl3 hcl
  · exact hHnin_s hind

private lemma exists_cycle_of_not_isAcyclic {m : ℕ} (H : SimpleGraph (Fin m)) (hn : ¬ H.IsAcyclic) :
    ∃ r : ℕ, 3 ≤ r ∧ r ≤ m ∧
      ∃ f : Fin r ↪ Fin m, ∀ i j : Fin r,
        (i.val + 1) % r = j.val ∨ (j.val + 1) % r = i.val → H.Adj (f i) (f j) := by
  classical
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hn
  obtain ⟨v, c, hc⟩ := hn
  let L := c.support.dropLast
  have hlen : L.length = c.length := by
    simp [L, List.length_dropLast, SimpleGraph.Walk.length_support]
  have hr3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : L.Nodup := by
    have ht : c.support.tail.Nodup := hc.support_nodup
    have hrot : c.support.dropLast.Perm c.support.tail := by
      have hne_t : c.support.tail ≠ [] := by
        have hls := c.length_support; intro h
        have hlen_t : c.support.tail.length = 0 := by simp [h]
        rw [List.length_tail, hls] at hlen_t; omega
      rw [← List.cons_head_tail c.support_ne_nil, List.dropLast_cons_of_ne_nil hne_t]
      have hlast : c.support.tail.getLast hne_t = c.support.head c.support_ne_nil := by
        rw [List.getLast_tail, SimpleGraph.Walk.getLast_support, SimpleGraph.Walk.head_support]
      have hsp := List.dropLast_append_getLast hne_t
      rw [hlast] at hsp
      conv_rhs => rw [← hsp]
      exact (List.perm_append_comm : (c.support.tail.dropLast ++ [c.support.head c.support_ne_nil]).Perm _).symm
    exact hrot.nodup_iff.mpr ht
  have hrm : c.length ≤ m := by
    have := hnodup.length_le_card; simpa [hlen] using this
  let f : Fin c.length ↪ Fin m :=
    ⟨fun i => L.get (i.cast hlen.symm), fun i j h => by
      have := hnodup.get_inj_iff.mp h
      exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  refine ⟨c.length, hr3, hrm, f, fun i j hij => ?_⟩
  have hstep : ∀ a : Fin c.length,
      H.Adj (f a) (f ⟨(a.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) := by
    intro a
    have hget : ∀ b : Fin c.length, f b = c.getVert b.val := fun b => by
      change L.get (b.cast hlen.symm) = c.getVert b.val
      rw [List.get_eq_getElem]
      dsimp [L]
      rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem c (le_of_lt b.isLt)]
    rw [hget a, hget ⟨(a.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩]
    by_cases hlast : a.val + 1 = c.length
    · simp only [hlast, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
      have := c.adj_getVert_succ a.isLt
      rw [hlast, SimpleGraph.Walk.getVert_length] at this
      exact this
    · dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]
      exact c.adj_getVert_succ a.isLt
  rcases hij with h | h
  · have : j = ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
    rw [this]; exact hstep i
  · have : i = ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
    rw [this]; exact (hstep j).symm

private lemma thm_onlyif (M : Finset (Σ m : ℕ, SimpleGraph (Fin m)))
    (hlin : HasLinearRamsey (fun G => ∀ H ∈ M, ¬ ContainsInduced G H.2)) :
    (∃ H ∈ M, IsP3Free H.2) ∧
    (∃ H ∈ M, IsP3Free H.2ᶜ) ∧
    (∃ H ∈ M, H.2.IsAcyclic) ∧
    (∃ H ∈ M, H.2ᶜ.IsAcyclic) := by
  have hno_p3 : ¬ (∀ H ∈ M, ¬ IsP3Free H.2) := by
    intro hall
    obtain ⟨k, hk⟩ := hlin
    let p := 2 * k + 2; let q := 2 * k + 2
    let G : SimpleGraph (Fin (q - 1) × Fin (p - 1)) :=
      { Adj := fun x y => x.1 = y.1 ∧ x.2 ≠ y.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩ }
    have hGforb : ∀ H ∈ M, ¬ ContainsInduced G H.2 := by
      intro H hH ⟨f, hf⟩
      apply hall H hH
      intro a b c hac hab hbc
      have h1 := (hf a b).mpr hab
      have h2 := (hf b c).mpr hbc
      exact (hf a c).mp ⟨h1.1.trans h2.1, fun h => hac (f.injective (Prod.ext (h1.1.trans h2.1) h))⟩
    have hcard : k * (p + q) ≤ Fintype.card (Fin (q - 1) × Fin (p - 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; dsimp [p, q]; nlinarith
    rcases hk p q (by dsimp [p]; omega) (by dsimp [q]; omega) _ G hGforb hcard with ⟨f, hf⟩ | ⟨f, hf⟩
    · have hinj : Function.Injective (fun i : Fin p => (f i).2) := fun i j h => by
        by_contra hij; exact (hf i j hij).2 h
      have := Fintype.card_le_of_injective _ hinj; simp at this; dsimp [p] at this; omega
    · have hinj : Function.Injective (fun i : Fin q => (f i).1) := fun i j h => by
        by_contra hij; exact hf i j hij ⟨h, fun h2 => hij (f.injective (Prod.ext h h2))⟩
      have := Fintype.card_le_of_injective _ hinj; simp at this; dsimp [q] at this; omega
  have hlin_c : HasLinearRamsey (fun G => ∀ H ∈ M, ¬ ContainsInduced G H.2ᶜ) := by
    obtain ⟨k, hk⟩ := hlin
    refine ⟨k, fun p q hp hq V _ G hG hcard => ?_⟩
    have hGc : ∀ H ∈ M, ¬ ContainsInduced Gᶜ H.2 := fun H hH ⟨f, hf⟩ =>
      hG H hH ⟨f, fun i j => by
        simp only [SimpleGraph.compl_adj]
        constructor
        · intro h; refine ⟨fun e => G.loopless.irrefl _ (e ▸ h), ?_⟩
          exact fun hH' => ((hf i j).mpr hH').2 h
        · intro ⟨hne, hn⟩
          by_contra hng
          exact hn ((hf i j).mp ⟨f.injective.ne hne, hng⟩)⟩
    rcases hk q p hq hp V Gᶜ hGc (by linarith) with h | h
    · exact Or.inr ((hasClique_compl_iff G q).mp h)
    · exact Or.inl ((hasIndep_compl_iff G p).mp h)
  have hno_cop3 : ¬ (∀ H ∈ M, ¬ IsP3Free H.2ᶜ) := by
    intro hall
    obtain ⟨k, hk⟩ := hlin_c
    let p := 2 * k + 2; let q := 2 * k + 2
    let G : SimpleGraph (Fin (q - 1) × Fin (p - 1)) :=
      { Adj := fun x y => x.1 = y.1 ∧ x.2 ≠ y.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩ }
    have hGforb : ∀ H ∈ M, ¬ ContainsInduced G H.2ᶜ := by
      intro H hH ⟨f, hf⟩
      apply hall H hH
      intro a b c hac hab hbc
      have h1 := (hf a b).mpr hab
      have h2 := (hf b c).mpr hbc
      exact (hf a c).mp ⟨h1.1.trans h2.1, fun h => hac (f.injective (Prod.ext (h1.1.trans h2.1) h))⟩
    have hcard : k * (p + q) ≤ Fintype.card (Fin (q - 1) × Fin (p - 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; dsimp [p, q]; nlinarith
    rcases hk p q (by dsimp [p]; omega) (by dsimp [q]; omega) _ G hGforb hcard with ⟨f, hf⟩ | ⟨f, hf⟩
    · have hinj : Function.Injective (fun i : Fin p => (f i).2) := fun i j h => by
        by_contra hij; exact (hf i j hij).2 h
      have := Fintype.card_le_of_injective _ hinj; simp at this; dsimp [p] at this; omega
    · have hinj : Function.Injective (fun i : Fin q => (f i).1) := fun i j h => by
        by_contra hij; exact hf i j hij ⟨h, fun h2 => hij (f.injective (Prod.ext h h2))⟩
      have := Fintype.card_le_of_injective _ hinj; simp at this; dsimp [q] at this; omega
  have hno_for : ∀ (M' : Finset (Σ m : ℕ, SimpleGraph (Fin m))),
      HasLinearRamsey (fun G => ∀ H ∈ M', ¬ ContainsInduced G H.2) →
      ∃ H ∈ M', H.2.IsAcyclic := by
    intro M' hlin'
    by_contra hall; push Not at hall
    let k : ℕ := max 3 (M'.sup Sigma.fst)
    apply lem_E k (le_max_left _ _)
    obtain ⟨t, ht⟩ := hlin'
    refine ⟨t, fun p q hp hq V _ G hG hcard => ht p q hp hq V G ?_ hcard⟩
    intro H hH ⟨f, hf⟩
    obtain ⟨r, hr3, hrm, g, hg⟩ := exists_cycle_of_not_isAcyclic H.2 (hall H hH)
    have hrk : r ≤ k := hrm.trans ((Finset.le_sup (f := Sigma.fst) hH).trans (le_max_right _ _))
    exact hG r hr3 hrk ⟨g.trans f, fun i j hij => (hf _ _).mpr (hg i j hij)⟩
  let Mc : Finset (Σ m : ℕ, SimpleGraph (Fin m)) := M.image fun ⟨m, H⟩ => ⟨m, Hᶜ⟩
  have hfor_c : ∃ H ∈ M, H.2ᶜ.IsAcyclic := by
    obtain ⟨⟨m, Hc⟩, hmem, hacyc⟩ := hno_for Mc (by
      obtain ⟨t, ht⟩ := hlin_c
      refine ⟨t, fun p q hp hq V _ G hG hcard => ht p q hp hq V G ?_ hcard⟩
      intro H hH
      exact hG ⟨H.1, H.2ᶜ⟩ (Finset.mem_image.mpr ⟨H, hH, rfl⟩))
    obtain ⟨⟨m', H⟩, hH, heq⟩ := Finset.mem_image.mp hmem
    cases heq
    exact ⟨⟨m, H⟩, hH, hacyc⟩
  exact ⟨by push Not at hno_p3; exact hno_p3,
         by push Not at hno_cop3; exact hno_cop3,
         hno_for M hlin, hfor_c⟩

end OMA.P_arxiv_1910_12109_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12109_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact @OMA.P_arxiv_1910_12109_c2.lem_k4_d
  · exact @OMA.P_arxiv_1910_12109_c2.lem_cd_bipartite
  · exact OMA.P_arxiv_1910_12109_c2.lem_finite_d
  · exact OMA.P_arxiv_1910_12109_c2.thm_diamond
  · exact @OMA.P_arxiv_1910_12109_c2.lem_k4
  · exact OMA.P_arxiv_1910_12109_c2.lem_finite
  · exact OMA.P_arxiv_1910_12109_c2.thm_2k2
  · exact ⟨OMA.P_arxiv_1910_12109_c2.lem_E, OMA.P_arxiv_1910_12109_c2.thm_onlyif⟩
