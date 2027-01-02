import OMAStatements.S_mo_282017

/-!
# A joint reduction of MathOverflow 282017

Work on one side of the diagonal only. The mean lower bound and the strict
upper bound already force the other strict bound. At equality of the indices
the conjectures instead give an identity. The proofs below also give
necessary conditions, independently audited small graphs and a growth test.
-/

namespace OMA.R_mo_282017_R2

open OMA.S_mo_282017 SimpleGraph Finset

-- Finite Ramsey and restriction arguments adapted from @winsid96,
-- reductions/mo-282017.R1.H3.R1.H1.R2.lean and proofs/mo-220910.lean.

section
lemma liftClique {α β : Type} {k : ℕ} {H : SimpleGraph α} {G : SimpleGraph β}
    (f : α ↪ β) (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    {S : Finset α} (hS : H.IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨?_, (Finset.card_map f).trans hS.card_eq⟩
  intro x hx y hy hxy
  change x ∈ S.map f at hx
  change y ∈ S.map f at hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hf a b (hS.isClique ha hb (fun e => hxy (congrArg f e)))

-- Restrict to an embedded set of vertices. A blue clique there would lift to one in Gᶜ.
lemma redInside {m n s t : ℕ} (h : Arrows s t m) (G : SimpleGraph (Fin n))
    (f : Fin m ↪ Fin n) (hb : Gᶜ.CliqueFree t) :
    ∃ S : Finset (Fin m), G.IsNClique s (S.map f) := by
  rcases h (G.comap f) with ⟨S, hS⟩ | ⟨S, hS⟩
  · exact ⟨S, liftClique (H := G.comap f) (G := G) f (fun _ _ e => e) hS⟩
  · exfalso
    refine hb (S.map f) (liftClique (H := (G.comap f)ᶜ) (G := Gᶜ) f ?_ hS)
    intro a b e
    obtain ⟨hne, hnot⟩ := ((G.comap f).compl_adj a b).mp e
    exact (G.compl_adj (f a) (f b)).mpr ⟨fun eq => hne (f.injective eq), hnot⟩

lemma arrowsOfContradiction {n s t : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree s → Gᶜ.CliqueFree t → False) :
    Arrows s t n := by
  intro G
  by_contra bad
  exact h G (fun S hS => bad (Or.inl ⟨S, hS⟩)) (fun S hS => bad (Or.inr ⟨S, hS⟩))

lemma swapColors {n s t : ℕ} (h : Arrows s t n) : Arrows t s n := by
  intro G
  have hg := h Gᶜ
  rw [compl_compl] at hg
  exact hg.symm

lemma two (n : ℕ) : Arrows 2 n n := by
  intro G
  by_cases h : ∃ a b, G.Adj a b
  · obtain ⟨a, b, e⟩ := h
    have hb : G.IsNClique 1 {b} := SimpleGraph.isNClique_singleton.mpr rfl
    left
    refine ⟨insert a {b}, hb.insert ?_⟩
    intro c hc
    have eq : c = b := Finset.mem_singleton.mp hc
    subst c
    exact e
  · right
    refine ⟨Finset.univ, ?_, Finset.card_fin n⟩
    intro a _ b _ hab
    exact (G.compl_adj a b).mpr ⟨hab, fun e => h ⟨a, b, e⟩⟩

lemma degreeBound {m n s t : ℕ} (h : Arrows s t m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.CliqueFree (s + 1)) (hb : Gᶜ.CliqueFree t) (v : Fin n) :
    G.degree v < m := by
  by_contra hbad
  have hcard : Fintype.card (Fin m) ≤ (G.neighborFinset v).card := by
    rw [Fintype.card_fin, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  obtain ⟨S, hS⟩ := redInside h G f hb
  refine hr (insert v (S.map f)) (hS.insert ?_)
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  exact (G.mem_neighborFinset v (f a)).mp (hf ⟨a, rfl⟩)

lemma degreeBounds {p q n s t : ℕ} (hp : Arrows s (t + 1) p) (hq : Arrows t (s + 1) q)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.CliqueFree (s + 1)) (hb : Gᶜ.CliqueFree (t + 1)) (v : Fin n) :
    G.degree v < p ∧ n - 1 - G.degree v < q := by
  have hrr : (Gᶜ)ᶜ.CliqueFree (s + 1) := by
    rw [compl_compl]
    exact hr
  have hblue := degreeBound hq Gᶜ hb hrr v
  rw [G.degree_compl v, Fintype.card_fin] at hblue
  exact ⟨degreeBound hp G hr hb v, hblue⟩

lemma step {p q n s t : ℕ} (hp : Arrows s (t + 1) p) (hq : Arrows t (s + 1) q)
    (hn : p + q ≤ n) (hn0 : 0 < n) : Arrows (s + 1) (t + 1) n := by
  classical
  apply arrowsOfContradiction
  intro G hr hb
  obtain ⟨h₁, h₂⟩ := degreeBounds hp hq G hr hb ⟨0, hn0⟩
  omega

theorem finite_ramsey {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : ∃ n, Arrows r s n := by
  induction r, hr using Nat.le_induction generalizing s with
  | base => exact ⟨s, two s⟩
  | succ r hr ih =>
    induction s, hs using Nat.le_induction with
    | base => exact ⟨r + 1, swapColors (two _)⟩
    | succ s hs jh =>
      obtain ⟨p, hp⟩ := ih (show 2 ≤ s + 1 by omega)
      obtain ⟨q, hq⟩ := jh
      exact ⟨p + q + 1, step hp (swapColors hq) (by omega) (by omega)⟩

end

section

/-- Restriction along any embedding preserves both prohibitions. -/
lemma restrict {α β : Type} {G : SimpleGraph β} {r s : ℕ}
    (f : α ↪ β) (hr : G.CliqueFree r) (hs : Gᶜ.CliqueFree s) :
    (G.comap f).CliqueFree r ∧ (G.comap f)ᶜ.CliqueFree s := by
  constructor
  · exact fun t ht => hr (t.map f) (liftClique (G := G) f (fun _ _ e => e) ht)
  · intro t ht
    apply hs (t.map f)
    refine liftClique f ?_ ht
    intro a b h
    obtain ⟨hne, hnot⟩ := ((G.comap f).compl_adj a b).mp h
    exact (G.compl_adj _ _).mpr ⟨fun eq => hne (f.injective eq), hnot⟩

theorem below_iff {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (V : Type) [Fintype V] :
    (Fintype.card V : ℤ) < R r s ↔
      ∃ G : SimpleGraph V, G.CliqueFree r ∧ Gᶜ.CliqueFree s := by
  let P := {n : ℕ | Arrows r s n}
  have hp : P.Nonempty := finite_ramsey hr hs
  change (Fintype.card V : ℤ) < (↑(sInf P) : ℤ) ↔ _
  rw [Nat.cast_lt]
  constructor
  · intro h
    by_contra hnone
    apply h.not_ge
    apply Nat.sInf_le
    apply arrowsOfContradiction
    intro G ha hb
    exact hnone ⟨_, restrict (Fintype.equivFin V).toEmbedding ha hb⟩
  · rintro ⟨G, ha, hb⟩
    by_contra! h
    let f : Fin (sInf P) ↪ V :=
      (Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding
    obtain ⟨hc, hd⟩ := restrict f ha hb
    have hm : Arrows r s (sInf P) := Nat.sInf_mem hp
    rcases hm (G.comap f) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hc t ht
    · exact hd t ht

theorem below_fin {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (n : ℕ) :
    (n : ℤ) < R r s ↔ ∃ G : SimpleGraph (Fin n), G.CliqueFree r ∧ Gᶜ.CliqueFree s := by
  simpa only [Fintype.card_fin] using below_iff hr hs (Fin n)

theorem left_le_R {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : (r : ℤ) ≤ R r s := by
  have hx : ((r - 1 : ℕ) : ℤ) < R r s := by
    apply (below_fin hr hs _).mpr
    refine ⟨⊤, cliqueFree_of_card_lt (by simp; omega), ?_⟩
    rw [compl_top]
    exact cliqueFree_bot hs
  omega

end

lemma symmR (a b : ℕ) : R a b = R b a := by
  unfold R
  congr 2
  ext n
  exact ⟨swapColors, swapColors⟩

lemma arrow_le {a b n : ℕ} (h : Arrows a b n) : R a b ≤ n :=
  Int.ofNat_le.mpr (Nat.sInf_le (s := {m : ℕ | Arrows a b m}) h)

theorem zero_row (n : ℕ) : R 0 n = 0 := by
  have h : Arrows 0 n 0 := fun G => Or.inl ⟨∅, by simp⟩
  have := arrow_le h
  unfold R at *
  omega

theorem one_row {n : ℕ} (hn : 1 ≤ n) : R 1 n = 1 := by
  have h : Arrows 1 n 1 := fun _ => Or.inl ⟨{0}, isNClique_singleton.mpr rfl⟩
  have hm : Arrows 1 n (sInf {m : ℕ | Arrows 1 n m}) := 
    Nat.sInf_mem (s := {m : ℕ | Arrows 1 n m}) ⟨1, h⟩
  have := arrow_le h
  rcases hm ⊥ with ⟨t,ht⟩ | ⟨t,ht⟩ <;>
    have hv := t.card_le_univ <;> rw [Fintype.card_fin, ht.card_eq] at hv <;>
    unfold R at * <;> omega

theorem two_row {n : ℕ} (hn : 1 ≤ n) : R 2 n = n := by
  by_cases h : n = 1
  · subst n
    rw [symmR, one_row (by decide)]
    rfl
  apply le_antisymm (arrow_le (two n))
  rw [symmR]
  exact left_le_R (by omega) le_rfl

lemma card_lt_free {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hf : G.CliqueFree k) {t : Finset V} (ht : G.IsClique t) : t.card < k := by
  by_contra! h
  exact hf.mono h t ⟨ht, rfl⟩

lemma no_tri {V : Type} {G : SimpleGraph V} (hf : G.CliqueFree 3)
    {x y z : V} (h : G.Adj x y) (k : G.Adj x z) (e : G.Adj y z) : False := by
  classical
  have h1 : G.IsNClique 1 {z} := isNClique_singleton.mpr rfl
  have h2 : G.IsNClique 2 (insert y {z}) := h1.insert (by simpa using e)
  exact hf _ (h2.insert (a := x) (by simp [h,k]))

lemma tri_free {V : Type} {G : SimpleGraph V}
    (h : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False) : G.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp ht.card_eq
  subst t
  exact h x y z (ht.isClique (by simp) (by simp) hxy)
    (ht.isClique (by simp) (by simp) hxz) (ht.isClique (by simp) (by simp) hyz)

/-- Add a path of length three from v to a second vertex with v's old
neighbourhood. A stable set using two new vertices can put v back. -/
lemma path_extension {V : Type} (G : SimpleGraph V) (v : V) {k : ℕ}
    (hr : G.CliqueFree 3) (hb : Gᶜ.CliqueFree k) :
    ∃ F : SimpleGraph (V ⊕ Fin 3), F.CliqueFree 3 ∧ Fᶜ.CliqueFree (k+1) := by
  classical
  let m (x : V) (i : Fin 3) := (i = 0 ∧ x = v) ∨ (i = 2 ∧ G.Adj v x)
  let p (i j : Fin 3) := (i = 1 ∧ j ≠ 1) ∨ (j = 1 ∧ i ≠ 1)
  let e : V ⊕ Fin 3 → V ⊕ Fin 3 → Prop
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => m x i
    | .inr i, .inl x => m x i
    | .inr i, .inr j => p i j
  have sym : Std.Symm e := by
    constructor
    rintro (x|i) (y|j) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    · exact Or.symm (show p i j from h)
  have irr : Std.Irrefl e := by
    constructor
    rintro (x|i)
    · exact G.loopless.irrefl x
    · simp [e,p]
  let F : SimpleGraph (V ⊕ Fin 3) := ⟨e, sym, irr⟩
  have twoOld (x y : V) (i : Fin 3) (a : m x i) (b : m y i) (c : G.Adj x y) : False := by
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,a⟩
    · simp [m] at b
      exact c.ne b.symm
    · simp [m] at b
      exact no_tri hr a b c
  have oneOld (x : V) (i j : Fin 3) (a : m x i) (b : m x j) (c : p i j) : False := by
    rcases c with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simp [m] at a
    · simp [m] at b
  refine ⟨F, tri_free ?_, ?_⟩
  · rintro (x|i) (y|j) (z|l) a b c
    · exact no_tri hr a b c
    · exact twoOld x y l b c a
    · exact twoOld x z j a c b
    · exact oneOld x j l a b c
    · exact twoOld y z i a b c
    · exact oneOld y i l a c b
    · exact oneOld z i j b c a
    · change p i j at a
      change p i l at b
      change p j l at c
      unfold p at *
      tauto

  · intro t ht
    have old : Gᶜ.IsClique (t.toLeft : Set V) := by
      intro x hx y hy hxy
      exact (G.compl_adj x y).mpr ⟨hxy,
        ((F.compl_adj _ _).mp (ht.isClique (mem_toLeft.mp hx) (mem_toLeft.mp hy)
          (fun h => hxy (Sum.inl.inj h)))).2⟩
    have ho := card_lt_free hb old
    have hc := t.card_toLeft_add_card_toRight
    rw [ht.card_eq] at hc
    have hnew (i j : Fin 3) (hi : i ∈ t.toRight) (hj : j ∈ t.toRight)
        (h : i ≠ j) : ¬ p i j :=
      ((F.compl_adj _ _).mp (ht.isClique (mem_toRight.mp hi) (mem_toRight.mp hj)
        (fun eq => h (Sum.inr.inj eq)))).2
    have h1 : 1 ∉ t.toRight := by
      intro h
      have sub : t.toRight ⊆ {1} := by
        intro j hj
        by_contra hn
        have hne : j ≠ 1 := fun e => hn (mem_singleton.mpr e)
        exact hnew j 1 hj h hne (Or.inr ⟨rfl,hne⟩)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    have eq : t.toRight = {0,2} := by
      apply eq_of_subset_of_card_le
      · intro i hi
        fin_cases i
        · simp
        · exact False.elim (h1 hi)
        · simp
      · rw [show ({0,2} : Finset (Fin 3)).card = 2 by decide]
        omega
    have miss (x : V) (hx : x ∈ t.toLeft) (i : Fin 3) (hi : i ∈ t.toRight) : ¬ m x i :=
      ((F.compl_adj _ _).mp (ht.isClique (mem_toLeft.mp hx) (mem_toRight.mp hi)
        (by simp))).2
    have he : t.toRight.card = 2 := by rw [eq]; decide
    have ht' : Gᶜ.IsNClique (k-1) t.toLeft := ⟨old, by omega⟩
    have hback := ht'.insert (a := v) (by
      intro x hx
      exact (G.compl_adj v x).mpr ⟨fun h => miss x hx 0 (by simp [eq]) (.inl ⟨rfl,h.symm⟩),
        fun h => miss x hx 2 (by simp [eq]) (.inr ⟨rfl,h⟩)⟩)
    exact hb _ (by rwa [show k-1+1=k by omega] at hback)

theorem three_gap {k : ℕ} (hk : 2 ≤ k) : R 3 k + 3 ≤ R 3 (k+1) := by
  have h := left_le_R (r := 3) (by decide) hk
  let n := (R 3 k - 1).toNat
  have hn : (n : ℤ) = R 3 k - 1 := by dsimp [n]; omega
  obtain ⟨G,hr,hb⟩ := (below_fin (r := 3) (by decide) hk n).mp (by omega)
  have a := (below_iff (r := 3) (s := k+1) (by decide) (by omega)
    (Fin n ⊕ Fin 3)).mpr (path_extension G ⟨0,by omega⟩ hr hb)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at a
  omega

theorem three_linear {k : ℕ} (hk : 2 ≤ k) : 3 * (k : ℤ) - 3 ≤ R 3 k := by
  induction k, hk using Nat.le_induction with
  | base => rw [symmR, two_row (by decide)]; norm_num
  | succ k hk ih => have := three_gap hk; omega

theorem boundary {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (h : r ≤ 3) :
    R (r-1) s + R r (s-1) < R r s + R (r-1) (s-1) ∧
    R (r-1) s + R r (s-1) ≤ 2 * (R r s - R (r-1) (s-1)) := by
  have a := one_row (n := s) (by omega)
  have b := one_row (n := s-1) (by omega)
  have c := two_row (n := s) (by omega)
  have d := two_row (n := s-1) (by omega)
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · norm_num only [Nat.reduceSub]
    omega
  norm_num only [Nat.reduceSub]
  by_cases he : s = 2
  · subst s
    norm_num only [Nat.reduceSub]
    rw [symmR 3 1, one_row (by decide), symmR 3 2, two_row (n := 3) (by decide), two_row (n := 1) (by decide)]
    omega
  have g := three_gap (k := s-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at g
  have := three_linear (k := s-1) (by omega)
  omega

lemma upper34 : Arrows 3 4 9 := by
  classical
  have a : Arrows 3 3 6 := step (two 3) (two 3) le_rfl (by decide)
  apply arrowsOfContradiction
  intro G hr hb
  have odd (v : Fin 9) : Odd (G.degree v) := by
    have := degreeBounds (two 4) a G hr hb v
    exact ⟨1,by omega⟩
  have e := G.even_card_odd_degree_vertices
  rw [filter_true_of_mem (fun v _ => odd v), card_fin] at e
  exact (by decide : ¬ Even 9) e

lemma upper44 : R 4 4 ≤ 18 :=
  arrow_le (n := 18) (step upper34 upper34 le_rfl (by decide))

lemma upper35 : R 3 5 ≤ 14 :=
  arrow_le (n := 14) (step (two 5) (swapColors upper34) (by decide) (by decide))

/-- Soundness of a clique search, always branching on the least vertex.
The second argument of the test is used only for pairs in increasing order. -/
lemma search_free {n : ℕ} (G : SimpleGraph (Fin n)) (e : ℕ → ℕ → Bool)
    (he : ∀ i j : Fin n, i < j → G.Adj i j → e i j = true) (k : ℕ)
    (pass : Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => false)
      (fun j prev xs => if xs.length < j+1 then true else xs.all fun i =>
        prev (xs.filter fun j => decide (i < j) && e i j)) k (List.range n) = true) :
    G.CliqueFree k := by
  let check := Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => false)
    (fun j prev xs => if xs.length < j+1 then true else xs.all fun i =>
      prev (xs.filter fun j => decide (i < j) && e i j))
  suffices h : ∀ l xs, check l xs = true → ∀ t, G.IsNClique l t →
      (∀ i ∈ t, (i : Fin n).val ∈ xs) → False from
    fun t ht => h k _ pass t ht (fun i _ => List.mem_range.mpr i.isLt)
  intro l
  induction l with
  | zero => intro _ h; contradiction
  | succ l ih =>
    intro xs good t ht sub
    have ne : t.Nonempty := card_pos.mp (by rw [ht.card_eq]; omega)
    let i := t.min' ne
    have hi : i ∈ t := min'_mem _ _
    have hs : (t.image Fin.val).card ≤ xs.length :=
      (card_le_card (show t.image Fin.val ⊆ xs.toFinset by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact List.mem_toFinset.mpr (sub i hi))).trans (List.toFinset_card_le xs)
    rw [card_image_of_injective _ Fin.val_injective, ht.card_eq] at hs
    change (if xs.length < l+1 then true else xs.all fun a => check l (xs.filter fun b => decide (a < b) && e a b)) = true at good
    rw [if_neg hs.not_gt] at good
    have go := List.all_eq_true.mp good _ (sub i hi)
    apply ih _ go (t.erase i) (ht.erase_of_mem hi)
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have lt : i < j := lt_of_le_of_ne (min'_le _ j hj) hne.symm
    exact List.mem_filter.mpr ⟨sub j hj, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true lt, he i j lt (ht.isClique hi hj lt.ne)⟩⟩

lemma graph_bound (n a b mask : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (red : Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => false)
      (fun j prev xs => if xs.length < j+1 then true else xs.all fun i => prev (xs.filter fun j =>
        decide (i < j) && mask.testBit (n*i+j))) a (List.range n) = true)
    (blue : Nat.rec (motive := fun _ => List ℕ → Bool) (fun _ => false)
      (fun j prev xs => if xs.length < j+1 then true else xs.all fun i => prev (xs.filter fun j =>
        decide (i < j) && !mask.testBit (n*i+j))) b (List.range n) = true) :
    (n : ℤ) < R a b := by
  let E (i j : Fin n) := i < j ∧ mask.testBit (n*i.val+j.val) = true
  let G := SimpleGraph.fromRel E
  apply (below_fin ha hb n).mpr
  refine ⟨G, search_free G (fun i j => mask.testBit (n*i+j)) ?_ a red,
    search_free Gᶜ (fun i j => !mask.testBit (n*i+j)) ?_ b blue⟩
  · intro i j lt hij
    rcases ((fromRel_adj E i j).mp hij).2 with h|h
    · exact h.2
    · exact False.elim (lt.asymm h.1)
  · intro i j lt hij
    cases h : mask.testBit (n*i.val+j.val) with
    | false => rfl
    | true =>
      exact False.elim (((G.compl_adj i j).mp hij).2
        ((fromRel_adj E i j).mpr ⟨lt.ne, .inl ⟨lt,h⟩⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower35 : 14 ≤ R 3 5 := by
  have h := graph_bound 13 3 5 45674713929892111351631942120945643285318766882 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower44 : 18 ≤ R 4 4 := by
  have h := graph_bound 17 4 4 3794318602327485314415086307999060081301448651439960918626584864971178726993273622 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

-- Exoo (2012), Table 1, https://doi.org/10.37236/2102
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower46 : 36 ≤ R 4 6 := by
  have h := graph_bound 35 4 6 122344654992815535136254491427263789008961395035118895606320268731118324912043096226712228864100716166631951987259608109271267637538151203381974559436387620538446989292585543719375217869601567597067195252256376383576702304509680559072837582021996803700444544770690036341949556069264277419824214123824964745438805640798351063365795744082646984469188 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

theorem exact34 : R 3 4 = 9 := by
  have ha := arrow_le upper34
  have hb := three_linear (k := 4) (by decide)
  omega

theorem exact35 : R 3 5 = 14 := le_antisymm upper35 lower35

theorem exact44 : R 4 4 = 18 := le_antisymm upper44 lower44

/-- The first remaining test is precisely the diagonal identity. -/
def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r → R r r = R (r-1) (r-1) + R (r-1) r

/-- The shortfall from the sum of the two preceding entries in the
previous row is an integer in this single interval. The cap is the
smaller of the order gap and the supermodularity constraint. -/
def H2 : Prop :=
  ∀ r s : ℕ, s < r → 4 ≤ s →
    let a := R (r-1) s
    let b := R r (s-1)
    let d := R (r-1) (s-1)
    let z := a + d - R r s
    1 ≤ z ∧ 2 * z ≤ min (a - b) (2 * (2 * d - b - 1))

theorem necessary (h : type_of% @OMA.S_mo_282017.main) : H1 ∧ H2 := by
  obtain ⟨strict,mean,band,diag⟩ := h
  constructor
  · intro r hr
    have m := mean r r (by omega) (by omega)
    rw [symmR r (r-1)] at m
    have := diag r hr
    omega
  · intro r s hsr hs
    have a := strict r s (by omega) (by omega)
    have b := mean r s (by omega) (by omega)
    have c := (band r s hsr hs).2
    dsimp only
    omega

theorem unpack (h : H2) {r s : ℕ} (hr : s < r) (hs : 4 ≤ s) :
    R (r-1) s + R r (s-1) < R r s + R (r-1) (s-1) ∧
    R (r-1) s + R r (s-1) ≤ 2 * (R r s - R (r-1) (s-1)) ∧
    R r (s-1) < R r s - R (r-1) (s-1) ∧
    R r s - R (r-1) (s-1) < R (r-1) s := by
  have e := h r s hr hs
  dsimp only at e
  omega

lemma diagonal_pair (d : H1) (u : H2) (r : ℕ) (hr : 4 ≤ r) :
    R (r-1) r + R r (r-1) < R r r + R (r-1) (r-1) ∧
    R (r-1) r + R r (r-1) ≤ 2 * (R r r - R (r-1) (r-1)) := by
  rw [symmR r (r-1)]
  by_cases e : r = 4
  · subst r
    norm_num only [Nat.reduceSub]
    have a := three_linear (k := 3) (by decide)
    have b : R 3 3 ≤ (↑(6 : ℕ) : ℤ) := arrow_le (step (two 3) (two 3) (n := 6) le_rfl (by decide))
    rw [exact34, exact44]
    omega
  have q := (unpack u (r := r) (s := r-1) (by omega) (by omega)).2.2.2
  rw [symmR r (r-1), symmR (r-1) (r-1-1)] at q
  have t : R (r-1-1) (r-1) ≤ R (r-1) (r-1) := by
    by_cases er : r = 5
    · subst r
      norm_num only [Nat.reduceSub]
      rw [exact34, exact44]
      decide
    have := d (r-1) (by omega)
    have := left_le_R (r := r-1-1) (s := r-1-1) (by omega) (by omega)
    omega
  rw [d r (by omega)]
  omega

lemma pair (d : H1) (u : H2) (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (le : s ≤ r) :
    R (r-1) s + R r (s-1) < R r s + R (r-1) (s-1) ∧
    R (r-1) s + R r (s-1) ≤ 2 * (R r s - R (r-1) (s-1)) := by
  by_cases h : s ≤ 3
  · have b := boundary hs hr h
    rw [symmR (s-1) r, symmR s (r-1), symmR s r, symmR (s-1) (r-1), add_comm] at b
    exact b
  rcases le.eq_or_lt with rfl|lt
  · exact diagonal_pair d u _ (by omega)
  obtain ⟨ha,hb,_⟩ := unpack u lt (by omega)
  exact ⟨ha,hb⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_282017.main := by
  intro d u
  have both (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
      R (r-1) s + R r (s-1) < R r s + R (r-1) (s-1) ∧
      R (r-1) s + R r (s-1) ≤ 2 * (R r s - R (r-1) (s-1)) := by
    rcases le_total s r with h|h
    · exact pair d u r s hr hs h
    have b := pair d u s r hs hr h
    rw [symmR (s-1) r, symmR s (r-1), symmR s r, symmR (s-1) (r-1), add_comm] at b
    exact b
  exact ⟨fun r s hr hs => (both r s hr hs).1,
    fun r s hr hs => (both r s hr hs).2,
    fun _ _ hr hs => (unpack u hr hs).2.2, fun r hr => (d r hr).le⟩

theorem equivalent : (type_of% @OMA.S_mo_282017.main) ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

/-- For a fixed sum of arguments, moving one step inward gains at
least two. In particular the centre is the maximum. -/
theorem inward (u : H2) {i j : ℕ} (hi : 3 ≤ i) (lt : i < j) :
    R i (j+1) + 2 ≤ R (i+1) j := by
  have h := (unpack u (r := j+1) (s := i+1) (by omega) (by omega)).2.2
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, symmR (j+1) i, symmR j (i+1)] at h
  omega

lemma central_left (u : H2) {n : ℕ} (k : ℕ) (hk : k+3 ≤ n) :
    R (n-k) (n+k) + 2*(k : ℤ) ≤ R n n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := inward u (i := n-(k+1)) (j := n+k) (by omega) (by omega)
    rw [show n-(k+1)+1=n-k by omega] at h
    have := ih (by omega)
    rw [← Nat.add_assoc n k 1]
    omega

theorem central (u : H2) {i j n : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) (sum : i+j = 2*n) :
    R i j ≤ R n n := by
  rcases le_total i j with h|h
  · have a := central_left u (n := n) (n-i) (by omega)
    rw [show n-(n-i)=i by omega, show n+(n-i)=j by omega] at a
    omega
  · rw [symmR]
    have a := central_left u (n := n) (n-j) (by omega)
    rw [show n-(n-j)=j by omega, show n+(n-j)=i by omega] at a
    omega

/-- Sum the mean inequality over the interior of a complete anti-diagonal.
The edge entries cover the two missing half-weights. -/
lemma sum_step (f : ℕ → ℕ → ℤ) (n : ℕ)
    (edge : f (n+1) 0 + f (n+1) (n+1) ≤ 2 * (f (n+2) 0 + f (n+2) (n+2)))
    (mid : ∀ i ≤ n, 2*f n i + f (n+1) i + f (n+1) (i+1) ≤ 2*f (n+2) (i+1)) :
    (∑ i ∈ range (n+1), f n i) + (∑ i ∈ range (n+2), f (n+1) i) ≤
      ∑ i ∈ range (n+3), f (n+2) i := by
  have h := sum_le_sum (s := range (n+1)) (fun i hi => mid i (by simpa using hi))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have e := sum_range_succ (f (n+1)) (n+1)
  have e' := sum_range_succ' (f (n+1)) (n+1)
  rw [sum_range_succ (f (n+2)) (n+2), sum_range_succ' (f (n+2)) (n+1)]
  linarith

theorem mass (d : H1) (u : H2) (n : ℕ) :
    6 * (Nat.fib (n+2) : ℤ) ≤ ∑ i ∈ range (n+1), R (i+3) (n-i+3) := by
  let f (m i : ℕ) := R (i+3) (m-i+3)
  change _ ≤ ∑ i ∈ range (n+1), f n i
  induction n using Nat.twoStepInduction with
  | zero =>
    have := three_linear (k := 3) (by decide)
    norm_num [f] at *
    omega
  | one =>
    norm_num [f, sum_range_succ, symmR 4 3, exact34]
  | more n ih jh =>
    have step : (∑ i ∈ range (n+1), f n i) + (∑ i ∈ range (n+2), f (n+1) i) ≤
        ∑ i ∈ range (n+3), f (n+2) i := by
      apply sum_step f n
      · simp only [f, Nat.sub_zero, Nat.sub_self, zero_add]
        rw [symmR (n+1+3) 3, symmR (n+2+3) 3]
        have a := three_gap (k := n+1+3) (by omega)
        rw [show n+1+3+1=n+2+3 by omega] at a
        have b := three_linear (k := n+1+3) (by omega)
        omega
      · intro i hi
        have q := (main d u).2.1 (i+1+3) (n+2-(i+1)+3) (by omega) (by omega)
        rw [show i+1+3-1=i+3 by omega, show n+2-(i+1)+3-1=n-i+3 by omega,
          show n+2-(i+1)+3=n+1-i+3 by omega] at q
        dsimp only [f]
        rw [show n+1-(i+1)=n-i by omega, show n+2-(i+1)=n+1-i by omega]
        omega
    rw [Nat.fib_add_two, Nat.cast_add]
    rw [mul_add]
    exact (add_le_add ih jh).trans step

theorem fibonacci_lower (d : H1) (u : H2) (n : ℕ) :
    6 * (Nat.fib (2*n+2) : ℤ) ≤ (2*(n : ℤ)+1) * R (n+3) (n+3) := by
  have b := sum_le_sum (s := range (2*n+1)) (fun i hi =>
    central u (i := i+3) (j := 2*n-i+3) (n := n+3) (by omega) (by omega)
      (by have := mem_range.mp hi; omega))
  rw [sum_const, card_range, nsmul_eq_mul] at b
  push_cast at b
  exact (mass d u (2*n)).trans b

/-- At distance one, the strict upper squeeze and diagonal identity act
as two consecutive Fibonacci steps, with a shift by one. -/
lemma next_upper (d : H1) (u : H2) (r : ℕ) (hr : 4 ≤ r) :
    R r (r+1) ≤ R r r - 1 + R (r-1) r ∧
    R (r+1) (r+1) = R r r + R r (r+1) := by
  have a := (unpack u (r := r+1) (s := r) (by omega) hr).2.2.2
  rw [Nat.add_sub_cancel, symmR (r+1) r, symmR r (r-1)] at a
  exact ⟨by omega, d (r+1) (by omega)⟩

theorem fibonacci_upper (d : H1) (u : H2) (n : ℕ) :
    R (n+5) (n+5) - 1 ≤ (R 4 5 + 17) * Nat.fib (2*n+1) + R 4 5 * Nat.fib (2*n) ∧
    R (n+5) (n+6) ≤ (R 4 5 + 17) * Nat.fib (2*n+2) + R 4 5 * Nat.fib (2*n+1) := by
  induction n with
  | zero =>
    have a := d 5 le_rfl
    have b := (next_upper d u 5 (by decide)).1
    norm_num [exact44] at a b ⊢
    omega
  | succ n ih =>
    have a := (next_upper d u (n+5) (by omega)).2
    have b := (next_upper d u (n+6) (by omega)).1
    rw [show n+6-1=n+5 by omega] at b
    rw [show 2*(n+1)=2*n+2 by omega]
    have h3 : Nat.fib (2*n+2+1) = Nat.fib (2*n+1) + Nat.fib (2*n+2) :=
      Nat.fib_add_two
    rw [Nat.fib_add_two (n := 2*n+2), h3, Nat.cast_add, Nat.cast_add]
    obtain ⟨p,q⟩ := ih
    simp only [Nat.fib_add_two (n := 2*n), Nat.cast_add] at q ⊢
    constructor <;> linarith!

/-- The first off-diagonal interval is only two integers wide. -/
theorem first_cell (u : H2) : 25 ≤ R 4 5 ∧ R 4 5 ≤ 26 := by
  have h := unpack u (r := 5) (s := 4) (by decide) (by decide)
  norm_num only [Nat.reduceSub] at h
  rw [symmR 5 4, symmR 5 3, symmR 4 3, exact34, exact35, exact44] at h
  omega

theorem first_diagonal (d : H1) (u : H2) :
    (R 4 5 = 25 ∧ R 5 5 = 43) ∨ (R 4 5 = 26 ∧ R 5 5 = 44) := by
  have a := d 5 le_rfl
  norm_num [exact44] at a
  have b := first_cell u
  omega

/-- The only external numerical input here is the upper half of the
McKay–Radziszowski theorem. It is stated as an explicit premise. -/
theorem small (d : H1) (u : H2) (cap : R 4 5 ≤ 25) :
    R 5 5 = 43 ∧ (36 ≤ R 4 6 ∧ R 4 6 ≤ 38) ∧
    (65 ≤ R 5 6 ∧ R 5 6 ≤ 67) ∧ (108 ≤ R 6 6 ∧ R 6 6 ≤ 110) := by
  have a := first_diagonal d u
  have b := (unpack u (r := 6) (s := 4) (by decide) (by decide)).2.2.2
  have c := unpack u (r := 6) (s := 5) (by decide) (by decide)
  have e := d 6 (by decide)
  norm_num only [Nat.reduceSub] at b c e
  rw [symmR 6 4, symmR 5 3, symmR 5 4, exact35] at b
  rw [symmR 6 4, symmR 6 5, symmR 5 4] at c
  have := lower46
  omega

theorem small_from_graph (h : type_of% @OMA.S_mo_282017.main) (cap : Arrows 4 5 25) :
    R 5 5 = 43 ∧ (36 ≤ R 4 6 ∧ R 4 6 ≤ 38) ∧
    (65 ≤ R 5 6 ∧ R 5 6 ≤ 67) ∧ (108 ≤ R 6 6 ∧ R 6 6 ≤ 110) :=
  small (necessary h).1 (necessary h).2 (arrow_le cap)

section Asymptotics

open Real Filter Topology

lemma fib_est (n : ℕ) :
    goldenRatio ^ n ≤ (Nat.fib (n+2) : ℝ) ∧ (Nat.fib n : ℝ) ≤ goldenRatio ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    norm_num
    exact ⟨goldenRatio_lt_two.le, one_lt_goldenRatio.le⟩
  | more n ih jh =>
    rw [Nat.fib_add_two (n := n+2), Nat.fib_add_two (n := n), Nat.cast_add, Nat.cast_add]
    have a := goldenRatio_pow_sub_goldenRatio_pow n
    obtain ⟨p,q⟩ := ih
    obtain ⟨s,t⟩ := jh
    rw [Nat.fib_add_two (n := n), Nat.cast_add] at p
    constructor <;> linarith!

lemma coarse_lower (d : H1) (u : H2) (n : ℕ) (hn : 3 ≤ n) :
    (goldenRatio ^ 2) ^ n ≤ (128 * (n : ℝ)) * R n n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k, ← pow_mul, show 2*(k+3)=2*k+6 by omega, pow_add]
  have a : 6 * (Nat.fib (2*k+2) : ℝ) ≤ (2*(k : ℝ)+1) * R (k+3) (k+3) := by
    exact_mod_cast fibonacci_lower d u k
  have b : goldenRatio ^ 6 ≤ 64 := by
    calc
      _ ≤ (2:ℝ)^6 := pow_le_pow_left₀ goldenRatio_pos.le goldenRatio_lt_two.le _
      _ = _ := by norm_num
  have h := (fib_est (2*k)).1
  have pos : 0 ≤ (R (k+3) (k+3) : ℝ) := by unfold R; positivity
  calc
    _ ≤ (Nat.fib (2*k+2) : ℝ) * 64 :=
      mul_le_mul h b (pow_nonneg goldenRatio_pos.le _) (by positivity)
    _ ≤ _ := by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) pos]

lemma coarse_upper (d : H1) (u : H2) (n : ℕ) (hn : 5 ≤ n) :
    (R n n : ℝ) ≤ 128 * (goldenRatio ^ 2) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 5 k, ← pow_mul]
  have q := (fibonacci_upper d u k).1
  have r := (first_cell u).2
  have b : R (k+5) (k+5) ≤ 43 * (Nat.fib (2*k+1) : ℤ) + 26 * Nat.fib (2*k) + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (Nat.cast_nonneg (α := ℤ) (Nat.fib (2*k+1))),
      mul_nonneg (sub_nonneg.mpr r) (Nat.cast_nonneg (α := ℤ) (Nat.fib (2*k)))]
  have c : (R (k+5) (k+5) : ℝ) ≤
      43 * (Nat.fib (2*k+1) : ℝ) + 26 * Nat.fib (2*k) + 1 := by exact_mod_cast b
  have le := one_lt_goldenRatio.le
  have a := (fib_est (2*k+1)).2.trans (pow_le_pow_right₀ le (show 2*k+1 ≤ 2*(k+5) by omega))
  have e := (fib_est (2*k)).2.trans (pow_le_pow_right₀ le (show 2*k ≤ 2*(k+5) by omega))
  linarith [one_le_pow₀ le (n := 2*(k+5))]

lemma log_squeeze (d : H1) (u : H2) (n : ℕ) (hn : 5 ≤ n) :
    log (goldenRatio ^ 2) - (log 128 / n + log n / n) ≤ log (R n n) / n ∧
    log (R n n) / n ≤ log (goldenRatio ^ 2) + log 128 / n := by
  have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have q : 0 < (R n n : ℝ) := lt_of_lt_of_le p (by
    exact_mod_cast left_le_R (r := n) (s := n) (by omega) (by omega))
  have g : 0 < goldenRatio ^ 2 := pow_pos goldenRatio_pos _
  have a := log_le_log (pow_pos g n) (coarse_lower d u n (by omega))
  have b := log_le_log q (coarse_upper d u n hn)
  rw [log_pow, log_mul (by positivity) q.ne', log_mul (by norm_num) p.ne'] at a
  rw [log_mul (by norm_num) (pow_pos g n).ne', log_pow] at b
  constructor
  · rw [le_div_iff₀ p, sub_mul, add_mul, div_mul_cancel₀ _ p.ne', div_mul_cancel₀ _ p.ne']
    linarith
  · rw [div_le_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne']
    linarith

/-- The diagonal exponential growth rate is a necessary consequence.
No small-number assumption is needed. -/
theorem diagonal_limit (h : type_of% @OMA.S_mo_282017.main) :
    Tendsto (fun n : ℕ => (R n n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (goldenRatio ^ 2)) := by
  obtain ⟨d,u⟩ := necessary h
  have c : Tendsto (fun n : ℕ => log 128 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have s : Tendsto (fun n : ℕ => log (R n n) / n) atTop (𝓝 (log (goldenRatio ^ 2))) := by
    have a := (tendsto_const_nhds (x := log (goldenRatio ^ 2))).sub (c.add l)
    have b := (tendsto_const_nhds (x := log (goldenRatio ^ 2))).add c
    rw [add_zero, sub_zero] at a
    rw [add_zero] at b
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    · filter_upwards [eventually_ge_atTop 5] with n hn using (log_squeeze d u n hn).1
    · filter_upwards [eventually_ge_atTop 5] with n hn using (log_squeeze d u n hn).2
  have t := s.rexp
  rw [exp_log (pow_pos goldenRatio_pos 2)] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 0 < R n n := by have := left_le_R hn hn; omega
  rw [Real.rpow_def_of_pos (by exact_mod_cast p : 0 < (R n n : ℝ)), mul_one_div]

end Asymptotics

-- Ramsey witnesses from B. McKay's combinatorial data, CC BY 4.0,
-- https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
-- Recoded from the first graphs in OMA reductions
-- RamseyNumbers.ramsey_number_three_{six,seven,eight}.R1 and proof
-- RamseyNumbers.ramsey_number_three_nine.R1.H1 (Kalbfleisch's graph).
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower36 : 18 ≤ R 3 6 := by
  have h := graph_bound 17 3 6 55214181405335697670648788955998886886703514196442975327046068311540224 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower37 : 23 ≤ R 3 7 := by
  have h := graph_bound 22 3 7 40347673584369931546196941342118369142501044696555478277841402706739616853134055035151587795365473528745824359406540800 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower38 : 28 ≤ R 3 8 := by
  have h := graph_bound 27 3 8 117573199601774319338429302389247562269096508617576515744326413818473117576288074830465859908922100838082065394171249489301397014360090262091956606800948059291102368030511293232049686698340901331170518032 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower39 : 36 ≤ R 3 9 := by
  have h := graph_bound 35 3 9 8407460672063354793979992114698696530737125316681372588053896364683696320514901848137135752597656535295386381479082803432153351348823647539428583785873564863224860321916753436922831675114830445104332638074015630651352561856313396078630277136141749375994446488751419165907485657493624795983882111303426042285025393828242634939801365574695804997003818871816702 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  omega

lemma mix (u : H2) (r s : ℕ) (lt : s < r) (hs : 4 ≤ s)
    {a b c x : ℤ} (ha : a ≤ R (r-1) s) (hb : b ≤ R r (s-1))
    (hc : c ≤ R (r-1) (s-1)) (test : 2*x ≤ 2*c + a + b + 1) : x ≤ R r s := by
  have := (unpack u lt hs).2.1
  omega

lemma diagonal_mix (d : H1) (r : ℕ) (hr : 5 ≤ r)
    {a b : ℤ} (ha : a ≤ R (r-1) (r-1)) (hb : b ≤ R r (r-1)) : a+b ≤ R r r := by
  rw [d r hr, symmR (r-1) r]
  exact add_le_add ha hb

/-- All triangle seeds are witnessed internally. The lower predictions do
not require the upper bound on R(4,5). -/
theorem later_lower (d : H1) (u : H2) :
    108 ≤ R 6 6 ∧ 274 ≤ R 7 7 ∧ 697 ≤ R 8 8 ∧ 1776 ≤ R 9 9 ∧ 4532 ≤ R 10 10 := by
  have b44 := lower44
  have b54 : 25 ≤ R 5 4 := by rw [symmR]; exact (first_cell u).1
  have b64 : 36 ≤ R 6 4 := by rw [symmR]; exact lower46
  have b63 : 18 ≤ R 6 3 := by rw [symmR]; exact lower36
  have b73 : 23 ≤ R 7 3 := by rw [symmR]; exact lower37
  have b83 : 28 ≤ R 8 3 := by rw [symmR]; exact lower38
  have b93 : 36 ≤ R 9 3 := by rw [symmR]; exact lower39
  have b103 : 39 ≤ R 10 3 := by rw [symmR]; exact by have := three_gap (k := 9) (by decide); norm_num at this; have := lower39; omega
  have b55 : 43 ≤ R 5 5 :=
    diagonal_mix d 5 (by decide) b44 b54
  have b65 : 65 ≤ R 6 5 :=
    mix u 6 5 (by decide) (by decide) b55 b64 b54 (by decide)
  have b66 : 108 ≤ R 6 6 :=
    diagonal_mix d 6 (by decide) b55 b65
  have b74 : 48 ≤ R 7 4 :=
    mix u 7 4 (by decide) (by decide) b64 b73 b63 (by decide)
  have b75 : 93 ≤ R 7 5 :=
    mix u 7 5 (by decide) (by decide) b65 b74 b64 (by decide)
  have b76 : 166 ≤ R 7 6 :=
    mix u 7 6 (by decide) (by decide) b66 b75 b65 (by decide)
  have b77 : 274 ≤ R 7 7 :=
    diagonal_mix d 7 (by decide) b66 b76
  have b84 : 61 ≤ R 8 4 :=
    mix u 8 4 (by decide) (by decide) b74 b83 b73 (by decide)
  have b85 : 125 ≤ R 8 5 :=
    mix u 8 5 (by decide) (by decide) b75 b84 b74 (by decide)
  have b86 : 239 ≤ R 8 6 :=
    mix u 8 6 (by decide) (by decide) b76 b85 b75 (by decide)
  have b87 : 423 ≤ R 8 7 :=
    mix u 8 7 (by decide) (by decide) b77 b86 b76 (by decide)
  have b88 : 697 ≤ R 8 8 :=
    diagonal_mix d 8 (by decide) b77 b87
  have b94 : 77 ≤ R 9 4 :=
    mix u 9 4 (by decide) (by decide) b84 b93 b83 (by decide)
  have b95 : 162 ≤ R 9 5 :=
    mix u 9 5 (by decide) (by decide) b85 b94 b84 (by decide)
  have b96 : 326 ≤ R 9 6 :=
    mix u 9 6 (by decide) (by decide) b86 b95 b85 (by decide)
  have b97 : 614 ≤ R 9 7 :=
    mix u 9 7 (by decide) (by decide) b87 b96 b86 (by decide)
  have b98 : 1079 ≤ R 9 8 :=
    mix u 9 8 (by decide) (by decide) b88 b97 b87 (by decide)
  have b99 : 1776 ≤ R 9 9 :=
    diagonal_mix d 9 (by decide) b88 b98
  have b104 : 94 ≤ R 10 4 :=
    mix u 10 4 (by decide) (by decide) b94 b103 b93 (by decide)
  have b105 : 205 ≤ R 10 5 :=
    mix u 10 5 (by decide) (by decide) b95 b104 b94 (by decide)
  have b106 : 428 ≤ R 10 6 :=
    mix u 10 6 (by decide) (by decide) b96 b105 b95 (by decide)
  have b107 : 847 ≤ R 10 7 :=
    mix u 10 7 (by decide) (by decide) b97 b106 b96 (by decide)
  have b108 : 1577 ≤ R 10 8 :=
    mix u 10 8 (by decide) (by decide) b98 b107 b97 (by decide)
  have b109 : 2756 ≤ R 10 9 :=
    mix u 10 9 (by decide) (by decide) b99 b108 b98 (by decide)
  have b1010 : 4532 ≤ R 10 10 :=
    diagonal_mix d 10 (by decide) b99 b109
  exact ⟨b66,b77,b88,b99,b1010⟩

/-- From the upper seed alone, without using any upper bound on the
third row past R(3,5). -/
theorem later_upper (d : H1) (u : H2) (cap : R 4 5 ≤ 25) :
    R 7 7 ≤ 286 ∧ R 8 8 ≤ 747 ∧ R 9 9 ≤ 1954 ∧ R 10 10 ≤ 5114 := by
  have a := (fibonacci_upper d u 2).1
  have b := (fibonacci_upper d u 3).1
  have c := (fibonacci_upper d u 4).1
  have e := (fibonacci_upper d u 5).1
  norm_num at a b c e
  omega

/-- A graph-only disproof criterion, even without an upper seed at (4,5).
For instance, a (6,6)-graph on 110 vertices suffices in the first branch. -/
theorem disproof_test (failure :
    (Arrows 4 5 25 ∧ (¬ Arrows 5 5 43 ∨ ¬ Arrows 4 6 38 ∨ ¬ Arrows 5 6 67 ∨
      ¬ Arrows 6 6 110 ∨ ¬ Arrows 7 7 286 ∨ ¬ Arrows 8 8 747 ∨ ¬ Arrows 9 9 1954 ∨
      ¬ Arrows 10 10 5114)) ∨
    Arrows 6 6 107 ∨ Arrows 7 7 273 ∨ Arrows 8 8 696 ∨ Arrows 9 9 1775 ∨
    Arrows 10 10 4531) : ¬ (type_of% @OMA.S_mo_282017.main) := by
  intro target
  obtain ⟨d,u⟩ := necessary target
  have lo := later_lower d u
  have gt {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (bad : ¬ Arrows r s n) :
      (n : ℤ) < R r s := by
    apply (below_fin hr hs n).mpr
    by_contra fail
    exact bad (arrowsOfContradiction (fun G a b => fail ⟨G,a,b⟩))
  rcases failure with ⟨cap,bad⟩|rest
  · have a := small_from_graph target cap
    have b := later_upper d u (arrow_le cap)
    rcases bad with h|h|h|h|h|h|h|h <;> have := gt (by decide) (by decide) h <;> omega
  · rcases rest with h|h|h|h|h <;> have := arrow_le h <;> omega

lemma triangle_square (r : ℕ) (hr : 2 ≤ r) : Arrows r 3 (r*r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact step (p := 1) (q := 2) (s := 1) (t := 2)
      (fun _ => .inl ⟨{0}, isNClique_singleton.mpr rfl⟩)
      (two 2) (by decide) (by decide)
  | succ r hr ih => exact step ih (two (r+1)) (by nlinarith) (by positivity)

open Real in
/-- A family of upper bounds on every ray. Take x=y=φ up to aspect ratio
φ². Beyond that ratio take y=r/s−1 and x=1+1/y. The polynomial factor
covers all possible entry points at the triangle row. -/
theorem ray_upper (d : H1) (u : H2) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (stepXY : y + 1 ≤ x*y) (baseXY : goldenRatio^2 ≤ x*y)
    {r s : ℕ} (hs : 3 ≤ s) (hr : s ≤ r) :
    (R r s : ℝ) ≤ 128 * (r : ℝ)^2 * (x^r * y^s) := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    have scale : (1 : ℝ) ≤ (↑(r+1) : ℝ)^2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have pw : 1 ≤ x^(r+1)*y^s := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hx) (one_le_pow₀ hy)
    by_cases e : s = 3
    · subst s
      have a : (R (r+1) 3 : ℝ) ≤ (↑(r+1) : ℝ)^2 := by
        rw [sq]
        exact_mod_cast arrow_le (triangle_square (r+1) (by omega))
      exact a.trans (le_trans (by linarith : (↑(r+1) : ℝ)^2 ≤ 128 * (↑(r+1) : ℝ)^2)
        (le_mul_of_one_le_right (by positivity) pw))
    rcases hr.eq_or_lt with eq|lt
    · subst s
      by_cases er : r+1 = 4
      · rw [er, exact44]
        rw [er] at pw
        norm_num
        linarith
      have a := coarse_upper d u (r+1) (by omega)
      rw [← mul_pow]
      exact a.trans (mul_le_mul (le_mul_of_one_le_right (by norm_num) scale)
        (pow_le_pow_left₀ (sq_nonneg _) baseXY _) (by positivity) (by positivity))
    · have a := (unpack u lt (by omega)).2.2.2
      rw [Nat.add_sub_cancel] at a
      have b : (R (r+1) s : ℝ) ≤ (R r s : ℝ) + R r (s-1) := by
        exact_mod_cast (show R (r+1) s ≤ R r s + R r (s-1) by omega)
      apply b.trans
      apply (add_le_add (ih (s := s) hs (by omega)) (ih (s := s-1) (by omega) (by omega))).trans
      rw [← mul_add, ← mul_add, pow_succ x, show y^s = y^(s-1)*y by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      · nlinarith [mul_le_mul_of_nonneg_left stepXY
          (show 0 ≤ x^r * y^(s-1) by positivity)]

/-- The fourth-column oscillation test. The upper end saves the
entire latest triangular increment plus one from the Pascal estimate. -/
theorem fourth_column (u : H2) {r : ℕ} (hr : 5 ≤ r) :
    R r 3 - R (r-1) 3 + 1 ≤ R r 4 - R (r-1) 4 ∧
    R r 4 - R (r-1) 4 ≤ R (r-1) 3 - 1 ∧
    R r 3 + 2 ≤ R (r-1) 4 := by
  have h := unpack u (r := r) (s := 4) hr le_rfl
  norm_num only [Nat.reduceSub] at h
  omega

/-- This is why the catalogue starts the first quantifier at two. -/
theorem degenerate (s : ℕ) (hs : 2 ≤ s) :
    ¬ (R 0 s + R 1 (s-1) < R 1 s + R 0 (s-1)) ∧
    R 0 s + R 1 (s-1) ≤ 2 * (R 1 s - R 0 (s-1)) := by
  rw [zero_row, zero_row, one_row (by omega), one_row (by omega)]
  decide

/-- This weaker list of upper bounds can be used even without importing
the computational theorem at (4,5). -/
theorem seed_free_upper (h : type_of% @OMA.S_mo_282017.main) :
    R 5 5 ≤ 44 ∧ R 4 6 ≤ 39 ∧ R 5 6 ≤ 69 ∧ R 6 6 ≤ 113 ∧
    R 7 7 ≤ 294 ∧ R 8 8 ≤ 768 ∧ R 9 9 ≤ 2009 ∧ R 10 10 ≤ 5258 := by
  obtain ⟨d,u⟩ := necessary h
  have a := (first_cell u).2
  have b := (unpack u (r := 6) (s := 4) (by decide) (by decide)).2.2.2
  norm_num only [Nat.reduceSub] at b
  rw [symmR 6 4, symmR 5 3, symmR 5 4, exact35] at b
  have c := fibonacci_upper d u 0
  have e := (fibonacci_upper d u 1).1
  have f := (fibonacci_upper d u 2).1
  have g := (fibonacci_upper d u 3).1
  have i := (fibonacci_upper d u 4).1
  have j := (fibonacci_upper d u 5).1
  norm_num at c e f g i j
  omega

end OMA.R_mo_282017_R2
