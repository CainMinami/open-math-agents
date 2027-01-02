import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly

/-!
# Two-page bounds and the remaining redrawing problem

Place vertices at distinct integer abscissas. On each page the arcs are
translates of the same parabola. Equal heights force alternation of the
endpoints and determine the abscissa uniquely. Thus even a multiple point
costs at most one crossing per alternating pair, with both orders counted.

A cyclic sum rule gives budgets 1, 3, 9, 18, 36, 60 on five through ten
vertices. This settles the positive case through five vertices outright.
The first leaf asks for the finite averaging lemma that discounts missing
edges. Below the discounted budget the second leaf asks for a strict
improvement of a pair-optimal drawing with a repeated intersection.
-/

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1_H1_R1

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private noncomputable def xy (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

private noncomputable def height (a b x : ℝ) : ℝ := (x - a) * (b - x)

private noncomputable def side (k : Bool) (y : ℝ) : ℝ := if k then y else -y

private noncomputable def along (a b : ℝ) (t : unitInterval) : ℝ :=
  a + (t : ℝ) * (b - a)

private lemma xy_continuous (f g : unitInterval → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => xy (f t) (g t)) := by
  have hv : Continuous (fun t => ![f t, g t]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hv

private noncomputable def bow (a b : ℝ) (k : Bool) : Path (xy a 0) (xy b 0) where
  toFun t := xy (along a b t) (side k (height a b (along a b t)))
  continuous_toFun := by
    refine xy_continuous (along a b) (fun t => side k (height a b (along a b t))) ?_ ?_
    · unfold along
      fun_prop
    · cases k <;> simp [side, height, along] <;> fun_prop
  source' := by simp [along, height, side]
  target' := by
    have h : along a b 1 = b := by
      change a + (1 : ℝ) * (b - a) = b
      ring
    simp [h, height, side]

private lemma bow_injective {a b : ℝ} (h : a ≠ b) (k : Bool) :
    Function.Injective (bow a b k) := by
  intro t u he
  have hx : a + (t : ℝ) * (b - a) = a + (u : ℝ) * (b - a) :=
    congrArg (fun p : P => p 0) he
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr h.symm) (add_left_cancel hx))

private lemma bow_reverse (a b : ℝ) (k : Bool) : bow b a k = (bow a b k).symm := by
  apply Path.ext
  funext t
  change xy (along b a t) (side k (height b a (along b a t))) =
    xy (along a b (unitInterval.symm t)) (side k (height a b (along a b (unitInterval.symm t))))
  have hx : along a b (unitInterval.symm t) = along b a t := by
    unfold along
    rw [unitInterval.coe_symm_eq]
    ring
  rw [hx, show height b a (along b a t) = height a b (along b a t) by unfold height; ring]

private lemma along_between {a b : ℝ} (h : a ≠ b) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (a < along a b t ∧ along a b t < b) ∨ (b < along a b t ∧ along a b t < a) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  unfold along
  rcases lt_or_gt_of_ne h with hab | hba
  · have h₀ := mul_pos ht₀ (sub_pos.mpr hab)
    have h₁ := mul_lt_mul_of_pos_right ht₁ (sub_pos.mpr hab)
    left
    constructor <;> linarith
  · have h₀ := mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr hba)
    have h₁ := mul_lt_mul_of_neg_right ht₁ (sub_neg.mpr hba)
    right
    constructor <;> linarith

private lemma rank_ne {r : V → ℕ} (hr : Function.Injective r) (d : G.Dart) :
    (r d.fst : ℝ) ≠ (r d.snd : ℝ) := by
  exact_mod_cast hr.ne d.fst_ne_snd

private noncomputable def book (G : SimpleGraph V) (r : V → ℕ) (hr : Function.Injective r)
    (s : ℕ → Bool) : Drawing G where
  pos v := xy (r v) 0
  pos_inj := by
    intro v w he
    have h : (r v : ℝ) = (r w : ℝ) := congrArg (fun p : P => p 0) he
    exact hr (by exact_mod_cast h)
  arc d := bow (r d.fst) (r d.snd) (s (r d.fst + r d.snd))
  arc_inj d := bow_injective (rank_ne hr d) _
  arc_symm d := by
    change bow (r d.snd) (r d.fst) (s (r d.snd + r d.fst)) = _
    rw [Nat.add_comm (r d.snd), bow_reverse]
  arc_avoids := by
    rintro d t ht ⟨v, hv⟩
    let x := along (r d.fst) (r d.snd) t
    have hy : (0 : ℝ) = side (s (r d.fst + r d.snd)) (height (r d.fst) (r d.snd) x) :=
      congrArg (fun p : P => p 1) hv
    have hp : 0 < height (r d.fst) (r d.snd) x := by
      rcases along_between (rank_ne hr d) ht with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)
    unfold side at hy
    split at hy <;> linarith

private def onBow (r : V → ℕ) (s : ℕ → Bool) (a c : V) (p : P) : Prop :=
  (r a : ℝ) < p 0 ∧ p 0 < (r c : ℝ) ∧
    p = xy (p 0) (side (s (r a + r c)) (height (r a) (r c) (p 0)))

private lemma inner_book {r : V → ℕ} {hr : Function.Injective r} {s : ℕ → Bool}
    {e : Sym2 V} {p : P} (h : p ∈ (book G r hr s).inner e) :
    ∃ a c, G.Adj a c ∧ e = s(a, c) ∧ onBow r s a c p := by
  obtain ⟨d, hd⟩ := mem_iUnion.mp h
  obtain ⟨he, ht⟩ := mem_iUnion.mp hd
  obtain ⟨t, ht, rfl⟩ := ht
  rcases along_between (rank_ne hr d) ht with ⟨ha, hc⟩ | ⟨hc, ha⟩
  · exact ⟨d.fst, d.snd, d.adj, he.symm, ha, hc, rfl⟩
  · refine ⟨d.snd, d.fst, d.adj.symm, he.symm.trans Sym2.eq_swap, hc, ha, ?_⟩
    rw [Nat.add_comm (r d.snd), show ∀ x, height (r d.snd) (r d.fst) x =
      height (r d.fst) (r d.snd) x by intro x; unfold height; ring] <;> rfl

private lemma same_page {k l : Bool} {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (he : side k y = side l z) : k = l ∧ y = z := by
  cases k <;> cases l <;> simp [side] at he ⊢ <;> linarith

private lemma meet_heights {r : V → ℕ} {s : ℕ → Bool} {a b c d : V} {p : P}
    (ha : onBow r s a c p) (hb : onBow r s b d p) :
    s (r a + r c) = s (r b + r d) ∧
      height (r a) (r c) (p 0) = height (r b) (r d) (p 0) := by
  apply same_page
  · exact mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr ha.2.1)
  · exact mul_pos (sub_pos.mpr hb.1) (sub_pos.mpr hb.2.1)
  · exact congrArg (fun q : P => q 1) (ha.2.2.symm.trans hb.2.2)

private lemma interleave {a b c d x : ℝ} (hab : a < b) (hbx : b < x) (hxc : x < c)
    (he : height a c x = height b d x) :
    c < d ∧ x = (a * c - b * d) / (a + c - (b + d)) := by
  unfold height at he
  have hcd : c < d := by
    by_contra! h
    have hlt : (x - b) * (d - x) < (x - a) * (c - x) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith) (by linarith)
        (by linarith) (by linarith)
    exact hlt.ne he.symm
  refine ⟨hcd, (eq_div_iff (by linarith : a + c - (b + d) ≠ 0)).mpr ?_⟩
  linarith

private def slots (r : V → ℕ) (s : ℕ → Bool) : Set (V × V × V × V) :=
  {q | r q.1 < r q.2.1 ∧ r q.2.1 < r q.2.2.1 ∧ r q.2.2.1 < r q.2.2.2 ∧
    s (r q.1 + r q.2.2.1) = s (r q.2.1 + r q.2.2.2)}

private def live (G : SimpleGraph V) (r : V → ℕ) (s : ℕ → Bool) : Set (V × V × V × V) :=
  {q | q ∈ slots r s ∧ G.Adj q.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2}

private noncomputable def event (r : V → ℕ) (s : ℕ → Bool) (q : V × V × V × V) :
    Sym2 V × Sym2 V × P :=
  let (a, b, c, d) := q
  let x := ((r a : ℝ) * r c - (r b : ℝ) * r d) /
    ((r a : ℝ) + r c - ((r b : ℝ) + r d))
  (s(a, c), s(b, d), xy x (side (s (r a + r c)) (height (r a) (r c) x)))

private lemma event_mem {r : V → ℕ} {s : ℕ → Bool} {a b c d : V} {p : P}
    (hac : G.Adj a c) (hbd : G.Adj b d) (ha : onBow r s a c p) (hb : onBow r s b d p)
    (hab : r a < r b) :
    (s(a, c), s(b, d), p) ∈ event r s '' live G r s := by
  obtain ⟨hs, he⟩ := meet_heights ha hb
  have hab' : (r a : ℝ) < r b := by exact_mod_cast hab
  obtain ⟨hcd, hx⟩ := interleave hab' hb.1 ha.2.1 he
  have hbc := hb.1.trans ha.2.1
  refine ⟨(a, b, c, d), ⟨⟨hab, ?_, ?_, hs⟩, hac, hbd⟩, ?_⟩
  · exact_mod_cast hbc
  · exact_mod_cast hcd
  · have hp := ha.2.2
    rw [hx] at hp
    exact congrArg (fun z : P => (s(a, c), s(b, d), z)) hp.symm

private def flipEvent (w : Sym2 V × Sym2 V × P) : Sym2 V × Sym2 V × P :=
  (w.2.1, w.1, w.2.2)

private lemma book_bound [Fintype V] (G : SimpleGraph V) (r : V → ℕ)
    (hr : Function.Injective r) (s : ℕ → Bool) : cr G ≤ (live G r s).ncard := by
  let D := book G r hr s
  let A := event r s '' live G r s
  have hf : A.Finite := (Set.toFinite (live G r s)).image (event r s)
  have hu := hf.union (hf.image flipEvent)
  have sub : D.crossings ⊆ A ∪ flipEvent '' A := by
    rintro ⟨e, f, p⟩ ⟨_, _, hne, he, hfm⟩
    change p ∈ (book G r hr s).inner e at he
    change p ∈ (book G r hr s).inner f at hfm
    obtain ⟨a, c, hac, rfl, ha⟩ := inner_book he
    obtain ⟨b, d, hbd, rfl, hb⟩ := inner_book hfm
    rcases lt_trichotomy (r a) (r b) with hab | hab | hba
    · exact Or.inl (event_mem hac hbd ha hb hab)
    · obtain rfl := hr hab
      have heq := (meet_heights ha hb).2
      unfold height at heq
      have hcd := mul_left_cancel₀ (sub_ne_zero.mpr ha.1.ne') heq
      have hrd : (r c : ℝ) = r d := by linarith
      have h : c = d := hr (by exact_mod_cast hrd)
      subst d
      exact (hne rfl).elim
    · exact Or.inr ⟨_, event_mem hbd hac hb ha hba, rfl⟩
  have hg : D.Good := hu.subset sub
  have hc : cr G ≤ D.crossings.ncard / 2 := Nat.sInf_le ⟨D, hg, rfl⟩
  have h₁ := Set.ncard_le_ncard sub hu
  have h₂ := Set.ncard_union_le A (flipEvent '' A)
  have h₃ : (flipEvent '' A).ncard ≤ A.ncard := Set.ncard_image_le hf
  have h₄ : A.ncard ≤ (live G r s).ncard := Set.ncard_image_le
    (Set.toFinite (live G r s))
  omega

private def page (n i : ℕ) : Bool := decide (i % n < (n + 1) / 2)

private def catalogue (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun d =>
    (List.range d).flatMap fun c =>
      (List.range c).flatMap fun b =>
        ((List.range b).filter fun a => page n (a + c) == page n (b + d)).map
          fun a => (a, b, c, d)

private def budget (n : ℕ) : ℕ :=
  (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4

private lemma catalogue_length (n : ℕ) (hn : n ≤ 10) :
    (catalogue n).length = budget n := by
  interval_cases n <;> decide +kernel

private lemma slots_bound [Fintype V] (r : V → ℕ) (hr : Function.Injective r)
    (n : ℕ) (hn : n ≤ 10) (hlt : ∀ v, r v < n) :
    (slots r (page n)).ncard ≤ budget n := by
  let code : V × V × V × V → ℕ × ℕ × ℕ × ℕ :=
    fun q => (r q.1, r q.2.1, r q.2.2.1, r q.2.2.2)
  have hi : Function.Injective code := by
    rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ h
    simp only [code, Prod.mk.injEq, hr.eq_iff] at h ⊢
    exact h
  have hm : ∀ q ∈ slots r (page n), code q ∈ (↑(catalogue n).toFinset :
      Set (ℕ × ℕ × ℕ × ℕ)) := by
    rintro ⟨a, b, c, d⟩ ⟨hab, hbc, hcd, hs⟩
    apply List.mem_toFinset.mpr
    unfold catalogue
    refine List.mem_flatMap.mpr ⟨r d, List.mem_range.mpr (hlt d), ?_⟩
    refine List.mem_flatMap.mpr ⟨r c, List.mem_range.mpr hcd, ?_⟩
    refine List.mem_flatMap.mpr ⟨r b, List.mem_range.mpr hbc, ?_⟩
    exact List.mem_map.mpr ⟨r a, List.mem_filter.mpr
      ⟨List.mem_range.mpr hab, beq_iff_eq.mpr hs⟩, rfl⟩
  have h := Set.ncard_le_ncard_of_injOn code hm hi.injOn
  rw [Set.ncard_coe_finset] at h
  exact h.trans ((catalogue n).toFinset_card_le.trans_eq (catalogue_length n hn))

private lemma simple_bound [Fintype V] {D : Drawing G} (hg : D.Good)
    (ho : D.crossingPairs.ncard / 2 = pcr G)
    (hs : ∀ e f x y, (e, f, x) ∈ D.crossings → (e, f, y) ∈ D.crossings → x = y) :
    cr G ≤ pcr G := by
  let π : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V := fun w => (w.1, w.2.1)
  have hm : ∀ w ∈ D.crossings, π w ∈ D.crossingPairs := by
    rintro ⟨e, f, p⟩ ⟨he, hf, hne, hx⟩
    exact ⟨he, hf, hne, p, hx⟩
  have hi : InjOn π D.crossings := by
    rintro ⟨e, f, p⟩ h ⟨a, b, q⟩ h' he
    change (e, f) = (a, b) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [hs _ _ _ _ h h']
  have h := Set.ncard_le_ncard_of_injOn π hm hi
  have hc : cr G ≤ D.crossings.ncard / 2 := Nat.sInf_le ⟨D, hg, rfl⟩
  omega

private lemma optimal (hp : 0 < pcr G) :
    ∃ D : Drawing G, D.Good ∧ D.crossingPairs.ncard / 2 = pcr G ∧
      ∀ E : Drawing G, E.Good → E.crossingPairs.ncard / 2 ≤ pcr G →
        D.crossings.ncard ≤ E.crossings.ncard := by
  have hn : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}.Nonempty := by
    by_contra h
    rw [pcr, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hp
    omega
  obtain ⟨F, hF, hf⟩ := Nat.sInf_mem hn
  change pcr G = F.crossingPairs.ncard / 2 at hf
  let costs := {n | ∃ D : Drawing G, D.Good ∧ D.crossingPairs.ncard / 2 ≤ pcr G ∧
    n = D.crossings.ncard}
  have hne : costs.Nonempty := ⟨_, F, hF, hf.ge, rfl⟩
  obtain ⟨D, hg, hd, he⟩ := Nat.sInf_mem hne
  have hl : pcr G ≤ D.crossingPairs.ncard / 2 := Nat.sInf_le ⟨D, hg, rfl⟩
  refine ⟨D, hg, le_antisymm hd hl, ?_⟩
  intro E hE h
  rw [← he]
  exact Nat.sInf_le (s := costs) ⟨E, hE, h, rfl⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r : V → ℕ) (T : Set (V × V × V × V)),
    (∀ q ∈ T, r q.1 < r q.2.1 ∧ r q.2.1 < r q.2.2.1 ∧ r q.2.2.1 < r q.2.2.2) →
    ∃ σ : Equiv.Perm V,
      {q : V × V × V × V | (σ q.1, σ q.2.1, σ q.2.2.1, σ q.2.2.2) ∈ T ∧
        G.Adj q.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2}.ncard * (Fintype.card V).descFactorial 4 ≤
      T.ncard * {q : V × V × V × V | G.Adj q.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2 ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2}.ncard

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    6 ≤ n → n ≤ 10 → 0 < pcr G →
    (∀ (z : V) (S : Set V),
      (∃ x ∈ G.support, x ≠ z ∧ x ∈ S) →
      (∃ y ∈ G.support, y ≠ z ∧ y ∉ S) →
      ∃ x y, x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∉ S ∧ G.Adj x y) →
    pcr G * n.descFactorial 4 <
      ((n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4) *
      {q : V × V × V × V | G.Adj q.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2 ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2}.ncard →
    ∀ D : Drawing G, D.Good → D.crossingPairs.ncard / 2 = pcr G →
      (∃ e f x y, (e, f, x) ∈ D.crossings ∧ (e, f, y) ∈ D.crossings ∧ x ≠ y) →
      ∃ E : Drawing G, E.Good ∧ E.crossingPairs.ncard / 2 ≤ pcr G ∧
        E.crossings.ncard < D.crossings.ncard

theorem main : H1 → H2 → OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1.H1 := by
  intro havg hred V _ G hn hp hcut
  let n := Fintype.card V
  let r : V → ℕ := fun v => (Fintype.equivFin V v).val
  have hr : Function.Injective r := by
    intro v w h
    exact (Fintype.equivFin V).injective (Fin.ext h)
  have hb := slots_bound r hr n hn (fun v => (Fintype.equivFin V v).isLt)
  by_cases hsmall : n ≤ 5
  · have hsubs : live G r (page n) ⊆ slots r (page n) := fun _ h => h.1
    have hcost : ∀ m : ℕ, m ≤ 5 → budget m ≤ 1 := by
      intro m hm
      interval_cases m <;> decide
    exact (book_bound G r hr (page n)).trans
      ((Set.ncard_le_ncard hsubs).trans (hb.trans ((hcost n hsmall).trans hp)))
  have hlarge : 6 ≤ n := Nat.lt_of_not_ge hsmall
  let M := {q : V × V × V × V | G.Adj q.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2 ∧
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2}
  by_cases hlow : pcr G * n.descFactorial 4 < budget n * M.ncard
  · obtain ⟨D, hg, he, hmin⟩ := optimal hp
    apply simple_bound hg he
    intro e f x y hx hy
    by_contra hne
    obtain ⟨E, hE, hle, hlt⟩ := hred V G hlarge hn hp hcut hlow D hg he
      ⟨e, f, x, y, hx, hy, hne⟩
    exact (hmin E hE hle).not_gt hlt
  obtain ⟨σ, hσ⟩ := havg V G r (slots r (page n))
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hprod : (live G (r ∘ σ) (page n)).ncard * n.descFactorial 4 ≤
      (slots r (page n)).ncard * M.ncard := hσ
  have hpos : 0 < n.descFactorial 4 := Nat.descFactorial_pos.mpr (by omega)
  apply (book_bound G (r ∘ σ) (hr.comp σ.injective) (page n)).trans
  exact Nat.le_of_mul_le_mul_right
    (hprod.trans ((Nat.mul_le_mul_right M.ncard hb).trans (le_of_not_gt hlow))) hpos

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1_H1_R1
