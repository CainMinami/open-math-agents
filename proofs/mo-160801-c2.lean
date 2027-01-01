import OMAStatements.S_mo_160801_c2

/-!
The statement is by @mjkang-estrella. This proof was written independently of theirs.

Part 1. Take a maximal set of centres at pairwise distance more than `6q`, with `q` about `k/14`.
Around each centre two consecutive thin distance layers are found by pigeonhole at a radius between
`6q` and `7q`. Only centres whose balls are large cost anything, and their balls of radius `3q` are
disjoint, so there are boundedly many. After the cut, adjacent vertices lie inside the same balls,
and the parity of a walk from a centre is a proper 2-colouring, since a clash gives a short odd cycle.

Part 2. The blow-up of the cycle of length `k` by `t` has `t` disjoint odd cycles and `t²`
edge-disjoint odd cycles.
-/

namespace OddGirth
open SimpleGraph OMA.S_mo_160801_c2

section Walks
variable {V : Type*} {G : SimpleGraph V}

lemma split_walk {u v : V} (p : G.Walk u v) (h : ¬ p.IsPath) :
    ∃ (x : V) (a : G.Walk u x) (b : G.Walk x x) (c : G.Walk x v),
      0 < b.length ∧ a.length + b.length + c.length = p.length := by
  classical
  induction p with
  | nil => exact absurd Walk.IsPath.nil h
  | @cons u w v e p ih =>
    by_cases hp : p.IsPath
    · have hu : u ∈ p.support := by
        by_contra hu; exact h ((Walk.cons_isPath_iff e p).mpr ⟨hp, hu⟩)
      refine ⟨u, .nil, .cons e (p.takeUntil u hu), p.dropUntil u hu, by simp, ?_⟩
      have := congrArg Walk.length (p.take_spec hu)
      rw [Walk.length_append] at this
      simp only [Walk.length_nil, Walk.length_cons]; omega
    · obtain ⟨x, a, b, c, h1, h2⟩ := ih hp
      exact ⟨x, .cons e a, b, c, h1, by simp only [Walk.length_cons]; omega⟩

lemma path_edge {u v : V} (p : G.Walk u v) (hp : p.IsPath) (h : s(v, u) ∈ p.edges) :
    p.length = 1 := by
  cases p with
  | nil => simp at h
  | @cons _ w _ e p =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [Sym2.eq_iff] at h
      have hw : v = w := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact h1.trans h2
        · exact h1
      subst hw
      rw [Walk.length_cons, Walk.isPath_iff_eq_nil.mp hp.1]; rfl
    · exact absurd (p.snd_mem_support_of_mem_edges h) hp.2

lemma odd_cycle : ∀ (n : ℕ) (v : V) (w : G.Walk v v), w.length = n → Odd n →
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ c.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v w hw hn
    cases w with
    | nil => simp at hw; subst hw; simp at hn
    | @cons _ u _ e p =>
      rw [Walk.length_cons] at hw
      by_cases hp : p.IsPath
      · by_cases he : s(v, u) ∈ p.edges
        · have := path_edge p hp he
          exfalso; rw [← hw, this] at hn; exact absurd hn (by decide)
        · exact ⟨v, .cons e p, (Walk.cons_isCycle_iff p e).mpr ⟨hp, he⟩,
            by rw [Walk.length_cons, hw]; exact hn, by rw [Walk.length_cons, hw]⟩
      · obtain ⟨x, a, b, c, h1, h2⟩ := split_walk p hp
        by_cases hb : Odd b.length
        · obtain ⟨y, d, d1, d2, d3⟩ := ih b.length (by omega) x b rfl hb
          exact ⟨y, d, d1, d2, by omega⟩
        · have hl : (Walk.cons e (a.append c)).length = a.length + c.length + 1 := by
            rw [Walk.length_cons, Walk.length_append]
          have ho : Odd (a.length + c.length + 1) := by
            rw [Nat.not_odd_iff_even] at hb
            rw [← hw, ← h2] at hn
            rw [Nat.odd_iff] at hn ⊢; rw [Nat.even_iff] at hb; omega
          obtain ⟨y, d, d1, d2, d3⟩ := ih _ (by omega) v (.cons e (a.append c)) hl ho
          exact ⟨y, d, d1, d2, by omega⟩

/-- `x` is within distance `r` of `s`. -/
def N (G : SimpleGraph V) (r : ℕ) (s x : V) : Prop := ∃ p : G.Walk s x, p.length ≤ r

lemma N.mono {r r' : ℕ} (h : r ≤ r') {s x : V} : N G r s x → N G r' s x :=
  fun ⟨p, hp⟩ => ⟨p, hp.trans h⟩
lemma N.refl (r : ℕ) (s : V) : N G r s s := ⟨.nil, by simp⟩
lemma N.symm {r : ℕ} {s x : V} : N G r s x → N G r x s :=
  fun ⟨p, hp⟩ => ⟨p.reverse, by simpa using hp⟩
lemma N.trans {a b : ℕ} {s x y : V} : N G a s x → N G b x y → N G (a + b) s y :=
  fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p.append q, by rw [Walk.length_append]; omega⟩
lemma N.adj {a : ℕ} {s x y : V} (h : N G a s x) (e : G.Adj x y) : N G (a + 1) s y :=
  h.trans ⟨.cons e .nil, by simp⟩
end Walks

section Colour
variable {V W : Type} {G : SimpleGraph V}

lemma colour {k M : ℕ} (hG : OddGirthAtLeast G k) (hM : 2 * M + 1 < k) (H : SimpleGraph W)
    (φ : W → V) (hφ : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) (A : V → W → Prop)
    (hA : ∀ s x, A s x → N G M s (φ x)) (hcl : ∀ s x y, H.Adj x y → A s x → A s y)
    (hcov : ∀ x, ∃ s, A s x) : H.Colorable 2 := by
  classical
  rcases isEmpty_or_nonempty W with hE | ⟨⟨w0⟩⟩
  · exact ⟨⟨fun x => hE.elim x, fun {x} => hE.elim x⟩⟩
  have : Nonempty V := ⟨φ w0⟩
  let F : (V → Prop) → V := fun T => Classical.epsilon T
  have hF : ∀ x, A (F fun s => A s x) x := fun x => Classical.epsilon_spec (hcov x)
  have hsame : ∀ x y, H.Adj x y → (fun s => A s x) = fun s => A s y := by
    intro x y e; funext s
    exact propext ⟨hcl s x y e, hcl s y x e.symm⟩
  let P : V → V → Prop := fun s v => ∃ p : G.Walk s v, p.length ≤ M ∧ Even p.length
  let col : W → Bool := fun x => decide (P (F fun s => A s x) (φ x))
  have key : ∀ (s x y : V) (p : G.Walk s x) (q : G.Walk s y), G.Adj x y → p.length ≤ M →
      q.length ≤ M → (Even p.length ↔ Even q.length) → False := by
    intro s x y p q e hp hq hpq
    have hl : (p.append (.cons e q.reverse)).length = p.length + q.length + 1 := by
      rw [Walk.length_append, Walk.length_cons, Walk.length_reverse]; ring
    have ho : Odd (p.length + q.length + 1) := by
      rw [Nat.odd_iff]; simp only [Nat.even_iff] at hpq; omega
    obtain ⟨u, c, h1, h2, h3⟩ := odd_cycle _ s _ hl ho
    have := hG u c h1 h2
    omega
  have hc : ∀ {x y}, H.Adj x y → col x ≠ col y := by
    intro x y e he
    have h1 := hF x
    have h2 := hF y
    have hs := hsame x y e
    simp only [col] at he
    rw [← hs] at h2 he
    set s := F fun s => A s x
    have he' : P s (φ x) ↔ P s (φ y) := by simpa using he
    obtain ⟨p, hp⟩ := hA s x h1
    obtain ⟨q, hq⟩ := hA s y h2
    by_cases hx : P s (φ x)
    · obtain ⟨p', hp', hpe⟩ := hx
      obtain ⟨q', hq', hqe⟩ := he'.mp ⟨p', hp', hpe⟩
      exact key s _ _ p' q' (hφ _ _ e) hp' hq' (iff_of_true hpe hqe)
    · have hy : ¬ P s (φ y) := fun h => hx (he'.mpr h)
      exact key s _ _ p q (hφ _ _ e) hp hq
        (iff_of_false (fun h => hx ⟨p, hp, h⟩) fun h => hy ⟨q, hq, h⟩)
  have := (Coloring.mk col hc).colorable
  simpa using this
end Colour

section Layers
variable {V : Type} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- The ball of radius `r`. -/
noncomputable def B (G : SimpleGraph V) (s : V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun x => N G r s x

open Classical in
/-- The vertices at distance exactly `r + 1`. -/
noncomputable def L (G : SimpleGraph V) (s : V) (r : ℕ) : Finset V := B G s (r + 1) \ B G s r

lemma mem_B {s x : V} {r : ℕ} : x ∈ B G s r ↔ N G r s x := by simp [B]
lemma mem_L {s x : V} {r : ℕ} : x ∈ L G s r ↔ N G (r + 1) s x ∧ ¬ N G r s x := by
  simp [L, mem_B]
lemma B_mono (s : V) {r r' : ℕ} (h : r ≤ r') : B G s r ⊆ B G s r' :=
  fun x hx => mem_B.mpr ((mem_B.mp hx).mono h)

lemma L_card (s : V) (r : ℕ) : (L G s r).card + (B G s r).card = (B G s (r + 1)).card := by
  classical
  exact Finset.card_sdiff_add_card_eq_card (B_mono s (by omega))

lemma L_sum (s : V) (a m : ℕ) :
    ∑ j ∈ Finset.range m, (L G s (a + j)).card ≤ Fintype.card V := by
  have : ∑ j ∈ Finset.range m, (L G s (a + j)).card + (B G s a).card = (B G s (a + m)).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← L_card, ← ih]; ring
  have h2 : (B G s (a + m)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

lemma L_down {s : V} {r j : ℕ} (hj : j ≤ r) (h : (L G s r).Nonempty) : (L G s j).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨⟨p, hp⟩, hn⟩ := mem_L.mp hx
  have hl : p.length = r + 1 := by
    by_contra hne; exact hn ⟨p, by omega⟩
  refine ⟨p.getVert (j + 1), mem_L.mpr ⟨⟨p.take (j + 1), ?_⟩, fun h => hn ?_⟩⟩
  · rw [Walk.take_length]; omega
  · have h2 : N G (r - j) (p.getVert (j + 1)) x := ⟨p.drop (j + 1), by
      rw [Walk.drop_length]; omega⟩
    exact (h.trans h2).mono (by omega)

lemma ball_big [DecidableRel G.Adj] {δ : ℝ} (hδ : ∀ v, δ ≤ G.degree v) (s : V) :
    ∀ i : ℕ, (L G s (3 * i)).Nonempty → ((i : ℝ) + 1) * δ ≤ ((B G s (3 * i + 2)).card : ℝ) := by
  classical
  have nb : ∀ u r, u ∈ L G s r → G.neighborFinset u ⊆ B G s (r + 2) := by
    intro u r hu y hy
    exact mem_B.mpr ((mem_L.mp hu).1.adj ((G.mem_neighborFinset u y).mp hy))
  intro i
  induction i with
  | zero =>
    rintro ⟨u, hu⟩
    have h1 := Finset.card_le_card (nb u _ hu)
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 : (G.degree u : ℝ) ≤ ((B G s (3 * 0 + 2)).card : ℝ) := by exact_mod_cast h1
    have := hδ u
    push_cast; linarith
  | succ i ih =>
    intro hne
    have h0 := ih (L_down (by omega) hne)
    obtain ⟨u, hu⟩ := hne
    have hd : Disjoint (G.neighborFinset u) (B G s (3 * i + 2)) := by
      rw [Finset.disjoint_left]
      intro y hy hyB
      exact (mem_L.mp hu).2
        (((mem_B.mp hyB).adj ((G.mem_neighborFinset u y).mp hy).symm).mono (by omega))
    have h1 := Finset.card_le_card (Finset.union_subset (nb u _ hu)
      (B_mono s (show 3 * i + 2 ≤ 3 * (i + 1) + 2 by omega)))
    rw [Finset.card_union_of_disjoint hd, G.card_neighborFinset_eq_degree] at h1
    have h2 : (G.degree u : ℝ) + ((B G s (3 * i + 2)).card : ℝ) ≤
      ((B G s (3 * (i + 1) + 2)).card : ℝ) := by exact_mod_cast h1
    have := hδ u
    push_cast; linarith

/-- Two consecutive thin layers. -/
lemma thin (s : V) (a : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ j < q, (q : ℝ) * (((L G s (a + j)).card : ℝ) + ((L G s (a + j + 1)).card : ℝ)) ≤
      2 * Fintype.card V := by
  by_contra hcon
  push_neg at hcon
  have h1 := L_sum (G := G) s a q
  have h2 := L_sum (G := G) s (a + 1) q
  have h3 : ∑ j ∈ Finset.range q, (2 * (Fintype.card V : ℝ)) <
      ∑ j ∈ Finset.range q, (q : ℝ) * (((L G s (a + j)).card : ℝ) +
        ((L G s (a + j + 1)).card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hq⟩ fun j hj =>
      hcon j (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h3
  have h4 : ∑ j ∈ Finset.range q, ((L G s (a + j)).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast h1
  have h5 : ∑ j ∈ Finset.range q, ((L G s (a + j + 1)).card : ℝ) ≤ Fintype.card V := by
    have : ∀ j, a + j + 1 = a + 1 + j := fun j => by ring
    simp_rw [this]; exact_mod_cast h2
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith

/-- A maximal family of centres, restricted to those whose balls do not stop early. -/
lemma centres (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ} (hδ : ∀ v, δ ≤ G.degree v) {q : ℕ}
    (hq : 0 < q) :
    ∃ S T : Finset V, T ⊆ S ∧ (∀ x, ∃ s ∈ S, N G (6 * q) s x) ∧
      (∀ s ∈ S, s ∉ T → ∀ r, 6 * q ≤ r → L G s r = ∅) ∧
      (T.card : ℝ) * (q * δ) ≤ Fintype.card V := by
  classical
  let Sep : Finset V → Prop := fun S => ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ¬ N G (6 * q) s s'
  obtain ⟨S, hS, hmax⟩ := (Finset.univ.filter Sep).exists_max_image Finset.card
    ⟨∅, by simp [Sep]⟩
  have hS' : Sep S := (Finset.mem_filter.mp hS).2
  refine ⟨S, S.filter fun s => (L G s (6 * q)).Nonempty, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro x
    by_contra hx
    push_neg at hx
    have hxS : x ∉ S := fun h => hx x h (N.refl _ _)
    have hnew : Sep (insert x S) := by
      intro s hs s' hs' hne
      rcases Finset.mem_insert.mp hs with rfl | h1 <;> rcases Finset.mem_insert.mp hs' with rfl | h2
      · exact absurd rfl hne
      · exact fun h => hx s' h2 h.symm
      · exact hx s h1
      · exact hS' s h1 s' h2 hne
    have := hmax (insert x S) (by simp [hnew])
    rw [Finset.card_insert_of_notMem hxS] at this
    omega
  · intro s hs hT r hr
    by_contra hne
    exact hT (Finset.mem_filter.mpr ⟨hs, L_down hr (Finset.nonempty_iff_ne_empty.mpr hne)⟩)
  · set T := S.filter fun s => (L G s (6 * q)).Nonempty
    have hbig : ∀ s ∈ T, (q : ℝ) * δ ≤ ((B G s (3 * q)).card : ℝ) := by
      intro s hs
      obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
      have h1 := ball_big hδ s i (L_down (by omega) (Finset.mem_filter.mp hs).2)
      have h2 : ((B G s (3 * i + 2)).card : ℝ) ≤ ((B G s (3 * (i + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (B_mono s (by omega))
      push_cast; linarith
    have hdis : (T : Set V).PairwiseDisjoint fun s => B G s (3 * q) := by
      intro s hs s' hs' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hS' s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 hne
        (((mem_B.mp h1).trans (mem_B.mp h2).symm).mono (by omega))
    have h3 : ∑ s ∈ T, (B G s (3 * q)).card ≤ Fintype.card V := by
      rw [← Finset.card_biUnion hdis]; exact Finset.card_le_univ _
    calc (T.card : ℝ) * (q * δ) = ∑ s ∈ T, (q * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, ((B G s (3 * q)).card : ℝ) := Finset.sum_le_sum hbig
      _ ≤ Fintype.card V := by exact_mod_cast h3
end Layers

section Part1

lemma part1 (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ), 0 < k → OddGirthAtLeast G k →
    (∀ v : V, c * (Fintype.card V : ℝ) / k ≤ G.degree v) →
    (∃ R : Finset V, (R.card : ℝ) ≤ C * (Fintype.card V : ℝ) / k ∧
        (G.induce ((↑R : Set V)ᶜ)).IsBipartite) ∧
    (∃ D : Finset (Sym2 V), (D.card : ℝ) ≤ C * ((Fintype.card V : ℝ) / k) ^ 2 ∧
        (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite) := by
  classical
  refine ⟨256 + 97556 / c, ?_⟩
  intro V _ G _ k hk hG hdeg
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hcc : 0 < 97556 / c := by positivity
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  rcases isEmpty_or_nonempty V with hE | hV
  · refine ⟨⟨∅, by simp; positivity, ⟨⟨fun x => hE.elim x.1, fun {x} => hE.elim x.1⟩⟩⟩,
      ⟨∅, by simp; positivity, ⟨⟨fun x => hE.elim x, fun {x} => hE.elim x⟩⟩⟩⟩
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  by_cases hsmall : k < 16
  · have hk16 : (k : ℝ) ≤ 16 := by exact_mod_cast hsmall.le
    constructor
    · refine ⟨Finset.univ, ?_, ⟨⟨fun x => (x.2 (by simp)).elim, fun {x} => (x.2 (by simp)).elim⟩⟩⟩
      rw [Finset.card_univ, le_div_iff₀ hk']
      nlinarith
    · refine ⟨G.edgeFinset, ?_, ?_⟩
      · have h1 : (G.edgeFinset.card : ℝ) ≤ n ^ 2 := by
          have h := G.card_edgeFinset_le_card_choose_two
          have h2 : (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := Nat.choose_le_pow _ _
          rw [hn]; exact_mod_cast h.trans h2
        refine h1.trans ?_
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (k : ℝ) ^ 2 ≤ 256 + 97556 / c := by nlinarith
        nlinarith [sq_nonneg n]
      · refine ⟨⟨fun _ => 0, ?_⟩⟩
        intro a b h
        rw [deleteEdges_adj] at h
        exact absurd (by simpa using h.1) h.2
  -- the main case
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q : ℕ, 0 < q ∧ 14 * q + 1 < k ∧ k ≤ 29 * q :=
    ⟨(k - 2) / 14, by omega, by omega, by omega⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hkq : (k : ℝ) ≤ 29 * q := by exact_mod_cast hq2
  obtain ⟨S, T, hTS, hcov, hout, hT⟩ := centres G hdeg hq
  choose j hj hthin using fun s => thin (G := G) s (6 * q) hq
  have hTc : (T.card : ℝ) ≤ 29 / c := by
    have h1 : (T.card : ℝ) * (q * c) ≤ k := by
      have e : (T.card : ℝ) * (q * (c * n / k)) = (T.card : ℝ) * (q * c) * n / k := by ring
      rw [e, div_le_iff₀ hk'] at hT
      have : (T.card : ℝ) * (q * c) * n ≤ k * n := by linarith
      exact le_of_mul_le_mul_right this hnpos
    rw [le_div_iff₀ hc]
    have h2 : (T.card : ℝ) * c * q ≤ 29 * q := by linarith
    exact le_of_mul_le_mul_right h2 hq'
  have hlay : ∀ s, ((L G s (6 * q + j s)).card : ℝ) + ((L G s (6 * q + j s + 1)).card : ℝ) ≤
      58 * (n / k) := by
    intro s
    have h1 := hthin s
    rw [mul_div_assoc', le_div_iff₀ hk']
    set y := ((L G s (6 * q + j s)).card : ℝ) + ((L G s (6 * q + j s + 1)).card : ℝ)
    have hy : 0 ≤ y := by positivity
    nlinarith
  have hnk : 0 ≤ n / k := by positivity
  have hM : 2 * (7 * q) + 1 < k := by omega
  constructor
  · refine ⟨T.biUnion fun s => L G s (6 * q + j s), ?_, ?_⟩
    · have h1 : ((T.biUnion fun s => L G s (6 * q + j s)).card : ℝ) ≤
          ∑ s ∈ T, ((L G s (6 * q + j s)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ s ∈ T, ((L G s (6 * q + j s)).card : ℝ) ≤ ∑ s ∈ T, 58 * (n / k) :=
        Finset.sum_le_sum fun s _ => by
          have := hlay s
          have : (0 : ℝ) ≤ ((L G s (6 * q + j s + 1)).card : ℝ) := by positivity
          linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : (T.card : ℝ) * (58 * (n / k)) ≤ 29 / c * (58 * (n / k)) := by gcongr
      have h4 : 29 / c * (58 * (n / k)) ≤ (256 + 97556 / c) * n / k := by
        have e : (256 + 97556 / c) * n / k - 29 / c * (58 * (n / k)) =
          (256 + 95874 / c) * (n / k) := by ring
        have : 0 ≤ (256 + 95874 / c) * (n / k) := by positivity
        linarith
      linarith
    · refine colour hG hM _ Subtype.val (fun a b h => h)
        (fun s x => s ∈ S ∧ N G (6 * q + j s) s x.1) (fun s x h => h.2.mono (by have := hj s; omega))
        ?_ (fun x => ?_)
      · rintro s x y e ⟨hs, h⟩
        refine ⟨hs, ?_⟩
        by_contra hy
        have hyL : y.1 ∈ L G s (6 * q + j s) := mem_L.mpr ⟨h.adj e, hy⟩
        by_cases hsT : s ∈ T
        · exact y.2 (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, hsT, hyL⟩))
        · rw [hout s hs hsT _ (by omega)] at hyL
          simp at hyL
      · obtain ⟨s, hs, h⟩ := hcov x.1
        exact ⟨s, hs, h.mono (by omega)⟩
  · refine ⟨T.biUnion fun s => (L G s (6 * q + j s) ×ˢ L G s (6 * q + j s + 1)).image
      fun z => s(z.1, z.2), ?_, ?_⟩
    · have h1 : ((T.biUnion fun s => (L G s (6 * q + j s) ×ˢ L G s (6 * q + j s + 1)).image
          fun z => s(z.1, z.2)).card : ℝ) ≤
          ∑ s ∈ T, (((L G s (6 * q + j s) ×ˢ L G s (6 * q + j s + 1)).image
            fun z => s(z.1, z.2)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ s ∈ T, (((L G s (6 * q + j s) ×ˢ L G s (6 * q + j s + 1)).image
            fun z => s(z.1, z.2)).card : ℝ) ≤ ∑ s ∈ T, (58 * (n / k)) ^ 2 :=
        Finset.sum_le_sum fun s _ => by
          have h3 : (((L G s (6 * q + j s) ×ˢ L G s (6 * q + j s + 1)).image
            fun z => s(z.1, z.2)).card : ℝ) ≤
              ((L G s (6 * q + j s)).card : ℝ) * ((L G s (6 * q + j s + 1)).card : ℝ) := by
            rw [← Nat.cast_mul, ← Finset.card_product]
            exact_mod_cast Finset.card_image_le
          have h4 := hlay s
          have h5 : (0 : ℝ) ≤ ((L G s (6 * q + j s)).card : ℝ) := by positivity
          have h6 : (0 : ℝ) ≤ ((L G s (6 * q + j s + 1)).card : ℝ) := by positivity
          refine h3.trans ?_
          have h7 := pow_le_pow_left₀ (add_nonneg h5 h6) h4 2
          nlinarith
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : (T.card : ℝ) * (58 * (n / k)) ^ 2 ≤ 29 / c * (58 * (n / k)) ^ 2 := by gcongr
      have h4 : 29 / c * (58 * (n / k)) ^ 2 ≤ (256 + 97556 / c) * (n / k) ^ 2 := by
        have e : (256 + 97556 / c) * (n / k) ^ 2 - 29 / c * (58 * (n / k)) ^ 2 =
          256 * (n / k) ^ 2 := by ring
        have : 0 ≤ 256 * (n / k) ^ 2 := by positivity
        linarith
      linarith
    · refine colour hG hM _ id (fun a b h => ((deleteEdges_adj).mp h).1)
        (fun s x => s ∈ S ∧ N G (6 * q + j s + 1) s x) (fun s x h => h.2.mono
          (by have := hj s; omega)) ?_ (fun x => ?_)
      · rintro s x y e ⟨hs, h⟩
        rw [deleteEdges_adj] at e
        refine ⟨hs, ?_⟩
        by_contra hy
        have hyL : y ∈ L G s (6 * q + j s + 1) := mem_L.mpr ⟨h.adj e.1, hy⟩
        have hxL : x ∈ L G s (6 * q + j s) := mem_L.mpr ⟨h, fun h' => hy (h'.adj e.1)⟩
        by_cases hsT : s ∈ T
        · exact e.2 (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, hsT,
            Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxL, hyL⟩, rfl⟩⟩))
        · rw [hout s hs hsT _ (by omega)] at hyL
          simp at hyL
      · obtain ⟨s, hs, h⟩ := hcov x
        exact ⟨s, hs, h.mono (by omega)⟩
end Part1

section Part2

/-- The blow-up of the cycle of length `k`. -/
def blow (k t : ℕ) (hk : 3 ≤ k) : SimpleGraph (ZMod k × ZMod t) where
  Adj u v := v.1 = u.1 + 1 ∨ u.1 = v.1 + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have : Fact (1 < k) := ⟨by omega⟩
    have : (1 : ZMod k) = 0 := by rcases h with h | h <;> exact left_eq_add.mp h
    exact one_ne_zero this⟩

lemma two_ne {k : ℕ} (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod k) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma walk_shift {k t : ℕ} (hk : 3 ≤ k) {u v : ZMod k × ZMod t} (p : (blow k t hk).Walk u v) :
    ∃ s : ℤ, |s| ≤ p.length ∧ (2 : ℤ) ∣ s - p.length ∧ (s : ZMod k) = v.1 - u.1 := by
  induction p with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @cons u w v e p ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih
    rw [Walk.length_cons]
    rw [abs_le] at h1
    rcases e with e | e
    · refine ⟨s + 1, abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩, by push_cast; omega, ?_⟩
      push_cast; rw [h3, e]; ring
    · refine ⟨s - 1, abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩, by push_cast; omega, ?_⟩
      push_cast; rw [h3, e]; ring

lemma blow_girth {k t : ℕ} (hk : 3 ≤ k) : OddGirthAtLeast (blow k t hk) k := by
  intro v c _ ho
  obtain ⟨s, h1, h2, h3⟩ := walk_shift hk c
  rw [sub_self, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := ho
    omega
  have := Int.le_of_dvd (abs_pos.mpr hs) ((dvd_abs _ _).mpr h3)
  omega

/-- A two-coloured graph has no closed odd loop. -/
lemma no_loop {W : Type*} {H : SimpleGraph W} (hH : H.Colorable 2) {k : ℕ} (hk : Odd k)
    (f : ℕ → W) (hf : ∀ i < k, H.Adj (f i) (f (i + 1))) (h0 : f k = f 0) : False := by
  obtain ⟨c⟩ := hH
  have key : ∀ i ≤ k, (c (f i) = c (f 0) ↔ Even i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := c.valid (hf i (by omega))
      rw [Nat.even_add_one, ← h1]
      clear h1 ih
      generalize c (f i) = a at *
      generalize c (f (i + 1)) = b at *
      generalize c (f 0) = d at *
      revert a b d; decide
  have := (key k le_rfl).mp (by rw [h0])
  exact (Nat.not_even_iff_odd.mpr hk) this

lemma cast_inj {k i j : ℕ} (hi : i < k) (hj : j < k) (h : (i : ZMod k) = j) : i = j := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact Nat.ModEq.eq_of_lt_of_lt h hi hj

/-- The second coordinates along the cycle with labels `a, b`. -/
def lab {t : ℕ} (k : ℕ) (a b : ZMod t) (i : ℕ) : ZMod t :=
  if i % k = k - 1 then a + b else if Even (i % k) then a else b

lemma part2 (k t : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = k * t ∧ OddGirthAtLeast G k ∧ (∀ v : V, G.degree v = 2 * t) ∧
      (∀ R : Finset V, (G.induce ((↑R : Set V)ᶜ)).IsBipartite → t ≤ R.card) ∧
      (∀ D : Finset (Sym2 V), (G.deleteEdges (↑D : Set (Sym2 V))).IsBipartite →
        t ^ 2 ≤ D.card) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  refine ⟨ZMod k × ZMod t, inferInstance, blow k t hk, Classical.decRel _, ?_, blow_girth hk,
    ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, ZMod.card, ZMod.card]
  · intro v
    have h : (blow k t hk).neighborFinset v =
        ({v.1 + 1, v.1 - 1} : Finset (ZMod k)) ×ˢ (Finset.univ : Finset (ZMod t)) := by
      ext w
      rw [mem_neighborFinset, Finset.mem_product]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
      change (w.1 = v.1 + 1 ∨ v.1 = w.1 + 1) ↔ _
      rw [eq_sub_iff_add_eq, eq_comm (a := v.1)]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_product, Finset.card_univ, ZMod.card,
      Finset.card_pair]
    intro e
    refine two_ne hk ?_
    linear_combination e
  · intro R hR
    have hall : ∀ a : ZMod t, ∃ x ∈ R, x.2 = a := by
      intro a
      by_contra hcon
      push_neg at hcon
      refine no_loop hR hodd (fun i => ⟨((i : ZMod k), a), fun h => hcon _ h rfl⟩) ?_ ?_
      · intro i _
        change (blow k t hk).Adj ((i : ZMod k), a) (((i + 1 : ℕ) : ZMod k), a)
        exact Or.inl (by push_cast; rfl)
      · simp
    have : (Finset.univ : Finset (ZMod t)) ⊆ R.image Prod.snd := fun a _ => by
      obtain ⟨x, hx, h⟩ := hall a
      exact Finset.mem_image.mpr ⟨x, hx, h⟩
    have h := (Finset.card_le_card this).trans Finset.card_image_le
    rwa [Finset.card_univ, ZMod.card] at h
  · intro D hD
    let f : ZMod t × ZMod t → ℕ → ZMod k × ZMod t := fun z i => ((i : ZMod k), lab k z.1 z.2 i)
    have hall : ∀ z, ∃ i < k, s(f z i, f z (i + 1)) ∈ D := by
      intro z
      by_contra hcon
      push_neg at hcon
      refine no_loop hD hodd (f z) ?_ ?_
      · intro i hi
        rw [deleteEdges_adj]
        exact ⟨Or.inl (by simp [f]), fun h => hcon i hi h⟩
      · simp [f, lab]
    choose i hi hiD using hall
    have hinj : ∀ z z', s(f z (i z), f z (i z + 1)) = s(f z' (i z'), f z' (i z' + 1)) → z = z' := by
      intro z z' h
      have hz := hi z
      have hz' := hi z'
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e : i z = i z' := cast_inj hz hz' (congrArg Prod.fst h1)
        have l1 := congrArg Prod.snd h1
        have l2 := congrArg Prod.snd h2
        rw [← e] at l1 l2
        simp only [f, lab] at l1 l2
        generalize i z = m at *
        rw [Nat.mod_eq_of_lt hz] at l1
        obtain ⟨r, hr⟩ := hodd
        obtain ⟨a, b⟩ := z
        obtain ⟨a', b'⟩ := z'
        simp only at l1 l2
        by_cases c1 : m = k - 1
        · have c2 : (m + 1) % k = 0 := by rw [c1, Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [c2] at l2
          rw [if_pos c1, if_pos c1] at l1
          have n1 : ¬ (0 = k - 1) := by omega
          have n2 : Even 0 := ⟨0, rfl⟩
          rw [if_neg n1, if_neg n1, if_pos n2, if_pos n2] at l2
          subst l2; rw [add_left_cancel l1]
        · rw [Nat.mod_eq_of_lt (show m + 1 < k by omega)] at l2
          rw [if_neg c1, if_neg c1] at l1
          by_cases c2 : m + 1 = k - 1
          · have c3 : ¬ Even m := by rw [Nat.even_iff]; omega
            rw [if_pos c2, if_pos c2] at l2
            rw [if_neg c3, if_neg c3] at l1
            subst l1; rw [add_right_cancel l2]
          · rw [if_neg c2, if_neg c2] at l2
            by_cases c3 : Even m
            · have c4 : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr c3
              rw [if_pos c3, if_pos c3] at l1
              rw [if_neg c4, if_neg c4] at l2
              rw [l1, l2]
            · have c4 : Even (m + 1) := by rw [Nat.even_add_one]; exact c3
              rw [if_neg c3, if_neg c3] at l1
              rw [if_pos c4, if_pos c4] at l2
              rw [l1, l2]
      · exfalso
        have e1 : ((i z : ℕ) : ZMod k) = ((i z' + 1 : ℕ) : ZMod k) := congrArg Prod.fst h1
        have e2 : ((i z + 1 : ℕ) : ZMod k) = ((i z' : ℕ) : ZMod k) := congrArg Prod.fst h2
        push_cast at e1 e2
        refine two_ne hk ?_
        linear_combination e2 - e1
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod t × ZMod t))) (t := D)
      (fun z => s(f z (i z), f z (i z + 1))) (fun z _ => hiD z) fun z _ z' _ h => hinj z z' h
    rwa [Finset.card_univ, Fintype.card_prod, ZMod.card, ← sq] at h
end Part2
end OddGirth

theorem OMA.solution : type_of% @OMA.S_mo_160801_c2.main :=
  ⟨OddGirth.part1, OddGirth.part2⟩
