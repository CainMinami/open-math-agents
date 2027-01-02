-- Credit: @CainMinami
import OMAReductions.R_arxiv_2307_00440_c2_R1

open OMA.S_arxiv_2307_00440_c2

namespace OMA.P_arxiv_2307_00440_c2_R1_H1

/-! ### Basic ordered pairs, symmetric frieze, and cyclic shift -/

private def ord (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

private lemma ord_symm (x y : ℕ) : ord x y = ord y x := by
  simp [ord, min_comm, max_comm]

private lemma ord_fst_lt_snd {x y : ℕ} (h : x ≠ y) : (ord x y).1 < (ord x y).2 := by
  dsimp [ord]; omega

private lemma adj_symm {N : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : Adj N D x y) :
    Adj N D y x :=
  h.elim Or.inr Or.inl

private lemma adj_ne {N : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : Adj N D x y) : x ≠ y := by
  rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega

private lemma adj_lt {N : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : Adj N D x y) :
    x < N ∧ y < N := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

private lemma joined_ord_of_adj {N : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ} (h : Adj N D x y) :
    Joined N D (ord x y).1 (ord x y).2 := by
  dsimp [ord]
  rcases h with h1 | h1
  · have hlt : x < y := h1.1
    rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact h1
  · have hlt : y < x := h1.1
    rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact h1

private lemma mem_D_of_adj_of_isDiagonal {N : ℕ} {D : Finset (ℕ × ℕ)} {x y : ℕ}
    (ha : Adj N D x y) (hd : IsDiagonal N (ord x y)) : ord x y ∈ D := by
  have hj := joined_ord_of_adj ha
  rcases hj with ⟨_, _, h1 | h2 | h3⟩
  · dsimp [IsDiagonal] at hd; omega
  · dsimp [IsDiagonal] at hd; omega
  · exact h3

private def F (f : ℕ → ℕ → ℤ√2) (x y : ℕ) : ℤ√2 := f (min x y) (max x y)

private lemma F_symm (f : ℕ → ℕ → ℤ√2) (x y : ℕ) : F f x y = F f y x := by
  simp [F, min_comm, max_comm]

private lemma F_eq_one_of_adj {N : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hf : IsFriezeOf N D f) {x y : ℕ} (ha : Adj N D x y) : F f x y = 1 :=
  hf.1 _ _ (joined_ord_of_adj ha)

private def shift (N r x : ℕ) : ℕ := if r ≤ x then x - r else x + N - r

private lemma shift_self {N r : ℕ} : shift N r r = 0 := by
  simp [shift]

private lemma shift_lt {N r x : ℕ} (hr : r < N) (hx : x < N) : shift N r x < N := by
  dsimp [shift]; split_ifs <;> omega

private lemma shift_inj {N r x y : ℕ} (hr : r < N) (hx : x < N) (hy : y < N)
    (h : shift N r x = shift N r y) : x = y := by
  dsimp [shift] at h; split_ifs at h <;> omega

private lemma shift_eq_zero_iff {N r x : ℕ} (hr : r < N) (_hx : x < N) :
    shift N r x = 0 ↔ x = r := by
  dsimp [shift]; split_ifs <;> omega

private lemma shift_pos {N r x : ℕ} (hr : r < N) (hx : x < N) (hne : x ≠ r) :
    0 < shift N r x := by
  have := (shift_eq_zero_iff hr hx).not.2 hne
  omega

private def Cyc3 (a b c : ℕ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private def Cyc4 (a b c d : ℕ) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
  (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c)

private lemma cyc4_rot {a b c d : ℕ} (h : Cyc4 a b c d) : Cyc4 b c d a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private lemma cyc4_of_shift_lt {N r a b c d : ℕ}
    (hr : r < N) (_ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (h1 : shift N r a < shift N r b) (h2 : shift N r b < shift N r c)
    (h3 : shift N r c < shift N r d) : Cyc4 a b c d := by
  dsimp [shift] at h1 h2 h3
  dsimp [Cyc4]
  by_cases ra : r ≤ a <;> by_cases rb : r ≤ b <;> by_cases rc : r ≤ c <;> by_cases rd : r ≤ d <;>
    simp only [ra, rb, rc, rd, ↓reduceIte] at h1 h2 h3 <;> omega

private lemma cyc4_shift {N r a b c d : ℕ}
    (hr : r < N) (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (h : Cyc4 a b c d) : Cyc4 (shift N r a) (shift N r b) (shift N r c) (shift N r d) := by
  have aux : ∀ x y z w, x < N → y < N → z < N → w < N →
      x < y → y < z → z < w →
      Cyc4 (shift N r x) (shift N r y) (shift N r z) (shift N r w) := by
    intro x y z w hx hy hz hw h1 h2 h3
    dsimp [shift, Cyc4]
    by_cases rx : r ≤ x <;> by_cases ry : r ≤ y <;> by_cases rz : r ≤ z <;> by_cases rw : r ≤ w <;>
      simp only [rx, ry, rz, rw, ↓reduceIte] <;> omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact aux a b c d ha hb hc hd h1 h2 h3
  · exact cyc4_rot (cyc4_rot (cyc4_rot (aux b c d a hb hc hd ha h1 h2 h3)))
  · exact cyc4_rot (cyc4_rot (aux c d a b hc hd ha hb h1 h2 h3))
  · exact cyc4_rot (aux d a b c hd ha hb hc h1 h2 h3)

private lemma isDiagonal_ord_of_cyc4 {N a b c d : ℕ}
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (h : Cyc4 a b c d) : IsDiagonal N (ord a c) := by
  dsimp [IsDiagonal, ord]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

private lemma not_adj_cross {N a b c d : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hcyc : Cyc4 a b c d) (hac : Adj N D a c) (hbd : Adj N D b d) : False := by
  have hd1 : IsDiagonal N (ord a c) := isDiagonal_ord_of_cyc4 ha hb hc hd hcyc
  have hd2 : IsDiagonal N (ord b d) := isDiagonal_ord_of_cyc4 hb hc hd ha (cyc4_rot hcyc)
  have hm1 : ord a c ∈ D := mem_D_of_adj_of_isDiagonal hac hd1
  have hm2 : ord b d ∈ D := mem_D_of_adj_of_isDiagonal hbd hd2
  have hn1 := hD.2 (ord a c) hm1 (ord b d) hm2
  have hn2 := hD.2 (ord b d) hm2 (ord a c) hm1
  dsimp [ord] at hn1 hn2
  rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

private lemma ptolemy_cyc4 {N a b c d : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hf : IsFriezeOf N D f) (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hcyc : Cyc4 a b c d) :
    F f a c * F f b d = F f a b * F f c d + F f a d * F f b c := by
  rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hp := hf.2.2 a b c d h1 h2 h3 hd
    simp only [F, min_eq_left (by omega : a ≤ c), max_eq_right (by omega : a ≤ c),
      min_eq_left (by omega : b ≤ d), max_eq_right (by omega : b ≤ d),
      min_eq_left h1.le, max_eq_right h1.le,
      min_eq_left h3.le, max_eq_right h3.le,
      min_eq_left (by omega : a ≤ d), max_eq_right (by omega : a ≤ d),
      min_eq_left h2.le, max_eq_right h2.le]
    exact hp
  · have hp := hf.2.2 b c d a h1 h2 h3 ha
    simp only [F, min_eq_right (by omega : c ≤ a), max_eq_left (by omega : c ≤ a),
      min_eq_left (by omega : b ≤ d), max_eq_right (by omega : b ≤ d),
      min_eq_right (by omega : b ≤ a), max_eq_left (by omega : b ≤ a),
      min_eq_left h2.le, max_eq_right h2.le,
      min_eq_right h3.le, max_eq_left h3.le,
      min_eq_left h1.le, max_eq_right h1.le]
    linear_combination hp
  · have hp := hf.2.2 c d a b h1 h2 h3 hb
    simp only [F, min_eq_right (by omega : c ≤ a), max_eq_left (by omega : c ≤ a),
      min_eq_right (by omega : d ≤ b), max_eq_left (by omega : d ≤ b),
      min_eq_left h3.le, max_eq_right h3.le,
      min_eq_left h1.le, max_eq_right h1.le,
      min_eq_right h2.le, max_eq_left h2.le,
      min_eq_right (by omega : c ≤ b), max_eq_left (by omega : c ≤ b)]
    linear_combination hp
  · have hp := hf.2.2 d a b c h1 h2 h3 hc
    simp only [F, min_eq_left (by omega : a ≤ c), max_eq_right (by omega : a ≤ c),
      min_eq_right (by omega : d ≤ b), max_eq_left (by omega : d ≤ b),
      min_eq_left h2.le, max_eq_right h2.le,
      min_eq_right (by omega : d ≤ c), max_eq_left (by omega : d ≤ c),
      min_eq_right h1.le, max_eq_left h1.le,
      min_eq_left h3.le, max_eq_right h3.le]
    linear_combination hp

/-! ### Triangles, quadrilaterals, and side uniqueness -/

private lemma isTriangle_props {N a b c : ℕ} {D : Finset (ℕ × ℕ)} (h : IsTriangle N D a b c) :
    a < b ∧ b < c ∧ c < N ∧ ({a, b, c} : Finset ℕ).card = 3 := by
  have hab : a < b := h.1.1
  have hbc : b < c := h.2.1.1
  have hc : c < N := h.2.1.2.1
  refine ⟨hab, hbc, hc, ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp; omega
  · simp; omega

private lemma isQuad_props {N a b c d : ℕ} {D : Finset (ℕ × ℕ)} (h : IsQuad N D a b c d) :
    a < b ∧ b < c ∧ c < d ∧ d < N ∧ ({a, b, c, d} : Finset ℕ).card = 4 ∧
      ¬ Adj N D a c ∧ ¬ Adj N D b d := by
  have hab : a < b := h.1.1
  have hbc : b < c := h.2.1.1
  have hcd : c < d := h.2.2.1.1
  have hd : d < N := h.2.2.1.2.1
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
  have hnac : ¬ Adj N D a c := by
    rintro (⟨_, _, h1 | h2 | h3⟩ | ⟨h1, _, _⟩)
    · omega
    · omega
    · exact h.2.2.2.2.1 h3
    · omega
  have hnbd : ¬ Adj N D b d := by
    rintro (⟨_, _, h1 | h2 | h3⟩ | ⟨h1, _, _⟩)
    · omega
    · omega
    · exact h.2.2.2.2.2 h3
    · omega
  exact ⟨hab, hbc, hcd, hd, hcard, hnac, hnbd⟩

private lemma triangle_card {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ triangles N D) : S.card = 3 := by
  simp only [triangles, Finset.mem_filter] at hS
  rcases hS.2 with ⟨a, b, c, rfl, ht⟩
  exact (isTriangle_props ht).2.2.2

private lemma quad_card {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ quads N D) : S.card = 4 := by
  simp only [quads, Finset.mem_filter] at hS
  rcases hS.2 with ⟨a, b, c, d, rfl, hq⟩
  exact (isQuad_props hq).2.2.2.2.1

private lemma triangles_quads_disjoint (N : ℕ) (D : Finset (ℕ × ℕ)) :
    Disjoint (triangles N D) (quads N D) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  have c1 := triangle_card h1
  have c2 := quad_card h2
  omega

private lemma mem_piece_lt {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ triangles N D ∪ quads N D) {x : ℕ} (hx : x ∈ S) : x < N := by
  rcases Finset.mem_union.1 hS with h | h
  · simp only [triangles, Finset.mem_filter, Finset.mem_powerset] at h
    exact Finset.mem_range.1 (h.1 hx)
  · simp only [quads, Finset.mem_filter, Finset.mem_powerset] at h
    exact Finset.mem_range.1 (h.1 hx)

private lemma triangle_adj {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ triangles N D) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    Adj N D x y := by
  simp only [triangles, Finset.mem_filter] at hS
  rcases hS.2 with ⟨a, b, c, rfl, ht⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ht.1
  · exact Or.inl ht.2.2
  · exact Or.inr ht.1
  · exact absurd rfl hne
  · exact Or.inl ht.2.1
  · exact Or.inr ht.2.2
  · exact Or.inr ht.2.1
  · exact absurd rfl hne

private lemma quad_not_contains_triangle {N : ℕ} {D : Finset (ℕ × ℕ)} {Q T : Finset ℕ}
    (hQ : Q ∈ quads N D) (hT : T ∈ triangles N D) : ¬ T ⊆ Q := by
  intro hsub
  simp only [quads, Finset.mem_filter] at hQ
  rcases hQ.2 with ⟨a, b, c, d, rfl, hq⟩
  obtain ⟨hab, hbc, hcd, _, _, hnac, hnbd⟩ := isQuad_props hq
  have hTcard := triangle_card hT
  have hpair : (a ∈ T ∧ c ∈ T) ∨ (b ∈ T ∧ d ∈ T) := by
    by_contra h
    have h1 : a ∉ T ∨ c ∉ T := by tauto
    have h2 : b ∉ T ∨ d ∉ T := by tauto
    have card2 : ∀ p q : ℕ, ({p, q} : Finset ℕ).card ≤ 2 := fun p q =>
      (Finset.card_insert_le p {q}).trans (by simp)
    have hle : T.card ≤ 2 := by
      rcases h1 with ha | hc <;> rcases h2 with hb | hd
      · exact (Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> tauto).trans (card2 c d)
      · exact (Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> tauto).trans (card2 b c)
      · exact (Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> tauto).trans (card2 a d)
      · exact (Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> tauto).trans (card2 a b)
    omega
  rcases hpair with ⟨ha, hc⟩ | ⟨hb, hd⟩
  · exact hnac (triangle_adj hT ha hc (by omega))
  · exact hnbd (triangle_adj hT hb hd (by omega))

/-- For a quad given as a 4-cycle of `Adj` edges `{x, y, z, w}`, its vertices are distinct,
diagonals are non-adjacent, diagonals have frieze value `√2`, and `(x, y, z, w)` is cyclic. -/
private lemma quad_cycle_props {N x y z w : ℕ} {D : Finset (ℕ × ℕ)}
    (hQ : ({x, y, z, w} : Finset ℕ) ∈ quads N D)
    (hxy : Adj N D x y) (hyz : Adj N D y z) (hzw : Adj N D z w) (hwx : Adj N D w x) :
    (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) ∧
    (x < N ∧ y < N ∧ z < N ∧ w < N) ∧
    ¬ Adj N D x z ∧ ¬ Adj N D y w ∧
    (Cyc4 x y z w ∨ Cyc4 x w z y) ∧
    ∀ f, IsFriezeOf N D f → F f x z = Zsqrtd.sqrtd ∧ F f y w = Zsqrtd.sqrtd := by
  have hQ' := hQ
  simp only [quads, Finset.mem_filter] at hQ'
  rcases hQ'.2 with ⟨a, b, c, d, heq, hq⟩
  obtain ⟨hab, hbc, hcd, hdN, hcard, hnac, hnbd⟩ := isQuad_props hq
  have h4 : ({x, y, z, w} : Finset ℕ).card = 4 := by rw [heq]; exact hcard
  have hdist : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
    have hle3 : ∀ p q r : ℕ, ({p, q, r} : Finset ℕ).card ≤ 3 := fun p q r =>
      (Finset.card_insert_le p {q, r}).trans <|
        Nat.add_le_add_right ((Finset.card_insert_le q {r}).trans (by simp)) 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
    · have : ({x, x, z, w} : Finset ℕ) = {x, z, w} := by ext t; simp
      rw [this] at h4; have := hle3 x z w; omega
    · have : ({x, y, x, w} : Finset ℕ) = {x, y, w} := by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      rw [this] at h4; have := hle3 x y w; omega
    · have : ({x, y, z, x} : Finset ℕ) = {x, y, z} := by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      rw [this] at h4; have := hle3 x y z; omega
    · have : ({x, y, y, w} : Finset ℕ) = {x, y, w} := by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      rw [this] at h4; have := hle3 x y w; omega
    · have : ({x, y, z, y} : Finset ℕ) = {x, y, z} := by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      rw [this] at h4; have := hle3 x y z; omega
    · have : ({x, y, z, z} : Finset ℕ) = {x, y, z} := by ext t; simp
      rw [this] at h4; have := hle3 x y z; omega
  have hmem : ∀ t, t ∈ ({x, y, z, w} : Finset ℕ) → t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t ht; rw [heq] at ht; simpa using ht
  have hx := hmem x (by simp)
  have hy := hmem y (by simp)
  have hz := hmem z (by simp)
  have hw := hmem w (by simp)
  have hlt : x < N ∧ y < N ∧ z < N ∧ w < N :=
    ⟨by rcases hx with rfl | rfl | rfl | rfl <;> omega,
     by rcases hy with rfl | rfl | rfl | rfl <;> omega,
     by rcases hz with rfl | rfl | rfl | rfl <;> omega,
     by rcases hw with rfl | rfl | rfl | rfl <;> omega⟩
  have hF_ac : ∀ f, IsFriezeOf N D f → F f a c = Zsqrtd.sqrtd ∧ F f b d = Zsqrtd.sqrtd := by
    intro f hf
    have := hf.2.1 a b c d hq
    simp only [F, min_eq_left (by omega : a ≤ c), max_eq_right (by omega : a ≤ c),
      min_eq_left (by omega : b ≤ d), max_eq_right (by omega : b ≤ d)]
    exact this
  refine ⟨hdist, hlt, ?_⟩
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hdist.1
    | exact absurd rfl hdist.2.1
    | exact absurd rfl hdist.2.2.1
    | exact absurd rfl hdist.2.2.2.1
    | exact absurd rfl hdist.2.2.2.2.1
    | exact absurd rfl hdist.2.2.2.2.2
    | exact absurd hxy hnac
    | exact absurd (adj_symm hxy) hnac
    | exact absurd hyz hnac
    | exact absurd (adj_symm hyz) hnac
    | exact absurd hzw hnac
    | exact absurd (adj_symm hzw) hnac
    | exact absurd hwx hnac
    | exact absurd (adj_symm hwx) hnac
    | exact absurd hxy hnbd
    | exact absurd (adj_symm hxy) hnbd
    | exact absurd hyz hnbd
    | exact absurd (adj_symm hyz) hnbd
    | exact absurd hzw hnbd
    | exact absurd (adj_symm hzw) hnbd
    | exact absurd hwx hnbd
    | exact absurd (adj_symm hwx) hnbd
    | (refine ⟨?_, ?_, ?_, fun f hf => ?_⟩
       · first | exact hnac | exact fun h => hnac (adj_symm h) | exact hnbd | exact fun h => hnbd (adj_symm h)
       · first | exact hnac | exact fun h => hnac (adj_symm h) | exact hnbd | exact fun h => hnbd (adj_symm h)
       · dsimp [Cyc4]; omega
       · obtain ⟨h1, h2⟩ := hF_ac f hf
         constructor <;> first | exact h1 | exact h2 | (rw [F_symm]; exact h1) | (rw [F_symm]; exact h2))

/-- Structure of a piece `S` containing an `Adj` edge `{x, y}`:
either `S` lies on `posSide x y` or on `posSide y x`. -/
private lemma piece_edge_sides {N x y : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ triangles N D ∪ quads N D) (hxy : Adj N D x y) (hx : x ∈ S) (hy : y ∈ S) :
    (∀ z ∈ S, shift N x z ≤ shift N x y) ∨ (∀ z ∈ S, shift N y z ≤ shift N y x) := by
  have hne : x ≠ y := adj_ne hxy
  rcases Finset.mem_union.1 hS with hT | hQ
  · simp only [triangles, Finset.mem_filter] at hT
    rcases hT.2 with ⟨a, b, c, rfl, ht⟩
    obtain ⟨hab, hbc, hcN, _⟩ := isTriangle_props ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals
      (first
        | (left; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
           rcases hz with rfl | rfl | rfl <;> dsimp [shift] <;> split_ifs <;> omega)
        | (right; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
           rcases hz with rfl | rfl | rfl <;> dsimp [shift] <;> split_ifs <;> omega))
  · simp only [quads, Finset.mem_filter] at hQ
    rcases hQ.2 with ⟨a, b, c, d, rfl, hq⟩
    obtain ⟨hab, hbc, hcd, hdN, _, hnac, hnbd⟩ := isQuad_props hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact absurd hxy hnac
      | exact absurd (adj_symm hxy) hnac
      | exact absurd hxy hnbd
      | exact absurd (adj_symm hxy) hnbd
      | (left; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
         rcases hz with rfl | rfl | rfl | rfl <;> dsimp [shift] <;> split_ifs <;> omega)
      | (right; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
         rcases hz with rfl | rfl | rfl | rfl <;> dsimp [shift] <;> split_ifs <;> omega)

/-- Extract the interior vertices `(p, q)` of a piece on `posSide x y`. -/
private lemma piece_posSide_repr {N x y : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ triangles N D ∪ quads N D) (hxy : Adj N D x y) (hx : x ∈ S) (hy : y ∈ S)
    (hside : ∀ z ∈ S, shift N x z ≤ shift N x y) :
    ∃ p q, p < N ∧ q < N ∧ 0 < shift N x p ∧ shift N x p ≤ shift N x q ∧
      shift N x q < shift N x y ∧ S = {x, p, q, y} ∧
      Adj N D x p ∧ Adj N D q y ∧
      (shift N x p < shift N x q → Adj N D p q ∧ ¬ Adj N D x q ∧ ¬ Adj N D p y) := by
  have hne : x ≠ y := adj_ne hxy
  rcases Finset.mem_union.1 hS with hT | hQ
  · simp only [triangles, Finset.mem_filter] at hT
    rcases hT.2 with ⟨a, b, c, rfl, ht⟩
    obtain ⟨hab, hbc, hcN, _⟩ := isTriangle_props ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hsa := hside a (by simp)
    have hsb := hside b (by simp)
    have hsc := hside c (by simp)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · dsimp [shift] at hsc; split_ifs at hsc <;> omega
    · refine ⟨b, b, by omega, by omega, ?_, le_rfl, ?_, ?_, Or.inl ht.1, Or.inl ht.2.1, fun h => by omega⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · refine ⟨c, c, hcN, hcN, ?_, le_rfl, ?_, ?_, Or.inl ht.2.1, Or.inr ht.2.2, fun h => by omega⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · exact absurd rfl hne
    · dsimp [shift] at hsa; split_ifs at hsa <;> omega
    · dsimp [shift] at hsb; split_ifs at hsb <;> omega
    · refine ⟨a, a, by omega, by omega, ?_, le_rfl, ?_, ?_, Or.inr ht.2.2, Or.inl ht.1, fun h => by omega⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · exact absurd rfl hne
  · simp only [quads, Finset.mem_filter] at hQ
    rcases hQ.2 with ⟨a, b, c, d, rfl, hq⟩
    obtain ⟨hab, hbc, hcd, hdN, _, hnac, hnbd⟩ := isQuad_props hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hsa := hside a (by simp)
    have hsb := hside b (by simp)
    have hsc := hside c (by simp)
    have hsd := hside d (by simp)
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · dsimp [shift] at hsc; split_ifs at hsc <;> omega
    · exact absurd hxy hnac
    · refine ⟨b, c, by omega, by omega, ?_, ?_, ?_, ?_, Or.inl hq.1, Or.inl hq.2.2.1,
        fun _ => ⟨Or.inl hq.2.1, hnac, hnbd⟩⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · refine ⟨c, d, by omega, hdN, ?_, ?_, ?_, ?_, Or.inl hq.2.1, Or.inr hq.2.2.2.1,
        fun _ => ⟨Or.inl hq.2.2.1, hnbd, fun h => hnac (adj_symm h)⟩⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · exact absurd rfl hne
    · dsimp [shift] at hsd; split_ifs at hsd <;> omega
    · exact absurd hxy hnbd
    · exact absurd (adj_symm hxy) hnac
    · refine ⟨d, a, hdN, by omega, ?_, ?_, ?_, ?_, Or.inl hq.2.2.1, Or.inl hq.1,
        fun _ => ⟨Or.inr hq.2.2.2.1, fun h => hnac (adj_symm h), fun h => hnbd (adj_symm h)⟩⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · exact absurd rfl hne
    · dsimp [shift] at hsa; split_ifs at hsa <;> omega
    · dsimp [shift] at hsb; split_ifs at hsb <;> omega
    · exact absurd (adj_symm hxy) hnbd
    · refine ⟨a, b, by omega, by omega, ?_, ?_, ?_, ?_, Or.inr hq.2.2.2.1, Or.inl hq.2.1,
        fun _ => ⟨Or.inl hq.1, fun h => hnbd (adj_symm h), hnac⟩⟩
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · dsimp [shift]; split_ifs <;> omega
      · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · exact absurd rfl hne

/-- On the positive side of any `Adj` edge `(x → y)`, there is at most one piece! -/
private lemma posSide_unique {N x y : ℕ} {D : Finset (ℕ × ℕ)} {S₁ S₂ : Finset ℕ}
    (hD : IsNoncrossing N D)
    (hS₁ : S₁ ∈ triangles N D ∪ quads N D) (hS₂ : S₂ ∈ triangles N D ∪ quads N D)
    (hxy : Adj N D x y)
    (hx₁ : x ∈ S₁) (hy₁ : y ∈ S₁) (hx₂ : x ∈ S₂) (hy₂ : y ∈ S₂)
    (hside₁ : ∀ z ∈ S₁, shift N x z ≤ shift N x y)
    (hside₂ : ∀ z ∈ S₂, shift N x z ≤ shift N x y) : S₁ = S₂ := by
  have hxN : x < N := (adj_lt hxy).1
  have hyN : y < N := (adj_lt hxy).2
  obtain ⟨p₁, q₁, hp₁N, hq₁N, hp₁0, hpq₁, hq₁y, rfl, hxp₁, hq₁yA, h1⟩ :=
    piece_posSide_repr hS₁ hxy hx₁ hy₁ hside₁
  obtain ⟨p₂, q₂, hp₂N, hq₂N, hp₂0, hpq₂, hq₂y, rfl, hxp₂, hq₂yA, h2⟩ :=
    piece_posSide_repr hS₂ hxy hx₂ hy₂ hside₂
  have hp_lt_false : ∀ {a b c d : ℕ}, a < N → b < N → c < N → d < N →
      0 < shift N x a → shift N x a ≤ shift N x b → shift N x b < shift N x y →
      0 < shift N x c → shift N x c ≤ shift N x d → shift N x d < shift N x y →
      Adj N D x c → Adj N D b y →
      (shift N x a < shift N x b → Adj N D a b ∧ ¬ Adj N D x b ∧ ¬ Adj N D a y) →
      shift N x a < shift N x c → False := by
    intro a b c _ haN hbN hcN _ ha0 _ hby _ _ _ hxc hbyA hlt h_ac
    rcases lt_trichotomy (shift N x c) (shift N x b) with hcb | hcb | hbc
    · have h_ab := (hlt (by omega)).1
      have hcyc := cyc4_of_shift_lt hxN hxN haN hcN hbN
        (by rw [shift_self]; exact ha0) h_ac hcb
      exact not_adj_cross hD hxN haN hcN hbN hcyc hxc h_ab
    · have heq : c = b := shift_inj hxN hcN hbN hcb
      subst heq
      exact (hlt (by omega)).2.1 hxc
    · have hcyc := cyc4_of_shift_lt hxN hxN hbN hcN hyN
        (by rw [shift_self]; omega) hbc (by omega)
      exact not_adj_cross hD hxN hbN hcN hyN hcyc hxc hbyA
  have hp_eq : p₁ = p₂ := by
    rcases lt_trichotomy (shift N x p₁) (shift N x p₂) with h | h | h
    · exact absurd h (hp_lt_false hp₁N hq₁N hp₂N hq₂N hp₁0 hpq₁ hq₁y hp₂0 hpq₂ hq₂y hxp₂ hq₁yA h1)
    · exact shift_inj hxN hp₁N hp₂N h
    · exact absurd h (hp_lt_false hp₂N hq₂N hp₁N hq₁N hp₂0 hpq₂ hq₂y hp₁0 hpq₁ hq₁y hxp₁ hq₂yA h2)
  subst hp_eq
  have hq_lt_false : ∀ {b d : ℕ}, b < N → d < N →
      shift N x p₁ ≤ shift N x b → shift N x b < shift N x y →
      shift N x p₁ ≤ shift N x d → shift N x d < shift N x y →
      Adj N D d y →
      (shift N x p₁ < shift N x b → Adj N D p₁ b ∧ ¬ Adj N D x b ∧ ¬ Adj N D p₁ y) →
      shift N x d < shift N x b → False := by
    intro b d hbN hdN _ hby hpd _ hdyA hlt hdb
    rcases lt_or_eq_of_le hpd with hpd' | hpd'
    · have h_pb := (hlt (by omega)).1
      have hcyc := cyc4_of_shift_lt hxN hp₁N hdN hbN hyN hpd' hdb hby
      exact not_adj_cross hD hp₁N hdN hbN hyN hcyc h_pb hdyA
    · have heq : p₁ = d := shift_inj hxN hp₁N hdN hpd'
      subst heq
      exact (hlt (by omega)).2.2 hdyA
  have hq_eq : q₁ = q₂ := by
    rcases lt_trichotomy (shift N x q₁) (shift N x q₂) with h | h | h
    · exact absurd h (hq_lt_false hq₂N hq₁N hpq₂ hq₂y hpq₁ hq₁y hq₁yA h2)
    · exact shift_inj hxN hq₁N hq₂N h
    · exact absurd h (hq_lt_false hq₁N hq₂N hpq₁ hq₁y hpq₂ hq₂y hq₂yA h1)
  subst hq_eq
  rfl

/-! ### Double counting edges of pieces: `3 t + 4 q ≤ N + 2 |D|` -/

open Classical in
private noncomputable def pieceEdges (S : Finset ℕ) (D : Finset (ℕ × ℕ)) (N : ℕ) :
    Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun e => Joined N D e.1 e.2

private lemma mem_pieceEdges {S : Finset ℕ} {D : Finset (ℕ × ℕ)} {N : ℕ} {e : ℕ × ℕ} :
    e ∈ pieceEdges S D N ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ Joined N D e.1 e.2 := by
  classical
  simp [pieceEdges, and_assoc]

private lemma pieceEdges_triangle_card {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ triangles N D) : (pieceEdges S D N).card = 3 := by
  simp only [triangles, Finset.mem_filter] at hS
  rcases hS.2 with ⟨a, b, c, rfl, ht⟩
  obtain ⟨hab, hbc, hcN, _⟩ := isTriangle_props ht
  have heq : pieceEdges {a, b, c} D N = {(a, b), (b, c), (a, c)} := by
    ext ⟨u, v⟩
    simp only [mem_pieceEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, hj⟩
      have hlt := hj.1
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp, by simp, ht.1⟩
      · exact ⟨by simp, by simp, ht.2.1⟩
      · exact ⟨by simp, by simp, ht.2.2⟩
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp; omega
  · simp; omega

private lemma pieceEdges_quad_card {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ∈ quads N D) : (pieceEdges S D N).card = 4 := by
  simp only [quads, Finset.mem_filter] at hS
  rcases hS.2 with ⟨a, b, c, d, rfl, hq⟩
  obtain ⟨hab, hbc, hcd, hdN, _, hnac, hnbd⟩ := isQuad_props hq
  have heq : pieceEdges {a, b, c, d} D N = {(a, b), (b, c), (c, d), (a, d)} := by
    ext ⟨u, v⟩
    simp only [mem_pieceEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, hj⟩
      have hlt := hj.1
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals try omega
      · exact absurd (Or.inl hj) hnac
      · exact absurd (Or.inl hj) hnbd
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp, by simp, hq.1⟩
      · exact ⟨by simp, by simp, hq.2.1⟩
      · exact ⟨by simp, by simp, hq.2.2.1⟩
      · exact ⟨by simp, by simp, hq.2.2.2.1⟩
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega

private lemma three_t_add_four_q_le {N : ℕ} {D : Finset (ℕ × ℕ)}
    (hN : 3 ≤ N) (hD : IsNoncrossing N D) :
    3 * (triangles N D).card + 4 * (quads N D).card ≤ N + 2 * D.card := by
  classical
  let pieces := triangles N D ∪ quads N D
  let B : Finset (ℕ × ℕ) :=
    ((Finset.range (N - 1)).image fun i => (i, i + 1)) ∪ {(0, N - 1)}
  have hBcard : B.card ≤ N := by
    calc B.card ≤ ((Finset.range (N - 1)).image fun i => (i, i + 1)).card + ({(0, N - 1)} : Finset _).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.range (N - 1)).card + 1 := add_le_add Finset.card_image_le (by simp)
      _ = N := by simp; omega
  have hsubE : ∀ S ∈ pieces, pieceEdges S D N ⊆ B ∪ D := by
    intro S _ ⟨u, v⟩ he
    rw [mem_pieceEdges] at he
    dsimp only at he
    rcases he.2.2 with ⟨hlt, hvN, rfl | ⟨rfl, hv⟩ | hm⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨u, Finset.mem_range.2 (by omega), rfl⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      simp; omega
    · exact Finset.mem_union_right _ hm
  have hsum_lhs : ∑ S ∈ pieces, (pieceEdges S D N).card =
      3 * (triangles N D).card + 4 * (quads N D).card := by
    rw [Finset.sum_union (triangles_quads_disjoint N D)]
    rw [Finset.sum_congr rfl (fun S hS => pieceEdges_triangle_card hS),
        Finset.sum_congr rfl (fun S hS => pieceEdges_quad_card hS)]
    simp [mul_comm]
  have hdouble : ∑ S ∈ pieces, (pieceEdges S D N).card =
      ∑ e ∈ B ∪ D, (pieces.filter fun S => e ∈ pieceEdges S D N).card := by
    trans ∑ S ∈ pieces, ∑ e ∈ B ∪ D, if e ∈ pieceEdges S D N then 1 else 0
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨hsubE S hS he, he⟩, fun h => h.2⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.card_filter]
  have hB_le : ∀ e ∈ B, (pieces.filter fun S => e ∈ pieceEdges S D N).card ≤ 1 := by
    intro ⟨a, b⟩ he
    rw [Finset.card_le_one]
    intro S₁ h₁ S₂ h₂
    simp only [Finset.mem_filter, mem_pieceEdges] at h₁ h₂
    have hj : Joined N D a b := h₁.2.2.2
    simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq] at he
    rcases he with ⟨i, hi, ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
    · subst ha_eq hb_eq
      have hno : ∀ S ∈ pieces, i ∈ S → i + 1 ∈ S → ¬ (∀ z ∈ S, shift N i z ≤ shift N i (i + 1)) := by
        intro S hS haS hbS hpos
        obtain ⟨p, _, _, _, hp0, _, hp1, _, _, _, _⟩ :=
          piece_posSide_repr hS (Or.inl hj) haS hbS hpos
        have hs1 : shift N i (i + 1) = 1 := by dsimp [shift]; split_ifs <;> omega
        omega
      have hs1 := (piece_edge_sides h₁.1 (Or.inl hj) h₁.2.1 h₁.2.2.1).resolve_left
        (hno S₁ h₁.1 h₁.2.1 h₁.2.2.1)
      have hs2 := (piece_edge_sides h₂.1 (Or.inl hj) h₂.2.1 h₂.2.2.1).resolve_left
        (hno S₂ h₂.1 h₂.2.1 h₂.2.2.1)
      exact posSide_unique hD h₁.1 h₂.1 (Or.inr hj) h₁.2.2.1 h₁.2.1 h₂.2.2.1 h₂.2.1 hs1 hs2
    · subst ha_eq hb_eq
      have hno : ∀ S ∈ pieces, 0 ∈ S → N - 1 ∈ S → ¬ (∀ z ∈ S, shift N (N - 1) z ≤ shift N (N - 1) 0) := by
        intro S hS h0S hNS hpos
        obtain ⟨p, _, _, _, hp0, _, hp1, _, _, _, _⟩ :=
          piece_posSide_repr hS (Or.inr hj) hNS h0S hpos
        have hs1 : shift N (N - 1) 0 = 1 := by dsimp [shift]; split_ifs <;> omega
        omega
      have hs1 := (piece_edge_sides h₁.1 (Or.inl hj) h₁.2.1 h₁.2.2.1).resolve_right
        (hno S₁ h₁.1 h₁.2.1 h₁.2.2.1)
      have hs2 := (piece_edge_sides h₂.1 (Or.inl hj) h₂.2.1 h₂.2.2.1).resolve_right
        (hno S₂ h₂.1 h₂.2.1 h₂.2.2.1)
      exact posSide_unique hD h₁.1 h₂.1 (Or.inl hj) h₁.2.1 h₁.2.2.1 h₂.2.1 h₂.2.2.1 hs1 hs2
  have hD_le : ∀ e ∈ D, (pieces.filter fun S => e ∈ pieceEdges S D N).card ≤ 2 := by
    intro ⟨a, b⟩ _
    let Fset := pieces.filter fun S => (a, b) ∈ pieceEdges S D N
    let F1 := Fset.filter fun S => ∀ z ∈ S, shift N a z ≤ shift N a b
    let F2 := Fset.filter fun S => ∀ z ∈ S, shift N b z ≤ shift N b a
    have hsub : Fset ⊆ F1 ∪ F2 := by
      intro S hS
      simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
      have hS' := hS
      simp only [Fset, Finset.mem_filter, mem_pieceEdges] at hS'
      rcases piece_edge_sides hS'.1 (Or.inl hS'.2.2.2) hS'.2.1 hS'.2.2.1 with h1 | h2
      · exact Or.inl ⟨hS, h1⟩
      · exact Or.inr ⟨hS, h2⟩
    have hc1 : F1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro S₁ h₁ S₂ h₂
      simp only [F1, Fset, Finset.mem_filter, mem_pieceEdges] at h₁ h₂
      exact posSide_unique hD h₁.1.1 h₂.1.1 (Or.inl h₁.1.2.2.2)
        h₁.1.2.1 h₁.1.2.2.1 h₂.1.2.1 h₂.1.2.2.1 h₁.2 h₂.2
    have hc2 : F2.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro S₁ h₁ S₂ h₂
      simp only [F2, Fset, Finset.mem_filter, mem_pieceEdges] at h₁ h₂
      exact posSide_unique hD h₁.1.1 h₂.1.1 (Or.inr h₁.1.2.2.2)
        h₁.1.2.2.1 h₁.1.2.1 h₂.1.2.2.1 h₂.1.2.1 h₁.2 h₂.2
    calc Fset.card ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
      _ ≤ F1.card + F2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add hc1 hc2
      _ = 2 := rfl
  have hsum_union : ∑ e ∈ B ∪ D, (pieces.filter fun S => e ∈ pieceEdges S D N).card ≤
      (∑ e ∈ B, (pieces.filter fun S => e ∈ pieceEdges S D N).card) +
      (∑ e ∈ D, (pieces.filter fun S => e ∈ pieceEdges S D N).card) := by
    have h := Finset.sum_union_inter (s₁ := B) (s₂ := D)
      (f := fun e => (pieces.filter fun S => e ∈ pieceEdges S D N).card)
    omega
  rw [← hsum_lhs, hdouble]
  calc ∑ e ∈ B ∪ D, (pieces.filter fun S => e ∈ pieceEdges S D N).card
      ≤ (∑ e ∈ B, (pieces.filter fun S => e ∈ pieceEdges S D N).card) +
        (∑ e ∈ D, (pieces.filter fun S => e ∈ pieceEdges S D N).card) := hsum_union
    _ ≤ (∑ _e ∈ B, 1) + (∑ _e ∈ D, 2) := add_le_add (Finset.sum_le_sum hB_le) (Finset.sum_le_sum hD_le)
    _ = B.card + 2 * D.card := by simp [mul_comm]
    _ ≤ N + 2 * D.card := by omega

/-! ### Noncrossing upper bound: `T.card + 3 ≤ N` -/

private lemma card_le_of_isNoncrossing :
    ∀ N (T : Finset (ℕ × ℕ)), 3 ≤ N → IsNoncrossing N T → T.card + 3 ≤ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro T hN hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨⟨a, b⟩, hab⟩
    · simp; omega
    have hd : IsDiagonal N (a, b) := hT.1 (a, b) hab
    have hab_lt : a + 1 < b := hd.1
    have hb_lt : b < N := hd.2.1
    have hnot0 : ¬ (a = 0 ∧ b + 1 = N) := hd.2.2
    let N1 := b - a + 1
    let N2 := N + 1 - (b - a)
    have hN1_ge : 3 ≤ N1 := by omega
    have hN1_lt : N1 < N := by omega
    have hN2_ge : 3 ≤ N2 := by omega
    have hN2_lt : N2 < N := by omega
    let f1 : ℕ × ℕ → ℕ × ℕ := fun e => (e.1 - a, e.2 - a)
    let p2 : ℕ → ℕ := fun x => if x ≤ a then x else x - (b - a - 1)
    let f2 : ℕ × ℕ → ℕ × ℕ := fun e => (p2 e.1, p2 e.2)
    let R1 := T.filter fun e => a ≤ e.1 ∧ e.2 ≤ b ∧ e ≠ (a, b)
    let R2 := T.filter fun e => ¬ (a ≤ e.1 ∧ e.2 ≤ b) ∧ e ≠ (a, b)
    have hR2_out : ∀ e ∈ R2, (e.1 ≤ a ∨ b ≤ e.1) ∧ (e.2 ≤ a ∨ b ≤ e.2) ∧
        (e.2 ≤ a ∨ b ≤ e.1 ∨ (e.1 ≤ a ∧ b ≤ e.2)) := by
      intro e he
      simp only [R2, Finset.mem_filter] at he
      have hde := hT.1 e he.1
      have h1 := hT.2 (a, b) hab e he.1
      have h2 := hT.2 e he.1 (a, b) hab
      dsimp [IsDiagonal] at hde
      omega
    have hT1_nc : IsNoncrossing N1 (R1.image f1) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.1 he with ⟨e0, he0, rfl⟩
        simp only [R1, Finset.mem_filter] at he0
        have hde := hT.1 e0 he0.1
        dsimp [IsDiagonal, f1, N1] at hde ⊢
        refine ⟨by omega, by omega, ?_⟩
        intro ⟨h1, h2⟩
        apply he0.2.2.2
        ext <;> omega
      · intro e he e' he'
        rcases Finset.mem_image.1 he with ⟨e1, he1, rfl⟩
        rcases Finset.mem_image.1 he' with ⟨e2, he2, rfl⟩
        simp only [R1, Finset.mem_filter] at he1 he2
        have hnc := hT.2 e1 he1.1 e2 he2.1
        dsimp [f1]
        omega
    have hT2_nc : IsNoncrossing N2 (R2.image f2) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.1 he with ⟨e0, he0, rfl⟩
        have hout := hR2_out e0 he0
        simp only [R2, Finset.mem_filter] at he0
        have hde := hT.1 e0 he0.1
        dsimp [IsDiagonal, f2, p2, N2] at hde ⊢
        rcases hout.2.2 with h | h | ⟨h1, h2⟩ <;> split_ifs <;> refine ⟨by omega, by omega, ?_⟩ <;>
          intro ⟨ha0, hb0⟩ <;> omega
      · intro e he e' he'
        rcases Finset.mem_image.1 he with ⟨e1, he1, rfl⟩
        rcases Finset.mem_image.1 he' with ⟨e2, he2, rfl⟩
        have ho1 := hR2_out e1 he1
        have ho2 := hR2_out e2 he2
        simp only [R2, Finset.mem_filter] at he1 he2
        have hnc := hT.2 e1 he1.1 e2 he2.1
        dsimp [f2, p2]
        split_ifs <;> omega
    have hc1 : (R1.image f1).card = R1.card := by
      apply Finset.card_image_of_injOn
      intro e1 he1 e2 he2 heq
      simp only [Finset.mem_coe, R1, Finset.mem_filter] at he1 he2
      have hde1 := hT.1 e1 he1.1
      have hde2 := hT.1 e2 he2.1
      dsimp [IsDiagonal] at hde1 hde2
      simp only [f1, Prod.mk.injEq] at heq
      ext <;> omega
    have hc2 : (R2.image f2).card = R2.card := by
      apply Finset.card_image_of_injOn
      intro e1 he1 e2 he2 heq
      have ho1 := hR2_out e1 he1
      have ho2 := hR2_out e2 he2
      simp only [f2, p2, Prod.mk.injEq] at heq
      ext <;> (split_ifs at heq <;> omega)
    have hle1 := ih N1 hN1_lt (R1.image f1) hN1_ge hT1_nc
    have hle2 := ih N2 hN2_lt (R2.image f2) hN2_ge hT2_nc
    have hsub : T ⊆ insert (a, b) (R1 ∪ R2) := by
      intro e he
      by_cases h0 : e = (a, b)
      · simp [h0]
      · simp only [Finset.mem_insert, Finset.mem_union, R1, R2, Finset.mem_filter]
        right
        by_cases h1 : a ≤ e.1 ∧ e.2 ≤ b
        · left; exact ⟨he, h1.1, h1.2, h0⟩
        · right; exact ⟨he, h1, h0⟩
    have hTcard : T.card ≤ 1 + R1.card + R2.card := by
      calc T.card ≤ (insert (a, b) (R1 ∪ R2)).card := Finset.card_le_card hsub
        _ ≤ (R1 ∪ R2).card + 1 := Finset.card_insert_le _ _
        _ ≤ R1.card + R2.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ = 1 + R1.card + R2.card := by omega
    omega


/-! ### Oriented tower structure and frieze values along a tower -/

private lemma shift_between_of_posSide {N r a b z : ℕ}
    (hr : r < N) (ha : a < N) (hb : b < N) (_hz : z < N)
    (hab : shift N r a < shift N r b)
    (h1 : 0 < shift N a z) (h2 : shift N a z < shift N a b) :
    shift N r a < shift N r z ∧ shift N r z < shift N r b := by
  dsimp [shift] at hab h1 h2 ⊢
  by_cases hra : r ≤ a <;> by_cases hrb : r ≤ b <;> by_cases hrz : r ≤ z <;>
    by_cases haz : a ≤ z <;> by_cases hab' : a ≤ b <;>
    simp only [hra, hrb, hrz, haz, hab', ↓reduceIte] at hab h1 h2 ⊢ <;> omega

private lemma shift_outside_posSide {N r a b z : ℕ}
    (hr : r < N) (_ha : a < N) (hb : b < N) (hz : z < N)
    (hab : shift N r a < shift N r b)
    (hz_out : shift N r z ≤ shift N r a ∨ shift N r b ≤ shift N r z) :
    shift N b z ≤ shift N b a := by
  dsimp [shift] at hab hz_out ⊢
  by_cases hra : r ≤ a <;> by_cases hrb : r ≤ b <;> by_cases hrz : r ≤ z <;>
    by_cases hbz : b ≤ z <;> by_cases hba : b ≤ a <;>
    simp only [hra, hrb, hrz, hbz, hba, ↓reduceIte] at hab hz_out ⊢ <;> omega

private lemma shift_in_arc_iff {N r a b z : ℕ}
    (hr : r < N) (ha : a < N) (hb : b < N) (hz : z < N)
    (hab : shift N r a < shift N r b) :
    shift N a z ≤ shift N a b ↔ shift N r a ≤ shift N r z ∧ shift N r z ≤ shift N r b := by
  dsimp [shift] at hab ⊢
  by_cases hra : r ≤ a <;> by_cases hrb : r ≤ b <;> by_cases hrz : r ≤ z <;>
    by_cases haz : a ≤ z <;> by_cases hab' : a ≤ b <;>
    simp only [hra, hrb, hrz, haz, hab', ↓reduceIte] at hab ⊢ <;> omega

private structure TowerWitness (N : ℕ) (D : Finset (ℕ × ℕ)) (S : Finset (Finset ℕ)) where
  n : ℕ
  r : ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  hr : r < N
  hT : ({r, u 0, v 0} : Finset ℕ) ∈ triangles N D
  hQ : ∀ i < n, ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ∈ quads N D
  hu_adj : ∀ i < n, Adj N D (u i) (u (i + 1))
  hv_adj : ∀ i < n, Adj N D (v i) (v (i + 1))
  huv_adj : ∀ i ≤ n, Adj N D (u i) (v i)
  hS : S = insert ({r, u 0, v 0} : Finset ℕ)
      ((Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ))
  hcard : S.card = n + 1
  hu_lt : ∀ i ≤ n, u i < N
  hv_lt : ∀ i ≤ n, v i < N
  hu0_pos : 0 < shift N r (u 0)
  huv_lt : ∀ i ≤ n, shift N r (u i) < shift N r (v i)
  hu_mono : ∀ i < n, shift N r (u i) < shift N r (u (i + 1))
  hv_anti : ∀ i < n, shift N r (v (i + 1)) < shift N r (v i)

private lemma TowerWitness.tri_mem_S {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : ({w.r, w.u 0, w.v 0} : Finset ℕ) ∈ S :=
  Eq.mpr (congrArg (({w.r, w.u 0, w.v 0} : Finset ℕ) ∈ ·) w.hS) (Finset.mem_insert_self _ _)

private lemma TowerWitness.quad_mem_S {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i : ℕ} (hi : i < w.n) :
    ({w.u i, w.u (i + 1), w.v (i + 1), w.v i} : Finset ℕ) ∈ S :=
  Eq.mpr (congrArg (({w.u i, w.u (i + 1), w.v (i + 1), w.v i} : Finset ℕ) ∈ ·) w.hS)
    (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩))

private lemma towerWitness_of_isTower {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (hD : IsNoncrossing N D) (hT : IsTower N D S) :
    Nonempty (TowerWitness N D S) := by
  classical
  rcases hT with ⟨n, r, u0, v0, hTri0, hQs0, hS0, hcard0⟩
  have hTri0_mem : ({r, u0 0, v0 0} : Finset ℕ) ∈ triangles N D ∪ quads N D :=
    Finset.mem_union_left _ hTri0
  have hrN : r < N := mem_piece_lt hTri0_mem (by simp)
  have hu0N : u0 0 < N := mem_piece_lt hTri0_mem (by simp)
  have hv0N : v0 0 < N := mem_piece_lt hTri0_mem (by simp)
  have hTcard := triangle_card hTri0
  have hdist0 : r ≠ u0 0 ∧ r ≠ v0 0 ∧ u0 0 ≠ v0 0 := by
    have hle2 : ∀ p q : ℕ, ({p, q} : Finset ℕ).card ≤ 2 := fun p q =>
      (Finset.card_insert_le p {q}).trans (by simp)
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · have : ({r, u0 0, v0 0} : Finset ℕ) = {r, v0 0} := by rw [← h]; ext; simp
      rw [this] at hTcard; have := hle2 r (v0 0); omega
    · have : ({r, u0 0, v0 0} : Finset ℕ) = {r, u0 0} := by rw [← h]; ext; simp; tauto
      rw [this] at hTcard; have := hle2 r (u0 0); omega
    · have : ({r, u0 0, v0 0} : Finset ℕ) = {r, u0 0} := by rw [← h]; ext; simp
      rw [this] at hTcard; have := hle2 r (u0 0); omega
  have hsu0_ne_v0 : shift N r (u0 0) ≠ shift N r (v0 0) :=
    fun h => hdist0.2.2 (shift_inj hrN hu0N hv0N h)
  have hOrient : ∃ u v : ℕ → ℕ,
      ({r, u 0, v 0} : Finset ℕ) ∈ triangles N D ∧
      (∀ i < n, ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ) ∈ quads N D ∧
        Adj N D (u i) (u (i + 1)) ∧ Adj N D (v i) (v (i + 1)) ∧
        Adj N D (u i) (v i) ∧ Adj N D (u (i + 1)) (v (i + 1))) ∧
      S = insert ({r, u 0, v 0} : Finset ℕ)
        ((Finset.range n).image fun i => ({u i, u (i + 1), v (i + 1), v i} : Finset ℕ)) ∧
      u 0 < N ∧ v 0 < N ∧ 0 < shift N r (u 0) ∧ shift N r (u 0) < shift N r (v 0) := by
    rcases lt_or_gt_of_ne hsu0_ne_v0 with hlt | hgt
    · exact ⟨u0, v0, hTri0, hQs0, hS0, hu0N, hv0N, shift_pos hrN hu0N hdist0.1.symm, hlt⟩
    · refine ⟨v0, u0, ?_, ?_, ?_, hv0N, hu0N, shift_pos hrN hv0N hdist0.2.1.symm, hgt⟩
      · convert hTri0 using 1; ext; simp; tauto
      · intro i hi
        obtain ⟨hq, h1, h2, h3, h4⟩ := hQs0 i hi
        refine ⟨?_, h2, h1, adj_symm h3, adj_symm h4⟩
        convert hq using 1; ext; simp; tauto
      · rw [hS0]
        congr 1
        · ext; simp; tauto
        · apply Finset.image_congr; intro i _; ext; simp; tauto
  rcases hOrient with ⟨u, v, hTri, hQs, hS, hu0N', hv0N', hsu0_pos, hsu0_lt_v0⟩
  let Qfn : ℕ → Finset ℕ := fun i => {u i, u (i + 1), v (i + 1), v i}
  have hT_not_Q : ({r, u 0, v 0} : Finset ℕ) ∉ (Finset.range n).image Qfn := by
    intro hm
    rcases Finset.mem_image.1 hm with ⟨i, hi, heq⟩
    have hq : Qfn i ∈ quads N D := (hQs i (Finset.mem_range.1 hi)).1
    rw [heq] at hq
    exact Finset.disjoint_left.1 (triangles_quads_disjoint N D) hTri hq
  have hQcard_eq : ((Finset.range n).image Qfn).card = n := by
    rw [hS, Finset.card_insert_of_notMem hT_not_Q] at hcard0
    omega
  have hQ_inj : Set.InjOn Qfn (Finset.range n) :=
    Finset.card_image_iff.1 (by rw [hQcard_eq, Finset.card_range])
  have huv_adj : ∀ i ≤ n, Adj N D (u i) (v i) := by
    intro i hi
    cases i with
    | zero =>
      have hne : u 0 ≠ v 0 := fun h => by rw [h] at hsu0_lt_v0; omega
      exact triangle_adj hTri (by simp) (by simp) hne
    | succ m =>
      exact (hQs m (by omega)).2.2.2.2
  have hInd : ∀ k ≤ n,
      (∀ i ≤ k, u i < N ∧ v i < N ∧ 0 < shift N r (u i) ∧ shift N r (u i) < shift N r (v i)) ∧
      (∀ i < k, shift N r (u i) < shift N r (u (i + 1)) ∧ shift N r (v (i + 1)) < shift N r (v i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i hi => ?_, fun i hi => by omega⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨hu0N', hv0N', hsu0_pos, hsu0_lt_v0⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hm_lt : m < n := by omega
      obtain ⟨humN, hvmN, _, hsum_lt_vm⟩ := ih1 m le_rfl
      obtain ⟨hQm, hu_m, hv_m, huv_m, huv_m1⟩ := hQs m hm_lt
      have hqprops := quad_cycle_props hQm hu_m huv_m1 (adj_symm hv_m) (adj_symm huv_m)
      have hum1N : u (m + 1) < N := hqprops.2.1.2.1
      have hvm1N : v (m + 1) < N := hqprops.2.1.2.2.1
      have hQ_pos : ∀ z ∈ Qfn m, shift N (u m) z ≤ shift N (u m) (v m) := by
        have hprev : ∃ P ∈ triangles N D ∪ quads N D,
            P ≠ Qfn m ∧ u m ∈ P ∧ v m ∈ P ∧ ∀ z ∈ P, shift N (v m) z ≤ shift N (v m) (u m) := by
          cases m with
          | zero =>
            refine ⟨{r, u 0, v 0}, Finset.mem_union_left _ hTri, ?_, by simp, by simp, ?_⟩
            · intro heq
              have := triangles_quads_disjoint N D
              rw [heq] at hTri
              exact Finset.disjoint_left.1 this hTri hQm
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact shift_outside_posSide hrN humN hvmN hrN hsum_lt_vm (by rw [shift_self]; omega)
              · exact le_rfl
              · rw [shift_self]; omega
          | succ j =>
            obtain ⟨hQj, _, _, _, _⟩ := hQs j (by omega)
            obtain ⟨hujN, hvjN, _, _⟩ := ih1 j (by omega)
            obtain ⟨huj_lt, hvj_gt⟩ := ih2 j (by omega)
            refine ⟨Qfn j, Finset.mem_union_right _ hQj, ?_, by simp [Qfn], by simp [Qfn], ?_⟩
            · intro heq
              have := hQ_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 hm_lt) heq
              omega
            · intro z hz
              simp only [Qfn, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact shift_outside_posSide hrN humN hvmN hujN hsum_lt_vm (Or.inl huj_lt.le)
              · exact le_rfl
              · rw [shift_self]; omega
              · exact shift_outside_posSide hrN humN hvmN hvjN hsum_lt_vm (Or.inr hvj_gt.le)
        rcases hprev with ⟨P, hP, hPne, huP, hvP, hPside⟩
        have hQm_mem : Qfn m ∈ triangles N D ∪ quads N D := Finset.mem_union_right _ hQm
        rcases piece_edge_sides hQm_mem huv_m (by simp [Qfn]) (by simp [Qfn]) with h1 | h2
        · exact h1
        · exact absurd (posSide_unique hD hP hQm_mem (adj_symm huv_m) hvP huP
            (by simp [Qfn]) (by simp [Qfn]) hPside h2) hPne
      have hsu1 : shift N r (u m) < shift N r (u (m + 1)) ∧ shift N r (u (m + 1)) < shift N r (v m) := by
        have hle := hQ_pos (u (m + 1)) (by simp [Qfn])
        have hpos : 0 < shift N (u m) (u (m + 1)) := shift_pos humN hum1N hqprops.1.1.symm
        have hne : shift N (u m) (u (m + 1)) ≠ shift N (u m) (v m) :=
          fun h => hqprops.1.2.2.2.2.1 (shift_inj humN hum1N hvmN h)
        exact shift_between_of_posSide hrN humN hvmN hum1N hsum_lt_vm hpos (by omega)
      have hsv1 : shift N r (u m) < shift N r (v (m + 1)) ∧ shift N r (v (m + 1)) < shift N r (v m) := by
        have hle := hQ_pos (v (m + 1)) (by simp [Qfn])
        have hpos : 0 < shift N (u m) (v (m + 1)) := shift_pos humN hvm1N hqprops.1.2.1.symm
        have hne : shift N (u m) (v (m + 1)) ≠ shift N (u m) (v m) :=
          fun h => hqprops.1.2.2.2.2.2 (shift_inj humN hvm1N hvmN h)
        exact shift_between_of_posSide hrN humN hvmN hvm1N hsum_lt_vm hpos (by omega)
      have huv1_lt : shift N r (u (m + 1)) < shift N r (v (m + 1)) := by
        have hne : shift N r (u (m + 1)) ≠ shift N r (v (m + 1)) :=
          fun h => hqprops.1.2.2.2.1 (shift_inj hrN hum1N hvm1N h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · exfalso
          have hcyc := cyc4_of_shift_lt hrN humN hvm1N hum1N hvmN hsv1.1 hgt hsu1.2
          exact not_adj_cross hD humN hvm1N hum1N hvmN hcyc hu_m (adj_symm hv_m)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases eq_or_lt_of_le hi with rfl | hlt
        · exact ⟨hum1N, hvm1N, by omega, huv1_lt⟩
        · exact ih1 i (by omega)
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with rfl | hlt
        · exact ⟨hsu1.1, hsv1.2⟩
        · exact ih2 i hlt
  obtain ⟨h1, h2⟩ := hInd n le_rfl
  exact ⟨⟨n, r, u, v, hrN, hTri, fun i hi => (hQs i hi).1,
    fun i hi => (hQs i hi).2.1, fun i hi => (hQs i hi).2.2.1, huv_adj,
    hS, hcard0, fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2.1,
    hsu0_pos, fun i hi => (h1 i hi).2.2.2, fun i hi => (h2 i hi).1, fun i hi => (h2 i hi).2⟩⟩

/-! ### Monotonicity and frieze values on a `TowerWitness` -/

private lemma TowerWitness.u_strictMono {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i j : ℕ} (hij : i < j) (hj : j ≤ w.n) :
    shift N w.r (w.u i) < shift N w.r (w.u j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hij) with h | hlt
    · subst h; exact w.hu_mono i (by omega)
    · exact (ih hlt (by omega)).trans (w.hu_mono k (by omega))

private lemma TowerWitness.u_mono_le {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.n) :
    shift N w.r (w.u i) ≤ shift N w.r (w.u j) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (w.u_strictMono hlt hj).le

private lemma TowerWitness.v_strictAnti {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i j : ℕ} (hij : i < j) (hj : j ≤ w.n) :
    shift N w.r (w.v j) < shift N w.r (w.v i) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hij) with h | hlt
    · subst h; exact w.hv_anti i (by omega)
    · exact (w.hv_anti k (by omega)).trans (ih hlt (by omega))

private lemma TowerWitness.v_anti_le {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.n) :
    shift N w.r (w.v j) ≤ shift N w.r (w.v i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (w.v_strictAnti hlt hj).le

private lemma TowerWitness.u_lt_v_any {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i j : ℕ} (hi : i ≤ w.n) (hj : j ≤ w.n) :
    shift N w.r (w.u i) < shift N w.r (w.v j) :=
  lt_of_le_of_lt (w.u_mono_le hi le_rfl) (lt_of_lt_of_le (w.huv_lt w.n le_rfl) (w.v_anti_le hj le_rfl))

private lemma TowerWitness.u_pos {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i : ℕ} (hi : i ≤ w.n) :
    0 < shift N w.r (w.u i) :=
  lt_of_lt_of_le w.hu0_pos (w.u_mono_le (Nat.zero_le i) hi)

private lemma TowerWitness.v_pos {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i : ℕ} (hi : i ≤ w.n) :
    0 < shift N w.r (w.v i) :=
  (w.u_pos hi).trans (w.huv_lt i hi)

private def eps : ℤ√2 := 1 + Zsqrtd.sqrtd

private lemma isUnit_eps : IsUnit eps := by
  rw [isUnit_iff_exists_inv]
  refine ⟨Zsqrtd.sqrtd - 1, ?_⟩
  ext <;> simp [eps]

private lemma TowerWitness.frieze_fan {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    {f : ℕ → ℕ → ℤ√2} (w : TowerWitness N D S) (hf : IsFriezeOf N D f) :
    ∀ k ≤ w.n, F f w.r (w.u k) = eps ^ k ∧ F f w.r (w.v k) = eps ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    have hru0 : w.r ≠ w.u 0 := fun h => by
      have := w.hu0_pos; rw [← h, shift_self] at this; omega
    have hrv0 : w.r ≠ w.v 0 := fun h => by
      have := w.v_pos (Nat.zero_le w.n); rw [← h, shift_self] at this; omega
    exact ⟨by simp [F_eq_one_of_adj hf (triangle_adj w.hT (by simp) (by simp) hru0)],
           by simp [F_eq_one_of_adj hf (triangle_adj w.hT (by simp) (by simp) hrv0)]⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihu, ihv⟩ := ih (by omega)
    have hmlt : m < w.n := by omega
    have hqp := quad_cycle_props (w.hQ m hmlt) (w.hu_adj m hmlt) (w.huv_adj (m + 1) hm)
      (adj_symm (w.hv_adj m hmlt)) (adj_symm (w.huv_adj m (by omega)))
    obtain ⟨hdiag1, hdiag2⟩ := hqp.2.2.2.2.2 f hf
    have huv1 : F f (w.u m) (w.v m) = 1 := F_eq_one_of_adj hf (w.huv_adj m (by omega))
    have hu1 : F f (w.u m) (w.u (m + 1)) = 1 := F_eq_one_of_adj hf (w.hu_adj m hmlt)
    have hv1 : F f (w.v m) (w.v (m + 1)) = 1 := F_eq_one_of_adj hf (w.hv_adj m hmlt)
    have hcycu : Cyc4 w.r (w.u m) (w.u (m + 1)) (w.v m) :=
      cyc4_of_shift_lt w.hr w.hr (w.hu_lt m (by omega)) (w.hu_lt (m + 1) hm) (w.hv_lt m (by omega))
        (by rw [shift_self]; exact w.u_pos (by omega))
        (w.hu_mono m hmlt)
        (w.u_lt_v_any hm (by omega))
    have hcycv : Cyc4 w.r (w.u m) (w.v (m + 1)) (w.v m) :=
      cyc4_of_shift_lt w.hr w.hr (w.hu_lt m (by omega)) (w.hv_lt (m + 1) hm) (w.hv_lt m (by omega))
        (by rw [shift_self]; exact w.u_pos (by omega))
        (w.u_lt_v_any (by omega) hm)
        (w.hv_anti m hmlt)
    have hpu := ptolemy_cyc4 hf w.hr (w.hu_lt m (by omega)) (w.hu_lt (m + 1) hm) (w.hv_lt m (by omega)) hcycu
    have hpv := ptolemy_cyc4 hf w.hr (w.hu_lt m (by omega)) (w.hv_lt (m + 1) hm) (w.hv_lt m (by omega)) hcycv
    rw [huv1, ihu, ihv, hu1, F_symm f (w.u (m + 1)) (w.v m), F_symm f (w.v m) (w.u (m + 1)), hdiag2] at hpu
    rw [huv1, ihu, ihv, F_symm f (w.v (m + 1)) (w.v m), hv1, hdiag1] at hpv
    constructor
    · rw [mul_one] at hpu; rw [hpu, pow_succ]; dsimp [eps]; ring
    · rw [mul_one] at hpv; rw [hpv, pow_succ]; dsimp [eps]; ring

/-! ### Boundary cycle, rungs, and fan chords of a tower -/

private def TowerWitness.bdry {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) (j : ℕ) : ℕ :=
  if j = 0 then w.r
  else if j ≤ w.n + 1 then w.u (j - 1)
  else w.v (2 * w.n + 2 - j)

private lemma TowerWitness.bdry_zero {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : w.bdry 0 = w.r := by
  simp [TowerWitness.bdry]

private lemma TowerWitness.bdry_u {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ w.n + 1) :
    w.bdry j = w.u (j - 1) := by
  dsimp [TowerWitness.bdry]
  rw [if_neg (by omega), if_pos h2]

private lemma TowerWitness.bdry_v {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {j : ℕ} (h1 : w.n + 2 ≤ j) :
    w.bdry j = w.v (2 * w.n + 2 - j) := by
  dsimp [TowerWitness.bdry]
  rw [if_neg (by omega), if_neg (by omega)]

private lemma TowerWitness.bdry_lt {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {j : ℕ} (hj : j < 2 * w.n + 3) : w.bdry j < N := by
  dsimp [TowerWitness.bdry]
  split_ifs
  · exact w.hr
  · exact w.hu_lt _ (by omega)
  · exact w.hv_lt _ (by omega)

private lemma TowerWitness.bdry_strictMono {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {i j : ℕ} (hij : i < j) (hj : j < 2 * w.n + 3) :
    shift N w.r (w.bdry i) < shift N w.r (w.bdry j) := by
  dsimp [TowerWitness.bdry]
  split_ifs
  · omega
  · rw [shift_self]; exact w.u_pos (by omega)
  · rw [shift_self]; exact w.v_pos (by omega)
  · omega
  · exact w.u_strictMono (by omega) (by omega)
  · exact w.u_lt_v_any (by omega) (by omega)
  · omega
  · omega
  · exact w.v_strictAnti (by omega) (by omega)

private lemma TowerWitness.bdry_adj {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {j : ℕ} (hj : j < 2 * w.n + 3) :
    Adj N D (w.bdry j) (w.bdry ((j + 1) % (2 * w.n + 3))) := by
  by_cases h0 : j = 0
  · subst h0
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < 2 * w.n + 3), w.bdry_zero, w.bdry_u (by omega) (by omega)]
    have hne : w.r ≠ w.u 0 := fun h => by have := w.hu0_pos; rw [← h, shift_self] at this; omega
    exact triangle_adj w.hT (by simp) (by simp) hne
  by_cases h1 : j ≤ w.n
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * w.n + 3),
      w.bdry_u (by omega) (by omega), w.bdry_u (by omega) (by omega)]
    have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [hsub]
    exact w.hu_adj (j - 1) (by omega)
  by_cases h2 : j = w.n + 1
  · subst h2
    rw [Nat.mod_eq_of_lt (by omega : w.n + 1 + 1 < 2 * w.n + 3),
      w.bdry_u (by omega) le_rfl, w.bdry_v (by omega)]
    have hsub1 : w.n + 1 - 1 = w.n := by omega
    have hsub2 : 2 * w.n + 2 - (w.n + 1 + 1) = w.n := by omega
    rw [hsub1, hsub2]
    exact w.huv_adj w.n le_rfl
  by_cases h3 : j < 2 * w.n + 2
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * w.n + 3),
      w.bdry_v (by omega), w.bdry_v (by omega)]
    have hk : 2 * w.n + 2 - (j + 1) < w.n := by omega
    have hsub : 2 * w.n + 2 - j = (2 * w.n + 2 - (j + 1)) + 1 := by omega
    rw [hsub]
    exact adj_symm (w.hv_adj (2 * w.n + 2 - (j + 1)) hk)
  · have hj_eq : j = 2 * w.n + 2 := by omega
    subst hj_eq
    have hmod : (2 * w.n + 2 + 1) % (2 * w.n + 3) = 0 := by
      have : 2 * w.n + 2 + 1 = 2 * w.n + 3 := by omega
      rw [this, Nat.mod_self]
    rw [hmod, w.bdry_v (by omega), w.bdry_zero]
    have hsub : 2 * w.n + 2 - (2 * w.n + 2) = 0 := by omega
    rw [hsub]
    have hne : w.v 0 ≠ w.r := fun h => by
      have := w.v_pos (Nat.zero_le w.n); rw [h, shift_self] at this; omega
    exact triangle_adj w.hT (by simp) (by simp) hne

private lemma TowerWitness.bdry_piece_inside {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {j : ℕ} (hj : j < 2 * w.n + 3) :
    ∃ G ∈ S, w.bdry j ∈ G ∧ w.bdry ((j + 1) % (2 * w.n + 3)) ∈ G ∧
      ∀ z ∈ G, shift N (w.bdry ((j + 1) % (2 * w.n + 3))) z ≤
        shift N (w.bdry ((j + 1) % (2 * w.n + 3))) (w.bdry j) := by
  by_cases h0 : j = 0
  · subst h0
    have hba : w.bdry 0 = w.r := w.bdry_zero
    have hbb : w.bdry ((0 + 1) % (2 * w.n + 3)) = w.u 0 := by
      rw [Nat.mod_eq_of_lt (by omega), w.bdry_u (by omega) (by omega)]
    rw [hba, hbb]
    refine ⟨{w.r, w.u 0, w.v 0}, w.tri_mem_S, by simp, by simp, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact le_rfl
    · rw [shift_self]; omega
    · exact shift_outside_posSide w.hr w.hr (w.hu_lt 0 (Nat.zero_le _)) (w.hv_lt 0 (Nat.zero_le _))
        (by rw [shift_self]; exact w.hu0_pos) (Or.inr (w.huv_lt 0 (Nat.zero_le _)).le)
  by_cases h1 : j ≤ w.n
  · let i := j - 1
    have hi : i < w.n := by omega
    have hba : w.bdry j = w.u i := w.bdry_u (by omega) (by omega)
    have hbb : w.bdry ((j + 1) % (2 * w.n + 3)) = w.u (i + 1) := by
      rw [Nat.mod_eq_of_lt (by omega), w.bdry_u (by omega) (by omega)]
      congr 1; omega
    rw [hba, hbb]
    refine ⟨{w.u i, w.u (i + 1), w.v (i + 1), w.v i}, w.quad_mem_S hi, by simp, by simp, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact le_rfl
    · rw [shift_self]; omega
    · exact shift_outside_posSide w.hr (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
        (w.hv_lt (i + 1) (by omega)) (w.hu_mono i hi) (Or.inr (w.huv_lt (i + 1) (by omega)).le)
    · exact shift_outside_posSide w.hr (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
        (w.hv_lt i (by omega)) (w.hu_mono i hi) (Or.inr (w.u_lt_v_any (by omega) (by omega)).le)
  by_cases h2 : j = w.n + 1
  · subst h2
    have hba : w.bdry (w.n + 1) = w.u w.n := by
      rw [w.bdry_u (by omega) le_rfl]; rfl
    have hbb : w.bdry ((w.n + 1 + 1) % (2 * w.n + 3)) = w.v w.n := by
      rw [Nat.mod_eq_of_lt (by omega), w.bdry_v (by omega)]; congr 1; omega
    rw [hba, hbb]
    by_cases hn0 : w.n = 0
    · refine ⟨{w.r, w.u 0, w.v 0}, w.tri_mem_S, by rw [hn0]; simp, by rw [hn0]; simp, ?_⟩
      intro z hz; rw [hn0]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact shift_outside_posSide w.hr (w.hu_lt 0 (Nat.zero_le _)) (w.hv_lt 0 (Nat.zero_le _))
          w.hr (w.huv_lt 0 (Nat.zero_le _)) (Or.inl (by rw [shift_self]; omega))
      · exact le_rfl
      · rw [shift_self]; omega
    · let m := w.n - 1
      have hm_lt : m < w.n := by omega
      have hmn : m + 1 = w.n := by omega
      refine ⟨{w.u m, w.u (m + 1), w.v (m + 1), w.v m}, w.quad_mem_S hm_lt,
        by rw [hmn]; simp, by rw [hmn]; simp, ?_⟩
      intro z hz; rw [← hmn]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact shift_outside_posSide w.hr (w.hu_lt (m + 1) (by omega)) (w.hv_lt (m + 1) (by omega))
          (w.hu_lt m (by omega)) (w.huv_lt (m + 1) (by omega)) (Or.inl (w.hu_mono m hm_lt).le)
      · exact le_rfl
      · rw [shift_self]; omega
      · exact shift_outside_posSide w.hr (w.hu_lt (m + 1) (by omega)) (w.hv_lt (m + 1) (by omega))
          (w.hv_lt m (by omega)) (w.huv_lt (m + 1) (by omega)) (Or.inr (w.hv_anti m hm_lt).le)
  by_cases h3 : j < 2 * w.n + 2
  · let i := 2 * w.n + 2 - (j + 1)
    have hi : i < w.n := by omega
    have hba : w.bdry j = w.v (i + 1) := by
      rw [w.bdry_v (by omega)]; congr 1; omega
    have hbb : w.bdry ((j + 1) % (2 * w.n + 3)) = w.v i := by
      rw [Nat.mod_eq_of_lt (by omega), w.bdry_v (by omega)]
    rw [hba, hbb]
    refine ⟨{w.u i, w.u (i + 1), w.v (i + 1), w.v i}, w.quad_mem_S hi, by simp, by simp, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact shift_outside_posSide w.hr (w.hv_lt (i + 1) (by omega)) (w.hv_lt i (by omega))
        (w.hu_lt i (by omega)) (w.hv_anti i hi) (Or.inl (w.u_lt_v_any (by omega) (by omega)).le)
    · exact shift_outside_posSide w.hr (w.hv_lt (i + 1) (by omega)) (w.hv_lt i (by omega))
        (w.hu_lt (i + 1) (by omega)) (w.hv_anti i hi) (Or.inl (w.huv_lt (i + 1) (by omega)).le)
    · exact le_rfl
    · rw [shift_self]; omega
  · have hj_eq : j = 2 * w.n + 2 := by omega
    subst hj_eq
    have hba : w.bdry (2 * w.n + 2) = w.v 0 := by
      rw [w.bdry_v (by omega)]; congr 1; omega
    have hbb : w.bdry ((2 * w.n + 2 + 1) % (2 * w.n + 3)) = w.r := by
      have : 2 * w.n + 2 + 1 = 2 * w.n + 3 := by omega
      rw [this, Nat.mod_self, w.bdry_zero]
    rw [hba, hbb]
    refine ⟨{w.r, w.u 0, w.v 0}, w.tri_mem_S, by simp, by simp, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [shift_self]; omega
    · exact (w.huv_lt 0 (Nat.zero_le _)).le
    · exact le_rfl

private def TowerWitness.rungs {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : Finset (ℕ × ℕ) :=
  (Finset.range w.n).image fun i => ord (w.u i) (w.v i)

private def TowerWitness.fan {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 w.n).image fun i => ord w.r (w.u i)) ∪
  ((Finset.Icc 1 w.n).image fun i => ord w.r (w.v i))

private lemma TowerWitness.rungs_subset_D {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : w.rungs ⊆ D := by
  intro e he
  rcases Finset.mem_image.1 he with ⟨i, hi, rfl⟩
  have hi' : i < w.n := Finset.mem_range.1 hi
  have hcyc : Cyc4 w.r (w.u i) (w.u (i + 1)) (w.v i) :=
    cyc4_of_shift_lt w.hr w.hr (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega)) (w.hv_lt i (by omega))
      (by rw [shift_self]; exact w.u_pos (by omega))
      (w.hu_mono i hi')
      (w.u_lt_v_any (by omega) (by omega))
  have hd : IsDiagonal N (ord (w.u i) (w.v i)) :=
    isDiagonal_ord_of_cyc4 (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
      (w.hv_lt i (by omega)) w.hr (cyc4_rot hcyc)
  exact mem_D_of_adj_of_isDiagonal (w.huv_adj i (by omega)) hd

private lemma TowerWitness.rungs_card {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : w.rungs.card = w.n := by
  rw [TowerWitness.rungs, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  have hi' : i < w.n := Finset.mem_range.1 hi
  have hj' : j < w.n := Finset.mem_range.1 hj
  have hpair : (w.u i = w.u j ∧ w.v i = w.v j) ∨ (w.u i = w.v j ∧ w.v i = w.u j) := by
    simp only [ord, Prod.mk.injEq] at heq; omega
  rcases hpair with ⟨hu, _⟩ | ⟨huv, _⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := w.u_strictMono h (by omega); rw [hu] at this; omega
    · have := w.u_strictMono h (by omega); rw [hu] at this; omega
  · have := w.u_lt_v_any (by omega : i ≤ w.n) (by omega : j ≤ w.n)
    rw [huv] at this; omega

private lemma TowerWitness.fan_card {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) : w.fan.card = 2 * w.n := by
  have hdisj : Disjoint ((Finset.Icc 1 w.n).image fun i => ord w.r (w.u i))
      ((Finset.Icc 1 w.n).image fun i => ord w.r (w.v i)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.1 h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨j, hj, heq⟩
    simp only [Finset.mem_Icc] at hi hj
    have hru : w.r ≠ w.u i := fun h => by
      have := w.u_pos hi.2; rw [← h, shift_self] at this; omega
    have hrv : w.r ≠ w.v j := fun h => by
      have := w.v_pos hj.2; rw [← h, shift_self] at this; omega
    have heq' : w.u i = w.v j := by simp only [ord, Prod.mk.injEq] at heq; omega
    have := w.u_lt_v_any hi.2 hj.2; rw [heq'] at this; omega
  have hc1 : ((Finset.Icc 1 w.n).image fun i => ord w.r (w.u i)).card = w.n := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have hru : w.r ≠ w.u i := fun h => by
        have := w.u_pos hi.2; rw [← h, shift_self] at this; omega
      have hru' : w.r ≠ w.u j := fun h => by
        have := w.u_pos hj.2; rw [← h, shift_self] at this; omega
      have hu : w.u i = w.u j := by simp only [ord, Prod.mk.injEq] at heq; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := w.u_strictMono h hj.2; rw [hu] at this; omega
      · have := w.u_strictMono h hi.2; rw [hu] at this; omega
  have hc2 : ((Finset.Icc 1 w.n).image fun i => ord w.r (w.v i)).card = w.n := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have hrv : w.r ≠ w.v i := fun h => by
        have := w.v_pos hi.2; rw [← h, shift_self] at this; omega
      have hrv' : w.r ≠ w.v j := fun h => by
        have := w.v_pos hj.2; rw [← h, shift_self] at this; omega
      have hv : w.v i = w.v j := by simp only [ord, Prod.mk.injEq] at heq; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := w.v_strictAnti h hj.2; rw [hv] at this; omega
      · have := w.v_strictAnti h hi.2; rw [hv] at this; omega
  rw [TowerWitness.fan, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega

private lemma TowerWitness.fan_isDiagonal_and_not_adj {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset ℕ)} (w : TowerWitness N D S) (hD : IsNoncrossing N D)
    {e : ℕ × ℕ} (he : e ∈ w.fan) :
    IsDiagonal N e ∧ e ∉ D := by
  have aux : ∀ x, x < N → shift N w.r (w.u 0) < shift N w.r x →
      shift N w.r x < shift N w.r (w.v 0) →
      IsDiagonal N (ord w.r x) ∧ ord w.r x ∉ D := by
    intro x hx h1 h2
    have hcyc : Cyc4 w.r (w.u 0) x (w.v 0) :=
      cyc4_of_shift_lt w.hr w.hr (w.hu_lt 0 (Nat.zero_le _)) hx (w.hv_lt 0 (Nat.zero_le _))
        (by rw [shift_self]; exact w.hu0_pos) h1 h2
    have hd := isDiagonal_ord_of_cyc4 w.hr (w.hu_lt 0 (Nat.zero_le _)) hx (w.hv_lt 0 (Nat.zero_le _)) hcyc
    refine ⟨hd, fun hmem => ?_⟩
    have hadj : Adj N D w.r x := by
      have hne : w.r ≠ x := fun h => by rw [← h, shift_self] at h1; have := w.hu0_pos; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; refine ⟨hlt, hx, Or.inr (Or.inr ?_)⟩
        rwa [ord, min_eq_left hlt.le, max_eq_right hlt.le] at hmem
      · right; refine ⟨hgt, w.hr, Or.inr (Or.inr ?_)⟩
        rwa [ord, min_eq_right hgt.le, max_eq_left hgt.le] at hmem
    exact not_adj_cross hD w.hr (w.hu_lt 0 (Nat.zero_le _)) hx (w.hv_lt 0 (Nat.zero_le _))
      hcyc hadj (w.huv_adj 0 (Nat.zero_le _))
  rcases Finset.mem_union.1 he with h1 | h2
  · rcases Finset.mem_image.1 h1 with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    exact aux (w.u k) (w.hu_lt k hk.2) (w.u_strictMono (by omega) hk.2) (w.u_lt_v_any hk.2 (Nat.zero_le _))
  · rcases Finset.mem_image.1 h2 with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    exact aux (w.v k) (w.hv_lt k hk.2) (w.u_lt_v_any (Nat.zero_le _) hk.2) (w.v_strictAnti (by omega) hk.2)

private lemma TowerWitness.fan_isUnit {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    {f : ℕ → ℕ → ℤ√2} (w : TowerWitness N D S) (hf : IsFriezeOf N D f)
    {e : ℕ × ℕ} (he : e ∈ w.fan) : IsUnit (f e.1 e.2) := by
  rcases Finset.mem_union.1 he with h1 | h2
  · rcases Finset.mem_image.1 h1 with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    have hval := (w.frieze_fan hf k hk.2).1
    dsimp [ord]
    change IsUnit (F f w.r (w.u k))
    rw [hval]
    exact isUnit_eps.pow k
  · rcases Finset.mem_image.1 h2 with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    have hval := (w.frieze_fan hf k hk.2).2
    dsimp [ord]
    change IsUnit (F f w.r (w.v k))
    rw [hval]
    exact isUnit_eps.pow k

private lemma TowerWitness.fan_noncrossing_self {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset ℕ)} (w : TowerWitness N D S)
    {e e' : ℕ × ℕ} (he : e ∈ w.fan) (he' : e' ∈ w.fan) :
    ¬ (e.1 < e'.1 ∧ e'.1 < e.2 ∧ e.2 < e'.2) := by
  have hend : ∀ a ∈ w.fan, a.1 = w.r ∨ a.2 = w.r := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h <;>
      rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩ <;>
      dsimp [ord] <;> omega
  rcases hend e he with h1 | h1 <;> rcases hend e' he' with h2 | h2 <;> omega

private lemma TowerWitness.vertex_pos {N : ℕ} {D : Finset (ℕ × ℕ)} {S : Finset (Finset ℕ)}
    (w : TowerWitness N D S) {x : ℕ} (hx : x < N) :
    (∃ j < 2 * w.n + 3, x = w.bdry j) ∨
    (∃ j < 2 * w.n + 3,
      0 < shift N (w.bdry j) x ∧
      shift N (w.bdry j) x < shift N (w.bdry j) (w.bdry ((j + 1) % (2 * w.n + 3)))) := by
  by_cases hm : ∃ j < 2 * w.n + 3, x = w.bdry j
  · exact Or.inl hm
  right
  let A := (Finset.range (2 * w.n + 3)).filter fun j => shift N w.r (w.bdry j) ≤ shift N w.r x
  have h0A : 0 ∈ A := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by
    rw [w.bdry_zero, shift_self]; omega⟩
  let j := A.max' ⟨0, h0A⟩
  have hjA : j ∈ A := Finset.max'_mem A ⟨0, h0A⟩
  simp only [A, Finset.mem_filter, Finset.mem_range] at hjA
  have hj_lt : j < 2 * w.n + 3 := hjA.1
  have hle : shift N w.r (w.bdry j) ≤ shift N w.r x := hjA.2
  have hne : x ≠ w.bdry j := fun h => hm ⟨j, hj_lt, h⟩
  have hlt : shift N w.r (w.bdry j) < shift N w.r x := by
    have hne' : shift N w.r (w.bdry j) ≠ shift N w.r x :=
      fun h => hne (shift_inj w.hr hx (w.bdry_lt hj_lt) h.symm)
    omega
  refine ⟨j, hj_lt, shift_pos (w.bdry_lt hj_lt) hx hne, ?_⟩
  by_cases hlast : j + 1 < 2 * w.n + 3
  · have hmod : (j + 1) % (2 * w.n + 3) = j + 1 := Nat.mod_eq_of_lt hlast
    rw [hmod]
    have hgt : shift N w.r x < shift N w.r (w.bdry (j + 1)) := by
      by_contra hge
      push Not at hge
      have hmem : j + 1 ∈ A := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlast, hge⟩
      have := Finset.le_max' A (j + 1) hmem
      omega
    have h1 := (shift_in_arc_iff w.hr (w.bdry_lt hj_lt) (w.bdry_lt hlast) hx
      (w.bdry_strictMono (Nat.lt_succ_self j) hlast)).2 ⟨hle, hgt.le⟩
    have hne2 : x ≠ w.bdry (j + 1) := fun h => hm ⟨j + 1, hlast, h⟩
    have hne3 : shift N (w.bdry j) x ≠ shift N (w.bdry j) (w.bdry (j + 1)) :=
      fun h => hne2 (shift_inj (w.bdry_lt hj_lt) hx (w.bdry_lt hlast) h)
    omega
  · have hj_eq : j = 2 * w.n + 2 := by omega
    have hmod : (j + 1) % (2 * w.n + 3) = 0 := by
      have : j + 1 = 2 * w.n + 3 := by omega
      rw [this, Nat.mod_self]
    rw [hmod, w.bdry_zero]
    have hbj_pos : 0 < shift N w.r (w.bdry j) := by
      have h := w.bdry_strictMono (show 0 < j by omega) hj_lt
      rwa [w.bdry_zero, shift_self] at h
    have hbj_lt : w.bdry j < N := w.bdry_lt hj_lt
    have hxr : x ≠ w.r := fun h => hm ⟨0, by omega, by rw [w.bdry_zero, h]⟩
    dsimp [shift] at hlt hbj_pos ⊢
    by_cases h1 : w.r ≤ w.bdry j <;> by_cases h2 : w.r ≤ x <;>
      by_cases h3 : w.bdry j ≤ x <;> by_cases h4 : w.bdry j ≤ w.r <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at hlt hbj_pos ⊢ <;> omega

private lemma TowerWitness.fan_cross_D_mem_rungs {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset ℕ)} (w : TowerWitness N D S) (hD : IsNoncrossing N D)
    {e e' : ℕ × ℕ} (he : e ∈ w.fan) (he' : e' ∈ D)
    (hcross : (e.1 < e'.1 ∧ e'.1 < e.2 ∧ e.2 < e'.2) ∨ (e'.1 < e.1 ∧ e.1 < e'.2 ∧ e'.2 < e.2)) :
    e' ∈ w.rungs := by
  have hd' : IsDiagonal N e' := hD.1 e' he'
  have ha'N : e'.1 < N := by dsimp [IsDiagonal] at hd'; omega
  have hb'N : e'.2 < N := hd'.2.1
  have hadj' : Adj N D e'.1 e'.2 := Or.inl ⟨by dsimp [IsDiagonal] at hd'; omega, hb'N, Or.inr (Or.inr he')⟩
  have hord' : e' = ord e'.1 e'.2 := by
    dsimp [IsDiagonal] at hd'; ext <;> dsimp [ord] <;> omega
  have hex : ∃ x, e = ord w.r x ∧ x < N ∧
      ((∃ k, 1 ≤ k ∧ k ≤ w.n ∧ x = w.u k) ∨ (∃ k, 1 ≤ k ∧ k ≤ w.n ∧ x = w.v k)) := by
    rcases Finset.mem_union.1 he with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      exact ⟨w.u k, rfl, w.hu_lt k hk.2, Or.inl ⟨k, hk.1, hk.2, rfl⟩⟩
    · rcases Finset.mem_image.1 h2 with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      exact ⟨w.v k, rfl, w.hv_lt k hk.2, Or.inr ⟨k, hk.1, hk.2, rfl⟩⟩
  rcases hex with ⟨x, rfl, hxN, hxuv⟩
  have hsep : ∃ p q, p < N ∧ q < N ∧ ord p q = e' ∧ Adj N D p q ∧
      0 < shift N w.r p ∧ shift N w.r p < shift N w.r x ∧ shift N w.r x < shift N w.r q := by
    have hcyc : Cyc4 w.r e'.1 x e'.2 ∨ Cyc4 w.r e'.2 x e'.1 := by
      rcases le_total w.r x with hrx | hxr
      · simp only [ord, min_eq_left hrx, max_eq_right hrx] at hcross
        rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩)))
      · simp only [ord, min_eq_right hxr, max_eq_left hxr] at hcross
        rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
        · exact Or.inl (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    rcases hcyc with hc | hc
    · have hs := cyc4_shift w.hr w.hr ha'N hxN hb'N hc
      rw [shift_self] at hs
      rcases hs with ⟨h1, h2, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
      · exact ⟨e'.1, e'.2, ha'N, hb'N, hord'.symm, hadj', h1, h2, h3⟩
      · omega
      · omega
      · omega
    · have hs := cyc4_shift w.hr w.hr hb'N hxN ha'N hc
      rw [shift_self] at hs
      rcases hs with ⟨h1, h2, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
      · exact ⟨e'.2, e'.1, hb'N, ha'N, by rw [ord_symm, ← hord'], adj_symm hadj', h1, h2, h3⟩
      · omega
      · omega
      · omega
  rcases hsep with ⟨p, q, hpN, hqN, hpq_eq, hpq_adj, hsp0, hspx, hsxq⟩
  have hmem_bdry : ∀ z y, z < N → y < N → Adj N D z y →
      0 < shift N w.r z →
      (shift N w.r z < shift N w.r x ∧ shift N w.r x < shift N w.r y ∨
       shift N w.r y < shift N w.r x ∧ shift N w.r x < shift N w.r z) →
      0 < shift N w.r y →
      ∃ j < 2 * w.n + 3, z = w.bdry j := by
    intro z y hzN hyN hzy hsz0 hxy hsy0
    rcases w.vertex_pos hzN with h | ⟨j, hj, h1, h2⟩
    · exact h
    · exfalso
      have haN := w.bdry_lt hj
      have hbN := w.bdry_lt (Nat.mod_lt (j + 1) (by omega))
      have hab_adj := w.bdry_adj hj
      have hx_bdry : ∃ jx < 2 * w.n + 3, x = w.bdry jx ∧ 1 ≤ jx ∧ jx < 2 * w.n + 2 := by
        rcases hxuv with ⟨k, hk1, hkn, rfl⟩ | ⟨k, hk1, hkn, rfl⟩
        · exact ⟨k + 1, by omega, by rw [w.bdry_u (by omega) (by omega)]; simp, by omega, by omega⟩
        · exact ⟨2 * w.n + 2 - k, by omega,
            by rw [w.bdry_v (by omega)]; congr 1; omega, by omega, by omega⟩
      rcases hx_bdry with ⟨jx, hjx, hxeq, hjx1, hjx2⟩
      rw [hxeq] at hxy
      by_cases hlast : j + 1 < 2 * w.n + 3
      · have hm : (j + 1) % (2 * w.n + 3) = j + 1 := Nat.mod_eq_of_lt hlast
        rw [hm] at h2 hbN hab_adj
        have hbet := shift_between_of_posSide w.hr haN hbN hzN
          (w.bdry_strictMono (Nat.lt_succ_self j) hlast) h1 h2
        have hnot_in : shift N w.r (w.bdry jx) ≤ shift N w.r (w.bdry j) ∨
            shift N w.r (w.bdry (j + 1)) ≤ shift N w.r (w.bdry jx) := by
          rcases le_or_gt jx j with hle | hgt
          · left
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact (w.bdry_strictMono hlt hj).le
          · right
            rcases eq_or_lt_of_le (show j + 1 ≤ jx by omega) with heq | hlt
            · rw [heq]
            · exact (w.bdry_strictMono hlt hjx).le
        rcases hxy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hy_gt : shift N w.r (w.bdry (j + 1)) < shift N w.r y := by omega
          have hcyc := cyc4_of_shift_lt w.hr haN hzN hbN hyN hbet.1 hbet.2 hy_gt
          exact not_adj_cross hD haN hzN hbN hyN hcyc hab_adj hzy
        · have hy_lt : shift N w.r y < shift N w.r (w.bdry j) := by omega
          have hcyc := cyc4_of_shift_lt w.hr hyN haN hzN hbN hy_lt hbet.1 hbet.2
          exact not_adj_cross hD hyN haN hzN hbN hcyc (adj_symm hzy) hab_adj
      · have hj_eq : j = 2 * w.n + 2 := by omega
        have hm : (j + 1) % (2 * w.n + 3) = 0 := by
          have : j + 1 = 2 * w.n + 3 := by omega
          rw [this, Nat.mod_self]
        rw [hm, w.bdry_zero] at h2 hbN hab_adj
        have ha_gt_x : shift N w.r (w.bdry jx) < shift N w.r (w.bdry j) :=
          w.bdry_strictMono (by omega) hj
        have hsz_gt : shift N w.r (w.bdry j) < shift N w.r z := by
          have hrN := w.hr
          have ha_pos : 0 < shift N w.r (w.bdry j) := by
            have := w.bdry_strictMono (show 0 < j by omega) hj
            rwa [w.bdry_zero, shift_self] at this
          dsimp [shift] at h1 h2 ha_pos ⊢
          by_cases c1 : w.r ≤ w.bdry j <;> by_cases c2 : w.r ≤ z <;>
            by_cases c3 : w.bdry j ≤ z <;> by_cases c4 : w.bdry j ≤ w.r <;>
            simp only [c1, c2, c3, c4, ↓reduceIte] at h1 h2 ha_pos ⊢ <;> omega
        have hy_lt : shift N w.r y < shift N w.r (w.bdry j) := by omega
        have hcyc := cyc4_of_shift_lt w.hr w.hr hyN haN hzN
          (by rw [shift_self]; exact hsy0) hy_lt hsz_gt
        exact not_adj_cross hD w.hr hyN haN hzN hcyc (adj_symm hab_adj) (adj_symm hzy)
  obtain ⟨jp, hjp, hpeq⟩ := hmem_bdry p q hpN hqN hpq_adj hsp0 (Or.inl ⟨hspx, hsxq⟩) (by omega)
  obtain ⟨jq, hjq, hqeq⟩ := hmem_bdry q p hqN hpN (adj_symm hpq_adj) (by omega) (Or.inr ⟨hspx, hsxq⟩) hsp0
  subst hpeq hqeq
  have hjp0 : jp ≠ 0 := fun h => by subst h; rw [w.bdry_zero, shift_self] at hsp0; omega
  have hjq0 : jq ≠ 0 := fun h => by subst h; rw [w.bdry_zero, shift_self] at hsxq; omega
  have hquad_not_adj : ∀ i < w.n, ¬ Adj N D (w.u i) (w.v (i + 1)) ∧ ¬ Adj N D (w.u (i + 1)) (w.v i) := by
    intro i hi
    have hqp := quad_cycle_props (w.hQ i hi) (w.hu_adj i hi) (w.huv_adj (i + 1) (by omega))
      (adj_symm (w.hv_adj i hi)) (adj_symm (w.huv_adj i (by omega)))
    exact ⟨hqp.2.2.1, hqp.2.2.2.1⟩
  rcases hxuv with ⟨k, hk1, hkn, rfl⟩ | ⟨k, hk1, hkn, rfl⟩
  · have hjp_le : jp ≤ w.n + 1 := by
      by_contra hgt
      have h1 : w.bdry jp = w.v (2 * w.n + 2 - jp) := w.bdry_v (by omega)
      rw [h1] at hspx
      have := w.u_lt_v_any hkn (by omega : 2 * w.n + 2 - jp ≤ w.n)
      omega
    let i := jp - 1
    have hp_eq : w.bdry jp = w.u i := w.bdry_u (by omega) hjp_le
    rw [hp_eq] at hspx hpq_adj hpq_eq
    have hik : i < k := by
      by_contra hge
      have := w.u_mono_le (show k ≤ i by omega) (by omega)
      omega
    have hin : i < w.n := by omega
    by_cases hjq_le : jq ≤ w.n + 1
    · let j := jq - 1
      have hq_eq : w.bdry jq = w.u j := w.bdry_u (by omega) hjq_le
      rw [hq_eq] at hsxq hpq_adj
      have hkj : k < j := by
        by_contra hle
        have := w.u_mono_le (show j ≤ k by omega) hkn
        omega
      have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
        (w.hu_lt j (by omega)) (w.hv_lt (i + 1) (by omega))
        (w.hu_mono i hin) (w.u_strictMono (by omega) (by omega)) (w.u_lt_v_any (by omega) (by omega))
      exact absurd hcyc (fun h => not_adj_cross hD (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
        (w.hu_lt j (by omega)) (w.hv_lt (i + 1) (by omega)) h hpq_adj (w.huv_adj (i + 1) (by omega)))
    · let j := 2 * w.n + 2 - jq
      have hj_le : j ≤ w.n := by omega
      have hq_eq : w.bdry jq = w.v j := w.bdry_v (by omega)
      rw [hq_eq] at hpq_adj hpq_eq
      by_cases hij : j = i
      · rw [hij] at hpq_eq
        rw [← hpq_eq]
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hin, rfl⟩
      by_cases h1 : j = i + 1
      · rw [h1] at hpq_adj; exact absurd hpq_adj (hquad_not_adj i hin).1
      by_cases h2 : i + 1 < j
      · have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
          (w.hv_lt j hj_le) (w.hv_lt (i + 1) (by omega))
          (w.hu_mono i hin) (w.u_lt_v_any (by omega) hj_le) (w.v_strictAnti h2 hj_le)
        exact absurd hcyc (fun h => not_adj_cross hD (w.hu_lt i (by omega)) (w.hu_lt (i + 1) (by omega))
          (w.hv_lt j hj_le) (w.hv_lt (i + 1) (by omega)) h hpq_adj (w.huv_adj (i + 1) (by omega)))
      by_cases h3 : j + 1 = i
      · have hjn : j < w.n := by omega
        have hi_eq : i = j + 1 := by omega
        rw [hi_eq] at hpq_adj
        exact absurd hpq_adj (hquad_not_adj j hjn).2
      · have hi1 : 1 ≤ i := by omega
        have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt (i - 1) (by omega)) (w.hu_lt i (by omega))
          (w.hv_lt (i - 1) (by omega)) (w.hv_lt j hj_le)
          (w.u_strictMono (by omega) (by omega))
          (w.u_lt_v_any (by omega) (by omega))
          (w.v_strictAnti (by omega) (by omega))
        exact absurd hcyc (fun h => not_adj_cross hD (w.hu_lt (i - 1) (by omega)) (w.hu_lt i (by omega))
          (w.hv_lt (i - 1) (by omega)) (w.hv_lt j hj_le) h (w.huv_adj (i - 1) (by omega)) hpq_adj)
  · have hjq_gt : ¬ jq ≤ w.n + 1 := by
      intro hle
      have h1 : w.bdry jq = w.u (jq - 1) := w.bdry_u (by omega) hle
      rw [h1] at hsxq
      have := w.u_lt_v_any (by omega : jq - 1 ≤ w.n) hkn
      omega
    let i := 2 * w.n + 2 - jq
    have hq_eq : w.bdry jq = w.v i := w.bdry_v (by omega)
    rw [hq_eq] at hsxq hpq_adj hpq_eq
    have hik : i < k := by
      by_contra hge
      have := w.v_anti_le (show k ≤ i by omega) (by omega)
      omega
    have hin : i < w.n := by omega
    by_cases hjp_le : jp ≤ w.n + 1
    · let j := jp - 1
      have hj_le : j ≤ w.n := by omega
      have hp_eq : w.bdry jp = w.u j := w.bdry_u (by omega) hjp_le
      rw [hp_eq] at hpq_adj hpq_eq
      by_cases hij : j = i
      · rw [hij] at hpq_eq
        rw [← hpq_eq]
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hin, rfl⟩
      by_cases h1 : j = i + 1
      · rw [h1] at hpq_adj; exact absurd hpq_adj (hquad_not_adj i hin).2
      by_cases h2 : i + 1 < j
      · have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt (i + 1) (by omega)) (w.hu_lt j hj_le)
          (w.hv_lt (i + 1) (by omega)) (w.hv_lt i (by omega))
          (w.u_strictMono h2 hj_le) (w.u_lt_v_any hj_le (by omega)) (w.hv_anti i hin)
        exact absurd hcyc (fun h => not_adj_cross hD (w.hu_lt (i + 1) (by omega)) (w.hu_lt j hj_le)
          (w.hv_lt (i + 1) (by omega)) (w.hv_lt i (by omega)) h (w.huv_adj (i + 1) (by omega)) hpq_adj)
      by_cases h3 : j + 1 = i
      · have hjn : j < w.n := by omega
        have hi_eq : i = j + 1 := by omega
        rw [hi_eq] at hpq_adj
        exact absurd hpq_adj (hquad_not_adj j hjn).1
      · have hi1 : 1 ≤ i := by omega
        have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt j hj_le) (w.hu_lt (i - 1) (by omega))
          (w.hv_lt i (by omega)) (w.hv_lt (i - 1) (by omega))
          (w.u_strictMono (by omega) (by omega))
          (w.u_lt_v_any (by omega) (by omega))
          (w.v_strictAnti (by omega) (by omega))
        exact absurd hcyc (fun h => not_adj_cross hD (w.hu_lt j hj_le) (w.hu_lt (i - 1) (by omega))
          (w.hv_lt i (by omega)) (w.hv_lt (i - 1) (by omega)) h hpq_adj (w.huv_adj (i - 1) (by omega)))
    · let j := 2 * w.n + 2 - jp
      have hj_le : j ≤ w.n := by omega
      have hp_eq : w.bdry jp = w.v j := w.bdry_v (by omega)
      rw [hp_eq] at hspx hpq_adj
      have hkj : k < j := by
        by_contra hle
        have := w.v_anti_le (show j ≤ k by omega) hkn
        omega
      have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt (i + 1) (by omega)) (w.hv_lt j hj_le)
        (w.hv_lt (i + 1) (by omega)) (w.hv_lt i (by omega))
        (w.u_lt_v_any (by omega) hj_le) (w.v_strictAnti (by omega) hj_le) (w.hv_anti i hin)
      exact absurd hcyc (fun h => not_adj_cross hD (w.hu_lt (i + 1) (by omega)) (w.hv_lt j hj_le)
        (w.hv_lt (i + 1) (by omega)) (w.hv_lt i (by omega)) h (w.huv_adj (i + 1) (by omega)) hpq_adj)


/-! ### Inter-tower disjointness and noncrossing -/

/-- Any two distinct vertices of a triangle or quadrilateral are either adjacent, or share
two distinct non-adjacent common neighbors in the same piece. -/
private lemma piece_pair_adj_or_opp {N x y : ℕ} {D : Finset (ℕ × ℕ)} {F : Finset ℕ}
    (hF : F ∈ triangles N D ∪ quads N D) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    Adj N D x y ∨
      ∃ p q, p ∈ F ∧ q ∈ F ∧ p ≠ q ∧ Adj N D x p ∧ Adj N D x q ∧
        Adj N D p y ∧ Adj N D q y ∧ ¬ Adj N D p q := by
  rcases Finset.mem_union.1 hF with hT | hQ
  · exact Or.inl (triangle_adj hT hx hy hne)
  · simp only [quads, Finset.mem_filter] at hQ
    rcases hQ.2 with ⟨a, b, c, d, rfl, hq⟩
    obtain ⟨hab, hbc, hcd, _, _, hnac, hnbd⟩ := isQuad_props hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (Or.inl hq.1)
    · exact Or.inr ⟨b, d, by simp, by simp, by omega, Or.inl hq.1, Or.inl hq.2.2.2.1,
        Or.inl hq.2.1, Or.inr hq.2.2.1, hnbd⟩
    · exact Or.inl (Or.inl hq.2.2.2.1)
    · exact Or.inl (Or.inr hq.1)
    · exact absurd rfl hne
    · exact Or.inl (Or.inl hq.2.1)
    · exact Or.inr ⟨a, c, by simp, by simp, by omega, Or.inr hq.1, Or.inl hq.2.1,
        Or.inl hq.2.2.2.1, Or.inl hq.2.2.1, hnac⟩
    · exact Or.inr ⟨b, d, by simp, by simp, by omega, Or.inr hq.2.1, Or.inl hq.2.2.1,
        Or.inr hq.1, Or.inr hq.2.2.2.1, hnbd⟩
    · exact Or.inl (Or.inr hq.2.1)
    · exact absurd rfl hne
    · exact Or.inl (Or.inl hq.2.2.1)
    · exact Or.inl (Or.inr hq.2.2.2.1)
    · exact Or.inr ⟨a, c, by simp, by simp, by omega, Or.inr hq.2.2.2.1, Or.inr hq.2.2.1,
        Or.inl hq.1, Or.inr hq.2.1, hnac⟩
    · exact Or.inl (Or.inr hq.2.2.1)
    · exact absurd rfl hne

/-- Any piece `F` not belonging to tower `S` lies wholly in a single closed boundary arc of `w`. -/
private lemma TowerWitness.piece_not_mem_in_arc {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset ℕ)} (w : TowerWitness N D S) (hD : IsNoncrossing N D)
    {F : Finset ℕ} (hF : F ∈ triangles N D ∪ quads N D) (hnot : F ∉ S) :
    ∃ j < 2 * w.n + 3, ∀ y ∈ F,
      shift N (w.bdry j) y ≤ shift N (w.bdry j) (w.bdry ((j + 1) % (2 * w.n + 3))) := by
  by_cases hex : ∃ x ∈ F, ¬ ∃ j < 2 * w.n + 3, x = w.bdry j
  · rcases hex with ⟨x, hxF, hxnot⟩
    have hxN : x < N := mem_piece_lt hF hxF
    rcases (w.vertex_pos hxN).resolve_left hxnot with ⟨j, hj, h1, h2⟩
    let a := w.bdry j
    let b := w.bdry ((j + 1) % (2 * w.n + 3))
    have haN : a < N := w.bdry_lt hj
    have hbN : b < N := w.bdry_lt (Nat.mod_lt _ (by omega))
    have hab_adj : Adj N D a b := w.bdry_adj hj
    have hnbr_in : ∀ z, z < N → Adj N D x z → shift N a z ≤ shift N a b := by
      intro z hzN hxz
      by_contra hgt
      push Not at hgt
      have hcyc := cyc4_of_shift_lt haN haN hxN hbN hzN (by rw [shift_self]; exact h1) h2 hgt
      exact not_adj_cross hD haN hxN hbN hzN hcyc hab_adj hxz
    refine ⟨j, hj, fun y hyF => ?_⟩
    by_cases hyx : y = x
    · subst hyx; exact h2.le
    rcases piece_pair_adj_or_opp hF hxF hyF (Ne.symm hyx) with hadj | ⟨p, q, hpF, hqF, hpq, hxp, hxq, hpy, hqy, hnpq⟩
    · exact hnbr_in y (mem_piece_lt hF hyF) hadj
    · have hpN := mem_piece_lt hF hpF
      have hqN := mem_piece_lt hF hqF
      have hyN := mem_piece_lt hF hyF
      have hsp := hnbr_in p hpN hxp
      have hsq := hnbr_in q hqN hxq
      by_contra hgt
      push Not at hgt
      by_cases hp_int : 0 < shift N a p ∧ shift N a p < shift N a b
      · have hcyc := cyc4_of_shift_lt haN haN hpN hbN hyN
          (by rw [shift_self]; exact hp_int.1) hp_int.2 hgt
        exact not_adj_cross hD haN hpN hbN hyN hcyc hab_adj hpy
      by_cases hq_int : 0 < shift N a q ∧ shift N a q < shift N a b
      · have hcyc := cyc4_of_shift_lt haN haN hqN hbN hyN
          (by rw [shift_self]; exact hq_int.1) hq_int.2 hgt
        exact not_adj_cross hD haN hqN hbN hyN hcyc hab_adj hqy
      have hp_end : p = a ∨ p = b := by
        rcases Nat.eq_zero_or_pos (shift N a p) with h0 | hpos
        · exact Or.inl ((shift_eq_zero_iff haN hpN).1 h0)
        · have heq : shift N a p = shift N a b := by omega
          exact Or.inr (shift_inj haN hpN hbN heq)
      have hq_end : q = a ∨ q = b := by
        rcases Nat.eq_zero_or_pos (shift N a q) with h0 | hpos
        · exact Or.inl ((shift_eq_zero_iff haN hqN).1 h0)
        · have heq : shift N a q = shift N a b := by omega
          exact Or.inr (shift_inj haN hqN hbN heq)
      rcases hp_end with rfl | rfl <;> rcases hq_end with rfl | rfl
      · exact hpq rfl
      · exact hnpq hab_adj
      · exact hnpq (adj_symm hab_adj)
      · exact hpq rfl
  · -- Every vertex of `F` is a boundary vertex of `w` → derive `F ∈ S`, contradicting `hnot`.
    exfalso
    apply hnot
    push Not at hex
    have hF_ge3 : 3 ≤ F.card := by
      rcases Finset.mem_union.1 hF with hT | hQ
      · rw [triangle_card hT]
      · rw [quad_card hQ]; omega
    have hV_cases : ∀ x ∈ F, x = w.r ∨ ∃ k ≤ w.n, x = w.u k ∨ x = w.v k := by
      intro x hxF
      rcases hex x hxF with ⟨j, hj, rfl⟩
      by_cases h0 : j = 0
      · subst h0; exact Or.inl w.bdry_zero
      by_cases h1 : j ≤ w.n + 1
      · exact Or.inr ⟨j - 1, by omega, Or.inl (w.bdry_u (by omega) h1)⟩
      · exact Or.inr ⟨2 * w.n + 2 - j, by omega, Or.inr (w.bdry_v (by omega))⟩
    by_cases hrF : w.r ∈ F
    · -- Subcase 2a: `w.r ∈ F` → `F ⊆ {w.r, w.u 0, w.v 0}` → `F = {w.r, w.u 0, w.v 0} ∈ S`.
      have hnbr_r : ∀ z ∈ F, Adj N D w.r z → z = w.u 0 ∨ z = w.v 0 := by
        intro z hzF hrz
        rcases hV_cases z hzF with rfl | ⟨k, hkn, rfl | rfl⟩
        · exact absurd rfl (adj_ne hrz)
        · cases k with
          | zero => exact Or.inl rfl
          | succ m =>
            exfalso
            have hcyc := cyc4_of_shift_lt w.hr w.hr (w.hu_lt 0 (Nat.zero_le _)) (w.hu_lt (m + 1) hkn)
              (w.hv_lt 0 (Nat.zero_le _)) (by rw [shift_self]; exact w.hu0_pos)
              (w.u_strictMono (Nat.succ_pos m) hkn) (w.u_lt_v_any hkn (Nat.zero_le _))
            exact not_adj_cross hD w.hr (w.hu_lt 0 (Nat.zero_le _)) (w.hu_lt (m + 1) hkn)
              (w.hv_lt 0 (Nat.zero_le _)) hcyc hrz (w.huv_adj 0 (Nat.zero_le _))
        · cases k with
          | zero => exact Or.inr rfl
          | succ m =>
            exfalso
            have hcyc := cyc4_of_shift_lt w.hr w.hr (w.hu_lt 0 (Nat.zero_le _)) (w.hv_lt (m + 1) hkn)
              (w.hv_lt 0 (Nat.zero_le _)) (by rw [shift_self]; exact w.hu0_pos)
              (w.u_lt_v_any (Nat.zero_le _) hkn) (w.v_strictAnti (Nat.succ_pos m) hkn)
            exact not_adj_cross hD w.hr (w.hu_lt 0 (Nat.zero_le _)) (w.hv_lt (m + 1) hkn)
              (w.hv_lt 0 (Nat.zero_le _)) hcyc hrz (w.huv_adj 0 (Nat.zero_le _))
      have hsub : F ⊆ {w.r, w.u 0, w.v 0} := by
        intro y hyF
        by_cases hyr : y = w.r
        · simp [hyr]
        rcases piece_pair_adj_or_opp hF hrF hyF (Ne.symm hyr) with hadj | ⟨p, q, hpF, hqF, hpq, hrp, hrq, _, _, hnpq⟩
        · rcases hnbr_r y hyF hadj with rfl | rfl <;> simp
        · exfalso
          rcases hnbr_r p hpF hrp with rfl | rfl <;> rcases hnbr_r q hqF hrq with rfl | rfl
          · exact hpq rfl
          · exact hnpq (w.huv_adj 0 (Nat.zero_le _))
          · exact hnpq (adj_symm (w.huv_adj 0 (Nat.zero_le _)))
          · exact hpq rfl
      have hcard_tri : ({w.r, w.u 0, w.v 0} : Finset ℕ).card = 3 := triangle_card w.hT
      have hFeq : F = {w.r, w.u 0, w.v 0} := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hFeq]
      exact w.tri_mem_S
    · -- Subcase 2b: `w.r ∉ F`. Let `i` be the minimum `k ≤ w.n` with `w.u k ∈ F ∨ w.v k ∈ F`.
      have hex_k : ∃ k, k ≤ w.n ∧ (w.u k ∈ F ∨ w.v k ∈ F) := by
        obtain ⟨x, hxF⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
        rcases hV_cases x hxF with rfl | ⟨k, hkn, rfl | rfl⟩
        · exact absurd hxF hrF
        · exact ⟨k, hkn, Or.inl hxF⟩
        · exact ⟨k, hkn, Or.inr hxF⟩
      classical
      let i := Nat.find hex_k
      obtain ⟨hi_le, hi_mem⟩ := Nat.find_spec hex_k
      have hi_min : ∀ k < i, w.u k ∉ F ∧ w.v k ∉ F := by
        intro k hk
        have hnot' := Nat.find_min hex_k hk
        exact ⟨fun hu => hnot' ⟨by omega, Or.inl hu⟩, fun hv => hnot' ⟨by omega, Or.inr hv⟩⟩
      have hi_lt : i < w.n := by
        by_contra hge
        have hi_eq : i = w.n := by omega
        have hsub2 : F ⊆ {w.u w.n, w.v w.n} := by
          intro x hxF
          rcases hV_cases x hxF with rfl | ⟨k, hkn, rfl | rfl⟩
          · exact absurd hxF hrF
          · have : k = w.n := by
              by_contra hne
              exact (hi_min k (by omega)).1 hxF
            simp [this]
          · have : k = w.n := by
              by_contra hne
              exact (hi_min k (by omega)).2 hxF
            simp [this]
        have hle2 : F.card ≤ 2 := (Finset.card_le_card hsub2).trans
          ((Finset.card_insert_le _ _).trans (by simp))
        omega
      -- No vertex in `{w.u i, w.v i}` is `Adj` to any `y = u k` or `v k` with `i + 1 < k ≤ w.n`.
      have hno_far : ∀ t y, (t = w.u i ∨ t = w.v i) →
          (∃ k ≤ w.n, i + 1 < k ∧ (y = w.u k ∨ y = w.v k)) → ¬ Adj N D t y := by
        intro t y ht ⟨k, hkn, hik, hy⟩ hty
        have hy_lt : y < N := by rcases hy with rfl | rfl; exact w.hu_lt k hkn; exact w.hv_lt k hkn
        have hy_in : shift N w.r (w.u (i + 1)) < shift N w.r y ∧
            shift N w.r y < shift N w.r (w.v (i + 1)) := by
          rcases hy with rfl | rfl
          · exact ⟨w.u_strictMono hik hkn, w.u_lt_v_any hkn (by omega)⟩
          · exact ⟨w.u_lt_v_any (by omega) hkn, w.v_strictAnti hik hkn⟩
        rcases ht with rfl | rfl
        · have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt i hi_le) (w.hu_lt (i + 1) (by omega))
            hy_lt (w.hv_lt (i + 1) (by omega)) (w.hu_mono i hi_lt) hy_in.1 hy_in.2
          exact not_adj_cross hD (w.hu_lt i hi_le) (w.hu_lt (i + 1) (by omega))
            hy_lt (w.hv_lt (i + 1) (by omega)) hcyc hty (w.huv_adj (i + 1) (by omega))
        · have hcyc := cyc4_of_shift_lt w.hr (w.hu_lt (i + 1) (by omega)) hy_lt
            (w.hv_lt (i + 1) (by omega)) (w.hv_lt i hi_le) hy_in.1 hy_in.2 (w.hv_anti i hi_lt)
          exact not_adj_cross hD (w.hu_lt (i + 1) (by omega)) hy_lt
            (w.hv_lt (i + 1) (by omega)) (w.hv_lt i hi_le) hcyc (w.huv_adj (i + 1) (by omega)) (adj_symm hty)
      have hV_ge_i : ∀ y ∈ F,
          y ∈ ({w.u i, w.u (i + 1), w.v (i + 1), w.v i} : Finset ℕ) ∨
          ∃ k ≤ w.n, i + 1 < k ∧ (y = w.u k ∨ y = w.v k) := by
        intro y hyF
        rcases hV_cases y hyF with rfl | ⟨k, hkn, rfl | rfl⟩
        · exact absurd hyF hrF
        · by_cases hlt : k < i
          · exact absurd hyF (hi_min k hlt).1
          by_cases h0 : k = i
          · left; simp [h0]
          by_cases h1 : k = i + 1
          · left; simp [h1]
          · exact Or.inr ⟨k, hkn, by omega, Or.inl rfl⟩
        · by_cases hlt : k < i
          · exact absurd hyF (hi_min k hlt).2
          by_cases h0 : k = i
          · left; simp [h0]
          by_cases h1 : k = i + 1
          · left; simp [h1]
          · exact Or.inr ⟨k, hkn, by omega, Or.inr rfl⟩
      obtain ⟨z0, hz0F, hz0_eq⟩ : ∃ z0 ∈ F, z0 = w.u i ∨ z0 = w.v i := by
        rcases hi_mem with hu | hv
        · exact ⟨w.u i, hu, Or.inl rfl⟩
        · exact ⟨w.v i, hv, Or.inr rfl⟩
      have hsub : F ⊆ {w.u i, w.u (i + 1), w.v (i + 1), w.v i} := by
        intro y hyF
        rcases hV_ge_i y hyF with hin | hfar
        · exact hin
        · exfalso
          have hne : z0 ≠ y := by
            intro h; subst h
            rcases hfar with ⟨k, hkn, hik, h1 | h1⟩ <;> rcases hz0_eq with h2 | h2
            · have := w.u_strictMono (show i < k by omega) hkn; rw [← h2, h1] at this; omega
            · have := w.u_lt_v_any hkn hi_le; rw [← h1, ← h2] at this; omega
            · have := w.u_lt_v_any hi_le hkn; rw [← h1, ← h2] at this; omega
            · have := w.v_strictAnti (show i < k by omega) hkn; rw [← h2, h1] at this; omega
          rcases piece_pair_adj_or_opp hF hz0F hyF hne with hadj | ⟨p, q, hpF, hqF, hpq, hz0p, hz0q, hpy, hqy, hnpq⟩
          · exact hno_far z0 y hz0_eq hfar hadj
          · have hp_mid : p = w.u (i + 1) ∨ p = w.v (i + 1) := by
              rcases hV_ge_i p hpF with hpin | hpfar
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hpin
                rcases hpin with rfl | rfl | rfl | rfl
                · exact absurd hpy (hno_far (w.u i) y (Or.inl rfl) hfar)
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hpy (hno_far (w.v i) y (Or.inr rfl) hfar)
              · exact absurd hz0p (hno_far z0 p hz0_eq hpfar)
            have hq_mid : q = w.u (i + 1) ∨ q = w.v (i + 1) := by
              rcases hV_ge_i q hqF with hqin | hqfar
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hqin
                rcases hqin with rfl | rfl | rfl | rfl
                · exact absurd hqy (hno_far (w.u i) y (Or.inl rfl) hfar)
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hqy (hno_far (w.v i) y (Or.inr rfl) hfar)
              · exact absurd hz0q (hno_far z0 q hz0_eq hqfar)
            rcases hp_mid with rfl | rfl <;> rcases hq_mid with rfl | rfl
            · exact hpq rfl
            · exact hnpq (w.huv_adj (i + 1) (by omega))
            · exact hnpq (adj_symm (w.huv_adj (i + 1) (by omega)))
            · exact hpq rfl
      rcases Finset.mem_union.1 hF with hFT | hFQ
      · exact absurd hsub (quad_not_contains_triangle (w.hQ i hi_lt) hFT)
      · have hcard4 : F.card = 4 := quad_card hFQ
        have hQcard4 : ({w.u i, w.u (i + 1), w.v (i + 1), w.v i} : Finset ℕ).card = 4 :=
          quad_card (w.hQ i hi_lt)
        have hFeq : F = {w.u i, w.u (i + 1), w.v (i + 1), w.v i} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [hFeq]
        exact w.quad_mem_S hi_lt

/-- If a vertex `z` lies strictly in `OpenArc j` and also in closed `Arc j'`, then `j' = j`. -/
private lemma TowerWitness.arc_eq_of_mem_openArc {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset ℕ)} (w : TowerWitness N D S)
    {j j' z : ℕ} (hj : j < 2 * w.n + 3) (hj' : j' < 2 * w.n + 3) (hz : z < N)
    (hopen : 0 < shift N (w.bdry j) z ∧
      shift N (w.bdry j) z < shift N (w.bdry j) (w.bdry ((j + 1) % (2 * w.n + 3))))
    (hclosed : shift N (w.bdry j') z ≤ shift N (w.bdry j') (w.bdry ((j' + 1) % (2 * w.n + 3)))) :
    j' = j := by
  -- Characterize open arc `j` and closed arc `j'` in `shift N w.r` coordinates.
  have hopen_s : (j + 1 < 2 * w.n + 3 ∧ shift N w.r (w.bdry j) < shift N w.r z ∧
      shift N w.r z < shift N w.r (w.bdry (j + 1))) ∨
      (j = 2 * w.n + 2 ∧ shift N w.r (w.bdry (2 * w.n + 2)) < shift N w.r z) := by
    by_cases hlast : j + 1 < 2 * w.n + 3
    · left
      have hmod : (j + 1) % (2 * w.n + 3) = j + 1 := Nat.mod_eq_of_lt hlast
      rw [hmod] at hopen
      exact ⟨hlast, shift_between_of_posSide w.hr (w.bdry_lt hj) (w.bdry_lt hlast) hz
        (w.bdry_strictMono (Nat.lt_succ_self j) hlast) hopen.1 hopen.2⟩
    · right
      have hj_eq : j = 2 * w.n + 2 := by omega
      refine ⟨hj_eq, ?_⟩
      have hmod : (j + 1) % (2 * w.n + 3) = 0 := by
        have : j + 1 = 2 * w.n + 3 := by omega
        rw [this, Nat.mod_self]
      rw [hmod, w.bdry_zero] at hopen
      have ha_lt := w.bdry_lt hj
      have ha_pos : 0 < shift N w.r (w.bdry j) := by
        have := w.bdry_strictMono (show 0 < j by omega) hj
        rwa [w.bdry_zero, shift_self] at this
      have hrN := w.hr
      rw [hj_eq] at ha_lt ha_pos hopen
      dsimp [shift] at hopen ha_pos ⊢
      by_cases c1 : w.r ≤ w.bdry (2 * w.n + 2) <;> by_cases c2 : w.r ≤ z <;>
        by_cases c3 : w.bdry (2 * w.n + 2) ≤ z <;> by_cases c4 : w.bdry (2 * w.n + 2) ≤ w.r <;>
        simp only [c1, c2, c3, c4, ↓reduceIte] at hopen ha_pos ⊢ <;> omega
  have hclosed_s : (j' + 1 < 2 * w.n + 3 ∧ shift N w.r (w.bdry j') ≤ shift N w.r z ∧
      shift N w.r z ≤ shift N w.r (w.bdry (j' + 1))) ∨
      (j' = 2 * w.n + 2 ∧ (shift N w.r (w.bdry (2 * w.n + 2)) ≤ shift N w.r z ∨ shift N w.r z = 0)) := by
    by_cases hlast : j' + 1 < 2 * w.n + 3
    · left
      have hmod : (j' + 1) % (2 * w.n + 3) = j' + 1 := Nat.mod_eq_of_lt hlast
      rw [hmod] at hclosed
      exact ⟨hlast, (shift_in_arc_iff w.hr (w.bdry_lt hj') (w.bdry_lt hlast) hz
        (w.bdry_strictMono (Nat.lt_succ_self j') hlast)).1 hclosed⟩
    · right
      have hj'_eq : j' = 2 * w.n + 2 := by omega
      refine ⟨hj'_eq, ?_⟩
      have hmod : (j' + 1) % (2 * w.n + 3) = 0 := by
        have : j' + 1 = 2 * w.n + 3 := by omega
        rw [this, Nat.mod_self]
      rw [hmod, w.bdry_zero] at hclosed
      have ha_lt := w.bdry_lt hj'
      have ha_pos : 0 < shift N w.r (w.bdry j') := by
        have := w.bdry_strictMono (show 0 < j' by omega) hj'
        rwa [w.bdry_zero, shift_self] at this
      have hrN := w.hr
      rw [hj'_eq] at ha_lt ha_pos hclosed
      dsimp [shift] at hclosed ha_pos ⊢
      by_cases c1 : w.r ≤ w.bdry (2 * w.n + 2) <;> by_cases c2 : w.r ≤ z <;>
        by_cases c3 : w.bdry (2 * w.n + 2) ≤ z <;> by_cases c4 : w.bdry (2 * w.n + 2) ≤ w.r <;>
        simp only [c1, c2, c3, c4, ↓reduceIte] at hclosed ha_pos ⊢ <;> omega
  by_contra hne
  rcases hopen_s with ⟨hl1, h1, h2⟩ | ⟨rfl, h1⟩ <;> rcases hclosed_s with ⟨hl2, h3, h4⟩ | ⟨rfl, h3⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : shift N w.r (w.bdry (j' + 1)) ≤ shift N w.r (w.bdry j) := by
        rcases eq_or_lt_of_le (show j' + 1 ≤ j by omega) with heq | hlt'
        · rw [heq]
        · exact (w.bdry_strictMono hlt' hj).le
      omega
    · have hle : shift N w.r (w.bdry (j + 1)) ≤ shift N w.r (w.bdry j') := by
        rcases eq_or_lt_of_le (show j + 1 ≤ j' by omega) with heq | hlt'
        · rw [heq]
        · exact (w.bdry_strictMono hlt' hj').le
      omega
  · have hle : shift N w.r (w.bdry (j + 1)) ≤ shift N w.r (w.bdry (2 * w.n + 2)) := by
      rcases eq_or_lt_of_le (show j + 1 ≤ 2 * w.n + 2 by omega) with heq | hlt'
      · rw [heq]
      · exact (w.bdry_strictMono hlt' (by omega)).le
    omega
  · have hle : shift N w.r (w.bdry (j' + 1)) ≤ shift N w.r (w.bdry (2 * w.n + 2)) := by
      rcases eq_or_lt_of_le (show j' + 1 ≤ 2 * w.n + 2 by omega) with heq | hlt'
      · rw [heq]
      · exact (w.bdry_strictMono hlt' (by omega)).le
    omega
  · exact hne rfl

/-- Any vertex `z` of `w₁` (i.e. `w₁.bdry m`) lies outside `OpenArc j` of `w₁`. -/
private lemma TowerWitness.bdry_not_in_openArc {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset ℕ)} (w : TowerWitness N D S)
    {j m : ℕ} (hj : j < 2 * w.n + 3) (hm : m < 2 * w.n + 3) :
    shift N (w.bdry j) (w.bdry m) = 0 ∨
      shift N (w.bdry j) (w.bdry ((j + 1) % (2 * w.n + 3))) ≤ shift N (w.bdry j) (w.bdry m) := by
  by_contra h
  push Not at h
  have h1 : 0 < shift N (w.bdry j) (w.bdry m) := by omega
  have h2 : shift N (w.bdry j) (w.bdry m) < shift N (w.bdry j) (w.bdry ((j + 1) % (2 * w.n + 3))) := h.2
  by_cases hlast : j + 1 < 2 * w.n + 3
  · rw [Nat.mod_eq_of_lt hlast] at h2
    have hbet := shift_between_of_posSide w.hr (w.bdry_lt hj) (w.bdry_lt hlast) (w.bdry_lt hm)
      (w.bdry_strictMono (Nat.lt_succ_self j) hlast) h1 h2
    rcases le_or_gt m j with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := w.bdry_strictMono hlt hj; omega
    · rcases eq_or_lt_of_le (show j + 1 ≤ m by omega) with heq | hlt
      · rw [heq] at hbet; omega
      · have := w.bdry_strictMono hlt hm; omega
  · have hj_eq : j = 2 * w.n + 2 := by omega
    have hmod : (j + 1) % (2 * w.n + 3) = 0 := by
      have : j + 1 = 2 * w.n + 3 := by omega
      rw [this, Nat.mod_self]
    rw [hmod, w.bdry_zero] at h2
    have ha_lt := w.bdry_lt hj
    have hm_lt := w.bdry_lt hm
    have ha_pos : 0 < shift N w.r (w.bdry j) := by
      have := w.bdry_strictMono (show 0 < j by omega) hj
      rwa [w.bdry_zero, shift_self] at this
    have hsm_gt : shift N w.r (w.bdry j) < shift N w.r (w.bdry m) := by
      have hrN := w.hr
      dsimp [shift] at h1 h2 ha_pos ⊢
      by_cases c1 : w.r ≤ w.bdry j <;> by_cases c2 : w.r ≤ w.bdry m <;>
        by_cases c3 : w.bdry j ≤ w.bdry m <;> by_cases c4 : w.bdry j ≤ w.r <;>
        simp only [c1, c2, c3, c4, ↓reduceIte] at h1 h2 ha_pos ⊢ <;> omega
    rcases eq_or_lt_of_le (show m ≤ j by omega) with rfl | hlt
    · omega
    · have := w.bdry_strictMono hlt hj; omega

/-- If two towers `S₁` and `S₂` are disjoint, then `S₂` lies wholly in a single closed boundary
arc `Arc j` of `S₁`, and no rung of `S₂` equals the boundary edge `{a, b}` of that arc. -/
private lemma TowerWitness.disjoint_in_arc {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S₁ S₂ : Finset (Finset ℕ)}
    (w₁ : TowerWitness N D S₁) (w₂ : TowerWitness N D S₂)
    (hD : IsNoncrossing N D) (hdisj : Disjoint S₁ S₂) :
    ∃ j < 2 * w₁.n + 3,
      let a := w₁.bdry j
      let b := w₁.bdry ((j + 1) % (2 * w₁.n + 3))
      (shift N a w₂.r ≤ shift N a b) ∧
      (∀ i ≤ w₂.n, shift N a (w₂.u i) ≤ shift N a b ∧ shift N a (w₂.v i) ≤ shift N a b) ∧
      (∀ i < w₂.n, ord (w₂.u i) (w₂.v i) ≠ ord a b) := by
  have hT2_not : ({w₂.r, w₂.u 0, w₂.v 0} : Finset ℕ) ∉ S₁ :=
    Finset.disjoint_right.1 hdisj w₂.tri_mem_S
  obtain ⟨j, hj, hT2_arc⟩ := w₁.piece_not_mem_in_arc hD (Finset.mem_union_left _ w₂.hT) hT2_not
  let a := w₁.bdry j
  let b := w₁.bdry ((j + 1) % (2 * w₁.n + 3))
  have haN : a < N := w₁.bdry_lt hj
  have hbN : b < N := w₁.bdry_lt (Nat.mod_lt _ (by omega))
  have hab_adj : Adj N D a b := w₁.bdry_adj hj
  obtain ⟨G, hGS₁, haG, hbG, hGside⟩ := w₁.bdry_piece_inside hj
  have hG_piece : G ∈ triangles N D ∪ quads N D := by
    have hmem : G ∈ insert ({w₁.r, w₁.u 0, w₁.v 0} : Finset ℕ)
        ((Finset.range w₁.n).image fun i => ({w₁.u i, w₁.u (i + 1), w₁.v (i + 1), w₁.v i} : Finset ℕ)) :=
      Eq.mp (congrArg (G ∈ ·) w₁.hS) hGS₁
    rcases Finset.mem_insert.1 hmem with rfl | hq
    · exact Finset.mem_union_left _ w₁.hT
    · rcases Finset.mem_image.1 hq with ⟨i, hi, rfl⟩
      exact Finset.mem_union_right _ (w₁.hQ i (Finset.mem_range.1 hi))
  -- Injectivity of `Q₂ i` so consecutive quads of `w₂` are distinct.
  let Q₂ : ℕ → Finset ℕ := fun i => {w₂.u i, w₂.u (i + 1), w₂.v (i + 1), w₂.v i}
  have hQ₂_ne_prev : ∀ k < w₂.n, ∃ P ∈ S₂, P ∈ triangles N D ∪ quads N D ∧
      P ≠ Q₂ k ∧ w₂.u k ∈ P ∧ w₂.v k ∈ P ∧
      (k = 0 → P = {w₂.r, w₂.u 0, w₂.v 0}) ∧
      (∀ m, k = m + 1 → P = Q₂ m) := by
    intro k hk
    cases k with
    | zero =>
      refine ⟨{w₂.r, w₂.u 0, w₂.v 0}, w₂.tri_mem_S, Finset.mem_union_left _ w₂.hT,
        ?_, by simp, by simp, fun _ => rfl, fun _ h => by omega⟩
      intro heq
      have htri := w₂.hT
      rw [heq] at htri
      exact Finset.disjoint_left.1 (triangles_quads_disjoint N D) htri (w₂.hQ 0 hk)
    | succ m =>
      refine ⟨Q₂ m, w₂.quad_mem_S (by omega), Finset.mem_union_right _ (w₂.hQ m (by omega)),
        ?_, by simp [Q₂], by simp [Q₂], fun h => by omega, fun m' h => by congr 1; omega⟩
      intro heq
      have hT_not_Q : ({w₂.r, w₂.u 0, w₂.v 0} : Finset ℕ) ∉ (Finset.range w₂.n).image Q₂ := by
        intro hm
        rcases Finset.mem_image.1 hm with ⟨i, hi, hi_eq⟩
        have hqi : Q₂ i ∈ quads N D := w₂.hQ i (Finset.mem_range.1 hi)
        rw [hi_eq] at hqi
        exact Finset.disjoint_left.1 (triangles_quads_disjoint N D) w₂.hT hqi
      have hcard_eq : ((Finset.range w₂.n).image Q₂).card = w₂.n := by
        have hc : (insert ({w₂.r, w₂.u 0, w₂.v 0} : Finset ℕ) ((Finset.range w₂.n).image Q₂)).card = w₂.n + 1 :=
          Eq.mp (congrArg (fun X : Finset (Finset ℕ) => X.card = w₂.n + 1) w₂.hS) w₂.hcard
        rw [Finset.card_insert_of_notMem hT_not_Q] at hc
        omega
      have hinj : Set.InjOn Q₂ (Finset.range w₂.n) :=
        Finset.card_image_iff.1 (by rw [hcard_eq, Finset.card_range])
      have := hinj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 hk) heq
      omega
  -- Prove by induction on `k ≤ w₂.n` that every `Q₂ i` (`i < k`) lies in `Arc j` and rung `i` ≠ `ord a b`.
  have hInd : ∀ k ≤ w₂.n,
      (∀ i < k, (∀ x ∈ Q₂ i, shift N a x ≤ shift N a b) ∧ ord (w₂.u i) (w₂.v i) ≠ ord a b) := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro hm_le
      have hprev_all := ih (by omega)
      have hm_lt : m < w₂.n := by omega
      obtain ⟨P, hPS₂, hP_piece, hPne, humP, hvmP, hP0, hPs⟩ := hQ₂_ne_prev m hm_lt
      have hP_arc : ∀ x ∈ P, shift N a x ≤ shift N a b := by
        cases m with
        | zero => rw [hP0 rfl]; exact hT2_arc
        | succ m' => rw [hPs m' rfl]; exact (hprev_all m' (by omega)).1
      have hQm_piece : Q₂ m ∈ triangles N D ∪ quads N D := Finset.mem_union_right _ (w₂.hQ m hm_lt)
      have hQm_not : Q₂ m ∉ S₁ := Finset.disjoint_right.1 hdisj (w₂.quad_mem_S hm_lt)
      have hrung_ne : ord (w₂.u m) (w₂.v m) ≠ ord a b := by
        intro heq
        have hpair : (w₂.u m = a ∧ w₂.v m = b) ∨ (w₂.u m = b ∧ w₂.v m = a) := by
          simp only [ord, Prod.mk.injEq] at heq; omega
        have haQm : a ∈ Q₂ m := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Q₂, ← h1, ← h2]
        have hbQm : b ∈ Q₂ m := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Q₂, ← h1, ← h2]
        have haP : a ∈ P := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | rwa [← h1] | rwa [← h2]
        have hbP : b ∈ P := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | rwa [← h1] | rwa [← h2]
        rcases piece_edge_sides hQm_piece hab_adj haQm hbQm with hside1 | hside2
        · exact hPne (posSide_unique hD hP_piece hQm_piece hab_adj haP hbP haQm hbQm hP_arc hside1)
        · have hEqG := posSide_unique hD hG_piece hQm_piece (adj_symm hab_adj) hbG haG hbQm haQm hGside hside2
          rw [← hEqG] at hQm_not
          exact hQm_not hGS₁
      -- Pick a vertex `z ∈ {w₂.u m, w₂.v m}` strictly inside `OpenArc j`.
      have hex_z : ∃ z ∈ Q₂ m, z < N ∧ 0 < shift N a z ∧ shift N a z < shift N a b := by
        have hne_uv : w₂.u m ≠ w₂.v m := adj_ne (w₂.huv_adj m (by omega))
        have hnot_both : ¬ ((w₂.u m = a ∨ w₂.u m = b) ∧ (w₂.v m = a ∨ w₂.v m = b)) := by
          rintro ⟨h1 | h1, h2 | h2⟩
          · exact hne_uv (h1.trans h2.symm)
          · exact hrung_ne (by rw [h1, h2])
          · exact hrung_ne (by rw [h1, h2, ord_symm])
          · exact hne_uv (h1.trans h2.symm)
        by_cases hu : w₂.u m = a ∨ w₂.u m = b
        · have hv : w₂.v m ≠ a ∧ w₂.v m ≠ b := by tauto
          have hvN := w₂.hv_lt m (by omega)
          have hle := hP_arc (w₂.v m) hvmP
          have hne_b : shift N a (w₂.v m) ≠ shift N a b :=
            fun h => hv.2 (shift_inj haN hvN hbN h)
          exact ⟨w₂.v m, by simp [Q₂], hvN, shift_pos haN hvN hv.1, by omega⟩
        · have hu' : w₂.u m ≠ a ∧ w₂.u m ≠ b := by tauto
          have huN := w₂.hu_lt m (by omega)
          have hle := hP_arc (w₂.u m) humP
          have hne_b : shift N a (w₂.u m) ≠ shift N a b :=
            fun h => hu'.2 (shift_inj haN huN hbN h)
          exact ⟨w₂.u m, by simp [Q₂], huN, shift_pos haN huN hu'.1, by omega⟩
      rcases hex_z with ⟨z, hzQm, hzN, hz1, hz2⟩
      obtain ⟨j', hj', hQm_arc'⟩ := w₁.piece_not_mem_in_arc hD hQm_piece hQm_not
      have hj'_eq : j' = j := w₁.arc_eq_of_mem_openArc hj hj' hzN ⟨hz1, hz2⟩ (hQm_arc' z hzQm)
      subst hj'_eq
      intro i hi
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with rfl | hlt
      · exact ⟨hQm_arc', hrung_ne⟩
      · exact hprev_all i hlt
  have hall := hInd w₂.n le_rfl
  refine ⟨j, hj, hT2_arc w₂.r (by simp), fun i hi => ?_, fun i hi => (hall i hi).2⟩
  cases i with
  | zero => exact ⟨hT2_arc (w₂.u 0) (by simp), hT2_arc (w₂.v 0) (by simp)⟩
  | succ m =>
    have hQm := (hall m (by omega)).1
    exact ⟨hQm (w₂.u (m + 1)) (by simp [Q₂]), hQm (w₂.v (m + 1)) (by simp [Q₂])⟩

/-- Disjoint towers have disjoint rungs, disjoint fans, and pairwise non-crossing fans. -/
private lemma TowerWitness.disjoint_rungs_and_fans {N : ℕ} {D : Finset (ℕ × ℕ)}
    {S₁ S₂ : Finset (Finset ℕ)}
    (w₁ : TowerWitness N D S₁) (w₂ : TowerWitness N D S₂)
    (hD : IsNoncrossing N D) (hdisj : Disjoint S₁ S₂) :
    Disjoint w₁.rungs w₂.rungs ∧ Disjoint w₁.fan w₂.fan ∧
      ∀ e₁ ∈ w₁.fan, ∀ e₂ ∈ w₂.fan,
        ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2) ∧
        ¬ (e₂.1 < e₁.1 ∧ e₁.1 < e₂.2 ∧ e₂.2 < e₁.2) := by
  obtain ⟨j, hj, hr2, huv2, hrung2_ne⟩ := w₁.disjoint_in_arc w₂ hD hdisj
  let a := w₁.bdry j
  let b := w₁.bdry ((j + 1) % (2 * w₁.n + 3))
  have haN : a < N := w₁.bdry_lt hj
  have hbN : b < N := w₁.bdry_lt (Nat.mod_lt _ (by omega))
  have hab_adj : Adj N D a b := w₁.bdry_adj hj
  -- Every vertex of `w₁` lies outside `OpenArc j`.
  have hw₁_out_u : ∀ i ≤ w₁.n, shift N a (w₁.u i) = 0 ∨ shift N a b ≤ shift N a (w₁.u i) := by
    intro i hi
    have heq : w₁.u i = w₁.bdry (i + 1) := by rw [w₁.bdry_u (by omega) (by omega)]; simp
    rw [heq]; exact w₁.bdry_not_in_openArc hj (by omega)
  have hw₁_out_v : ∀ i ≤ w₁.n, shift N a (w₁.v i) = 0 ∨ shift N a b ≤ shift N a (w₁.v i) := by
    intro i hi
    have heq : w₁.v i = w₁.bdry (2 * w₁.n + 2 - i) := by rw [w₁.bdry_v (by omega)]; congr 1; omega
    rw [heq]; exact w₁.bdry_not_in_openArc hj (by omega)
  have hw₁_out_r : shift N a w₁.r = 0 ∨ shift N a b ≤ shift N a w₁.r := by
    rw [← w₁.bdry_zero]; exact w₁.bdry_not_in_openArc hj (by omega)
  -- Helper: any pair `(x, y)` with `x, y ∈ Arc j` and `ord x y ≠ ord a b` has an endpoint strictly in `OpenArc j`.
  have hex_open : ∀ x y, x < N → y < N → x ≠ y →
      shift N a x ≤ shift N a b → shift N a y ≤ shift N a b → ord x y ≠ ord a b →
      (0 < shift N a x ∧ shift N a x < shift N a b) ∨
      (0 < shift N a y ∧ shift N a y < shift N a b) := by
    intro x y hxN hyN hxy hsx hsy hne
    by_contra h
    push Not at h
    have hx_end : x = a ∨ x = b := by
      rcases Nat.eq_zero_or_pos (shift N a x) with h0 | hpos
      · exact Or.inl ((shift_eq_zero_iff haN hxN).1 h0)
      · exact Or.inr (shift_inj haN hxN hbN (by have := h.1 hpos; omega))
    have hy_end : y = a ∨ y = b := by
      rcases Nat.eq_zero_or_pos (shift N a y) with h0 | hpos
      · exact Or.inl ((shift_eq_zero_iff haN hyN).1 h0)
      · exact Or.inr (shift_inj haN hyN hbN (by have := h.2 hpos; omega))
    rcases hx_end with rfl | rfl <;> rcases hy_end with rfl | rfl
    · exact hxy rfl
    · exact hne rfl
    · exact hne (ord_symm b a)
    · exact hxy rfl
  -- Helper: endpoints of any `e ∈ w₁.rungs` or `w₁.fan` are outside `OpenArc j`.
  have hw₁_rungs_out : ∀ e ∈ w₁.rungs,
      (shift N a e.1 = 0 ∨ shift N a b ≤ shift N a e.1) ∧
      (shift N a e.2 = 0 ∨ shift N a b ≤ shift N a e.2) := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨i, hi, rfl⟩
    have hi' : i < w₁.n := Finset.mem_range.1 hi
    have hu := hw₁_out_u i (by omega)
    have hv := hw₁_out_v i (by omega)
    dsimp [ord]
    by_cases hle : w₁.u i ≤ w₁.v i
    · rw [min_eq_left hle, max_eq_right hle]; exact ⟨hu, hv⟩
    · rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨hv, hu⟩
  have hw₁_fan_out : ∀ e ∈ w₁.fan,
      (shift N a e.1 = 0 ∨ shift N a b ≤ shift N a e.1) ∧
      (shift N a e.2 = 0 ∨ shift N a b ≤ shift N a e.2) := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      have hu := hw₁_out_u k hk.2
      dsimp [ord]
      by_cases hle : w₁.r ≤ w₁.u k
      · rw [min_eq_left hle, max_eq_right hle]; exact ⟨hw₁_out_r, hu⟩
      · rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨hu, hw₁_out_r⟩
    · rcases Finset.mem_image.1 h2 with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      have hv := hw₁_out_v k hk.2
      dsimp [ord]
      by_cases hle : w₁.r ≤ w₁.v k
      · rw [min_eq_left hle, max_eq_right hle]; exact ⟨hw₁_out_r, hv⟩
      · rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨hv, hw₁_out_r⟩
  -- Endpoints of any `e ∈ w₂.fan` lie in `Arc j` and `e ≠ ord a b` (since `e ∉ D` and `IsDiagonal`, hence not `Adj`).
  have hw₂_fan_in : ∀ e ∈ w₂.fan,
      shift N a e.1 ≤ shift N a b ∧ shift N a e.2 ≤ shift N a b ∧ e ≠ ord a b ∧
      e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := by
    intro e he
    have ⟨hd, hnotD⟩ := w₂.fan_isDiagonal_and_not_adj hD he
    have hne_ab : e ≠ ord a b := by
      intro heq
      rw [heq] at hd hnotD
      exact hnotD (mem_D_of_adj_of_isDiagonal hab_adj hd)
    have h1 : e.1 < N := by dsimp [IsDiagonal] at hd; omega
    have h2 : e.2 < N := hd.2.1
    have h3 : e.1 ≠ e.2 := by dsimp [IsDiagonal] at hd; omega
    rcases Finset.mem_union.1 he with hu | hv
    · rcases Finset.mem_image.1 hu with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      have hku := (huv2 k hk.2).1
      refine ⟨?_, ?_, hne_ab, h1, h2, h3⟩
      · dsimp [ord]; rcases le_total w₂.r (w₂.u k) with h | h
        · rw [min_eq_left h]; exact hr2
        · rw [min_eq_right h]; exact hku
      · dsimp [ord]; rcases le_total w₂.r (w₂.u k) with h | h
        · rw [max_eq_right h]; exact hku
        · rw [max_eq_left h]; exact hr2
    · rcases Finset.mem_image.1 hv with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      have hkv := (huv2 k hk.2).2
      refine ⟨?_, ?_, hne_ab, h1, h2, h3⟩
      · dsimp [ord]; rcases le_total w₂.r (w₂.v k) with h | h
        · rw [min_eq_left h]; exact hr2
        · rw [min_eq_right h]; exact hkv
      · dsimp [ord]; rcases le_total w₂.r (w₂.v k) with h | h
        · rw [max_eq_right h]; exact hkv
        · rw [max_eq_left h]; exact hr2
  refine ⟨?_, ?_, ?_⟩
  · -- `Disjoint w₁.rungs w₂.rungs`
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨ho1, ho2⟩ := hw₁_rungs_out e he1
    rcases Finset.mem_image.1 he2 with ⟨i, hi, rfl⟩
    have hi' : i < w₂.n := Finset.mem_range.1 hi
    have hopen := hex_open (w₂.u i) (w₂.v i) (w₂.hu_lt i (by omega)) (w₂.hv_lt i (by omega))
      (adj_ne (w₂.huv_adj i (by omega))) (huv2 i (by omega)).1 (huv2 i (by omega)).2 (hrung2_ne i hi')
    dsimp [ord] at ho1 ho2
    rcases le_total (w₂.u i) (w₂.v i) with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle] at ho1 ho2; omega
    · simp only [min_eq_right hle, max_eq_left hle] at ho1 ho2; omega
  · -- `Disjoint w₁.fan w₂.fan`
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨ho1, ho2⟩ := hw₁_fan_out e he1
    obtain ⟨hi1, hi2, hne_ab, he1N, he2N, hne⟩ := hw₂_fan_in e he2
    have hord_e : ord e.1 e.2 = e := by
      have hd := (w₂.fan_isDiagonal_and_not_adj hD he2).1
      dsimp [IsDiagonal] at hd; ext <;> dsimp [ord] <;> omega
    have hopen := hex_open e.1 e.2 he1N he2N hne hi1 hi2 (by rwa [hord_e])
    omega
  · -- Non-crossing between `w₁.fan` and `w₂.fan`
    intro e₁ he₁ e₂ he₂
    obtain ⟨ho1, ho2⟩ := hw₁_fan_out e₁ he₁
    obtain ⟨hi1, hi2, _, he2_1N, he2_2N, _⟩ := hw₂_fan_in e₂ he₂
    have hd1 := (w₁.fan_isDiagonal_and_not_adj hD he₁).1
    have he1_1N : e₁.1 < N := by dsimp [IsDiagonal] at hd1; omega
    have he1_2N : e₁.2 < N := hd1.2.1
    constructor
    · intro ⟨h1, h2, h3⟩
      have hcyc : Cyc4 e₁.1 e₂.1 e₁.2 e₂.2 := Or.inl ⟨h1, h2, h3⟩
      have hs := cyc4_shift haN he1_1N he2_1N he1_2N he2_2N hcyc
      dsimp [Cyc4] at hs
      omega
    · intro ⟨h1, h2, h3⟩
      have hcyc : Cyc4 e₂.1 e₁.1 e₂.2 e₁.2 := Or.inl ⟨h1, h2, h3⟩
      have hs := cyc4_shift haN he2_1N he1_1N he2_2N he1_2N hcyc
      dsimp [Cyc4] at hs
      omega

/-! ### Main theorem (`OMA.R_arxiv_2307_00440_c2_R1.H1`) -/

private lemma sum_tower_n_eq_quads_card {N : ℕ} {D : Finset (ℕ × ℕ)}
    (P : Finpartition (triangles N D ∪ quads N D))
    (W : ∀ S : {S // S ∈ P.parts}, TowerWitness N D S.1) :
    ∑ S ∈ P.parts.attach, (W S).n = (quads N D).card := by
  classical
  have hpart_quads : ∀ S : {S // S ∈ P.parts},
      (S.1 ∩ quads N D).card = (W S).n := by
    intro S
    let w := W S
    let Qset := (Finset.range w.n).image fun i => ({w.u i, w.u (i + 1), w.v (i + 1), w.v i} : Finset ℕ)
    have hQsub : Qset ⊆ quads N D := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact w.hQ i (Finset.mem_range.1 hi)
    have hTnotQ : ({w.r, w.u 0, w.v 0} : Finset ℕ) ∉ Qset :=
      fun hm => Finset.disjoint_left.1 (triangles_quads_disjoint N D) w.hT (hQsub hm)
    have hQcard : Qset.card = w.n := by
      have hc : (insert ({w.r, w.u 0, w.v 0} : Finset ℕ) Qset).card = w.n + 1 :=
        Eq.mp (congrArg (fun X : Finset (Finset ℕ) => X.card = w.n + 1) w.hS) w.hcard
      rw [Finset.card_insert_of_notMem hTnotQ] at hc
      omega
    have hinter : S.1 ∩ quads N D = Qset := by
      ext x
      simp only [Finset.mem_inter]
      have hmemS : x ∈ S.1 ↔ x ∈ insert ({w.r, w.u 0, w.v 0} : Finset ℕ) Qset := by
        exact ⟨fun hx => Eq.mp (congrArg (x ∈ ·) w.hS) hx,
               fun hx => Eq.mpr (congrArg (x ∈ ·) w.hS) hx⟩
      rw [hmemS, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxQ, hxquad⟩
        · exact absurd hxquad (Finset.disjoint_left.1 (triangles_quads_disjoint N D) w.hT)
        · exact hxQ
      · intro hxQ
        exact ⟨Or.inr hxQ, hQsub hxQ⟩
    rw [hinter, hQcard]
  have hbiUnion : P.parts.attach.biUnion (fun S => S.1 ∩ quads N D) = quads N D := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_inter, Subtype.exists]
    constructor
    · rintro ⟨_, _, _, hx⟩; exact hx
    · intro hx
      have hxU : x ∈ triangles N D ∪ quads N D := Finset.mem_union_right _ hx
      rw [← P.sup_parts, Finset.sup_eq_biUnion, Finset.mem_biUnion] at hxU
      rcases hxU with ⟨S, hS, hxS⟩
      exact ⟨S, hS, hxS, hx⟩
  have hpw : (P.parts.attach : Set {S // S ∈ P.parts}).PairwiseDisjoint
      (fun S => S.1 ∩ quads N D) := by
    intro S₁ _ S₂ _ hne
    have hne' : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
    exact (P.supIndep.pairwiseDisjoint S₁.2 S₂.2 hne').mono
      Finset.inter_subset_left Finset.inter_subset_left
  calc ∑ S ∈ P.parts.attach, (W S).n
      = ∑ S ∈ P.parts.attach, (S.1 ∩ quads N D).card :=
        Finset.sum_congr rfl fun S _ => (hpart_quads S).symm
    _ = (P.parts.attach.biUnion fun S => S.1 ∩ quads N D).card := (Finset.card_biUnion hpw).symm
    _ = (quads N D).card := by rw [hbiUnion]

private lemma H1_proof : OMA.R_arxiv_2307_00440_c2_R1.H1 := by
  classical
  intro N D f hN hD hf ⟨P, hP⟩
  let W : ∀ S : {S // S ∈ P.parts}, TowerWitness N D S.1 :=
    fun S => Classical.choice (towerWitness_of_isTower hD.1 (hP S.1 S.2))
  let R : Finset (ℕ × ℕ) := P.parts.attach.biUnion fun S => (W S).rungs
  let U : Finset (ℕ × ℕ) := P.parts.attach.biUnion fun S => (W S).fan
  let T : Finset (ℕ × ℕ) := (D \ R) ∪ U
  have hR_sub_D : R ⊆ D := by
    intro e he
    rcases Finset.mem_biUnion.1 he with ⟨S, _, heS⟩
    exact (W S).rungs_subset_D heS
  have hU_disj_D : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro e heU heD
    rcases Finset.mem_biUnion.1 heU with ⟨S, _, heS⟩
    exact ((W S).fan_isDiagonal_and_not_adj hD.1 heS).2 heD
  have hR_pw : (P.parts.attach : Set {S // S ∈ P.parts}).PairwiseDisjoint
      (fun S => (W S).rungs) := by
    intro S₁ _ S₂ _ hne
    have hdisj : Disjoint S₁.1 S₂.1 :=
      P.supIndep.pairwiseDisjoint S₁.2 S₂.2 (fun h => hne (Subtype.ext h))
    exact ((W S₁).disjoint_rungs_and_fans (W S₂) hD.1 hdisj).1
  have hU_pw : (P.parts.attach : Set {S // S ∈ P.parts}).PairwiseDisjoint
      (fun S => (W S).fan) := by
    intro S₁ _ S₂ _ hne
    have hdisj : Disjoint S₁.1 S₂.1 :=
      P.supIndep.pairwiseDisjoint S₁.2 S₂.2 (fun h => hne (Subtype.ext h))
    exact ((W S₁).disjoint_rungs_and_fans (W S₂) hD.1 hdisj).2.1
  have hT_nc : IsNoncrossing N T := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.1 he with h1 | h2
      · exact hD.1.1 e (Finset.mem_sdiff.1 h1).1
      · rcases Finset.mem_biUnion.1 h2 with ⟨S, _, heS⟩
        exact ((W S).fan_isDiagonal_and_not_adj hD.1 heS).1
    · intro e he e' he' hcross
      rcases Finset.mem_union.1 he with h1 | h1 <;> rcases Finset.mem_union.1 he' with h2 | h2
      · exact hD.1.2 e (Finset.mem_sdiff.1 h1).1 e' (Finset.mem_sdiff.1 h2).1 hcross
      · rcases Finset.mem_sdiff.1 h1 with ⟨heD, heNotR⟩
        rcases Finset.mem_biUnion.1 h2 with ⟨S, hS, he'S⟩
        have hrung := (W S).fan_cross_D_mem_rungs hD.1 he'S heD (Or.inr hcross)
        exact heNotR (Finset.mem_biUnion.2 ⟨S, hS, hrung⟩)
      · rcases Finset.mem_biUnion.1 h1 with ⟨S, hS, heS⟩
        rcases Finset.mem_sdiff.1 h2 with ⟨he'D, he'NotR⟩
        have hrung := (W S).fan_cross_D_mem_rungs hD.1 heS he'D (Or.inl hcross)
        exact he'NotR (Finset.mem_biUnion.2 ⟨S, hS, hrung⟩)
      · rcases Finset.mem_biUnion.1 h1 with ⟨S₁, _, he1⟩
        rcases Finset.mem_biUnion.1 h2 with ⟨S₂, _, he2⟩
        by_cases heq : S₁ = S₂
        · subst heq; exact (W S₁).fan_noncrossing_self he1 he2 hcross
        · have hdisj : Disjoint S₁.1 S₂.1 :=
            P.supIndep.pairwiseDisjoint S₁.2 S₂.2 (fun h => heq (Subtype.ext h))
          exact ((W S₁).disjoint_rungs_and_fans (W S₂) hD.1 hdisj).2.2 e he1 e' he2 |>.1 hcross
  have hR_card : R.card = (quads N D).card := by
    rw [Finset.card_biUnion hR_pw]
    rw [Finset.sum_congr rfl fun S _ => (W S).rungs_card]
    exact sum_tower_n_eq_quads_card P W
  have hU_card : U.card = 2 * (quads N D).card := by
    rw [Finset.card_biUnion hU_pw]
    rw [Finset.sum_congr rfl fun S _ => (W S).fan_card]
    rw [← Finset.mul_sum, sum_tower_n_eq_quads_card P W]
  have hT_card_eq : T.card = D.card + (quads N D).card := by
    have hdisj_T : Disjoint (D \ R) U :=
      hU_disj_D.symm.mono_left Finset.sdiff_subset
    have hR_le_D : R.card ≤ D.card := Finset.card_le_card hR_sub_D
    rw [Finset.card_union_of_disjoint hdisj_T, Finset.card_sdiff, Finset.inter_eq_left.2 hR_sub_D, hR_card, hU_card]
    omega
  have hupper : T.card + 3 ≤ N := card_le_of_isNoncrossing N T hN hT_nc
  have hlower : 3 * (triangles N D).card + 4 * (quads N D).card ≤ N + 2 * D.card :=
    three_t_add_four_q_le hN hD.1
  have hdissect : (triangles N D).card + 2 * (quads N D).card + 2 = N := hD.2
  have hT_card : T.card + 3 = N := by omega
  refine ⟨T, hT_nc, hT_card, ?_⟩
  intro e he
  rcases Finset.mem_union.1 he with h1 | h2
  · have heD : e ∈ D := (Finset.mem_sdiff.1 h1).1
    have hd : IsDiagonal N e := hD.1.1 e heD
    have hj : Joined N D e.1 e.2 := ⟨by dsimp [IsDiagonal] at hd; omega, hd.2.1, Or.inr (Or.inr heD)⟩
    rw [hf.1 e.1 e.2 hj]
    exact isUnit_one
  · rcases Finset.mem_biUnion.1 h2 with ⟨S, _, heS⟩
    exact (W S).fan_isUnit hf heS

end OMA.P_arxiv_2307_00440_c2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2307_00440_c2_R1.H1 :=
  OMA.P_arxiv_2307_00440_c2_R1_H1.H1_proof
