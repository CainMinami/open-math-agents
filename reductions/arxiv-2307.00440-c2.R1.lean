import OMAStatements.S_arxiv_2307_00440_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_arxiv_2307_00440_c2

namespace OMA.R_arxiv_2307_00440_c2_R1

/-- Forward direction (Theorem 1 of arXiv:2307.00440):
If the pieces of a dissection into triangles and quadrilaterals can be partitioned
into towers, then its frieze is unitary. -/
def H1 : Prop :=
  ∀ (N : ℕ) (D : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℤ√2), 3 ≤ N →
    IsDissection N D → IsFriezeOf N D f →
    (∃ P : Finpartition (triangles N D ∪ quads N D), ∀ S ∈ P.parts, IsTower N D S) →
    IsUnitary N f

/-- Converse direction reduced to unit triangulations completely disjoint from `D`.
Cutting along any diagonal in `T ∩ D` splits both `D` and `T` into two strictly smaller
polygons, so strong induction on `N` eliminates every case where `T` and `D` share a diagonal.
Empirically for `N = 11`, this removes 52,173 of 52,261 unitary dissections (99.83%). -/
def H2 : Prop :=
  ∀ (N : ℕ) (D : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℤ√2), 3 ≤ N →
    IsDissection N D → IsFriezeOf N D f →
    (∃ T : Finset (ℕ × ℕ), IsNoncrossing N T ∧ T.card + 3 = N ∧
      (∀ e ∈ T, IsUnit (f e.1 e.2)) ∧ Disjoint T D) →
    ∃ P : Finpartition (triangles N D ∪ quads N D), ∀ S ∈ P.parts, IsTower N D S

/-! ### Splitting a polygon along a diagonal `(a, b)` -/

section Split

variable {N a b : ℕ}

/-- Embedding of the inner sub-polygon `{a, a+1, ..., b}` of size `b - a + 1`. -/
private def phi1 (a : ℕ) (x : ℕ) : ℕ := a + x

/-- Embedding of the outer sub-polygon `{0, ..., a, b, ..., N-1}` of size `N + 1 - (b - a)`. -/
private def phi2 (a b : ℕ) (x : ℕ) : ℕ := if x ≤ a then x else x + (b - a - 1)

/-- Partial inverse of `phi1`. -/
private def psi1 (a : ℕ) (x : ℕ) : ℕ := x - a

/-- Partial inverse of `phi2`. -/
private def psi2 (a b : ℕ) (x : ℕ) : ℕ := if x ≤ a then x else x - (b - a - 1)

private def inI (a b : ℕ) (e : ℕ × ℕ) : Prop :=
  a ≤ e.1 ∧ e.2 ≤ b ∧ e ≠ (a, b)

private def inO (a b : ℕ) (e : ℕ × ℕ) : Prop :=
  (e.2 ≤ a ∨ b ≤ e.1 ∨ (e.1 ≤ a ∧ b ≤ e.2)) ∧ e ≠ (a, b)

private def mapE (φ : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (φ e.1, φ e.2)

private lemma phi1_strictMono (a : ℕ) : StrictMono (phi1 a) := by
  intro x y h; dsimp [phi1]; omega

private lemma phi2_strictMono (a b : ℕ) : StrictMono (phi2 a b) := by
  intro x y h; dsimp [phi2]; split_ifs <;> omega

private lemma psi1_phi1 {a x : ℕ} : psi1 a (phi1 a x) = x := by
  dsimp [psi1, phi1]; omega

private lemma phi1_psi1 {a x : ℕ} (h : a ≤ x) : phi1 a (psi1 a x) = x := by
  dsimp [psi1, phi1]; omega

private lemma psi2_phi2 {a b x : ℕ} (hab : a + 1 < b) : psi2 a b (phi2 a b x) = x := by
  dsimp [psi2, phi2]; split_ifs <;> omega

private lemma phi2_psi2 {a b x : ℕ} (hab : a + 1 < b) (hx : x ≤ a ∨ b ≤ x) :
    phi2 a b (psi2 a b x) = x := by
  dsimp [psi2, phi2]; rcases hx with h | h <;> split_ifs <;> omega

private lemma mem_range_phi1_iff {a b x : ℕ} (hab : a ≤ b) :
    (∃ y, y < b - a + 1 ∧ phi1 a y = x) ↔ a ≤ x ∧ x ≤ b := by
  constructor
  · rintro ⟨y, hy, rfl⟩; dsimp [phi1]; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - a, by omega, by dsimp [phi1]; omega⟩

private lemma mem_range_phi2_iff {N a b x : ℕ} (hab : a + 1 < b) (hb : b < N) :
    (∃ y, y < N + 1 - (b - a) ∧ phi2 a b y = x) ↔ x < N ∧ (x ≤ a ∨ b ≤ x) := by
  constructor
  · rintro ⟨y, hy, rfl⟩; dsimp [phi2]; split_ifs <;> omega
  · rintro ⟨hx, h⟩
    refine ⟨psi2 a b x, ?_, phi2_psi2 hab h⟩
    dsimp [psi2]; rcases h with h1 | h1 <;> split_ifs <;> omega

private lemma phi1_lt_N {N a b y : ℕ} (hab : a + 1 < b) (hb : b < N) (hy : y < b - a + 1) :
    phi1 a y < N := by
  dsimp [phi1]; omega

private lemma phi2_lt_N {N a b y : ℕ} (hab : a + 1 < b) (hb : b < N) (hy : y < N + 1 - (b - a)) :
    phi2 a b y < N := by
  dsimp [phi2]; split_ifs <;> omega

private lemma phi1_eq_phi2_iff {a b x y : ℕ} (hab : a + 1 < b) (hx : a + x ≤ b)
    (h : phi1 a x = phi2 a b y) : phi1 a x = a ∨ phi1 a x = b := by
  dsimp [phi1, phi2] at h ⊢
  split_ifs at h
  · left; omega
  · right; omega

private lemma no_cross_split {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {e : ℕ × ℕ} (he : e ∈ D) :
    e = (a, b) ∨ inI a b e ∨ inO a b e := by
  by_cases h : e = (a, b)
  · left; exact h
  right
  have hd : IsDiagonal N e := hD.1 e he
  have h1 := hD.2 (a, b) hab e he
  have h2 := hD.2 e he (a, b) hab
  dsimp only [inI, inO]
  have hlt : e.1 < e.2 := by dsimp [IsDiagonal] at hd; omega
  by_cases hle1 : e.2 ≤ a
  · right; exact ⟨Or.inl hle1, h⟩
  by_cases hge1 : b ≤ e.1
  · right; exact ⟨Or.inr (Or.inl hge1), h⟩
  by_cases hin : a ≤ e.1 ∧ e.2 ≤ b
  · left; exact ⟨hin.1, hin.2, h⟩
  by_cases hout : e.1 ≤ a ∧ b ≤ e.2
  · right; exact ⟨Or.inr (Or.inr hout), h⟩
  exfalso
  by_cases hlt1 : e.1 < a
  · exact h2 ⟨hlt1, by dsimp; omega, by dsimp; omega⟩
  · exact h1 ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private lemma inI_inO_disjoint {a b : ℕ} {e : ℕ × ℕ} (hlt : e.1 < e.2)
    (h1 : inI a b e) (h2 : inO a b e) : False := by
  rcases h1 with ⟨ha, hb, hne⟩
  rcases h2 with ⟨ho, _⟩
  rcases ho with h | h | ⟨hle, hge⟩
  · omega
  · omega
  · apply hne; ext <;> dsimp at * <;> omega

/-- Pullback of a non-crossing set `S` (containing `(a, b)`) to the inner polygon. -/
private noncomputable def sub1 (a b : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  open Classical in (S.filter (inI a b)).image (mapE (psi1 a))

/-- Pullback of a non-crossing set `S` (containing `(a, b)`) to the outer polygon. -/
private noncomputable def sub2 (a b : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  open Classical in (S.filter (inO a b)).image (mapE (psi2 a b))

private lemma mem_sub1_iff {N a b : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsNoncrossing N S)
    {e : ℕ × ℕ} :
    e ∈ sub1 a b S ↔ mapE (phi1 a) e ∈ S ∧ e.1 + 1 < e.2 ∧ e.2 < b - a + 1 ∧
      ¬ (e.1 = 0 ∧ e.2 + 1 = b - a + 1) := by
  classical
  simp only [sub1, Finset.mem_image, Finset.mem_filter, inI, mapE]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hmem, hx, hy, hne⟩, heq⟩
    have hxy := hS.1 (x, y) hmem
    dsimp [IsDiagonal] at hxy
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    dsimp [psi1, phi1]
    refine ⟨?_, by omega, by omega, ?_⟩
    · convert hmem using 1; ext <;> dsimp <;> omega
    · rintro ⟨h0, h1⟩; apply hne; ext <;> dsimp <;> omega
  · rintro ⟨hmem, h1, h2, h3⟩
    refine ⟨(phi1 a e.1, phi1 a e.2), ⟨hmem, ?_, ?_, ?_⟩, ?_⟩
    · dsimp [phi1]; omega
    · dsimp [phi1]; omega
    · intro heq; apply h3; simp only [Prod.mk.injEq, phi1] at heq; omega
    · ext <;> dsimp [psi1, phi1] <;> omega

private lemma mem_sub2_iff {N a b : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsNoncrossing N S)
    (hab : a + 1 < b) (hb : b < N) {e : ℕ × ℕ} :
    e ∈ sub2 a b S ↔ mapE (phi2 a b) e ∈ S ∧ IsDiagonal (N + 1 - (b - a)) e := by
  classical
  simp only [sub2, Finset.mem_image, Finset.mem_filter, inO, mapE]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hmem, ho, hne⟩, heq⟩
    have hxy := hS.1 (x, y) hmem
    dsimp [IsDiagonal] at hxy
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hx_ok : x ≤ a ∨ b ≤ x := by
      rcases ho with h | h | ⟨h1, h2⟩
      · left; omega
      · right; exact h
      · left; exact h1
    have hy_ok : y ≤ a ∨ b ≤ y := by
      rcases ho with h | h | ⟨h1, h2⟩
      · left; exact h
      · right; omega
      · right; exact h2
    refine ⟨?_, ?_⟩
    · convert hmem using 1
      ext
      · exact phi2_psi2 hab hx_ok
      · exact phi2_psi2 hab hy_ok
    · dsimp [IsDiagonal, psi2]
      have hne' : ¬(x = a ∧ y = b) := fun ⟨hxa, hyb⟩ => hne (by ext <;> dsimp <;> assumption)
      rcases hx_ok with hx1 | hx1 <;> rcases hy_ok with hy1 | hy1 <;> split_ifs <;>
        refine ⟨by omega, by omega, ?_⟩ <;> intro h0 <;> exact hxy.2.2 ⟨by omega, by omega⟩
  · rintro ⟨hmem, hdiag⟩
    have hx_lt : e.1 < N + 1 - (b - a) := by dsimp [IsDiagonal] at hdiag; omega
    have hy_lt : e.2 < N + 1 - (b - a) := hdiag.2.1
    refine ⟨(phi2 a b e.1, phi2 a b e.2), ⟨hmem, ?_, ?_⟩, ?_⟩
    · dsimp [IsDiagonal] at hdiag
      dsimp [phi2]
      by_cases h1 : e.1 ≤ a <;> by_cases h2 : e.2 ≤ a <;> split_ifs <;> omega
    · intro heq
      simp only [Prod.mk.injEq, phi2] at heq
      dsimp [IsDiagonal] at hdiag
      split_ifs at heq <;> omega
    · ext <;> exact psi2_phi2 hab

private lemma sub1_isNoncrossing {N a b : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsNoncrossing N S) :
    IsNoncrossing (b - a + 1) (sub1 a b S) := by
  refine ⟨?_, ?_⟩
  · intro e he
    exact ((mem_sub1_iff hS).1 he).2
  · intro e he e' he' hc
    have h1 := ((mem_sub1_iff hS).1 he).1
    have h2 := ((mem_sub1_iff hS).1 he').1
    have hm := phi1_strictMono a
    exact hS.2 _ h1 _ h2 ⟨hm hc.1, hm hc.2.1, hm hc.2.2⟩

private lemma sub2_isNoncrossing {N a b : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsNoncrossing N S)
    (hab : a + 1 < b) (hb : b < N) :
    IsNoncrossing (N + 1 - (b - a)) (sub2 a b S) := by
  refine ⟨?_, ?_⟩
  · intro e he
    exact ((mem_sub2_iff hS hab hb).1 he).2
  · intro e he e' he' hc
    have h1 := ((mem_sub2_iff hS hab hb).1 he).1
    have h2 := ((mem_sub2_iff hS hab hb).1 he').1
    have hm := phi2_strictMono a b
    exact hS.2 _ h1 _ h2 ⟨hm hc.1, hm hc.2.1, hm hc.2.2⟩

private lemma card_split {N a b : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : IsNoncrossing N S) (hab : (a, b) ∈ S) :
    (sub1 a b S).card + (sub2 a b S).card + 1 = S.card := by
  classical
  have hd : IsDiagonal N (a, b) := hS.1 (a, b) hab
  have hab_lt : a + 1 < b := hd.1
  have hb_lt : b < N := hd.2.1
  have hc1 : (sub1 a b S).card = (S.filter (inI a b)).card := by
    apply Finset.card_image_of_injOn
    intro e he e' he' heq
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 he').2
    simp only [mapE, Prod.mk.injEq] at heq
    have he1 := hS.1 e (Finset.mem_filter.1 he).1
    have he2 := hS.1 e' (Finset.mem_filter.1 he').1
    ext
    · rw [← phi1_psi1 h1.1, heq.1, phi1_psi1 h2.1]
    · have ha1 : a ≤ e.2 := by
        have hlt : e.1 < e.2 := by dsimp [IsDiagonal] at he1; omega
        have := h1.1; omega
      have ha2 : a ≤ e'.2 := by
        have hlt : e'.1 < e'.2 := by dsimp [IsDiagonal] at he2; omega
        have := h2.1; omega
      rw [← phi1_psi1 ha1, heq.2, phi1_psi1 ha2]
  have hc2 : (sub2 a b S).card = (S.filter (inO a b)).card := by
    apply Finset.card_image_of_injOn
    intro e he e' he' heq
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 he').2
    simp only [mapE, Prod.mk.injEq] at heq
    have he1 := hS.1 e (Finset.mem_filter.1 he).1
    have he2 := hS.1 e' (Finset.mem_filter.1 he').1
    have ok1 : (e.1 ≤ a ∨ b ≤ e.1) ∧ (e.2 ≤ a ∨ b ≤ e.2) := by
      dsimp [IsDiagonal] at he1; rcases h1.1 with h | h | ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
    have ok2 : (e'.1 ≤ a ∨ b ≤ e'.1) ∧ (e'.2 ≤ a ∨ b ≤ e'.2) := by
      dsimp [IsDiagonal] at he2; rcases h2.1 with h | h | ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
    ext
    · rw [← phi2_psi2 hab_lt ok1.1, heq.1, phi2_psi2 hab_lt ok2.1]
    · rw [← phi2_psi2 hab_lt ok1.2, heq.2, phi2_psi2 hab_lt ok2.2]
  rw [hc1, hc2]
  have hdisj : Disjoint (S.filter (inI a b)) (S.filter (inO a b)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hlt : e.1 < e.2 := by have := hS.1 e (Finset.mem_filter.1 he1).1; dsimp [IsDiagonal] at this; omega
    exact inI_inO_disjoint hlt (Finset.mem_filter.1 he1).2 (Finset.mem_filter.1 he2).2
  have hunion : S.filter (inI a b) ∪ S.filter (inO a b) = S.erase (a, b) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨he, hI⟩ | ⟨he, hO⟩)
      · exact ⟨hI.2.2, he⟩
      · exact ⟨hO.2, he⟩
    · rintro ⟨hne, he⟩
      rcases no_cross_split hS hab he with rfl | hI | hO
      · exact absurd rfl hne
      · exact Or.inl ⟨he, hI⟩
      · exact Or.inr ⟨he, hO⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hab]
  have : 0 < S.card := Finset.card_pos.2 ⟨(a, b), hab⟩
  omega

private lemma joined_sub1_iff {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {i j : ℕ} :
    Joined (b - a + 1) (sub1 a b D) i j ↔
      i < b - a + 1 ∧ j < b - a + 1 ∧ Joined N D (phi1 a i) (phi1 a j) := by
  have hd : IsDiagonal N (a, b) := hD.1 (a, b) hab
  have hab_lt : a + 1 < b := hd.1
  have hb_lt : b < N := hd.2.1
  unfold OMA.S_arxiv_2307_00440_c2.Joined
  rw [mem_sub1_iff hD]
  simp only [mapE, phi1]
  constructor
  · rintro ⟨hij, hj, h⟩
    refine ⟨by omega, hj, by omega, by omega, ?_⟩
    rcases h with h1 | ⟨h0, h1⟩ | ⟨hmem, _⟩
    · left; omega
    · right; right; convert hab using 1; ext <;> dsimp <;> omega
    · right; right; exact hmem
  · rintro ⟨hi, hj, hlt, _, h⟩
    refine ⟨by omega, hj, ?_⟩
    rcases h with h1 | ⟨h0, h1⟩ | hmem
    · left; omega
    · omega
    · by_cases heq : (a + i, a + j) = (a, b)
      · right; left; simp only [Prod.mk.injEq] at heq; omega
      · right; right
        have hnd := (hD.1 _ hmem).1; dsimp at hnd
        refine ⟨hmem, by omega, hj, ?_⟩
        rintro ⟨rfl, hjb⟩; apply heq; ext <;> dsimp <;> omega

private lemma joined_sub2_iff {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {i j : ℕ} :
    Joined (N + 1 - (b - a)) (sub2 a b D) i j ↔
      i < N + 1 - (b - a) ∧ j < N + 1 - (b - a) ∧ Joined N D (phi2 a b i) (phi2 a b j) := by
  have hd : IsDiagonal N (a, b) := hD.1 (a, b) hab
  have hab_lt : a + 1 < b := hd.1
  have hb_lt : b < N := hd.2.1
  unfold OMA.S_arxiv_2307_00440_c2.Joined
  rw [mem_sub2_iff hD hab_lt hb_lt]
  simp only [mapE]
  have hm := phi2_strictMono a b
  constructor
  · rintro ⟨hij, hj, h⟩
    refine ⟨by omega, hj, hm hij, phi2_lt_N hab_lt hb_lt hj, ?_⟩
    rcases h with h1 | ⟨h0, h1⟩ | ⟨hmem, _⟩
    · by_cases hi : i = a
      · right; right; subst hi; dsimp [phi2]
        rw [if_pos le_rfl, if_neg (by omega)]
        convert hab using 1; ext <;> dsimp <;> omega
      · left; dsimp [phi2]; split_ifs <;> omega
    · right; left; dsimp [phi2]; split_ifs <;> omega
    · right; right; exact hmem
  · rintro ⟨hi, hj, hlt, _, h⟩
    have hij : i < j := (StrictMono.lt_iff_lt hm).1 hlt
    refine ⟨hij, hj, ?_⟩
    rcases h with h1 | ⟨h0, h1⟩ | hmem
    · left; dsimp [phi2] at h1; split_ifs at h1 <;> omega
    · right; left; dsimp [phi2] at h0 h1; split_ifs at h0 h1 <;> omega
    · by_cases heq : (phi2 a b i, phi2 a b j) = (a, b)
      · left; simp only [Prod.mk.injEq, phi2] at heq; split_ifs at heq <;> omega
      · right; right; refine ⟨hmem, ?_⟩
        dsimp [IsDiagonal]
        have hnot1 : j ≠ i + 1 := by
          intro hji
          by_cases hia : i = a
          · apply heq; subst hia hji; dsimp [phi2]; rw [if_pos le_rfl, if_neg (by omega)]
            ext <;> dsimp <;> omega
          · have : phi2 a b j = phi2 a b i + 1 := by dsimp [phi2]; split_ifs <;> omega
            have hnd := (hD.1 _ hmem).1; dsimp at hnd; omega
        have hnot2 : ¬ (i = 0 ∧ j + 1 = N + 1 - (b - a)) := by
          rintro ⟨rfl, hjN⟩
          have hnd := (hD.1 _ hmem).2.2
          apply hnd
          dsimp [phi2]; split_ifs <;> omega
        exact ⟨by omega, hj, hnot2⟩

/-- General upper bound: a non-crossing set of diagonals on an `m`-gon has at most `m - 3` diagonals. -/
private lemma card_le_of_isNoncrossing :
    ∀ (m : ℕ) (S : Finset (ℕ × ℕ)), 3 ≤ m → IsNoncrossing m S → S.card + 3 ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hm hS
    by_cases hne : S.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hne
      have hd := hS.1 (a, b) hab
      have hN1_lt : b - a + 1 < m := by dsimp [IsDiagonal] at hd; omega
      have hN1_ge : 3 ≤ b - a + 1 := by dsimp [IsDiagonal] at hd; omega
      have hN2_lt : m + 1 - (b - a) < m := by dsimp [IsDiagonal] at hd; omega
      have hN2_ge : 3 ≤ m + 1 - (b - a) := by dsimp [IsDiagonal] at hd; omega
      have ih1 := ih (b - a + 1) hN1_lt (sub1 a b S) hN1_ge (sub1_isNoncrossing hS)
      have ih2 := ih (m + 1 - (b - a)) hN2_lt (sub2 a b S) hN2_ge
        (sub2_isNoncrossing hS hd.1 hd.2.1)
      have hc := card_split hS hab
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp; omega

private lemma isTriangle_sub1_iff {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {x y z : ℕ} :
    IsTriangle (b - a + 1) (sub1 a b D) x y z ↔
      x < b - a + 1 ∧ y < b - a + 1 ∧ z < b - a + 1 ∧
      IsTriangle N D (phi1 a x) (phi1 a y) (phi1 a z) := by
  simp only [IsTriangle, joined_sub1_iff hD hab]; tauto

private lemma isTriangle_sub2_iff {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {x y z : ℕ} :
    IsTriangle (N + 1 - (b - a)) (sub2 a b D) x y z ↔
      x < N + 1 - (b - a) ∧ y < N + 1 - (b - a) ∧ z < N + 1 - (b - a) ∧
      IsTriangle N D (phi2 a b x) (phi2 a b y) (phi2 a b z) := by
  simp only [IsTriangle, joined_sub2_iff hD hab]; tauto

private lemma isQuad_sub1_iff {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {p q r s : ℕ} :
    IsQuad (b - a + 1) (sub1 a b D) p q r s ↔
      p < b - a + 1 ∧ q < b - a + 1 ∧ r < b - a + 1 ∧ s < b - a + 1 ∧
      IsQuad N D (phi1 a p) (phi1 a q) (phi1 a r) (phi1 a s) := by
  have hd := hD.1 (a, b) hab
  simp only [IsQuad, joined_sub1_iff hD hab, mem_sub1_iff hD, mapE]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h2.2.2, h3.2.2, h4.2.2, ?_, ?_⟩
    · intro hm
      apply h5
      have hnd := hD.1 _ hm
      dsimp [IsDiagonal, phi1] at hnd
      refine ⟨hm, by omega, by omega, ?_⟩
      rintro ⟨hp0, hr⟩
      exact h4.2.2.2.2 |> fun _ => by
        have hlt := h1.2.2.1; have hlt2 := h2.2.2.1; have hlt3 := h3.2.2.1
        dsimp [phi1] at hlt hlt2 hlt3
        omega
    · intro hm
      apply h6
      have hnd := hD.1 _ hm
      dsimp [IsDiagonal, phi1] at hnd
      refine ⟨hm, by omega, by omega, ?_⟩
      rintro ⟨hq0, hs⟩
      have hlt := h1.2.2.1; have hlt2 := h2.2.2.1; have hlt3 := h3.2.2.1
      dsimp [phi1] at hlt hlt2 hlt3
      omega
  · rintro ⟨hp, hq, hr, hs, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨hp, hq, h1⟩, ⟨hq, hr, h2⟩, ⟨hr, hs, h3⟩, ⟨hp, hs, h4⟩,
      fun h => h5 h.1, fun h => h6 h.1⟩

private lemma isQuad_sub2_iff {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {p q r s : ℕ} :
    IsQuad (N + 1 - (b - a)) (sub2 a b D) p q r s ↔
      p < N + 1 - (b - a) ∧ q < N + 1 - (b - a) ∧ r < N + 1 - (b - a) ∧ s < N + 1 - (b - a) ∧
      IsQuad N D (phi2 a b p) (phi2 a b q) (phi2 a b r) (phi2 a b s) := by
  have hd := hD.1 (a, b) hab
  simp only [IsQuad, joined_sub2_iff hD hab, mem_sub2_iff hD hd.1 hd.2.1, mapE]
  have hm := phi2_strictMono a b
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h2.2.2, h3.2.2, h4.2.2, ?_, ?_⟩
    · intro hmem; apply h5; refine ⟨hmem, ?_⟩
      have hpq : p < q := (StrictMono.lt_iff_lt hm).1 h1.2.2.1
      have hqr : q < r := (StrictMono.lt_iff_lt hm).1 h2.2.2.1
      have hrs : r < s := (StrictMono.lt_iff_lt hm).1 h3.2.2.1
      exact ⟨by omega, h2.2.1, by intro ⟨h0, h1⟩; omega⟩
    · intro hmem; apply h6; refine ⟨hmem, ?_⟩
      have hpq : p < q := (StrictMono.lt_iff_lt hm).1 h1.2.2.1
      have hqr : q < r := (StrictMono.lt_iff_lt hm).1 h2.2.2.1
      have hrs : r < s := (StrictMono.lt_iff_lt hm).1 h3.2.2.1
      exact ⟨by omega, h3.2.1, by intro ⟨h0, h1⟩; omega⟩
  · rintro ⟨hp, hq, hr, hs, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨hp, hq, h1⟩, ⟨hq, hr, h2⟩, ⟨hr, hs, h3⟩, ⟨hp, hs, h4⟩,
      fun h => h5 h.1, fun h => h6 h.1⟩

private lemma joined_split {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) {x y : ℕ} (h : Joined N D x y) :
    (a ≤ x ∧ y ≤ b) ∨ (y ≤ a ∨ b ≤ x ∨ (x ≤ a ∧ b ≤ y)) := by
  have hd := hD.1 (a, b) hab
  rcases h with ⟨hxy, hyN, hs | ⟨hx0, hyN'⟩ | hmem⟩
  · by_cases h1 : x < a; · right; left; omega
    by_cases h2 : y ≤ b; · left; omega
    right; right; left; omega
  · right; right; right; exact ⟨by omega, by dsimp [IsDiagonal] at hd; omega⟩
  · rcases no_cross_split hD hab hmem with heq | hI | hO
    · simp only [Prod.mk.injEq] at heq; left; omega
    · left; exact ⟨hI.1, hI.2.1⟩
    · right; exact hO.1

private lemma triangles_split {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) :
    triangles N D =
      (triangles (b - a + 1) (sub1 a b D)).image (Finset.image (phi1 a)) ∪
      (triangles (N + 1 - (b - a)) (sub2 a b D)).image (Finset.image (phi2 a b)) := by
  classical
  have hd := hD.1 (a, b) hab
  have hab_lt : a + 1 < b := hd.1
  have hb_lt : b < N := hd.2.1
  ext S
  simp only [triangles, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, x, y, z, rfl, ht⟩
    have hxN : x < N := Finset.mem_range.1 (hsub (by simp))
    have hyN : y < N := Finset.mem_range.1 (hsub (by simp))
    have hzN : z < N := Finset.mem_range.1 (hsub (by simp))
    have hxy := joined_split hD hab ht.1
    have hyz := joined_split hD hab ht.2.1
    have hxz := joined_split hD hab ht.2.2
    have hlt1 : x < y := ht.1.1
    have hlt2 : y < z := ht.2.1.1
    by_cases hin : a ≤ x ∧ z ≤ b
    · left
      refine ⟨{psi1 a x, psi1 a y, psi1 a z}, ⟨?_, psi1 a x, psi1 a y, psi1 a z, rfl, ?_⟩, ?_⟩
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_range]
        rcases hw with rfl | rfl | rfl <;> dsimp [psi1] <;> omega
      · rw [isTriangle_sub1_iff hD hab]
        refine ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega, by dsimp [psi1]; omega, ?_⟩
        rw [phi1_psi1 hin.1, phi1_psi1 (by omega), phi1_psi1 (by omega)]
        exact ht
      · simp only [Finset.image_insert, Finset.image_singleton,
          phi1_psi1 hin.1, phi1_psi1 (show a ≤ y by omega), phi1_psi1 (show a ≤ z by omega)]
    · have hout : (x ≤ a ∨ b ≤ x) ∧ (y ≤ a ∨ b ≤ y) ∧ (z ≤ a ∨ b ≤ z) := by
        rcases hxy with ⟨h1, h2⟩ | h1 <;> rcases hyz with ⟨h3, h4⟩ | h2 <;>
          rcases hxz with ⟨h5, h6⟩ | h3
        · exact absurd ⟨h1, h6⟩ hin
        · rcases h3 with h | h | ⟨p, q⟩ <;> exact ⟨by omega, by omega, by omega⟩
        · rcases h2 with h | h | ⟨p, q⟩ <;> exact ⟨by omega, by omega, by omega⟩
        · rcases h2 with h | h | ⟨p, q⟩ <;> rcases h3 with h' | h' | ⟨p', q'⟩ <;>
            exact ⟨by omega, by omega, by omega⟩
        · rcases h1 with h | h | ⟨p, q⟩ <;> exact ⟨by omega, by omega, by omega⟩
        · rcases h1 with h | h | ⟨p, q⟩ <;> rcases h3 with h' | h' | ⟨p', q'⟩ <;>
            exact ⟨by omega, by omega, by omega⟩
        · rcases h1 with h | h | ⟨p, q⟩ <;> rcases h2 with h' | h' | ⟨p', q'⟩ <;>
            exact ⟨by omega, by omega, by omega⟩
        · rcases h1 with h | h | ⟨p, q⟩ <;> rcases h2 with h' | h' | ⟨p', q'⟩ <;>
            rcases h3 with h'' | h'' | ⟨p'', q''⟩ <;> exact ⟨by omega, by omega, by omega⟩
      right
      refine ⟨{psi2 a b x, psi2 a b y, psi2 a b z},
        ⟨?_, psi2 a b x, psi2 a b y, psi2 a b z, rfl, ?_⟩, ?_⟩
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_range]
        rcases hw with rfl | rfl | rfl
        · dsimp [psi2]; rcases hout.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.2 with h | h <;> split_ifs <;> omega
      · rw [isTriangle_sub2_iff hD hab]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [psi2]; rcases hout.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.2 with h | h <;> split_ifs <;> omega
        · rw [phi2_psi2 hd.1 hout.1, phi2_psi2 hd.1 hout.2.1, phi2_psi2 hd.1 hout.2.2]
          exact ht
      · simp only [Finset.image_insert, Finset.image_singleton,
          phi2_psi2 hd.1 hout.1, phi2_psi2 hd.1 hout.2.1, phi2_psi2 hd.1 hout.2.2]
  · rintro (⟨S', ⟨hsub, x, y, z, rfl, ht⟩, rfl⟩ | ⟨S', ⟨hsub, x, y, z, rfl, ht⟩, rfl⟩)
    · rw [isTriangle_sub1_iff hD hab] at ht
      refine ⟨?_, phi1 a x, phi1 a y, phi1 a z, by simp, ht.2.2.2⟩
      intro w hw; simp only [Finset.mem_image, Finset.mem_range] at hw ⊢
      rcases hw with ⟨u, hu, rfl⟩; exact phi1_lt_N hd.1 hd.2.1 (Finset.mem_range.1 (hsub hu))
    · rw [isTriangle_sub2_iff hD hab] at ht
      refine ⟨?_, phi2 a b x, phi2 a b y, phi2 a b z, by simp, ht.2.2.2⟩
      intro w hw; simp only [Finset.mem_image, Finset.mem_range] at hw ⊢
      rcases hw with ⟨u, hu, rfl⟩; exact phi2_lt_N hd.1 hd.2.1 (Finset.mem_range.1 (hsub hu))

private lemma quads_split {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) :
    quads N D =
      (quads (b - a + 1) (sub1 a b D)).image (Finset.image (phi1 a)) ∪
      (quads (N + 1 - (b - a)) (sub2 a b D)).image (Finset.image (phi2 a b)) := by
  classical
  have hd := hD.1 (a, b) hab
  have hab_lt : a + 1 < b := hd.1
  have hb_lt : b < N := hd.2.1
  ext S
  simp only [quads, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, p, q, r, s, rfl, hq⟩
    have hpN : p < N := Finset.mem_range.1 (hsub (by simp))
    have hqN : q < N := Finset.mem_range.1 (hsub (by simp))
    have hrN : r < N := Finset.mem_range.1 (hsub (by simp))
    have hsN : s < N := Finset.mem_range.1 (hsub (by simp))
    have h1 := joined_split hD hab hq.1
    have h2 := joined_split hD hab hq.2.1
    have h3 := joined_split hD hab hq.2.2.1
    have h4 := joined_split hD hab hq.2.2.2.1
    have hpr : (p, r) ≠ (a, b) := fun heq => hq.2.2.2.2.1 (heq ▸ hab)
    have hqs : (q, s) ≠ (a, b) := fun heq => hq.2.2.2.2.2 (heq ▸ hab)
    have hpq : p < q := hq.1.1
    have hqr : q < r := hq.2.1.1
    have hrs : r < s := hq.2.2.1.1
    by_cases hin : a ≤ p ∧ s ≤ b
    · left
      refine ⟨{psi1 a p, psi1 a q, psi1 a r, psi1 a s},
        ⟨?_, psi1 a p, psi1 a q, psi1 a r, psi1 a s, rfl, ?_⟩, ?_⟩
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_range]
        rcases hw with rfl | rfl | rfl | rfl <;> dsimp [psi1] <;> omega
      · rw [isQuad_sub1_iff hD hab]
        refine ⟨by dsimp [psi1]; omega, by dsimp [psi1]; omega,
          by dsimp [psi1]; omega, by dsimp [psi1]; omega, ?_⟩
        rw [phi1_psi1 hin.1, phi1_psi1 (by omega), phi1_psi1 (by omega), phi1_psi1 (by omega)]
        exact hq
      · simp only [Finset.image_insert, Finset.image_singleton,
          phi1_psi1 hin.1, phi1_psi1 (show a ≤ q by omega),
          phi1_psi1 (show a ≤ r by omega), phi1_psi1 (show a ≤ s by omega)]
    · have hout : (p ≤ a ∨ b ≤ p) ∧ (q ≤ a ∨ b ≤ q) ∧ (r ≤ a ∨ b ≤ r) ∧ (s ≤ a ∨ b ≤ s) := by
        have hpr' : p = a → r ≠ b := fun hp hr => hpr (by ext <;> dsimp <;> assumption)
        have hqs' : q = a → s ≠ b := fun hq hr => hqs (by ext <;> dsimp <;> assumption)
        have hp_ok : p ≤ a ∨ b ≤ p := by
          rcases h1 with ⟨_, _⟩ | hh
          · rcases h4 with ⟨_, _⟩ | hh4
            · exact absurd ⟨by omega, by omega⟩ hin
            · rcases hh4 with h | h | ⟨x, y⟩ <;> omega
          · rcases hh with h | h | ⟨x, y⟩ <;> omega
        have hq_ok : q ≤ a ∨ b ≤ q := by
          rcases h1 with ⟨_, _⟩ | hh1
          · rcases h2 with ⟨_, _⟩ | hh2
            · rcases h3 with ⟨_, _⟩ | hh3
              · exact absurd ⟨by omega, by omega⟩ hin
              · rcases hh3 with h | h | ⟨x, y⟩ <;>
                  (try exact absurd (by omega : r = b) (hpr' (by omega))) <;> omega
            · rcases hh2 with h | h | ⟨x, y⟩ <;> omega
          · rcases hh1 with h | h | ⟨x, y⟩ <;> omega
        have hr_ok : r ≤ a ∨ b ≤ r := by
          rcases h2 with ⟨_, _⟩ | hh2
          · rcases h3 with ⟨_, _⟩ | hh3
            · rcases h4 with ⟨_, _⟩ | hh4
              · exact absurd ⟨by omega, by omega⟩ hin
              · rcases hh4 with h | h | ⟨x, y⟩ <;>
                  (try exact absurd (by omega : s = b) (hqs' (by omega))) <;> omega
            · rcases hh3 with h | h | ⟨x, y⟩ <;> omega
          · rcases hh2 with h | h | ⟨x, y⟩ <;> omega
        have hs_ok : s ≤ a ∨ b ≤ s := by
          rcases h3 with ⟨_, _⟩ | hh3
          · rcases h4 with ⟨_, _⟩ | hh4
            · exact absurd ⟨by omega, by omega⟩ hin
            · rcases hh4 with h | h | ⟨x, y⟩ <;> omega
          · rcases hh3 with h | h | ⟨x, y⟩ <;> omega
        exact ⟨hp_ok, hq_ok, hr_ok, hs_ok⟩
      right
      refine ⟨{psi2 a b p, psi2 a b q, psi2 a b r, psi2 a b s},
        ⟨?_, psi2 a b p, psi2 a b q, psi2 a b r, psi2 a b s, rfl, ?_⟩, ?_⟩
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_range]
        rcases hw with rfl | rfl | rfl | rfl
        · dsimp [psi2]; rcases hout.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.2.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.2.2 with h | h <;> split_ifs <;> omega
      · rw [isQuad_sub2_iff hD hab]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp [psi2]; rcases hout.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.2.1 with h | h <;> split_ifs <;> omega
        · dsimp [psi2]; rcases hout.2.2.2 with h | h <;> split_ifs <;> omega
        · rw [phi2_psi2 hd.1 hout.1, phi2_psi2 hd.1 hout.2.1,
              phi2_psi2 hd.1 hout.2.2.1, phi2_psi2 hd.1 hout.2.2.2]
          exact hq
      · simp only [Finset.image_insert, Finset.image_singleton,
          phi2_psi2 hd.1 hout.1, phi2_psi2 hd.1 hout.2.1,
          phi2_psi2 hd.1 hout.2.2.1, phi2_psi2 hd.1 hout.2.2.2]
  · rintro (⟨S', ⟨hsub, p, q, r, s, rfl, hq⟩, rfl⟩ | ⟨S', ⟨hsub, p, q, r, s, rfl, hq⟩, rfl⟩)
    · rw [isQuad_sub1_iff hD hab] at hq
      refine ⟨?_, phi1 a p, phi1 a q, phi1 a r, phi1 a s, by simp, hq.2.2.2.2⟩
      intro w hw; simp only [Finset.mem_image, Finset.mem_range] at hw ⊢
      rcases hw with ⟨u, hu, rfl⟩; exact phi1_lt_N hd.1 hd.2.1 (Finset.mem_range.1 (hsub hu))
    · rw [isQuad_sub2_iff hD hab] at hq
      refine ⟨?_, phi2 a b p, phi2 a b q, phi2 a b r, phi2 a b s, by simp, hq.2.2.2.2⟩
      intro w hw; simp only [Finset.mem_image, Finset.mem_range] at hw ⊢
      rcases hw with ⟨u, hu, rfl⟩; exact phi2_lt_N hd.1 hd.2.1 (Finset.mem_range.1 (hsub hu))

private lemma pieces_disjoint {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) :
    Disjoint
      ((triangles (b - a + 1) (sub1 a b D) ∪ quads (b - a + 1) (sub1 a b D)).image
        (Finset.image (phi1 a)))
      ((triangles (N + 1 - (b - a)) (sub2 a b D) ∪ quads (N + 1 - (b - a)) (sub2 a b D)).image
        (Finset.image (phi2 a b))) := by
  classical
  have hd := hD.1 (a, b) hab
  rw [Finset.disjoint_left]
  intro S hS1 hS2
  simp only [Finset.mem_image, Finset.mem_union] at hS1 hS2
  obtain ⟨S1, h1, rfl⟩ := hS1
  obtain ⟨S2, h2, heq⟩ := hS2
  have hsub : S1.image (phi1 a) ⊆ {a, b} := by
    intro w hw
    have hw2 : w ∈ S2.image (phi2 a b) := heq.symm ▸ hw
    rcases Finset.mem_image.1 hw with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hw2 with ⟨y, _, hy⟩
    have hx_lt : x < b - a + 1 := by
      rcases h1 with ht | hq
      · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1 hx)
      · exact Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hq).1 hx)
    have hxb : a + x ≤ b := by dsimp [IsDiagonal] at hd; omega
    have := phi1_eq_phi2_iff hd.1 hxb hy.symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have hcard_le : (S1.image (phi1 a)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  rw [Finset.card_image_of_injective _ (phi1_strictMono a).injective] at hcard_le
  have hcard_ge : 3 ≤ S1.card := by
    rcases h1 with ht | hq
    · obtain ⟨_, x, y, z, rfl, htr⟩ := Finset.mem_filter.1 ht
      have hxy : x ≠ y := by have := htr.1.1; omega
      have hyz : y ≠ z := by have := htr.2.1.1; omega
      have hxz : x ≠ z := by have := htr.2.2.1; omega
      simp [hxy, hyz, hxz]
    · obtain ⟨_, p, q, r, s, rfl, hqd⟩ := Finset.mem_filter.1 hq
      have h1' : p < q := hqd.1.1
      have h2' : q < r := hqd.2.1.1
      have h3' : r < s := hqd.2.2.1.1
      have : ({p, q, r} : Finset ℕ) ⊆ {p, q, r, s} := by intro w hw; simp at hw ⊢; tauto
      have hle := Finset.card_le_card this
      have hc3 : ({p, q, r} : Finset ℕ).card = 3 := by
        simp [show p ≠ q by omega, show p ≠ r by omega, show q ≠ r by omega]
      omega
  omega

private lemma isDissection_split {N a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsDissection N D) (hab : (a, b) ∈ D) :
    IsDissection (b - a + 1) (sub1 a b D) ∧
    IsDissection (N + 1 - (b - a)) (sub2 a b D) := by
  classical
  -- We prove the upper bound on pieces simultaneously by strong induction
  have upper : ∀ (m : ℕ) (E : Finset (ℕ × ℕ)), 3 ≤ m → IsNoncrossing m E →
      (triangles m E).card + 2 * (quads m E).card + 2 ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro E hm hE
      by_cases hne : E.Nonempty
      · obtain ⟨⟨p, q⟩, hpq⟩ := hne
        have hdp := hE.1 (p, q) hpq
        have hN1_lt : q - p + 1 < m := by dsimp [IsDiagonal] at hdp; omega
        have hN1_ge : 3 ≤ q - p + 1 := by dsimp [IsDiagonal] at hdp; omega
        have hN2_lt : m + 1 - (q - p) < m := by dsimp [IsDiagonal] at hdp; omega
        have hN2_ge : 3 ≤ m + 1 - (q - p) := by dsimp [IsDiagonal] at hdp; omega
        have u1 := ih (q - p + 1) hN1_lt (sub1 p q E) hN1_ge (sub1_isNoncrossing hE)
        have u2 := ih (m + 1 - (q - p)) hN2_lt (sub2 p q E) hN2_ge
          (sub2_isNoncrossing hE hdp.1 hdp.2.1)
        have hdt := pieces_disjoint hE hpq
        have ht_inj1 : Function.Injective (Finset.image (phi1 p)) :=
          Finset.image_injective (phi1_strictMono p).injective
        have ht_inj2 : Function.Injective (Finset.image (phi2 p q)) :=
          Finset.image_injective (phi2_strictMono p q).injective
        have ht_eq : (triangles m E).card =
            (triangles (q - p + 1) (sub1 p q E)).card +
            (triangles (m + 1 - (q - p)) (sub2 p q E)).card := by
          rw [triangles_split hE hpq, Finset.card_union_of_disjoint,
              Finset.card_image_of_injective _ ht_inj1,
              Finset.card_image_of_injective _ ht_inj2]
          exact Disjoint.mono (Finset.image_subset_image Finset.subset_union_left)
            (Finset.image_subset_image Finset.subset_union_left) hdt
        have hq_eq : (quads m E).card =
            (quads (q - p + 1) (sub1 p q E)).card +
            (quads (m + 1 - (q - p)) (sub2 p q E)).card := by
          rw [quads_split hE hpq, Finset.card_union_of_disjoint,
              Finset.card_image_of_injective _ ht_inj1,
              Finset.card_image_of_injective _ ht_inj2]
          exact Disjoint.mono (Finset.image_subset_image Finset.subset_union_right)
            (Finset.image_subset_image Finset.subset_union_right) hdt
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        by_cases h3 : m = 3
        · subst h3
          have hq0 : quads 3 ∅ = ∅ := by
            ext S; simp only [quads, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, p, q, r, s, _, hq⟩
            have := hq.1.1; have := hq.2.1.1; have := hq.2.2.1.1; have := hq.2.2.2.1.2.1; omega
          have ht1 : (triangles 3 ∅).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro S1 h1 S2 h2
            obtain ⟨_, x1, y1, z1, rfl, ht1⟩ := Finset.mem_filter.1 h1
            obtain ⟨_, x2, y2, z2, rfl, ht2⟩ := Finset.mem_filter.1 h2
            have : x1 = 0 ∧ y1 = 1 ∧ z1 = 2 := by
              have := ht1.1.1; have := ht1.2.1.1; have := ht1.2.2.1; have := ht1.2.2.2.1; omega
            have : x2 = 0 ∧ y2 = 1 ∧ z2 = 2 := by
              have := ht2.1.1; have := ht2.2.1.1; have := ht2.2.2.1; have := ht2.2.2.2.1; omega
            simp [*]
          rw [hq0]; simp; omega
        · by_cases h4 : m = 4
          · subst h4
            have ht0 : triangles 4 ∅ = ∅ := by
              ext S; simp only [triangles, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, x, y, z, _, ht⟩
              have h1 := ht.1.2.2; have h2 := ht.2.1.2.2; have h3 := ht.2.2.2.2
              simp only [Finset.notMem_empty, or_false] at h1 h2 h3
              have := ht.1.1; have := ht.2.1.1; have := ht.2.2.2.1
              omega
            have hq1 : (quads 4 ∅).card ≤ 1 := by
              apply Finset.card_le_one.2
              intro S1 h1 S2 h2
              obtain ⟨_, p1, q1, r1, s1, rfl, hq1⟩ := Finset.mem_filter.1 h1
              obtain ⟨_, p2, q2, r2, s2, rfl, hq2⟩ := Finset.mem_filter.1 h2
              have : p1 = 0 ∧ q1 = 1 ∧ r1 = 2 ∧ s1 = 3 := by
                have := hq1.1.1; have := hq1.2.1.1; have := hq1.2.2.1.1; have := hq1.2.2.2.1.2.1; omega
              have : p2 = 0 ∧ q2 = 1 ∧ r2 = 2 ∧ s2 = 3 := by
                have := hq2.1.1; have := hq2.2.1.1; have := hq2.2.2.1.1; have := hq2.2.2.1.2.1; omega
              simp [*]
            rw [ht0]; simp; omega
          · have hm5 : 5 ≤ m := by omega
            have ht0 : triangles m ∅ = ∅ := by
              ext S; simp only [triangles, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, x, y, z, _, ht⟩
              have h1 := ht.1.2.2; have h2 := ht.2.1.2.2; have h3 := ht.2.2.2.2
              simp only [Finset.notMem_empty, or_false] at h1 h2 h3
              have := ht.1.1; have := ht.2.1.1; have := ht.2.2.2.1
              omega
            have hq0 : quads m ∅ = ∅ := by
              ext S; simp only [quads, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, p, q, r, s, _, hq⟩
              have h1 := hq.1.2.2; have h2 := hq.2.1.2.2; have h3 := hq.2.2.1.2.2; have h4 := hq.2.2.2.1.2.2
              simp only [Finset.notMem_empty, or_false] at h1 h2 h3 h4
              have := hq.1.1; have := hq.2.1.1; have := hq.2.2.1.1; have := hq.2.2.2.1.2.1
              omega
            rw [ht0, hq0]; simp; omega
  have hd : IsDiagonal N (a, b) := hD.1.1 (a, b) hab
  dsimp [IsDiagonal] at hd
  have hnc1 : IsNoncrossing (b - a + 1) (sub1 a b D) := sub1_isNoncrossing hD.1
  have hnc2 : IsNoncrossing (N + 1 - (b - a)) (sub2 a b D) :=
    sub2_isNoncrossing hD.1 hd.1 hd.2.1
  have u1 := upper (b - a + 1) (sub1 a b D) (by omega) hnc1
  have u2 := upper (N + 1 - (b - a)) (sub2 a b D) (by omega) hnc2
  have hdt := pieces_disjoint hD.1 hab
  have ht_inj1 : Function.Injective (Finset.image (phi1 a)) :=
    Finset.image_injective (phi1_strictMono a).injective
  have ht_inj2 : Function.Injective (Finset.image (phi2 a b)) :=
    Finset.image_injective (phi2_strictMono a b).injective
  have ht_eq : (triangles N D).card =
      (triangles (b - a + 1) (sub1 a b D)).card +
      (triangles (N + 1 - (b - a)) (sub2 a b D)).card := by
    rw [triangles_split hD.1 hab, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ ht_inj1,
        Finset.card_image_of_injective _ ht_inj2]
    exact Disjoint.mono (Finset.image_subset_image Finset.subset_union_left)
      (Finset.image_subset_image Finset.subset_union_left) hdt
  have hq_eq : (quads N D).card =
      (quads (b - a + 1) (sub1 a b D)).card +
      (quads (N + 1 - (b - a)) (sub2 a b D)).card := by
    rw [quads_split hD.1 hab, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ ht_inj1,
        Finset.card_image_of_injective _ ht_inj2]
    exact Disjoint.mono (Finset.image_subset_image Finset.subset_union_right)
      (Finset.image_subset_image Finset.subset_union_right) hdt
  have heq := hD.2
  exact ⟨⟨hnc1, by omega⟩, ⟨hnc2, by omega⟩⟩

private lemma isFriezeOf_sub1 {N a b : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) (hf : IsFriezeOf N D f) :
    IsFriezeOf (b - a + 1) (sub1 a b D) (fun i j => f (phi1 a i) (phi1 a j)) := by
  have hd := hD.1 (a, b) hab
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hf.1 _ _ ((joined_sub1_iff hD hab).1 hij).2.2
  · intro p q r s hq
    exact hf.2.1 _ _ _ _ ((isQuad_sub1_iff hD hab).1 hq).2.2.2.2
  · intro i k j l hik hkj hjl hl
    have hm := phi1_strictMono a
    exact hf.2.2 _ _ _ _ (hm hik) (hm hkj) (hm hjl) (phi1_lt_N hd.1 hd.2.1 hl)

private lemma isFriezeOf_sub2 {N a b : ℕ} {D : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℤ√2}
    (hD : IsNoncrossing N D) (hab : (a, b) ∈ D) (hf : IsFriezeOf N D f) :
    IsFriezeOf (N + 1 - (b - a)) (sub2 a b D) (fun i j => f (phi2 a b i) (phi2 a b j)) := by
  have hd := hD.1 (a, b) hab
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hf.1 _ _ ((joined_sub2_iff hD hab).1 hij).2.2
  · intro p q r s hq
    exact hf.2.1 _ _ _ _ ((isQuad_sub2_iff hD hab).1 hq).2.2.2.2
  · intro i k j l hik hkj hjl hl
    have hm := phi2_strictMono a b
    exact hf.2.2 _ _ _ _ (hm hik) (hm hkj) (hm hjl) (phi2_lt_N hd.1 hd.2.1 hl)

private lemma isTower_map {M N : ℕ} {D' D : Finset (ℕ × ℕ)} {φ : ℕ → ℕ}
    (hinj : Function.Injective φ)
    (hT : ∀ S, S ∈ triangles M D' → S.image φ ∈ triangles N D)
    (hQ : ∀ S, S ∈ quads M D' → S.image φ ∈ quads N D)
    (hA : ∀ x y, Adj M D' x y → Adj N D (φ x) (φ y))
    {S : Finset (Finset ℕ)} (h : IsTower M D' S) :
    IsTower N D (S.image (Finset.image φ)) := by
  obtain ⟨n, r, u, v, htri, hqs, hSeq, hScard⟩ := h
  refine ⟨n, φ r, φ ∘ u, φ ∘ v, ?_, ?_, ?_, ?_⟩
  · have := hT _ htri; simpa using this
  · intro i hi
    obtain ⟨hq, h1, h2, h3, h4⟩ := hqs i hi
    exact ⟨by simpa using hQ _ hq, hA _ _ h1, hA _ _ h2, hA _ _ h3, hA _ _ h4⟩
  · rw [hSeq]
    ext T
    simp [Finset.image_insert, Finset.image_image, Function.comp]
  · rw [Finset.card_image_of_injective _ (Finset.image_injective hinj), hScard]

private noncomputable def finpartition_union {α : Type*} [DecidableEq α] {A B : Finset α}
    (hd : Disjoint A B) (PA : Finpartition A) (PB : Finpartition B) :
    Finpartition (A ∪ B) where
  parts := PA.parts ∪ PB.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hne
    simp only [Finset.mem_coe, Finset.mem_union] at hX hY
    rcases hX with hX | hX <;> rcases hY with hY | hY
    · exact PA.supIndep.pairwiseDisjoint hX hY hne
    · exact Disjoint.mono (PA.le hX) (PB.le hY) hd
    · exact Disjoint.mono (PB.le hX) (PA.le hY) hd.symm
    · exact PB.supIndep.pairwiseDisjoint hX hY hne
  sup_parts := by
    rw [Finset.sup_union, PA.sup_parts, PB.sup_parts]; rfl
  bot_notMem := by
    simp only [Finset.mem_union, not_or]
    exact ⟨PA.bot_notMem, PB.bot_notMem⟩

private noncomputable def finpartition_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} (g : α → β) (hg : Function.Injective g) (PA : Finpartition A) :
    Finpartition (A.image g) where
  parts := PA.parts.image (Finset.image g)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hne
    obtain ⟨X', hX', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
    obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hY)
    have hne' : X' ≠ Y' := fun h => hne (by rw [h])
    have hdj : Disjoint X' Y' := PA.supIndep.pairwiseDisjoint hX' hY' hne'
    change Disjoint (X'.image g) (Y'.image g)
    rw [Finset.disjoint_left] at hdj ⊢
    intro x hx1 hx2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx1
    obtain ⟨v, hv, huv⟩ := Finset.mem_image.1 hx2
    exact hdj hu (hg huv ▸ hv)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, id_eq, exists_exists_and_eq_and]
    have hsup := PA.sup_parts
    constructor
    · rintro ⟨S, hS, u, hu, rfl⟩
      refine ⟨u, ?_, rfl⟩
      rw [← hsup, Finset.mem_sup]
      exact ⟨S, hS, hu⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← hsup, Finset.mem_sup] at hu
      obtain ⟨S, hS, huS⟩ := hu
      exact ⟨S, hS, u, huS, rfl⟩
  bot_notMem := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro S hS hemp
    have : S = ∅ := by
      have hc : (S.image g).card = 0 := by rw [hemp]; rfl
      rw [Finset.card_image_of_injective _ hg] at hc
      exact Finset.card_eq_zero.1 hc
    exact PA.bot_notMem (by change ∅ ∈ PA.parts; rwa [← this])

end Split

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2307_00440_c2.main := by
  intro hH1 hH2 N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D f hN hD hf
    constructor
    · intro hU
      obtain ⟨T, hTnc, hTcard, hTunit⟩ := hU
      by_cases hdisj : Disjoint T D
      · exact hH2 N D f hN hD hf ⟨T, hTnc, hTcard, hTunit, hdisj⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨⟨a, b⟩, habT, habD⟩ := hdisj
        have hd : IsDiagonal N (a, b) := hD.1.1 (a, b) habD
        have hN1_lt : b - a + 1 < N := by dsimp [IsDiagonal] at hd; omega
        have hN1_ge : 3 ≤ b - a + 1 := by dsimp [IsDiagonal] at hd; omega
        have hN2_lt : N + 1 - (b - a) < N := by dsimp [IsDiagonal] at hd; omega
        have hN2_ge : 3 ≤ N + 1 - (b - a) := by dsimp [IsDiagonal] at hd; omega
        obtain ⟨hD1, hD2⟩ := isDissection_split hD habD
        have hf1 := isFriezeOf_sub1 hD.1 habD hf
        have hf2 := isFriezeOf_sub2 hD.1 habD hf
        have hT1nc : IsNoncrossing (b - a + 1) (sub1 a b T) := sub1_isNoncrossing hTnc
        have hT2nc : IsNoncrossing (N + 1 - (b - a)) (sub2 a b T) :=
          sub2_isNoncrossing hTnc hd.1 hd.2.1
        have hT1le := card_le_of_isNoncrossing (b - a + 1) (sub1 a b T) hN1_ge hT1nc
        have hT2le := card_le_of_isNoncrossing (N + 1 - (b - a)) (sub2 a b T) hN2_ge hT2nc
        have hTc := card_split hTnc habT
        have hU1 : IsUnitary (b - a + 1) (fun i j => f (phi1 a i) (phi1 a j)) :=
          ⟨sub1 a b T, hT1nc, by omega, fun e he => hTunit _ ((mem_sub1_iff hTnc).1 he).1⟩
        have hU2 : IsUnitary (N + 1 - (b - a)) (fun i j => f (phi2 a b i) (phi2 a b j)) :=
          ⟨sub2 a b T, hT2nc, by omega,
            fun e he => hTunit _ ((mem_sub2_iff hTnc hd.1 hd.2.1).1 he).1⟩
        obtain ⟨P1, hP1⟩ := (ih (b - a + 1) hN1_lt (sub1 a b D) _ hN1_ge hD1 hf1).1 hU1
        obtain ⟨P2, hP2⟩ := (ih (N + 1 - (b - a)) hN2_lt (sub2 a b D) _ hN2_ge hD2 hf2).1 hU2
        have hdt := pieces_disjoint hD.1 habD
        have hUeq : triangles N D ∪ quads N D =
            (triangles (b - a + 1) (sub1 a b D) ∪ quads (b - a + 1) (sub1 a b D)).image
              (Finset.image (phi1 a)) ∪
            (triangles (N + 1 - (b - a)) (sub2 a b D) ∪ quads (N + 1 - (b - a)) (sub2 a b D)).image
              (Finset.image (phi2 a b)) := by
          rw [triangles_split hD.1 habD, quads_split hD.1 habD, Finset.image_union, Finset.image_union]
          ext S; simp only [Finset.mem_union]; tauto
        let P1' := finpartition_map (Finset.image (phi1 a))
          (Finset.image_injective (phi1_strictMono a).injective) P1
        let P2' := finpartition_map (Finset.image (phi2 a b))
          (Finset.image_injective (phi2_strictMono a b).injective) P2
        refine ⟨(finpartition_union hdt P1' P2').copy hUeq.symm, ?_⟩
        intro S hS
        have hS' : S ∈ P1'.parts ∪ P2'.parts := by simpa [finpartition_union] using hS
        rcases Finset.mem_union.1 hS' with h1 | h2
        · obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.1 (by simpa [P1', finpartition_map] using h1)
          refine isTower_map (phi1_strictMono a).injective ?_ ?_ ?_ (hP1 S0 hS0)
          · intro T hT; rw [triangles_split hD.1 habD]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)
          · intro Q hQ; rw [quads_split hD.1 habD]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)
          · intro x y h; rcases h with h | h
            · exact Or.inl ((joined_sub1_iff hD.1 habD).1 h).2.2
            · exact Or.inr ((joined_sub1_iff hD.1 habD).1 h).2.2
        · obtain ⟨S0, hS0, rfl⟩ := Finset.mem_image.1 (by simpa [P2', finpartition_map] using h2)
          refine isTower_map (phi2_strictMono a b).injective ?_ ?_ ?_ (hP2 S0 hS0)
          · intro T hT; rw [triangles_split hD.1 habD]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)
          · intro Q hQ; rw [quads_split hD.1 habD]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)
          · intro x y h; rcases h with h | h
            · exact Or.inl ((joined_sub2_iff hD.1 habD).1 h).2.2
            · exact Or.inr ((joined_sub2_iff hD.1 habD).1 h).2.2
    · exact hH1 N D f hN hD hf

end OMA.R_arxiv_2307_00440_c2_R1
