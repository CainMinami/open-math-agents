import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines_c2
import Mathlib

/-!
Proof of wp-finding-matching-upper-and-lower-bounds-for-k-sets-and-halving-lines-c2.
Source of the argument: T. K. Dey, Improved bounds for planar k-sets and related problems, Discrete Comput. Geom. 19
(1998), 373-382 (convex chains and the crossing lemma), https://doi.org/10.1007/PL00009354.

Outline. Points are perturbed so that abscissae are distinct and no three are collinear (this loses no k-set).
An edge is a pair of points p, q with p left of q; a k-edge has exactly k points above its line.
1. Rotating a line about a point, outgoing and incoming k-edges alternate (`alt`, `G_out`, `G_in`), so k-edges are
   linked into concave chains (`Nx`). Each crossing of two k-edges is charged to the common upper tangent pq of their
   chains, a line with at most k points above, and the charging is injective (`walk`, `cross_le`).
2. Random sampling (written as a weighted sum over subsets) bounds the number of pairs with at most k points above by
   4 (k+1) n (`atmost`), following Clarkson and Shor.
3. A noncrossing set of straight edges on n points has at most 3 n edges (`plane`); sampling again gives the crossing
   inequality e r^2 <= 3 n r + cr r^4 for r in [0,1] (`crossing_ineq`). With r = (k+1)^(-1/3): e <= 7 n (k+1)^(1/3).
4. Every k-set is cut off by a line through one of its points and one other point (`tang`), which gives 28 n k^(1/3);
   every halving line can be tilted to cut off a set of floor(n/2) points, and is determined by that set
   (`HL_exists`, `Rl_unique`).
-/

open Finset
namespace KS
open Classical

variable {ι : Type*} [Fintype ι]

noncomputable def sl (X Y : ι → ℝ) (i j : ι) : ℝ := (Y j - Y i) / (X j - X i)

noncomputable def cnt (X Y : ι → ℝ) (i : ι) (t : ℝ) : ℕ :=
  (univ.filter fun l => Y i + t * (X l - X i) < Y l).card

def GP (X Y : ι → ℝ) : Prop := Function.Injective X ∧
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → sl X Y i j ≠ sl X Y i l

noncomputable def EE (X Y : ι → ℝ) (k : ℕ) : Finset (ι × ι) :=
  univ.filter fun e => X e.1 < X e.2 ∧ cnt X Y e.1 (sl X Y e.1 e.2) = k

def Cr (X Y : ι → ℝ) (e f : ι × ι) : Prop :=
  sl X Y e.1 e.2 < sl X Y f.1 f.2 ∧ ∃ x, X e.1 < x ∧ x < X e.2 ∧ X f.1 < x ∧ x < X f.2 ∧
    Y e.1 + sl X Y e.1 e.2 * (x - X e.1) = Y f.1 + sl X Y f.1 f.2 * (x - X f.1)

lemma sl_symm (X Y : ι → ℝ) (i j : ι) : sl X Y i j = sl X Y j i := by
  unfold sl
  rw [← neg_sub (Y i), ← neg_sub (X i), neg_div_neg_eq]

lemma sl_spec (X Y : ι → ℝ) {i j : ι} (h : X i ≠ X j) : Y j = Y i + sl X Y i j * (X j - X i) := by
  unfold sl
  have : X j - X i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

lemma cnt_swap (X Y : ι → ℝ) {i j : ι} (h : X i ≠ X j) :
    cnt X Y i (sl X Y i j) = cnt X Y j (sl X Y i j) := by
  unfold cnt
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  have := sl_spec X Y h
  have e : Y i + sl X Y i j * (X l - X i) = Y j + sl X Y i j * (X l - X j) := by
    rw [this]; ring
  rw [e]

lemma gp_inj {X Y : ι → ℝ} (hG : GP X Y) {i j l : ι} (hj : i ≠ j) (hl : i ≠ l)
    (h : sl X Y i j = sl X Y i l) : j = l := by
  by_contra hne
  exact hG.2 i j l hj hl hne h

lemma above_right (X Y : ι → ℝ) {i l : ι} (t : ℝ) (h : X i < X l) :
    Y i + t * (X l - X i) < Y l ↔ t < sl X Y i l := by
  have h1 := sl_spec X Y h.ne
  have h2 : 0 < X l - X i := sub_pos.mpr h
  constructor
  · intro h3
    by_contra h4
    push Not at h4
    nlinarith
  · intro h3
    nlinarith

lemma above_left (X Y : ι → ℝ) {i l : ι} (t : ℝ) (h : X l < X i) :
    Y i + t * (X l - X i) < Y l ↔ sl X Y i l < t := by
  have h1 := sl_spec X Y h.ne'
  have h2 : 0 < X i - X l := sub_pos.mpr h
  constructor
  · intro h3
    by_contra h4
    push Not at h4
    nlinarith
  · intro h3
    nlinarith

lemma cnt_split {X : ι → ℝ} (Y : ι → ℝ) (hX : Function.Injective X) (i : ι) (t : ℝ) :
    cnt X Y i t = #((univ.filter fun l => X i < X l).filter fun l => t < sl X Y i l) +
      #((univ.filter fun l => X l < X i).filter fun l => sl X Y i l < t) := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rcases lt_trichotomy (X l) (X i) with h | h | h
    · rw [above_left X Y t h]
      constructor
      · intro h'; exact Or.inr ⟨h, h'⟩
      · rintro (h' | h')
        · exact absurd h'.1 (not_lt.mpr h.le)
        · exact h'.2
    · have := hX h
      subst this
      simp
    · rw [above_right X Y t h]
      constructor
      · intro h'; exact Or.inl ⟨h, h'⟩
      · rintro (h' | h')
        · exact h'.2
        · exact absurd h'.1 (not_lt.mpr h.le)
  · rw [disjoint_left]
    intro l h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact absurd h1.1 (not_lt.mpr h2.1.le)

lemma alt {α : Type*} (R L : Finset α) (σ : α → ℝ) (k : ℕ)
    (hinj : ∀ l ∈ L, ∀ l' ∈ L, σ l = σ l' → l = l') (s : ℝ) (hsL : ∀ l ∈ L, σ l ≠ s)
    (hs : #(R.filter fun r => s < σ r) + #(L.filter fun l => σ l < s) ≤ k) :
    ∀ (n : ℕ) (t : ℝ), #(L.filter (fun l => s < σ l ∧ σ l < t)) = n → s < t →
      k + 1 ≤ #(R.filter fun r => t ≤ σ r) + #(L.filter fun l => σ l < t) →
      ∃ l ∈ L, s < σ l ∧ σ l < t ∧
        #(R.filter fun r => σ l < σ r) + #(L.filter fun r => σ r < σ l) = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn hst ht
  by_cases hne : (L.filter (fun l => s < σ l ∧ σ l < t)).Nonempty
  · obtain ⟨m, hm, hmax⟩ := exists_max_image _ σ hne
    simp only [mem_filter] at hm hmax
    obtain ⟨hmL, hsm, hmt⟩ := hm
    have h1 : #(R.filter fun r => t ≤ σ r) ≤ #(R.filter fun r => σ m < σ r) := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hmt hx.2⟩
    have h2 : #(L.filter fun l => σ l < t) ≤ #(L.filter fun l => σ l < σ m) + 1 := by
      refine le_trans (card_le_card (t := insert m (L.filter fun l => σ l < σ m)) ?_)
        (card_insert_le _ _)
      intro x hx
      simp only [mem_filter, mem_insert] at hx ⊢
      rcases lt_trichotomy (σ x) (σ m) with h | h | h
      · exact Or.inr ⟨hx.1, h⟩
      · exact Or.inl (hinj x hx.1 m hmL h)
      · exact absurd (hmax x ⟨hx.1, hsm.trans h, hx.2⟩) (not_le.mpr h)
    by_cases hk : #(R.filter fun r => σ m < σ r) + #(L.filter fun r => σ r < σ m) = k
    · exact ⟨m, hmL, hsm, hmt, hk⟩
    · have h3 : #(R.filter fun r => σ m < σ r) ≤ #(R.filter fun r => σ m ≤ σ r) := by
        apply card_le_card
        intro x hx
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.le⟩
      have h4 : #(L.filter (fun l => s < σ l ∧ σ l < σ m)) < n := by
        rw [← hn]
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · refine ⟨m, ?_, ?_⟩
          · simp only [mem_filter]; exact ⟨hmL, hsm, hmt⟩
          · simp
        · intro x hx
          simp only [mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.trans hmt⟩
      obtain ⟨l, hl, a, b, c⟩ := ih _ h4 (σ m) rfl hsm (by omega)
      exact ⟨l, hl, a, b.trans hmt, c⟩
  · exfalso
    have h1 : #(R.filter fun r => t ≤ σ r) ≤ #(R.filter fun r => s < σ r) := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hst hx.2⟩
    have h2 : #(L.filter fun l => σ l < t) ≤ #(L.filter fun l => σ l < s) := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rcases lt_trichotomy (σ x) s with h | h | h
      · exact h
      · exact absurd h (hsL x hx.1)
      · exact absurd ⟨x, by simp only [mem_filter]; exact ⟨hx.1, h, hx.2⟩⟩ hne
    omega

lemma ne_of_X {X : ι → ℝ} {i j : ι} (h : X i < X j) : i ≠ j := by
  rintro rfl; exact lt_irrefl _ h

lemma G_out {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} {p r : ι} (hpr : X p < X r)
    (hk : cnt X Y p (sl X Y p r) = k) {t : ℝ} (hst : sl X Y p r < t)
    (ht : k + 1 ≤ cnt X Y p t ∨ ∃ r', X p < X r' ∧ t = sl X Y p r' ∧ cnt X Y p t = k) :
    ∃ u, X u < X p ∧ sl X Y p r < sl X Y p u ∧ sl X Y p u < t ∧ cnt X Y p (sl X Y p u) = k := by
  have key := alt (univ.filter fun l => X p < X l) (univ.filter fun l => X l < X p) (sl X Y p) k
    (by
      intro l hl l' hl' h
      simp only [mem_filter, mem_univ, true_and] at hl hl'
      exact gp_inj hG (ne_of_X hl).symm (ne_of_X hl').symm h)
    (sl X Y p r)
    (by
      intro l hl h
      simp only [mem_filter, mem_univ, true_and] at hl
      have := gp_inj hG (ne_of_X hl).symm (ne_of_X hpr) h
      subst this
      exact absurd hl (not_lt.mpr hpr.le))
    (by rw [← cnt_split Y hG.1]; exact hk.le) _ t rfl hst
    (by
      have hmono : #((univ.filter fun l => X p < X l).filter fun l => t < sl X Y p l) ≤
          #((univ.filter fun l => X p < X l).filter fun l => t ≤ sl X Y p l) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.le⟩
      rcases ht with h | ⟨r', h1, h2, h3⟩
      · rw [cnt_split Y hG.1] at h
        omega
      · have : #((univ.filter fun l => X p < X l).filter fun l => t < sl X Y p l) <
          #((univ.filter fun l => X p < X l).filter fun l => t ≤ sl X Y p l) := by
          apply card_lt_card
          rw [ssubset_iff_of_subset]
          · refine ⟨r', ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, h2.le⟩
            · simp only [mem_filter, mem_univ, true_and, not_and, not_lt]; intro _; exact h2.ge
          · intro x hx
            rw [mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.le⟩
        rw [cnt_split Y hG.1] at h3
        omega)
  obtain ⟨l, hl, a, b, c⟩ := key
  rw [← cnt_split Y hG.1] at c
  simp only [mem_filter, mem_univ, true_and] at hl
  exact ⟨l, hl, a, b, c⟩

lemma G_in {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} {q u : ι} (hpr : X u < X q)
    (hk : cnt X Y q (sl X Y q u) = k) {t : ℝ} (hst : t < sl X Y q u)
    (ht : k + 1 ≤ cnt X Y q t ∨ ∃ u', X u' < X q ∧ t = sl X Y q u' ∧ cnt X Y q t = k) :
    ∃ v, X q < X v ∧ t < sl X Y q v ∧ sl X Y q v < sl X Y q u ∧ cnt X Y q (sl X Y q v) = k := by
  have conv : ∀ s : ℝ, cnt X Y q s =
      #((univ.filter fun l => X l < X q).filter fun l => -s < -sl X Y q l) +
      #((univ.filter fun l => X q < X l).filter fun l => -sl X Y q l < -s) := by
    intro s
    rw [cnt_split Y hG.1, add_comm]
    simp only [neg_lt_neg_iff]
  have key := alt (univ.filter fun l => X l < X q) (univ.filter fun l => X q < X l)
    (fun l => -sl X Y q l) k
    (by
      intro l hl l' hl' h
      simp only [mem_filter, mem_univ, true_and] at hl hl'
      exact gp_inj hG (ne_of_X hl) (ne_of_X hl') (neg_injective h))
    (-sl X Y q u)
    (by
      intro l hl h
      simp only [mem_filter, mem_univ, true_and] at hl
      have := gp_inj hG (ne_of_X hl) (ne_of_X hpr).symm (neg_injective h)
      subst this
      exact absurd hl (not_lt.mpr hpr.le))
    (by rw [← conv]; exact hk.le) _ (-t) rfl (neg_lt_neg hst)
    (by
      rcases ht with h | ⟨r', h1, h2, h3⟩
      · have hmono : #((univ.filter fun l => X l < X q).filter fun l => -t < -sl X Y q l) ≤
          #((univ.filter fun l => X l < X q).filter fun l => -t ≤ -sl X Y q l) := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.le⟩
        rw [conv] at h
        omega
      · have : #((univ.filter fun l => X l < X q).filter fun l => -t < -sl X Y q l) <
          #((univ.filter fun l => X l < X q).filter fun l => -t ≤ -sl X Y q l) := by
          apply card_lt_card
          rw [ssubset_iff_of_subset]
          · refine ⟨r', ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, by rw [h2]⟩
            · simp only [mem_filter, mem_univ, true_and, not_and, not_lt]; intro _; rw [h2]
          · intro x hx
            rw [mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.le⟩
        rw [conv] at h3
        omega)
  obtain ⟨l, hl, a, b, c⟩ := key
  rw [← conv] at c
  simp only [mem_filter, mem_univ, true_and] at hl
  exact ⟨l, hl, neg_lt_neg_iff.mp b, neg_lt_neg_iff.mp a, c⟩

def Nx (X Y : ι → ℝ) (k : ℕ) (e e' : ι × ι) : Prop :=
  e ∈ EE X Y k ∧ e' ∈ EE X Y k ∧ e.2 = e'.1 ∧ sl X Y e'.1 e'.2 < sl X Y e.1 e.2 ∧
  (∀ u, X u < X e.2 → cnt X Y e.2 (sl X Y e.2 u) = k →
    ¬ (sl X Y e'.1 e'.2 < sl X Y e.2 u ∧ sl X Y e.2 u < sl X Y e.1 e.2)) ∧
  (∀ v, X e.2 < X v → cnt X Y e.2 (sl X Y e.2 v) = k →
    ¬ (sl X Y e'.1 e'.2 < sl X Y e.2 v ∧ sl X Y e.2 v < sl X Y e.1 e.2))

lemma mem_EE {X Y : ι → ℝ} {k : ℕ} {e : ι × ι} :
    e ∈ EE X Y k ↔ X e.1 < X e.2 ∧ cnt X Y e.1 (sl X Y e.1 e.2) = k := by
  simp [EE]

lemma EE_cnt2 {X Y : ι → ℝ} {k : ℕ} {e : ι × ι} (h : e ∈ EE X Y k) :
    cnt X Y e.2 (sl X Y e.2 e.1) = k := by
  rw [mem_EE] at h
  rw [sl_symm X Y e.2 e.1, ← cnt_swap X Y h.1.ne]
  exact h.2

lemma Nx_right {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} {e a b : ι × ι} (ha : Nx X Y k e a)
    (hb : Nx X Y k e b) : a = b := by
  obtain ⟨_, a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨_, b1, b2, b3, b4, b5⟩ := hb
  rw [mem_EE] at a1 b1
  have hab : a.1 = b.1 := a2 ▸ b2
  have a3' : sl X Y e.2 a.2 < sl X Y e.1 e.2 := by rw [← a2] at a3; exact a3
  have b3' : sl X Y e.2 b.2 < sl X Y e.1 e.2 := by rw [← b2] at b3; exact b3
  rcases lt_trichotomy (sl X Y a.1 a.2) (sl X Y b.1 b.2) with h | h | h
  · exact absurd ⟨h.trans_eq (by rw [b2]), b3'⟩
      (a5 b.2 (by rw [b2]; exact b1.1) (by rw [b2]; exact b1.2))
  · rw [hab] at h
    have := gp_inj hG (hab ▸ ne_of_X a1.1) (ne_of_X b1.1) h
    exact Prod.ext hab this
  · exact absurd ⟨h.trans_eq (by rw [a2]), a3'⟩
      (b5 a.2 (by rw [a2]; exact a1.1) (by rw [a2]; exact a1.2))

lemma Nx_left {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} {e a b : ι × ι} (ha : Nx X Y k a e)
    (hb : Nx X Y k b e) : a = b := by
  obtain ⟨a1, _, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, _, b2, b3, b4, b5⟩ := hb
  have a1' := EE_cnt2 a1
  have b1' := EE_cnt2 b1
  rw [mem_EE] at a1 b1
  have hab : a.2 = b.2 := by rw [a2, b2]
  rcases lt_trichotomy (sl X Y a.1 a.2) (sl X Y b.1 b.2) with h | h | h
  · refine absurd ⟨?_, ?_⟩ (b4 a.1 (by rw [← hab]; exact a1.1) (by rw [← hab]; exact a1'))
    · rw [← hab, sl_symm X Y a.2]; exact a3
    · rw [← hab, sl_symm X Y a.2, hab]; rw [hab] at h; exact h
  · rw [sl_symm X Y a.1, sl_symm X Y b.1, hab] at h
    have := gp_inj hG (hab ▸ (ne_of_X a1.1).symm) (ne_of_X b1.1).symm h
    exact Prod.ext this hab
  · refine absurd ⟨?_, ?_⟩ (a4 b.1 (by rw [hab]; exact b1.1) (by rw [hab]; exact b1'))
    · rw [hab, sl_symm X Y b.2]; exact b3
    · rw [hab, sl_symm X Y b.2, ← hab]; rw [← hab] at h; exact h

lemma mid (X Y : ι → ℝ) {a b c : ι} (h1 : X a < X b) (h2 : X b < X c)
    (h : sl X Y a b < sl X Y b c) : sl X Y a b < sl X Y a c ∧ sl X Y a c < sl X Y b c := by
  have e1 := sl_spec X Y h1.ne
  have e2 := sl_spec X Y h2.ne
  have e3 := sl_spec X Y (h1.trans h2).ne
  have p1 : 0 < X b - X a := sub_pos.mpr h1
  have p2 : 0 < X c - X b := sub_pos.mpr h2
  have key : sl X Y a c * (X b - X a + (X c - X b)) =
      sl X Y a b * (X b - X a) + sl X Y b c * (X c - X b) := by linarith
  constructor
  · by_contra hh
    push Not at hh
    nlinarith [mul_le_mul_of_nonneg_right hh (add_pos p1 p2).le, mul_lt_mul_of_pos_right h p2]
  · by_contra hh
    push Not at hh
    nlinarith [mul_le_mul_of_nonneg_right hh (add_pos p1 p2).le, mul_lt_mul_of_pos_right h p1]

lemma walk {X Y : ι → ℝ} (hG : GP X Y) (k : ℕ) : ∀ (n : ℕ) (f g : ι × ι),
    #(univ.filter fun l => X l < X f.1) + #(univ.filter fun l => X g.2 < X l) = n →
    f ∈ EE X Y k → g ∈ EE X Y k → X f.1 < X g.2 →
    sl X Y f.1 f.2 < sl X Y f.1 g.2 → sl X Y f.1 g.2 < sl X Y g.1 g.2 →
    ∃ f' g' : ι × ι, f' ∈ EE X Y k ∧ g' ∈ EE X Y k ∧
      Relation.ReflTransGen (Nx X Y k) f' f ∧ Relation.ReflTransGen (Nx X Y k) g g' ∧
      X f'.1 < X g'.2 ∧ sl X Y f'.1 f'.2 < sl X Y f'.1 g'.2 ∧
      sl X Y f'.1 g'.2 < sl X Y g'.1 g'.2 ∧
      (∀ u, X u < X f'.1 → cnt X Y f'.1 (sl X Y f'.1 u) = k →
        ¬ (sl X Y f'.1 f'.2 < sl X Y f'.1 u ∧ sl X Y f'.1 u < sl X Y f'.1 g'.2)) ∧
      (∀ v, X g'.2 < X v → cnt X Y g'.2 (sl X Y g'.2 v) = k →
        ¬ (sl X Y f'.1 g'.2 < sl X Y g'.2 v ∧ sl X Y g'.2 v < sl X Y g'.1 g'.2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f g hn hf hg hfg h1 h2
  have hf' := mem_EE.mp hf
  have hg' := mem_EE.mp hg
  by_cases hA : (univ.filter fun u => X u < X f.1 ∧ cnt X Y f.1 (sl X Y f.1 u) = k ∧
      sl X Y f.1 f.2 < sl X Y f.1 u ∧ sl X Y f.1 u < sl X Y f.1 g.2).Nonempty
  · obtain ⟨u, hu, hmin⟩ := exists_min_image _ (sl X Y f.1) hA
    simp only [mem_filter, mem_univ, true_and] at hu hmin
    obtain ⟨u1, u2, u3, u4⟩ := hu
    have hm := mid X Y u1 hfg (by rw [sl_symm X Y u]; exact u4)
    have hE : (u, f.1) ∈ EE X Y k := by
      rw [mem_EE]
      refine ⟨u1, ?_⟩
      show cnt X Y u (sl X Y u f.1) = k
      rw [cnt_swap X Y u1.ne, sl_symm]
      exact u2
    have hN : Nx X Y k (u, f.1) f := by
      refine ⟨hE, hf, rfl, ?_, ?_, ?_⟩
      · show sl X Y f.1 f.2 < sl X Y u f.1
        rw [sl_symm X Y u]; exact u3
      · intro w w1 w2 w3
        have w3' : sl X Y f.1 f.2 < sl X Y f.1 w ∧ sl X Y f.1 w < sl X Y u f.1 := w3
        rw [sl_symm X Y u] at w3'
        exact absurd (hmin w ⟨w1, w2, w3'.1, w3'.2.trans u4⟩) (not_le.mpr w3'.2)
      · intro w w1 w2 w3
        have w3' : sl X Y f.1 f.2 < sl X Y f.1 w ∧ sl X Y f.1 w < sl X Y u f.1 := w3
        rw [sl_symm X Y u] at w3'
        obtain ⟨z, z1, z2, z3, z4⟩ := G_out hG hf'.1 hf'.2 w3'.1 (Or.inr ⟨w, w1, rfl, w2⟩)
        exact absurd (hmin z ⟨z1, z4, z2, (z3.trans w3'.2).trans u4⟩)
          (not_le.mpr (z3.trans w3'.2))
    have hlt : #(univ.filter fun l => X l < X (u, f.1).1) + #(univ.filter fun l => X g.2 < X l)
        < n := by
      rw [← hn]
      apply Nat.add_lt_add_right
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨u, by simpa using u1, by simp⟩
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.trans u1
    obtain ⟨f', g', a1, a2, a3, a4, a5⟩ := ih _ hlt (u, f.1) g rfl hE hg (u1.trans hfg) hm.1
      (hm.2.trans h2)
    exact ⟨f', g', a1, a2, a3.tail hN, a4, a5⟩
  · by_cases hB : (univ.filter fun v => X g.2 < X v ∧ cnt X Y g.2 (sl X Y g.2 v) = k ∧
      sl X Y f.1 g.2 < sl X Y g.2 v ∧ sl X Y g.2 v < sl X Y g.1 g.2).Nonempty
    · obtain ⟨v, hv, hmax⟩ := exists_max_image _ (sl X Y g.2) hB
      simp only [mem_filter, mem_univ, true_and] at hv hmax
      obtain ⟨v1, v2, v3, v4⟩ := hv
      have hm := mid X Y hfg v1 v3
      have hE : (g.2, v) ∈ EE X Y k := by
        rw [mem_EE]
        exact ⟨v1, v2⟩
      have hN : Nx X Y k g (g.2, v) := by
        refine ⟨hg, hE, rfl, v4, ?_, ?_⟩
        · intro w w1 w2 w3
          have w3' : sl X Y g.2 v < sl X Y g.2 w ∧ sl X Y g.2 w < sl X Y g.1 g.2 := w3
          rw [sl_symm X Y g.1] at w3'
          obtain ⟨z, z1, z2, z3, z4⟩ := G_in hG hg'.1 (EE_cnt2 hg) w3'.2
            (Or.inr ⟨w, w1, rfl, w2⟩)
          exact absurd (hmax z ⟨z1, z4, (v3.trans w3'.1).trans z2, by
            rw [sl_symm X Y g.1]; exact z3⟩) (not_le.mpr (w3'.1.trans z2))
        · intro w w1 w2 w3
          have w3' : sl X Y g.2 v < sl X Y g.2 w ∧ sl X Y g.2 w < sl X Y g.1 g.2 := w3
          exact absurd (hmax w ⟨w1, w2, v3.trans w3'.1, w3'.2⟩) (not_le.mpr w3'.1)
      have hlt : #(univ.filter fun l => X l < X f.1) + #(univ.filter fun l => X (g.2, v).2 < X l)
          < n := by
        rw [← hn]
        apply Nat.add_lt_add_left
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨v, by simpa using v1, by simp⟩
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact v1.trans hx
      obtain ⟨f', g', a1, a2, a3, a4, a5⟩ := ih _ hlt f (g.2, v) rfl hf hE (hfg.trans v1)
        (h1.trans hm.1) hm.2
      exact ⟨f', g', a1, a2, a3, Relation.ReflTransGen.head hN a4, a5⟩
    · refine ⟨f, g, hf, hg, .refl, .refl, hfg, h1, h2, ?_, ?_⟩
      · intro u u1 u2 u3
        exact hA ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact ⟨u1, u2, u3⟩⟩
      · intro u u1 u2 u3
        exact hB ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact ⟨u1, u2, u3⟩⟩

lemma chF {X Y : ι → ℝ} {k : ℕ} {e e' : ι × ι} (h : Relation.ReflTransGen (Nx X Y k) e e')
    (he : X e.1 < X e.2) :
    X e'.1 < X e'.2 ∧ sl X Y e'.1 e'.2 ≤ sl X Y e.1 e.2 ∧
    (e = e' ∨ (X e.2 ≤ X e'.1 ∧ ∀ m, sl X Y e.1 e.2 < m →
      Y e'.1 - m * X e'.1 ≤ Y e.2 - m * X e.2)) := by
  induction h with
  | refl => exact ⟨he, le_rfl, Or.inl rfl⟩
  | @tail b c h1 h2 ih =>
    obtain ⟨b1, b2, b3⟩ := ih
    obtain ⟨_, n2, n3, n4, _, _⟩ := h2
    rw [mem_EE] at n2
    refine ⟨n2.1, n4.le.trans b2, Or.inr ?_⟩
    rw [← n3]
    rcases b3 with rfl | ⟨b3, b4⟩
    · exact ⟨le_rfl, fun m _ => le_rfl⟩
    · refine ⟨b3.trans b1.le, fun m hm => le_trans ?_ (b4 m hm)⟩
      have := sl_spec X Y b1.ne
      have p : 0 < X b.2 - X b.1 := sub_pos.mpr b1
      nlinarith [mul_lt_mul_of_pos_right (b2.trans_lt hm) p]

lemma chG {X Y : ι → ℝ} {k : ℕ} {e e' : ι × ι} (h : Relation.ReflTransGen (Nx X Y k) e e')
    (he : X e'.1 < X e'.2) :
    X e.1 < X e.2 ∧ sl X Y e'.1 e'.2 ≤ sl X Y e.1 e.2 ∧
    (e = e' ∨ (X e.2 ≤ X e'.1 ∧ ∀ m, m < sl X Y e'.1 e'.2 →
      Y e.2 - m * X e.2 ≤ Y e'.1 - m * X e'.1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨he, le_rfl, Or.inl rfl⟩
  | @head a c h1 h2 ih =>
    obtain ⟨b1, b2, b3⟩ := ih
    obtain ⟨n1, _, n3, n4, _, _⟩ := h1
    rw [mem_EE] at n1
    refine ⟨n1.1, b2.trans n4.le, Or.inr ?_⟩
    rw [n3]
    rcases b3 with rfl | ⟨b3, b4⟩
    · exact ⟨le_rfl, fun m _ => le_rfl⟩
    · refine ⟨b1.le.trans b3, fun m hm => le_trans ?_ (b4 m hm)⟩
      have := sl_spec X Y b1.ne
      have p : 0 < X c.2 - X c.1 := sub_pos.mpr b1
      nlinarith [mul_lt_mul_of_pos_right (hm.trans_le b2) p]

lemma cmp_eq {X Y : ι → ℝ} {k : ℕ} {e e' : ι × ι} (he : X e.1 < X e.2) (he' : X e'.1 < X e'.2)
    (h : Relation.ReflTransGen (Nx X Y k) e e' ∨ Relation.ReflTransGen (Nx X Y k) e' e)
    {x : ℝ} (h1 : X e.1 < x) (h2 : x < X e.2) (h3 : X e'.1 < x) (h4 : x < X e'.2) : e = e' := by
  rcases h with h | h
  · rcases (chF h he).2.2 with h5 | h5
    · exact h5
    · linarith [h5.1]
  · rcases (chF h he').2.2 with h5 | h5
    · exact h5.symm
    · linarith [h5.1]

lemma cmp_dec {X Y : ι → ℝ} {k : ℕ} {e e' : ι × ι} (he : X e.1 < X e.2) (he' : X e'.1 < X e'.2)
    (h : Relation.ReflTransGen (Nx X Y k) e e' ∨ Relation.ReflTransGen (Nx X Y k) e' e)
    {m : ℝ} (hm : sl X Y e.1 e.2 < m) (hm' : sl X Y e'.1 e'.2 < m)
    {x x' : ℝ} (h1 : X e.1 < x) (h2 : x < X e.2) (h3 : X e'.1 < x') (h4 : x' < X e'.2)
    (hx : x < x') :
    Y e'.1 + sl X Y e'.1 e'.2 * (x' - X e'.1) - m * x' <
      Y e.1 + sl X Y e.1 e.2 * (x - X e.1) - m * x := by
  have key : e = e' ∨ (Y e'.1 - m * X e'.1 ≤ Y e.2 - m * X e.2) := by
    rcases h with h | h
    · rcases (chF h he).2.2 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (h5.2 m hm)
    · rcases (chF h he').2.2 with h5 | h5
      · exact Or.inl h5.symm
      · linarith [h5.1]
  rcases key with rfl | key
  · nlinarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr hx)]
  · have := sl_spec X Y he.ne
    nlinarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr h2),
      mul_lt_mul_of_pos_right hm' (sub_pos.mpr h3)]

lemma cmp_inc {X Y : ι → ℝ} {k : ℕ} {e e' : ι × ι} (he : X e.1 < X e.2) (he' : X e'.1 < X e'.2)
    (h : Relation.ReflTransGen (Nx X Y k) e e' ∨ Relation.ReflTransGen (Nx X Y k) e' e)
    {m : ℝ} (hm : m < sl X Y e.1 e.2) (hm' : m < sl X Y e'.1 e'.2)
    {x x' : ℝ} (h1 : X e.1 < x) (h2 : x < X e.2) (h3 : X e'.1 < x') (h4 : x' < X e'.2)
    (hx : x < x') :
    Y e.1 + sl X Y e.1 e.2 * (x - X e.1) - m * x <
    Y e'.1 + sl X Y e'.1 e'.2 * (x' - X e'.1) - m * x' := by
  have key : e = e' ∨ (Y e.2 - m * X e.2 ≤ Y e'.1 - m * X e'.1) := by
    rcases h with h | h
    · rcases (chG h he').2.2 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (h5.2 m hm')
    · rcases (chG h he).2.2 with h5 | h5
      · exact Or.inl h5.symm
      · linarith [h5.1]
  rcases key with rfl | key
  · nlinarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr hx)]
  · have := sl_spec X Y he.ne
    nlinarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr h2),
      mul_lt_mul_of_pos_right hm' (sub_pos.mpr h3)]

lemma Cr_start {X Y : ι → ℝ} {e f : ι × ι} (h : Cr X Y e f) :
    X e.1 < X f.2 ∧ sl X Y e.1 e.2 < sl X Y e.1 f.2 ∧ sl X Y e.1 f.2 < sl X Y f.1 f.2 := by
  obtain ⟨h0, x, h1, h2, h3, h4, h5⟩ := h
  have h6 : X e.1 < X f.2 := h1.trans h4
  refine ⟨h6, ?_, ?_⟩
  · rw [← above_right X Y _ h6]
    have := sl_spec X Y (h3.trans h4).ne
    nlinarith [mul_lt_mul_of_pos_right h0 (sub_pos.mpr h4)]
  · rw [sl_symm X Y e.1 f.2, ← above_left X Y _ h6]
    have := sl_spec X Y (h3.trans h4).ne
    nlinarith [mul_lt_mul_of_pos_right h0 (sub_pos.mpr h1)]

lemma f_unique {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} {f1 f2 : ι × ι} {q : ι} (h1 : f1 ∈ EE X Y k)
    (h2 : f2 ∈ EE X Y k) (h : f1.1 = f2.1) (s1 : sl X Y f1.1 f1.2 < sl X Y f1.1 q)
    (s2 : sl X Y f2.1 f2.2 < sl X Y f2.1 q)
    (t1 : ∀ u, X u < X f1.1 → cnt X Y f1.1 (sl X Y f1.1 u) = k →
        ¬ (sl X Y f1.1 f1.2 < sl X Y f1.1 u ∧ sl X Y f1.1 u < sl X Y f1.1 q))
    (t2 : ∀ u, X u < X f2.1 → cnt X Y f2.1 (sl X Y f2.1 u) = k →
        ¬ (sl X Y f2.1 f2.2 < sl X Y f2.1 u ∧ sl X Y f2.1 u < sl X Y f2.1 q)) : f1 = f2 := by
  obtain ⟨p, a⟩ := f1
  obtain ⟨p', b⟩ := f2
  simp only at h s1 s2 t1 t2
  subst h
  rw [mem_EE] at h1 h2
  simp only at h1 h2
  rcases lt_trichotomy (sl X Y p a) (sl X Y p b) with h | h | h
  · obtain ⟨z, z1, z2, z3, z4⟩ := G_out hG h1.1 h1.2 h (Or.inr ⟨b, h2.1, rfl, h2.2⟩)
    exact absurd ⟨z2, z3.trans s2⟩ (t1 z z1 z4)
  · rw [gp_inj hG (ne_of_X h1.1) (ne_of_X h2.1) h]
  · obtain ⟨z, z1, z2, z3, z4⟩ := G_out hG h2.1 h2.2 h (Or.inr ⟨a, h1.1, rfl, h1.2⟩)
    exact absurd ⟨z2, z3.trans s1⟩ (t2 z z1 z4)

lemma g_unique {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} {g1 g2 : ι × ι} {p : ι} (h1 : g1 ∈ EE X Y k)
    (h2 : g2 ∈ EE X Y k) (h : g1.2 = g2.2) (s1 : sl X Y p g1.2 < sl X Y g1.1 g1.2)
    (s2 : sl X Y p g2.2 < sl X Y g2.1 g2.2)
    (t1 : ∀ v, X g1.2 < X v → cnt X Y g1.2 (sl X Y g1.2 v) = k →
        ¬ (sl X Y p g1.2 < sl X Y g1.2 v ∧ sl X Y g1.2 v < sl X Y g1.1 g1.2))
    (t2 : ∀ v, X g2.2 < X v → cnt X Y g2.2 (sl X Y g2.2 v) = k →
        ¬ (sl X Y p g2.2 < sl X Y g2.2 v ∧ sl X Y g2.2 v < sl X Y g2.1 g2.2)) : g1 = g2 := by
  have c1 := EE_cnt2 h1
  have c2 := EE_cnt2 h2
  obtain ⟨a, q⟩ := g1
  obtain ⟨b, q'⟩ := g2
  simp only at h s1 s2 t1 t2 c1 c2
  subst h
  rw [mem_EE] at h1 h2
  simp only at h1 h2
  rw [sl_symm X Y a] at s1 t1
  rw [sl_symm X Y b] at s2 t2
  rcases lt_trichotomy (sl X Y q a) (sl X Y q b) with h | h | h
  · obtain ⟨z, z1, z2, z3, z4⟩ := G_in hG h2.1 c2 h (Or.inr ⟨a, h1.1, rfl, c1⟩)
    exact absurd ⟨s1.trans z2, z3⟩ (t2 z z1 z4)
  · rw [gp_inj hG (ne_of_X h1.1).symm (ne_of_X h2.1).symm h]
  · obtain ⟨z, z1, z2, z3, z4⟩ := G_in hG h1.1 c1 h (Or.inr ⟨b, h2.1, rfl, c2⟩)
    exact absurd ⟨s2.trans z2, z3⟩ (t1 z z1 z4)

theorem cross_le {X Y : ι → ℝ} (hG : GP X Y) (k : ℕ) :
    #((EE X Y k ×ˢ EE X Y k).filter fun z => Cr X Y z.1 z.2) ≤
      #((univ : Finset (ι × ι)).filter fun e => X e.1 < X e.2 ∧
        cnt X Y e.1 (sl X Y e.1 e.2) ≤ k) := by
  have hex : ∀ z : (ι × ι) × (ι × ι), ∃ w : (ι × ι) × (ι × ι),
      z ∈ ((EE X Y k ×ˢ EE X Y k).filter fun z => Cr X Y z.1 z.2) →
      w.1 ∈ EE X Y k ∧ w.2 ∈ EE X Y k ∧
      Relation.ReflTransGen (Nx X Y k) w.1 z.1 ∧ Relation.ReflTransGen (Nx X Y k) z.2 w.2 ∧
      X w.1.1 < X w.2.2 ∧ sl X Y w.1.1 w.1.2 < sl X Y w.1.1 w.2.2 ∧
      sl X Y w.1.1 w.2.2 < sl X Y w.2.1 w.2.2 ∧
      (∀ u, X u < X w.1.1 → cnt X Y w.1.1 (sl X Y w.1.1 u) = k →
        ¬ (sl X Y w.1.1 w.1.2 < sl X Y w.1.1 u ∧ sl X Y w.1.1 u < sl X Y w.1.1 w.2.2)) ∧
      (∀ v, X w.2.2 < X v → cnt X Y w.2.2 (sl X Y w.2.2 v) = k →
        ¬ (sl X Y w.1.1 w.2.2 < sl X Y w.2.2 v ∧ sl X Y w.2.2 v < sl X Y w.2.1 w.2.2)) := by
    intro z
    by_cases hz : z ∈ ((EE X Y k ×ˢ EE X Y k).filter fun z => Cr X Y z.1 z.2)
    · have hz' := hz
      simp only [mem_filter, mem_product] at hz'
      obtain ⟨a, b, c⟩ := Cr_start hz'.2
      obtain ⟨f', g', h⟩ := walk hG k _ z.1 z.2 rfl hz'.1.1 hz'.1.2 a b c
      exact ⟨(f', g'), fun _ => h⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose W hW using hex
  apply card_le_card_of_injOn (fun z => ((W z).1.1, (W z).2.2))
  · intro z hz
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hW z hz
    rw [mem_EE] at a1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨a5, ?_⟩
    by_contra hh
    push Not at hh
    obtain ⟨z, z1, z2, z3, z4⟩ := G_out hG a1.1 a1.2 a6 (Or.inl hh)
    exact a8 z z1 z4 ⟨z2, z3⟩
  · intro z hz z' hz' heq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hW z hz
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hW z' hz'
    have e1 : (W z).1.1 = (W z').1.1 := (Prod.ext_iff.mp heq).1
    have e2 : (W z).2.2 = (W z').2.2 := (Prod.ext_iff.mp heq).2
    have F : (W z).1 = (W z').1 := by
      apply f_unique hG (q := (W z).2.2) a1 b1 e1 a6 _ a8
      · rw [e2]; exact b8
      · rw [e2]; exact b6
    have G : (W z).2 = (W z').2 := by
      apply g_unique hG (p := (W z).1.1) a2 b2 e2 a7 _ a9
      · rw [e1]; exact b9
      · rw [e1]; exact b7
    rw [← F] at b3 b6
    rw [← G] at b4 b6 b7
    rw [← F] at b7
    have hz1 := (mem_filter.mp hz).2
    have hz2 := (mem_filter.mp hz').2
    obtain ⟨_, x, x1, x2, x3, x4, x5⟩ := hz1
    obtain ⟨_, x', y1, y2, y3, y4, y5⟩ := hz2
    have c1 : Relation.ReflTransGen (Nx X Y k) z.1 z'.1 ∨
        Relation.ReflTransGen (Nx X Y k) z'.1 z.1 :=
      Relation.ReflTransGen.total_of_right_unique (fun _ _ _ h1 h2 => Nx_right hG h1 h2) a3 b3
    have c2 : Relation.ReflTransGen (Nx X Y k) z.2 z'.2 ∨
        Relation.ReflTransGen (Nx X Y k) z'.2 z.2 := by
      have := Relation.ReflTransGen.total_of_right_unique (r := Function.swap (Nx X Y k))
        (fun _ _ _ h1 h2 => Nx_left hG h1 h2) a4.swap b4.swap
      rcases this with h | h
      · exact Or.inr h.swap
      · exact Or.inl h.swap
    have wf := (mem_EE.mp a1).1
    have wg := (mem_EE.mp a2).1
    have s1 := (chF a3 wf).2.1.trans_lt a6
    have s1' := (chF b3 wf).2.1.trans_lt a6
    have s2 := a7.trans_le (chG a4 wg).2.1
    have s2' := a7.trans_le (chG b4 wg).2.1
    have hxx : x = x' := by
      rcases lt_trichotomy x x' with h | h | h
      · have d1 := cmp_dec (x1.trans x2) (y1.trans y2) c1 s1 s1' x1 x2 y1 y2 h
        have d2 := cmp_inc (x3.trans x4) (y3.trans y4) c2 s2 s2' x3 x4 y3 y4 h
        linarith
      · exact h
      · have d1 := cmp_dec (y1.trans y2) (x1.trans x2) c1.symm s1' s1 y1 y2 x1 x2 h
        have d2 := cmp_inc (y3.trans y4) (x3.trans x4) c2.symm s2' s2 y3 y4 x3 x4 h
        linarith
    subst hxx
    exact Prod.ext (cmp_eq (x1.trans x2) (y1.trans y2) c1 x1 x2 y1 y2)
      (cmp_eq (x3.trans x4) (y3.trans y4) c2 x3 x4 y3 y4)

lemma cross_of {X Y : ι → ℝ} {e f : ι × ι} {x1 x2 : ℝ} (a1 : X e.1 ≤ x1) (a2 : X f.1 ≤ x1)
    (b1 : x2 ≤ X e.2) (b2 : x2 ≤ X f.2) (h12 : x1 < x2)
    (h1 : Y f.1 + sl X Y f.1 f.2 * (x1 - X f.1) < Y e.1 + sl X Y e.1 e.2 * (x1 - X e.1))
    (h2 : Y e.1 + sl X Y e.1 e.2 * (x2 - X e.1) < Y f.1 + sl X Y f.1 f.2 * (x2 - X f.1)) :
    Cr X Y e f := by
  have hpos : 0 < (sl X Y f.1 f.2 - sl X Y e.1 e.2) * (x2 - x1) := by nlinarith
  have hD : 0 < sl X Y f.1 f.2 - sl X Y e.1 e.2 :=
    (mul_pos_iff_of_pos_right (sub_pos.mpr h12)).mp hpos
  set D := sl X Y f.1 f.2 - sl X Y e.1 e.2 with hDdef
  set d := Y e.1 + sl X Y e.1 e.2 * (x1 - X e.1) - (Y f.1 + sl X Y f.1 f.2 * (x1 - X f.1)) with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have q1 : 0 < d / D := div_pos hdpos hD
  have q2 : D * (d / D) = d := by field_simp
  have q3 : d / D < x2 - x1 := by
    rw [div_lt_iff₀ hD]
    rw [hd]
    nlinarith
  refine ⟨by linarith, x1 + d / D, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have : sl X Y f.1 f.2 = D + sl X Y e.1 e.2 := by rw [hDdef]; ring
  have e1 : sl X Y f.1 f.2 * (d / D) = d + sl X Y e.1 e.2 * (d / D) := by
    rw [this, add_mul, q2]
  have e2 : sl X Y e.1 e.2 * (x1 + d / D - X e.1) =
    sl X Y e.1 e.2 * (x1 - X e.1) + sl X Y e.1 e.2 * (d / D) := by ring
  have e3 : sl X Y f.1 f.2 * (x1 + d / D - X f.1) =
    sl X Y f.1 f.2 * (x1 - X f.1) + sl X Y f.1 f.2 * (d / D) := by ring
  rw [e2, e3, e1, hd]
  ring

lemma sl_of_line {X Y : ι → ℝ} {i j : ι} {s : ℝ} (h : X i ≠ X j)
    (h1 : Y j = Y i + s * (X j - X i)) : sl X Y i j = s := by
  have := sl_spec X Y h
  have h2 : X j - X i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h3 : sl X Y i j * (X j - X i) = s * (X j - X i) := by linarith
  exact mul_right_cancel₀ h2 h3

lemma ne_of_X2 {X : ι → ℝ} {i j : ι} (h : X i < X j) : i ≠ j := by
  rintro rfl; exact lt_irrefl _ h

lemma gp_inj2 {X Y : ι → ℝ} (hG : GP X Y) {i j l : ι} (hj : i ≠ j) (hl : i ≠ l)
    (h : sl X Y i j = sl X Y i l) : j = l := by
  by_contra hne
  exact hG.2 i j l hj hl hne h

lemma same_edge {X Y : ι → ℝ} (hG : GP X Y) {e f : ι × ι} (h1 : ¬ Cr X Y e f) (h2 : ¬ Cr X Y f e)
    {x : ℝ} (a1 : X e.1 < x) (a2 : x < X e.2) (b1 : X f.1 < x) (b2 : x < X f.2)
    (h : Y e.1 + sl X Y e.1 e.2 * (x - X e.1) = Y f.1 + sl X Y f.1 f.2 * (x - X f.1)) : e = f := by
  rcases lt_trichotomy (sl X Y e.1 e.2) (sl X Y f.1 f.2) with hs | hs | hs
  · exact absurd ⟨hs, x, a1, a2, b1, b2, h⟩ h1
  · have e1 : e.1 = f.1 := by
      by_contra hne
      have hX : X e.1 ≠ X f.1 := fun h => hne (hG.1 h)
      have : sl X Y e.1 f.1 = sl X Y e.1 e.2 := by
        apply sl_of_line hX
        rw [← hs] at h
        nlinarith
      have := gp_inj2 hG hne (ne_of_X2 (a1.trans a2)) this
      rw [this] at b1
      linarith
    rw [e1] at hs
    exact Prod.ext e1 (gp_inj2 hG (e1 ▸ ne_of_X2 (a1.trans a2)) (ne_of_X2 (b1.trans b2)) hs)
  · exact absurd ⟨hs, x, b1, b2, a1, a2, h.symm⟩ h2

lemma wedge {X Y : ι → ℝ} (hG : GP X Y) {S : Finset ι} {F : Finset (ι × ι)}
    (hF1 : ∀ e ∈ F, X e.1 < X e.2) (hFS : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S)
    (hF : ∀ e ∈ F, ∀ f ∈ F, ¬ Cr X Y e f) {e g f : ι × ι} (he : e ∈ F) (hg : g ∈ F) (hf : f ∈ F)
    (heg : g.1 = e.1)
    (hnext : ∀ f ∈ F, f.1 = e.1 →
      ¬ (sl X Y e.1 e.2 < sl X Y f.1 f.2 ∧ sl X Y f.1 f.2 < sl X Y g.1 g.2))
    {w : ι} (w1 : X e.1 < X w) (w2 : X w ≤ X e.2) (w3 : X w ≤ X g.2)
    (hmin : ∀ w' ∈ S, X e.1 < X w' → X w' ≤ X e.2 → X w' ≤ X g.2 →
      sl X Y e.1 e.2 ≤ sl X Y e.1 w' → sl X Y e.1 w' ≤ sl X Y g.1 g.2 → X w ≤ X w')
    (f1 : X f.1 < X w) (f2 : X w ≤ X f.2)
    (h1 : Y e.1 + sl X Y e.1 e.2 * (X w - X e.1) < Y f.1 + sl X Y f.1 f.2 * (X w - X f.1))
    (h2 : Y f.1 + sl X Y f.1 f.2 * (X w - X f.1) < Y g.1 + sl X Y g.1 g.2 * (X w - X g.1)) :
    False := by
  rcases lt_trichotomy (X f.1) (X e.1) with h | h | h
  · have c1 : Y e.1 ≤ Y f.1 + sl X Y f.1 f.2 * (X e.1 - X f.1) := by
      by_contra hc
      push Not at hc
      exact hF e he f hf (cross_of le_rfl h.le w2 f2 w1 (by linarith) h1)
    have c2 : Y f.1 + sl X Y f.1 f.2 * (X e.1 - X f.1) ≤ Y e.1 := by
      by_contra hc
      push Not at hc
      refine hF f hf g hg (cross_of h.le (heg ▸ le_rfl) f2 w3 w1 ?_ h2)
      rw [heg]; linarith
    have c3 := sl_of_line (X := X) (Y := Y) h.ne (le_antisymm c1 c2)
    have := gp_inj2 hG (ne_of_X2 h) (ne_of_X2 (hF1 f hf)) c3
    rw [← this] at f2
    linarith
  · have h' := hG.1 h
    refine hnext f hf h' ⟨?_, ?_⟩
    · rw [h'] at h1 ⊢
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (sub_pos.mpr w1).le]
    · rw [h'] at h2 ⊢
      rw [heg] at h2 ⊢
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (sub_pos.mpr w1).le]
  · have c1 : Y e.1 + sl X Y e.1 e.2 * (X f.1 - X e.1) ≤ Y f.1 := by
      by_contra hc
      push Not at hc
      exact hF e he f hf (cross_of h.le le_rfl w2 f2 f1 (by linarith) h1)
    have c2 : Y f.1 ≤ Y e.1 + sl X Y g.1 g.2 * (X f.1 - X e.1) := by
      by_contra hc
      push Not at hc
      refine hF f hf g hg (cross_of le_rfl (heg ▸ h.le) f2 w3 f1 ?_ h2)
      rw [heg] at hc ⊢; linarith
    have c3 := sl_spec X Y h.ne
    have hp := sub_pos.mpr h
    have := hmin f.1 (hFS f hf).1 h (f1.le.trans w2) (f1.le.trans w3)
      (by
        have : sl X Y e.1 e.2 * (X f.1 - X e.1) ≤ sl X Y e.1 f.1 * (X f.1 - X e.1) := by linarith
        exact le_of_mul_le_mul_right this hp)
      (by
        have : sl X Y e.1 f.1 * (X f.1 - X e.1) ≤ sl X Y g.1 g.2 * (X f.1 - X e.1) := by linarith
        exact le_of_mul_le_mul_right this hp)
    linarith

theorem plane {X Y : ι → ℝ} (hG : GP X Y) {S : Finset ι} {F : Finset (ι × ι)}
    (hF1 : ∀ e ∈ F, X e.1 < X e.2) (hFS : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S)
    (hF : ∀ e ∈ F, ∀ f ∈ F, ¬ Cr X Y e f) : #F ≤ 3 * #S := by
  have hsplit := card_filter_add_card_filter_not (s := F)
    (fun e => ∀ f ∈ F, f.1 = e.1 → sl X Y f.1 f.2 ≤ sl X Y e.1 e.2)
  have hTop : #(F.filter fun e => ∀ f ∈ F, f.1 = e.1 → sl X Y f.1 f.2 ≤ sl X Y e.1 e.2) ≤ #S := by
    apply card_le_card_of_injOn (fun e => e.1)
    · intro e he
      exact (hFS e (mem_filter.mp he).1).1
    · intro e he f hf h
      have he' := mem_filter.mp he
      have hf' := mem_filter.mp hf
      have h' : e.1 = f.1 := h
      have h3 := le_antisymm (hf'.2 e he'.1 h') (he'.2 f hf'.1 h'.symm)
      have a1 := ne_of_X2 (hF1 e he'.1)
      have a2 := ne_of_X2 (hF1 f hf'.1)
      rw [← h'] at h3 a2
      exact Prod.ext h' (gp_inj2 hG a1 a2 h3)
  have hex : ∀ e : ι × ι, ∃ gw : (ι × ι) × ι,
      e ∈ (F.filter fun e => ¬ ∀ f ∈ F, f.1 = e.1 → sl X Y f.1 f.2 ≤ sl X Y e.1 e.2) →
      gw.1 ∈ F ∧ gw.1.1 = e.1 ∧ sl X Y e.1 e.2 < sl X Y gw.1.1 gw.1.2 ∧
      (∀ f ∈ F, f.1 = e.1 →
        ¬ (sl X Y e.1 e.2 < sl X Y f.1 f.2 ∧ sl X Y f.1 f.2 < sl X Y gw.1.1 gw.1.2)) ∧
      gw.2 ∈ S ∧ X e.1 < X gw.2 ∧ X gw.2 ≤ X e.2 ∧ X gw.2 ≤ X gw.1.2 ∧
      sl X Y e.1 e.2 ≤ sl X Y e.1 gw.2 ∧ sl X Y e.1 gw.2 ≤ sl X Y gw.1.1 gw.1.2 ∧
      (∀ w' ∈ S, X e.1 < X w' → X w' ≤ X e.2 → X w' ≤ X gw.1.2 →
        sl X Y e.1 e.2 ≤ sl X Y e.1 w' → sl X Y e.1 w' ≤ sl X Y gw.1.1 gw.1.2 →
        X gw.2 ≤ X w') := by
    intro e
    by_cases he : e ∈ (F.filter fun e => ¬ ∀ f ∈ F, f.1 = e.1 → sl X Y f.1 f.2 ≤ sl X Y e.1 e.2)
    · obtain ⟨heF, hne⟩ := mem_filter.mp he
      push Not at hne
      obtain ⟨f0, f01, f02, f03⟩ := hne
      obtain ⟨g, hg, hgmin⟩ := exists_min_image
        (F.filter fun f => f.1 = e.1 ∧ sl X Y e.1 e.2 < sl X Y f.1 f.2)
        (fun f => sl X Y f.1 f.2) ⟨f0, mem_filter.mpr ⟨f01, f02, f03⟩⟩
      obtain ⟨g1, g2, g3⟩ := mem_filter.mp hg
      have hW : (S.filter fun w => X e.1 < X w ∧ X w ≤ X e.2 ∧ X w ≤ X g.2 ∧
          sl X Y e.1 e.2 ≤ sl X Y e.1 w ∧ sl X Y e.1 w ≤ sl X Y g.1 g.2).Nonempty := by
        rcases le_total (X e.2) (X g.2) with h | h
        · exact ⟨e.2, mem_filter.mpr ⟨(hFS e heF).2, hF1 e heF, le_rfl, h, le_rfl, g3.le⟩⟩
        · refine ⟨g.2, mem_filter.mpr ⟨(hFS g g1).2, ?_, h, le_rfl, ?_, ?_⟩⟩
          · rw [← g2]; exact hF1 g g1
          · rw [g2] at g3; exact g3.le
          · rw [g2]
      obtain ⟨w, hw, hwmin⟩ := exists_min_image _ X hW
      obtain ⟨w0, w1, w2, w3, w4, w5⟩ := mem_filter.mp hw
      refine ⟨(g, w), fun _ => ⟨g1, g2, g3, ?_, w0, w1, w2, w3, w4, w5, ?_⟩⟩
      · intro f hf hf1 hf2
        exact absurd (hgmin f (mem_filter.mpr ⟨hf, hf1, hf2.1⟩)) (not_le.mpr hf2.2)
      · intro w' a1 a2 a3 a4 a5 a6
        exact hwmin w' (mem_filter.mpr ⟨a1, a2, a3, a4, a5, a6⟩)
    · exact ⟨(e, e.1), fun h => absurd h he⟩
  choose W hW using hex
  have hNT : #(F.filter fun e => ¬ ∀ f ∈ F, f.1 = e.1 → sl X Y f.1 f.2 ≤ sl X Y e.1 e.2) ≤
      #(S ×ˢ (univ : Finset Bool)) := by
    apply card_le_card_of_injOn (fun e => ((W e).2, if (W e).2 = e.2 then true else false))
    · intro e he
      obtain ⟨_, _, _, _, a, _⟩ := hW e he
      exact mem_coe.mpr (mem_product.mpr ⟨a, mem_univ _⟩)
    · intro e he f hf h
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hW e he
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hW f hf
      have heF := (mem_filter.mp he).1
      have hfF := (mem_filter.mp hf).1
      have h1 : (W e).2 = (W f).2 := (Prod.ext_iff.mp h).1
      have h2 : (if (W e).2 = e.2 then true else false) = (if (W f).2 = f.2 then true else false) :=
        (Prod.ext_iff.mp h).2
      have above_g : ∀ e' : ι × ι, (W e').1.1 = e'.1 → X e'.1 < X (W e').2 →
          sl X Y e'.1 (W e').2 ≤ sl X Y (W e').1.1 (W e').1.2 →
          Y (W e').2 ≤ Y (W e').1.1 + sl X Y (W e').1.1 (W e').1.2 * (X (W e').2 - X (W e').1.1) := by
        intro e' c1 c2 c3
        have := sl_spec X Y c2.ne
        rw [this, c1]
        rw [c1] at c3
        nlinarith [mul_le_mul_of_nonneg_right c3 (sub_pos.mpr c2).le]
      by_cases hw : (W e).2 = e.2
      · have hw' : (W f).2 = f.2 := by
          by_contra hc
          simp [hw, hc] at h2
        have hef : e.2 = f.2 := by rw [← hw, ← hw', h1]
        have hXg : ∀ e' ∈ F, (W e').1 ∈ F → (W e').2 = e'.2 → (W e').1.1 = e'.1 →
            sl X Y e'.1 e'.2 < sl X Y (W e').1.1 (W e').1.2 → X (W e').2 ≤ X (W e').1.2 →
            X e'.2 < X (W e').1.2 ∧
            Y e'.2 < Y (W e').1.1 + sl X Y (W e').1.1 (W e').1.2 * (X e'.2 - X (W e').1.1) := by
          intro e' he' c0 c1 c2 c3 c4
          constructor
          · rw [c1] at c4
            refine lt_of_le_of_ne c4 ?_
            intro hc
            have := hG.1 hc
            rw [← this, c2] at c3
            exact lt_irrefl _ c3
          · have := sl_spec X Y (hF1 e' he').ne
            rw [c2] at c3 ⊢
            nlinarith [mul_lt_mul_of_pos_right c3 (sub_pos.mpr (hF1 e' he'))]
        obtain ⟨p1, p2⟩ := hXg e heF a1 hw a2 a3 a8
        obtain ⟨q1, q2⟩ := hXg f hfF b1 hw' b2 b3 b8
        have le1 := sl_spec X Y (hF1 e heF).ne
        have lf1 := sl_spec X Y (hF1 f hfF).ne
        have r1 : X (W e).1.1 < X e.2 := by rw [a2]; exact hF1 e heF
        have r2 : X (W f).1.1 < X f.2 := by rw [b2]; exact hF1 f hfF
        have hgg : (W e).1 = (W f).1 := by
          rcases lt_trichotomy (Y (W e).1.1 + sl X Y (W e).1.1 (W e).1.2 * (X e.2 - X (W e).1.1))
            (Y (W f).1.1 + sl X Y (W f).1.1 (W f).1.2 * (X e.2 - X (W f).1.1)) with h3 | h3 | h3
          · exfalso
            refine wedge hG hF1 hFS hF hfF b1 a1 b2 b4 b6 b7 b8 b11 ?_ ?_ ?_ ?_
            · rw [hw', ← hef]; exact r1
            · rw [hw', ← hef]; exact p1.le
            · rw [hw', ← lf1, ← hef]; exact p2
            · rw [hw', ← hef]; exact h3
          · rw [← hef] at q1 r2
            exact same_edge hG (hF _ a1 _ b1) (hF _ b1 _ a1) r1 p1 r2 q1 h3
          · exfalso
            refine wedge hG hF1 hFS hF heF a1 b1 a2 a4 a6 a7 a8 a11 ?_ ?_ ?_ ?_
            · rw [hw, hef]; exact r2
            · rw [hw, hef]; exact q1.le
            · rw [hw, ← le1, hef]; exact q2
            · rw [hw]; exact h3
        exact Prod.ext (by rw [← a2, ← b2, hgg]) hef
      · have hw' : (W f).2 ≠ f.2 := by
          intro hc
          simp [hw, hc] at h2
        have hlow : ∀ e' ∈ F, (W e').2 ≠ e'.2 → X e'.1 < X (W e').2 → X (W e').2 ≤ X e'.2 →
            sl X Y e'.1 e'.2 ≤ sl X Y e'.1 (W e').2 → X (W e').2 < X e'.2 ∧
            Y e'.1 + sl X Y e'.1 e'.2 * (X (W e').2 - X e'.1) < Y (W e').2 := by
          intro e' he' c1 c2 c3 c4
          have hX : X (W e').2 < X e'.2 := lt_of_le_of_ne c3 (fun h => c1 (hG.1 h))
          refine ⟨hX, ?_⟩
          have h5 : sl X Y e'.1 e'.2 < sl X Y e'.1 (W e').2 := by
            refine lt_of_le_of_ne c4 ?_
            intro hc
            exact c1 (gp_inj2 hG (ne_of_X2 (hF1 e' he')) (ne_of_X2 c2) hc).symm
          have := sl_spec X Y c2.ne
          nlinarith [mul_lt_mul_of_pos_right h5 (sub_pos.mpr c2)]
        obtain ⟨p1, p2⟩ := hlow e heF hw a6 a7 a9
        obtain ⟨q1, q2⟩ := hlow f hfF hw' b6 b7 b9
        have ae := above_g e a2 a6 a10
        have af := above_g f b2 b6 b10
        rcases lt_trichotomy (Y e.1 + sl X Y e.1 e.2 * (X (W e).2 - X e.1))
          (Y f.1 + sl X Y f.1 f.2 * (X (W e).2 - X f.1)) with h3 | h3 | h3
        · exfalso
          refine wedge hG hF1 hFS hF heF a1 hfF a2 a4 a6 a7 a8 a11 ?_ ?_ h3 ?_
          · rw [h1]; exact b6
          · rw [h1]; exact b7
          · refine lt_of_lt_of_le ?_ ae
            rw [h1]; exact q2
        · rw [← h1] at q1 b6
          exact same_edge hG (hF _ heF _ hfF) (hF _ hfF _ heF) a6 p1 b6 q1 h3
        · exfalso
          refine wedge hG hF1 hFS hF hfF b1 heF b2 b4 b6 b7 b8 b11 ?_ ?_ ?_ ?_
          · rw [← h1]; exact a6
          · rw [← h1]; exact a7
          · rw [← h1]; exact h3
          · refine lt_of_lt_of_le ?_ af
            rw [← h1]; exact p2
  rw [card_product] at hNT
  simp only [card_univ, Fintype.card_bool] at hNT
  omega

theorem plane_cr {X Y : ι → ℝ} (hG : GP X Y) {S : Finset ι} {F : Finset (ι × ι)}
    (hF1 : ∀ e ∈ F, X e.1 < X e.2) (hFS : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) :
    #F ≤ 3 * #S + #((F ×ˢ F).filter fun z => Cr X Y z.1 z.2) := by
  have h := plane hG (S := S)
    (F := F \ ((F ×ˢ F).filter fun z => Cr X Y z.1 z.2).image Prod.fst)
    (fun e he => hF1 e (mem_sdiff.mp he).1) (fun e he => hFS e (mem_sdiff.mp he).1)
    (by
      intro e he f hf hc
      obtain ⟨h1, h2⟩ := mem_sdiff.mp he
      apply h2
      exact mem_image.mpr ⟨(e, f), mem_filter.mpr
        ⟨mem_product.mpr ⟨h1, (mem_sdiff.mp hf).1⟩, hc⟩, rfl⟩)
  have h2 := le_card_sdiff (((F ×ˢ F).filter fun z => Cr X Y z.1 z.2).image Prod.fst) F
  have h3 : #(((F ×ˢ F).filter fun z => Cr X Y z.1 z.2).image Prod.fst) ≤ _ := card_image_le
  omega

noncomputable def wt (r : ℝ) (S : Finset ι) : ℝ := (∏ _i ∈ S, r) * ∏ _i ∈ univ \ S, (1 - r)

lemma wt_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (S : Finset ι) : 0 ≤ wt r S := by
  unfold wt
  apply mul_nonneg
  · exact prod_nonneg fun _ _ => h0
  · exact prod_nonneg fun _ _ => by linarith

lemma samp (r : ℝ) (A B : Finset ι) (hAB : Disjoint A B) :
    ∑ S ∈ (univ : Finset ι).powerset, (if A ⊆ S ∧ Disjoint B S then wt r S else 0) =
      r ^ #A * (1 - r) ^ #B := by
  have h := Finset.prod_add (fun i : ι => if i ∈ B then 0 else r)
    (fun i : ι => if i ∈ A then 0 else 1 - r) univ
  have hL : ∏ i : ι, ((if i ∈ B then 0 else r) + (if i ∈ A then 0 else 1 - r)) =
      r ^ #A * (1 - r) ^ #B := by
    have : ∀ i : ι, ((if i ∈ B then 0 else r) + (if i ∈ A then 0 else 1 - r)) =
        (if i ∈ A then r else 1) * (if i ∈ B then 1 - r else 1) := by
      intro i
      by_cases h1 : i ∈ A
      · have h2 : i ∉ B := disjoint_left.mp hAB h1
        simp [h1, h2]
      · by_cases h2 : i ∈ B <;> simp [h1, h2]
    rw [prod_congr rfl (fun i _ => this i), prod_mul_distrib]
    simp [prod_ite_mem]
  rw [← hL, h]
  apply sum_congr rfl
  intro S _
  by_cases hc : A ⊆ S ∧ Disjoint B S
  · rw [if_pos hc]
    unfold wt
    congr 1
    · apply prod_congr rfl
      intro i hi
      rw [if_neg (disjoint_right.mp hc.2 hi)]
    · apply prod_congr rfl
      intro i hi
      rw [if_neg (fun h => (mem_sdiff.mp hi).2 (hc.1 h))]
  · rw [if_neg hc]
    symm
    by_cases h1 : A ⊆ S
    · have h2 : ¬ Disjoint B S := fun h => hc ⟨h1, h⟩
      rw [not_disjoint_iff] at h2
      obtain ⟨i, i1, i2⟩ := h2
      rw [prod_eq_zero i2 (by simp [i1]), zero_mul]
    · rw [not_subset] at h1
      obtain ⟨i, i1, i2⟩ := h1
      rw [prod_eq_zero (s := univ \ S) (i := i) (by simp [i2]) (by simp [i1]), mul_zero]

lemma dc {β : Type*} (r : ℝ) (T : Finset β) (A B : β → Finset ι)
    (hAB : ∀ b ∈ T, Disjoint (A b) (B b)) :
    ∑ S ∈ (univ : Finset ι).powerset, wt r S * (#(T.filter fun b => A b ⊆ S ∧ Disjoint (B b) S) : ℝ)
      = ∑ b ∈ T, r ^ #(A b) * (1 - r) ^ #(B b) := by
  rw [← sum_congr rfl (fun b hb => samp r (A b) (B b) (hAB b hb)), sum_comm]
  apply sum_congr rfl
  intro S _
  rw [card_filter]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp

lemma dcn (r : ℝ) : ∑ S ∈ (univ : Finset ι).powerset, wt r S * (#S : ℝ) =
    (Fintype.card ι : ℝ) * r := by
  have h := dc r (univ : Finset ι) (fun i => {i}) (fun _ => ∅) (by simp)
  simp only [card_singleton, card_empty, pow_one, pow_zero, mul_one, sum_const, card_univ,
    nsmul_eq_mul] at h
  rw [← h]
  apply sum_congr rfl
  intro S _
  congr 2
  simp

lemma Cr_distinct {X Y : ι → ℝ} {e f : ι × ι} (h : Cr X Y e f) :
    #({e.1, e.2, f.1, f.2} : Finset ι) = 4 := by
  obtain ⟨h0, x, h1, h2, h3, h4, h5⟩ := h
  have n1 : e.1 ≠ e.2 := ne_of_X2 (h1.trans h2)
  have n2 : f.1 ≠ f.2 := ne_of_X2 (h3.trans h4)
  have n3 : e.1 ≠ f.2 := ne_of_X2 (h1.trans h4)
  have n4 : e.2 ≠ f.1 := (ne_of_X2 (h3.trans h2)).symm
  have n5 : e.1 ≠ f.1 := by
    intro hc
    rw [hc] at h5 h0
    nlinarith [mul_lt_mul_of_pos_right h0 (sub_pos.mpr h3)]
  have n6 : e.2 ≠ f.2 := by
    intro hc
    have a1 := sl_spec X Y (h1.trans h2).ne
    have a2 := sl_spec X Y (h3.trans h4).ne
    rw [hc] at a1
    rw [hc] at h5 h0
    nlinarith [mul_lt_mul_of_pos_right h0 (sub_pos.mpr h4)]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simpa using n2
  · simp [n4, n6]
  · simp [n1, n3, n5]

theorem crossing_ineq {X Y : ι → ℝ} (hG : GP X Y) {F : Finset (ι × ι)}
    (hF1 : ∀ e ∈ F, X e.1 < X e.2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (#F : ℝ) * r ^ 2 ≤ 3 * ((Fintype.card ι : ℝ) * r) +
      (#((F ×ˢ F).filter fun z => Cr X Y z.1 z.2) : ℝ) * r ^ 4 := by
  have d1 := dc r F (fun e => {e.1, e.2}) (fun _ => ∅) (by simp)
  have d2 := dc r ((F ×ˢ F).filter fun z => Cr X Y z.1 z.2)
    (fun z => {z.1.1, z.1.2, z.2.1, z.2.2}) (fun _ => ∅) (by simp)
  have d3 := dcn (ι := ι) r
  have e1 : ∑ b ∈ F, r ^ #({b.1, b.2} : Finset ι) * (1 - r) ^ #(∅ : Finset ι) =
      (#F : ℝ) * r ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro b hb
    rw [card_pair (ne_of_X2 (hF1 b hb))]; simp
  have e2 : ∑ z ∈ (F ×ˢ F).filter (fun z => Cr X Y z.1 z.2),
      r ^ #({z.1.1, z.1.2, z.2.1, z.2.2} : Finset ι) * (1 - r) ^ #(∅ : Finset ι) =
      (#((F ×ˢ F).filter fun z => Cr X Y z.1 z.2) : ℝ) * r ^ 4 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro b hb
    rw [Cr_distinct (mem_filter.mp hb).2]; simp
  rw [← e1, ← e2, ← d1, ← d2, ← d3, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have hw := wt_nonneg h0 h1 S
  have hp := plane_cr hG (S := S)
    (F := F.filter fun e => ({e.1, e.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S)
    (fun e he => hF1 e (mem_filter.mp he).1)
    (fun e he => by
      have := (mem_filter.mp he).2.1
      exact ⟨this (by simp), this (by simp)⟩)
  have hq : #(((F.filter fun e => ({e.1, e.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S) ×ˢ
      (F.filter fun e => ({e.1, e.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S)).filter
        fun z => Cr X Y z.1 z.2) ≤
      #(((F ×ˢ F).filter fun z => Cr X Y z.1 z.2).filter fun z =>
        ({z.1.1, z.1.2, z.2.1, z.2.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S) := by
    apply card_le_card
    intro z hz
    simp only [mem_filter, mem_product, insert_subset_iff, singleton_subset_iff] at hz ⊢
    tauto
  have hr : (#(F.filter fun e => ({e.1, e.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S) : ℝ) ≤
      3 * (#S : ℝ) + (#(((F ×ˢ F).filter fun z => Cr X Y z.1 z.2).filter fun z =>
        ({z.1.1, z.1.2, z.2.1, z.2.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S) : ℝ) := by
    exact_mod_cast hp.trans (Nat.add_le_add_left hq _)
  calc _ ≤ wt r S * (3 * (#S : ℝ) + (#(((F ×ˢ F).filter fun z => Cr X Y z.1 z.2).filter fun z =>
        ({z.1.1, z.1.2, z.2.1, z.2.2} : Finset ι) ⊆ S ∧ Disjoint (∅ : Finset ι) S) : ℝ)) :=
        mul_le_mul_of_nonneg_left hr hw
    _ = _ := by ring

theorem atmost_ineq {X Y : ι → ℝ} (hG : GP X Y) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2),
      r ^ 2 * (1 - r) ^ cnt X Y e.1 (sl X Y e.1 e.2) ≤ (Fintype.card ι : ℝ) * r := by
  have d1 := dc r ((univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2))
    (fun e => {e.1, e.2})
    (fun e => univ.filter fun l => Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l)
    (by
      intro e he
      have he' := (mem_filter.mp he).2
      have := sl_spec X Y he'.ne
      rw [disjoint_left]
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      simp only [mem_filter, mem_univ, true_and, not_lt]
      rcases hi with rfl | rfl
      · simp
      · exact this.le)
  have e1 : ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2),
      r ^ 2 * (1 - r) ^ cnt X Y e.1 (sl X Y e.1 e.2) =
      ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2),
      r ^ #({e.1, e.2} : Finset ι) * (1 - r) ^
        #(univ.filter fun l => Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l) := by
    apply sum_congr rfl
    intro e he
    rw [card_pair (ne_of_X2 (mem_filter.mp he).2)]
    rfl
  rw [e1, ← d1, ← dcn]
  apply sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg h0 h1 S)
  norm_cast
  apply card_le_card_of_injOn (fun e => e.1)
  · intro e he
    have := (mem_filter.mp he).2.1
    exact this (by simp)
  · intro e he f hf h
    obtain ⟨e1, e2, e3⟩ := mem_filter.mp he
    obtain ⟨f1, f2, f3⟩ := mem_filter.mp hf
    have e1' := (mem_filter.mp e1).2
    have f1' := (mem_filter.mp f1).2
    have h' : e.1 = f.1 := h
    have k1 := disjoint_right.mp e3 (f2 (show f.2 ∈ ({f.1, f.2} : Finset ι) by simp))
    have k2 := disjoint_right.mp f3 (e2 (show e.2 ∈ ({e.1, e.2} : Finset ι) by simp))
    simp only [mem_filter, mem_univ, true_and, not_lt] at k1 k2
    have s1 := sl_spec X Y e1'.ne
    have s2 := sl_spec X Y f1'.ne
    rw [← h'] at k2 s2 f1'
    have p1 := sub_pos.mpr e1'
    have p2 := sub_pos.mpr f1'
    have t1 : sl X Y e.1 f.2 ≤ sl X Y e.1 e.2 := by
      apply le_of_mul_le_mul_right _ p2; linarith
    have t2 : sl X Y e.1 e.2 ≤ sl X Y e.1 f.2 := by
      apply le_of_mul_le_mul_right _ p1; linarith
    exact Prod.ext h' (gp_inj2 hG (ne_of_X2 e1') (ne_of_X2 f1') (le_antisymm t2 t1))

theorem atmost {X Y : ι → ℝ} (hG : GP X Y) (k : ℕ) :
    (#((univ : Finset (ι × ι)).filter fun e => X e.1 < X e.2 ∧
        cnt X Y e.1 (sl X Y e.1 e.2) ≤ k) : ℝ) ≤ 4 * (k + 1) * (Fintype.card ι : ℝ) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  set r : ℝ := 1 / (2 * (k + 1)) with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 2 := by
    rw [hr]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hb : (1 : ℝ) / 2 ≤ (1 - r) ^ k := by
    have h := one_add_mul_le_pow (a := -r) (by linarith) k
    have h2 : (k : ℝ) * r ≤ 1 / 2 := by
      rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [← sub_eq_add_neg] at h
    linarith
  have h := atmost_ineq hG r0.le (by linarith)
  have h2 : ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2 ∧
      cnt X Y e.1 (sl X Y e.1 e.2) ≤ k), r ^ 2 * (1 / 2) ≤
      ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2),
      r ^ 2 * (1 - r) ^ cnt X Y e.1 (sl X Y e.1 e.2) := by
    have hr1 : (0 : ℝ) ≤ 1 - r := by linarith
    have hsubT : (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2 ∧
        cnt X Y e.1 (sl X Y e.1 e.2) ≤ k) ⊆
        (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2) := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
    calc ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2 ∧
          cnt X Y e.1 (sl X Y e.1 e.2) ≤ k), r ^ 2 * (1 / 2)
        ≤ ∑ e ∈ (univ : Finset (ι × ι)).filter (fun e => X e.1 < X e.2 ∧
          cnt X Y e.1 (sl X Y e.1 e.2) ≤ k),
          r ^ 2 * (1 - r) ^ cnt X Y e.1 (sl X Y e.1 e.2) := by
          apply sum_le_sum
          intro e he
          have h7 := (mem_filter.mp he).2.2
          have h8 : (1 - r) ^ k ≤ (1 - r) ^ cnt X Y e.1 (sl X Y e.1 e.2) :=
            pow_le_pow_of_le_one hr1 (by linarith) h7
          exact mul_le_mul_of_nonneg_left (hb.trans h8) (sq_nonneg r)
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg hsubT
          intro e _ _
          exact mul_nonneg (sq_nonneg r) (pow_nonneg hr1 _)
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 := h2.trans h
  clear h h2
  generalize (#((univ : Finset (ι × ι)).filter fun e => X e.1 < X e.2 ∧
        cnt X Y e.1 (sl X Y e.1 e.2) ≤ k) : ℝ) = M at h3 ⊢
  have h4 : r * (2 * (k + 1)) = 1 := by rw [hr]; field_simp
  have h5 : M * r ≤ 2 * (Fintype.card ι : ℝ) := by
    have : (M * r) * r ≤ (2 * (Fintype.card ι : ℝ)) * r := by nlinarith
    exact le_of_mul_le_mul_right this r0
  calc M = (M * r) * (2 * (k + 1)) := by rw [mul_assoc, h4, mul_one]
    _ ≤ (2 * (Fintype.card ι : ℝ)) * (2 * (k + 1)) := by
        apply mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by ring

theorem dey_core {X Y : ι → ℝ} (hG : GP X Y) (k : ℕ) :
    (#(EE X Y k) : ℝ) ≤ 7 * (Fintype.card ι : ℝ) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set c : ℝ := ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) with hc
  have c1 : 1 ≤ c := Real.one_le_rpow hk (by norm_num)
  have c3 : c ^ 3 = (k : ℝ) + 1 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have c0 : 0 < c := by linarith
  have h := crossing_ineq hG (F := EE X Y k) (fun e he => by
    simp only [EE, mem_filter] at he; exact he.2.1) (r := 1 / c) (by positivity)
    (by rw [div_le_one c0]; exact c1)
  have h2 : (#((EE X Y k ×ˢ EE X Y k).filter fun z => Cr X Y z.1 z.2) : ℝ) ≤
      4 * c ^ 3 * (Fintype.card ι : ℝ) := by
    rw [c3]
    refine le_trans ?_ (atmost hG k)
    exact_mod_cast cross_le hG k
  set e : ℝ := (#(EE X Y k) : ℝ)
  set n : ℝ := (Fintype.card ι : ℝ)
  set q : ℝ := (#((EE X Y k ×ˢ EE X Y k).filter fun z => Cr X Y z.1 z.2) : ℝ)
  have h3 : e * (1 / c) ^ 2 ≤ 3 * (n * (1 / c)) + (4 * c ^ 3 * n) * (1 / c) ^ 4 :=
    h.trans (by gcongr)
  have h4 : 3 * (n * (1 / c)) + (4 * c ^ 3 * n) * (1 / c) ^ 4 = (7 * n * c) * (1 / c) ^ 2 := by
    field_simp
    ring
  rw [h4] at h3
  exact le_of_mul_le_mul_right h3 (by positivity)

lemma tang {X Y : ι → ℝ} (hG : GP X Y) {A : Finset ι} {m0 : ℝ}
    (hsep : ∀ a ∈ A, ∀ b, b ∉ A → 0 < (Y a - Y b) - m0 * (X a - X b))
    (hA : A.Nonempty) (hB : ∃ b, b ∉ A) :
    ∃ e ∈ EE X Y (#A - 1), A = insert e.1 (univ.filter fun l =>
        Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l) ∨
      A = insert e.2 (univ.filter fun l =>
        Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l) := by
  have hspec : ∀ a b : ι, a ≠ b → Y b = Y a + sl X Y a b * (X b - X a) :=
    fun a b h => sl_spec X Y (fun h' => h (hG.1 h'))
  have hAB : ∀ a ∈ A, ∀ b, b ∉ A → a ≠ b := by
    rintro a ha b hb rfl; exact hb ha
  have key : ∃ a ∈ A, ∃ b, b ∉ A ∧ ∀ a' ∈ A, ∀ b', b' ∉ A →
      Y b' - sl X Y a b * X b' ≤ Y a' - sl X Y a b * X a' := by
    by_cases hc : ((A ×ˢ (univ \ A)).filter fun z => X z.2 < X z.1).Nonempty
    · obtain ⟨z, hz, hmin⟩ := exists_min_image _ (fun z => sl X Y z.1 z.2) hc
      simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hz hmin
      obtain ⟨⟨z1, z2⟩, z3⟩ := hz
      refine ⟨z.1, z1, z.2, z2, ?_⟩
      have h1 := hsep z.1 z1 z.2 z2
      have h2 := hspec z.1 z.2 (hAB _ z1 _ z2)
      have h3 : m0 < sl X Y z.1 z.2 := by
        by_contra hh
        push Not at hh
        nlinarith [mul_le_mul_of_nonneg_right hh (sub_pos.mpr z3).le]
      intro a' ha' b' hb'
      have h4 := hspec a' b' (hAB _ ha' _ hb')
      have h5 := hsep a' ha' b' hb'
      rcases lt_or_gt_of_ne (fun h => hAB _ ha' _ hb' (hG.1 h) : X a' ≠ X b') with h | h
      · have h6 : sl X Y a' b' < m0 := by
          by_contra hh
          push Not at hh
          nlinarith [mul_le_mul_of_nonneg_right hh (sub_pos.mpr h).le]
        nlinarith [mul_lt_mul_of_pos_right (h6.trans h3) (sub_pos.mpr h)]
      · have h6 := hmin (a', b') ⟨⟨ha', hb'⟩, h⟩
        simp only at h6
        nlinarith [mul_le_mul_of_nonneg_right h6 (sub_pos.mpr h).le]
    · have hlt : ∀ a ∈ A, ∀ b, b ∉ A → X a < X b := by
        intro a ha b hb
        rcases lt_or_gt_of_ne (fun h => hAB _ ha _ hb (hG.1 h) : X a ≠ X b) with h | h
        · exact h
        · exact absurd ⟨(a, b), by simp [ha, hb, h]⟩ hc
      obtain ⟨a0, ha0⟩ := hA
      obtain ⟨b0, hb0⟩ := hB
      obtain ⟨z, hz, hmax⟩ := exists_max_image (A ×ˢ (univ \ A)) (fun z => sl X Y z.1 z.2)
        ⟨(a0, b0), by simp [ha0, hb0]⟩
      simp only [mem_product, mem_sdiff, mem_univ, true_and] at hz hmax
      refine ⟨z.1, hz.1, z.2, hz.2, ?_⟩
      intro a' ha' b' hb'
      have h4 := hspec a' b' (hAB _ ha' _ hb')
      have h6 := hmax (a', b') ⟨ha', hb'⟩
      simp only at h6
      nlinarith [mul_le_mul_of_nonneg_right h6 (sub_pos.mpr (hlt a' ha' b' hb')).le]
  obtain ⟨a, ha, b, hb, hk⟩ := key
  have hab := hAB a ha b hb
  have hs := hspec a b hab
  have hXab : X a ≠ X b := fun h => hab (hG.1 h)
  have hset : (univ.filter fun l => Y a + sl X Y a b * (X l - X a) < Y l) = A.erase a := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro h
      constructor
      · rintro rfl; simp at h
      · by_contra hl
        have := hk a ha l hl
        linarith
    · rintro ⟨h1, h2⟩
      have h3 := hk l h2 b hb
      have h4 : Y a + sl X Y a b * (X l - X a) ≤ Y l := by linarith
      refine lt_of_le_of_ne h4 ?_
      intro h5
      have h6 : sl X Y a l = sl X Y a b :=
        sl_of_line (fun h => h1 (hG.1 h).symm) h5.symm
      have := gp_inj2 hG (Ne.symm h1) hab h6
      subst this
      exact hb h2
  have hset2 : (univ.filter fun l => Y b + sl X Y b a * (X l - X b) < Y l) = A.erase a := by
    rw [← hset]
    ext l
    simp only [mem_filter, mem_univ, true_and]
    rw [sl_symm X Y b a]
    have : Y b + sl X Y a b * (X l - X b) = Y a + sl X Y a b * (X l - X a) := by
      rw [hs]; ring
    rw [this]
  rcases lt_or_gt_of_ne hXab with h | h
  · refine ⟨(a, b), ?_, Or.inl ?_⟩
    · simp only [EE, mem_filter, mem_univ, true_and]
      refine ⟨h, ?_⟩
      unfold cnt
      rw [hset, card_erase_of_mem ha]
    · simp only
      rw [hset, insert_erase ha]
  · refine ⟨(b, a), ?_, Or.inr ?_⟩
    · simp only [EE, mem_filter, mem_univ, true_and]
      refine ⟨h, ?_⟩
      unfold cnt
      rw [hset2, card_erase_of_mem ha]
    · simp only
      rw [hset2, insert_erase ha]

lemma Kpos {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card ι) :
    #((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, 0 < v ∧
      (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) ≤
      2 * #(EE X Y (k - 1)) := by
  have hsub : ((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, 0 < v ∧
      (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) ⊆
      (EE X Y (k - 1)).image (fun e => insert e.1 (univ.filter fun l =>
        Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l)) ∪
      (EE X Y (k - 1)).image (fun e => insert e.2 (univ.filter fun l =>
        Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l)) := by
    intro A hA
    obtain ⟨_, h1, u, v, c, hv, h2, h3⟩ := mem_filter.mp hA
    have hne : A.Nonempty := card_pos.mp (by omega)
    have hB : ∃ b, b ∉ A := by
      by_contra hc
      push Not at hc
      have : A = univ := eq_univ_iff_forall.mpr hc
      rw [this, card_univ] at h1
      omega
    obtain ⟨e, he, h⟩ := tang hG (m0 := -u / v) (A := A) (by
      intro a ha b hb
      have h4 := h2 a ha
      have h5 := h3 b hb
      have h6 : 0 < v * ((Y a - Y b) - -u / v * (X a - X b)) := by
        have : v * ((Y a - Y b) - -u / v * (X a - X b)) = v * (Y a - Y b) + u * (X a - X b) := by
          field_simp
          ring
        rw [this]; linarith
      exact (mul_pos_iff_of_pos_left hv).mp h6) hne hB
    rw [h1] at he
    rw [mem_union, mem_image, mem_image]
    rcases h with h | h
    · exact Or.inl ⟨e, he, h.symm⟩
    · exact Or.inr ⟨e, he, h.symm⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : #((EE X Y (k - 1)).image (fun e => insert e.1 (univ.filter fun l =>
        Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l))) ≤ _ := card_image_le
  have h2 : #((EE X Y (k - 1)).image (fun e => insert e.2 (univ.filter fun l =>
        Y e.1 + sl X Y e.1 e.2 * (X l - X e.1) < Y l))) ≤ _ := card_image_le
  omega

lemma GP_neg {X Y : ι → ℝ} (hG : GP X Y) : GP X (fun i => -Y i) := by
  refine ⟨hG.1, fun i j l h1 h2 h3 h => hG.2 i j l h1 h2 h3 ?_⟩
  have e : ∀ i j, sl X (fun i => -Y i) i j = -sl X Y i j := by
    intro i j
    unfold sl
    ring
  rw [e, e] at h
  exact neg_injective h

theorem Kbound {X Y : ι → ℝ} (hG : GP X Y) {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card ι) :
    (#((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, v ≠ 0 ∧
      (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) : ℝ) ≤
      28 * (Fintype.card ι : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 3) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hk1 (by norm_num)
  by_cases hkn : k < Fintype.card ι
  · have b1 := Kpos hG hk hkn
    have b2 := Kpos (GP_neg hG) hk hkn
    have d1 := dey_core hG (k - 1)
    have d2 := dey_core (GP_neg hG) (k - 1)
    have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      rw [Nat.cast_sub hk]; simp
    rw [hc] at d1 d2
    have hsub : ((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, v ≠ 0 ∧
        (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) ⊆
        ((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, 0 < v ∧
          (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) ∪
        ((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, 0 < v ∧
          (∀ i ∈ A, c < u * X i + v * (fun i => -Y i) i) ∧
          ∀ i, i ∉ A → u * X i + v * (fun i => -Y i) i < c) := by
      intro A hA
      obtain ⟨_, h1, u, v, c, hv, h2, h3⟩ := mem_filter.mp hA
      rw [mem_union, mem_filter, mem_filter]
      rcases lt_or_gt_of_ne hv with h | h
      · refine Or.inr ⟨mem_univ _, h1, u, -v, c, by linarith, ?_, ?_⟩
        · intro i hi
          have := h2 i hi
          simp only
          linarith
        · intro i hi
          have := h3 i hi
          simp only
          linarith
      · exact Or.inl ⟨mem_univ _, h1, u, v, c, h, h2, h3⟩
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add b1 b2))
    have h2 : (#((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, v ≠ 0 ∧
        (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) : ℝ) ≤
        2 * (#(EE X Y (k - 1)) : ℝ) + 2 * (#(EE X (fun i => -Y i) (k - 1)) : ℝ) := by
      exact_mod_cast h1
    linarith
  · have hsub : ((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, v ≠ 0 ∧
        (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) ⊆ {univ} := by
      intro A hA
      obtain ⟨_, h1, _⟩ := mem_filter.mp hA
      rw [mem_singleton, ← card_eq_iff_eq_univ]
      exact le_antisymm (card_le_univ A) (by omega)
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    have h2 : (#((univ : Finset (Finset ι)).filter fun A => #A = k ∧ ∃ u v c : ℝ, v ≠ 0 ∧
        (∀ i ∈ A, c < u * X i + v * Y i) ∧ ∀ i, i ∉ A → u * X i + v * Y i < c) : ℝ) ≤ 1 := by
      exact_mod_cast h1
    have h3 : 1 ≤ (Fintype.card ι : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 3) := one_le_mul_of_one_le_of_one_le hn1 hp
    nlinarith

open Filter Topology in
lemma quad (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), a * ε ^ 2 + b * ε + c ≠ 0 := by
  have hne : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ≠ 0 := eventually_mem_nhdsWithin
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by simpa using h
      filter_upwards [hne] with ε hε
      simp [ha, hε]
    · have h1 : Continuous fun ε : ℝ => a * ε + b := by fun_prop
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), a * ε + b ≠ 0 :=
        h1.continuousAt.eventually_ne (by simpa using hb)
      filter_upwards [hne, h2.filter_mono nhdsWithin_le_nhds] with ε hε h3
      have : a * ε ^ 2 + b * ε + 0 = ε * (a * ε + b) := by ring
      rw [this]
      exact mul_ne_zero hε h3
  · have h1 : Continuous fun ε : ℝ => a * ε ^ 2 + b * ε + c := by fun_prop
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), a * ε ^ 2 + b * ε + c ≠ 0 :=
      h1.continuousAt.eventually_ne (by simpa using hc)
    exact h2.filter_mono nhdsWithin_le_nhds

open Filter Topology in
lemma ev_GP {n : ℕ} (x y : Fin n → ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), GP (fun i => x i + ε * (i : ℝ)) (fun i => y i + ε * (i : ℝ) ^ 2) := by
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i j : Fin n, i ≠ j →
      x i + ε * (i : ℝ) ≠ x j + ε * (j : ℝ) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    by_cases hij : i = j
    · simp [hij]
    · have hv : (i : ℝ) - (j : ℝ) ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hij (Fin.ext (by exact_mod_cast h))
      filter_upwards [quad 0 ((i : ℝ) - j) (x i - x j) (Or.inr (Or.inl hv))] with ε hε _ h
      apply hε
      linarith
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i j l : Fin n, i ≠ j → i ≠ l → j ≠ l →
      ((y j + ε * (j : ℝ) ^ 2) - (y i + ε * (i : ℝ) ^ 2)) *
        ((x l + ε * (l : ℝ)) - (x i + ε * (i : ℝ))) ≠
      ((y l + ε * (l : ℝ) ^ 2) - (y i + ε * (i : ℝ) ^ 2)) *
        ((x j + ε * (j : ℝ)) - (x i + ε * (i : ℝ))) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    rw [eventually_all]; intro l
    by_cases hij : i = j
    · simp [hij]
    by_cases hil : i = l
    · simp [hil]
    by_cases hjl : j = l
    · simp [hjl]
    have v1 : (j : ℝ) - (i : ℝ) ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact hij (Fin.ext (by exact_mod_cast h.symm))
    have v2 : (l : ℝ) - (i : ℝ) ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact hil (Fin.ext (by exact_mod_cast h.symm))
    have v3 : (j : ℝ) - (l : ℝ) ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact hjl (Fin.ext (by exact_mod_cast h))
    filter_upwards [quad (((j : ℝ) - i) * ((l : ℝ) - i) * ((j : ℝ) - l))
      ((y j - y i) * ((l : ℝ) - i) + ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) * (x l - x i)
        - (y l - y i) * ((j : ℝ) - i) - ((l : ℝ) ^ 2 - (i : ℝ) ^ 2) * (x j - x i))
      ((y j - y i) * (x l - x i) - (y l - y i) * (x j - x i))
      (Or.inl (mul_ne_zero (mul_ne_zero v1 v2) v3))] with ε hε _ _ _ h
    apply hε
    linear_combination h
  filter_upwards [h1, h2] with ε e1 e2
  refine ⟨?_, ?_⟩
  · intro i j h
    by_contra hij
    exact e1 i j hij h
  · intro i j l hij hil hjl h
    apply e2 i j l hij hil hjl
    unfold sl at h
    rwa [div_eq_div_iff (sub_ne_zero.mpr (e1 j i (Ne.symm hij)))
      (sub_ne_zero.mpr (e1 l i (Ne.symm hil)))] at h

abbrev Pl := EuclideanSpace ℝ (Fin 2)

lemma innerE (u p : Pl) : inner ℝ u p = u 0 * p 0 + u 1 * p 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

def KS1 (S : Finset Pl) (k : ℕ) (A : Finset Pl) : Prop :=
  A ⊆ S ∧ A.card = k ∧ ∃ (u : Pl) (c : ℝ), u ≠ 0 ∧
    (∀ p ∈ A, c < inner ℝ u p) ∧ (∀ p ∈ S, p ∉ A → inner ℝ u p < c)

lemma KS1_fin (S : Finset Pl) (k : ℕ) : {A : Finset Pl | KS1 S k A}.Finite :=
  (finite_toSet S.powerset).subset fun A hA => by
    have : KS1 S k A := hA
    simpa using this.1

open Filter Topology in
theorem ksets (S : Finset Pl) {k : ℕ} (hk : 1 ≤ k) :
    ({A : Finset Pl | KS1 S k A}.ncard : ℝ) ≤ 28 * (#S : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 3) := by
  by_cases hS : #S = 0
  · have : {A : Finset Pl | KS1 S k A} = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      have := card_le_card h1
      omega
    rw [this]; simp [hS]
  set pt : Fin (#S) → Pl := fun i => (S.equivFin.symm i : Pl) with hpt
  have ptS : ∀ i, pt i ∈ S := fun i => (S.equivFin.symm i).2
  have ptinj : Function.Injective pt := by
    intro i j h
    exact S.equivFin.symm.injective (Subtype.ext h)
  have ptsurj : ∀ p ∈ S, ∃ i, pt i = p := by
    intro p hp
    exact ⟨S.equivFin ⟨p, hp⟩, by simp [hpt]⟩
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ A ∈ S.powerset, KS1 S k A →
      ∃ u v c : ℝ, v ≠ 0 ∧
        (∀ i ∈ univ.filter (fun i => pt i ∈ A),
          c < u * (pt i 0 + ε * (i : ℝ)) + v * (pt i 1 + ε * (i : ℝ) ^ 2)) ∧
        ∀ i, i ∉ univ.filter (fun i => pt i ∈ A) →
          u * (pt i 0 + ε * (i : ℝ)) + v * (pt i 1 + ε * (i : ℝ) ^ 2) < c := by
    rw [eventually_all_finset]
    intro A _
    by_cases hA : KS1 S k A
    · obtain ⟨_, _, u, c, hu, h1, h2⟩ := hA
      have hcont : ∀ i, Continuous fun ε : ℝ =>
          u 0 * (pt i 0 + ε * (i : ℝ)) + (u 1 + ε) * (pt i 1 + ε * (i : ℝ) ^ 2) := by
        intro i; fun_prop
      have hz : ∀ i, u 0 * (pt i 0 + 0 * (i : ℝ)) + (u 1 + 0) * (pt i 1 + 0 * (i : ℝ) ^ 2) =
          inner ℝ u (pt i) := by
        intro i; rw [innerE]; ring
      have e1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, pt i ∈ A →
          c < u 0 * (pt i 0 + ε * (i : ℝ)) + (u 1 + ε) * (pt i 1 + ε * (i : ℝ) ^ 2) := by
        rw [eventually_all]; intro i
        by_cases hi : pt i ∈ A
        · have := ((hcont i).tendsto 0).eventually (lt_mem_nhds (by rw [hz]; exact h1 _ hi))
          filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε _ using hε
        · simp [hi]
      have e2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, pt i ∉ A →
          u 0 * (pt i 0 + ε * (i : ℝ)) + (u 1 + ε) * (pt i 1 + ε * (i : ℝ) ^ 2) < c := by
        rw [eventually_all]; intro i
        by_cases hi : pt i ∈ A
        · simp [hi]
        · have := ((hcont i).tendsto 0).eventually
            (gt_mem_nhds (by rw [hz]; exact h2 _ (ptS i) hi))
          filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε _ using hε
      have e3 := quad 0 1 (u 1) (Or.inr (Or.inl one_ne_zero))
      filter_upwards [e1, e2, e3] with ε q1 q2 q3 _
      refine ⟨u 0, u 1 + ε, c, ?_, ?_, ?_⟩
      · intro h; apply q3; linarith
      · intro i hi
        exact q1 i (mem_filter.mp hi).2
      · intro i hi
        exact q2 i (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    · simp [hA]
  obtain ⟨ε, hGP, hε⟩ := ((ev_GP (fun i => pt i 0) (fun i => pt i 1)).and hev).exists
  have hb := Kbound hGP hk (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hb
  refine le_trans ?_ hb
  have hsub : {A : Finset Pl | KS1 S k A} ⊆
      ↑(((univ : Finset (Finset (Fin (#S)))).filter fun A => #A = k ∧ ∃ u v c : ℝ, v ≠ 0 ∧
      (∀ i ∈ A, c < u * (pt i 0 + ε * (i : ℝ)) + v * (pt i 1 + ε * (i : ℝ) ^ 2)) ∧
      ∀ i, i ∉ A → u * (pt i 0 + ε * (i : ℝ)) + v * (pt i 1 + ε * (i : ℝ) ^ 2) < c).image
        (fun B => B.image pt)) := by
    intro A hA
    have hA' : KS1 S k A := hA
    have him : (univ.filter (fun i => pt i ∈ A)).image pt = A := by
      ext p
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, h1, rfl⟩; exact h1
      · intro hp
        obtain ⟨i, rfl⟩ := ptsurj p (hA'.1 hp)
        exact ⟨i, hp, rfl⟩
    rw [mem_coe, mem_image]
    refine ⟨univ.filter (fun i => pt i ∈ A), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, him⟩
    · rw [← card_image_of_injective _ ptinj, him]; exact hA'.2.1
    · exact hε A (mem_powerset.mpr hA'.1) hA'
  have h1 := Set.ncard_le_ncard hsub (finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  exact_mod_cast h1.trans card_image_le

lemma split {α : Type*} (M : Finset α) (g : α → ℝ) (hg : ∀ a ∈ M, ∀ b ∈ M, g a = g b → a = b) :
    ∀ i ≤ #M, ∃ A ⊆ M, #A = i ∧ ∀ a ∈ A, ∀ b ∈ M, b ∉ A → g a < g b := by
  intro i
  induction i with
  | zero => intro _; exact ⟨∅, by simp, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨A, hA, hc, h⟩ := ih (by omega)
    have hne : (M \ A).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hA]; omega
    obtain ⟨b0, hb0, hmin⟩ := exists_min_image _ g hne
    obtain ⟨b1, b2⟩ := mem_sdiff.mp hb0
    refine ⟨insert b0 A, insert_subset b1 hA, by rw [card_insert_of_notMem b2, hc], ?_⟩
    intro a ha b hb hbA
    rw [mem_insert, not_or] at hbA
    rcases mem_insert.mp ha with rfl | ha
    · refine lt_of_le_of_ne (hmin b (mem_sdiff.mpr ⟨hb, hbA.2⟩)) ?_
      intro hh
      exact hbA.1 (hg _ b1 _ hb hh).symm
    · exact h a ha b hb hbA.2

def HL (S : Finset Pl) (L : Set Pl) : Prop :=
  ∃ (u : Pl) (c : ℝ), u ≠ 0 ∧ L = {x | inner ℝ u x = c} ∧
    2 ≤ (S.filter fun p => inner ℝ u p = c).card ∧
    (S.filter fun p => inner ℝ u p < c).card ≤ (S.filter fun p => c < inner ℝ u p).card + 1 ∧
    (S.filter fun p => c < inner ℝ u p).card ≤ (S.filter fun p => inner ℝ u p < c).card + 1

def Rl (S : Finset Pl) (L : Set Pl) (A : Finset Pl) : Prop :=
  ∃ (u : Pl) (c : ℝ), u ≠ 0 ∧ L = {x | inner ℝ u x = c} ∧
    (∀ p ∈ A, c ≤ inner ℝ u p) ∧ (∀ p ∈ S, p ∉ A → inner ℝ u p ≤ c) ∧
    ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ inner ℝ u a = c ∧ inner ℝ u b = c ∧
      u 1 * a 0 - u 0 * a 1 < u 1 * b 0 - u 0 * b 1

lemma sq_pos_of {u : Pl} (hu : u ≠ 0) : 0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra h
  push Not at h
  apply hu
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

open Filter Topology in
lemma HL_exists {S : Finset Pl} {L : Set Pl} (h : HL S L) :
    ∃ A, KS1 S (#S / 2) A ∧ Rl S L A := by
  have h' : ∃ (u : Pl) (c : ℝ), u ≠ 0 ∧ L = {x | inner ℝ u x = c} ∧
    2 ≤ (S.filter fun p => inner ℝ u p = c).card ∧
    (S.filter fun p => inner ℝ u p < c).card ≤ (S.filter fun p => c < inner ℝ u p).card + 1 ∧
    (S.filter fun p => c < inner ℝ u p).card ≤ (S.filter fun p => inner ℝ u p < c).card := by
    obtain ⟨u, c, h1, h2, h3, h4, h5⟩ := h
    by_cases hc : (S.filter fun p => c < inner ℝ u p).card ≤ (S.filter fun p => inner ℝ u p < c).card
    · exact ⟨u, c, h1, h2, h3, h4, hc⟩
    · refine ⟨-u, -c, neg_ne_zero.mpr h1, ?_, ?_, ?_, ?_⟩
      · rw [h2]; ext x; simp [inner_neg_left]
      · simpa [inner_neg_left] using h3
      · simpa [inner_neg_left] using h5
      · simp only [inner_neg_left, neg_lt_neg_iff]; omega
  obtain ⟨u, c, hu, hL, h3, h4, h5⟩ := h'
  have hu2 := sq_pos_of hu
  set M := S.filter fun p => inner ℝ u p = c with hM
  set U := S.filter fun p => c < inner ℝ u p with hU
  set D := S.filter fun p => inner ℝ u p < c with hD
  have hcard : #U + #M + #D = #S := by
    have e1 : #U = ∑ p ∈ S, if c < inner ℝ u p then 1 else 0 := card_filter _ _
    have e2 : #M = ∑ p ∈ S, if inner ℝ u p = c then 1 else 0 := card_filter _ _
    have e3 : #D = ∑ p ∈ S, if inner ℝ u p < c then 1 else 0 := card_filter _ _
    rw [e1, e2, e3, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
    apply sum_congr rfl
    intro p _
    rcases lt_trichotomy (inner ℝ u p) c with h | h | h
    · simp [h, h.ne, h.le]
    · simp [h]
    · simp [h, h.ne', h.le]
  set g : Pl → ℝ := fun p => u 1 * p 0 - u 0 * p 1 with hg
  have hginj : ∀ a ∈ M, ∀ b ∈ M, g a = g b → a = b := by
    intro a ha b hb hab
    have a1 := (mem_filter.mp ha).2
    have b1 := (mem_filter.mp hb).2
    rw [innerE] at a1 b1
    simp only [hg] at hab
    have k0 : (u 0 ^ 2 + u 1 ^ 2) * (a 0 - b 0) = 0 := by linear_combination u 0 * (a1 - b1) + u 1 * hab
    have k1 : (u 0 ^ 2 + u 1 ^ 2) * (a 1 - b 1) = 0 := by linear_combination u 1 * (a1 - b1) - u 0 * hab
    have k0' := (mul_eq_zero.mp k0).resolve_left hu2.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_left hu2.ne'
    ext i
    fin_cases i
    · show a 0 = b 0
      linarith
    · show a 1 = b 1
      linarith
  obtain ⟨B, hBM, hBc, hB⟩ := split M g hginj (#S / 2 - #U) (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hBne' : (M \ B).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hBM]; omega
  obtain ⟨a, ha, hamax⟩ := exists_max_image B g hBne
  obtain ⟨b, hb, hbmin⟩ := exists_min_image (M \ B) g hBne'
  obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hb
  have hab := hB a ha b hb1 hb2
  have hdisj : Disjoint U B := by
    rw [disjoint_left]
    intro p hp hp'
    have := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp (hBM hp')).2
    linarith
  have hbS := (mem_filter.mp hb1).1
  have hbc := (mem_filter.mp hb1).2
  have hac := (mem_filter.mp (hBM ha)).2
  have hbA : b ∉ U ∪ B := by
    rw [mem_union, not_or]
    refine ⟨fun h => ?_, hb2⟩
    have := (mem_filter.mp h).2
    linarith
  have haA : a ∈ U ∪ B := mem_union_right _ ha
  refine ⟨U ∪ B, ⟨?_, ?_, ?_⟩, u, c, hu, hL, ?_, ?_, a, haA, b, hbS, hbA, hac, hbc, hab⟩
  · exact union_subset (filter_subset _ _) (hBM.trans (filter_subset _ _))
  · rw [card_union_of_disjoint hdisj, hBc]; omega
  · set t := (g a + g b) / 2 with ht
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ p ∈ U, c - ε * t < inner ℝ u p - ε * g p) ∧
        (∀ p ∈ D, inner ℝ u p - ε * g p < c - ε * t) := by
      rw [eventually_and, eventually_all_finset, eventually_all_finset]
      constructor
      · intro p hp
        have hp' := (mem_filter.mp hp).2
        have hc1 : Continuous fun ε : ℝ => (inner ℝ u p - ε * g p) - (c - ε * t) := by fun_prop
        have := (hc1.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simp; exact hp'))
        filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
        linarith
      · intro p hp
        have hp' := (mem_filter.mp hp).2
        have hc1 : Continuous fun ε : ℝ => (c - ε * t) - (inner ℝ u p - ε * g p) := by fun_prop
        have := (hc1.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simp; exact hp'))
        filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
        linarith
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    obtain ⟨ε, ⟨e1, e2⟩, e3⟩ := (hev.and hpos).exists
    set u' : Pl := !₂[u 0 - ε * u 1, u 1 + ε * u 0] with hu'
    have hin : ∀ p : Pl, inner ℝ u' p = inner ℝ u p - ε * g p := by
      intro p
      rw [innerE, innerE]
      simp only [hu', hg]
      simp
      ring
    have H1 : ∀ p ∈ U ∪ B, c - ε * t < inner ℝ u' p := by
      intro p hp
      rw [hin]
      rcases mem_union.mp hp with hp | hp
      · exact e1 p hp
      · have h1 := hamax p hp
        have h2 := (mem_filter.mp (hBM hp)).2
        rw [h2]
        have : g p < t := by rw [ht]; linarith
        have := mul_lt_mul_of_pos_left this e3
        linarith
    have H2 : ∀ p ∈ S, p ∉ U ∪ B → inner ℝ u' p < c - ε * t := by
      intro p hp hpA
      rw [mem_union, not_or] at hpA
      rw [hin]
      rcases lt_trichotomy (inner ℝ u p) c with h | h | h
      · exact e2 p (mem_filter.mpr ⟨hp, h⟩)
      · have h1 := hbmin p (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp, h⟩, hpA.2⟩)
        rw [h]
        have : t < g p := by rw [ht]; linarith
        have := mul_lt_mul_of_pos_left this e3
        linarith
      · exact absurd (mem_filter.mpr ⟨hp, h⟩) hpA.1
    refine ⟨u', c - ε * t, ?_, H1, H2⟩
    intro h0
    have q1 := H1 a haA
    have q2 := H2 b hbS hbA
    rw [h0, inner_zero_left] at q1 q2
    linarith
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).2.le
    · exact (mem_filter.mp (hBM hp)).2.ge
  · intro p hp hpA
    by_contra hh
    push Not at hh
    exact hpA (mem_union_left _ (mem_filter.mpr ⟨hp, hh⟩))

lemma cross_sign {u v a b : Pl} {c d : ℝ} (hu : u ≠ 0) (h1 : inner ℝ u a = c)
    (h2 : inner ℝ u b = c) (h3 : u 1 * a 0 - u 0 * a 1 < u 1 * b 0 - u 0 * b 1)
    (h4 : d ≤ inner ℝ v a) (h5 : inner ℝ v b ≤ d) : v 0 * u 1 - v 1 * u 0 ≤ 0 := by
  rw [innerE] at h1 h2 h4 h5
  have hu2 := sq_pos_of hu
  have hG : 0 < u 1 * (b 0 - a 0) - u 0 * (b 1 - a 1) := by linarith
  have h6 : v 0 * (b 0 - a 0) + v 1 * (b 1 - a 1) ≤ 0 := by linarith
  have h7 : (v 0 * u 1 - v 1 * u 0) * (u 1 * (b 0 - a 0) - u 0 * (b 1 - a 1)) =
      (u 0 ^ 2 + u 1 ^ 2) * (v 0 * (b 0 - a 0) + v 1 * (b 1 - a 1)) := by
    linear_combination (-(v 0 * u 0) - v 1 * u 1) * (h2 - h1)
  by_contra hc
  push Not at hc
  have h8 := mul_pos hc hG
  rw [h7] at h8
  nlinarith

lemma Rl_unique {S : Finset Pl} {L L' : Set Pl} {A : Finset Pl} (h : Rl S L A) (h' : Rl S L' A) :
    L = L' := by
  obtain ⟨u, c, hu, hL, h1, h2, a, ha, b, hb, hbA, h3, h4, h5⟩ := h
  obtain ⟨v, d, hv, hL', k1, k2, a', ha', b', hb', hbA', k3, k4, k5⟩ := h'
  have s1 := cross_sign hu h3 h4 h5 (k1 a ha) (k2 b hb hbA)
  have s2 := cross_sign hv k3 k4 k5 (h1 a' ha') (h2 b' hb' hbA')
  have hcr : v 0 * u 1 = v 1 * u 0 := by linarith
  have hu2 := sq_pos_of hu
  have hv2 := sq_pos_of hv
  set m : ℝ := (u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2) with hm
  have hm1 : m * (u 0 ^ 2 + u 1 ^ 2) = u 0 * v 0 + u 1 * v 1 := by
    rw [hm]; field_simp
  have v0 : v 0 = m * u 0 := by
    have : (v 0 - m * u 0) * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
      linear_combination (-(u 0)) * hm1 + u 1 * hcr
    have := (mul_eq_zero.mp this).resolve_right hu2.ne'
    linarith
  have v1 : v 1 = m * u 1 := by
    have : (v 1 - m * u 1) * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
      linear_combination (-(u 1)) * hm1 - u 0 * hcr
    have := (mul_eq_zero.mp this).resolve_right hu2.ne'
    linarith
  have hm0 : m ≠ 0 := by
    intro h0
    rw [v0, v1, h0] at hv2
    simp at hv2
  have hin : ∀ p : Pl, inner ℝ v p = m * inner ℝ u p := by
    intro p
    rw [innerE, innerE, v0, v1]; ring
  have hd : d = m * c := by
    apply le_antisymm
    · rw [← h3, ← hin]; exact k1 a ha
    · rw [← h4, ← hin]; exact k2 b hb hbA
  rw [hL, hL']
  ext x
  simp only [Set.mem_ofPred_eq, hin, hd]
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ hm0 h

theorem hlines (S : Finset Pl) : {L : Set Pl | HL S L}.Finite ∧
    ({L : Set Pl | HL S L}.ncard : ℝ) ≤ 28 * (#S : ℝ) ^ ((4 : ℝ) / 3) := by
  have hex : ∀ L : Set Pl, ∃ A, HL S L → KS1 S (#S / 2) A ∧ Rl S L A := by
    intro L
    by_cases h : HL S L
    · obtain ⟨A, hA⟩ := HL_exists h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose φ hφ using hex
  have hmaps : Set.MapsTo φ {L : Set Pl | HL S L} {A | KS1 S (#S / 2) A} := fun L hL => (hφ L hL).1
  have hinj : Set.InjOn φ {L : Set Pl | HL S L} := by
    intro L hL L' hL' h
    have h1 := (hφ L hL).2
    have h2 := (hφ L' hL').2
    rw [← h] at h2
    exact Rl_unique h1 h2
  refine ⟨Set.Finite.of_injOn hmaps hinj (KS1_fin S _), ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj (KS1_fin S _)
  by_cases hk : 1 ≤ #S / 2
  · have h1 := ksets S hk
    have hS : (0 : ℝ) < (#S : ℝ) := by
      have : 0 < #S := by omega
      exact_mod_cast this
    have h2 : ((#S / 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (#S : ℝ) ^ ((1 : ℝ) / 3) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
      exact_mod_cast Nat.div_le_self _ _
    have h3 : (#S : ℝ) ^ ((4 : ℝ) / 3) = (#S : ℝ) * (#S : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hS, Real.rpow_one]
    rw [h3]
    calc ({L : Set Pl | HL S L}.ncard : ℝ) ≤ ({A | KS1 S (#S / 2) A}.ncard : ℝ) := by
          exact_mod_cast hle
      _ ≤ _ := h1
      _ ≤ 28 * (#S : ℝ) * (#S : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
      _ = _ := by ring
  · have : {L : Set Pl | HL S L} = ∅ := by
      ext L
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, c, _, _, h3, _⟩
      have := h3.trans (card_filter_le _ _)
      omega
    rw [this]
    simp only [Set.ncard_empty, Nat.cast_zero]
    positivity

end KS

theorem OMA.solution : type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines_c2.main := by
  refine ⟨28, by norm_num, fun S => ⟨fun k hk => ⟨KS.KS1_fin S k, KS.ksets S hk⟩, ?_⟩⟩
  exact KS.hlines S
