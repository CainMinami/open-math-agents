import OMAStatements.S_mo_335417_c2
import Mathlib

open OMA.S_mo_335417_c2

namespace PolygonTest

/-! ### Segments in the real plane -/

lemma mem_seg (a b x : ℝ × ℝ) : x ∈ segment ℝ a b ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x.1 = a.1 + t * (b.1 - a.1) ∧ x.2 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp; ring, by simp; ring⟩
  · rintro ⟨t, h0, h1, h2, h3⟩
    refine ⟨t, ⟨h0, h1⟩, Prod.ext ?_ ?_⟩
    · simp [h2]; ring
    · simp [h3]; ring

/-- Real orientation. -/
def orR (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma between {a b x : ℝ} (h1 : min a b ≤ x) (h2 : x ≤ max a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = a + t * (b - a) := by
  have h : x ∈ segment ℝ a b := by rw [segment_eq_uIcc]; exact ⟨h1, h2⟩
  rw [segment_eq_image] at h
  obtain ⟨t, ⟨h0, h1⟩, h⟩ := h
  exact ⟨t, h0, h1, by rw [← h]; simp; ring⟩

lemma between_bounds {a b t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

lemma common_value {a b c d : ℝ} (h1 : min a b ≤ max c d) (h2 : min c d ≤ max a b) :
    ∃ x, (min a b ≤ x ∧ x ≤ max a b) ∧ (min c d ≤ x ∧ x ≤ max c d) :=
  ⟨max (min a b) (min c d), ⟨le_max_left _ _, max_le min_le_max h2⟩, ⟨le_max_right _ _, max_le h1 min_le_max⟩⟩

/-- Two points on a line that is not vertical agree if their first coordinates agree. -/
lemma same_height {a b y z x : ℝ} {a' b' : ℝ} (hab : a ≠ b) (h1 : (b - a) * (y - a') = (b' - a') * (x - a))
    (h2 : (b - a) * (z - a') = (b' - a') * (x - a)) : y = z := by
  have h3 : (b - a) * (y - z) = 0 := by linear_combination h1 - h2
  have := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hab.symm)
  linarith

/-- The standard segment test, including all degenerate positions. -/
lemma meet_iff (a b c d : ℝ × ℝ) (hab : a ≠ b) :
    (∃ x, x ∈ segment ℝ a b ∧ x ∈ segment ℝ c d) ↔
      orR a b c * orR a b d ≤ 0 ∧ orR c d a * orR c d b ≤ 0 ∧
      min a.1 b.1 ≤ max c.1 d.1 ∧ min c.1 d.1 ≤ max a.1 b.1 ∧
      min a.2 b.2 ≤ max c.2 d.2 ∧ min c.2 d.2 ≤ max a.2 b.2 := by
  constructor
  · rintro ⟨x, hx, hx'⟩
    obtain ⟨t, t0, t1, e1, e2⟩ := (mem_seg _ _ _).1 hx
    obtain ⟨u, u0, u1, e3, e4⟩ := (mem_seg _ _ _).1 hx'
    have aux : ∀ p q s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) * p + s * q = 0 → p * q ≤ 0 := by
      intro p q s s0 s1 h
      by_contra hpq
      push Not at hpq
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rcases s0.eq_or_lt with h0 | h0
        · rw [← h0] at h; linarith
        · nlinarith [mul_pos h0 hq, mul_nonneg (sub_nonneg.2 s1) hp.le]
      · rcases s0.eq_or_lt with h0 | h0
        · rw [← h0] at h; linarith
        · nlinarith [mul_neg_of_pos_of_neg h0 hq, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s1) hp.le]
    have b1 := between_bounds (a := a.1) (b := b.1) t0 t1
    have b2 := between_bounds (a := a.2) (b := b.2) t0 t1
    have b3 := between_bounds (a := c.1) (b := d.1) u0 u1
    have b4 := between_bounds (a := c.2) (b := d.2) u0 u1
    rw [← e1] at b1
    rw [← e2] at b2
    rw [← e3] at b3
    rw [← e4] at b4
    refine ⟨aux _ _ u u0 u1 ?_, aux _ _ t t0 t1 ?_, b1.1.trans b3.2, b3.1.trans b1.2, b2.1.trans b4.2,
      b4.1.trans b2.2⟩
    · unfold orR
      linear_combination (b.1 - a.1) * (e2 - e4) - (b.2 - a.2) * (e1 - e3)
    · unfold orR
      linear_combination (d.1 - c.1) * (e4 - e2) - (d.2 - c.2) * (e3 - e1)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hrel : orR c d a - orR c d b = orR a b d - orR a b c := by unfold orR; ring
    by_cases h0 : orR a b d - orR a b c = 0
    · -- parallel: then `c`, `d` lie on the line `ab`
      have hc : orR a b c = 0 := by
        have : orR a b d = orR a b c := by linarith
        rw [this] at h1
        nlinarith [mul_self_nonneg (orR a b c), mul_self_eq_zero.1 (le_antisymm h1 (mul_self_nonneg _))]
      have hd : orR a b d = 0 := by linarith
      unfold orR at hc hd
      by_cases hx : a.1 = b.1
      · have hy : a.2 ≠ b.2 := fun h => hab (Prod.ext hx h)
        obtain ⟨y, ⟨y1, y2⟩, y3, y4⟩ := common_value h5 h6
        obtain ⟨t, t0, t1, et⟩ := between y1 y2
        obtain ⟨u, u0, u1, eu⟩ := between y3 y4
        refine ⟨(a.1 + t * (b.1 - a.1), y), (mem_seg _ _ _).2 ⟨t, t0, t1, rfl, et⟩,
          (mem_seg _ _ _).2 ⟨u, u0, u1, ?_, eu⟩⟩
        refine same_height (a := a.2) (b := b.2) (a' := a.1) (b' := b.1) (x := y) hy ?_ ?_
        · rw [et]; ring
        · rw [eu]; linear_combination (-(1 - u)) * hc - u * hd
      · obtain ⟨y, ⟨y1, y2⟩, y3, y4⟩ := common_value h3 h4
        obtain ⟨t, t0, t1, et⟩ := between y1 y2
        obtain ⟨u, u0, u1, eu⟩ := between y3 y4
        refine ⟨(y, a.2 + t * (b.2 - a.2)), (mem_seg _ _ _).2 ⟨t, t0, t1, et, rfl⟩,
          (mem_seg _ _ _).2 ⟨u, u0, u1, eu, ?_⟩⟩
        refine same_height (a := a.1) (b := b.1) (a' := a.2) (b' := b.2) (x := y) hx ?_ ?_
        · rw [et]; ring
        · rw [eu]; linear_combination (1 - u) * hc + u * hd
    · -- transversal: the intersection point of the two lines
      set W := orR a b d - orR a b c with hW
      have param : ∀ p q w : ℝ, p * q ≤ 0 → q - p = w → w ≠ 0 → 0 ≤ -p / w ∧ -p / w ≤ 1 := by
        intro p q w hpq hw hw0
        rcases lt_or_gt_of_ne hw0 with h | h
        · rw [div_le_one_of_neg h, le_div_iff_of_neg h]
          constructor <;> nlinarith
        · rw [div_le_one h, le_div_iff₀ h]
          constructor <;> nlinarith
      obtain ⟨u0, u1⟩ := param _ _ W h1 rfl h0
      obtain ⟨t0, t1⟩ := param _ _ (-W) h2 (by linarith) (neg_ne_zero.2 h0)
      refine ⟨(a.1 + -orR c d a / -W * (b.1 - a.1), a.2 + -orR c d a / -W * (b.2 - a.2)),
        (mem_seg _ _ _).2 ⟨_, t0, t1, rfl, rfl⟩, (mem_seg _ _ _).2 ⟨_, u0, u1, ?_, ?_⟩⟩
      · simp only
        field_simp
        rw [hW]; unfold orR; ring
      · simp only
        field_simp
        rw [hW]; unfold orR; ring

/-- Two edges at a common vertex `b` overlap only in `b` unless they point in the same direction. -/
lemma corner_iff (a b c : ℝ × ℝ) (hab : a ≠ b) (hcb : c ≠ b) :
    (∀ x, x ∈ segment ℝ a b → x ∈ segment ℝ b c → x = b) ↔
      ¬ (orR a b c = 0 ∧ 0 < (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) := by
  have pos : ∀ p q : ℝ × ℝ, p ≠ q → 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    intro p q h
    by_contra hn
    push Not at hn
    refine h (Prod.ext ?_ ?_) <;> nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hc := pos c b hcb
  have ha := pos a b hab
  constructor
  · rintro h ⟨h1, h2⟩
    set m := (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2) with hm
    set w := (c.1 - b.1) ^ 2 + (c.2 - b.2) ^ 2 with hw
    have hN : 0 < w + m := by linarith
    unfold orR at h1
    have hs : 0 < w / (w + m) := div_pos hc hN
    have e1 : w / (w + m) * (w + m) = w := div_mul_cancel₀ _ hN.ne'
    have e2 : m / (w + m) = 1 - w / (w + m) := by field_simp; ring
    have k1 : (a.1 - b.1) * w = (c.1 - b.1) * m := by
      rw [hw, hm]; linear_combination (-(c.2 - b.2)) * h1
    have k2 : (a.2 - b.2) * w = (c.2 - b.2) * m := by
      rw [hw, hm]; linear_combination (c.1 - b.1) * h1
    have hx := h (b.1 + w / (w + m) * (a.1 - b.1), b.2 + w / (w + m) * (a.2 - b.2))
      ((mem_seg _ _ _).2 ⟨m / (w + m), by positivity, by rw [e2]; linarith, by simp only; rw [e2]; ring,
        by simp only; rw [e2]; ring⟩)
      ((mem_seg _ _ _).2 ⟨m / (w + m), by positivity, by rw [e2]; linarith, by
        simp only; field_simp; linear_combination k1, by simp only; field_simp; linear_combination k2⟩)
    have hx1 : w / (w + m) * (a.1 - b.1) = 0 := by have := congrArg Prod.fst hx; simp only at this; linarith
    have hx2 : w / (w + m) * (a.2 - b.2) = 0 := by have := congrArg Prod.snd hx; simp only at this; linarith
    have z1 := (mul_eq_zero.1 hx1).resolve_left hs.ne'
    have z2 := (mul_eq_zero.1 hx2).resolve_left hs.ne'
    rw [z1, z2] at ha
    norm_num at ha
  · intro h x hx hx'
    obtain ⟨t, t0, t1, e1, e2⟩ := (mem_seg _ _ _).1 hx
    obtain ⟨u, u0, u1, e3, e4⟩ := (mem_seg _ _ _).1 hx'
    rcases u0.eq_or_lt with hu | hu
    · rw [← hu] at e3 e4
      exact Prod.ext (by linarith) (by linarith)
    · exfalso
      have f1 : (1 - t) * (a.1 - b.1) = u * (c.1 - b.1) := by linear_combination e3 - e1
      have f2 : (1 - t) * (a.2 - b.2) = u * (c.2 - b.2) := by linear_combination e4 - e2
      have hdot : (1 - t) * ((a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) =
          u * ((c.1 - b.1) ^ 2 + (c.2 - b.2) ^ 2) := by
        linear_combination (c.1 - b.1) * f1 + (c.2 - b.2) * f2
      have hp : 0 < (1 - t) * ((a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) := by
        rw [hdot]; exact mul_pos hu hc
      have ht : 0 ≤ 1 - t := by linarith
      have hm := (pos_iff_pos_of_mul_pos hp)
      have ht' : 0 < 1 - t := by
        rcases ht.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hp; exact absurd hp (lt_irrefl _)
        · exact h0
      refine h ⟨?_, hm.1 ht'⟩
      have hcr : (1 - t) * orR a b c = 0 := by
        unfold orR
        linear_combination (c.2 - b.2) * (-f1) + (c.1 - b.1) * f2
      exact (mul_eq_zero.1 hcr).resolve_left ht'.ne'

/-! ### Grid points -/

lemma toPlane_injective : Function.Injective toPlane := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [toPlane] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma orR_cast (a b c : ℤ × ℤ) : orR (toPlane a) (toPlane b) (toPlane c) = (orient a b c : ℝ) := by
  simp only [orR, orient, toPlane]; push_cast; ring

lemma meet_cast (a b c d : ℤ × ℤ) (hab : a ≠ b) :
    (∃ x, x ∈ segment ℝ (toPlane a) (toPlane b) ∧ x ∈ segment ℝ (toPlane c) (toPlane d)) ↔ Meet a b c d := by
  rw [meet_iff _ _ _ _ (fun h => hab (toPlane_injective h))]
  simp only [orR_cast, Meet]
  simp only [toPlane]
  norm_cast

lemma corner_cast (a b c : ℤ × ℤ) (hab : a ≠ b) (hcb : c ≠ b) :
    (∀ x, x ∈ segment ℝ (toPlane a) (toPlane b) → x ∈ segment ℝ (toPlane b) (toPlane c) → x = toPlane b) ↔
      ¬ FoldsBack a b c := by
  rw [corner_iff _ _ _ (fun h => hab (toPlane_injective h)) (fun h => hcb (toPlane_injective h))]
  simp only [orR_cast, FoldsBack]
  simp only [toPlane]
  norm_cast

/-! ### Cyclic order -/

lemma next_val {n : ℕ} (i : Fin n) : (next i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rcases n with _ | n
  · exact i.elim0
  · unfold next
    split_ifs with h
    · have : i = Fin.last n := Fin.ext (by simp; omega)
      rw [this, finRotate_last]; rfl
    · rw [finRotate_of_lt (show i.val < n by omega)]

lemma next_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  rw [next_val] at h1
  have := i.2
  split_ifs at h1 <;> omega

lemma next_next_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : next (next i) ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  rw [next_val, next_val] at h1
  have := i.2
  split_ifs at h1 <;> omega

/-- What simplicity says about one pair of edges. -/
def Good {n : ℕ} (p : Fin n → ℤ × ℤ) (i j : Fin n) : Prop :=
  ∀ x ∈ edge p i, x ∈ edge p j → (j = next i ∧ x = toPlane (p j)) ∨ (i = next j ∧ x = toPlane (p i))

lemma good_symm {n : ℕ} {p : Fin n → ℤ × ℤ} {i j : Fin n} (h : Good p i j) : Good p j i :=
  fun x h1 h2 => (h x h2 h1).symm

lemma good_next {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℤ × ℤ} (hp : Function.Injective p) (i : Fin n) :
    Good p i (next i) ↔ ¬ FoldsBack (p i) (p (next i)) (p (next (next i))) := by
  rw [← corner_cast _ _ _ (fun h => next_ne hn i (hp h).symm) (fun h => next_ne hn _ (hp h))]
  constructor
  · intro h x h1 h2
    rcases h x h1 h2 with h3 | h3
    · exact h3.2
    · exact absurd h3.1.symm (next_next_ne hn i)
  · intro h x h1 h2
    exact Or.inl ⟨rfl, h x h1 h2⟩

lemma good_far {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℤ × ℤ} (hp : Function.Injective p) (i j : Fin n)
    (h1 : j ≠ next i) (h2 : i ≠ next j) :
    Good p i j ↔ ¬ Meet (p i) (p (next i)) (p j) (p (next j)) := by
  rw [← meet_cast _ _ _ _ (fun h => next_ne hn i (hp h).symm)]
  constructor
  · rintro h ⟨x, h3, h4⟩
    rcases h x h3 h4 with h5 | h5
    · exact h1 h5.1
    · exact h2 h5.1
  · intro h x h3 h4
    exact absurd ⟨x, h3, h4⟩ h

lemma simple_iff {n : ℕ} (p : Fin n → ℤ × ℤ) (hn : 3 ≤ n) (hp : Function.Injective p) :
    IsSimple p ↔ Passes p := by
  have key : ∀ i j : Fin n, Good p i j ↔
      if j = next i then ¬ FoldsBack (p i) (p j) (p (next j))
      else if i = next j then ¬ FoldsBack (p j) (p i) (p (next i))
      else ¬ Meet (p i) (p (next i)) (p j) (p (next j)) := by
    intro i j
    split_ifs with h1 h2
    · subst h1; exact good_next hn hp i
    · subst h2; exact ⟨fun h => (good_next hn hp j).1 (good_symm h), fun h => good_symm ((good_next hn hp j).2 h)⟩
    · exact good_far hn hp i j h1 h2
  constructor
  · intro h i j hij
    exact (key i j).1 (h i j hij.ne)
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (key i j).2 (h i j h1)
    · exact good_symm ((key j i).2 (h j i h1))

lemma search_iff (S : Finset (ℤ × ℤ)) (A : ℚ) : HasPolygonalization S A ↔ search S A = true := by
  rw [search, decide_eq_true_iff]
  constructor
  · rintro ⟨n, p, hn, hp, hS, hs, hA⟩
    have hcard : S.card = n := by
      have h1 : S = Finset.univ.map ⟨p, hp⟩ := by
        apply Finset.coe_injective
        rw [← hS]; simp
      rw [h1, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    subst hcard
    have hmem : ∀ i, p i ∈ S := fun i => by
      have : p i ∈ (S : Set (ℤ × ℤ)) := hS ▸ Set.mem_range_self i
      exact this
    refine ⟨hn, fun i => ⟨p i, hmem i⟩, fun i j h => hp (congrArg Subtype.val h), (simple_iff p hn hp).1 hs, ?_⟩
    change 2 * A = |(shoelace p : ℚ)|
    rw [hA]; ring
  · rintro ⟨hn, p, hp, hs, hA⟩
    have hp' : Function.Injective fun i => (p i).1 := fun i j h => hp (Subtype.ext h)
    refine ⟨S.card, fun i => (p i).1, hn, hp', ?_, (simple_iff _ hn hp').2 hs, by rw [← hA]; ring⟩
    have hbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).2 ⟨hp, by simp⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (p i).2
    · intro hx
      obtain ⟨i, hi⟩ := hbij.2 ⟨x, hx⟩
      exact ⟨i, by simp only [hi]⟩

end PolygonTest

open PolygonTest in
theorem OMA.solution : type_of% @OMA.S_mo_335417_c2.main :=
  ⟨fun _ p hn hp => simple_iff p hn hp, search_iff⟩
