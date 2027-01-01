import OMAStatements.S_oeis_a299289_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a299289_c2

noncomputable section

def lo (c : ℤ) : ℤ := min 0 c
def hi (c : ℤ) : ℤ := max 0 c
def ex (l h x : ℤ) : ℤ := max 0 (max (l - x) (x - h))

def pot (v : ℤ × ℤ × ℤ) : ℤ :=
  max v.2.2 (-v.2.2) + ex (lo ((v.2.2 + 1) / 2)) (hi ((v.2.2 + 1) / 2)) v.1
    + ex (lo (v.2.2 / 2)) (hi (v.2.2 / 2)) v.2.1

lemma ex_left (l h x : ℤ) (hl : l ≤ h) (hx : x < l) : ex l h (x + 1) = ex l h x - 1 := by
  unfold ex; omega

lemma ex_right (l h x : ℤ) (hl : l ≤ h) (hx : h < x) : ex l h (x - 1) = ex l h x - 1 := by
  unfold ex; omega

lemma ex_in (l h x : ℤ) (h1 : l ≤ x) (h2 : x ≤ h) : ex l h x = 0 := by
  unfold ex; omega

lemma ex_lip (l h x y : ℤ) (hx : x = y + 1 ∨ y = x + 1) : ex l h y ≤ ex l h x + 1 := by
  unfold ex; omega

lemma ex_grow (c x y : ℤ) (hx : y = x ∨ y = x + 1) :
    ex 0 (c + 1) y ≤ ex 0 c x ∧ ex 0 c x ≤ ex 0 (c + 1) y + 2 := by
  unfold ex; omega

lemma ex_shrink (c x y : ℤ) (hx : y = x ∨ y = x + 1) :
    ex (c + 1) 0 y ≤ ex c 0 x + 2 ∧ ex c 0 x ≤ ex (c + 1) 0 y := by
  unfold ex; omega

lemma lohi (c : ℤ) : lo c ≤ hi c := by unfold lo hi; omega

lemma lo_nonneg (c : ℤ) (h : 0 ≤ c) : lo c = 0 := by unfold lo; omega
lemma lo_nonpos (c : ℤ) (h : c ≤ 0) : lo c = c := by unfold lo; omega
lemma hi_nonneg (c : ℤ) (h : 0 ≤ c) : hi c = c := by unfold hi; omega
lemma hi_nonpos (c : ℤ) (h : c ≤ 0) : hi c = 0 := by unfold hi; omega

lemma pot_nn (x y z : ℤ) (hz : 0 ≤ z) :
    pot (x, y, z) = z + ex 0 ((z + 1) / 2) x + ex 0 (z / 2) y := by
  simp only [pot]
  rw [lo_nonneg _ (by omega), lo_nonneg _ (by omega), hi_nonneg _ (by omega),
    hi_nonneg _ (by omega), max_eq_left (by omega)]

lemma pot_np (x y z : ℤ) (hz : z ≤ 0) :
    pot (x, y, z) = -z + ex ((z + 1) / 2) 0 x + ex (z / 2) 0 y := by
  simp only [pot]
  rw [lo_nonpos _ (by omega), lo_nonpos _ (by omega), hi_nonpos _ (by omega),
    hi_nonpos _ (by omega), max_eq_right (by omega)]

lemma pot_pos (x y z : ℤ) (hz : 0 ≤ z) (h1 : 0 ≤ x) (h2 : x ≤ (z + 1) / 2)
    (h3 : 0 ≤ y) (h4 : y ≤ z / 2) : pot (x, y, z) = z := by
  rw [pot_nn _ _ _ hz, ex_in _ _ _ h1 h2, ex_in _ _ _ h3 h4]; ring

lemma pot_neg (x y z : ℤ) (hz : z ≤ 0) (h1 : x ≤ 0) (h2 : (z + 1) / 2 ≤ x)
    (h3 : y ≤ 0) (h4 : z / 2 ≤ y) : pot (x, y, z) = -z := by
  rw [pot_np _ _ _ hz, ex_in _ _ _ h2 h1, ex_in _ _ _ h4 h3]; ring

lemma pot_vert (x y x' y' z : ℤ) (h : (x' = x ∧ y' = y) ∨
    (Even z ∧ x' = x + 1 ∧ y' = y) ∨ (Odd z ∧ x' = x ∧ y' = y + 1)) :
    pot (x', y', z + 1) ≤ pot (x, y, z) + 1 ∧ pot (x, y, z) ≤ pot (x', y', z + 1) + 1 := by
  rw [Int.even_iff, Int.odd_iff] at h
  rcases le_or_gt 0 z with hz | hz
  · rw [pot_nn _ _ _ hz, pot_nn _ _ _ (by omega)]
    rcases Int.emod_two_eq_zero_or_one z with hp | hp
    · have hy : y' = y := by omega
      have g := ex_grow ((z + 1) / 2) x x' (by omega)
      rw [hy, show (z + 1 + 1) / 2 = (z + 1) / 2 + 1 by omega]
      rw [show z / 2 = (z + 1) / 2 by omega]
      constructor <;> linarith [g.1, g.2]
    · have hx : x' = x := by omega
      have g := ex_grow (z / 2) y y' (by omega)
      rw [hx, show (z + 1 + 1) / 2 = z / 2 + 1 by omega]
      rw [show (z + 1) / 2 = z / 2 + 1 by omega]
      constructor <;> linarith [g.1, g.2]
  · rw [pot_np _ _ _ hz.le, pot_np _ _ _ (by omega)]
    rcases Int.emod_two_eq_zero_or_one z with hp | hp
    · have hy : y' = y := by omega
      have g := ex_shrink ((z + 1) / 2) x x' (by omega)
      rw [hy, show (z + 1 + 1) / 2 = (z + 1) / 2 + 1 by omega]
      rw [show z / 2 = (z + 1) / 2 by omega]
      constructor <;> linarith [g.1, g.2]
    · have hx : x' = x := by omega
      have g := ex_shrink (z / 2) y y' (by omega)
      rw [hx, show (z + 1 + 1) / 2 = z / 2 + 1 by omega]
      rw [show (z + 1) / 2 = z / 2 + 1 by omega]
      constructor <;> linarith [g.1, g.2]

lemma pot_step (u v : ℤ × ℤ × ℤ) (h : tsiGraph.Adj u v) : pot v ≤ pot u + 1 := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨x', y', z'⟩ := v
  simp only [tsiGraph] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    have := ex_lip (lo ((z + 1) / 2)) (hi ((z + 1) / 2)) x x' h3
    simp only [pot]; linarith
  · subst h1 h2
    have := ex_lip (lo (z / 2)) (hi (z / 2)) y y' h3
    simp only [pot]; linarith
  · subst h1
    exact (pot_vert x y x' y' z h2).1
  · subst h1
    exact (pot_vert x' y' x y z' h2).2

lemma pot_desc (v : ℤ × ℤ × ℤ) (k : ℤ) (hk : 0 ≤ k) (h : pot v = k + 1) :
    ∃ u, tsiGraph.Adj u v ∧ pot u = k := by
  obtain ⟨x, y, z⟩ := v
  by_cases h1 : x < lo ((z + 1) / 2)
  · refine ⟨(x + 1, y, z), Or.inl ⟨rfl, rfl, Or.inl rfl⟩, ?_⟩
    simp only [pot] at h ⊢
    rw [ex_left _ _ _ (lohi _) h1]; linarith
  by_cases h2 : hi ((z + 1) / 2) < x
  · refine ⟨(x - 1, y, z), Or.inl ⟨rfl, rfl, Or.inr (by simp)⟩, ?_⟩
    simp only [pot] at h ⊢
    rw [ex_right _ _ _ (lohi _) h2]; linarith
  by_cases h3 : y < lo (z / 2)
  · refine ⟨(x, y + 1, z), Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩), ?_⟩
    simp only [pot] at h ⊢
    rw [ex_left _ _ _ (lohi _) h3]; linarith
  by_cases h4 : hi (z / 2) < y
  · refine ⟨(x, y - 1, z), Or.inr (Or.inl ⟨rfl, rfl, Or.inr (by simp)⟩), ?_⟩
    simp only [pot] at h ⊢
    rw [ex_right _ _ _ (lohi _) h4]; linarith
  rcases le_or_gt z 0 with hz | hz
  · rw [lo_nonpos _ (by omega)] at h1 h3
    rw [hi_nonpos _ (by omega)] at h2 h4
    rw [pot_neg x y z hz (by omega) (by omega) (by omega) (by omega)] at h
    rcases Int.emod_two_eq_zero_or_one z with hp | hp
    · by_cases hx : x < 0
      · exact ⟨(x + 1, y, z + 1), Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl
          ⟨Int.even_iff.2 hp, rfl, rfl⟩)⟩)), by
          rw [pot_neg _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
      · exact ⟨(x, y, z + 1), Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)), by
          rw [pot_neg _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
    · by_cases hx : y < 0
      · exact ⟨(x, y + 1, z + 1), Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr
          ⟨Int.odd_iff.2 hp, rfl, rfl⟩)⟩)), by
          rw [pot_neg _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
      · exact ⟨(x, y, z + 1), Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)), by
          rw [pot_neg _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
  · rw [lo_nonneg _ (by omega)] at h1 h3
    rw [hi_nonneg _ (by omega)] at h2 h4
    rw [pot_pos x y z hz.le (by omega) (by omega) (by omega) (by omega)] at h
    have hzz : z = z - 1 + 1 := by ring
    rcases Int.emod_two_eq_zero_or_one z with hp | hp
    · by_cases hx : 0 < y
      · exact ⟨(x, y - 1, z - 1), Or.inr (Or.inr (Or.inl ⟨hzz, Or.inr (Or.inr
          ⟨Int.odd_iff.2 (by simp only; omega), rfl, by simp⟩)⟩)), by
          rw [pot_pos _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
      · exact ⟨(x, y, z - 1), Or.inr (Or.inr (Or.inl ⟨hzz, Or.inl ⟨rfl, rfl⟩⟩)), by
          rw [pot_pos _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
    · by_cases hx : 0 < x
      · exact ⟨(x - 1, y, z - 1), Or.inr (Or.inr (Or.inl ⟨hzz, Or.inr (Or.inl
          ⟨Int.even_iff.2 (by simp only; omega), by simp, rfl⟩)⟩)), by
          rw [pot_pos _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩
      · exact ⟨(x, y, z - 1), Or.inr (Or.inr (Or.inl ⟨hzz, Or.inl ⟨rfl, rfl⟩⟩)), by
          rw [pot_pos _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega⟩

lemma pot_zero (v : ℤ × ℤ × ℤ) (h : pot v = 0) : v = (0, 0, 0) := by
  obtain ⟨x, y, z⟩ := v
  simp only [pot, ex, lo, hi] at h
  have hz : z = 0 := by omega
  subst hz
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  simp [hx, hy]

lemma pot_nonneg (v : ℤ × ℤ × ℤ) : 0 ≤ pot v := by
  simp only [pot, ex, lo, hi]; omega

lemma walk_up (k : ℕ) : ∀ v, pot v = k → ∃ p : tsiGraph.Walk (0, 0, 0) v, p.length = k := by
  induction k with
  | zero =>
    intro v h
    have := pot_zero v (by simpa using h)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro v h
    obtain ⟨u, hu, hk⟩ := pot_desc v k (by positivity) (by simpa using h)
    obtain ⟨p, hp⟩ := ih u hk
    exact ⟨p.concat hu, by simp [hp]⟩

lemma walk_low (u v : ℤ × ℤ × ℤ) (p : tsiGraph.Walk u v) : pot v ≤ pot u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := pot_step _ _ h
    simp only [SimpleGraph.Walk.length_cons]
    push_cast
    omega

lemma dist_eq (v : ℤ × ℤ × ℤ) : (tsiGraph.dist (0, 0, 0) v : ℤ) = pot v := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (pot_nonneg v)
  obtain ⟨p, hp⟩ := walk_up k v hk
  have h1 := SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
  have h2 := walk_low _ _ q
  have h3 : pot (0, 0, 0) = 0 := pot_pos 0 0 0 le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
  omega

/-- points at excess j from the interval -/
def E (l h : ℤ) (j : ℕ) : Finset ℤ := if j = 0 then Finset.Icc l h else {l - j, h + j}

lemma mem_E (l h : ℤ) (hl : l ≤ h) (j : ℕ) (x : ℤ) : x ∈ E l h j ↔ ex l h x = j := by
  unfold E ex
  split_ifs with hj
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

lemma card_E (l h : ℤ) (hl : l ≤ h) (j : ℕ) :
    ((E l h j).card : ℤ) = if j = 0 then h - l + 1 else 2 := by
  unfold E
  split_ifs with hj
  · rw [Int.card_Icc]; omega
  · rw [Finset.card_pair (by omega)]; rfl

def L (l h l' h' : ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (r + 1)).biUnion fun i => E l h i ×ˢ E l' h' (r - i)

lemma mem_L (l h l' h' : ℤ) (hl : l ≤ h) (hl' : l' ≤ h') (r : ℕ) (p : ℤ × ℤ) :
    p ∈ L l h l' h' r ↔ ex l h p.1 + ex l' h' p.2 = r := by
  simp only [L, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, mem_E _ _ hl,
    mem_E _ _ hl']
  have h1 : 0 ≤ ex l h p.1 := le_max_left _ _
  have h2 : 0 ≤ ex l' h' p.2 := le_max_left _ _
  constructor
  · rintro ⟨i, hi, h3, h4⟩; omega
  · intro h3
    exact ⟨(ex l h p.1).toNat, by omega, by omega, by omega⟩

lemma card_L (l h l' h' : ℤ) (hl : l ≤ h) (hl' : l' ≤ h') (r : ℕ) :
    ((L l h l' h' r).card : ℤ) =
      if r = 0 then (h - l + 1) * (h' - l' + 1) else 2 * (h - l + (h' - l')) + 4 * r := by
  unfold L
  rw [Finset.card_biUnion]
  · push_cast [Finset.card_product, card_E _ _ hl, card_E _ _ hl']
    rcases r with _ | r
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have : ∀ i ∈ Finset.range r, ((if i + 1 = 0 then h - l + 1 else 2) *
          (if r + 1 - (i + 1) = 0 then h' - l' + 1 else 2) : ℤ) = 4 := by
        intro i hi
        have := Finset.mem_range.1 hi
        rw [if_neg (by omega), if_neg (by omega)]; norm_num
      rw [Finset.sum_congr rfl this]
      simp
      ring
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_product, mem_E _ _ hl] at hp hq
    have := hp.1.symm.trans hq.1
    omega

def Lz (z : ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  L (lo ((z + 1) / 2)) (hi ((z + 1) / 2)) (lo (z / 2)) (hi (z / 2)) r

def T (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n).biUnion fun z =>
    (Lz z (n - z.natAbs)).image fun p => (p.1, p.2, z)

lemma mem_T (n : ℕ) (v : ℤ × ℤ × ℤ) : v ∈ T n ↔ pot v = n := by
  obtain ⟨x, y, z⟩ := v
  simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, Lz,
    mem_L _ _ _ _ (lohi _) (lohi _), pot]
  have h1 : 0 ≤ ex (lo ((z + 1) / 2)) (hi ((z + 1) / 2)) x := le_max_left _ _
  have h2 : 0 ≤ ex (lo (z / 2)) (hi (z / 2)) y := le_max_left _ _
  constructor
  · rintro ⟨z', hz, ⟨x', y'⟩, h3, hx, hy, rfl⟩
    dsimp only at h3 hx hy
    subst hx hy
    omega
  · intro h
    exact ⟨z, by omega, (x, y), by dsimp only; omega, rfl, rfl, rfl⟩

lemma shell_eq (n : ℕ) : shell n = (T n).card := by
  unfold shell
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_T, ← dist_eq]
  omega

lemma sum_sym (F : ℤ → ℤ) (n : ℕ) : ∑ z ∈ Finset.Icc (-(n : ℤ)) n, F z =
    F 0 + ∑ m ∈ Finset.range n, (F (m + 1) + F (-(m + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc, Finset.mem_insert]; omega

lemma card_T (n : ℕ) : ((T n).card : ℤ) =
    ∑ z ∈ Finset.Icc (-(n : ℤ)) n, ((Lz z (n - z.natAbs)).card : ℤ) := by
  unfold T
  rw [Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.card_image_of_injective]
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image] at hp hq
    obtain ⟨a, _, rfl⟩ := hp
    obtain ⟨b, _, h⟩ := hq
    simp only [Prod.mk.injEq] at h
    exact hij h.2.2.symm

lemma card_Lz_pos (z : ℤ) (r : ℕ) (hr : r ≠ 0) :
    ((Lz z r).card : ℤ) = 2 * max z (-z) + 4 * r := by
  unfold Lz
  rw [card_L _ _ _ _ (lohi _) (lohi _), if_neg hr]
  unfold lo hi
  omega

lemma sum_lin (c : ℤ) (n : ℕ) : ∑ m ∈ Finset.range n, (c - 4 * ((m : ℤ) + 1)) =
    c * n - 2 * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma shell_succ (n : ℕ) : (shell (n + 1) : ℤ) =
    4 * (n + 1) + (8 * (n + 1) * n - 2 * n * (n + 1)) +
      ((Lz (n + 1) 0).card + (Lz (-(n + 1)) 0).card) := by
  rw [shell_eq, card_T, sum_sym, Finset.sum_range_succ, ← sum_lin, ← add_assoc]
  congr 1
  · congr 1
    · rw [card_Lz_pos _ _ (by simp)]; simp
    · refine Finset.sum_congr rfl fun m hm => ?_
      have := Finset.mem_range.1 hm
      rw [card_Lz_pos _ _ (by omega), card_Lz_pos _ _ (by omega)]
      omega
  · have h1 : n + 1 - ((n : ℤ) + 1).natAbs = 0 := by omega
    have h2 : n + 1 - (-((n : ℤ) + 1)).natAbs = 0 := by omega
    rw [h1, h2]

lemma card_Lz_zero (z : ℤ) : ((Lz z 0).card : ℤ) =
    (max ((z + 1) / 2) (-((z + 1) / 2)) + 1) * (max (z / 2) (-(z / 2)) + 1) := by
  unfold Lz
  rw [card_L _ _ _ _ (lohi _) (lohi _), if_pos rfl]
  unfold lo hi
  congr 1 <;> omega

lemma shell_zero : shell 0 = 1 := by
  have h : (shell 0 : ℤ) = 1 := by
    rw [shell_eq, card_T, sum_sym]
    simp [card_Lz_zero]
  exact_mod_cast h

lemma shell_even (k : ℕ) : (shell (2 * k + 2) : ℤ) = 26 * (k + 1) ^ 2 + 2 := by
  have h := shell_succ (2 * k + 1)
  rw [card_Lz_zero, card_Lz_zero] at h
  push_cast at h
  have e1 : max ((2 * (k : ℤ) + 1 + 1 + 1) / 2) (-((2 * (k : ℤ) + 1 + 1 + 1) / 2)) = k + 1 := by omega
  have e2 : max ((2 * (k : ℤ) + 1 + 1) / 2) (-((2 * (k : ℤ) + 1 + 1) / 2)) = k + 1 := by omega
  have e3 : max ((-(2 * (k : ℤ) + 1 + 1) + 1) / 2) (-((-(2 * (k : ℤ) + 1 + 1) + 1) / 2)) = k + 1 := by omega
  have e4 : max (-(2 * (k : ℤ) + 1 + 1) / 2) (-(-(2 * (k : ℤ) + 1 + 1) / 2)) = k + 1 := by omega
  rw [e1, e2, e3, e4] at h
  rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring, h]
  ring

lemma shell_odd (k : ℕ) : (shell (2 * k + 1) : ℤ) = 26 * k ^ 2 + 26 * k + 8 := by
  have h := shell_succ (2 * k)
  rw [card_Lz_zero, card_Lz_zero] at h
  push_cast at h
  have e1 : max ((2 * (k : ℤ) + 1 + 1) / 2) (-((2 * (k : ℤ) + 1 + 1) / 2)) = k + 1 := by omega
  have e2 : max ((2 * (k : ℤ) + 1) / 2) (-((2 * (k : ℤ) + 1) / 2)) = k := by omega
  have e3 : max ((-(2 * (k : ℤ) + 1) + 1) / 2) (-((-(2 * (k : ℤ) + 1) + 1) / 2)) = k := by omega
  have e4 : max (-(2 * (k : ℤ) + 1) / 2) (-(-(2 * (k : ℤ) + 1) / 2)) = k + 1 := by omega
  rw [e1, e2, e3, e4] at h
  rw [h]
  ring

lemma a_zero : a 0 = 1 := by simp [a, shell_zero]

lemma a_even (n : ℕ) (h0 : 0 < n) (h : Even n) : a n = (13 * (n : ℚ) ^ 2 + 4) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j - 1, by omega⟩
  have : (shell (2 * k + 2) : ℚ) = 26 * (k + 1) ^ 2 + 2 := by exact_mod_cast shell_even k
  rw [a, this]; push_cast; ring

lemma a_odd (n : ℕ) (h : Odd n) : a n = (13 * (n : ℚ) ^ 2 + 3) / 2 := by
  obtain ⟨k, rfl⟩ := h
  have : (shell (2 * k + 1) : ℚ) = 26 * k ^ 2 + 26 * k + 8 := by exact_mod_cast shell_odd k
  rw [a, this]; push_cast; ring

lemma a_rec (n : ℕ) : a (n + 5) = 2 * a (n + 4) - 2 * a (n + 2) + a (n + 1) := by
  rcases Nat.even_or_odd n with h | h
  · rw [a_odd (n + 5) (by grind), a_even (n + 4) (by omega) (by grind),
      a_even (n + 2) (by omega) (by grind), a_odd (n + 1) (by grind)]
    push_cast; ring
  · rw [a_even (n + 5) (by omega) (by grind), a_odd (n + 4) (by grind),
      a_odd (n + 2) (by grind), a_even (n + 1) (by omega) (by grind)]
    push_cast; ring

lemma ogf : PowerSeries.mk a * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X)) =
    1 + 6 * PowerSeries.X + 12 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3
      + (PowerSeries.X : PowerSeries ℚ) ^ 4 := by
  have h1 : a 1 = 8 := by rw [a_odd 1 (by decide)]; norm_num
  have h2 : a 2 = 28 := by rw [a_even 2 (by decide) (by decide)]; norm_num
  have h3 : a 3 = 60 := by rw [a_odd 3 (by decide)]; norm_num
  have h4 : a 4 = 106 := by rw [a_even 4 (by decide) (by decide)]; norm_num
  have e : PowerSeries.mk a * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X)) =
      PowerSeries.mk a - PowerSeries.C 2 * (PowerSeries.mk a * PowerSeries.X ^ 1)
        + PowerSeries.C 2 * (PowerSeries.mk a * PowerSeries.X ^ 3)
        - PowerSeries.mk a * PowerSeries.X ^ 4 := by
    rw [show (PowerSeries.C (2 : ℚ)) = 2 from map_ofNat _ 2]; ring
  rw [e, show (6 : PowerSeries ℚ) = PowerSeries.C 6 from (map_ofNat _ 6).symm,
    show (12 : PowerSeries ℚ) = PowerSeries.C 12 from (map_ofNat _ 12).symm]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases n with _ | _ | _ | _ | _ | n
  · simp [a_zero]
  · simp [a_zero, h1]; norm_num
  · simp [h1, h2]; norm_num
  · simp [a_zero, h1, h2, h3]; norm_num
  · simp [a_zero, h1, h3, h4]; norm_num
  · have := a_rec n
    simp [this]
    rw [show n + 1 + 1 + 1 + 1 = n + 4 from rfl]
    ring

lemma egf : 2 * PowerSeries.mk (fun n => a n / (n.factorial : ℚ)) =
    (4 + 13 * PowerSeries.X + 13 * PowerSeries.X ^ 2) * coshSeries +
    (3 + 13 * PowerSeries.X + 13 * PowerSeries.X ^ 2) * sinhSeries - 2 := by
  have e : (4 + 13 * PowerSeries.X + 13 * PowerSeries.X ^ 2) * coshSeries +
      (3 + 13 * PowerSeries.X + 13 * PowerSeries.X ^ 2) * sinhSeries - 2 =
      PowerSeries.C 4 * coshSeries + PowerSeries.C 3 * sinhSeries
      + PowerSeries.C 13 * ((coshSeries + sinhSeries) * PowerSeries.X ^ 1)
      + PowerSeries.C 13 * ((coshSeries + sinhSeries) * PowerSeries.X ^ 2)
      - PowerSeries.C 2 := by
    rw [show (PowerSeries.C (2 : ℚ)) = 2 from map_ofNat _ 2,
      show (PowerSeries.C (3 : ℚ)) = 3 from map_ofNat _ 3,
      show (PowerSeries.C (4 : ℚ)) = 4 from map_ofNat _ 4,
      show (PowerSeries.C (13 : ℚ)) = 13 from map_ofNat _ 13]
    ring
  rw [e, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat _ 2).symm]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_C, coshSeries, sinhSeries]
  rcases n with _ | _ | n
  · simp [a_zero]; norm_num
  · simp [a_odd 1 (by decide)]; norm_num
  · have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    have s1 : n + 1 + 1 - 1 = n + 1 := by omega
    have s2 : n + 1 + 1 - 2 = n := by omega
    rw [if_pos (by omega : 1 ≤ n + 1 + 1), if_pos (by omega : 2 ≤ n + 1 + 1),
      if_neg (by omega : ¬ (n + 1 + 1 = 0)), s1, s2]
    rcases Nat.even_or_odd n with h | h
    · have h' := Nat.even_iff.1 h
      have p1 : (n + 1) % 2 ≠ 0 := by omega
      have p2 : (n + 1 + 1) % 2 = 0 := by omega
      rw [a_even (n + 1 + 1) (by omega) (by grind)]
      simp only [h', p1, p2, if_true, if_false, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · have h' : n % 2 ≠ 0 := by have := Nat.odd_iff.1 h; omega
      have p1 : (n + 1) % 2 = 0 := by omega
      have p2 : (n + 1 + 1) % 2 ≠ 0 := by omega
      rw [a_odd (n + 1 + 1) (by grind)]
      simp only [h', p1, p2, if_true, if_false, Nat.factorial_succ]
      push_cast
      field_simp
      ring

end

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a299289_c2.main := by
  refine ⟨OMA_Helpers.a_even, OMA_Helpers.a_odd, ?_, OMA_Helpers.ogf, OMA_Helpers.egf⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  exact OMA_Helpers.a_rec m
