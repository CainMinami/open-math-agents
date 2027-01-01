import OMAStatements.S_oeis_a302179
-- oeis-a302179: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a302179
open Finset
open _root_.Nat renaming choose_eq_zero_of_lt → cZ, centralBinom_eq_two_mul_choose → cb2, choose_succ_right_eq → cS, choose_mul_succ_eq → cM, cast_zero → cz, eq_or_lt_of_le → eqL, lt_or_ge → lG, succ_mul_centralBinom_succ → cbS, choose_zero_right → cZR
open Finset renaming sum_add_distrib → sA, sum_range_succ → sR, range_subset_range → rsR, mem_range → inR, sum_congr → sC, mul_sum → mS, sum_subset → sB, sum_range_sub → sRS

/-! ### Free walks and the reflection principle -/

/-- The ±1 sequences of length k with sum -u. -/
def bn : ℕ → ℤ → ℤ
  | 0, u => if u = 0 then 1 else 0
  | k + 1, u => bn k (u + 1) + bn k (u - 1)

lemma bN : ∀ (k : ℕ) (u : ℤ), bn k (-u) = bn k u
  | 0, u => by simp [bn]
  | k + 1, u => by
    rw [bn, bn, show -u + 1 = -(u - 1) by ring, show -u - 1 = -(u + 1) by ring, bN k, bN k,
      add_comm]

lemma bH : ∀ (k q : ℕ), bn k (k + 2 * q + 2) = 0
  | 0, q => by
    rw [bn, if_neg (by omega)]
  | k + 1, q => by
    rw [bn, show ((k + 1 : ℕ) : ℤ) + 2 * q + 2 + 1 = k + 2 * ((q + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) + 2 * q + 2 - 1 = k + 2 * (q : ℤ) + 2 by push_cast; ring, bH k, bH k,
      add_zero]

lemma bC : ∀ (k p : ℕ), bn k (k - 2 * p) = k.choose p
  | 0, p => by
    rcases p with _ | p
    · simp [bn]
    · rw [bn, if_neg (by omega), Nat.choose_zero_succ, cz]
  | k + 1, p => by
    rw [bn]
    rcases p with _ | p
    · rw [show ((k + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) + 1 = k + 2 * ((0 : ℕ) : ℤ) + 2 by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1 = k - 2 * ((0 : ℕ) : ℤ) by push_cast; ring,
        bH k, bC k]
      simp
    · rw [show ((k + 1 : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) + 1 = k - 2 * (p : ℤ) by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) - 1 = k - 2 * ((p + 1 : ℕ) : ℤ) by push_cast; ring,
        bC k, bC k, Nat.choose_succ_succ', Nat.cast_add]

lemma bO : ∀ (k : ℕ) (j : ℤ), bn k (k - 2 * j - 1) = 0
  | 0, j => by
    rw [bn, if_neg (by omega)]
  | k + 1, j => by
    rw [bn, show ((k + 1 : ℕ) : ℤ) - 2 * j - 1 + 1 = k - 2 * (j - 1) - 1 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 2 * j - 1 - 1 = k - 2 * j - 1 by push_cast; ring, bO k, bO k,
      add_zero]

/-- Free walks with the four steps ±x, ±y from (h, y) to the origin in k steps: in the coordinates
x + y and x - y they are two independent ±1 walks. -/
def P (k : ℕ) (h y : ℤ) : ℤ := bn k (h + y) * bn k (h - y)

lemma pS (k : ℕ) (h y : ℤ) :
    P (k + 1) h y = P k (h + 1) y + P k (h - 1) y + P k h (y + 1) + P k h (y - 1) := by
  simp only [P, bn]
  rw [show h + 1 + y = h + y + 1 by ring, show h + 1 - y = h - y + 1 by ring,
    show h - 1 + y = h + y - 1 by ring, show h - 1 - y = h - y - 1 by ring,
    show h + (y + 1) = h + y + 1 by ring, show h - (y + 1) = h - y - 1 by ring,
    show h + (y - 1) = h + y - 1 by ring, show h - (y - 1) = h - y + 1 by ring]
  ring

/-- The walks from (h, y) that keep x ≥ 0, by reflection in x = -1. -/
def AB (k : ℕ) (h y : ℤ) : ℤ := P k h y - P k (h + 2) y

lemma aS (k : ℕ) (h y : ℤ) :
    AB (k + 1) h y = AB k (h + 1) y + AB k (h - 1) y + AB k h (y + 1) + AB k h (y - 1) := by
  simp only [AB, pS]
  rw [show h + 2 + 1 = h + 1 + 2 by ring, show h + 2 - 1 = h + 1 by ring, show h - 1 + 2 = h + 1 by ring]
  ring

lemma aN (k : ℕ) (y : ℤ) : AB k (-1) y = 0 := by
  simp only [AB, P]
  rw [show (-1 : ℤ) + y = -(1 - y) by ring, show (-1 : ℤ) - y = -(1 + y) by ring, bN, bN,
    show (-1 : ℤ) + 2 = 1 by norm_num]
  ring

/-! ### Back to the origin: only even lengths of the x, y part -/

/-- The 2D walks of type ab of length 2i: C(2i, i)^2 - C(2i, i+1)^2 = Cat(i) C(2i+1, i). -/
def w (i : ℕ) : ℤ := ((2 * i).choose i : ℤ) ^ 2 - ((2 * i).choose (i + 1) : ℤ) ^ 2

lemma sE (g : ℕ → ℤ) (hg : ∀ i, g (2 * i + 1) = 0) :
    ∀ N : ℕ, ∑ k ∈ range (2 * N), g k = ∑ i ∈ range N, g (2 * i)
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sR, sR, sE g hg N,
      hg, add_zero, sR]

/-! ### The quadrant: reflection in x = -1 and in y = -1 -/

lemma abN (k : ℕ) (h y : ℤ) : AB k h (-y) = AB k h y := by
  simp only [AB, P]
  rw [show h + -y = h - y by ring, show h - -y = h + y by ring, show h + 2 + -y = h + 2 - y by ring,
    show h + 2 - -y = h + 2 + y by ring]
  ring

/-- The walks from (h, y) that keep x ≥ 0 and y ≥ 0: the half-plane count reflected in y = -1. -/
def QQ (k : ℕ) (h y : ℤ) : ℤ := AB k h y - AB k h (y + 2)

lemma qS (k : ℕ) (h y : ℤ) :
    QQ (k + 1) h y = QQ k (h + 1) y + QQ k (h - 1) y + QQ k h (y + 1) + QQ k h (y - 1) := by
  simp only [QQ, aS]
  rw [show y + 2 + 1 = y + 1 + 2 by ring, show y + 2 - 1 = y + 1 by ring, show y - 1 + 2 = y + 1 by ring]
  ring

lemma qX (k : ℕ) (y : ℤ) : QQ k (-1) y = 0 := by
  simp [QQ, aN]

lemma qY (k : ℕ) (h : ℤ) : QQ k h (-1) = 0 := by
  rw [QQ, show (-1 : ℤ) + 2 = 1 by norm_num, abN k h 1, sub_self]

/-- The quadrant walks of type aa of length 2i: C(2i, i)^2 - 2 C(2i, i+1)^2 + C(2i, i) C(2i, i+2), which is
Cat(i) Cat(i+1). -/
def q (i : ℕ) : ℤ :=
  ((2 * i).choose i : ℤ) ^ 2 - 2 * ((2 * i).choose (i + 1) : ℤ) ^ 2 +
    ((2 * i).choose i : ℤ) * ((2 * i).choose (i + 2) : ℤ)

lemma qE (i : ℕ) : QQ (2 * i) 0 0 = q i := by
  have h0 : bn (2 * i) 0 = (2 * i).choose i := by
    have := bC (2 * i) i
    rwa [show ((2 * i : ℕ) : ℤ) - 2 * (i : ℤ) = 0 by push_cast; ring] at this
  have hm2 : bn (2 * i) (-2) = (2 * i).choose (i + 1) := by
    have := bC (2 * i) (i + 1)
    rwa [show ((2 * i : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = -2 by push_cast; ring] at this
  have h2 : bn (2 * i) 2 = (2 * i).choose (i + 1) := by
    rw [← hm2, ← bN (2 * i) 2]
  have h4 : bn (2 * i) 4 = (2 * i).choose (i + 2) := by
    have := bC (2 * i) (i + 2)
    rwa [show ((2 * i : ℕ) : ℤ) - 2 * ((i + 2 : ℕ) : ℤ) = -4 by push_cast; ring, bN] at this
  have e : QQ (2 * i) 0 0 = bn (2 * i) 0 * bn (2 * i) 0 - bn (2 * i) 2 * bn (2 * i) 2 -
      (bn (2 * i) 2 * bn (2 * i) (-2) - bn (2 * i) 4 * bn (2 * i) 0) := by
    simp only [QQ, AB, P]
    norm_num
  rw [e, h0, h2, hm2, h4, q]
  ring

lemma qO (i : ℕ) : QQ (2 * i + 1) 0 0 = 0 := by
  have hz : ∀ j : ℤ, bn (2 * i + 1) (2 * (i - j)) = 0 := λ j ↦ by
    have := bO (2 * i + 1) j
    rwa [show ((2 * i + 1 : ℕ) : ℤ) - 2 * j - 1 = 2 * (i - j) by push_cast; ring] at this
  have e : QQ (2 * i + 1) 0 0 = bn (2 * i + 1) 0 * bn (2 * i + 1) 0 -
      bn (2 * i + 1) 2 * bn (2 * i + 1) 2 -
      (bn (2 * i + 1) 2 * bn (2 * i + 1) (-2) - bn (2 * i + 1) 4 * bn (2 * i + 1) 0) := by
    simp only [QQ, AB, P]
    norm_num
  have h0 := hz i
  have h2 := hz (i - 1)
  rw [show 2 * ((i : ℤ) - i) = 0 by ring] at h0
  rw [show 2 * ((i : ℤ) - (i - 1)) = 2 by ring] at h2
  rw [e, h0, h2]
  ring

/-! ### Walks from any start: the first-step recursion -/

lemma pZ {n : ℕ} (w : Fin n → Fin 6) : pt w 0 = 0 := by
  simp [pt]

lemma pC {n : ℕ} (c : Fin 6) (w : Fin n → Fin 6) (t : ℕ) :
    pt (Fin.cons c w : Fin (n + 1) → Fin 6) (t + 1) = step c + pt w t := by
  simp [pt, Fin.sum_univ_succ]

/-- The walks of N steps from the point (h, y, z) that keep x ≥ 0, y ≥ 0 and z ≥ 0 and end with x = 0 and
y = 0. -/
def ct (N : ℕ) (h y z : ℤ) : ℕ :=
  (univ.filter (λ w : Fin N → Fin 6 =>
    (∀ t ≤ N, 0 ≤ h + (pt w t).1 ∧ 0 ≤ y + (pt w t).2.1 ∧ 0 ≤ z + (pt w t).2.2) ∧ h + (pt w N).1 = 0 ∧
      y + (pt w N).2.1 = 0)).card

lemma aC (n : ℕ) : a n = ct n 0 0 0 := by
  simp only [a, ct, zero_add]

lemma cN (N : ℕ) {h y z : ℤ} (hh : h < 0 ∨ y < 0 ∨ z < 0) : ct N h y z = 0 := by
  rw [ct, card_eq_zero, filter_eq_empty_iff]
  intro w _ hw
  have h0 := hw.1 0 (Nat.zero_le _)
  rw [pZ] at h0
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at h0
  omega

lemma cC {N : ℕ} (c : Fin 6) (w : Fin N → Fin 6) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((∀ t ≤ N + 1, 0 ≤ h + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) t).1 ∧
        0 ≤ y + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) t).2.1 ∧
        0 ≤ z + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) t).2.2) ∧
      h + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) (N + 1)).1 = 0 ∧
      y + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) (N + 1)).2.1 = 0) ↔
    ((∀ t ≤ N, 0 ≤ (h + (step c).1) + (pt w t).1 ∧ 0 ≤ (y + (step c).2.1) + (pt w t).2.1 ∧
        0 ≤ (z + (step c).2.2) + (pt w t).2.2) ∧
      (h + (step c).1) + (pt w N).1 = 0 ∧ (y + (step c).2.1) + (pt w N).2.1 = 0) := by
  rw [pC]
  simp only [Prod.fst_add, Prod.snd_add, ← add_assoc]
  refine and_congr ⟨λ H t ht ↦ ?_, λ H t ht ↦ ?_⟩ Iff.rfl
  · have := H (t + 1) (by omega)
    simp only [pC, Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    exact this
  · rcases t with _ | t
    · simp only [pZ, Prod.fst_zero, Prod.snd_zero, add_zero]
      exact ⟨hh, hy, hz⟩
    · simp only [pC, Prod.fst_add, Prod.snd_add, ← add_assoc]
      exact H t (by omega)

lemma cnt_succ_sum (N : ℕ) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ct (N + 1) h y z = ∑ c : Fin 6, ct N (h + (step c).1) (y + (step c).2.1) (z + (step c).2.2) := by
  rw [ct, card_filter, ← (Fin.consEquiv (λ _ ↦ Fin 6)).sum_comp, Fintype.sum_prod_type]
  refine sC rfl (λ c _ ↦ ?_)
  rw [ct, card_filter]
  refine sC rfl (λ w _ ↦ ?_)
  exact if_congr (cC c w h y z hh hy hz) rfl rfl

lemma cT (N : ℕ) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (ct (N + 1) h y z : ℤ) = ct N (h + 1) y z + ct N (h - 1) y z + ct N h (y + 1) z + ct N h (y - 1) z +
      ct N h y (z + 1) + ct N h y (z - 1) := by
  rw [cnt_succ_sum N h y z hh hy hz, Fin.sum_univ_six]
  simp [step]
  ring_nf

/-! ### The z-steps: a ±1 walk that stays ≥ 0, by reflection and a cumulative count -/

/-- The ±1 walks of m steps whose sum is at least -t (by recursion on m). -/
def cm : ℕ → ℤ → ℤ
  | 0, t => if 0 ≤ t then 1 else 0
  | m + 1, t => cm m (t + 1) + cm m (t - 1)

lemma cD : ∀ (m : ℕ) (t : ℤ), cm m t - cm m (t - 1) = bn m t
  | 0, t => by
    simp only [cm, bn]
    split_ifs <;> omega
  | m + 1, t => by
    have h1 := cD m (t + 1)
    have h3 := cD m (t - 1)
    rw [show t + 1 - 1 = t by ring] at h1
    rw [bn]
    simp only [cm]
    rw [show t - 1 + 1 = t by ring]
    linear_combination h1 + h3

/-- The ±1 walks of m steps from z that stay ≥ 0, by reflection in -1. -/
def Mz (m : ℕ) (z : ℤ) : ℤ := cm m z - cm m (-2 - z)

lemma Mz_succ (m : ℕ) (z : ℤ) : Mz (m + 1) z = Mz m (z + 1) + Mz m (z - 1) := by
  simp only [Mz, cm]
  rw [show -2 - z + 1 = -1 - z by ring, show -2 - z - 1 = -3 - z by ring, show -2 - (z + 1) = -3 - z by ring,
    show -2 - (z - 1) = -1 - z by ring]
  ring

lemma mN (m : ℕ) : Mz m (-1) = 0 := by
  rw [Mz, show (-2 : ℤ) - -1 = -1 by norm_num, sub_self]

lemma mZ (m : ℕ) : Mz m 0 = bn m 0 + bn m (-1) := by
  have h0 := cD m 0
  have h1 := cD m (-1)
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at h0
  rw [show (-1 : ℤ) - 1 = -2 by norm_num] at h1
  rw [Mz, show (-2 : ℤ) - 0 = -2 by norm_num]
  linear_combination h0 + h1

/-! ### The (x, y)-steps and the z-steps interleaved -/

/-- Tz N f z = Sum_k C(N, k) f(k) Mz(N - k, z). -/
def Tz (N : ℕ) (f : ℕ → ℤ) (z : ℤ) : ℤ := ∑ k ∈ range (N + 1), (N.choose k : ℤ) * f k * Mz (N - k) z

lemma tS (N : ℕ) (f : ℕ → ℤ) (z : ℤ) :
    Tz (N + 1) f z = Tz N (λ k ↦ f (k + 1)) z + Tz N f (z + 1) + Tz N f (z - 1) := by
  have h1 : Tz (N + 1) f z = ∑ k ∈ range (N + 1), (N.choose k : ℤ) * f (k + 1) * Mz (N - k) z +
      ∑ k ∈ range (N + 1), (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z + f 0 * Mz (N + 1) z := by
    rw [Tz, sum_range_succ', ← sA]
    simp only [Nat.choose_succ_succ', Nat.add_sub_add_right, cZR, Nat.sub_zero, Nat.cast_add,
      Nat.cast_one, one_mul, add_mul]
  have h2 : Tz N f (z + 1) + Tz N f (z - 1) =
      ∑ k ∈ range N, (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z + f 0 * Mz (N + 1) z := by
    rw [Tz, Tz, ← sA]
    have e : ∀ k ∈ range (N + 1), (N.choose k : ℤ) * f k * Mz (N - k) (z + 1) +
        (N.choose k : ℤ) * f k * Mz (N - k) (z - 1) = (N.choose k : ℤ) * f k * Mz (N + 1 - k) z := by
      intro k hk
      rw [inR] at hk
      rw [show N + 1 - k = N - k + 1 by omega, Mz_succ]
      ring
    rw [sC rfl e, sum_range_succ']
    simp only [cZR, Nat.sub_zero, Nat.cast_one, one_mul]
    congr 1
    refine sC rfl (λ k hk ↦ ?_)
    rw [show N + 1 - (k + 1) = N - k by omega]
  have h3 : ∑ k ∈ range (N + 1), (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z =
      ∑ k ∈ range N, (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z := by
    rw [sR, Nat.choose_succ_self, cz, zero_mul, zero_mul, add_zero]
  have h4 : Tz N (λ k ↦ f (k + 1)) z =
      ∑ k ∈ range (N + 1), (N.choose k : ℤ) * f (k + 1) * Mz (N - k) z := rfl
  rw [h1, h3]
  linarith [h2, h4]

lemma pL (u v : ℤ) : P 0 u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  simp only [P, bn]
  split_ifs <;> omega

lemma qL (h y : ℤ) (hh : -1 ≤ h) (hy : -1 ≤ y) : QQ 0 h y = if h = 0 ∧ y = 0 then 1 else 0 := by
  rw [QQ, AB, AB, pL, pL, pL, pL,
    if_neg (show ¬(h + 2 = 0 ∧ y = 0) by omega), if_neg (show ¬(h = 0 ∧ y + 2 = 0) by omega),
    if_neg (show ¬(h + 2 = 0 ∧ y + 2 = 0) by omega)]
  ring

lemma mL (z : ℤ) (hz : -1 ≤ z) : Mz 0 z = if 0 ≤ z then 1 else 0 := by
  simp only [Mz, cm]
  split_ifs <;> omega

lemma c0 (h y z : ℤ) (hh : -1 ≤ h) (hy : -1 ≤ y) (hz : -1 ≤ z) :
    (ct 0 h y z : ℤ) = QQ 0 h y * Mz 0 z := by
  have hc : ct 0 h y z = if h = 0 ∧ y = 0 ∧ 0 ≤ z then 1 else 0 := by
    rw [ct, card_filter, Fintype.sum_unique]
    simp only [nonpos_iff_eq_zero, forall_eq, pZ, Prod.fst_zero, Prod.snd_zero, add_zero]
    by_cases h0 : h = 0 <;> by_cases y0 : y = 0 <;> by_cases z0 : 0 ≤ z <;> simp [h0, y0, z0]
  rw [hc, qL h y hh hy, mL z hz]
  push_cast
  split_ifs <;> omega

/-- The count from any start with x, y, z ≥ -1. -/
theorem cE (N : ℕ) :
    ∀ h y z : ℤ, -1 ≤ h → -1 ≤ y → -1 ≤ z → (ct N h y z : ℤ) = Tz N (λ k ↦ QQ k h y) z := by
  induction N with
  | zero =>
    intro h y z hh hy hz
    rw [c0 h y z hh hy hz]
    simp [Tz]
  | succ N ih =>
    intro h y z hh hy hz
    rcases eq_or_lt_of_le hh with e | hh'
    · rw [← e, cN _ (Or.inl (by norm_num)), cz]
      simp [Tz, qX]
    rcases eq_or_lt_of_le hy with e | hy'
    · rw [← e, cN _ (Or.inr (Or.inl (by norm_num))), cz]
      simp [Tz, qY]
    rcases eq_or_lt_of_le hz with e | hz'
    · rw [← e, cN _ (Or.inr (Or.inr (by norm_num))), cz]
      simp [Tz, mN]
    have h0 : 0 ≤ h := by omega
    have y0 : 0 ≤ y := by omega
    have z0 : 0 ≤ z := by omega
    have hs : Tz N (λ k ↦ QQ (k + 1) h y) z = Tz N (λ k ↦ QQ k (h + 1) y) z +
        Tz N (λ k ↦ QQ k (h - 1) y) z + Tz N (λ k ↦ QQ k h (y + 1)) z + Tz N (λ k ↦ QQ k h (y - 1)) z := by
      simp only [Tz, ← sA]
      exact sC rfl (λ k _ ↦ by rw [qS]; ring)
    rw [cT N h y z h0 y0 z0, ih (h + 1) y z (by omega) hy hz, ih (h - 1) y z (by omega) hy hz,
      ih h (y + 1) z hh (by omega) hz, ih h (y - 1) z hh (by omega) hz, ih h y (z + 1) hh hy (by omega),
      ih h y (z - 1) hh hy (by omega), tS, hs]

/-! ### The sum -/

/-- The summand: 2k steps on the x and y axes (a quadrant walk of type aa back to the origin) and 2n - 2k
z-steps (a ±1 walk back to 0), interleaved. -/
def F (n k : ℕ) : ℤ := ((2 * n).choose (2 * k) : ℤ) * q k * ((2 * n - 2 * k).choose (n - k) : ℤ)

/-- The sum over k. -/
def S (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), F n k

/-! ### Shift relations -/

lemma qM (i : ℕ) : q i * (((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2)) = 2 * (2 * i + 1) * ((2 * i).choose i : ℤ) ^ 2 := by
  have h1 := cS (2 * i) i
  rw [show 2 * i - i = i by omega] at h1
  have hc1 : ((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) + 1) = ((2 * i).choose i : ℤ) * i := by
    exact_mod_cast h1
  have hc2 : ((2 * i).choose (i + 2) : ℤ) * ((i : ℤ) + 2) = ((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) - 1) := by
    rcases i with _ | i
    · simp
    · have h2 := cS (2 * (i + 1)) (i + 1 + 1)
      rw [show 2 * (i + 1) - (i + 1 + 1) = i by omega, show i + 1 + 1 + 1 = i + 1 + 2 by ring] at h2
      have e := congrArg (Nat.cast : ℕ → ℤ) h2
      push_cast at e ⊢
      linear_combination e
  simp only [q]
  linear_combination (-2 * ((i : ℤ) + 2) * (((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) + 1) +
      ((2 * i).choose i : ℤ) * i) + ((2 * i).choose i : ℤ) * ((i : ℤ) - 1) * ((i : ℤ) + 1)) * hc1 +
    ((2 * i).choose i : ℤ) * ((i : ℤ) + 1) ^ 2 * hc2

lemma qs (i : ℕ) : q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) = 4 * (2 * i + 1) * (2 * i + 3) * q i := by
  have h1 := qM (i + 1)
  have h0 := qM i
  have hb := cbS i
  rw [cb2, cb2] at hb
  have hb' : ((i : ℤ) + 1) * ((2 * (i + 1)).choose (i + 1) : ℤ) = 2 * (2 * i + 1) * ((2 * i).choose i : ℤ) := by
    exact_mod_cast hb
  push_cast at h1
  have key : (q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) - 4 * (2 * i + 1) * (2 * i + 3) * q i) *
      (((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2)) = 0 := by
    linear_combination ((i : ℤ) + 1) ^ 2 * h1 - 4 * (2 * (i : ℤ) + 1) * (2 * i + 3) * h0 +
      2 * (2 * (i : ℤ) + 3) * (((i : ℤ) + 1) * ((2 * (i + 1)).choose (i + 1) : ℤ) + 2 * (2 * i + 1) *
        ((2 * i).choose i : ℤ)) * hb'
  have hne : ((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2) ≠ 0 := by positivity
  linear_combination (mul_eq_zero.1 key).resolve_right hne

lemma bS (m : ℕ) : ((2 * m + 2).choose (m + 1) : ℤ) * ((m : ℤ) + 1) = 2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
  have hb := cbS m
  rw [cb2, cb2,
    show 2 * (m + 1) = 2 * m + 2 by ring] at hb
  have e : ((m : ℤ) + 1) * ((2 * m + 2).choose (m + 1) : ℤ) = 2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
    exact_mod_cast hb
  linear_combination e

/-- One more step in n. -/
lemma Fn (n k : ℕ) : F (n + 1) k * ((n : ℤ) + 1 - k) ^ 2 = 2 * ((n : ℤ) + 1) * (2 * n + 1) * F n k := by
  rcases lG n k with h | h
  · have h0 : F n k = 0 := by
      rw [F, cZ (by omega)]
      simp
    rcases eqL h with e | e
    · subst e
      rw [h0]
      push_cast
      ring
    · have h1 : F (n + 1) k = 0 := by
        rw [F, cZ (by omega)]
        simp
      rw [h0, h1]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    simp only [F]
    rw [show 2 * (k + m + 1) - 2 * k = 2 * m + 2 by omega, show k + m + 1 - k = m + 1 by omega,
      show 2 * (k + m) - 2 * k = 2 * m by omega, show k + m - k = m by omega]
    have hA1 := cM (2 * (k + m)) (2 * k)
    have hA2 := cM (2 * (k + m) + 1) (2 * k)
    rw [show 2 * (k + m) + 1 - 2 * k = 2 * m + 1 by omega] at hA1
    rw [show 2 * (k + m) + 1 + 1 - 2 * k = 2 * m + 2 by omega,
      show 2 * (k + m) + 1 + 1 = 2 * (k + m + 1) by ring] at hA2
    zify at hA1 hA2
    have eB := bS m
    push_cast
    linear_combination (q k * ((m : ℤ) + 1) * ((2 * (k + m + 1)).choose (2 * k) : ℤ)) * eB -
      ((2 * (m : ℤ) + 1) * q k * ((2 * m).choose m : ℤ)) * hA2 -
      (2 * ((k : ℤ) + m + 1) * q k * ((2 * m).choose m : ℤ)) * hA1

/-- One more step in k. -/
lemma Fk (n k : ℕ) : F n (k + 1) * ((2 * (k : ℤ) + 2) * (((k : ℤ) + 2) * ((k : ℤ) + 3))) =
    4 * (2 * k + 3) * ((n : ℤ) - k) ^ 2 * F n k := by
  rcases lG k n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - k - 1, by omega⟩
    simp only [F]
    rw [show 2 * (k + 1 + m) - 2 * (k + 1) = 2 * m by omega, show k + 1 + m - (k + 1) = m by omega,
      show 2 * (k + 1 + m) - 2 * k = 2 * m + 2 by omega, show k + 1 + m - k = m + 1 by omega]
    have hC1 := cS (2 * (k + 1 + m)) (2 * k)
    have hC2 := cS (2 * (k + 1 + m)) (2 * k + 1)
    rw [show 2 * (k + 1 + m) - 2 * k = 2 * m + 2 by omega] at hC1
    rw [show 2 * (k + 1 + m) - (2 * k + 1) = 2 * m + 1 by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at hC2
    zify at hC1 hC2
    have ew := qs k
    have eB := bS m
    push_cast
    apply mul_right_cancel₀ (show 2*(k:ℤ)+1 ≠ 0 by positivity)
    linear_combination (q (k + 1) * ((2 * m).choose m : ℤ) * (((k : ℤ) + 2) * ((k : ℤ) + 3)) * (2 * (k : ℤ) + 1)) * hC2 +
        (((2 * m).choose m : ℤ) * (2 * (k : ℤ) + 1) * ((2 * (k + 1 + m)).choose (2 * k + 1) : ℤ) *
          (2 * (m : ℤ) + 1)) * ew -
        (2 * (2 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1) ^ 2 * q k * ((2 * (k + 1 + m)).choose (2 * k + 1) : ℤ)) * eB +
        (2 * (2 * (k : ℤ) + 3) * ((m : ℤ) + 1) * (2 * (k : ℤ) + 1) * q k * ((2 * m + 2).choose (m + 1) : ℤ)) * hC1
  · rcases eqL h with rfl|h'
    · simp [F,cZ (show 2*n < 2*(n+1) by omega)]
    · simp [F,cZ (show 2*n < 2*k by omega),
        cZ (show 2*n < 2*(k+1) by omega)]

lemma nR (m k : ℕ) : (F m k : ℚ) = F (m + 1) k * ((m : ℚ) + 1 - k) ^ 2 / (2 * ((m : ℚ) + 1) * (2 * m + 1)) := by
  have e := Fn m k
  qify at e
  rw [eq_div_iff (by positivity)]
  linear_combination -e

lemma sX (n L : ℕ) (hL : n + 1 ≤ L) : (S n : ℚ) = ∑ k ∈ range L, (F n k : ℚ) := by
  rw [S, Int.cast_sum]
  refine sB (rsR.2 hL) (λ k _ hk ↦ ?_)
  rw [inR, not_lt] at hk
  rw [F, cZ (by omega)]
  simp

/-! ### The even and the odd terms -/

/-- The odd terms: 2t steps on the x and y axes (a quadrant walk of type aa back to the origin) and 2N + 1 - 2t
z-steps that stay ≥ 0 (C(2M+1, M+1) of them, M = N - t), interleaved. For the even terms the z-steps that stay
≥ 0 are as many as those that return to 0, C(2M, M), so the even terms are the sums S of the walks of type aab. -/
def FO (N t : ℕ) : ℤ := ((2 * N + 1).choose (2 * t) : ℤ) * q t * ((2 * (N - t) + 1).choose (N - t + 1) : ℤ)

/-- The sum over t. -/
def SO (N : ℕ) : ℤ := ∑ t ∈ range (N + 1), FO N t

lemma beZ (M : ℕ) : bn (2 * M) 0 = ((2 * M).choose M : ℤ) := by
  convert bC (2 * M) M using 2 <;> omega

lemma eN (M : ℕ) : bn (2 * M) (-1) = 0 := by
  convert bO (2 * M) M using 2 <;> omega

lemma boZ (M : ℕ) : bn (2 * M + 1) 0 = 0 := by
  convert bO (2 * M + 1) M using 2 <;> omega

lemma oN (M : ℕ) : bn (2 * M + 1) (-1) = ((2 * M + 1).choose (M + 1) : ℤ) := by
  convert bC (2 * M + 1) (M + 1) using 2 <;> omega

/-- The even terms of the entry. -/
theorem aE (N : ℕ) : (a (2 * N) : ℤ) = S N := by
  rw [aC, cE (2 * N) 0 0 0 (by norm_num) (by norm_num) (by norm_num), Tz]
  have hz : ∀ k ∈ range (2 * (N + 1)), k ∉ range (2 * N + 1) →
      ((2 * N).choose k : ℤ) * QQ k 0 0 * Mz (2 * N - k) 0 = 0 := by
    intro k _ hk
    rw [inR, not_lt] at hk
    rw [cZ (by omega)]
    simp
  rw [sB (rsR.2 (by omega)) hz,
    sE (λ k ↦ ((2 * N).choose k : ℤ) * QQ k 0 0 * Mz (2 * N - k) 0) (λ i ↦ by simp [qO]) (N + 1)]
  refine sC rfl (λ t ht ↦ ?_)
  rw [inR] at ht
  rw [qE, mZ, F, show 2 * N - 2 * t = 2 * (N - t) by omega, beZ, eN, add_zero]

/-- The odd terms of the entry. -/
theorem aO (N : ℕ) : (a (2 * N + 1) : ℤ) = SO N := by
  rw [aC, cE (2 * N + 1) 0 0 0 (by norm_num) (by norm_num) (by norm_num), Tz,
    show 2 * N + 1 + 1 = 2 * (N + 1) by ring,
    sE (λ k ↦ ((2 * N + 1).choose k : ℤ) * QQ k 0 0 * Mz (2 * N + 1 - k) 0) (λ i ↦ by simp [qO])
      (N + 1)]
  refine sC rfl (λ t ht ↦ ?_)
  rw [inR] at ht
  rw [qE, mZ, FO, show 2 * N + 1 - 2 * t = 2 * (N - t) + 1 by omega, boZ, oN,
    zero_add]

/-! ### The cross relation between the odd and the even terms -/

/-- The odd summand against the even one. -/
lemma R1 (n k : ℕ) : FO n k * (2 * ((n : ℤ) + 1)) = F (n + 1) k * ((n : ℤ) + 1 - k) := by
  rcases lG n k with h | h
  · have h0 : FO n k = 0 := by
      rw [FO, cZ (by omega)]
      simp
    rw [h0, zero_mul]
    rcases eqL h with e | e
    · subst e
      push_cast
      ring
    · rw [F, cZ (by omega)]
      simp
  · obtain ⟨M, rfl⟩ : ∃ M, n = k + M := ⟨n - k, by omega⟩
    simp only [FO, F]
    rw [show k + M - k = M by omega, show 2 * (k + M + 1) - 2 * k = 2 * M + 2 by omega,
      show k + M + 1 - k = M + 1 by omega]
    have hA := cM (2 * (k + M) + 1) (2 * k)
    rw [show 2 * (k + M) + 1 + 1 - 2 * k = 2 * M + 2 by omega,
      show 2 * (k + M) + 1 + 1 = 2 * (k + M + 1) by ring] at hA
    have eA : ((2 * (k + M) + 1).choose (2 * k) : ℤ) * (2 * ((k : ℤ) + M) + 2) =
        ((2 * (k + M + 1)).choose (2 * k) : ℤ) * (2 * M + 2) := by
      have e := congrArg (Nat.cast : ℕ → ℤ) hA
      push_cast at e ⊢
      linear_combination e
    have hG : (2 * M + 2).choose (M + 1) = 2 * (2 * M + 1).choose (M + 1) := by
      rw [show 2 * M + 2 = (2 * M + 1) + 1 by ring, Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have eG : ((2 * M + 2).choose (M + 1) : ℤ) = 2 * ((2 * M + 1).choose (M + 1) : ℤ) := by
      exact_mod_cast hG
    push_cast
    linear_combination (q k * ((2 * M + 1).choose (M + 1) : ℤ)) * eA -
      (q k * ((M : ℤ) + 1) * ((2 * (k + M + 1)).choose (2 * k) : ℤ)) * eG

lemma odd_ratio (n k : ℕ) : (FO n k : ℚ) = F (n+1) k * ((n:ℚ)+1-k) / (2*((n:ℚ)+1)) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast R1 n k

/-- The cross relation, to be shown zero. -/
def X (N : ℕ) : ℤ := ((N : ℤ) + 3) * SO N - 3 * (2 * (N : ℤ) + 1) * S N

/-- Its summand. -/
def xk (N k : ℕ) : ℚ := ((N : ℚ) + 3) * FO N k - 3 * (2 * (N : ℚ) + 1) * F N k

/-- The certificate of (N+2)(N+3) X(N+1) - 2(N+1)(2N+3) X(N): Gx(N, k) = cpx(N, k) F(N + 2, k). -/
def cpx (N k : ℕ) : ℚ :=
  k*((k:ℚ)+1)*(k+2)*((k:ℚ)-N-2)/(2*((N:ℚ)+2))

def Gx (N k : ℕ) : ℚ := cpx N k * F (N + 2) k

lemma cx (N k : ℕ) :
    ((N : ℚ) + 2) * ((N : ℚ) + 3) * xk (N + 1) k - 2 * ((N : ℚ) + 1) * (2 * (N : ℚ) + 3) * xk N k =
      Gx N (k + 1) - Gx N k := by
  simp only [xk]
  push_cast
  have fy := Fk (N+2) k
  qify at fy
  rw [← eq_div_iff (by positivity)] at fy
  simp only [Gx, cpx]
  rw [odd_ratio N k, nR N k, nR (N+1) k, odd_ratio (N+1) k, fy]
  push_cast
  field_simp
  ring

lemma sO (n L : ℕ) (hL : n + 1 ≤ L) : (SO n : ℚ) = ∑ k ∈ range L, (FO n k : ℚ) := by
  rw [SO, Int.cast_sum]
  refine sB (rsR.2 hL) (λ k _ hk ↦ ?_)
  rw [inR, not_lt] at hk
  rw [FO, cZ (by omega)]
  simp

lemma xS (N L : ℕ) (hL : N + 1 ≤ L) : (X N : ℚ) = ∑ k ∈ range L, xk N k := by
  rw [X]
  push_cast
  rw [sO N L hL, sX N L hL, mS, mS, ← sum_sub_distrib]
  rfl

theorem rX (N : ℕ) : ((N : ℤ) + 2) * ((N : ℤ) + 3) * X (N + 1) - 2 * ((N : ℤ) + 1) * (2 * N + 3) * X N = 0 := by
  have g0 : Gx N 0 = 0 := by simp [Gx, cpx]
  have g1 : Gx N (N + 3) = 0 := by
    rw [Gx, F, cZ (by omega)]
    simp
  have hq : ((N : ℚ) + 2) * ((N : ℚ) + 3) * X (N + 1) - 2 * ((N : ℚ) + 1) * (2 * N + 3) * X N = 0 := by
    rw [xS (N + 1) (N + 3) (by omega), xS N (N + 3) (by omega), mS, mS,
      ← sum_sub_distrib, sC rfl (λ k _ ↦ cx N k), sRS (Gx N), g0, g1,
      sub_zero]
  exact_mod_cast hq

lemma xZ : ∀ N, X N = 0
  | 0 => by decide +kernel
  | N + 1 => by
    have h := rX N
    rw [xZ N, mul_zero, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

lemma oR (n : ℕ) : (SO n : ℚ) = 3*(2*(n:ℚ)+1)*S n/(n+3) := by
  have h := xZ n
  unfold X at h
  qify at h
  rw [eq_div_iff (by positivity),mul_comm]
  exact sub_eq_zero.1 h

/- The cubic certificate gives a relation between even and odd walk counts.
   The factor k makes the lower boundary vanish. At the other end F vanishes. -/
def Wk (m k : ℕ) : ℚ := k*((k:ℚ)+1)*(k+2)*F (m+2) k/(m+2)

set_option maxHeartbeats 1600000 in
lemma wc (m k : ℕ) :
    -12*((m:ℚ)+1)*(2*m+3)*FO m k + 2*((m:ℚ)+2)*(2*m+3)*F (m+1) k +
    2*(3*((m:ℚ)+2)^2+6*(m+2)+2)*FO (m+1) k - ((m:ℚ)+3)*(m+4)*F (m+2) k =
    Wk m (k+1) - Wk m k := by
  have fy := Fk (m+2) k
  qify at fy
  rw [← eq_div_iff (by positivity)] at fy
  unfold Wk
  rw [odd_ratio m k,odd_ratio (m+1) k,nR (m+1) k,fy]
  push_cast
  field_simp
  ring

lemma stR (m : ℕ) : (S (m+2) : ℚ) =
    (-12*((m:ℚ)+1)*(2*m+3)*SO m + 2*((m:ℚ)+2)*(2*m+3)*S (m+1) +
      2*(3*((m:ℚ)+2)^2+6*(m+2)+2)*SO (m+1))/((m+3)*(m+4)) := by
  rw [eq_div_iff (by positivity),mul_comm (S (m+2) : ℚ),eq_comm,← sub_eq_zero]
  rw [sO m (m+3) (by omega),sO (m+1) (m+3) (by omega),
    sX (m+1) (m+3) (by omega),sX (m+2) (m+3) le_rfl]
  simp only [mS,← sA,← sum_sub_distrib]
  rw [sC rfl (λ k _ ↦ wc m k),sRS]
  simp [Wk,F,cZ (show 2*(m+2) < 2*(m+3) by omega)]

/-! ### The recurrence -/

end OMA.S_oeis_a302179

open OMA.S_oeis_a302179 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a302179.main := by
  intro n hn
  have ⟨N, h⟩ : ∃ N, n = 2 * N + 7 ∨ n = 2 * N + 8 := ⟨(n - 7) / 2, by omega⟩
  have f (t : ℕ) : (a (2*N+t) : ℤ) = (if t%2 = 0 then S else SO) (N+t/2) := by
    split
    · rw [show 2*N+t = 2*(N+t/2) by omega,aE]
    · rw [show 2*N+t = 2*(N+t/2)+1 by omega,aO]
  rcases h with rfl | rfl <;>
    simp (disch := omega) only [Nat.add_sub_assoc,Nat.reduceSub,f,↓reduceIte,if_neg,
      Nat.reduceDiv,Nat.add_zero,aE]
  all_goals
    qify
    simp only [oR]
    try (rw [stR (N+2)]; simp only [oR])
    rw [stR (N+1)]
    simp only [oR]
    rw [stR N]
    simp only [oR]
    push_cast
    field_simp
    ring
