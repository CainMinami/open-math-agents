import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1

-- Step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H1.R1.H1: hypothesis H1 of reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H1.R1
-- Credit: @Cameron-Lyons
-- Credit: @longvvy

/-
# Balanced pair in finite posets with at least three 6-thin minimal elements

If a finite poset `P` has at least three minimal elements and every minimal element is
incomparable with at most 6 other elements, then `P` has a pair `(x, y)` with
`P(x < y) ∈ [1/3, 2/3]`.

Proof outline (elementary fiber-insertion and Farkas duals):
Assume no pair is balanced. Then `u ≻ v` (defined by `2 |E| < 3 |E(u < v)|`) is an
acyclic tournament on `P`, so every nonempty finite subset has a `≻`-maximum.

1. Case `|M| ≥ 4`: Pick four minimal elements `m 0 ≻ m 1 ≻ m 2 ≻ m 3`. Deleting them
   splits `E` into fibers indexed by the relative order `g` on `P \ {m 0, m 1, m 2, m 3}`.
   Since each `m r` has at most `6 - 3 = 3` incomparables outside `M`, its slot count
   satisfies `1 ≤ s r ≤ 4`. On every fiber, `3 (V(m 0, m 1) + V(m 1, m 2) + V(m 2, m 3)) ≤ 6 |S_g|`,
   contradicting `m 0 ≻ m 1 ≻ m 2 ≻ m 3`.

2. Case `|M| = 3`: Order the three minimal elements `x ≻ y ≻ z` and delete `{x, y, z}`.
   Each minimal element has slot count in `{1..5}` and `min(a, b, c) = 1`.
   - Subcase `|Inc(z) \ {x, y}| ≤ 3`: then `c ≤ 4`, and on every fiber
     `3 (V(x, y) + V(y, z)) ≤ 4 |S_g|`, contradicting `x ≻ y ≻ z`.
   - Subcase `|Inc(z) \ {x, y}| = 4`: let `w0` be the `≻`-maximum of `S_z = Inc(z) \ {x, y}`.
     Since `x < w0 ∨ y < w0`, we have `min(a, b) ≤ p0 := min(g w0, 6)` on every fiber,
     which yields `3 V(w0, z) ≤ 2 |E|` and hence `3 V(w0, z) < |E|`. Moreover, the three
     other elements of `S_z` satisfy `3 ∑_{w ∈ S_z \ {w0}} V_g(w0, w) + 3 min(p0, c) |S_g| ≤ 12 |S_g|`.
     Two pure-Nat integer Farkas duals (for `y < w0` with `b ≤ p0, p0 ≠ c` and for `¬ y < w0`
     with `a ≤ p0, p0 ≠ b, p0 ≠ c`) close both subcases on every fiber.
-/

open Function Finset
open Equiv (Perm)
namespace ManyMinimaSixThin

open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
open scoped Classical

/- ## Section 1: Pure computable insertion counts and finite Farkas certificates -/

private def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

private lemma sumRange_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, sum_range_succ]

private def c3ge (s0 s1 s2 p0 p1 p2 : ℕ) : ℕ :=
  sumRange s0 fun i =>
    if p0 ≤ i then
      sumRange s1 fun j =>
        if i ≤ j ∧ p1 ≤ j then s2 - max j p2 else 0
    else 0

private def c3 (s0 s1 s2 : ℕ) : ℕ := c3ge s0 s1 s2 0 0 0

private def tot3 (a b c : ℕ) : ℕ :=
  c3 a b c + c3 a c b + c3 b a c + c3 b c a + c3 c a b + c3 c b a

private def vxy3 (a b c : ℕ) : ℕ :=
  c3 a b c + c3 a c b + c3 c a b

private def vyz3 (a b c : ℕ) : ℕ :=
  c3 a b c + c3 b a c + c3 b c a

private def vwz3 (a b c p : ℕ) : ℕ :=
  c3ge a b c 0 0 p + c3ge a c b 0 p 0 + c3ge b a c 0 0 p +
  c3ge b c a 0 p 0 + c3ge c a b p 0 0 + c3ge c b a p 0 0

private def triSum (j s2 s3 : ℕ) : ℕ :=
  let m := min s2 s3
  if j < m then (m - j) * (2 * s3 - j - m + 1) / 2 else 0

private lemma two_mul_sum_Ico_sub (j s2 s3 : ℕ) :
    2 * ∑ k ∈ Ico j s2, (s3 - k) =
      if j < min s2 s3 then (min s2 s3 - j) * (2 * s3 - j - min s2 s3 + 1) else 0 := by
  induction s2 with
  | zero => simp
  | succ s2 ih =>
    by_cases hjs : j ≤ s2
    · rw [sum_Ico_succ_top hjs, mul_add, ih]
      by_cases hlt : s2 < s3
      · have hmin1 : min s2 s3 = s2 := Nat.min_eq_left hlt.le
        have hmin2 : min (s2 + 1) s3 = s2 + 1 := Nat.min_eq_left hlt
        rw [hmin1, hmin2, if_pos (by omega : j < s2 + 1)]
        by_cases hjlt : j < s2
        · rw [if_pos hjlt]
          have h1 : s2 + 1 - j = (s2 - j) + 1 := by omega
          have h2 : 2 * s3 - j - s2 + 1 = (2 * s3 - j - (s2 + 1) + 1) + 1 := by omega
          rw [h1, h2, mul_add, add_mul, mul_one, one_mul]
          omega
        · rw [if_neg hjlt]
          have h1 : s2 + 1 - j = 1 := by omega
          rw [h1, one_mul]
          omega
      · have hmin1 : min s2 s3 = s3 := Nat.min_eq_right (by omega)
        have hmin2 : min (s2 + 1) s3 = s3 := Nat.min_eq_right (by omega)
        have hsub0 : s3 - s2 = 0 := by omega
        rw [hmin1, hmin2, hsub0]
        simp
    · have h1 : Ico j (s2 + 1) = ∅ := Ico_eq_empty (by omega)
      rw [h1, sum_empty, mul_zero, if_neg (by omega)]

private lemma sum_Ico_sub_eq_triSum (j s2 s3 : ℕ) :
    ∑ k ∈ Ico j s2, (s3 - k) = triSum j s2 s3 := by
  unfold triSum
  have h := two_mul_sum_Ico_sub j s2 s3
  dsimp only
  split_ifs at h ⊢ <;> omega

private def c4 (s0 s1 s2 s3 : ℕ) : ℕ :=
  sumRange s0 fun i =>
    sumRange s1 fun j =>
      if i ≤ j then triSum j s2 s3 else 0

private def perms4List : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0) ]

private def prec4 (u v : Fin 4) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  (t.1 == u) || (t.2.1 == u && t.1 != v) || (t.2.2.1 == u && t.2.2.2 == v)

private def s4 (a b c d : ℕ) (i : Fin 4) : ℕ :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private def evalPerm4 (a b c d : ℕ) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  c4 (s4 a b c d t.1) (s4 a b c d t.2.1) (s4 a b c d t.2.2.1) (s4 a b c d t.2.2.2)

private def tot4 (a b c d : ℕ) : ℕ :=
  (perms4List.map (evalPerm4 a b c d)).sum

private def v4 (a b c d : ℕ) (u v : Fin 4) : ℕ :=
  ((perms4List.filter (prec4 u v)).map (evalPerm4 a b c d)).sum

private lemma cert_k4_aux (a : Fin 4) :
    ∀ b c d : Fin 4,
      3 * (v4 (a.1 + 1) (b.1 + 1) (c.1 + 1) (d.1 + 1) 0 1 +
           v4 (a.1 + 1) (b.1 + 1) (c.1 + 1) (d.1 + 1) 1 2 +
           v4 (a.1 + 1) (b.1 + 1) (c.1 + 1) (d.1 + 1) 2 3) ≤
      6 * tot4 (a.1 + 1) (b.1 + 1) (c.1 + 1) (d.1 + 1) := by
  fin_cases a <;> decide

private lemma cert_k4 {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    3 * (v4 a b c d 0 1 + v4 a b c d 1 2 + v4 a b c d 2 3) ≤ 6 * tot4 a b c d := by
  have h := cert_k4_aux ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩ ⟨d - 1, by omega⟩
  simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
         show c - 1 + 1 = c by omega, show d - 1 + 1 = d by omega] using h

private lemma cert_k3_small_aux (a : Fin 5) :
    ∀ (b : Fin 5) (c : Fin 4),
      (a.1 = 0 ∨ b.1 = 0 ∨ c.1 = 0) →
      3 * (vxy3 (a.1 + 1) (b.1 + 1) (c.1 + 1) + vyz3 (a.1 + 1) (b.1 + 1) (c.1 + 1)) ≤
      4 * tot3 (a.1 + 1) (b.1 + 1) (c.1 + 1) := by
  fin_cases a <;> decide

private lemma cert_k3_small {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hb1 : 1 ≤ b) (hb5 : b ≤ 5)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hmin : a = 1 ∨ b = 1 ∨ c = 1) :
    3 * (vxy3 a b c + vyz3 a b c) ≤ 4 * tot3 a b c := by
  have h := cert_k3_small_aux ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    (by dsimp only; omega)
  simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
         show c - 1 + 1 = c by omega] using h

private lemma cert_vwz_le_aux (a : Fin 5) :
    ∀ (b c : Fin 5) (p : Fin 6),
      (a.1 = 0 ∨ b.1 = 0 ∨ c.1 = 0) →
      min (a.1 + 1) (b.1 + 1) ≤ p.1 + 1 →
      3 * vwz3 (a.1 + 1) (b.1 + 1) (c.1 + 1) (p.1 + 1) ≤
      2 * tot3 (a.1 + 1) (b.1 + 1) (c.1 + 1) := by
  fin_cases a <;> decide

private lemma cert_vwz_le {a b c p : ℕ}
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hb1 : 1 ≤ b) (hb5 : b ≤ 5)
    (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (hp1 : 1 ≤ p) (hp6 : p ≤ 6)
    (hmin : a = 1 ∨ b = 1 ∨ c = 1) (hlo : min a b ≤ p) :
    3 * vwz3 a b c p ≤ 2 * tot3 a b c := by
  have h := cert_vwz_le_aux ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    ⟨p - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
         show c - 1 + 1 = c by omega, show p - 1 + 1 = p by omega] using h

private lemma cert_3a_aux (a : Fin 5) :
    ∀ (b c : Fin 5) (p : Fin 6),
      (a.1 = 0 ∨ b.1 = 0 ∨ c.1 = 0) →
      b.1 + 1 ≤ p.1 + 1 → p.1 + 1 ≠ c.1 + 1 →
      36 * vxy3 (a.1 + 1) (b.1 + 1) (c.1 + 1) +
      30 * vyz3 (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤
      (33 + 3 * min (p.1 + 1) (c.1 + 1)) * tot3 (a.1 + 1) (b.1 + 1) (c.1 + 1) +
      15 * vwz3 (a.1 + 1) (b.1 + 1) (c.1 + 1) (p.1 + 1) := by
  fin_cases a <;> decide

private lemma cert_3a {a b c p : ℕ}
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hb1 : 1 ≤ b) (hb5 : b ≤ 5)
    (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (hp1 : 1 ≤ p) (hp6 : p ≤ 6)
    (hmin : a = 1 ∨ b = 1 ∨ c = 1) (hbp : b ≤ p) (hpc : p ≠ c) :
    36 * vxy3 a b c + 30 * vyz3 a b c ≤
      (33 + 3 * min p c) * tot3 a b c + 15 * vwz3 a b c p := by
  have h := cert_3a_aux ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    ⟨p - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
         show c - 1 + 1 = c by omega, show p - 1 + 1 = p by omega] using h

private lemma cert_3b_aux (a : Fin 5) :
    ∀ (b c : Fin 5) (p : Fin 6),
      (a.1 = 0 ∨ b.1 = 0 ∨ c.1 = 0) →
      a.1 + 1 ≤ p.1 + 1 → p.1 + 1 ≠ b.1 + 1 → p.1 + 1 ≠ c.1 + 1 →
      27 * vxy3 (a.1 + 1) (b.1 + 1) (c.1 + 1) +
      45 * vyz3 (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤
      (36 + 3 * min (p.1 + 1) (c.1 + 1)) * tot3 (a.1 + 1) (b.1 + 1) (c.1 + 1) +
      18 * vwz3 (a.1 + 1) (b.1 + 1) (c.1 + 1) (p.1 + 1) := by
  fin_cases a <;> decide

private lemma cert_3b {a b c p : ℕ}
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hb1 : 1 ≤ b) (hb5 : b ≤ 5)
    (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (hp1 : 1 ≤ p) (hp6 : p ≤ 6)
    (hmin : a = 1 ∨ b = 1 ∨ c = 1) (hap : a ≤ p) (hpb : p ≠ b) (hpc : p ≠ c) :
    27 * vxy3 a b c + 45 * vyz3 a b c ≤
      (36 + 3 * min p c) * tot3 a b c + 18 * vwz3 a b c p := by
  have h := cert_3b_aux ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    ⟨p - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega)
  simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
         show c - 1 + 1 = c by omega, show p - 1 + 1 = p by omega] using h

private lemma card_mono_triples (s0 s1 s2 p0 p1 p2 : ℕ) :
    ((range s0 ×ˢ (range s1 ×ˢ range s2)).filter
      fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ p0 ≤ t.1 ∧ p1 ≤ t.2.1 ∧ p2 ≤ t.2.2).card =
    c3ge s0 s1 s2 p0 p1 p2 := by
  unfold c3ge
  rw [sumRange_eq_sum]
  rw [card_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  by_cases hp0 : p0 ≤ i
  · rw [if_pos hp0, sumRange_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i ≤ j ∧ p1 ≤ j
    · rw [if_pos hij]
      have hinner : (∑ k ∈ range s2,
          if i ≤ j ∧ j ≤ k ∧ p0 ≤ i ∧ p1 ≤ j ∧ p2 ≤ k then 1 else 0) =
          (Ico (max j p2) s2).card := by
        rw [← card_filter]
        congr 1
        ext k
        simp only [mem_filter, mem_range, mem_Ico, max_le_iff]
        tauto
      rw [hinner, Nat.card_Ico]
    · rw [if_neg hij]
      exact sum_eq_zero fun k _ => if_neg fun h => hij ⟨h.1, h.2.2.2.1⟩
  · rw [if_neg hp0]
    exact sum_eq_zero fun j _ => sum_eq_zero fun k _ =>
      if_neg fun h => hp0 h.2.2.1

private lemma card_mono_quads (s0 s1 s2 s3 : ℕ) :
    ((range s0 ×ˢ (range s1 ×ˢ (range s2 ×ˢ range s3))).filter
      fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2).card =
    c4 s0 s1 s2 s3 := by
  unfold c4
  rw [sumRange_eq_sum]
  rw [card_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sumRange_eq_sum, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_product]
  by_cases hij : i ≤ j
  · rw [if_pos hij, ← sum_Ico_sub_eq_triSum]
    have h1 : (∑ k ∈ range s2, ∑ l ∈ range s3,
        if i ≤ j ∧ j ≤ k ∧ k ≤ l then 1 else 0) =
        ∑ k ∈ range s2, if j ≤ k then s3 - k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hjk : j ≤ k
      · rw [if_pos hjk]
        have hinner : (∑ l ∈ range s3, if i ≤ j ∧ j ≤ k ∧ k ≤ l then 1 else 0) =
            (Ico k s3).card := by
          rw [← card_filter]
          congr 1
          ext l
          simp only [mem_filter, mem_range, mem_Ico]
          tauto
        rw [hinner, Nat.card_Ico]
      · rw [if_neg hjk]
        exact sum_eq_zero fun l _ => if_neg fun h => hjk h.2.1
    rw [h1, ← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    tauto
  · rw [if_neg hij]
    exact sum_eq_zero fun k _ => sum_eq_zero fun l _ =>
      if_neg fun h => hij h.1

private lemma perms4List_nodup : perms4List.Nodup := by decide

private lemma perms4List_mem_iff (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    t ∈ perms4List ↔
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
  rcases t with ⟨a, b, c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma prec4_iff_symm_lt (π : Perm (Fin 4)) {u v : Fin 4} (huv : u ≠ v) :
    prec4 u v (π 0, π 1, π 2, π 3) = true ↔ π.symm u < π.symm v := by
  have ha : π (π.symm u) = u := π.apply_symm_apply u
  have hb : π (π.symm v) = v := π.apply_symm_apply v
  have hab : π.symm u ≠ π.symm v := π.symm.injective.ne huv
  rw [← ha, ← hb]
  unfold prec4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    π.injective.eq_iff, π.injective.ne_iff, Equiv.symm_apply_apply]
  generalize π.symm u = a at hab ⊢
  generalize π.symm v = b at hab ⊢
  revert hab
  fin_cases a <;> fin_cases b <;> decide

private lemma sum_perm4 (f : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℕ) :
    (∑ π : Perm (Fin 4), f (π 0, π 1, π 2, π 3)) = (perms4List.map f).sum := by
  rw [← List.sum_toFinset _ perms4List_nodup]
  refine sum_bij (fun π _ => (π 0, π 1, π 2, π 3)) ?_ ?_ ?_ ?_
  · intro π _
    rw [List.mem_toFinset, perms4List_mem_iff]
    exact ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
           π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩
  · intro π1 _ π2 _ heq
    apply Equiv.ext
    intro i
    have h0 := congrArg Prod.fst heq
    have h1 := congrArg (fun x => x.2.1) heq
    have h2 := congrArg (fun x => x.2.2.1) heq
    have h3 := congrArg (fun x => x.2.2.2) heq
    dsimp only at h0 h1 h2 h3
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro t ht
    rw [List.mem_toFinset, perms4List_mem_iff] at ht
    rcases t with ⟨a, b, c, d⟩
    dsimp only at ht
    let g : Fin 4 → Fin 4 := fun i => match i with
      | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
    have hg : Injective g := by
      intro i j hij
      rcases ht with ⟨hab, hac, had, hbc, hbd, hcd⟩
      fin_cases i <;> fin_cases j <;> simp only [g] at hij <;> first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij had | exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd | exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm had | exact absurd hij.symm hbc | exact absurd hij.symm hbd | exact absurd hij.symm hcd
    exact ⟨Equiv.ofBijective g ⟨hg, Finite.injective_iff_surjective.mp hg⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma sum_perm4_filter (p : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Bool)
    (f : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℕ) :
    (∑ π : Perm (Fin 4), if p (π 0, π 1, π 2, π 3) = true then f (π 0, π 1, π 2, π 3) else 0) =
    ((perms4List.filter p).map f).sum := by
  rw [sum_perm4 (fun t => if p t = true then f t else 0)]
  induction perms4List with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hpx : p x <;> simp [ih]

private def perms3List : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private lemma perms3List_nodup : perms3List.Nodup := by decide

private lemma perms3List_mem_iff (t : Fin 3 × Fin 3 × Fin 3) :
    t ∈ perms3List ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  rcases t with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma sum_perm3 (f : Fin 3 × Fin 3 × Fin 3 → ℕ) :
    (∑ π : Perm (Fin 3), f (π 0, π 1, π 2)) =
    f (0, 1, 2) + f (0, 2, 1) + f (1, 0, 2) + f (1, 2, 0) + f (2, 0, 1) + f (2, 1, 0) := by
  have hlist : (perms3List.map f).sum =
      f (0, 1, 2) + f (0, 2, 1) + f (1, 0, 2) + f (1, 2, 0) + f (2, 0, 1) + f (2, 1, 0) := by
    simp [perms3List, add_assoc]
  rw [← hlist, ← List.sum_toFinset _ perms3List_nodup]
  refine sum_bij (fun π _ => (π 0, π 1, π 2)) ?_ ?_ ?_ ?_
  · intro π _
    rw [List.mem_toFinset, perms3List_mem_iff]
    exact ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩
  · intro π1 _ π2 _ heq
    apply Equiv.ext
    intro i
    have h0 := congrArg Prod.fst heq
    have h1 := congrArg (fun x => x.2.1) heq
    have h2 := congrArg (fun x => x.2.2) heq
    dsimp only at h0 h1 h2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro t ht
    rw [List.mem_toFinset, perms3List_mem_iff] at ht
    rcases t with ⟨a, b, c⟩
    dsimp only at ht
    let g : Fin 3 → Fin 3 := fun i => match i with
      | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
    have hg : Injective g := by
      intro i j hij
      rcases ht with ⟨hab, hac, hbc⟩
      fin_cases i <;> fin_cases j <;> simp only [g] at hij <;> first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij hbc | exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm hbc
    exact ⟨Equiv.ofBijective g ⟨hg, Finite.injective_iff_surjective.mp hg⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma perm3_lt_01 (π : Perm (Fin 3)) :
    π.symm 0 < π.symm 1 ↔
      (π 0, π 1, π 2) = (0, 1, 2) ∨ (π 0, π 1, π 2) = (0, 2, 1) ∨ (π 0, π 1, π 2) = (2, 0, 1) := by
  have hmem : (π 0, π 1, π 2) ∈ perms3List :=
    (perms3List_mem_iff _).mpr ⟨π.injective.ne (by decide), π.injective.ne (by decide),
      π.injective.ne (by decide)⟩
  simp only [perms3List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  all_goals
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun x => x.2.1) h
    have h2 := congrArg (fun x => x.2.2) h
    dsimp only at h0 h1 h2
    simp only [h]
    have hs0 : π.symm (π 0) = 0 := π.symm_apply_apply 0
    have hs1 : π.symm (π 1) = 1 := π.symm_apply_apply 1
    have hs2 : π.symm (π 2) = 2 := π.symm_apply_apply 2
    rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2
    simp only [hs0, hs1, hs2]
    decide

private lemma perm3_lt_12 (π : Perm (Fin 3)) :
    π.symm 1 < π.symm 2 ↔
      (π 0, π 1, π 2) = (0, 1, 2) ∨ (π 0, π 1, π 2) = (1, 0, 2) ∨ (π 0, π 1, π 2) = (1, 2, 0) := by
  have hmem : (π 0, π 1, π 2) ∈ perms3List :=
    (perms3List_mem_iff _).mpr ⟨π.injective.ne (by decide), π.injective.ne (by decide),
      π.injective.ne (by decide)⟩
  simp only [perms3List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  all_goals
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun x => x.2.1) h
    have h2 := congrArg (fun x => x.2.2) h
    dsimp only at h0 h1 h2
    simp only [h]
    have hs0 : π.symm (π 0) = 0 := π.symm_apply_apply 0
    have hs1 : π.symm (π 1) = 1 := π.symm_apply_apply 1
    have hs2 : π.symm (π 2) = 2 := π.symm_apply_apply 2
    rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2
    simp only [hs0, hs1, hs2]
    decide

/- ## Section 2: Poset linear extensions and tournament ordering -/

variable {P : Type} [PartialOrder P] [Finite P]

private def low (x : P) : Prop := ∀ z : P, ¬ z < x

private def Full (E : Finset (P →o ℕ)) : Prop :=
  ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P)

private def votes (E : Finset (P →o ℕ)) (x y : P) : ℕ :=
  (E.filter fun σ => σ x < σ y).card

private def Balanced (E : Finset (P →o ℕ)) : Prop :=
  ∃ x y : P, E.card ≤ 3 * votes E x y ∧ 3 * votes E x y ≤ 2 * E.card

private lemma ext_inj {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E) :
    Injective (σ : P → ℕ) :=
  linExt_injective ((h σ).mp hσ)

private lemma ext_strictMono {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E) :
    StrictMono (σ : P → ℕ) :=
  fun _ _ hlt => lt_of_le_of_ne (σ.monotone hlt.le) ((ext_inj h hσ).ne hlt.ne)

private lemma votes_add_symm {E : Finset (P →o ℕ)} (h : Full E) {x y : P} (hne : x ≠ y) :
    votes E x y + votes E y x = E.card := by
  have heq : E.filter (fun σ => σ y < σ x) = E.filter (fun σ => ¬ σ x < σ y) := by
    refine filter_congr fun σ hσ => ?_
    have := (ext_inj h hσ).ne hne
    omega
  unfold votes
  rw [heq, card_filter_add_card_filter_not]

omit [Finite P] in
private lemma no_three_cycle (E : Finset (P →o ℕ)) (x y z : P) :
    votes E x y + votes E y z + votes E z x ≤ 2 * E.card := by
  unfold votes
  have h1 (σ : P →o ℕ) :
      (if σ x < σ y then 1 else 0) + (if σ y < σ z then 1 else 0) +
      (if σ z < σ x then 1 else 0) ≤ 2 := by
    split_ifs <;> omega
  have hsum := sum_le_sum (s := E) (fun σ _ => h1 σ)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id,
    sum_const, smul_eq_mul] at hsum
  linarith

private lemma dichotomy {E : Finset (P →o ℕ)} (h : Full E) (hbad : ¬ Balanced E)
    {x y : P} (hne : x ≠ y) :
    2 * E.card < 3 * votes E x y ∨ 2 * E.card < 3 * votes E y x := by
  have htot := votes_add_symm h hne
  by_contra h'
  push Not at h'
  apply hbad
  exact ⟨x, y, by omega, h'.1⟩

private lemma exists_succ_max {E : Finset (P →o ℕ)} (h : Full E) (hbad : ¬ Balanced E)
    (S : Finset P) (hne : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, v ≠ u → 2 * E.card < 3 * votes E u v := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, humax⟩ := ih hS
      have hau : a ≠ u := fun he => ha (he ▸ huS)
      rcases dichotomy h hbad hau with hab | hba
      · refine ⟨a, mem_insert_self a S, fun v hv hne => ?_⟩
        rcases mem_insert.mp hv with rfl | hvS
        · exact absurd rfl hne
        · by_cases hvu : v = u
          · rwa [hvu]
          · rcases dichotomy h hbad hne.symm with h1 | h2
            · exact h1
            · have h3 := humax v hvS hvu
              have hcyc := no_three_cycle E a u v
              omega
      · refine ⟨u, mem_insert_of_mem huS, fun v hv hne => ?_⟩
        rcases mem_insert.mp hv with rfl | hvS
        · exact hba
        · exact humax v hvS hne
    · rw [not_nonempty_iff_eq_empty.mp hS]
      refine ⟨a, mem_singleton_self a, fun v hv hne => ?_⟩
      exact absurd (mem_singleton.mp hv) hne

/- ## Section 3: General k-minimal-element deletion and insertion bijection -/

section KDeletion

variable [Fintype P]

private noncomputable def restK {k : ℕ} (m : Fin k → P) (σ : P →o ℕ) (z : P) : ℕ :=
  if z ∈ univ.image m then 0
  else ((univ.filter fun w : P => σ w ≤ σ z) \ univ.image m).card

omit [Finite P] in
private lemma restK_bounds {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    {E : Finset (P →o ℕ)} (_h : Full E) {σ} (_hσ : σ ∈ E)
    {z : P} (hz : z ∉ univ.image m) :
    1 ≤ restK m σ z ∧ restK m σ z ≤ Nat.card P - k := by
  unfold restK
  rw [if_neg hz]
  constructor
  · exact card_pos.mpr ⟨z, mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ z, le_rfl⟩, hz⟩⟩
  · have hsub : (univ.filter fun w : P => σ w ≤ σ z) \ univ.image m ⊆
        univ \ univ.image m :=
      sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
    have hcard := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
        card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin,
        ← Nat.card_eq_fintype_card] at hcard
    exact hcard

omit [Finite P] in
private lemma restK_lt_iff {k : ℕ} (m : Fin k → P)
    {E : Finset (P →o ℕ)} (_h : Full E) {σ} (_hσ : σ ∈ E)
    {z1 z2 : P} (hz1 : z1 ∉ univ.image m) (hz2 : z2 ∉ univ.image m) :
    restK m σ z1 < restK m σ z2 ↔ σ z1 < σ z2 := by
  unfold restK
  rw [if_neg hz1, if_neg hz2]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hsub : (univ.filter fun w : P => σ w ≤ σ z2) \ univ.image m ⊆
        (univ.filter fun w : P => σ w ≤ σ z1) \ univ.image m := by
      intro w hw
      rw [mem_sdiff, mem_filter] at hw ⊢
      exact ⟨⟨mem_univ w, hw.1.2.trans hle⟩, hw.2⟩
    have := card_le_card hsub
    omega
  · intro hlt
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨z2, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z2, le_rfl⟩, hz2⟩, ?_⟩
      intro hm
      rw [mem_sdiff, mem_filter] at hm
      omega
    · intro w hw
      rw [mem_sdiff, mem_filter] at hw ⊢
      exact ⟨⟨mem_univ w, hw.1.2.trans hlt.le⟩, hw.2⟩

private lemma restK_injOn {k : ℕ} (m : Fin k → P)
    {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E) :
    Set.InjOn (restK m σ) (↑(univ \ univ.image m) : Set P) := by
  intro z1 hz1 z2 hz2 heq
  have h1 : z1 ∉ univ.image m := (mem_sdiff.mp hz1).2
  have h2 : z2 ∉ univ.image m := (mem_sdiff.mp hz2).2
  rcases lt_trichotomy (σ z1) (σ z2) with hlt | heq' | hgt
  · exact absurd heq ((restK_lt_iff m h hσ h1 h2).mpr hlt).ne
  · exact ext_inj h hσ heq'
  · exact absurd heq.symm ((restK_lt_iff m h hσ h2 h1).mpr hgt).ne

private lemma restK_image {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E) :
    (univ \ univ.image m).image (restK m σ) = Icc 1 (Nat.card P - k) := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    have hz' := (mem_sdiff.mp hz).2
    exact mem_Icc.mpr (restK_bounds hm_inj h hσ hz')
  · rw [card_image_of_injOn (restK_injOn m h hσ),
        card_sdiff_of_subset (subset_univ _), card_univ,
        card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, Nat.card_Icc]
    omega

private lemma restK_add_min {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E)
    {z : P} (hz : z ∉ univ.image m) :
    restK m σ z + (univ.filter fun r : Fin k => σ (m r) < σ z).card = σ z := by
  unfold restK
  rw [if_neg hz]
  let A := univ.filter fun w : P => σ w ≤ σ z
  let M := univ.image m
  have hpart := card_sdiff_add_card_inter A M
  have hA : A.card = σ z := by
    have hr := linExt_rank ((h σ).mp hσ) z
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hr
    exact hr.symm
  have hIM : (A ∩ M).card = (univ.filter fun r : Fin k => σ (m r) < σ z).card := by
    have heq : A ∩ M = (univ.filter fun r : Fin k => σ (m r) < σ z).image m := by
      ext w
      simp only [mem_inter, mem_filter, mem_univ, true_and,
        mem_image, A, M]
      constructor
      · rintro ⟨hwle, r, rfl⟩
        have hne : m r ≠ z := fun he => hz (mem_image.mpr ⟨r, mem_univ r, he⟩)
        exact ⟨r, lt_of_le_of_ne hwle ((ext_inj h hσ).ne hne), rfl⟩
      · rintro ⟨r, hlt, rfl⟩
        exact ⟨hlt.le, r, rfl⟩
    rw [heq, card_image_of_injective _ hm_inj]
  rw [hA, hIM] at hpart
  exact hpart

private noncomputable def slotsK {k : ℕ} (_m : Fin k → P) (g : P → ℕ) (u : P) : Finset ℕ :=
  (range (Nat.card P - k + 1)).filter fun i => ∀ z : P, u < z → i < g z

omit [Finite P] in
private lemma slotsK_eq_range {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin k, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m)) (r : Fin k) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ Nat.card P - k + 1 ∧ slotsK m g (m r) = range s := by
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hg
  have h0 : 0 ∈ slotsK m (restK m σ) (m r) := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), fun z hz => ?_⟩
    have hz' : z ∉ univ.image m := by
      intro hm
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      exact hm_low j (m r) hz
    have hb := (restK_bounds hm_inj h hσ hz').1
    omega
  have hne : (slotsK m (restK m σ) (m r)).Nonempty := ⟨0, h0⟩
  let b := (slotsK m (restK m σ) (m r)).max' hne
  have hb : b ∈ slotsK m (restK m σ) (m r) := max'_mem _ hne
  obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
  have hblt := mem_range.mp hb1
  refine ⟨b + 1, Nat.succ_pos _, by omega, ?_⟩
  ext i
  rw [mem_range]
  constructor
  · intro hi
    exact Nat.lt_succ_of_le (le_max' _ _ hi)
  · intro hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun z hz => lt_of_le_of_lt (by omega : i ≤ b) (hb2 z hz)⟩

private lemma slotsK_le_inc_outside {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin k, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    (r : Fin k) {s : ℕ} (hs1 : 1 ≤ s) (hs_eq : slotsK m g (m r) = range s) :
    s ≤ (univ.filter fun w : P =>
      w ∉ univ.image m ∧ ¬ m r ≤ w ∧ ¬ w ≤ m r).card + 1 := by
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hg
  have hs_le : s ≤ Nat.card P - k + 1 := by
    have hsub : range s ⊆ range (Nat.card P - k + 1) := by
      rw [← hs_eq]; exact filter_subset _ _
    have := card_le_card hsub
    simpa using this
  have hs_mem : s - 1 ∈ slotsK m (restK m σ) (m r) := by
    rw [hs_eq, mem_range]; omega
  have hbound : ∀ z : P, m r < z → s - 1 < restK m σ z := (mem_filter.mp hs_mem).2
  let T := univ.filter fun w : P =>
    w ∉ univ.image m ∧ ¬ m r ≤ w ∧ ¬ w ≤ m r
  have himg_sub : Icc 1 (s - 1) ⊆ T.image (restK m σ) := by
    intro t ht
    have ht' : t ∈ Icc 1 (Nat.card P - k) := by
      rw [mem_Icc] at ht ⊢; omega
    rw [← restK_image hm_inj h hσ] at ht'
    obtain ⟨w, hw, hgw⟩ := mem_image.mp ht'
    have hw_out : w ∉ univ.image m := (mem_sdiff.mp hw).2
    have hne : w ≠ m r := fun he => hw_out (mem_image.mpr ⟨r, mem_univ r, he.symm⟩)
    have hnot_lt : ¬ m r < w := by
      intro hlt
      have := hbound w hlt
      rw [mem_Icc] at ht
      omega
    have hnot_le1 : ¬ m r ≤ w := fun hle => hnot_lt (lt_of_le_of_ne hle hne.symm)
    have hnot_le2 : ¬ w ≤ m r := fun hle => hm_low r w (lt_of_le_of_ne hle hne)
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw_out, hnot_le1, hnot_le2⟩, hgw⟩
  have hcard := (card_le_card himg_sub).trans card_image_le
  rw [Nat.card_Icc] at hcard
  dsimp only [T] at hcard
  omega

private lemma slotsK_le_eight_sub {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin k, low (m r))
    (hthin : ∀ x : P, low x → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    (r : Fin k) {s : ℕ} (hs1 : 1 ≤ s) (hs_eq : slotsK m g (m r) = range s) :
    s ≤ 8 - k := by
  have h1 := slotsK_le_inc_outside hm_inj hm_low h hg r hs1 hs_eq
  let T := univ.filter fun w : P =>
    w ∉ univ.image m ∧ ¬ m r ≤ w ∧ ¬ w ≤ m r
  let U := (univ.image m).erase (m r)
  let I := univ.filter fun w : P => ¬ m r ≤ w ∧ ¬ w ≤ m r
  have hdisj : Disjoint T U := by
    refine disjoint_left.mpr fun w hwT hwU => ?_
    exact (mem_filter.mp hwT).2.1 (mem_erase.mp hwU).2
  have hsub : T ∪ U ⊆ I := by
    intro w hw
    rcases mem_union.mp hw with hwT | hwU
    · obtain ⟨_, _, h1, h2⟩ := mem_filter.mp hwT
      exact mem_filter.mpr ⟨mem_univ w, h1, h2⟩
    · obtain ⟨hne, hmem⟩ := mem_erase.mp hwU
      obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · exact fun hle => hm_low j (m r) (lt_of_le_of_ne hle hne.symm)
      · exact fun hle => hm_low r (m j) (lt_of_le_of_ne hle hne)
  have hUcard : U.card = k - 1 := by
    rw [card_erase_of_mem (mem_image_of_mem m (mem_univ r)),
        card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin]
  have hIcard : I.card ≤ 6 := by
    have h6 := hthin (m r) (hm_low r)
    have hcoe : (↑I : Set P) = {y : P | ¬ m r ≤ y ∧ ¬ y ≤ m r} := by
      ext w; simp [I]
    rwa [← hcoe, Set.ncard_coe_finset] at h6
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hUcard] at hle
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt r.pos
  dsimp only [T] at hle
  omega

private lemma slotsK_ne_of_inc {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    (r : Fin k) {s : ℕ} (hs1 : 1 ≤ s) (hs_eq : slotsK m g (m r) = range s)
    {w : P} (hw : w ∉ univ.image m) (hnot : ¬ m r < w) :
    g w ≠ s := by
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hg
  by_cases htop : s ≤ Nat.card P - k
  · have hns : s ∉ slotsK m (restK m σ) (m r) := by rw [hs_eq, mem_range]; omega
    have hmem : s ∈ range (Nat.card P - k + 1) := mem_range.mpr (by omega)
    have hex : ∃ u : P, m r < u ∧ restK m σ u ≤ s := by
      by_contra hall
      push Not at hall
      exact hns (mem_filter.mpr ⟨hmem, hall⟩)
    obtain ⟨u, hru, hgu⟩ := hex
    have hs_mem : s - 1 ∈ slotsK m (restK m σ) (m r) := by rw [hs_eq, mem_range]; omega
    have hlt := (mem_filter.mp hs_mem).2 u hru
    have hgueq : restK m σ u = s := by omega
    have hu_out : u ∉ univ.image m := by
      intro hm
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      have : restK m σ (m j) = 0 := by
        unfold restK
        rw [if_pos (mem_image_of_mem m (mem_univ j))]
      omega
    intro heq
    have hwu : w = u := restK_injOn m h hσ
      (mem_sdiff.mpr ⟨mem_univ w, hw⟩)
      (mem_sdiff.mpr ⟨mem_univ u, hu_out⟩)
      (heq.trans hgueq.symm)
    exact hnot (hwu ▸ hru)
  · have hb := (restK_bounds hm_inj h hσ hw).2
    omega

omit [Finite P] in
private lemma slotsK_le_of_lt {k : ℕ} (m : Fin k → P) (g : P → ℕ)
    (r : Fin k) {s : ℕ} (hs1 : 1 ≤ s) (hs_eq : slotsK m g (m r) = range s)
    {w : P} (h : m r < w) :
    s ≤ g w := by
  have hs_mem : s - 1 ∈ slotsK m g (m r) := by rw [hs_eq, mem_range]; omega
  have hlt := (mem_filter.mp hs_mem).2 w h
  omega

private noncomputable def fillK {k : ℕ} (m : Fin k → P) (π : Perm (Fin k))
    (g : P → ℕ) (idx : Fin k → ℕ) (z : P) : ℕ :=
  if hz : ∃ t : Fin k, z = m (π t) then
    idx (Classical.choose hz) + (Classical.choose hz).val + 1
  else
    g z + (univ.filter fun t : Fin k => idx t < g z).card

omit [PartialOrder P] [Finite P] [Fintype P] in
private lemma fillK_at {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (π : Perm (Fin k)) (g : P → ℕ) (idx : Fin k → ℕ) (t : Fin k) :
    fillK m π g idx (m (π t)) = idx t + t.1 + 1 := by
  unfold fillK
  have hex : ∃ s : Fin k, m (π t) = m (π s) := ⟨t, rfl⟩
  rw [dif_pos hex]
  have hchoose : Classical.choose hex = t :=
    π.injective (hm_inj (Classical.choose_spec hex).symm)
  rw [hchoose]

omit [PartialOrder P] [Finite P] [Fintype P] in
private lemma fillK_off {k : ℕ} (m : Fin k → P) (π : Perm (Fin k))
    (g : P → ℕ) (idx : Fin k → ℕ) {z : P} (hz : z ∉ univ.image m) :
    fillK m π g idx z = g z + (univ.filter fun t : Fin k => idx t < g z).card := by
  unfold fillK
  have hnex : ¬ ∃ t : Fin k, z = m (π t) := by
    rintro ⟨t, rfl⟩
    exact hz (mem_image_of_mem m (mem_univ (π t)))
  rw [dif_neg hnex]

private lemma card_fin_le {k : ℕ} (t : Fin k) :
    (univ.filter fun j : Fin k => j ≤ t).card = t.1 + 1 := by
  have heq : (univ.filter fun j : Fin k => j ≤ t).image Fin.val = range (t.1 + 1) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact Nat.lt_succ_of_le hj
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx t.isLt⟩, Nat.le_of_lt_succ hx, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, heq, card_range]

private lemma card_fin_lt {k : ℕ} (t : Fin k) :
    (univ.filter fun j : Fin k => j < t).card = t.1 := by
  have heq : (univ.filter fun j : Fin k => j < t).image Fin.val = range t.1 := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, hx.trans t.isLt⟩, hx, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, heq, card_range]

omit [PartialOrder P] [Finite P] [Fintype P] in
private lemma fillK_lt_off_iff {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (π : Perm (Fin k)) (g : P → ℕ) {idx : Fin k → ℕ} (hmono : Monotone idx)
    (t : Fin k) {z : P} (hz : z ∉ univ.image m) :
    fillK m π g idx (m (π t)) < fillK m π g idx z ↔ idx t < g z := by
  rw [fillK_at hm_inj, fillK_off m π g idx hz]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hsub : (univ.filter fun j : Fin k => idx j < g z) ⊆
        univ.filter fun j : Fin k => j < t := by
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ j, ?_⟩
      by_contra hge
      push Not at hge
      have := hmono hge
      omega
    have hcard := (card_le_card hsub).trans (le_of_eq (card_fin_lt t))
    omega
  · intro hlt
    have hsub : (univ.filter fun j : Fin k => j ≤ t) ⊆
        univ.filter fun j : Fin k => idx j < g z := by
      intro j hj
      rw [mem_filter] at hj ⊢
      exact ⟨mem_univ j, lt_of_le_of_lt (hmono hj.2) hlt⟩
    have hcard := (le_of_eq (card_fin_le t).symm).trans (card_le_card hsub)
    omega

omit [PartialOrder P] [Finite P] [Fintype P] in
private lemma fillK_off_lt_iff {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (π : Perm (Fin k)) (g : P → ℕ) {idx : Fin k → ℕ} (hmono : Monotone idx)
    (t : Fin k) {z : P} (hz : z ∉ univ.image m) :
    fillK m π g idx z < fillK m π g idx (m (π t)) ↔ g z ≤ idx t := by
  rw [fillK_at hm_inj, fillK_off m π g idx hz]
  constructor
  · intro hlt
    by_contra hgt
    push Not at hgt
    have := (fillK_lt_off_iff hm_inj π g hmono t hz).mpr hgt
    rw [fillK_at hm_inj, fillK_off m π g idx hz] at this
    omega
  · intro hle
    have hsub : (univ.filter fun j : Fin k => idx j < g z) ⊆
        univ.filter fun j : Fin k => j < t := by
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ j, ?_⟩
      by_contra hge
      push Not at hge
      have := hmono hge
      omega
    have hcard := (card_le_card hsub).trans (le_of_eq (card_fin_lt t))
    omega

omit [PartialOrder P] [Finite P] [Fintype P] in
private lemma fillK_off_lt_off_iff {k : ℕ} (m : Fin k → P) (π : Perm (Fin k))
    (g : P → ℕ) (idx : Fin k → ℕ) {z1 z2 : P}
    (hz1 : z1 ∉ univ.image m) (hz2 : z2 ∉ univ.image m) :
    fillK m π g idx z1 < fillK m π g idx z2 ↔ g z1 < g z2 := by
  rw [fillK_off m π g idx hz1, fillK_off m π g idx hz2]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hsub : (univ.filter fun t : Fin k => idx t < g z2) ⊆
        univ.filter fun t : Fin k => idx t < g z1 := by
      intro t ht
      rw [mem_filter] at ht ⊢
      exact ⟨mem_univ t, lt_of_lt_of_le ht.2 hle⟩
    have := card_le_card hsub
    omega
  · intro hlt
    have hsub : (univ.filter fun t : Fin k => idx t < g z1) ⊆
        univ.filter fun t : Fin k => idx t < g z2 := by
      intro t ht
      rw [mem_filter] at ht ⊢
      exact ⟨mem_univ t, ht.2.trans hlt⟩
    have := card_le_card hsub
    omega

private lemma insertK {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin k, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E)
    {g : P → ℕ} (hg : g ∈ E.image (restK m))
    (π : Perm (Fin k)) {idx : Fin k → ℕ}
    (hmono : Monotone idx) (hslots : ∀ t : Fin k, idx t ∈ slotsK m g (m (π t))) :
    ∃ τ ∈ E, restK m τ = g ∧
      (∀ t : Fin k, τ (m (π t)) = idx t + t.1 + 1) ∧
      (∀ t1 t2 : Fin k, t1 < t2 → τ (m (π t1)) < τ (m (π t2))) ∧
      (∀ (t : Fin k) (z : P), z ∉ univ.image m → (τ z < τ (m (π t)) ↔ g z ≤ idx t)) := by
  obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.mp hg
  let g := restK m σ₀
  let f := fillK m π g idx
  have hf_strict : StrictMono f := by
    intro u v huv
    have hv_out : v ∉ univ.image m := by
      intro hm
      obtain ⟨r, _, rfl⟩ := mem_image.mp hm
      exact hm_low r u huv
    by_cases hu : u ∈ univ.image m
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hu
      let t := π.symm r
      have hrt : m (π t) = m r := by simp [t]
      rw [← hrt] at huv ⊢
      have hlt : idx t < g v := (mem_filter.mp (hslots t)).2 v huv
      exact (fillK_lt_off_iff hm_inj π g hmono t hv_out).mpr hlt
    · rw [fillK_off_lt_off_iff m π g idx hu hv_out]
      exact (restK_lt_iff m h hσ₀ hu hv_out).mpr (ext_strictMono h hσ₀ huv)
  have hf_inj : Injective f := by
    intro u v heq
    by_cases hu : u ∈ univ.image m <;> by_cases hv : v ∈ univ.image m
    · obtain ⟨r1, _, rfl⟩ := mem_image.mp hu
      obtain ⟨r2, _, rfl⟩ := mem_image.mp hv
      let t1 := π.symm r1; let t2 := π.symm r2
      have h1 : m (π t1) = m r1 := by simp [t1]
      have h2 : m (π t2) = m r2 := by simp [t2]
      rw [← h1, ← h2] at heq ⊢
      have heq' : idx t1 + t1.val + 1 = idx t2 + t2.val + 1 := by
        simpa [f, fillK_at hm_inj] using heq
      have ht : t1 = t2 := by
        rcases lt_trichotomy t1 t2 with hlt | hEq | hgt
        · have := hmono hlt.le; omega
        · exact hEq
        · have := hmono hgt.le; omega
      rw [ht]
    · obtain ⟨r1, _, rfl⟩ := mem_image.mp hu
      let t1 := π.symm r1
      have h1 : m (π t1) = m r1 := by simp [t1]
      rw [← h1] at heq
      rcases lt_or_ge (idx t1) (g v) with hlt | hge
      · exact absurd heq ((fillK_lt_off_iff hm_inj π g hmono t1 hv).mpr hlt).ne
      · exact absurd heq.symm ((fillK_off_lt_iff hm_inj π g hmono t1 hv).mpr hge).ne
    · obtain ⟨r2, _, rfl⟩ := mem_image.mp hv
      let t2 := π.symm r2
      have h2 : m (π t2) = m r2 := by simp [t2]
      rw [← h2] at heq
      rcases lt_or_ge (idx t2) (g u) with hlt | hge
      · exact absurd heq.symm ((fillK_lt_off_iff hm_inj π g hmono t2 hu).mpr hlt).ne
      · exact absurd heq ((fillK_off_lt_iff hm_inj π g hmono t2 hu).mpr hge).ne
    · rcases lt_trichotomy (g u) (g v) with hlt | hEq | hgt
      · exact absurd heq ((fillK_off_lt_off_iff m π g idx hu hv).mpr hlt).ne
      · exact restK_injOn m h hσ₀ (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
          (mem_sdiff.mpr ⟨mem_univ v, hv⟩) hEq
      · exact absurd heq.symm ((fillK_off_lt_off_iff m π g idx hv hu).mpr hgt).ne
  have hk_le : k ≤ Nat.card P := by
    have hcard : (univ.image m).card ≤ (univ : Finset P).card :=
      card_le_card (subset_univ _)
    rw [card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin,
        card_univ, ← Nat.card_eq_fintype_card] at hcard
    exact hcard
  have hf_range : Set.range f = Set.Icc 1 (Nat.card P) := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨z, rfl⟩
      rw [Set.mem_Icc]
      by_cases hz : z ∈ univ.image m
      · obtain ⟨r, _, rfl⟩ := mem_image.mp hz
        let t := π.symm r
        have h1 : m (π t) = m r := by simp [t]
        rw [← h1]
        change 1 ≤ fillK m π g idx (m (π t)) ∧ fillK m π g idx (m (π t)) ≤ Nat.card P
        rw [fillK_at hm_inj]
        have hlt := mem_range.mp (mem_filter.mp (hslots t)).1
        have htl := t.isLt
        omega
      · change 1 ≤ fillK m π g idx z ∧ fillK m π g idx z ≤ Nat.card P
        rw [fillK_off m π g idx hz]
        have hgb := restK_bounds hm_inj h hσ₀ hz
        have hfc : (univ.filter fun t : Fin k => idx t < g z).card ≤ k := by
          have := card_le_card (filter_subset (fun t : Fin k => idx t < g z) univ)
          simpa using this
        dsimp only [g] at hfc ⊢
        omega
    · rw [Set.ncard_range_of_injective hf_inj, ← coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
      omega
    · exact Set.finite_Icc _ _
  let τ : P →o ℕ := ⟨f, hf_strict.monotone⟩
  have hτE : τ ∈ E := (h τ).mpr hf_range
  have hτ_rest : restK m τ = g := by
    funext z
    by_cases hz : z ∈ univ.image m
    · simp only [restK, if_pos hz, g]
    · simp only [restK, if_neg hz, g]
      have heq_set : (univ.filter fun w : P => τ w ≤ τ z) \ univ.image m =
          (univ.filter fun w : P => σ₀ w ≤ σ₀ z) \ univ.image m := by
        ext w
        simp only [mem_sdiff, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hle, hw⟩
          refine ⟨?_, hw⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hglt := (fillK_off_lt_off_iff m π g idx hw hz).mp hlt
            exact ((restK_lt_iff m h hσ₀ hw hz).mp hglt).le
          · rw [hf_inj heq]
        · rintro ⟨hle, hw⟩
          refine ⟨?_, hw⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact ((fillK_off_lt_off_iff m π g idx hw hz).mpr
              ((restK_lt_iff m h hσ₀ hw hz).mpr hlt)).le
          · rw [ext_inj h hσ₀ heq]
      rw [heq_set]
  refine ⟨τ, hτE, hτ_rest, fun t => fillK_at hm_inj π g idx t, ?_, ?_⟩
  · intro t1 t2 hlt
    change fillK m π g idx (m (π t1)) < fillK m π g idx (m (π t2))
    rw [fillK_at hm_inj, fillK_at hm_inj]
    have := hmono hlt.le
    omega
  · intro t z hz
    exact fillK_off_lt_iff hm_inj π g hmono t hz

private lemma recoverK {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin k, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E)
    (π : Perm (Fin k))
    (hord : ∀ t1 t2 : Fin k, t1 < t2 → σ (m (π t1)) < σ (m (π t2))) :
    let g := restK m σ
    let idx : Fin k → ℕ := fun t =>
      ((univ.filter fun w : P => σ w ≤ σ (m (π t))) \ univ.image m).card
    Monotone idx ∧
    (∀ t : Fin k, idx t ∈ slotsK m g (m (π t))) ∧
    (∀ t : Fin k, σ (m (π t)) = idx t + t.1 + 1) ∧
    (σ : P → ℕ) = fillK m π g idx ∧
    (∀ (t : Fin k) (z : P), z ∉ univ.image m → (σ z < σ (m (π t)) ↔ g z ≤ idx t)) := by
  intro g idx
  have hmono : Monotone idx := by
    intro t1 t2 hle
    apply card_le_card
    apply sdiff_subset_sdiff _ Subset.rfl
    intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨mem_univ w, hw.2.trans ?_⟩
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (hord t1 t2 hlt).le
    · exact le_rfl
  have hat (t : Fin k) : σ (m (π t)) = idx t + t.1 + 1 := by
    let A := univ.filter fun w : P => σ w ≤ σ (m (π t))
    let M := univ.image m
    have hpart := card_sdiff_add_card_inter A M
    have hA : A.card = σ (m (π t)) := by
      have hr := linExt_rank ((h σ).mp hσ) (m (π t))
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hr
      exact hr.symm
    have hIM : (A ∩ M).card = t.1 + 1 := by
      have heq : A ∩ M = (univ.filter fun j : Fin k => j ≤ t).image (fun j => m (π j)) := by
        ext w
        simp only [mem_inter, mem_filter, mem_univ, true_and,
          mem_image, A, M]
        constructor
        · rintro ⟨hwle, r, rfl⟩
          refine ⟨π.symm r, ?_, by simp⟩
          by_contra hgt
          push Not at hgt
          have hlt := hord t (π.symm r) hgt
          simp only [Equiv.apply_symm_apply] at hlt
          omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨?_, π j, rfl⟩
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact (hord j t hlt).le
          · exact le_rfl
      have hinj : Injective (fun j : Fin k => m (π j)) :=
        fun a b hab => π.injective (hm_inj hab)
      rw [heq, card_image_of_injective _ hinj, card_fin_le]
    rw [hA, hIM] at hpart
    dsimp only [A, M, idx] at hpart ⊢
    omega
  have hslots (t : Fin k) : idx t ∈ slotsK m g (m (π t)) := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, fun z hz => ?_⟩
    · have hsub : (univ.filter fun w : P => σ w ≤ σ (m (π t))) \ univ.image m ⊆
          univ \ univ.image m :=
        sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset (subset_univ _), card_univ,
          card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin,
          ← Nat.card_eq_fintype_card] at hc
      dsimp only [idx]; omega
    · have hzM : z ∉ univ.image m := by
        intro hm
        obtain ⟨r, _, rfl⟩ := mem_image.mp hm
        exact hm_low r (m (π t)) hz
      have hlt := ext_strictMono h hσ hz
      dsimp only [idx, g, restK]
      rw [if_neg hzM]
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨z, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z, le_rfl⟩, hzM⟩, ?_⟩
        intro hm
        rw [mem_sdiff, mem_filter] at hm
        omega
      · intro w hw
        rw [mem_sdiff, mem_filter] at hw ⊢
        exact ⟨⟨mem_univ w, hw.1.2.trans hlt.le⟩, hw.2⟩
  have hoff_lt (t : Fin k) (z : P) (hz : z ∉ univ.image m) :
      σ z < σ (m (π t)) ↔ g z ≤ idx t := by
    dsimp only [g, restK, idx]
    rw [if_neg hz]
    constructor
    · intro hlt
      apply card_le_card
      apply sdiff_subset_sdiff _ Subset.rfl
      intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨mem_univ w, hw.2.trans hlt.le⟩
    · intro hle
      by_contra hge
      push Not at hge
      have hne : z ≠ m (π t) := fun he => hz (he ▸ mem_image_of_mem m (mem_univ (π t)))
      have hlt : σ (m (π t)) < σ z := lt_of_le_of_ne hge ((ext_inj h hσ).ne hne.symm)
      have hcard : ((univ.filter fun w : P => σ w ≤ σ (m (π t))) \ univ.image m).card <
          ((univ.filter fun w : P => σ w ≤ σ z) \ univ.image m).card := by
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · refine ⟨z, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z, le_rfl⟩, hz⟩, ?_⟩
          intro hm
          rw [mem_sdiff, mem_filter] at hm
          omega
        · intro w hw
          rw [mem_sdiff, mem_filter] at hw ⊢
          exact ⟨⟨mem_univ w, hw.1.2.trans hlt.le⟩, hw.2⟩
      omega
  have hfill : (σ : P → ℕ) = fillK m π g idx := by
    funext z
    by_cases hz : z ∈ univ.image m
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hz
      let t := π.symm r
      have h1 : m (π t) = m r := by simp [t]
      rw [← h1, fillK_at hm_inj, hat t]
    · rw [fillK_off m π g idx hz]
      have hadd := restK_add_min hm_inj h hσ hz
      have hcard : (univ.filter fun r : Fin k => σ (m r) < σ z).card =
          (univ.filter fun t : Fin k => idx t < g z).card := by
        refine card_bij (fun r _ => π.symm r) ?_ ?_ ?_
        · intro r hr
          rw [mem_filter] at hr ⊢
          refine ⟨mem_univ _, ?_⟩
          by_contra hle
          push Not at hle
          have hlt := (hoff_lt (π.symm r) z hz).mpr hle
          simp only [Equiv.apply_symm_apply] at hlt
          omega
        · intro r1 _ r2 _ heq; exact π.symm.injective heq
        · intro t ht
          rw [mem_filter] at ht
          refine ⟨π t, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
          by_contra hle
          push Not at hle
          have hne : z ≠ m (π t) := fun he => hz (he ▸ mem_image_of_mem m (mem_univ (π t)))
          have hlt : σ z < σ (m (π t)) := lt_of_le_of_ne hle ((ext_inj h hσ).ne hne)
          have := (hoff_lt t z hz).mp hlt
          omega
      rw [← hcard]
      exact hadd.symm
  exact ⟨hmono, hslots, hat, hfill, hoff_lt⟩

/- ## Section 4: Permutation decomposition of fibers for k = 3 and k = 4 -/

private lemma strictMono_fin_eq_id {k : ℕ} (f : Perm (Fin k))
    (hf : StrictMono (f : Fin k → Fin k)) : f = Equiv.refl _ := by
  have hle : ∀ i : Fin k, i ≤ f i := by
    intro i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 : ⟨n, Nat.lt_of_succ_lt hn⟩ ≤ f ⟨n, Nat.lt_of_succ_lt hn⟩ := ih (Nat.lt_of_succ_lt hn)
      have h2 : f ⟨n, Nat.lt_of_succ_lt hn⟩ < f ⟨n + 1, hn⟩ :=
        hf (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hsym : StrictMono (f.symm : Fin k → Fin k) := by
    intro a b hab
    by_contra hge
    push Not at hge
    have := hf.monotone hge
    simp only [Equiv.apply_symm_apply] at this
    exact absurd (lt_of_lt_of_le hab this) (lt_irrefl _)
  have hle2 : ∀ i : Fin k, i ≤ f.symm i := by
    intro i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 : ⟨n, Nat.lt_of_succ_lt hn⟩ ≤ f.symm ⟨n, Nat.lt_of_succ_lt hn⟩ :=
        ih (Nat.lt_of_succ_lt hn)
      have h2 : f.symm ⟨n, Nat.lt_of_succ_lt hn⟩ < f.symm ⟨n + 1, hn⟩ :=
        hsym (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  ext i
  have h1 := hle i
  have h2 := hf.monotone (hle2 i)
  simp only [Equiv.apply_symm_apply] at h2
  exact le_antisymm h2 h1

omit [Fintype P] in
private lemma existsUnique_perm {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    {E : Finset (P →o ℕ)} (h : Full E) {σ} (hσ : σ ∈ E) :
    ∃! π : Perm (Fin k), ∀ t1 t2 : Fin k, t1 < t2 → σ (m (π t1)) < σ (m (π t2)) := by
  have hcomp : Injective (fun r : Fin k => σ (m r)) := (ext_inj h hσ).comp hm_inj
  let img := univ.image (fun r : Fin k => σ (m r))
  have hcard : img.card = k := by
    rw [card_image_of_injective _ hcomp, card_univ, Fintype.card_fin]
  let iso := img.orderIsoOfFin hcard
  have hex : ∀ t : Fin k, ∃ r : Fin k, σ (m r) = (iso t).1 := fun t => by
    obtain ⟨r, _, hr⟩ := mem_image.mp (iso t).2
    exact ⟨r, hr⟩
  choose f hf using hex
  have hf_inj : Injective f := by
    intro t1 t2 heq
    apply iso.injective
    apply Subtype.ext
    rw [← hf t1, ← hf t2, heq]
  let π : Perm (Fin k) := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  refine ⟨π, ?_, ?_⟩
  · intro t1 t2 hlt
    change σ (m (f t1)) < σ (m (f t2))
    rw [hf t1, hf t2]
    exact iso.strictMono hlt
  · intro π' hπ'
    have hstrict : StrictMono ((π'.trans π.symm) : Fin k → Fin k) := by
      intro t1 t2 hlt
      by_contra hge
      push Not at hge
      have h1 : σ (m (π' t1)) < σ (m (π' t2)) := hπ' t1 t2 hlt
      have h2 : σ (m (π (π.symm (π' t2)))) ≤ σ (m (π (π.symm (π' t1)))) := by
        rcases lt_or_eq_of_le hge with hl | he
        · rw [Equiv.trans_apply, Equiv.trans_apply] at hl
          have hord : σ (m (f (π.symm (π' t2)))) < σ (m (f (π.symm (π' t1)))) := by
            rw [hf, hf]; exact iso.strictMono hl
          exact hord.le
        · rw [Equiv.trans_apply, Equiv.trans_apply] at he
          rw [he]
      simp only [Equiv.apply_symm_apply] at h2
      omega
    have hid := strictMono_fin_eq_id (π'.trans π.symm) hstrict
    apply Equiv.ext
    intro t
    have := congrArg (fun e : Perm (Fin k) => π (e t)) hid
    simpa using this

omit [Fintype P] in
private lemma fiber_perm_partition {k : ℕ} {m : Fin k → P} (hm_inj : Injective m)
    {E : Finset (P →o ℕ)} (h : Full E) (S : Finset (P →o ℕ)) (hS : S ⊆ E)
    (q : (P →o ℕ) → Prop) [DecidablePred q] :
    (S.filter q).card =
      ∑ π : Perm (Fin k),
        ((S.filter fun σ => ∀ t1 t2 : Fin k, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter q).card := by
  let ord (π : Perm (Fin k)) (σ : P →o ℕ) : Prop :=
    ∀ t1 t2 : Fin k, t1 < t2 → σ (m (π t1)) < σ (m (π t2))
  have hpart : S.filter q =
      (univ : Finset (Perm (Fin k))).biUnion (fun π => (S.filter (ord π)).filter q) := by
    ext σ
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hσS, hq⟩
      obtain ⟨π, hπ, _⟩ := existsUnique_perm hm_inj h (hS hσS)
      exact ⟨π, ⟨hσS, hπ⟩, hq⟩
    · rintro ⟨_, ⟨hσS, _⟩, hq⟩
      exact ⟨hσS, hq⟩
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Perm (Fin k))) : Set _)
      (fun π => (S.filter (ord π)).filter q) := by
    intro π1 _ π2 _ hne
    refine disjoint_left.mpr fun σ h1 h2 => ?_
    simp only [mem_filter] at h1 h2
    obtain ⟨π0, _, huniq⟩ := existsUnique_perm hm_inj h (hS h1.1.1)
    exact hne ((huniq π1 h1.1.2).trans (huniq π2 h2.1.2).symm)
  rw [hpart, card_biUnion hdisj]

private lemma card_fiber_perm4 {m : Fin 4 → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin 4, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    {s : Fin 4 → ℕ} (hs : ∀ r : Fin 4, slotsK m g (m r) = range (s r))
    (π : Perm (Fin 4)) :
    ((E.filter fun σ => restK m σ = g).filter
      fun σ => ∀ t1 t2 : Fin 4, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).card =
    c4 (s (π 0)) (s (π 1)) (s (π 2)) (s (π 3)) := by
  rw [← card_mono_quads]
  refine card_bij
    (fun σ _ => (σ (m (π 0)) - 1, σ (m (π 1)) - 2, σ (m (π 2)) - 3, σ (m (π 3)) - 4))
    ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter] at hσ
    obtain ⟨hmono, hslots, hat, _, _⟩ := recoverK hm_inj hm_low h hσ.1.1 π hσ.2
    have h0 := hat 0; have h1 := hat 1; have h2 := hat 2; have h3 := hat 3
    have hs0 := hslots 0; have hs1 := hslots 1; have hs2 := hslots 2; have hs3 := hslots 3
    rw [hσ.1.2, hs] at hs0 hs1 hs2 hs3
    simp only [mem_range] at hs0 hs1 hs2 hs3
    have hm01 := hmono (show (0 : Fin 4) ≤ 1 by decide)
    have hm12 := hmono (show (1 : Fin 4) ≤ 2 by decide)
    have hm23 := hmono (show (2 : Fin 4) ≤ 3 by decide)
    dsimp only at h0 h1 h2 h3 hs0 hs1 hs2 hs3 hm01 hm12 hm23
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · intro σ1 hσ1 σ2 hσ2 heq
    simp only [mem_filter] at hσ1 hσ2
    obtain ⟨_, _, hat1, hfill1, _⟩ := recoverK hm_inj hm_low h hσ1.1.1 π hσ1.2
    obtain ⟨_, _, hat2, hfill2, _⟩ := recoverK hm_inj hm_low h hσ2.1.1 π hσ2.2
    have e0 := congrArg Prod.fst heq
    have e1 := congrArg (fun x => x.2.1) heq
    have e2 := congrArg (fun x => x.2.2.1) heq
    have e3 := congrArg (fun x => x.2.2.2) heq
    have hidx : (fun t : Fin 4 =>
        ((univ.filter fun w : P => σ1 w ≤ σ1 (m (π t))) \ univ.image m).card) =
        (fun t : Fin 4 =>
        ((univ.filter fun w : P => σ2 w ≤ σ2 (m (π t))) \ univ.image m).card) := by
      funext t
      have hv0 : (0 : Fin 4).val = 0 := rfl
      have hv1 : (1 : Fin 4).val = 1 := rfl
      have hv2 : (2 : Fin 4).val = 2 := rfl
      have hv3 : (3 : Fin 4).val = 3 := rfl
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> decide) with
        rfl | rfl | rfl | rfl
      · have ha1 := hat1 0; have ha2 := hat2 0; dsimp only at e0 ha1 ha2; rw [hv0] at ha1 ha2; omega
      · have ha1 := hat1 1; have ha2 := hat2 1; dsimp only at e1 ha1 ha2; rw [hv1] at ha1 ha2; omega
      · have ha1 := hat1 2; have ha2 := hat2 2; dsimp only at e2 ha1 ha2; rw [hv2] at ha1 ha2; omega
      · have ha1 := hat1 3; have ha2 := hat2 3; dsimp only at e3 ha1 ha2; rw [hv3] at ha1 ha2; omega
    apply DFunLike.coe_injective
    rw [hfill1, hfill2, hσ1.1.2, hσ2.1.2, hidx]
  · intro t ht
    rcases t with ⟨i0, i1, i2, i3⟩
    simp only [mem_filter, mem_product, mem_range] at ht
    let idx : Fin 4 → ℕ := fun r => match r with
      | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1 | ⟨2, _⟩ => i2 | ⟨3, _⟩ => i3
    have hmono : Monotone idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [idx] <;>
        first | omega | (exfalso; exact absurd hab (by decide))
    have hslots : ∀ r : Fin 4, idx r ∈ slotsK m g (m (π r)) := by
      intro r
      rw [hs, mem_range]
      fin_cases r <;> simp only [idx]
      · exact ht.1.1
      · exact ht.1.2.1
      · exact ht.1.2.2.1
      · exact ht.1.2.2.2
    obtain ⟨τ, hτE, hτg, hτat, hτord, _⟩ := insertK hm_inj hm_low h hg π hmono hslots
    refine ⟨τ, mem_filter.mpr ⟨mem_filter.mpr ⟨hτE, hτg⟩, hτord⟩, ?_⟩
    have h0 := hτat 0; have h1 := hτat 1; have h2 := hτat 2; have h3 := hτat 3
    simp only [idx] at h0 h1 h2 h3
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

private lemma card_fiber_perm3_ge {m : Fin 3 → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin 3, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    {s : Fin 3 → ℕ} (hs : ∀ r : Fin 3, slotsK m g (m r) = range (s r))
    (π : Perm (Fin 3)) (p0 p1 p2 : ℕ) :
    (((E.filter fun σ => restK m σ = g).filter
      fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter
      fun σ => p0 + 1 ≤ σ (m (π 0)) ∧ p1 + 2 ≤ σ (m (π 1)) ∧ p2 + 3 ≤ σ (m (π 2))).card =
    c3ge (s (π 0)) (s (π 1)) (s (π 2)) p0 p1 p2 := by
  rw [← card_mono_triples]
  refine card_bij
    (fun σ _ => (σ (m (π 0)) - 1, σ (m (π 1)) - 2, σ (m (π 2)) - 3))
    ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter] at hσ
    obtain ⟨hmono, hslots, hat, _, _⟩ := recoverK hm_inj hm_low h hσ.1.1.1 π hσ.1.2
    have h0 := hat 0; have h1 := hat 1; have h2 := hat 2
    have hs0 := hslots 0; have hs1 := hslots 1; have hs2 := hslots 2
    rw [hσ.1.1.2, hs] at hs0 hs1 hs2
    simp only [mem_range] at hs0 hs1 hs2
    have hm01 := hmono (show (0 : Fin 3) ≤ 1 by decide)
    have hm12 := hmono (show (1 : Fin 3) ≤ 2 by decide)
    dsimp only at h0 h1 h2 hs0 hs1 hs2 hm01 hm12
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩
  · intro σ1 hσ1 σ2 hσ2 heq
    simp only [mem_filter] at hσ1 hσ2
    obtain ⟨_, _, hat1, hfill1, _⟩ := recoverK hm_inj hm_low h hσ1.1.1.1 π hσ1.1.2
    obtain ⟨_, _, hat2, hfill2, _⟩ := recoverK hm_inj hm_low h hσ2.1.1.1 π hσ2.1.2
    have e0 := congrArg Prod.fst heq
    have e1 := congrArg (fun x => x.2.1) heq
    have e2 := congrArg (fun x => x.2.2) heq
    have hidx : (fun t : Fin 3 =>
        ((univ.filter fun w : P => σ1 w ≤ σ1 (m (π t))) \ univ.image m).card) =
        (fun t : Fin 3 =>
        ((univ.filter fun w : P => σ2 w ≤ σ2 (m (π t))) \ univ.image m).card) := by
      funext t
      have hv0 : (0 : Fin 3).val = 0 := rfl
      have hv1 : (1 : Fin 3).val = 1 := rfl
      have hv2 : (2 : Fin 3).val = 2 := rfl
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by fin_cases t <;> decide) with rfl | rfl | rfl
      · have ha1 := hat1 0; have ha2 := hat2 0; dsimp only at e0 ha1 ha2; rw [hv0] at ha1 ha2; omega
      · have ha1 := hat1 1; have ha2 := hat2 1; dsimp only at e1 ha1 ha2; rw [hv1] at ha1 ha2; omega
      · have ha1 := hat1 2; have ha2 := hat2 2; dsimp only at e2 ha1 ha2; rw [hv2] at ha1 ha2; omega
    apply DFunLike.coe_injective
    rw [hfill1, hfill2, hσ1.1.1.2, hσ2.1.1.2, hidx]
  · intro t ht
    rcases t with ⟨i0, i1, i2⟩
    simp only [mem_filter, mem_product, mem_range] at ht
    let idx : Fin 3 → ℕ := fun r => match r with
      | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1 | ⟨2, _⟩ => i2
    have hmono : Monotone idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [idx] <;>
        first | omega | (exfalso; exact absurd hab (by decide))
    have hslots : ∀ r : Fin 3, idx r ∈ slotsK m g (m (π r)) := by
      intro r
      rw [hs, mem_range]
      fin_cases r <;> simp only [idx]
      · exact ht.1.1
      · exact ht.1.2.1
      · exact ht.1.2.2
    obtain ⟨τ, hτE, hτg, hτat, hτord, _⟩ := insertK hm_inj hm_low h hg π hmono hslots
    have h0 := hτat 0; have h1 := hτat 1; have h2 := hτat 2
    simp only [idx] at h0 h1 h2
    refine ⟨τ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hτE, hτg⟩,
      hτord⟩, by omega, by omega, by omega⟩, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

private lemma fiber3_counts {m : Fin 3 → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin 3, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    {s : Fin 3 → ℕ} (hs : ∀ r : Fin 3, slotsK m g (m r) = range (s r)) :
    let Sg := E.filter fun σ => restK m σ = g
    Sg.card = tot3 (s 0) (s 1) (s 2) ∧
    votes Sg (m 0) (m 1) = vxy3 (s 0) (s 1) (s 2) ∧
    votes Sg (m 1) (m 2) = vyz3 (s 0) (s 1) (s 2) := by
  intro Sg
  have hsub : Sg ⊆ E := filter_subset _ _
  have hperm (π : Perm (Fin 3)) :
      (Sg.filter fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).card =
      c3 (s (π 0)) (s (π 1)) (s (π 2)) := by
    have hge := card_fiber_perm3_ge hm_inj hm_low h hg hs π 0 0 0
    have heq : ((Sg.filter fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter
        fun σ => 0 + 1 ≤ σ (m (π 0)) ∧ 0 + 2 ≤ σ (m (π 1)) ∧ 0 + 3 ≤ σ (m (π 2))) =
        Sg.filter fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2)) := by
      refine filter_true_of_mem fun σ hσ => ?_
      simp only [mem_filter, Sg] at hσ
      obtain ⟨_, _, hat, _, _⟩ := recoverK hm_inj hm_low h hσ.1.1 π hσ.2
      have h0 := hat 0; have h1 := hat 1; have h2 := hat 2
      exact ⟨by omega, by omega, by omega⟩
    rw [heq] at hge
    exact hge
  refine ⟨?_, ?_, ?_⟩
  · have ht := fiber_perm_partition hm_inj h Sg hsub (fun _ => True)
    simp only [filter_true] at ht
    rw [ht]
    simp_rw [hperm]
    exact sum_perm3 (fun t => c3 (s t.1) (s t.2.1) (s t.2.2))
  · unfold votes
    rw [fiber_perm_partition hm_inj h Sg hsub (fun σ => σ (m 0) < σ (m 1))]
    have hterm (π : Perm (Fin 3)) :
        ((Sg.filter fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter
          fun σ => σ (m 0) < σ (m 1)).card =
        if (π 0, π 1, π 2) = (0, 1, 2) ∨ (π 0, π 1, π 2) = (0, 2, 1) ∨ (π 0, π 1, π 2) = (2, 0, 1)
        then c3 (s (π 0)) (s (π 1)) (s (π 2)) else 0 := by
      split_ifs with hcond
      · have hlt : π.symm 0 < π.symm 1 := (perm3_lt_01 π).mpr hcond
        rw [filter_true_of_mem, hperm]
        intro σ hσ
        have hord := (mem_filter.mp hσ).2 (π.symm 0) (π.symm 1) hlt
        simpa using hord
      · have hlt : ¬ π.symm 0 < π.symm 1 := fun h => hcond ((perm3_lt_01 π).mp h)
        rw [filter_false_of_mem, card_empty]
        intro σ hσ
        have hgt : π.symm 1 < π.symm 0 :=
          lt_of_le_of_ne (not_lt.mp hlt) (π.symm.injective.ne (by decide))
        have hord := (mem_filter.mp hσ).2 (π.symm 1) (π.symm 0) hgt
        simp only [Equiv.apply_symm_apply] at hord
        omega
    simp_rw [hterm]
    rw [sum_perm3 (fun t => if t = (0, 1, 2) ∨ t = (0, 2, 1) ∨ t = (2, 0, 1)
      then c3 (s t.1) (s t.2.1) (s t.2.2) else 0)]
    simp [vxy3]
  · unfold votes
    rw [fiber_perm_partition hm_inj h Sg hsub (fun σ => σ (m 1) < σ (m 2))]
    have hterm (π : Perm (Fin 3)) :
        ((Sg.filter fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter
          fun σ => σ (m 1) < σ (m 2)).card =
        if (π 0, π 1, π 2) = (0, 1, 2) ∨ (π 0, π 1, π 2) = (1, 0, 2) ∨ (π 0, π 1, π 2) = (1, 2, 0)
        then c3 (s (π 0)) (s (π 1)) (s (π 2)) else 0 := by
      split_ifs with hcond
      · have hlt : π.symm 1 < π.symm 2 := (perm3_lt_12 π).mpr hcond
        rw [filter_true_of_mem, hperm]
        intro σ hσ
        have hord := (mem_filter.mp hσ).2 (π.symm 1) (π.symm 2) hlt
        simpa using hord
      · have hlt : ¬ π.symm 1 < π.symm 2 := fun h => hcond ((perm3_lt_12 π).mp h)
        rw [filter_false_of_mem, card_empty]
        intro σ hσ
        have hgt : π.symm 2 < π.symm 1 :=
          lt_of_le_of_ne (not_lt.mp hlt) (π.symm.injective.ne (by decide))
        have hord := (mem_filter.mp hσ).2 (π.symm 2) (π.symm 1) hgt
        simp only [Equiv.apply_symm_apply] at hord
        omega
    simp_rw [hterm]
    rw [sum_perm3 (fun t => if t = (0, 1, 2) ∨ t = (1, 0, 2) ∨ t = (1, 2, 0)
      then c3 (s t.1) (s t.2.1) (s t.2.2) else 0)]
    simp [vyz3]

private lemma fiber3_vwz {m : Fin 3 → P} (hm_inj : Injective m)
    (hm_low : ∀ r : Fin 3, low (m r))
    {E : Finset (P →o ℕ)} (h : Full E) {g : P → ℕ} (hg : g ∈ E.image (restK m))
    {s : Fin 3 → ℕ} (hs : ∀ r : Fin 3, slotsK m g (m r) = range (s r))
    (hs2 : s 2 ≤ 5) {w : P} (hw : w ∉ univ.image m) :
    votes (E.filter fun σ => restK m σ = g) w (m 2) =
      vwz3 (s 0) (s 1) (s 2) (min (g w) 6) := by
  let Sg := E.filter fun σ => restK m σ = g
  let p := min (g w) 6
  unfold votes
  change (Sg.filter fun σ => σ w < σ (m 2)).card = _
  rw [fiber_perm_partition hm_inj h Sg (filter_subset _ _) (fun σ => σ w < σ (m 2))]
  have hterm (π : Perm (Fin 3)) :
      ((Sg.filter fun σ => ∀ t1 t2 : Fin 3, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter
        fun σ => σ w < σ (m 2)).card =
      c3ge (s (π 0)) (s (π 1)) (s (π 2))
        (if π 0 = 2 then p else 0) (if π 1 = 2 then p else 0) (if π 2 = 2 then p else 0) := by
    rw [← card_fiber_perm3_ge hm_inj hm_low h hg hs π]
    congr 1
    refine filter_congr fun σ hσ => ?_
    simp only [mem_filter, Sg] at hσ
    obtain ⟨_, hslots, hat, _, hoff⟩ := recoverK hm_inj hm_low h hσ.1.1 π hσ.2
    have h0 := hat 0; have h1 := hat 1; have h2 := hat 2
    have hpos_iff (t : Fin 3) (ht : π t = 2) :
        σ w < σ (m 2) ↔ p + (t.1 + 1) ≤ σ (m (π t)) := by
      have hlt := hoff t w hw
      rw [hσ.1.2] at hlt
      have hst := hslots t
      rw [hσ.1.2, hs, mem_range] at hst
      have hspt : s (π t) ≤ 5 := by rw [ht]; exact hs2
      have ht_hat := hat t
      rw [← ht, hlt]
      dsimp only [p] at hlt hst ht_hat ⊢
      omega
    dsimp only at h0 h1 h2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    generalize hk : π.symm 2 = k
    have hk2 : π k = 2 := by rw [← hk]; exact π.apply_symm_apply 2
    fin_cases k
    · change π 0 = 2 at hk2
      have hne1 : π 1 ≠ 2 := fun h1' =>
        absurd (π.injective (h1'.trans hk2.symm)) (by decide)
      have hne2 : π 2 ≠ 2 := fun h2' =>
        absurd (π.injective (h2'.trans hk2.symm)) (by decide)
      rw [if_pos hk2, if_neg hne1, if_neg hne2, hpos_iff 0 hk2]
      simp only [Fin.val_zero]
      constructor <;> intro h' <;> omega
    · change π 1 = 2 at hk2
      have hne0 : π 0 ≠ 2 := fun h0' =>
        absurd (π.injective (h0'.trans hk2.symm)) (by decide)
      have hne2 : π 2 ≠ 2 := fun h2' =>
        absurd (π.injective (h2'.trans hk2.symm)) (by decide)
      rw [if_neg hne0, if_pos hk2, if_neg hne2, hpos_iff 1 hk2]
      simp only [Fin.val_one]
      constructor <;> intro h' <;> omega
    · change π 2 = 2 at hk2
      have hne0 : π 0 ≠ 2 := fun h0' =>
        absurd (π.injective (h0'.trans hk2.symm)) (by decide)
      have hne1 : π 1 ≠ 2 := fun h1' =>
        absurd (π.injective (h1'.trans hk2.symm)) (by decide)
      rw [if_neg hne0, if_neg hne1, if_pos hk2, hpos_iff 2 hk2]
      simp only [Fin.val_two]
      constructor <;> intro h' <;> omega
  simp_rw [hterm]
  rw [sum_perm3 (fun t => c3ge (s t.1) (s t.2.1) (s t.2.2)
    (if t.1 = 2 then p else 0) (if t.2.1 = 2 then p else 0) (if t.2.2 = 2 then p else 0))]
  simp [vwz3, p]

/- ## Section 5: Closing the three cases -/

private lemma case_ge_four {E : Finset (P →o ℕ)} (h : Full E) (hbad : ¬ Balanced E)
    (hthin : ∀ x : P, low x → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M : Finset P) (hM : ∀ x ∈ M, low x) (h4 : 4 ≤ M.card) : False := by
  obtain ⟨m0, hm0M, hm0max⟩ := exists_succ_max h hbad M (card_pos.mp (by omega))
  let M1 := M.erase m0
  have hM1c : 3 ≤ M1.card := by rw [card_erase_of_mem hm0M]; omega
  obtain ⟨m1, hm1M1, hm1max⟩ := exists_succ_max h hbad M1 (card_pos.mp (by omega))
  let M2 := M1.erase m1
  have hM2c : 2 ≤ M2.card := by rw [card_erase_of_mem hm1M1]; omega
  obtain ⟨m2, hm2M2, hm2max⟩ := exists_succ_max h hbad M2 (card_pos.mp (by omega))
  let M3 := M2.erase m2
  have hM3c : 1 ≤ M3.card := by rw [card_erase_of_mem hm2M2]; omega
  obtain ⟨m3, hm3M3⟩ := card_pos.mp (by omega : 0 < M3.card)
  have hne01 : m1 ≠ m0 := (mem_erase.mp hm1M1).1
  have hm1M : m1 ∈ M := (mem_erase.mp hm1M1).2
  have hne12 : m2 ≠ m1 := (mem_erase.mp hm2M2).1
  have hm2M1 : m2 ∈ M1 := (mem_erase.mp hm2M2).2
  have hne02 : m2 ≠ m0 := (mem_erase.mp hm2M1).1
  have hm2M : m2 ∈ M := (mem_erase.mp hm2M1).2
  have hne23 : m3 ≠ m2 := (mem_erase.mp hm3M3).1
  have hm3M2 : m3 ∈ M2 := (mem_erase.mp hm3M3).2
  have hne13 : m3 ≠ m1 := (mem_erase.mp hm3M2).1
  have hm3M1 : m3 ∈ M1 := (mem_erase.mp hm3M2).2
  have hne03 : m3 ≠ m0 := (mem_erase.mp hm3M1).1
  have hm3M : m3 ∈ M := (mem_erase.mp hm3M1).2
  let m : Fin 4 → P := fun i => match i with
    | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2 | ⟨3, _⟩ => m3
  have hm_inj : Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [m] at hij <;>
      simp_all [hne01.symm, hne02.symm, hne12.symm, hne13.symm, hne23.symm]
  have hm_low : ∀ r : Fin 4, low (m r) := by
    intro r; fin_cases r
    · exact hM m0 hm0M
    · exact hM m1 hm1M
    · exact hM m2 hm2M
    · exact hM m3 hm3M
  have hv01 : 2 * E.card < 3 * votes E m0 m1 := hm0max m1 hm1M hne01
  have hv12 : 2 * E.card < 3 * votes E m1 m2 := hm1max m2 hm2M1 hne12
  have hv23 : 2 * E.card < 3 * votes E m2 m3 := hm2max m3 hm3M2 hne23
  let R := E.image (restK m)
  let Sg := fun g => E.filter fun σ => restK m σ = g
  have hfib (g : P → ℕ) (hg : g ∈ R) :
      3 * (votes (Sg g) m0 m1 + votes (Sg g) m1 m2 + votes (Sg g) m2 m3) ≤ 6 * (Sg g).card := by
    choose s hs1 _ hseq using fun r : Fin 4 => slotsK_eq_range hm_inj hm_low h hg r
    have hs4 : ∀ r : Fin 4, s r ≤ 4 := fun r =>
      slotsK_le_eight_sub hm_inj hm_low hthin h hg r (hs1 r) (hseq r)
    have hsub : Sg g ⊆ E := filter_subset _ _
    have hs_eq4 (r : Fin 4) : s r = s4 (s 0) (s 1) (s 2) (s 3) r := by
      fin_cases r <;> rfl
    have htot : (Sg g).card = tot4 (s 0) (s 1) (s 2) (s 3) := by
      have ht := fiber_perm_partition hm_inj h (Sg g) hsub (fun _ => True)
      simp only [filter_true] at ht
      rw [ht]
      have hterm (π : Perm (Fin 4)) :
          ((Sg g).filter fun σ => ∀ t1 t2 : Fin 4, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).card =
          evalPerm4 (s 0) (s 1) (s 2) (s 3) (π 0, π 1, π 2, π 3) := by
        rw [card_fiber_perm4 hm_inj hm_low h hg hseq π]
        unfold evalPerm4
        simp only [← hs_eq4]
      simp_rw [hterm]
      exact sum_perm4 (evalPerm4 (s 0) (s 1) (s 2) (s 3))
    have hpair (u v : Fin 4) (huv : u ≠ v) :
        votes (Sg g) (m u) (m v) = v4 (s 0) (s 1) (s 2) (s 3) u v := by
      unfold votes
      rw [fiber_perm_partition hm_inj h (Sg g) hsub (fun σ => σ (m u) < σ (m v))]
      have hterm (π : Perm (Fin 4)) :
          (((Sg g).filter fun σ => ∀ t1 t2 : Fin 4, t1 < t2 → σ (m (π t1)) < σ (m (π t2))).filter
            fun σ => σ (m u) < σ (m v)).card =
          if prec4 u v (π 0, π 1, π 2, π 3) = true
          then evalPerm4 (s 0) (s 1) (s 2) (s 3) (π 0, π 1, π 2, π 3) else 0 := by
        split_ifs with hcond
        · have hlt : π.symm u < π.symm v := (prec4_iff_symm_lt π huv).mp hcond
          rw [filter_true_of_mem, card_fiber_perm4 hm_inj hm_low h hg hseq π]
          · unfold evalPerm4; simp only [← hs_eq4]
          · intro σ hσ
            have hord := (mem_filter.mp hσ).2 (π.symm u) (π.symm v) hlt
            simpa using hord
        · have hlt : ¬ π.symm u < π.symm v := fun h => hcond ((prec4_iff_symm_lt π huv).mpr h)
          rw [filter_false_of_mem, card_empty]
          intro σ hσ
          have hgt : π.symm v < π.symm u :=
            lt_of_le_of_ne (not_lt.mp hlt) (π.symm.injective.ne huv.symm)
          have hord := (mem_filter.mp hσ).2 (π.symm v) (π.symm u) hgt
          simp only [Equiv.apply_symm_apply] at hord
          omega
      simp_rw [hterm]
      exact sum_perm4_filter (prec4 u v) (evalPerm4 (s 0) (s 1) (s 2) (s 3))
    rw [htot]
    change 3 * (votes (Sg g) (m 0) (m 1) + votes (Sg g) (m 1) (m 2) + votes (Sg g) (m 2) (m 3)) ≤ _
    rw [hpair 0 1 (by decide), hpair 1 2 (by decide), hpair 2 3 (by decide)]
    exact cert_k4 (hs1 0) (hs4 0) (hs1 1) (hs4 1) (hs1 2) (hs4 2) (hs1 3) (hs4 3)
  have hsum := sum_le_sum hfib
  have hadd (w : (P →o ℕ) → ℕ) : ∑ g ∈ R, ∑ σ ∈ Sg g, w σ = ∑ σ ∈ E, w σ :=
    sum_fiberwise_of_maps_to (fun σ hσ => mem_image_of_mem _ hσ) w
  have hcard : ∑ g ∈ R, (Sg g).card = E.card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using hadd (fun _ => 1)
  have hvote (u v : P) : ∑ g ∈ R, votes (Sg g) u v = votes E u v := by
    simpa only [votes, ← sum_filter, sum_const, smul_eq_mul, mul_one] using
      hadd (fun σ => if σ u < σ v then 1 else 0)
  simp only [← mul_sum, sum_add_distrib, hvote, hcard] at hsum
  omega

omit [Fintype P] in
private lemma exists_min_le (w : P) : ∃ u : P, low u ∧ u ≤ w := by
  obtain ⟨u, hu, hmin⟩ := (Set.toFinite (Set.Iic w)).exists_minimal ⟨w, le_rfl⟩
  exact ⟨u, fun z hz => hz.not_ge (hmin (hz.le.trans hu) hz.le), hu⟩

private lemma case_three {E : Finset (P →o ℕ)} (h : Full E) (hbad : ¬ Balanced E)
    (hthin : ∀ x : P, low x → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M : Finset P) (hM_iff : ∀ x : P, x ∈ M ↔ low x) (h3 : M.card = 3) : False := by
  obtain ⟨m0, hm0M, hm0max⟩ := exists_succ_max h hbad M (card_pos.mp (by omega))
  let M1 := M.erase m0
  have hM1c : M1.card = 2 := by rw [card_erase_of_mem hm0M]; omega
  obtain ⟨m1, hm1M1, hm1max⟩ := exists_succ_max h hbad M1 (card_pos.mp (by omega))
  let M2 := M1.erase m1
  have hM2c : M2.card = 1 := by rw [card_erase_of_mem hm1M1]; omega
  obtain ⟨m2, hm2M2⟩ := card_pos.mp (by omega : 0 < M2.card)
  have hne01 : m1 ≠ m0 := (mem_erase.mp hm1M1).1
  have hm1M : m1 ∈ M := (mem_erase.mp hm1M1).2
  have hne12 : m2 ≠ m1 := (mem_erase.mp hm2M2).1
  have hm2M1 : m2 ∈ M1 := (mem_erase.mp hm2M2).2
  have hne02 : m2 ≠ m0 := (mem_erase.mp hm2M1).1
  have hm2M : m2 ∈ M := (mem_erase.mp hm2M1).2
  let m : Fin 3 → P := fun i => match i with
    | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2
  have hm_inj : Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [m] at hij <;>
      simp_all [hne01.symm, hne12.symm]
  have hm_low : ∀ r : Fin 3, low (m r) := by
    intro r; fin_cases r
    · exact (hM_iff m0).mp hm0M
    · exact (hM_iff m1).mp hm1M
    · exact (hM_iff m2).mp hm2M
  have hM_eq : univ.image m = M := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r, _, rfl⟩ := mem_image.mp hx
      exact (hM_iff _).mpr (hm_low r)
    · rw [card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin, h3]
  have hv01 : 2 * E.card < 3 * votes E m0 m1 := hm0max m1 hm1M hne01
  have hv12 : 2 * E.card < 3 * votes E m1 m2 := hm1max m2 hm2M1 hne12
  let R := E.image (restK m)
  let Sg := fun g => E.filter fun σ => restK m σ = g
  have hadd (w : (P →o ℕ) → ℕ) : ∑ g ∈ R, ∑ σ ∈ Sg g, w σ = ∑ σ ∈ E, w σ :=
    sum_fiberwise_of_maps_to (fun σ hσ => mem_image_of_mem _ hσ) w
  have hcard : ∑ g ∈ R, (Sg g).card = E.card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using hadd (fun _ => 1)
  have hvote (u v : P) : ∑ g ∈ R, votes (Sg g) u v = votes E u v := by
    simpa only [votes, ← sum_filter, sum_const, smul_eq_mul, mul_one] using
      hadd (fun σ => if σ u < σ v then 1 else 0)
  have hmin1 (g : P → ℕ) (hg : g ∈ R) {s : Fin 3 → ℕ}
      (hs1 : ∀ r, 1 ≤ s r) (hseq : ∀ r, slotsK m g (m r) = range (s r)) :
      s 0 = 1 ∨ s 1 = 1 ∨ s 2 = 1 := by
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hg
    by_cases hcard3 : Nat.card P ≤ 3
    · have hs0le : s 0 ≤ Nat.card P - 3 + 1 := by
        have hsub : range (s 0) ⊆ range (Nat.card P - 3 + 1) := by
          rw [← hseq 0]; exact filter_subset _ _
        simpa using card_le_card hsub
      left; have := hs1 0; omega
    · have h1mem : 1 ∈ Icc 1 (Nat.card P - 3) := mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← restK_image hm_inj h hσ] at h1mem
      obtain ⟨w, hw, hgw⟩ := mem_image.mp h1mem
      have hw_out : w ∉ univ.image m := (mem_sdiff.mp hw).2
      obtain ⟨u, hu_low, huw⟩ := exists_min_le w
      have huM : u ∈ univ.image m := hM_eq.symm ▸ (hM_iff u).mpr hu_low
      obtain ⟨r, _, rfl⟩ := mem_image.mp huM
      have hlt : m r < w := lt_of_le_of_ne huw (fun he => hw_out (he ▸ huM))
      have hns : 1 ∉ slotsK m (restK m σ) (m r) := by
        intro hmem
        have := (mem_filter.mp hmem).2 w hlt
        omega
      rw [hseq r, mem_range] at hns
      have hsr : s r = 1 := by have := hs1 r; omega
      fin_cases r
      · exact Or.inl hsr
      · exact Or.inr (Or.inl hsr)
      · exact Or.inr (Or.inr hsr)
  let Sz := univ.filter fun w : P =>
    w ∉ univ.image m ∧ ¬ m 2 ≤ w ∧ ¬ w ≤ m 2
  have hSz_le4 : Sz.card ≤ 4 := by
    let U := (univ.image m).erase (m 2)
    let I := univ.filter fun w : P => ¬ m 2 ≤ w ∧ ¬ w ≤ m 2
    have hdisj : Disjoint Sz U := disjoint_left.mpr fun w hw1 hw2 =>
      (mem_filter.mp hw1).2.1 (mem_erase.mp hw2).2
    have hsub : Sz ∪ U ⊆ I := by
      intro w hw
      rcases mem_union.mp hw with hw1 | hw2
      · obtain ⟨_, _, h1, h2⟩ := mem_filter.mp hw1
        exact mem_filter.mpr ⟨mem_univ w, h1, h2⟩
      · obtain ⟨hne, hmem⟩ := mem_erase.mp hw2
        obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
        exact mem_filter.mpr ⟨mem_univ _,
          fun hle => hm_low j (m 2) (lt_of_le_of_ne hle hne.symm),
          fun hle => hm_low 2 (m j) (lt_of_le_of_ne hle hne)⟩
    have hUcard : U.card = 2 := by
      rw [card_erase_of_mem (mem_image_of_mem m (mem_univ 2)),
          card_image_of_injective _ hm_inj, card_univ, Fintype.card_fin]
    have hIcard : I.card ≤ 6 := by
      have h6 := hthin (m 2) (hm_low 2)
      have hcoe : (↑I : Set P) = {y : P | ¬ m 2 ≤ y ∧ ¬ y ≤ m 2} := by ext w; simp [I]
      rwa [← hcoe, Set.ncard_coe_finset] at h6
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hUcard] at this
    omega
  by_cases hSz3 : Sz.card ≤ 3
  · -- Subcase 2a: |S_z| ≤ 3, so c ≤ 4 on every fiber
    have hfib (g : P → ℕ) (hg : g ∈ R) :
        3 * (votes (Sg g) m0 m1 + votes (Sg g) m1 m2) ≤ 4 * (Sg g).card := by
      choose s hs1 _ hseq using fun r : Fin 3 => slotsK_eq_range hm_inj hm_low h hg r
      have hs5 : ∀ r : Fin 3, s r ≤ 5 := fun r =>
        slotsK_le_eight_sub hm_inj hm_low hthin h hg r (hs1 r) (hseq r)
      have hs2 : s 2 ≤ 4 := by
        have := slotsK_le_inc_outside hm_inj hm_low h hg 2 (hs1 2) (hseq 2)
        dsimp only [Sz] at hSz3
        omega
      obtain ⟨htot, hvxy, hvyz⟩ := fiber3_counts hm_inj hm_low h hg hseq
      change 3 * (votes (Sg g) (m 0) (m 1) + votes (Sg g) (m 1) (m 2)) ≤ 4 * (Sg g).card
      rw [htot, hvxy, hvyz]
      exact cert_k3_small (hs1 0) (hs5 0) (hs1 1) (hs5 1) (hs1 2) hs2 (hmin1 g hg hs1 hseq)
    have hsum := sum_le_sum hfib
    simp only [← mul_sum, sum_add_distrib, hvote, hcard] at hsum
    omega
  · -- Subcase 2b: |S_z| = 4
    have hSz4 : Sz.card = 4 := by omega
    obtain ⟨w0, hw0Sz, hw0max⟩ := exists_succ_max h hbad Sz (card_pos.mp (by omega))
    have hw0_out : w0 ∉ univ.image m := (mem_filter.mp hw0Sz).2.1
    have hw0_n2 : ¬ m 2 ≤ w0 := (mem_filter.mp hw0Sz).2.2.1
    have hw0_above : m 0 < w0 ∨ m 1 < w0 := by
      obtain ⟨u, hu_low, huw0⟩ := exists_min_le w0
      have huM : u ∈ univ.image m := hM_eq.symm ▸ (hM_iff u).mpr hu_low
      obtain ⟨r, _, rfl⟩ := mem_image.mp huM
      have hlt : m r < w0 := lt_of_le_of_ne huw0 (fun he => hw0_out (he ▸ huM))
      fin_cases r
      · exact Or.inl hlt
      · exact Or.inr hlt
      · exact absurd hlt.le hw0_n2
    -- First show 3 * votes E w0 m2 < E.card
    have hvw0z_le : 3 * votes E w0 m2 ≤ 2 * E.card := by
      have hfib (g : P → ℕ) (hg : g ∈ R) : 3 * votes (Sg g) w0 m2 ≤ 2 * (Sg g).card := by
        choose s hs1 _ hseq using fun r : Fin 3 => slotsK_eq_range hm_inj hm_low h hg r
        have hs5 : ∀ r : Fin 3, s r ≤ 5 := fun r =>
          slotsK_le_eight_sub hm_inj hm_low hthin h hg r (hs1 r) (hseq r)
        obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hg
        have hgw1 : 1 ≤ restK m σ w0 := (restK_bounds hm_inj h hσ hw0_out).1
        have hp1 : 1 ≤ min (restK m σ w0) 6 := le_min hgw1 (by decide)
        have hp6 : min (restK m σ w0) 6 ≤ 6 := min_le_right _ _
        have hlo : min (s 0) (s 1) ≤ min (restK m σ w0) 6 := by
          rcases hw0_above with h0 | h1
          · have := slotsK_le_of_lt m (restK m σ) 0 (hs1 0) (hseq 0) h0
            have := hs5 0
            omega
          · have := slotsK_le_of_lt m (restK m σ) 1 (hs1 1) (hseq 1) h1
            have := hs5 1
            omega
        obtain ⟨htot, _, _⟩ := fiber3_counts hm_inj hm_low h hg hseq
        have hvwz := fiber3_vwz hm_inj hm_low h hg hseq (hs5 2) hw0_out
        change 3 * votes (Sg (restK m σ)) w0 (m 2) ≤ 2 * (Sg (restK m σ)).card
        rw [htot, hvwz]
        exact cert_vwz_le (hs1 0) (hs5 0) (hs1 1) (hs5 1) (hs1 2) (hs5 2) hp1 hp6
          (hmin1 (restK m σ) hg hs1 hseq) hlo
      have hsum := sum_le_sum hfib
      simp only [← mul_sum, hvote, hcard] at hsum
      exact hsum
    have hvw0z_lt : 3 * votes E w0 m2 < E.card := by
      by_contra hge
      push Not at hge
      exact hbad ⟨w0, m2, hge, hvw0z_le⟩
    -- Now analyze the 3 other elements Sz' = Sz.erase w0
    let Sz' := Sz.erase w0
    have hSz'c : Sz'.card = 3 := by rw [card_erase_of_mem hw0Sz, hSz4]
    have hSz'_sum_gt : 6 * E.card < 3 * ∑ w ∈ Sz', votes E w0 w := by
      have h1 : ∀ w ∈ Sz', 2 * E.card + 1 ≤ 3 * votes E w0 w := fun w hw => by
        obtain ⟨hne, hwSz⟩ := mem_erase.mp hw
        exact hw0max w hwSz hne
      have hsum := sum_le_sum h1
      rw [sum_const, hSz'c, smul_eq_mul, ← mul_sum] at hsum
      omega
    -- Fiberwise bound on ∑ w ∈ Sz', votes (Sg g) w0 w
    have hSz'_fib (g : P → ℕ) (hg : g ∈ R) {s2 : ℕ} (hs2_1 : 1 ≤ s2)
        (hs2_5 : s2 ≤ 5) (hs2_eq : slotsK m g (m 2) = range s2) :
        3 * (∑ w ∈ Sz', votes (Sg g) w0 w) + 3 * min (min (g w0) 6) s2 * (Sg g).card ≤
          12 * (Sg g).card := by
      obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.mp hg
      let g := restK m σ₀
      let p0 := min (g w0) 6
      let kbef := (Sz'.filter fun w => g w < g w0).card
      have hv_w (w : P) (hw : w ∈ Sz') :
          votes (Sg g) w0 w = if g w0 < g w then (Sg g).card else 0 := by
        have hw_out : w ∉ univ.image m :=
          (mem_filter.mp (mem_erase.mp hw).2).2.1
        unfold votes
        split_ifs with hlt
        · rw [filter_true_of_mem]
          intro σ hσ
          obtain ⟨hσE, hσg⟩ := mem_filter.mp hσ
          exact (restK_lt_iff m h hσE hw0_out hw_out).mp (by rw [hσg]; exact hlt)
        · rw [filter_false_of_mem, card_empty]
          intro σ hσ
          obtain ⟨hσE, hσg⟩ := mem_filter.mp hσ
          intro hlt'
          have := (restK_lt_iff m h hσE hw0_out hw_out).mpr hlt'
          rw [hσg] at this
          exact hlt this
      have hsum_v : ∑ w ∈ Sz', votes (Sg g) w0 w =
          (Sz'.filter fun w => g w0 < g w).card * (Sg g).card := by
        rw [sum_congr rfl hv_w, ← sum_filter, sum_const, smul_eq_mul]
      have hpart : (Sz'.filter fun w => g w0 < g w).card + kbef = 3 := by
        have heq : Sz'.filter (fun w => g w < g w0) = Sz'.filter (fun w => ¬ g w0 < g w) := by
          refine filter_congr fun w hw => ?_
          have hne : w ≠ w0 := (mem_erase.mp hw).1
          have hw_out : w ∉ univ.image m :=
            (mem_filter.mp (mem_erase.mp hw).2).2.1
          have hgne : g w ≠ g w0 := (restK_injOn m h hσ₀).ne
            (mem_sdiff.mpr ⟨mem_univ w, hw_out⟩)
            (mem_sdiff.mpr ⟨mem_univ w0, hw0_out⟩) hne
          omega
        dsimp only [kbef]
        rw [heq, card_filter_add_card_filter_not, hSz'c]
      -- Lower bound: min p0 s2 - 1 ≤ kbef
      have hkbef_ge : min p0 s2 - 1 ≤ kbef := by
        have hmin_eq : min p0 s2 = min (g w0) s2 := by dsimp only [p0]; omega
        have hgw_ub : g w0 ≤ Nat.card P - 3 := (restK_bounds hm_inj h hσ₀ hw0_out).2
        have hmem_s2 : s2 - 1 ∈ slotsK m g (m 2) := by rw [hs2_eq, mem_range]; omega
        have hbound2 : ∀ u : P, m 2 < u → s2 - 1 < g u := (mem_filter.mp hmem_s2).2
        have himg_sub : Icc 1 (min p0 s2 - 1) ⊆
            (Sz'.filter fun w => g w < g w0).image g := by
          intro t ht
          have ht_icc : t ∈ Icc 1 (Nat.card P - 3) := by
            rw [mem_Icc] at ht ⊢; omega
          rw [← restK_image hm_inj h hσ₀] at ht_icc
          obtain ⟨w, hw, hgw⟩ := mem_image.mp ht_icc
          have hw_out : w ∉ univ.image m := (mem_sdiff.mp hw).2
          have hlt_w0 : g w < g w0 := by rw [mem_Icc] at ht; dsimp only [p0, g] at *; omega
          have hlt_s2 : g w ≤ s2 - 1 := by rw [mem_Icc] at ht; dsimp only [p0, g] at *; omega
          have hne_w0 : w ≠ w0 := fun he => by rw [he] at hlt_w0; exact lt_irrefl _ hlt_w0
          have hne_m2 : w ≠ m 2 := fun he => hw_out (mem_image.mpr ⟨2, mem_univ 2, he.symm⟩)
          have hnot_lt : ¬ m 2 < w := fun hlt => by have := hbound2 w hlt; omega
          have hnot_le1 : ¬ m 2 ≤ w := fun hle => hnot_lt (lt_of_le_of_ne hle hne_m2.symm)
          have hnot_le2 : ¬ w ≤ m 2 := fun hle => hm_low 2 w (lt_of_le_of_ne hle hne_m2)
          have hwSz : w ∈ Sz := mem_filter.mpr ⟨mem_univ w, hw_out, hnot_le1, hnot_le2⟩
          exact mem_image.mpr ⟨w, mem_filter.mpr
            ⟨mem_erase.mpr ⟨hne_w0, hwSz⟩, hlt_w0⟩, hgw⟩
        have hle := (card_le_card himg_sub).trans card_image_le
        rw [Nat.card_Icc] at hle
        dsimp only [kbef]
        omega
      have hmin1_pos : 1 ≤ min p0 s2 := by
        have := (restK_bounds hm_inj h hσ₀ hw0_out).1
        dsimp only [p0, g]; omega
      rw [hsum_v]
      have hcoef : 3 * (Sz'.filter fun w => g w0 < g w).card + 3 * min p0 s2 ≤ 12 := by omega
      calc 3 * ((Sz'.filter fun w => g w0 < g w).card * (Sg g).card) +
              3 * min p0 s2 * (Sg g).card
          = (3 * (Sz'.filter fun w => g w0 < g w).card + 3 * min p0 s2) * (Sg g).card := by ring
        _ ≤ 12 * (Sg g).card := Nat.mul_le_mul_right _ hcoef
    -- Split on y < w0 (Subcase 3A) vs ¬ (y < w0) (Subcase 3B)
    by_cases hyw0 : m 1 < w0
    · -- Subcase 3A: y < w0 -> b ≤ p0, p0 ≠ c
      have hfib (g : P → ℕ) (hg : g ∈ R) :
          36 * votes (Sg g) m0 m1 + 30 * votes (Sg g) m1 m2 +
          3 * (∑ w ∈ Sz', votes (Sg g) w0 w) ≤
          45 * (Sg g).card + 15 * votes (Sg g) w0 m2 := by
        choose s hs1 _ hseq using fun r : Fin 3 => slotsK_eq_range hm_inj hm_low h hg r
        have hs5 : ∀ r : Fin 3, s r ≤ 5 := fun r =>
          slotsK_le_eight_sub hm_inj hm_low hthin h hg r (hs1 r) (hseq r)
        obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.mp hg
        let g := restK m σ₀
        let p0 := min (g w0) 6
        have hgw1 : 1 ≤ g w0 := (restK_bounds hm_inj h hσ₀ hw0_out).1
        have hp1 : 1 ≤ p0 := le_min hgw1 (by decide)
        have hp6 : p0 ≤ 6 := min_le_right _ _
        have hbp : s 1 ≤ p0 := by
          have := slotsK_le_of_lt m g 1 (hs1 1) (hseq 1) hyw0
          have := hs5 1
          dsimp only [p0]; omega
        have hpc : p0 ≠ s 2 := by
          have hne := slotsK_ne_of_inc hm_inj h hg 2 (hs1 2) (hseq 2) hw0_out
            (fun hlt => hw0_n2 hlt.le)
          have := hs5 2
          dsimp only [p0, g]; omega
        obtain ⟨htot, hvxy, hvyz⟩ := fiber3_counts hm_inj hm_low h hg hseq
        have hvwz := fiber3_vwz hm_inj hm_low h hg hseq (hs5 2) hw0_out
        have hcert := cert_3a (hs1 0) (hs5 0) (hs1 1) (hs5 1) (hs1 2) (hs5 2) hp1 hp6
          (hmin1 g hg hs1 hseq) hbp hpc
        have hsz := hSz'_fib g hg (hs1 2) (hs5 2) (hseq 2)
        change 36 * votes (Sg g) (m 0) (m 1) + 30 * votes (Sg g) (m 1) (m 2) +
            3 * (∑ w ∈ Sz', votes (Sg g) w0 w) ≤ 45 * (Sg g).card + 15 * votes (Sg g) w0 (m 2)
        rw [htot, hvxy, hvyz, hvwz]
        rw [htot] at hsz
        dsimp only [p0, g] at hcert hsz ⊢
        rw [add_mul] at hcert
        linarith
      have hsum := sum_le_sum hfib
      have hsum_sz : ∑ g ∈ R, ∑ w ∈ Sz', votes (Sg g) w0 w = ∑ w ∈ Sz', votes E w0 w := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ => hvote w0 w
      simp only [sum_add_distrib, ← mul_sum, hvote, hcard, hsum_sz] at hsum
      omega
    · -- Subcase 3B: ¬ (y < w0) -> x < w0, a ≤ p0, p0 ≠ b, p0 ≠ c
      have hxw0 : m 0 < w0 := hw0_above.resolve_right hyw0
      have hfib (g : P → ℕ) (hg : g ∈ R) :
          27 * votes (Sg g) m0 m1 + 45 * votes (Sg g) m1 m2 +
          3 * (∑ w ∈ Sz', votes (Sg g) w0 w) ≤
          48 * (Sg g).card + 18 * votes (Sg g) w0 m2 := by
        choose s hs1 _ hseq using fun r : Fin 3 => slotsK_eq_range hm_inj hm_low h hg r
        have hs5 : ∀ r : Fin 3, s r ≤ 5 := fun r =>
          slotsK_le_eight_sub hm_inj hm_low hthin h hg r (hs1 r) (hseq r)
        obtain ⟨σ₀, hσ₀, rfl⟩ := mem_image.mp hg
        let g := restK m σ₀
        let p0 := min (g w0) 6
        have hgw1 : 1 ≤ g w0 := (restK_bounds hm_inj h hσ₀ hw0_out).1
        have hp1 : 1 ≤ p0 := le_min hgw1 (by decide)
        have hp6 : p0 ≤ 6 := min_le_right _ _
        have hap : s 0 ≤ p0 := by
          have := slotsK_le_of_lt m g 0 (hs1 0) (hseq 0) hxw0
          have := hs5 0
          dsimp only [p0]; omega
        have hpb : p0 ≠ s 1 := by
          have hne := slotsK_ne_of_inc hm_inj h hg 1 (hs1 1) (hseq 1) hw0_out hyw0
          have := hs5 1
          dsimp only [p0, g]; omega
        have hpc : p0 ≠ s 2 := by
          have hne := slotsK_ne_of_inc hm_inj h hg 2 (hs1 2) (hseq 2) hw0_out
            (fun hlt => hw0_n2 hlt.le)
          have := hs5 2
          dsimp only [p0, g]; omega
        obtain ⟨htot, hvxy, hvyz⟩ := fiber3_counts hm_inj hm_low h hg hseq
        have hvwz := fiber3_vwz hm_inj hm_low h hg hseq (hs5 2) hw0_out
        have hcert := cert_3b (hs1 0) (hs5 0) (hs1 1) (hs5 1) (hs1 2) (hs5 2) hp1 hp6
          (hmin1 g hg hs1 hseq) hap hpb hpc
        have hsz := hSz'_fib g hg (hs1 2) (hs5 2) (hseq 2)
        change 27 * votes (Sg g) (m 0) (m 1) + 45 * votes (Sg g) (m 1) (m 2) +
            3 * (∑ w ∈ Sz', votes (Sg g) w0 w) ≤ 48 * (Sg g).card + 18 * votes (Sg g) w0 (m 2)
        rw [htot, hvxy, hvyz, hvwz]
        rw [htot] at hsz
        dsimp only [p0, g] at hcert hsz ⊢
        rw [add_mul] at hcert
        linarith
      have hsum := sum_le_sum hfib
      have hsum_sz : ∑ g ∈ R, ∑ w ∈ Sz', votes (Sg g) w0 w = ∑ w ∈ Sz', votes E w0 w := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ => hvote w0 w
      simp only [sum_add_distrib, ← mul_sum, hvote, hcard, hsum_sz] at hsum
      omega

end KDeletion

private lemma main_balanced (P : Type) [Finite P] [PartialOrder P]
    (hmany : 3 ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (hthin : ∀ x : P, (∀ y : P, ¬ y < x) → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (E : Finset (P →o ℕ)) (h : Full E) : Balanced E := by
  let _ : Fintype P := Fintype.ofFinite P
  by_contra hbad
  let M : Finset P := univ.filter (low (P := P))
  have hM_iff : ∀ x : P, x ∈ M ↔ low x := fun x => by simp [M]
  have hM_card : 3 ≤ M.card := by
    have hcoe : (↑M : Set P) = {m : P | ∀ y : P, ¬ y < m} := by ext x; simp [M, low]
    rwa [← hcoe, Set.ncard_coe_finset] at hmany
  by_cases h4 : 4 ≤ M.card
  · exact case_ge_four h hbad hthin M (fun x hx => (hM_iff x).mp hx) h4
  · exact case_three h hbad hthin M hM_iff (by omega)

end ManyMinimaSixThin

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H1 := by
  intro P _ _ hmany hthin F hall
  have hfin : F.Finite := by
    rw [show F = {σ : P →o ℕ | Set.range σ = Set.Icc 1 (Nat.card P)} from Set.ext hall]
    exact OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3.linExt_finite
  let E := hfin.toFinset
  have hFull : ManyMinimaSixThin.Full E := fun σ => by
    simp only [E, Set.Finite.mem_toFinset, hall]
  obtain ⟨x, y, hlo, hhi⟩ := ManyMinimaSixThin.main_balanced P hmany hthin E hFull
  have hc : F.ncard = E.card := Set.ncard_eq_toFinset_card _ hfin
  have hp : 0 < (E.card : ℚ) := by
    obtain ⟨σ, hσ⟩ := OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3.linExt_nonempty P
    exact_mod_cast (card_pos.mpr ⟨σ, (hFull σ).mpr hσ⟩ : 0 < E.card)
  have hv : {f ∈ F | f x < f y}.ncard = (E.filter fun σ => σ x < σ y).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp [E]
  unfold ManyMinimaSixThin.votes at hlo hhi
  have hl : (E.card : ℚ) ≤ 3 * ((E.filter fun σ => σ x < σ y).card : ℚ) := by exact_mod_cast hlo
  have hu : 3 * ((E.filter fun σ => σ x < σ y).card : ℚ) ≤ 2 * (E.card : ℚ) := by exact_mod_cast hhi
  refine ⟨x, y, ?_⟩
  rw [hc, hv, Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith
