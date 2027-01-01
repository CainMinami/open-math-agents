import OMAStatements.S_oeis_a335756_c2
/-
# Proof: Barker's conjectures on A335756 (cups of capacities 3 and n)

States are pairs (i, j), i units in the 3-cup and j units in the n-cup. Call (i, j) good if
`i ≤ 3`, `j ≤ n`, some cup is full or empty (`i ∈ {0, 3}` or `j ∈ {0, n}`), and, when `3 ∣ n`,
also `3 ∣ i` and `3 ∣ j`.

(A) Every reachable state is good (`good_of_reach`), by induction along the steps: (0, 0) is
good; a fill or a pour makes a cup full or empty; a transfer of `t = min source room` units
either empties the source or fills the target; and if 3 divides n and both contents, the amount
`t` is a minimum of multiples of 3. Each case is linear arithmetic (`omega`).

(B) Every good state is reachable (`reach_of_good`), by explicit paths.
* Up: (0, j) → fill → (3, j) → transfer → (0, j + 3) when j + 3 ≤ n. Down: (0, j) → transfer →
  (3, j - 3) → pour → (0, j - 3) when j ≥ 3. Starting from (0, 0), and from (0, n) (one fill),
  every (0, j) with `j ≤ n` and `j ≡ 0` or `j ≡ n (mod 3)` is reachable.
* If n ≡ 1 (mod 3): (0, n - 1) → (3, n - 1) → (2, n) → (2, 0) → (0, 2) (for n ≥ 4), then Up;
  if n ≡ 2: (0, n - 2) → (3, n - 2) → (1, n) → (1, 0) → (0, 1), then Up. So when `3 ∤ n`
  every (0, j) is reachable (`col_all`).
* (3, j) is one fill from (0, j). When `3 ∤ n` and i ∈ {1, 2}: (i, 0) is one transfer from
  (0, i) if i ≤ n, and for n = 1, i = 2 it is (0, 0) → (3, 0) → (2, 1) → (2, 0); then (i, n) is
  one fill from (i, 0).

(C) Counting row by row (`row`, `a_formula`): if n = 3k the rows i = 0, 3 each have the 2k bad
states with `3 ∤ j`, and the rows i = 1, 2 are entirely bad (3k + 1 each), in total 10k + 2;
if `3 ∤ n` the rows 0, 3 are all good and the rows 1, 2 have the n - 1 bad states 0 < j < n,
in total 2(n - 1). This is the closed form recorded in the entry by Hurt.

(D) From the closed form, as in the proof of the earlier statement oeis-a335756 (PR 39689):
`(1 - x)^2 (1 + x + x^2)^2 = 1 - 2x^3 + x^6`, and `a(n + 6) = 2 a(n + 3) - a(n)` on each residue
class mod 3, so the coefficients of the product vanish from degree 6 on, while the first six
are checked directly; the recurrence for n > 5 is the same identity.

Prior work: Hurt's closed form (in the entry, no proof), Barker's conjectures, the merged proof
of PR 39689 for part (D), and the classical two-jug invariant (some cup full or empty, contents
multiples of the gcd; e.g. MIT 6.042, and the Wikipedia article "Water pouring puzzle").
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/
namespace OMA_oeis_a335756_c2_aux
open OMA.S_oeis_a335756_c2

def Good (n : ℕ) (s : ℕ × ℕ) : Prop :=
  s.1 ≤ 3 ∧ s.2 ≤ n ∧ (s.1 = 0 ∨ s.1 = 3 ∨ s.2 = 0 ∨ s.2 = n) ∧
    (n % 3 = 0 → s.1 % 3 = 0 ∧ s.2 % 3 = 0)

instance (n : ℕ) : DecidablePred (Good n) := fun s => by unfold Good; infer_instance

lemma good_of_move {n : ℕ} {s t : ℕ × ℕ} (h : Move n s t) (hs : Good n s) : Good n t := by
  cases h <;> simp only [Good] at hs ⊢ <;>
    (try simp only [true_or, or_true, true_and, and_true, le_refl]) <;> omega

lemma good_of_reach {n : ℕ} {s : ℕ × ℕ} (h : Reachable n s) : Good n s := by
  induction h with
  | refl => simp [Good]
  | tail _ hm ih => exact good_of_move hm ih

lemma mv {n : ℕ} {s t u : ℕ × ℕ} (hs : Reachable n s) (h : Move n s t) (e : t = u) :
    Reachable n u := e ▸ hs.tail h

lemma up {n j : ℕ} (h : Reachable n (0, j)) (hj : j + 3 ≤ n) : Reachable n (0, j + 3) := by
  have h1 : Reachable n (3, j) := h.tail (Move.fill3 0 j (by norm_num))
  exact mv h1 (Move.transfer3N 3 j (by norm_num) (by omega)) (by simp only [Prod.mk.injEq]; omega)

lemma down {n j : ℕ} (h : Reachable n (0, j)) (hj : 3 ≤ j) : Reachable n (0, j - 3) := by
  have h1 : Reachable n (3, j - 3) :=
    mv h (Move.transferN3 0 j (by omega) (by norm_num)) (by simp only [Prod.mk.injEq]; omega)
  exact mv h1 (Move.pour3 3 (j - 3) (by norm_num)) rfl

lemma up_iter {n j : ℕ} (h : Reachable n (0, j)) :
    ∀ k, j + 3 * k ≤ n → Reachable n (0, j + 3 * k)
  | 0, _ => by simpa using h
  | k + 1, hk => by
    have := up (up_iter h k (by omega)) (by omega)
    rwa [show j + 3 * k + 3 = j + 3 * (k + 1) by ring] at this

lemma down_iter {n j : ℕ} (h : Reachable n (0, j)) :
    ∀ k, 3 * k ≤ j → Reachable n (0, j - 3 * k)
  | 0, _ => by simpa using h
  | k + 1, hk => by
    have := down (down_iter h k (by omega)) (by omega)
    rwa [show j - 3 * k - 3 = j - 3 * (k + 1) by omega] at this

lemma reach00 (n : ℕ) : Reachable n (0, 0) := Relation.ReflTransGen.refl

lemma reach0n (n : ℕ) : Reachable n (0, n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact reach00 0
  · exact (reach00 n).tail (Move.fillN 0 0 hn)

lemma col_zero {n j : ℕ} (hj : j ≤ n) (h3 : j % 3 = 0) : Reachable n (0, j) := by
  have := up_iter (reach00 n) (j / 3) (by omega)
  rwa [show 0 + 3 * (j / 3) = j by omega] at this

lemma col_n {n j : ℕ} (hj : j ≤ n) (h3 : j % 3 = n % 3) : Reachable n (0, j) := by
  have := down_iter (reach0n n) ((n - j) / 3) (by omega)
  rwa [show n - 3 * ((n - j) / 3) = j by omega] at this

lemma col_all {n j : ℕ} (hj : j ≤ n) (h3 : n % 3 ≠ 0) : Reachable n (0, j) := by
  by_cases hz : j % 3 = 0
  · exact col_zero hj hz
  by_cases hn : j % 3 = n % 3
  · exact col_n hj hn
  have hn0 : 0 < n := by omega
  obtain h1 | h2 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  · have p0 : Reachable n (0, n - 1) := col_zero (by omega) (by omega)
    have p1 : Reachable n (3, n - 1) := p0.tail (Move.fill3 0 _ (by norm_num))
    have p2 : Reachable n (2, n) :=
      mv p1 (Move.transfer3N 3 (n - 1) (by norm_num) (by omega))
        (by simp only [Prod.mk.injEq]; omega)
    have p3 : Reachable n (2, 0) := p2.tail (Move.pourN 2 n hn0)
    have p4 : Reachable n (0, 2) :=
      mv p3 (Move.transfer3N 2 0 (by norm_num) hn0) (by simp only [Prod.mk.injEq]; omega)
    have := up_iter p4 ((j - 2) / 3) (by omega)
    rwa [show 2 + 3 * ((j - 2) / 3) = j by omega] at this
  · have p0 : Reachable n (0, n - 2) := col_zero (by omega) (by omega)
    have p1 : Reachable n (3, n - 2) := p0.tail (Move.fill3 0 _ (by norm_num))
    have p2 : Reachable n (1, n) :=
      mv p1 (Move.transfer3N 3 (n - 2) (by norm_num) (by omega))
        (by simp only [Prod.mk.injEq]; omega)
    have p3 : Reachable n (1, 0) := p2.tail (Move.pourN 1 n hn0)
    have p4 : Reachable n (0, 1) :=
      mv p3 (Move.transfer3N 1 0 (by norm_num) hn0) (by simp only [Prod.mk.injEq]; omega)
    have := up_iter p4 ((j - 1) / 3) (by omega)
    rwa [show 1 + 3 * ((j - 1) / 3) = j by omega] at this

lemma reach_of_good {n : ℕ} {s : ℕ × ℕ} (h : Good n s) : Reachable n s := by
  obtain ⟨i, j⟩ := s
  simp only [Good] at h
  obtain ⟨hi, hj, hb, hd⟩ := h
  by_cases h3 : n % 3 = 0
  · obtain ⟨hi3, hj3⟩ := hd h3
    have p : Reachable n (0, j) := col_zero hj hj3
    obtain rfl | rfl : i = 0 ∨ i = 3 := by omega
    · exact p
    · exact p.tail (Move.fill3 0 j (by norm_num))
  · have p : Reachable n (0, j) := col_all hj h3
    have hn0 : 0 < n := by omega
    obtain rfl | rfl | hi12 : i = 0 ∨ i = 3 ∨ (i = 1 ∨ i = 2) := by omega
    · exact p
    · exact p.tail (Move.fill3 0 j (by norm_num))
    · have q : Reachable n (i, 0) := by
        by_cases hin : i ≤ n
        · exact mv (col_all hin h3) (Move.transferN3 0 i (by omega) (by norm_num))
            (by simp only [Prod.mk.injEq]; omega)
        · have q1 : Reachable n (3, 0) := (reach00 n).tail (Move.fill3 0 0 (by norm_num))
          have q2 : Reachable n (i, n) :=
            mv q1 (Move.transfer3N 3 0 (by norm_num) hn0) (by simp only [Prod.mk.injEq]; omega)
          exact q2.tail (Move.pourN i n hn0)
      rcases (show j = 0 ∨ j = n by omega) with hj0 | hjn
      · rw [hj0]; exact q
      · rw [hjn]; exact q.tail (Move.fillN i 0 hn0)

lemma reach_iff {n : ℕ} {s : ℕ × ℕ} : Reachable n s ↔ Good n s :=
  ⟨good_of_reach, reach_of_good⟩

lemma a_eq_card (n : ℕ) :
    a n = ((Finset.range 4 ×ˢ Finset.range (n + 1)).filter (fun s => ¬ Good n s)).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
    reach_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩

lemma card_eq_sum (n : ℕ) :
    ((Finset.range 4 ×ˢ Finset.range (n + 1)).filter (fun s => ¬ Good n s)).card =
      ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (n + 1), (if Good n (i, j) then 0 else 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [ite_not]

/-- The number of non-`Good` states `(i, j)` with `j < m`, in row `i`. -/
def G (n i m : ℕ) : ℕ :=
  if n % 3 = 0 then (if i % 3 = 0 then m - (m + 2) / 3 else m)
  else (if i % 3 = 0 then 0 else min m n - 1)

lemma row (n i : ℕ) (hi : i ≤ 3) :
    ∀ m, m ≤ n + 1 → ∑ j ∈ Finset.range m, (if Good n (i, j) then 0 else 1) = G n i m
  | 0, _ => by simp only [Finset.range_zero, Finset.sum_empty, G]; split_ifs <;> omega
  | m + 1, hm => by
    rw [Finset.sum_range_succ, row n i hi m (by omega)]
    by_cases hg : Good n (i, m)
    · rw [if_pos hg]
      simp only [Good] at hg
      simp only [G]
      split_ifs <;> omega
    · rw [if_neg hg]
      simp only [Good] at hg
      simp only [G]
      split_ifs <;> omega

lemma a_formula (n : ℕ) : a n = if n % 3 = 0 then 10 * (n / 3) + 2 else 2 * (n - 1) := by
  rw [a_eq_card, card_eq_sum,
    Finset.sum_congr rfl (fun i hi => row n i (by simp at hi; omega) (n + 1) le_rfl)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, G]
  split_ifs <;> (try contradiction) <;> omega

/-- The closed form of the entry, with values in `ℤ`. -/
def b (n : ℕ) : ℤ := if n % 3 = 0 then 10 * ((n / 3 : ℕ) : ℤ) + 2 else 2 * ((n : ℤ) - 1)

lemma a_eq_b (n : ℕ) : (a n : ℤ) = b n := by
  rw [a_formula, b]
  split_ifs with h
  · push_cast; ring
  · have : 1 ≤ n := by omega
    push_cast [Nat.cast_sub this]; ring

lemma b_rec (n : ℕ) : b (n + 6) = 2 * b (n + 3) - b n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r := ⟨n / 3, n % 3, by omega, by omega⟩
  interval_cases r <;>
  simp [b, add_assoc, show ∀ c, (3 * q + c) % 3 = c % 3 by omega,
    show ∀ c, (3 * q + c) / 3 = q + c / 3 by omega] <;> ring

end OMA_oeis_a335756_c2_aux

open OMA.S_oeis_a335756_c2 OMA_oeis_a335756_c2_aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a335756_c2.main := by
  have hq : (fun n => (a n : ℚ)) = fun n => ((b n : ℤ) : ℚ) := by
    funext n; rw [← a_eq_b]; push_cast; rfl
  constructor
  · rw [hq, show ((1 - X) ^ 2 * (1 + X + X ^ 2) ^ 2 : ℚ⟦X⟧) = 1 - 2 * X ^ 3 + X ^ 6 by ring]
    ext (_ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _), b_rec] <;> norm_num [b] <;> ring_nf
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [a_eq_b, a_eq_b, a_eq_b]
    simpa using b_rec k
