import OMAStatements.S_oeis_a272909
import Mathlib

/-!
# OEIS A272909: the gap between consecutive products of two Lucas numbers is a product of two Lucas numbers or of two Fibonacci numbers

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Two identities: L_i*L_j = L_(i+j) + (-1)^i*L_(j-i) for 1 <= i <= j, and L_(r+4) - L_r = 5*F_(r+2).
The products are 1, 3, 4 followed by blocks B_s (s >= 4) consisting of L_s and the products
L_i*L_(s-i), 2 <= i <= s/2. Inside B_s, in increasing order: the odd i >= 3 in increasing order
(values L_s - L_(s-2i)), then L_s, then the even i in decreasing order down to 2 (values L_s +
L_(s-2i)). The block B_s ends at L_2*L_(s-2) = 3L_(s-2) and B_(s+1) starts at L_3*L_(s-2) = 4L_(s-2)
(s >= 5), so the blocks follow one another. Gaps: between neighbours of the same parity, L_(r+4) -
L_r = F_5*F_(r+2); next to the central term L_s, a Lucas number L_r with r in {0,1,2,3}, which is
L_1*L_r, or 2 = F_1*F_3 when r = 0; between blocks, L_(s-2) = L_1*L_(s-2); among the first terms 1,
3, 4, 7, 9, 11, 12 the gaps are 1, 2 or 3.
-/

namespace OMA.A272909Proof

open OMA.S_oeis_a272909

lemma q1 : ∀ n, 0 < lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => Nat.add_pos_left (q1 (n + 1)) _

lemma q2 : StrictMono fun n => lucas (n + 1) :=
  strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (q1 n)

lemma q4 {a b : ℕ} (h : a + 2 ≤ b) : lucas a < lucas b := by
  obtain _ | b := b
  · omega
  cases a
  · exact q2.monotone (show 1 ≤ b by omega)
  · exact q2 (by omega)

lemma q5 {a b : ℕ} (h : a ≤ b) (hp : a % 2 = b % 2) : lucas a ≤ lucas b := by
  obtain rfl | h := h.eq_or_lt
  exacts [le_rfl, (q4 (by omega)).le]

lemma q6 : ∀ n, lucas (n + 4) = lucas n + 5 * Nat.fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have := q6 n
    have := q6 (n + 1)
    simp only [lucas, Nat.fib_add_two] at *
    omega

-- L_i L_(k+i) = L_(k+2i) + (-1)^i L_k
lemma q8 : ∀ i k n : ℕ, n = k + i →
    (lucas i : ℤ) * lucas n = lucas (n + i) + (-1) ^ i * lucas k
  | 0, k, _, h => by simp [h, lucas, two_mul]
  | 1, k, _, h => by simp [h, lucas]
  | i + 2, k, n, h => by
    have h0 := q8 i (k + 2) n (by omega)
    have h1 := q8 (i + 1) (k + 1) n (by omega)
    simp only [← Nat.add_assoc, lucas, pow_succ, Nat.cast_add] at h0 h1 ⊢
    linear_combination h0 + h1

lemma q9 (i k s : ℕ) (hs : s = k + i + i) :
    i % 2 = 0 ∧ lucas i * lucas (k + i) = lucas s + lucas k ∨
    i % 2 = 1 ∧ lucas i * lucas (k + i) + lucas k = lucas s := by
  have h := q8 i k _ rfl
  rw [← hs] at h
  obtain hi | hi := Nat.even_or_odd i <;> rw [hi.neg_one_pow] at h
  exacts [.inl ⟨Nat.even_iff.1 hi, by omega⟩, .inr ⟨Nat.odd_iff.1 hi, by omega⟩]

def q11 (n : ℕ) : Prop := IsLucasProduct n ∨ IsFibProduct n

-- The residual records the distance from the central Lucas number.
def q14 (s x : ℕ) : Prop :=
  x = lucas s ∨
  (∃ r, r + 4 ≤ s ∧ (s - r) % 4 = 0 ∧ x = lucas s + lucas r) ∨
  (∃ r, r + 6 ≤ s ∧ (s - r) % 4 = 2 ∧ x + lucas r = lucas s)

lemma q15 {i j s : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hs : s = j + i) :
    q14 s (lucas i * lucas j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hij
  obtain ⟨hp, h⟩ | ⟨hp, h⟩ := q9 i k s hs
  exacts [.inr (.inl ⟨k, by omega, by omega, h⟩), .inr (.inr ⟨k, by omega, by omega, h⟩)]

lemma q19 {s x : ℕ} (hs : 1 ≤ s) (hx : q14 s x) : IsLucasProduct x := by
  rcases hx with rfl | ⟨r, hr, hp, hx⟩ | ⟨r, hr, hp, hx⟩
  · exact ⟨1, s, le_rfl, hs, (one_mul _).symm⟩
  all_goals
    obtain ⟨i, hi⟩ : ∃ i, s = r + i + i := ⟨(s - r) / 2, by omega⟩
    have := q9 i r s hi
    exact ⟨i, r + i, by omega, by omega, by omega⟩

lemma q12 : ∀ n, q11 (lucas n)
  | 0 => .inr ⟨1, 3, by omega, by omega, rfl⟩
  | n + 1 => .inl (q19 n.succ_pos (.inl rfl))

lemma q13 (n : ℕ) : q11 (lucas (n + 4) - lucas n) :=
  .inr ⟨5, n + 2, by omega, by omega, by rw [q6, Nat.add_sub_cancel_left]; rfl⟩

lemma q23 {n x : ℕ} (hx : q14 (n + 6) x) :
    x ≤ 3 * lucas (n + 4) ∧ 4 * lucas (n + 3) ≤ x := by
  have : lucas (n + 6) + lucas (n + 2) = 3 * lucas (n + 4) ∧
      lucas (n + 6) = 4 * lucas (n + 3) + lucas n := by
    simp only [lucas]; omega
  rcases hx with rfl | ⟨r, hr, hp, rfl⟩ | ⟨r, hr, hp, hx⟩
  · omega
  · have := q5 (show r ≤ n + 2 by omega) (by omega)
    omega
  · have := q5 (show r ≤ n by omega) (by omega)
    omega

lemma q20 {x : ℕ} (hx : IsLucasProduct x) (hlarge : 16 ≤ x) : ∃ n, q14 (n + 6) x := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  wlog hab : a ≤ b generalizing a b
  · rw [mul_comm] at hlarge ⊢
    exact this b a hb ha hlarge (by omega)
  have h : ∀ a < 6, ∀ b < 6, 0 < a ∧ a ≤ b ∧ (a = 1 ∨ a + b < 6) → lucas a * lucas b < 16 := by
    decide
  obtain rfl | ha := ha.eq_or_lt
  · obtain ⟨n, rfl⟩ : ∃ n, b = n + 6 := ⟨b - 6, by
      by_contra
      have := h 1 (by omega) b (by omega) ⟨one_pos, hab, .inl rfl⟩
      omega⟩
    exact ⟨n, .inl (one_mul _)⟩
  · obtain ⟨n, hn⟩ : ∃ n, n + 6 = b + a := ⟨b + a - 6, by
      by_contra
      have := h a (by omega) b (by omega) ⟨by omega, hab, .inr (by omega)⟩
      omega⟩
    exact ⟨n, q15 ha hab hn⟩

lemma q25 {n m x y : ℕ} (h : n < m) (hx : q14 (n + 6) x) (hy : q14 (m + 6) y) : x < y := by
  have := (q23 hx).1
  have := (q23 hy).2
  have : lucas (n + 4) ≤ lucas (m + 3) := q2.monotone (show n + 3 ≤ m + 2 by omega)
  have := q1 (n + 4)
  omega

lemma q26 {n c d : ℕ} (hc : q14 (n + 6) c) (hd : q14 (n + 6) d) (hcd : c < d)
    (hgap : ∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) : q11 (d - c) := by
  have hg : ∀ e, q14 (n + 6) e → c < e → d ≤ e := fun e he h =>
    not_lt.1 fun h' => hgap e h h' (q19 (by omega) he)
  rcases hc with hc | ⟨r, hr, hpr, hc⟩ | ⟨r, hr, hpr, hc⟩ <;>
    rcases hd with hd | ⟨q, hq, hpq, hd⟩ | ⟨q, hq, hpq, hd⟩ <;> try omega
  · convert q12 q using 1; omega
  · have : r < q := by
      by_contra
      have := q5 (show q ≤ r by omega) (by omega)
      omega
    obtain rfl : q = r + 4 := by
      by_contra
      have := q4 (show r + 4 + 2 ≤ q by omega)
      have := q4 (show r + 2 ≤ r + 4 by omega)
      have := hg (lucas (n + 6) + lucas (r + 4)) (.inr (.inl ⟨r + 4, by omega, by omega, rfl⟩))
        (by omega)
      omega
    convert q13 r using 1; omega
  · convert q12 r using 1; omega
  · have := q1 r
    have := q1 q
    have := hg _ (.inl rfl) (show c < lucas (n + 6) by omega)
    omega
  · have : q < r := by
      by_contra
      have := q5 (show r ≤ q by omega) (by omega)
      omega
    obtain rfl : r = q + 4 := by
      by_contra
      have := q4 (show q + 4 + 2 ≤ r by omega)
      have := q4 (show q + 2 ≤ q + 4 by omega)
      have := q4 (show q + 4 + 2 ≤ n + 6 by omega)
      have := hg (lucas (n + 6) - lucas (q + 4)) (.inr (.inr ⟨q + 4, by omega, by omega, by omega⟩))
        (by omega)
      omega
    convert q13 q using 1; omega

lemma q29 {n m c d : ℕ} (h : n < m) (hc : q14 (n + 6) c) (hd : q14 (m + 6) d)
    (hgap : ∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) : q11 (d - c) := by
  obtain rfl : m = n + 1 := by
    by_contra
    have h1 : q14 (n + 7) (lucas (n + 7)) := .inl rfl
    exact hgap _ (q25 (by omega) hc h1) (q25 (by omega) h1 hd) (q19 (by omega) h1)
  have h2 : q14 (n + 6) (lucas 2 * lucas (n + 4)) := q15 le_rfl (by omega) rfl
  have h3 : q14 (n + 7) (lucas 3 * lucas (n + 4)) := q15 (by omega) (by omega) rfl
  have e2 : c = 3 * lucas (n + 4) := by
    by_contra
    exact hgap (lucas 2 * lucas (n + 4)) (lt_of_le_of_ne (q23 hc).1 this)
      (q25 (by omega) h2 hd) (q19 (by omega) h2)
  have e3 : d = 4 * lucas (n + 4) := by
    by_contra
    exact hgap (lucas 3 * lucas (n + 4)) (q25 (by omega) hc h3)
      (lt_of_le_of_ne (q23 hd).2 (Ne.symm this)) (q19 (by omega) h3)
  rw [show d - c = lucas (n + 4) by omega]
  exact q12 _

lemma q32 {c d : ℕ} (hsmall : c < 16) (hcd : c < d)
    (hgap : ∀ e : ℕ, c < e → e < d → ¬ IsLucasProduct e) : q11 (d - c) := by
  obtain ⟨i, -, j, -, h1, h2⟩ := (by decide : ∀ c < 16, ∃ i < 3, ∃ j < 5,
    c < lucas (i + 1) * lucas (j + 1) ∧ lucas (i + 1) * lucas (j + 1) ≤ c + 4) c hsmall
  have : d ≤ lucas (i + 1) * lucas (j + 1) :=
    not_lt.1 fun h => hgap _ h1 h ⟨_, _, i.succ_pos, j.succ_pos, rfl⟩
  have : d - c ≤ 4 := by omega
  interval_cases h : d - c
  · omega
  exacts [q12 1, q12 0, q12 2, q12 3]

end OMA.A272909Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a272909.main := by
  intro c d hc hd hcd hgap
  by_cases hsmall : c < 16
  · exact OMA.A272909Proof.q32 hsmall hcd hgap
  obtain ⟨n, hcs⟩ := OMA.A272909Proof.q20 hc (by omega)
  obtain ⟨m, hdt⟩ := OMA.A272909Proof.q20 hd (by omega)
  obtain h | rfl | h := lt_trichotomy n m
  · exact OMA.A272909Proof.q29 h hcs hdt hgap
  · exact OMA.A272909Proof.q26 hcs hdt hcd hgap
  · have := OMA.A272909Proof.q25 h hdt hcs
    omega
