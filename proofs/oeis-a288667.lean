import OMAStatements.S_oeis_a288667
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b63f1d02bedf59e94d3d4c4431f8a36e73de81b/proofs/oeis-a288667.lean

open OMA.S_oeis_a288667 Real List
open OMA.S_oeis_a288667 renaming iter → J

lemma I : ∀ n, (∀ y, step (J n ++ y) = J (n + 1) ++ step y) ∧ J (n + 3) = J n ++ (J n ++ J (n + 1))
  | 0 | 1 | 2 => ⟨λ _ ↦ rfl, rfl⟩
  | n + 3 => by
    have a := I n
    have b := I (n + 1)
    have c := I (n + 2)
    refine ⟨by simp [a, b], ?_⟩
    change step (J (n + 2 + 3)) = _
    rw [c.2, c.1, c.1]
    rfl

abbrev L n := (J n).length

lemma N : ∀ n, 1 < L n ∧ L n ≤ L (n + 1) ∧ L (n + 1) ≤ 2 * L n ∧ 33 * L n + 8 * L (n + 1) ≤ 25 * L (n + 2)
  | 0 | 1 | 2 => by decide
  | n + 3 => by grind [I n, I (n + 1), I (n + 2), N n, N (n + 1), N (n + 2)]

lemma D (n j) : (J (n + 3)).take j = (J n).take j ∨ ∃ i, (J (n + 3)).take j = J n ++ (J n).take i ∨ (J (n + 3)).take j = J n ++ (J n ++ (J (n + 1)).take i) := by
  rw [(I n).2, take_append, take_append]
  rcases le_total j (J n).length with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  rcases le_total (j - (J n).length) (J n).length with k | k
  · exact .inr ⟨j - (J n).length, .inl (by simp [take_of_length_le h, Nat.sub_eq_zero_of_le k])⟩
  exact .inr ⟨j - (J n).length - (J n).length, .inr (by rw [take_of_length_le h, take_of_length_le k])⟩

lemma O : ∀ n, 12 * (J (n + 2)).count 1 ≤ 5 * (J (n + 2)).length ∧ ∀ j, 12 * ((J (n + 2)).take j).count 1 ≤ 5 * ((J (n + 2)).take j).length + 13
  | 0 | 1 | 2 => by
    refine ⟨by decide, λ j ↦ ?_⟩
    by_cases h : j < 19
    · interval_cases j <;> decide
    rw [take_of_length_le (by simp [J, step]; lia)]
    decide
  | n + 3 => by
    have a := O n
    have b := O (n + 1)
    rw [show n + 3 + 2 = n + 2 + 3 by lia]
    refine ⟨by grind [I (n + 2)], λ j ↦ ?_⟩
    obtain h | ⟨i, h | h⟩ := D (n + 2) j <;> rw [h] <;> grind

lemma S : ∀ n, 10 * (J (n + 1)).length ≤ 63 * (J (n + 1)).count 1 ∧ ∀ j, 10 * ((J (n + 1)).take j).length ≤ 63 * ((J (n + 1)).take j).count 1 + 53
  | 0 | 1 | 2 => by
    refine ⟨by decide, λ j ↦ ?_⟩
    by_cases h : j < 19
    · interval_cases j <;> decide
    rw [take_of_length_le (by simp [J, step]; lia)]
    decide
  | n + 3 => by
    have a := S n
    have b := S (n + 1)
    refine ⟨by grind [I (n + 1)], λ j ↦ ?_⟩
    obtain h | ⟨i, h | h⟩ := D (n + 1) j <;> rw [h] <;> grind

lemma Z : ∀ k, 12 * (J (3 * k)).count 1 + 10 ≤ 5 * (J (3 * k)).length ∧ ∀ j, 12 * ((J (3 * k)).take j).count 1 ≤ 5 * ((J (3 * k)).take j).length
  | 0 | 1 => by
    refine ⟨by decide, λ j ↦ ?_⟩
    by_cases h : j < 19
    · interval_cases j <;> decide
    rw [take_of_length_le (by simp [J, step]; lia)]
    decide
  | k + 2 => by
    have a := Z (k + 1)
    have b := O (3 * k + 2)
    rw [show 3 * (k + 2) = 3 * (k + 1) + 3 by lia]
    refine ⟨by grind [I (3 * (k + 1))], λ j ↦ ?_⟩
    obtain h | ⟨i, h | h⟩ := D (3 * (k + 1)) j <;> rw [h] <;> grind

abbrev C := Nat.count (W · = 1)

lemma K : ∀ n, n ≤ (J (3 * n)).length ∧ C n = ((J (3 * n)).take n).count 1
  | 0 => by simp
  | n + 1 => by
    have t := K n
    have := N (3 * n)
    rw [C, Nat.count_succ, W, mul_add, (I (3 * n)).2, take_succ, take_append_of_le_length t.1]
    grind

lemma M : ∃ m : ℝ, (3.39 ≤ m ∧ m < 3.40) ∧ ∀ k, (k - m * C k) ^ 2 ≤ 40 * k := by
  obtain ⟨l, ⟨u, v⟩, h⟩ : ∃ l ∈ Set.Icc (1.521 : ℝ) 1.522, l ^ 3 - l = 2 := intermediate_value_Icc (by norm_num) (by fun_prop) (by norm_num)
  let m := (3 + 4 * l + 2 * l ^ 2) / (1 + 2 * l)
  let e (u : List ℕ) := u.length - m * u.count 1
  have p u v : e (u ++ v) = e u + e v := by simp [e]; ring
  have hm : m * (1 + 2 * l) = 3 + 4 * l + 2 * l ^ 2 := by simp [m]; field_simp
  have m1 : 3.39 ≤ m ∧ m < 3.40 := by constructor <;> nlinarith
  have c n : e (J (n + 2)) + l * e (J (n + 1)) + (l ^ 2 - 1) * e (J n) = 0 := by
    induction n with
    | zero => simp [e, J, step]; linarith
    | succ n i => rw [(I n).2, p, p]; linear_combination l * i - e (J n) * h
  let H (n : ℕ) := e (J (n + 1)) ^ 2 + l * e (J (n + 1)) * e (J n) + (l ^ 2 - 1) * e (J n) ^ 2
  have q n : H n ≤ 0.8 * (L n + L (n + 1)) := by
    induction n with
    | zero => simp [H, e, J, step, L]; nlinarith
    | succ n i =>
      have := N n
      rify at this
      have : H (n + 1) = (l ^ 2 - 1) * H n := by
        unfold H
        linear_combination (e (J (n + 2)) - (l ^ 2 - 1) * e (J n)) * c n
      rw [this]
      nlinarith
  have x n : e (J n) ^ 2 ≤ 3.3 * L n := by
    have := N n
    rify at this
    have vq := q n
    unfold H at vq
    nlinarith [sq_nonneg (e (J (n + 1)) + l / 2 * e (J n))]
  have P n : ∀ j, e ((J n).take j) ^ 2 ≤ 40 * ((J n).take j).length := by
    induction n using Nat.strong_induction_on with
    | _ n i =>
      match n with
      | 0 | 1 | 2 => rintro (_ | _ | _ | _ | _ | j) <;> simp [J, step, e] <;> nlinarith
      | n + 3 =>
        intro j
        obtain h | ⟨t, h | h⟩ := D n j <;> rw [h]
        · exact i n (by lia) j
        · have := i n (by lia) t
          have := x n
          have : (((J n).take t).length : ℝ) ≤ L n := mod_cast length_take_le' _ _
          rw [p]
          push_cast [length_append]
          nlinarith [sq_nonneg (2 * e (J n) - e ((J n).take t))]
        have := i (n + 1) (by lia) t
        have := x n
        have : (((J (n + 1)).take t).length : ℝ) ≤ 2 * L n := mod_cast (length_take_le' _ _).trans (N n).2.2.1
        rw [p, p]
        push_cast [length_append]
        nlinarith [sq_nonneg (4 * e (J n) - e ((J (n + 1)).take t))]
  exact ⟨m, m1, λ k ↦ by simpa [e, K k] using P (3 * k) k⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a288667.main := by
  obtain ⟨m, m1, h⟩ := M
  have I : (setOf (W · = 1)).Infinite := λ f ↦ by
    obtain ⟨b, l⟩ : ∃ b, ∀ m, C m ≤ b := ⟨_, Nat.count_le_card f⟩
    have := h (9 * b + 99)
    have o : (C (9 * b + 99) : ℝ) ≤ b := mod_cast l _
    have := mul_le_mul m1.2.le o (by positivity) (by norm_num)
    push_cast at *
    nlinarith
  have c n : C (a (n + 1)) = n + 1 := Nat.count_nth_succ_of_infinite I n
  refine ⟨m, m1, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 9999).sqrt)), fun | n + 1, _ => ?_⟩
  · have := h (a (n + 1))
    rify [c] at this
    have : m * (n + 1) ≤ 3.4 * (n + 1) := by nlinarith
    have : (a (n + 1) : ℝ) ≤ 99 * (n + 1) := by nlinarith
    field_simp
    push_cast
    nlinarith
  have w := (Z (a (n + 1))).2 (a (n + 1))
  rw [← (K _).2, length_take, min_eq_left (K _).1, c] at w
  have : 10 * a (n + 1) ≤ 63 * (n + 1) := by
    have o : C (a (n + 1) - 1) = n := Nat.count_nth_of_infinite I n
    obtain ⟨q, e⟩ : ∃ q, a (n + 1) = q + 1 := ⟨_, rfl⟩
    cases q
    · lia
    rename_i q
    have s := (S (3 * q + 2)).2 (q + 1)
    rw [show 3 * q + 2 + 1 = 3 * (q + 1) by lia, ← (K _).2, length_take, min_eq_left (K _).1] at s
    simp only [e, Nat.add_sub_cancel] at *
    lia
  rify at *
  constructor <;> field_simp <;> nlinarith
