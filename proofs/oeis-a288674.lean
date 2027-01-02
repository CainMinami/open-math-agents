import OMAStatements.S_oeis_a288674

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b63f1d02bedf59e94d3d4c4431f8a36e73de81b/proofs/oeis-a288675.lean

-- The block recurrence is the same for both letters. A full block has at
-- least half zeros. A prefix has at most one more one than zero.
open OMA.S_oeis_a288674 Real List
open OMA.S_oeis_a288674 renaming iter → J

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

lemma Q : ∀ n, (J n).length ≤ 2 * (J n).count 0 ∧
    ∀ j, ((J n).take j).length ≤ 2 * ((J n).take j).count 0 + 1
  | 0 | 1 | 2 => by
    refine ⟨by decide, ?_⟩
    rintro (_ | _ | _ | _ | _ | j) <;> simp [J, step]
  | n + 3 => by
    have a := Q n
    have b := Q (n + 1)
    refine ⟨by grind [I n], λ j ↦ ?_⟩
    obtain h | ⟨i, h | h⟩ := D n j <;> rw [h] <;> grind

abbrev C := Nat.count (W · = 0)

lemma K : ∀ n, n ≤ (J (3 * n + 2)).length ∧ C n = ((J (3 * n + 2)).take n).count 0
  | 0 => by simp
  | n + 1 => by
    have t := K n
    have := N (3 * n + 2)
    rw [C, Nat.count_succ, W, mul_add, add_right_comm, (I (3 * n + 2)).2, take_add_one, take_append_of_le_length t.1]
    grind

lemma M : ∃ m : ℝ, (1.41 ≤ m ∧ m < 1.42) ∧ ∀ k, (k - m * C k) ^ 2 ≤ 40 * k := by
  obtain ⟨l, ⟨u, v⟩, h⟩ : ∃ l ∈ Set.Icc (1.521 : ℝ) 1.522, l ^ 3 - l = 2 := intermediate_value_Icc (by norm_num) (by fun_prop) (by norm_num)
  let m := (3 + 4 * l + 2 * l ^ 2) / (2 + 2 * l + 2 * l ^ 2)
  let e (u : List ℕ) := u.length - m * u.count 0
  have p u v : e (u ++ v) = e u + e v := by simp [e]; ring
  have hm : m * (2 + 2 * l + 2 * l ^ 2) = 3 + 4 * l + 2 * l ^ 2 := by simp [m]; field_simp
  have m1 : 1.41 ≤ m ∧ m < 1.42 := by constructor <;> nlinarith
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
  exact ⟨m, m1, λ k ↦ by simpa [e, K k] using P (3 * k + 2) k⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a288674.main := by
  obtain ⟨m, m1, h⟩ := M
  have I : (Set.ofPred (W · = 0)).Infinite := λ f ↦ by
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
    have : m * (n + 1) ≤ 1.42 * (n + 1) := by nlinarith
    have : (a (n + 1) : ℝ) ≤ 99 * (n + 1) := by nlinarith
    field_simp
    push_cast
    nlinarith
  have s := (Q (3 * (a (n + 1) - 1) + 2)).2 (a (n + 1) - 1)
  have v : C (a (n + 1) - 1) = n := Nat.count_nth_of_infinite I n
  rw [← (K _).2, length_take, min_eq_left (K _).1, v] at s
  have y : C (a (n + 1)) ≤ a (n + 1) := Nat.count_le _
  rw [c] at y
  have : a (n + 1) ≤ 2 * (n + 1) := by omega
  rify at *
  constructor <;> field_simp <;> nlinarith
