import OMAStatements.S_oeis_a300000

namespace OMA.A300000Proof

open OMA.S_oeis_a300000

private def stream (n : ℕ) := (terms n).flatMap decDigits
private def digit (n : ℕ) := (stream n).getD n 0
private def total (n : ℕ) := (terms n).sum

private theorem terms_length (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change (terms (n + 3)).length = n + 3
        rw [terms.eq_4, List.length_append, ih]
        rfl

private theorem total_step (n : ℕ) (hn : 2 ≤ n) :
    total (n + 1) = 10 * total n + digit n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = k + 2 by omega]
  simp only [total, digit, stream, terms.eq_4, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero]
  omega

private theorem a_step (n : ℕ) (hn : 2 ≤ n) :
    a (n + 1) = 9 * total n + digit n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = k + 2 by omega]
  simp only [a, terms.eq_4, Nat.add_sub_cancel]
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
  rfl

private theorem digit_lt (n : ℕ) : digit n < 10 := by
  by_cases h : n < (stream n).length
  · obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp
      (List.getElem_mem (l := stream n) h)
    rw [digit, List.getD_eq_getElem _ _ h]
    exact Nat.digits_lt_base (b := 10) (by decide) (List.mem_reverse.mp hm)
  · rw [digit, List.getD_eq_default _ _ (by omega)]
    decide

private theorem stream_prefix (n : ℕ) : stream n <+: stream (n + 1) := by
  match n with
  | 0 => exact ⟨[1], by decide⟩
  | 1 => exact ⟨[1, 0], by decide⟩
  | k + 2 =>
    simp only [stream, terms.eq_4, List.flatMap_append]
    exact ⟨_, rfl⟩

private theorem prefix_stream {m n : ℕ} (h : m ≤ n) : stream m <+: stream n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih => exact ih.trans (stream_prefix n)

-- This initial stream already contains every digit used to compute the starting prefix.
private def sample := stream 93

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem sample_length : sample.length = 4280 := by decide +kernel

private def readSample (n : ℕ) := (sample.take n).foldl (fun c d => 10 * c + d) 0

private theorem sample_digit (n : ℕ) (lo : 93 ≤ n) (hi : n < 4280) :
    digit n = sample.getD n 0 := by
  obtain ⟨l, hl⟩ := prefix_stream lo
  have hs : n < sample.length := by rwa [sample_length]
  change (stream n).getD n 0 = sample.getD n 0
  rw [← hl]
  exact List.getD_append _ _ _ _ hs

private theorem read_step (n : ℕ) (hi : n < 4280) :
    readSample (n + 1) = 10 * readSample n + sample.getD n 0 := by
  have hs : n < sample.length := by rwa [sample_length]
  simp only [readSample, List.take_succ_eq_append_getElem hs, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hs]

private theorem total_sample (n : ℕ) (lo : 93 ≤ n) (hi : n ≤ 4280) :
    total n = readSample n := by
  induction n, lo using Nat.le_induction with
  | base => exact (by
      set_option maxRecDepth 1000000 in
      set_option maxHeartbeats 0 in
      decide +kernel)
  | succ n hn ih =>
    rw [total_step n (by omega), read_step n (by omega), sample_digit n hn (by omega),
      ih (by omega)]

-- The common decimal prefix of all terms from 4280 onward.
private def p := 9 * readSample 4280 / 100

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem finite_check :
    p * 10 < 9 * readSample 4279 + sample.getD 4279 0 ∧
    9 * readSample 4279 + sample.getD 4279 0 < (p + 1) * 10 ∧
    ((List.range 10).all fun d => (Nat.digits 10 p).contains d) = true := by
  decide +kernel

-- The bound includes room for any next digit, so it scales by ten at each step.
private theorem total_bounds (k : ℕ) :
    p * 10^(k + 1) < a (4280 + k) ∧
    a (4280 + k) < (p + 1) * 10^(k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, pow_one]
    rw [show 4280 = 4279 + 1 by decide, a_step _ (by decide),
      total_sample 4279 (by decide) (by decide),
      sample_digit 4279 (by decide) (by decide)]
    exact ⟨finite_check.1, finite_check.2.1⟩
  | succ k ih =>
    have h₁ := a_step (4280 + k) (by omega)
    have h₂ := total_step (4279 + k) (by omega)
    have h₃ := a_step (4279 + k) (by omega)
    have hindex : 4279 + k + 1 = 4280 + k := by omega
    rw [hindex] at h₂ h₃
    have hd := digit_lt (4280 + k)
    have he := digit_lt (4279 + k)
    obtain ⟨hlo, hhi⟩ := ih
    rw [show 4280 + (k + 1) = (4280 + k) + 1 by omega]
    have scale (x : ℕ) : x * 10^(k + 1 + 1) = 10 * (x * 10^(k + 1)) := by
      rw [pow_succ]
      ring
    simp only [scale]
    omega

private theorem mem_digits_of_div_pow {x k d : ℕ}
    (hd : d ∈ Nat.digits 10 (x / 10^k)) : d ∈ Nat.digits 10 x := by
  induction k generalizing x with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hd
    have h := ih hd
    by_cases hx : x = 0
    · simp [hx] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons_of_mem _ h

private theorem mem_p (d : ℕ) (hd : d < 10) : d ∈ Nat.digits 10 p := by

  simpa using List.all_eq_true.mp finite_check.2.2 d (List.mem_range.mpr hd)

private theorem solution (n : ℕ) (hn : 4280 ≤ n) (d : ℕ) (hd : d < 10) :
    d ∈ Nat.digits 10 (a n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp := mem_p d hd
  have heq : a (4280 + k) / 10^(k + 1) = p :=
    Nat.div_eq_of_lt_le (total_bounds k).1.le (total_bounds k).2
  exact mem_digits_of_div_pow (k := k + 1) (heq.symm ▸ hp)

end OMA.A300000Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300000.main :=
  OMA.A300000Proof.solution
