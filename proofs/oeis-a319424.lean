import OMAStatements.S_oeis_a319424

namespace OMA.S_oeis_a319424

/-- Expand alternating binary runs, with base length `k` and the listed extra lengths. -/
private def word (b k : ℕ) : List ℕ → List ℕ
  | [] => []
  | e :: es => List.replicate (k + e) b ++ word (1-b) k es

private def value (s : List ℕ) := Nat.ofDigits 2 s.reverse

private theorem word_length (b k : ℕ) (es : List ℕ) :
    (word b k es).length = k * es.length + es.sum := by
  induction es generalizing b with
  | nil => simp [word]
  | cons e es ih => simp [word, ih, Nat.mul_succ]; omega

private theorem word_binary {b : ℕ} (hb : b < 2) (k : ℕ) (es : List ℕ) :
    ∀ d ∈ word b k es, d < 2 := by
  induction es generalizing b with
  | nil => simp [word]
  | cons e es ih =>
    intro d hd
    simp only [word, List.mem_append] at hd
    rcases hd with hd | hd
    · exact (List.eq_of_mem_replicate hd) ▸ hb
    · exact ih (by omega) d hd

private theorem word_head (b k e : ℕ) (es : List ℕ) (hk : 0 < k) :
    ∃ t, word b k (e :: es) = b :: t := by
  obtain ⟨u, hu⟩ : ∃ u, k + e = u + 1 := ⟨k+e-1, by omega⟩
  exact ⟨List.replicate u b ++ word (1-b) k es, by simp [word, hu, List.replicate_succ]⟩

private theorem encode {b : ℕ} (s : List ℕ) (hb : b < 2)
    (hs : ∀ d ∈ s, d < 2) : ∃ e es, word b 1 (e :: es) = b :: s := by
  induction s generalizing b with
  | nil => exact ⟨0, [], by simp [word]⟩
  | cons c s ih =>
    have hc := hs c (by simp)
    obtain ⟨e, es, h⟩ := ih hc (fun d hd => hs d (by simp [hd]))
    by_cases hbc : b = c
    · subst c
      refine ⟨e+1, es, ?_⟩
      rw [← h]
      simp only [word, ← Nat.add_assoc, List.replicate_succ, List.cons_append]
    · have hc' : 1-b = c := by omega
      exact ⟨0, e::es, by change b :: word (1-b) 1 (e::es) = _; rw [hc', h]⟩

private theorem dup_replicate (b e : ℕ) :
    dup (List.replicate (e+1) b) = List.replicate (e+2) b := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change dup (b :: b :: List.replicate e b) = b :: List.replicate (e+2) b
    rw [dup, if_pos rfl]
    exact congrArg (List.cons b) ih

private theorem dup_run (b e : ℕ) (s : List ℕ)
    (hs : ∀ c t, s = t ++ [c] → c ≠ b) :
    dup (s ++ List.replicate (e+1) b) =
      dup s ++ List.replicate (e+2) b := by
  induction s with
  | nil => simpa only [List.nil_append, dup] using dup_replicate b e
  | cons c s ih =>
    cases s with
    | nil =>
      have h := hs c [] rfl
      change dup (c :: b :: List.replicate e b) = c :: c :: List.replicate (e+2) b
      rw [dup, if_neg h]
      exact congrArg (fun t => c :: c :: t) (dup_replicate b e)
    | cons d s =>
      have hd : ∀ x t, d :: s = t ++ [x] → x ≠ b := by
        intro x t ht
        exact hs x (c::t) (congrArg (List.cons c) ht)
      simp only [List.cons_append, dup]
      rw [← List.cons_append, ih hd]
      split <;> rfl

private theorem dup_word {b : ℕ} (hb : b < 2) (es : List ℕ) :
    dup (word b 1 es).reverse = (word b 2 es).reverse := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [word, List.reverse_append, List.reverse_replicate]
    rw [Nat.add_comm 1 e, Nat.add_comm 2 e, dup_run]
    · rw [ih (by omega)]
    · intro c t ht
      cases es with
      | nil => simp [word] at ht
      | cons f fs =>
        obtain ⟨u, hu⟩ := word_head (1-b) 1 f fs (by omega)
        rw [hu, List.reverse_cons] at ht
        have h := congrArg List.reverse ht
        simp at h
        omega

private theorem value_digits {s : List ℕ} (hs : ∀ d ∈ s, d < 2)
    (h₁ : ∃ t, s = 1 :: t) : Nat.digits 2 (value s) = s.reverse := by
  obtain ⟨t, rfl⟩ := h₁
  apply Nat.digits_ofDigits 2 (by decide)
  · intro d hd
    exact hs d (List.mem_reverse.mp hd)
  · simp

private theorem word_value_digits (k e : ℕ) (es : List ℕ) (hk : 0 < k) :
    Nat.digits 2 (value (word 1 k (e::es))) = (word 1 k (e::es)).reverse :=
  value_digits (word_binary (by decide) _ _) (word_head _ _ _ _ hk)

private theorem value_lt_pow {s : List ℕ} (hs : ∀ d ∈ s, d < 2) :
    value s < 2 ^ s.length := by
  simpa [value] using Nat.ofDigits_lt_base_pow_length (b := 2) (l := s.reverse)
    (by decide) (by simpa using hs)

private theorem value_cons (b : ℕ) (s : List ℕ) :
    value (b :: s) = value s + 2 ^ s.length * b := by
  simp [value, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

private theorem value_pos {s : List ℕ} (h : ∃ t, s = 1 :: t) : 0 < value s := by
  obtain ⟨t, rfl⟩ := h
  rw [value_cons]
  positivity

private theorem value_lt_of_length {s t : List ℕ} (hs : ∀ d ∈ s, d < 2)
    (ht : ∃ u, t = 1 :: u) (hlen : s.length < t.length) : value s < value t := by
  obtain ⟨u, rfl⟩ := ht
  rw [value_cons]
  have h : 2 ^ s.length ≤ 2 ^ u.length :=
    Nat.pow_le_pow_right (by decide) (by simp at hlen; omega)
  have := value_lt_pow hs
  omega

private theorem value_lt_at (p s t : List ℕ)
    (hs : ∀ d ∈ s, d < 2) (hl : s.length = t.length) :
    value (p ++ 0 :: s) < value (p ++ 1 :: t) := by
  have h := value_lt_pow hs
  simp only [value, List.reverse_append, Nat.ofDigits_append, List.length_reverse,
    List.length_cons, hl, Nat.add_lt_add_iff_right]
  change value (0 :: s) < value (1 :: t)
  rw [hl] at h
  rw [value_cons, value_cons, hl]
  omega

private def bit (i : ℕ) : ℕ := if i % 2 = 0 then 1 else 0

private theorem bit_succ (i : ℕ) : bit (i+1) = 1 - bit i := by
  unfold bit
  split <;> split <;> omega

private theorem word_zeros (i k p : ℕ) (es : List ℕ) :
    word (bit i) k (List.replicate p 0 ++ es) =
      word (bit i) k (List.replicate p 0) ++ word (bit (i+p)) k es := by
  induction p generalizing i with
  | zero => simp [word]
  | succ p ih =>
    simp only [List.replicate_succ, List.cons_append, word, Nat.add_zero]
    rw [← bit_succ, ih, List.append_assoc]
    rw [show i + 1 + p = i + (p + 1) by omega]

private theorem first_extra (es : List ℕ) (hs : 0 < es.sum) :
    ∃ p e t, es = List.replicate p 0 ++ e :: t ∧ 0 < e := by
  induction es with
  | nil => simp at hs
  | cons e es ih =>
    by_cases he : e = 0
    · subst e
      obtain ⟨p, a, t, h, ha⟩ := ih (by simpa using hs)
      exact ⟨p+1, a, t, by simp [List.replicate_succ, h], ha⟩
    · exact ⟨0, e, es, rfl, by omega⟩

private theorem zeros_of_sum_zero (es : List ℕ) (hs : es.sum = 0) :
    es = List.replicate es.length 0 := by
  exact List.eq_replicate_length.mpr fun _ h => by have := List.le_sum_of_mem h; omega

-- At the end of the first lengthened run, the alternating comparison word
-- switches digits while the word with extra copies keeps the current digit.
private theorem alt_compare (k p e m : ℕ) (es : List ℕ) (hk : 0 < k) (he : 0 < e)
    (hm : p+2 ≤ m)
    (hl : (word 1 k (List.replicate p 0 ++ e::es)).length =
      (word 1 k (List.replicate m 0)).length) :
    if bit p = 0 then
      value (word 1 k (List.replicate p 0 ++ e::es)) <
        value (word 1 k (List.replicate m 0))
    else
      value (word 1 k (List.replicate m 0)) <
        value (word 1 k (List.replicate p 0 ++ e::es)) := by
  let fs := List.replicate (m-p-2) 0
  have hm' : List.replicate m 0 = List.replicate p 0 ++ 0 :: 0 :: fs := by
    rw [show m = p+(m-p-2+2) by omega, List.replicate_add, List.replicate_succ, List.replicate_succ]
  rw [hm'] at hl ⊢
  let pre := word 1 k (List.replicate p 0) ++ List.replicate k (bit p)
  have h₁ : ∃ s, word 1 k (List.replicate p 0 ++ e::es) = pre ++ bit p :: s := by
    rw [show (1 : ℕ) = bit 0 by rfl, word_zeros]
    simp only [Nat.zero_add, word]
    refine ⟨List.replicate (e-1) (bit p) ++ word (1-bit p) k es, ?_⟩
    rw [show k+e = k+(e-1+1) by omega, List.replicate_add, List.replicate_succ]
    simp [pre, List.append_assoc, show bit 0 = 1 by rfl]
  have h₂ : ∃ t, word 1 k (List.replicate p 0 ++ 0::0::fs) = pre ++ (1-bit p) :: t := by
    obtain ⟨t, ht⟩ := word_head (1-bit p) k 0 fs hk
    refine ⟨t, ?_⟩
    rw [show (1 : ℕ) = bit 0 by rfl, word_zeros]
    simp only [Nat.zero_add, word.eq_2 (bit p), Nat.add_zero, ht]
    simp [pre, List.append_assoc, show bit 0 = 1 by rfl]
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  rw [hs, ht] at hl ⊢
  have hlen : s.length = t.length := by simpa using hl
  have hb : bit p = 0 ∨ bit p = 1 := by unfold bit; split <;> simp
  rcases hb with hb | hb
  · simp only [hb, Nat.sub_zero]
    apply value_lt_at _ _ _ _ hlen
    intro d hd
    apply word_binary (b := 1) (by decide) k (List.replicate p 0 ++ e::es)
    rw [hs]
    simp [hd]
  · simp only [hb, Nat.sub_self, Nat.one_ne_zero, if_false]
    apply value_lt_at _ _ _ _ hlen.symm
    intro d hd
    apply word_binary (b := 1) (by decide) k (List.replicate p 0 ++ 0::0::fs)
    rw [ht]
    simp [hd]

private theorem word_head_of_ne_nil (k : ℕ) (es : List ℕ) (hk : 0 < k)
    (he : es ≠ []) : ∃ t, word 1 k es = 1 :: t := by
  cases es with
  | nil => contradiction
  | cons e es => exact word_head _ _ _ _ hk

private theorem word_A175046 (es : List ℕ) (he : es ≠ []) :
    A175046 (value (word 1 1 es)) = value (word 1 2 es) := by
  unfold A175046
  cases es with
  | nil => contradiction
  | cons e es => rw [word_value_digits 1 _ _ (by decide)]; unfold value; rw [dup_word (by decide)]

private theorem render (i m j : ℕ) (h : j < i ∨ i+m ≤ j) :
    (List.range' i m).flatMap
        (fun a => if a % 2 = 0 then [1, 1] else if a = j then [0, 0, 0] else [0, 0]) =
      word (bit i) 2 (List.replicate m 0) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [List.range'_succ, List.flatMap_cons, List.replicate_succ, word, ← bit_succ,
      ih (i+1) (by omega), if_neg (show i ≠ j by omega)]
    by_cases he : i % 2 = 0 <;> simp [bit, he]

private theorem blocks_plain (m : ℕ) : word 1 2 (List.replicate m 0) = blocks m m := by
  rw [blocks, List.range_eq_range', render 0 m m (by omega)]; rfl

private theorem blocks_extra (p q : ℕ) (hb : bit p = 0) :
    word 1 2 (List.replicate p 0 ++ 1 :: List.replicate q 0) =
      blocks (p+1+q) p := by
  have hp : p % 2 ≠ 0 := by unfold bit at hb; split at hb <;> omega
  rw [blocks, List.range_eq_range', show p+1+q = p+(q+1) by omega,
    ← List.range'_append, List.flatMap_append, render 0 p p (by omega),
    Nat.zero_add, one_mul, List.range'_succ, List.flatMap_cons, render (p+1) q p (by omega),
    show (1:ℕ) = bit 0 by rfl, word_zeros]
  simp [word, bit_succ, hp, hb, show bit 0 = 1 by rfl]

private theorem record_word (es : List ℕ) (hes : es ≠ [])
    (hr : IsRecord (value (word 1 1 es))) :
    ∃ m j, 1 ≤ m ∧ word 1 2 es = blocks m j := by
  by_cases hz : es.sum = 0
  · have hm : 1 ≤ es.length := by cases es <;> simp_all
    exact ⟨es.length, es.length, hm, by
      conv_lhs => rw [zeros_of_sum_zero es hz]
      exact blocks_plain _⟩
  obtain ⟨p, e, t, rfl, he⟩ := first_extra es (by omega)
  let es := List.replicate p 0 ++ e :: t
  change IsRecord (value (word 1 1 es)) at hr
  have hs : es.sum = e + t.sum := by simp [es]
  have hlen : es.length = p + 1 + t.length := by simp [es]; omega
  let n := es.length + es.sum
  have hin : (word 1 1 es).length = n := by simp [word_length, n]
  have hout : (word 1 2 es).length = 2 * es.length + es.sum := word_length _ _ _
  by_cases done : bit p = 0 ∧ es.sum = 1
  · refine ⟨p+1+t.length, p, by omega, ?_⟩
    rw [show e = 1 by omega]
    conv_lhs => rw [zeros_of_sum_zero t (by omega)]
    exact blocks_extra _ _ done.1
  -- If the first repeated digit is one, use the alternating word of the
  -- same length. If it is zero, use the alternating word one digit shorter.
  let m := if bit p = 0 then n-1 else n
  have bounds : p + 2 ≤ m ∧ m ≤ n ∧ 2 * es.length + es.sum ≤ 2*m := by
    unfold m n
    split <;> omega
  have hm : List.replicate m (0:ℕ) ≠ [] := by simp; omega
  have alt (k : ℕ) : (word 1 k (List.replicate m 0)).length = k*m := by simp [word_length]
  have cmp (k : ℕ) (hk : 0 < k) := alt_compare k p e m t hk he bounds.1
  have earlier : value (word 1 1 (List.replicate m 0)) < value (word 1 1 es) := by
    by_cases hb : bit p = 0
    · exact value_lt_of_length (word_binary (by decide) _ _)
        (word_head_of_ne_nil _ _ (by decide) hes) (by rw [alt, hin]; unfold m; rw [if_pos hb]; omega)
    · have h := cmp 1 (by decide) (by rw [alt]; change (word 1 1 es).length = _; simp [hin,m,hb])
      rwa [if_neg hb] at h
  have h := hr.2 _ (value_pos (word_head_of_ne_nil 1 _ (by decide) hm)) earlier
  rw [word_A175046 _ hm, word_A175046 _ hes] at h
  exfalso
  apply Nat.lt_asymm h
  rcases lt_or_eq_of_le bounds.2.2 with hl | hl
  · exact value_lt_of_length (word_binary (by decide) _ _)
      (word_head_of_ne_nil _ _ (by decide) hm) (by rw [alt, hout]; exact hl)
  · have hb : bit p = 0 := by by_contra h; simp [m,h,n] at hl; omega
    have le := cmp 2 (by decide) (by rw [alt]; exact hout.trans hl)
    rwa [if_pos hb] at le

end OMA.S_oeis_a319424

open OMA.S_oeis_a319424 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319424.main := by
  intro n hr
  have hn : n ≠ 0 := by have := hr.1; omega
  have htail : (Nat.digits 2 n).reverse ≠ [] := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr hn
  obtain ⟨c, s, hc⟩ := List.exists_cons_of_ne_nil htail
  have hcr := congrArg List.reverse hc
  simp at hcr
  have hc2 : c < 2 := Nat.digits_lt_base (by decide) (by rw [hcr]; simp)
  have hc0 := Nat.getLast_digit_ne_zero 2 hn
  have hc1 : c = 1 := by
    have h : (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) = c := by
      simp [hcr]
    omega
  subst c
  obtain ⟨e, es, hw⟩ := encode s (b := 1) (by decide) (fun d hd =>
    Nat.digits_lt_base (by decide) (by rw [hcr]; simp [hd]))
  have hv : value (word 1 1 (e::es)) = n := by
    rw [value, hw, ← hc, List.reverse_reverse, Nat.ofDigits_digits]
  obtain ⟨m, j, hm, hb⟩ := record_word (e::es) (by simp) (hv ▸ hr)
  refine ⟨m, j, hm, ?_⟩
  rw [← hv, word_A175046 _ (by simp), word_value_digits _ _ _ (by decide),
    List.reverse_reverse, hb]
