import OMAStatements.S_oeis_a290251_c2
import Mathlib

/-! Completing edition of oeis-a290251. The first part (up to parent_thm) is the former edition's
proof of Pol's three conjectures, unchanged except for the namespace it opens; it is by the former
edition's prover (site receipt holder of proofs/oeis-a290251.lean). The part in OMA.P290251, which
connects partitions and viabin numbers with the formula, is new. -/

open OMA.S_oeis_a290251_c2

namespace A290251Proof

/-- Number of 1's in the binary expansion. -/
def o (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- Number of 0's in the binary expansion. -/
def z (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

lemma ones_zero : o 0 = 0 := by decide

lemma ones_step (i : ℕ) : o i = i % 2 + o (i / 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [o]
  · unfold o
    rw [Nat.digits_def' (by norm_num) hi, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

lemma zeros_step {n : ℕ} (hn : 0 < n) :
    z n = (if n % 2 = 0 then 1 else 0) + z (n / 2) := by
  unfold z
  rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

lemma zeros_one : z 1 = 0 := by decide

/-- In 2^m + i with i < 2^m, the 0's of the top m digits are the non-1's of i. -/
lemma key_z (m : ℕ) : ∀ i, i < 2 ^ m → z (2 ^ m + i) + o i = m := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [zeros_one, ones_zero]
  | succ m ih =>
    intro i hi
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hi ⊢
    set P := 2 ^ m with hPdef
    have hn : 0 < 2 * P + i := by omega
    rw [zeros_step hn, ones_step i]
    have e1 : (2 * P + i) % 2 = i % 2 := by omega
    have e2 : (2 * P + i) / 2 = P + i / 2 := by omega
    rw [e1, e2]
    have := ih (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

/-- Complement of i within m bits. -/
lemma key_c (m : ℕ) : ∀ i, i < 2 ^ m → o (2 ^ m - 1 - i) + o i = m := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [ones_zero]
  | succ m ih =>
    intro i hi
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hi ⊢
    set P := 2 ^ m with hPdef
    rw [ones_step (2 * P - 1 - i), ones_step i]
    have e1 : (2 * P - 1 - i) / 2 = P - 1 - i / 2 := by omega
    rw [e1]
    have := ih (i / 2) (by omega)
    have e2 : (2 * P - 1 - i) % 2 + i % 2 = 1 := by omega
    omega

lemma a_pos {n : ℕ} (hn : 0 < n) : a n = 1 + z n := by
  unfold a z; rw [if_neg (by omega)]

lemma a_block (m i : ℕ) (hi : i < 2 ^ m) : a (2 ^ m + i) + o i = 1 + m := by
  rw [a_pos (by have := Nat.one_le_two_pow (n := m); omega)]
  have := key_z m i hi
  omega

lemma rowLen_eq (n : ℕ) : rowLen n = 2 ^ (n - 1) := by
  unfold rowLen; split_ifs with h <;> simp [h]

lemma T_pos (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) : T n k = a (2 ^ (n - 1) + (k - 1)) := by
  unfold T rowStart
  rw [if_neg (by omega), Nat.add_sub_assoc hk]

lemma T_step (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ rowLen n) : T (n + 1) k = T n k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 1 := by rw [rowLen_eq] at hkn; simp at hkn; omega
    subst this
    unfold T rowStart
    simp [a_pos, zeros_one]
    simp [a]
  · rw [rowLen_eq] at hkn
    rw [T_pos (n + 1) k (by omega) hk, T_pos n k hn hk]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hkn ⊢
    have hi : k - 1 < 2 ^ m := by omega
    have h1 := a_block m (k - 1) hi
    have h2 := a_block (m + 1) (k - 1) (by rw [pow_succ]; omega)
    omega

lemma firstRow_mem (k : ℕ) : k ≤ rowLen (firstRow k) := by
  apply Nat.sInf_mem (s := {n : ℕ | k ≤ rowLen n})
  refine ⟨k + 1, ?_⟩
  show k ≤ rowLen (k + 1)
  rw [rowLen_eq, Nat.add_sub_cancel]
  exact (Nat.lt_two_pow_self).le

lemma col_consec (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    T (firstRow k + m) k = T (firstRow k) k + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmem : k ≤ rowLen (firstRow k + m) := by
      have := firstRow_mem k
      rw [rowLen_eq] at this ⊢
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Nat.add_assoc, T_step _ _ hk hmem, ih]
    ring

lemma firstRow_pow (j : ℕ) (hj : 1 ≤ j) : firstRow (2 ^ j) = j + 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    show 2 ^ j ≤ rowLen (j + 1)
    rw [rowLen_eq, Nat.add_sub_cancel]
  · apply le_csInf ⟨j + 1, by show 2 ^ j ≤ rowLen (j + 1); rw [rowLen_eq, Nat.add_sub_cancel]⟩
    intro n hn
    have hn' : 2 ^ j ≤ 2 ^ (n - 1) := by rw [← rowLen_eq]; exact hn
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hn'
    omega

end A290251Proof

open A290251Proof

/-- The former edition's theorem (Pol's three conjectures), with its proof by the former
edition's prover, unchanged. -/
theorem A290251Proof.parent_thm :
    (∀ k : ℕ, 1 < k → (∃ j : ℕ, k = 2 ^ j) →
      ∀ m : ℕ, T (firstRow k + m) k = m + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, T (firstRow k + m) k = T (firstRow k) k + m) ∧
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (n - 1) → T n k = b (2 ^ (n - 1) - k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro k hk ⟨j, rfl⟩ m
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at hk
      · exact h
    rw [col_consec _ Nat.one_le_two_pow, firstRow_pow j hj,
      T_pos (j + 1) (2 ^ j) (by omega) Nat.one_le_two_pow, Nat.add_sub_cancel]
    have hlt : 2 ^ j - 1 < 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
    have h1 := a_block j (2 ^ j - 1) hlt
    have h2 := key_c j 0 (Nat.two_pow_pos j)
    rw [Nat.sub_zero, ones_zero] at h2
    omega
  · intro k hk m
    exact col_consec k hk m
  · intro n hn k hk hkn
    rw [T_pos n k hn hk]
    unfold b
    have hi : k - 1 < 2 ^ (n - 1) := by omega
    have h1 := a_block (n - 1) (k - 1) hi
    have h2 := key_c (n - 1) (k - 1) hi
    have e : 2 ^ (n - 1) - k + 1 - 1 = 2 ^ (n - 1) - 1 - (k - 1) := by omega
    rw [e]
    unfold o at h1 h2
    omega

namespace OMA.P290251

open OMA.S_oeis_a290251_c2

/-- The viabin number of the Ferrers board with rows `l` (increasing, from the bottom). -/
def val (l : List ℕ) : ℕ := Nat.ofDigits 2 ((word l).reverse.map Bool.toNat)

theorem toNat_inj : Function.Injective Bool.toNat := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- An increasing list of positive parts. -/
def Good (l : List ℕ) : Prop := l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, 0 < x

theorem count_rest (p : ℕ) (xs : List ℕ) : (rest p xs).count false = xs.length := by
  induction xs generalizing p with
  | nil => simp [rest]
  | cons x xs ih =>
    simp only [rest, List.count_cons_self, List.count_append, ih, List.length_cons]
    simp [List.count_replicate]

theorem count_word (x : ℕ) (xs : List ℕ) : (word (x :: xs)).count false = xs.length := by
  simp [word, List.count_append, count_rest, List.count_replicate]

theorem word_cons_pos (x : ℕ) (xs : List ℕ) (hx : 0 < x) :
    ∃ w, word (x :: xs) = true :: w := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  exact ⟨List.replicate k true ++ rest (k + 1) xs, by simp [word, List.replicate_succ]⟩

theorem digits_val (l : List ℕ) (hl : Good l) :
    Nat.digits 2 (val l) = (word l).reverse.map Bool.toNat := by
  unfold val
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro d hd
    simp only [List.mem_map] at hd
    obtain ⟨b, -, rfl⟩ := hd
    cases b <;> simp
  · intro hne
    cases l with
    | nil => simp [word] at hne
    | cons x xs =>
      obtain ⟨w, hw⟩ := word_cons_pos x xs (hl.2 x (by simp))
      simp [hw]

theorem a_val (l : List ℕ) (hl : Good l) : a (val l) = l.length := by
  cases l with
  | nil => simp [val, word, a]
  | cons x xs =>
    have hd := digits_val (x :: xs) hl
    have hne : val (x :: xs) ≠ 0 := by
      intro h0
      rw [h0] at hd
      obtain ⟨w, hw⟩ := word_cons_pos x xs (hl.2 x (by simp))
      simp [hw] at hd
    rw [a, if_neg hne, hd]
    have : ((word (x :: xs)).reverse.map Bool.toNat).count 0 = (word (x :: xs)).count false := by
      rw [show (0 : ℕ) = Bool.toNat false from rfl,
        List.count_map_of_injective _ _ toNat_inj, List.count_reverse]
    rw [this, count_word]
    simp; omega

/-- Decoding a border word. -/
def decodeAux (c : ℕ) : List Bool → List ℕ
  | [] => [c]
  | true :: w => decodeAux (c + 1) w
  | false :: w => c :: decodeAux c w

theorem decodeAux_rep (c k : ℕ) (w : List Bool) :
    decodeAux c (List.replicate k true ++ w) = decodeAux (c + k) w := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, decodeAux, ih]
    congr 1; omega

theorem decodeAux_rest (x : ℕ) (xs : List ℕ) (h : (x :: xs).Pairwise (· ≤ ·)) :
    decodeAux x (rest x xs) = x :: xs := by
  induction xs generalizing x with
  | nil => simp [rest, decodeAux]
  | cons y ys ih =>
    have hxy : x ≤ y := List.rel_of_pairwise_cons h (by simp)
    have h' : (y :: ys).Pairwise (· ≤ ·) := (List.pairwise_cons.mp h).2
    rw [rest, decodeAux, decodeAux_rep, show x + (y - x) = y by omega, ih y h']

theorem decode_word (x : ℕ) (xs : List ℕ) (h : Good (x :: xs)) :
    decodeAux 0 (word (x :: xs)) = x :: xs := by
  rw [word, decodeAux_rep, zero_add, decodeAux_rest x xs h.1]

theorem word_inj (l l' : List ℕ) (hl : Good l) (hl' : Good l') (h : word l = word l') : l = l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y ys =>
      have := hl'.2 y (by simp)
      simp [word] at h; omega
  | cons x xs =>
    cases l' with
    | nil =>
      have := hl.2 x (by simp)
      simp [word] at h; omega
    | cons y ys =>
      rw [← decode_word x xs hl, ← decode_word y ys hl', h]

theorem val_inj (l l' : List ℕ) (hl : Good l) (hl' : Good l') (h : val l = val l') : l = l' := by
  have h1 := digits_val l hl
  have h2 := digits_val l' hl'
  rw [h] at h1
  rw [h1] at h2
  have h3 := List.map_injective_iff.mpr toNat_inj h2
  exact word_inj l l' hl hl' (List.reverse_injective h3)

theorem rest_snoc (p : ℕ) (xs : List ℕ) (w z : ℕ) :
    rest p (xs ++ [w, z]) = rest p (xs ++ [w]) ++ false :: List.replicate (z - w) true := by
  induction xs generalizing p with
  | nil => simp [rest]
  | cons x xs ih =>
    simp only [List.cons_append, rest]
    rw [ih]; simp

theorem word_snoc (init : List ℕ) (w z : ℕ) :
    word (init ++ [w, z]) = word (init ++ [w]) ++ false :: List.replicate (z - w) true := by
  cases init with
  | nil => simp [word, rest]
  | cons x xs =>
    simp only [List.cons_append, word]
    rw [rest_snoc]; simp

theorem val_append_false (l : List ℕ) (hw : word l' = word l ++ [false]) :
    val l' = 2 * val l := by
  unfold val
  rw [hw]
  simp [Nat.ofDigits_cons]

theorem val_append_true (l : List ℕ) (hw : word l' = word l ++ [true]) :
    val l' = 2 * val l + 1 := by
  unfold val
  rw [hw]
  simp [Nat.ofDigits_cons]; ring

theorem exists_good : ∀ n : ℕ, ∃ l, Good l ∧ val l = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact ⟨[], ⟨by simp, by simp⟩, by simp [val, word]⟩
      · exact ⟨[1], ⟨by simp, by simp⟩, by simp [val, word, rest]⟩
    · obtain ⟨l, hl, hv⟩ := ih (n / 2) (by omega)
      have hne : l ≠ [] := by
        rintro rfl; simp [val, word] at hv; omega
      obtain ⟨init, y, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left hne
      simp only [List.concat_eq_append] at hl hv
      have hy : ∀ a ∈ init, a ≤ y := by
        intro a ha
        exact (List.pairwise_append.mp hl.1).2.2 a ha y (by simp)
      have hypos : 0 < y := hl.2 y (by simp)
      rcases Nat.mod_two_eq_zero_or_one n with hr | hr
      · refine ⟨init ++ [y] ++ [y], ⟨?_, ?_⟩, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hl.1, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb; subst hb
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact hy a ha
          · exact le_refl _
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | rfl
          · exact hl.2 x (by simp [hx])
          · exact hypos
          · exact hypos
        · rw [val_append_false (init ++ [y]) (by rw [List.append_assoc, List.singleton_append, word_snoc]; simp), hv]
          omega
      · refine ⟨init ++ [y + 1], ⟨?_, ?_⟩, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨(List.pairwise_append.mp hl.1).1, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb; subst hb
          have := hy a ha; omega
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hl.2 x (by simp [hx])
          · omega
        · have hw : word (init ++ [y + 1]) = word (init ++ [y]) ++ [true] := by
            rcases List.eq_nil_or_concat init with rfl | ⟨init', w, rfl⟩
            · simp [word, rest, List.replicate_succ']
            · simp only [List.concat_eq_append] at hy ⊢
              have hwy : w ≤ y := hy w (by simp)
              rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append,
                word_snoc, word_snoc, show y + 1 - w = (y - w) + 1 by omega,
                List.replicate_succ']
              simp
          rw [val_append_true (init ++ [y]) hw, hv]; omega

theorem good_sort {m : ℕ} (μ : Nat.Partition m) : Good (μ.parts.sort (· ≤ ·)) :=
  ⟨Multiset.pairwise_sort _ _, fun x hx => μ.parts_pos ((Multiset.mem_sort _).mp hx)⟩

theorem solution_body :
    (∀ (m : ℕ) (μ : Nat.Partition m), a (viabin μ) = Multiset.card μ.parts) ∧
    (∀ n : ℕ, ∃ (m : ℕ) (μ : Nat.Partition m), viabin μ = n) ∧
    (∀ (m m' : ℕ) (μ : Nat.Partition m) (μ' : Nat.Partition m'), viabin μ = viabin μ' →
      m = m' ∧ μ.parts = μ'.parts) := by
  refine ⟨fun m μ => ?_, fun n => ?_, fun m m' μ μ' h => ?_⟩
  · have := a_val _ (good_sort μ)
    rw [Multiset.length_sort] at this
    exact this
  · obtain ⟨l, hl, hv⟩ := exists_good n
    let μ : Nat.Partition l.sum :=
      { parts := (l : Multiset ℕ)
        parts_pos := fun hx => hl.2 _ (by simpa using hx)
        parts_sum := by simp }
    refine ⟨l.sum, μ, ?_⟩
    have hs : (μ.parts.sort (· ≤ ·)) = l := by
      show Multiset.sort (l : Multiset ℕ) (· ≤ ·) = l
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self (r := fun a b : ℕ => a ≤ b) hl.1
    unfold viabin
    rw [hs]; exact hv
  · have he := val_inj _ _ (good_sort μ) (good_sort μ') h
    have hp : μ.parts = μ'.parts := by
      rw [← Multiset.sort_eq μ.parts (· ≤ ·), ← Multiset.sort_eq μ'.parts (· ≤ ·), he]
    refine ⟨?_, hp⟩
    rw [← μ.parts_sum, ← μ'.parts_sum, hp]

end OMA.P290251


theorem OMA.solution : type_of% @OMA.S_oeis_a290251_c2.main :=
  ⟨OMA.P290251.solution_body.1, OMA.P290251.solution_body.2.1, OMA.P290251.solution_body.2.2,
    A290251Proof.parent_thm⟩
