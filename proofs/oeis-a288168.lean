import OMAStatements.S_oeis_a288168

namespace OMA.S_oeis_a288168

lemma step_prefix {u v : List ℕ} (h : u <+: v) : step u <+: step v := by
  obtain ⟨w, rfl⟩ := h
  fun_induction step u with
  | case1 l ih => simpa [step] using ih
  | case2 l ih => simpa [step] using ih
  | case3 x l h0 h1 ih =>
    rcases x with _ | _ | x <;> rcases l with _ | ⟨_ | _, l⟩ <;> rcases w with _ | ⟨_ | _, w⟩ <;>
      simp_all [step]
  | case4 => simp

lemma step_length (u : List ℕ) : u.length ≤ (step u).length := by
  fun_induction step u <;> simp <;> omega

lemma step_inv (u : List ℕ) (h : ∀ x ∈ u, x ≤ 1) :
    (∀ x ∈ step u, x ≤ 1) ∧ (step u).IsChain fun a b => a = 0 ∨ b = 0 := by
  fun_induction step u <;> simp_all [List.isChain_cons, Nat.le_one_iff_eq_zero_or_eq_one]

lemma iter_prefix : ∀ n, iter n <+: iter (n + 1)
  | 0 => ⟨[1, 0], rfl⟩
  | n + 1 => step_prefix (iter_prefix n)

lemma iter_form : ∀ n, ∃ r, iter n = 0 :: 0 :: r ∧ n ≤ r.length
  | 0 => ⟨[], rfl, le_rfl⟩
  | n + 1 => by
    obtain ⟨r, hr, h⟩ := iter_form n
    have := step_length r
    exact ⟨1 :: 0 :: step r, by simp [iter, hr, step], by simp; omega⟩

lemma iter_inv : ∀ n, (∀ x ∈ iter n, x ≤ 1) ∧ (iter n).IsChain fun a b => a = 0 ∨ b = 0
  | 0 => by simp [iter]
  | n + 1 => step_inv _ (iter_inv n).1

lemma W_pair (n : ℕ) : W n = 0 ∨ W (n + 1) = 0 := by
  obtain ⟨r, hr, h⟩ := iter_form (n + 1)
  have hl : n + 1 < (iter (n + 1)).length := by simp [hr]; omega
  obtain ⟨t, ht⟩ := iter_prefix (n + 1)
  have e : W (n + 1) = (iter (n + 1)).getD (n + 1) 0 := by
    rw [W, ← ht, List.getD_append _ _ _ _ hl]
  rw [e, W, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (by omega)]
  exact (iter_inv _).2.getElem n hl

lemma zeros_infinite : {i | W i = 0}.Infinite :=
  Set.infinite_of_forall_exists_gt fun B =>
    (W_pair (B + 1)).elim (fun h => ⟨_, h, by omega⟩) fun h => ⟨_, h, by omega⟩

lemma count_zeros (m : ℕ) : m ≤ Nat.count (fun i => W i = 0) (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_succ, Nat.count_succ]
    have := W_pair (2 * m)
    split_ifs <;> omega

end OMA.S_oeis_a288168

open OMA.S_oeis_a288168 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288168.main :=
  by
    intro n hn
    have h1 : a n ≤ 2 * n := by
      have := Nat.nth_lt_of_lt_count (p := fun i => W i = 0) (k := n - 1) (n := 2 * n)
        (by have := count_zeros n; omega)
      unfold a; omega
    have h2 : n ≤ a n := by
      have : n - 1 ≤ Nat.nth (fun i => W i = 0) (n - 1) := (Nat.nth_strictMono zeros_infinite).id_le _
      unfold a; omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : (a n : ℝ) / n ≤ 2 := (div_le_iff₀ hn').2 (by exact_mod_cast h1)
    have e2 : 1 ≤ (a n : ℝ) / n := (le_div_iff₀ hn').2 (by simpa using h2)
    constructor <;> linarith
