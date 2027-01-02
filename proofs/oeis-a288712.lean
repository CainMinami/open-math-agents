import OMAStatements.S_oeis_a288712
import Mathlib

/-!
Proof idea. Every iterate is a concatenation of the 2-blocks A = 00 and B = 10, and on blocks
the mapping is the Fibonacci morphism A -> BA, B -> A. Write G(v) = (1 - √5) #A(v) + 2 #B(v);
then G(τ v) = ((1 - √5)/2) G(v), and every prefix of τ v is τ (prefix of v), possibly followed
by one B. By induction on the iterate, G of every prefix lies in [-2, 1 + √5]. In the binary word
the ones sit exactly at the starts of the B-blocks, so at the n-th zero p we get
n + #B(first ⌈p/2⌉ blocks) = p, and the invariant gives 3 - 2√5 ≤ (√5 - 1) n - p ≤ 3 - √5.
This gives the limit and, with p an integer at n = 1, both strict inequalities.
-/

namespace OMA.P288712

open OMA.S_oeis_a288712 Filter Topology

/-- Blocks: `false` is the block 00 and `true` the block 10. -/
def code (u : List Bool) : List ℕ := u.flatMap fun b => [b.toNat, 0]

/-- The mapping on blocks: 00 -> (10)(00), 10 -> (00). -/
def tau (u : List Bool) : List Bool := u.flatMap fun b => bif b then [false] else [true, false]

/-- The iterates on blocks. -/
def T : ℕ → List Bool
  | 0 => [false]
  | k + 1 => tau (T k)

lemma w_eq (k : ℕ) : w k = code (T k) := by
  have h : ∀ u, step (code u) = code (tau u) := fun u => by
    induction u with
    | nil => rfl
    | cons b t ih => cases b <;> simp_all [code, tau, step]
  induction k with
  | zero => rfl
  | succ k ih => rw [w, T, ih, h]

lemma T_prefix_odd {i K : ℕ} (h : i ≤ K) : T (2 * i + 1) <+: T (2 * K + 1) := by
  have h2 : ∀ k, T k <+: T (k + 2) := fun k => by
    induction k with
    | zero => exact ⟨[true, false], rfl⟩
    | succ k ih => exact ih.flatMap _
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (h2 _)

lemma tau_counts (u : List Bool) :
    (tau u).count false = u.length ∧ (tau u).count true = u.count false := by
  induction u with
  | nil => simp [tau]
  | cons b t ih => cases b <;> simp_all [tau]

lemma length_T (k : ℕ) : k < (T k).length ∧ 0 < (T k).count false := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := List.count_false_add_count_true (tau (T k))
    simp only [tau_counts] at h
    rw [T, (tau_counts _).1]
    omega

lemma length_code (u : List Bool) : (code u).length = 2 * u.length := by
  simp [code, List.length_flatMap, mul_comm]

/-- Odd positions of the binary word are 0. -/
lemma code_odd (u : List Bool) (j : ℕ) : (code u).getD (2 * j + 1) 0 = 0 := by
  induction u generalizing j with
  | nil => rfl
  | cons b t ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- Zeros among the first N letters, against the B-blocks among the first ⌈N/2⌉ blocks. -/
lemma zeros_code (u : List Bool) (N : ℕ) (h : N ≤ 2 * u.length) :
    ((code u).take N).count 0 + (u.take ((N + 1) / 2)).count true = N := by
  induction u generalizing N with
  | nil => simp_all
  | cons b t ih =>
    rcases N with _ | _ | N
    · rfl
    · cases b <;> rfl
    · rw [List.length_cons] at h
      have := ih N (by omega)
      rw [show (N + 2 + 1) / 2 = (N + 1) / 2 + 1 by omega]
      cases b <;> simp [code] at this ⊢ <;> omega

lemma sqrt5_bounds : √5 ^ 2 = 5 ∧ 2 < √5 ∧ √5 < 7 / 3 :=
  ⟨Real.sq_sqrt (by norm_num), Real.lt_sqrt_of_sq_lt (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The discrepancy functional, doubled. -/
noncomputable def G (u : List Bool) : ℝ := (1 - √5) * u.count false + 2 * u.count true

lemma G_tau (u : List Bool) : G (tau u) = (1 - √5) / 2 * G u := by
  simp only [G, tau_counts, ← List.count_false_add_count_true u, Nat.cast_add]
  linear_combination (-(u.count false : ℝ) / 2) * sqrt5_bounds.1

lemma decomp (V : List Bool) (j : ℕ) :
    ∃ m, (tau V).take j = tau (V.take m) ∨ (tau V).take j = tau (V.take m) ++ [true] := by
  induction V generalizing j with
  | nil => exact ⟨0, .inl List.take_nil⟩
  | cons b V ih =>
    rcases j with _ | j
    · exact ⟨0, .inl rfl⟩
    cases b
    · rcases j with _ | j
      · exact ⟨0, .inr rfl⟩
      obtain ⟨m, hm⟩ := ih j
      exact ⟨m + 1, by simp_all [tau]⟩
    · obtain ⟨m, hm⟩ := ih j
      exact ⟨m + 1, by simp_all [tau]⟩

lemma inv (k j : ℕ) : -2 ≤ G ((T k).take j) ∧ G ((T k).take j) ≤ 1 + √5 := by
  obtain ⟨hs, hs2, hs3⟩ := sqrt5_bounds
  induction k generalizing j with
  | zero => rcases j with _ | j <;> simp [T, G] <;> (try constructor) <;> linarith
  | succ k ih =>
    obtain ⟨m, hm⟩ := decomp (T k) j
    obtain ⟨hL, hU⟩ := ih m
    have h1 : ∀ x, G (x ++ [true]) = G x + 2 := fun x => by simp [G]; ring
    have hA := mul_nonneg (show 0 ≤ √5 - 1 by linarith) (sub_nonneg.2 hU)
    have hB := mul_nonneg (show 0 ≤ √5 - 1 by linarith) (show 0 ≤ G ((T k).take m) + 2 by linarith)
    rw [T]
    rcases hm with hm | hm <;> simp only [hm, h1, G_tau] <;> constructor <;> nlinarith

/-! ### Reading the letters -/

lemma count_eq (K q : ℕ) (hq : q ≤ K) :
    Nat.count (fun i => 1 ≤ i ∧ A288711 i = 0) (q + 1) = ((w (2 * K + 1)).take q).count 0 := by
  induction q with
  | zero => simp [Nat.count_succ]
  | succ q ih =>
    have h : w (2 * (q + 1) + 1) <+: w (2 * K + 1) := by
      simp only [w_eq]; exact (T_prefix_odd hq).flatMap _
    have hlen : q < (w (2 * (q + 1) + 1)).length := by
      rw [w_eq, length_code]; have := (length_T (2 * (q + 1) + 1)).1; omega
    rw [Nat.count_succ, ih (by omega), List.take_succ_eq_append_getElem (hlen.trans_le h.length_le),
      List.count_append]
    simp [A288711, List.getElem?_eq_getElem hlen, h.getElem hlen, List.count_singleton]

lemma infinite_zeros : {i | 1 ≤ i ∧ A288711 i = 0}.Infinite :=
  Set.infinite_of_forall_exists_gt fun j => ⟨2 * j + 2, ⟨by omega, by
    rw [A288711, w_eq]; exact code_odd _ j⟩, by omega⟩

/-- The core estimate: 3 - 2√5 ≤ (√5 - 1) n - a(n) ≤ 3 - √5. -/
lemma core (n : ℕ) (hn : 1 ≤ n) :
    3 - 2 * √5 ≤ (√5 - 1) * n - a n ∧ (√5 - 1) * n - a n ≤ 3 - √5 := by
  have hc : Nat.count (fun i => 1 ≤ i ∧ A288711 i = 0) (a n + 1) = n := by
    rw [a, Nat.count_succ, Nat.count_nth_of_infinite infinite_zeros,
      if_pos (Nat.nth_mem_of_infinite infinite_zeros _)]
    omega
  rw [count_eq _ _ le_rfl, w_eq] at hc
  generalize a n = P at hc ⊢
  have hV := (length_T (2 * P + 1)).1
  have hz := zeros_code (T (2 * P + 1)) P (by omega)
  have hI := inv (2 * P + 1) ((P + 1) / 2)
  have hcb := List.count_false_add_count_true ((T (2 * P + 1)).take ((P + 1) / 2))
  rw [List.length_take_of_le (by omega)] at hcb
  have h1 : P ≤ 2 * ((P + 1) / 2) := by omega
  have h2 : 2 * ((P + 1) / 2) ≤ P + 1 := by omega
  generalize (P + 1) / 2 = J at *
  rw [hc] at hz
  unfold G at hI
  generalize ((T (2 * P + 1)).take J).count true = b at *
  generalize ((T (2 * P + 1)).take J).count false = c at *
  rify at h1 h2 hz hcb
  obtain ⟨hs, hs2, hs3⟩ := sqrt5_bounds
  have e : (√5 - 1) * n - P = (√5 - 2) * (P - 2 * J) - (3 - √5) / 2 * ((1 - √5) * c + 2 * b) := by
    rw [← hz, ← hcb]; linear_combination (c : ℝ) / 2 * hs
  have h2s : 0 ≤ √5 - 2 := by linarith
  have h3s : 0 ≤ 3 - √5 := by linarith
  constructor
  · nlinarith [mul_nonneg h2s (show (0 : ℝ) ≤ P - 2 * J + 1 by linarith),
      mul_nonneg h3s (sub_nonneg.2 hI.2)]
  · nlinarith [mul_nonneg h2s (sub_nonneg.2 h1),
      mul_nonneg h3s (show 0 ≤ (1 - √5) * c + 2 * b + 2 by linarith [hI.1])]

end OMA.P288712

open OMA.S_oeis_a288712 OMA.P288712 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288712.main := by
  obtain ⟨-, hs2, hs3⟩ := sqrt5_bounds
  refine ⟨?_, fun n hn => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 3))
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hL, hU⟩ := core n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Real.norm_eq_abs, div_sub' hnpos.ne', abs_div, Nat.abs_cast]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨hL, hU⟩ := core n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [sub_div' hnpos.ne', lt_div_iff₀ hnpos, div_lt_iff₀ hnpos]
    refine ⟨?_, by linarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]⟩
    rcases hn.eq_or_lt with rfl | h2
    · have : a 1 < 3 := by exact_mod_cast (show (a 1 : ℝ) < 3 by push_cast at hL; linarith)
      have : (a 1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ this
      push_cast; linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
