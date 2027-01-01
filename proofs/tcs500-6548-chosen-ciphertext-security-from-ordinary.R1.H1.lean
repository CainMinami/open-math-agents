import OMAReductions.R_tcs500_6548_chosen_ciphertext_security_from_ordinary_R1
import Mathlib

open OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary
open OMA.R_tcs500_6548_chosen_ciphertext_security_from_ordinary_R1

private theorem ones_cons_eq {m n : ℕ} {xs ys : Bits}
    (h : ones m ++ (false :: xs) = ones n ++ (false :: ys)) : m = n ∧ xs = ys := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa [ones] using h
    | succ n => simp [ones, List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [ones, List.replicate_succ] at h
    | succ n =>
      simp only [ones, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hxy⟩ := ih h
      exact ⟨rfl, hxy⟩

private theorem pack_inj : ∀ xs ys : List Bits, pack xs = pack ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    simp only [pack, ones, List.flatMap_nil, List.flatMap_cons] at h
    cases hy : y.length <;> simp [hy, List.replicate_succ] at h
  | x :: xs, [], h => by
    simp only [pack, ones, List.flatMap_nil, List.flatMap_cons] at h
    cases hx : x.length <;> simp [hx, List.replicate_succ] at h
  | x :: xs, y :: ys, h => by
    simp only [pack, List.flatMap_cons, List.append_assoc, List.cons_append] at h
    obtain ⟨hlen, hrest⟩ := ones_cons_eq h
    have hsplit : x = y ∧ pack xs = pack ys := List.append_inj hrest hlen
    rw [hsplit.1, pack_inj xs ys hsplit.2]

private theorem pairCode_inj (x y : Bits × Bits) (h : pairCode x = pairCode y) : x = y := by
  have := pack_inj [x.1, x.2] [y.1, y.2] h
  simp only [List.cons.injEq, and_true] at this
  exact Prod.ext this.1 this.2

private theorem tagged_inj (a b : Option Bits) (h : tagged a = tagged b) : a = b := by
  cases a <;> cases b <;> simp [tagged] at h ⊢
  exact h

private theorem avg_nonneg (t : ℕ) (f : Bits → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg t f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf _) (by positivity)

private theorem avg_le_one (t : ℕ) (f : Bits → ℝ) (hf : ∀ x, f x ≤ 1) : avg t f ≤ 1 := by
  unfold avg
  have hden : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [div_le_one hden]
  calc ∑ x : Fin t → Bool, f (List.ofFn x)
      ≤ ∑ _ : Fin t → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ => hf _
    _ = (2 : ℝ) ^ t := by
        simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem session_length_le (ask reply : Proc) (pub coins : Bits) (cap : ℕ) :
    ∀ (j : ℕ) (h : Log), (session ask reply pub coins cap j h).length ≤ h.length + j
  | 0, h => by simp [session]
  | j + 1, h => by
    unfold session
    cases ask (pack [pub, coins, serial h]) with
    | nil => simp
    | cons b tail =>
      cases b with
      | false => simp
      | true =>
        dsimp only
        have ih := session_length_le ask reply pub coins cap j (h ++ [(tail.take cap, reply (tail.take cap))])
        simp only [List.length_append, List.length_singleton] at ih
        omega

private theorem tiny_iff_mul_le_one (f : ℕ → ℝ) (_hf : ∀ n, 0 ≤ f n) :
    tiny f ↔ ∀ k : ℕ, 1 ≤ k → ∃ t : ℕ, ∀ n ≥ t, (n : ℝ) ^ k * f n ≤ 1 := by
  constructor
  · intro ht k hk
    obtain ⟨t, ht⟩ := ht k hk
    refine ⟨max t 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hle := ht n (le_trans (le_max_left t 1) hn)
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)
    rwa [mul_one_div_cancel (ne_of_gt hn_pos)] at this
  · intro hm k hk
    obtain ⟨t, ht⟩ := hm k hk
    refine ⟨max t 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hle := ht n (le_trans (le_max_left t 1) hn)
    exact (le_div_iff₀' hn_pos).mpr hle

theorem OMA.solution : OMA.R_tcs500_6548_chosen_ciphertext_security_from_ordinary_R1.H1 :=
  ⟨pack_inj, pairCode_inj, tagged_inj,
    avg_nonneg, avg_le_one, session_length_le, tiny_iff_mul_le_one⟩
