import OMAStatements.S_oeis_a266412
import Mathlib

/-!
Proof of van Tol's conjecture on A266412: a(2^(k-1)+1) = 2^k.
Hofstadter-Conway facts proved from the recurrence: n <= 2 g n, g n <= n,
unit steps, g m <= 2^k for m <= 2^(k+1), 2 g n = n only at powers of two.
Then by induction on j: used(2^(j+1)-1) = [1, 2^(j+1)] minus {2^j+1}.
-/

section
open OMA.S_oeis_a266412

theorem g_bd : ∀ n, n ≤ 2 * g n ∧ g n ≤ n
  | 0 | 1 | 2 => by simp [g]
  | m + 3 => by
    have h := g_bd (m + 2)
    rw [g, min_eq_left h.2, max_eq_left (by omega)]
    have := g_bd (g (m + 2))
    have := g_bd (m + 3 - g (m + 2))
    omega

theorem g_rec (n : ℕ) : g (n + 3) = g (g (n + 2)) + g (n + 3 - g (n + 2)) := by
  have h := g_bd (n + 2)
  rw [g, min_eq_left h.2, max_eq_left (by omega)]

theorem g_mono : ∀ n, g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1
  | 0 | 1 | 2 => by simp [g]
  | m + 3 => by
    have := g_bd (m + 2)
    have := g_mono (m + 2)
    have := g_mono (g (m + 2))
    have := g_mono (m + 3 - g (m + 2))
    have := g_rec (m + 1)
    have := g_rec m
    rcases (g_mono (m + 2)).1.eq_or_lt with h | h <;> grind

theorem g_up : ∀ m k, m ≤ 2 ^ (k + 1) → g m ≤ 2 ^ k
  | 0, _, _ | 1, _, _ | 2, _, _ => by simp [g, Nat.one_le_two_pow]
  | m + 3, 0, h => by simp at h
  | m + 3, k + 1, h => by
    have := g_bd (m + 2)
    have := g_up (m + 2) (k + 1) (by omega)
    rw [pow_succ] at h
    rw [g_rec, pow_succ]
    have := g_up (g (m + 2)) k (by omega)
    have := g_up (m + 3 - g (m + 2)) k (by omega)
    omega

theorem g_tight : ∀ n, 0 < n → 2 * g n = n → ∃ i, n = 2 * 2 ^ i
  | 1, _, h => by simp [g] at h
  | 2, _, _ => ⟨0, rfl⟩
  | m + 3, _, h => by
    have := g_bd (m + 2)
    have := g_rec m
    have : g (m + 2) ≤ g (m + 3) := (g_mono (m + 2)).1
    have := g_bd (g (m + 2))
    have := g_bd (m + 3 - g (m + 2))
    obtain ⟨i, hi⟩ := g_tight (g (m + 2)) (by omega) (by omega)
    obtain ⟨j, hj⟩ := g_tight (m + 3 - g (m + 2)) (by omega) (by omega)
    exact ⟨i + 1, by rw [pow_succ]; omega⟩

theorem g_strict (k n : ℕ) (h1 : 2 ^ k < n) (h2 : n < 2 ^ (k + 1)) : n < 2 * g n := by
  refine (g_bd n).1.lt_of_ne fun h => ?_
  obtain ⟨i, rfl⟩ := g_tight n (by omega) h.symm
  rw [← pow_succ', Nat.pow_lt_pow_iff_right one_lt_two] at h1 h2
  omega

theorem used_block (j K : ℕ) (hK : 2 ^ (j + 1) = K) (h : used K = Finset.Icc 1 K) :
    ∀ t < K, used (K + t) ⊆ (Finset.Icc 1 (2 * K)).erase (K + 1) ∧ Finset.Icc 1 K ⊆ used (K + t) ∧
      (used (K + t)).card = K + t
  | 0, _ => ⟨fun x => by grind, h.ge, by simp [h]⟩
  | t + 1, ht => by
    obtain ⟨i1, i3, i4⟩ := used_block j K hK h t (by omega)
    have : 2 ^ (j + 1 + 1) = 2 * K := by rw [← hK, pow_succ']
    have hs := g_strict (j + 1) (K + t + 1) (by omega) (by omega)
    have := g_up (K + t + 1) (j + 1) (by omega)
    rw [← add_assoc, used, pick, if_neg (by omega)]
    generalize used (K + t) = U at *
    have x1 := Nat.nth_lt_of_lt_count (show c (K + t + 1) < Nat.count (fun m => 0 < m ∧ m ∉ U) (2 * K + 1) by
      rw [Nat.count_eq_card_filter_range]
      refine (?_ : _ < (Finset.Icc 1 (2 * K)).card - U.card).trans_le
        ((Finset.le_card_sdiff _ _).trans (Finset.card_le_card fun x => by grind))
      simp; unfold c; omega)
    have P : {m | 0 < m ∧ m ∉ U}.Infinite := (Set.Ioi_infinite 0).sdiff U.finite_toSet
    have x2 := Nat.nth_strictMono P (show 0 < c (K + t + 1) from Nat.sub_pos_of_lt hs)
    have := Nat.nth_mem_of_infinite P
    grind

theorem used_pow (j : ℕ) (hE : used (2 ^ (j + 1) - 1) = (Finset.Icc 1 (2 ^ (j + 1))).erase (2 ^ j + 1)) :
    A266411 (2 ^ (j + 1)) = 2 ^ j + 1 ∧ used (2 ^ (j + 1)) = Finset.Icc 1 (2 ^ (j + 1)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Nat.two_pow_pos (j + 1))
  rw [hm, Nat.add_sub_cancel] at hE
  rw [hm]
  have := g_up (m + 1) j hm.ge
  rw [pow_succ] at hm
  have hA : A266411 (m + 1) = 2 ^ j + 1 := by
    show pick (m + 1) (used m) = _
    rw [pick, if_neg (by omega), show c (m + 1) = 0 by unfold c; omega, Nat.nth_zero]
    refine IsLeast.csInf_eq ⟨⟨by omega, by simp [hE]⟩, fun x ⟨_, hx⟩ => ?_⟩
    simp [hE] at hx; omega
  refine ⟨hA, ?_⟩
  show insert (A266411 (m + 1)) (used m) = _
  rw [hA, hE, Finset.insert_erase (by simp; omega)]

theorem used_inv : ∀ j, used (2 ^ (j + 1) - 1) = (Finset.Icc 1 (2 ^ (j + 1))).erase (2 ^ j + 1)
  | 0 => rfl
  | j + 1 => by
    have := Nat.one_le_two_pow (n := j + 1)
    obtain ⟨b1, -, b2⟩ := used_block j _ rfl (used_pow j (used_inv j)).2 (2 ^ (j + 1) - 1) (by omega)
    rw [pow_succ' 2 (j + 1), show 2 * 2 ^ (j + 1) - 1 = 2 ^ (j + 1) + (2 ^ (j + 1) - 1) by omega]
    exact Finset.eq_of_subset_of_card_le b1 (by
      rw [Finset.card_erase_of_mem (by simp), Nat.card_Icc, b2]; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a266412.main := by
  rintro (_ | j) hk
  · omega
  refine IsLeast.csInf_eq ⟨⟨by positivity, (used_pow j (used_inv j)).1⟩, fun n ⟨hn, hAn⟩ => not_lt.1 fun hlt => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  have h1 := monotone_nat_of_le_succ (f := used) (fun _ => Finset.subset_insert _ _)
    (show m + 1 ≤ 2 ^ (j + 1) - 1 by omega) (Finset.mem_insert_self _ _)
  rw [used_inv j] at h1
  exact Finset.ne_of_mem_erase h1 hAn

end
