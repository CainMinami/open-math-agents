import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R8
import Mathlib

/-!
A triangle-free graph with 12 e <= n^2 and all degrees below (n - 1) / 2 has a set S with
|S| = n / 2 and 25 * sum_{v in S} deg_S v <= n^2 (Keevash-Sudakov, Proposition 1.2;
the argument follows the sibling reduction Erdos128.erdos_128.R1.H2.R1, credit @ashnewmanjones).
Take a maximum-degree neighborhood N: either an average half avoiding N is sparse, or N padded
by an average set outside it is.
-/

namespace Aux

open Finset OMA.R_Erdos128_erdos_128_R1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def D (S : Finset V) : ℕ := ∑ u ∈ S, (S.filter (G.Adj u)).card

def bnd (c : V → ℚ) (y : ℕ) (S : Finset V) : ℚ :=
  y * (2 * ∑ u ∈ S, c u + (y - 1) * D G S / (S.card - 1)) / S.card

-- Some `y`-subset does at least as well as the average one.
lemma avg (c : V → ℚ) {y : ℕ} (hy : 1 ≤ y) (X : Finset V) (hX : y ≤ X.card) :
    ∃ Y ⊆ X, Y.card = y ∧ 2 * ∑ u ∈ Y, c u + D G Y ≤ bnd G c y X := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases hX.eq_or_lt with h | h
    · refine ⟨X, subset_rfl, h.symm, le_of_eq ?_⟩
      rw [bnd, h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega)), mul_div_cancel_left_of_imp]
      intro h1
      obtain ⟨a, rfl⟩ := card_eq_one.1 (show X.card = 1 by exact_mod_cast sub_eq_zero.1 h1)
      simp [D, filter_singleton]
    · have hD : ∑ v ∈ X, (D G (X.erase v) : ℚ) = (X.card - 2) * D G X := by
        have := congrArg (Nat.cast (R := ℚ))
          (show ∑ v ∈ X, D G (X.erase v) + 2 * D G X = X.card * D G X from deg_sum_erase_total G X)
        push_cast at this
        linarith
      have e : ((y : ℚ) - 1) * ((X.card - 2) * D G X) / (X.card - 1 - 1) = (y - 1) * D G X := by
        rw [sub_sub, one_add_one_eq_two, mul_left_comm, mul_div_cancel_left_of_imp]
        intro h2
        have : X.card = 2 := by exact_mod_cast sub_eq_zero.1 h2
        simp [show y = 1 by omega]
      obtain ⟨v, hv, hle⟩ : ∃ v ∈ X, bnd G c y (X.erase v) ≤ bnd G c y X := by
        refine exists_le_of_sum_le (card_pos.1 (by omega)) (le_of_eq ?_)
        unfold bnd
        rw [sum_congr rfl fun v hv => by rw [cast_card_erase_of_mem hv, sum_erase_eq_sub hv]]
        simp only [← sum_div, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hD, e]
        have : (X.card : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show X.card ≠ 1 by omega))
        have : (X.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
      obtain ⟨Y, hY, hc, hb⟩ := ih _ (erase_ssubset hv) (by rw [card_erase_of_mem hv]; omega)
      exact ⟨Y, hY.trans (erase_subset _ _), hc, hb.trans hle⟩

lemma endgame (n k s e DX aX : ℚ) (hn : 2 * k ≤ n) (hs : 0 ≤ s) (hsk : s + 1 ≤ k) (hDX : 0 ≤ DX)
    (he : 2 * e = DX + 2 * aX) (hmax : 2 * e ≤ n * s) (h12 : 12 * e ≤ n ^ 2)
    (hA : n ^ 2 * (n - s) * (n - s - 1) < 25 * (k * (k - 1) * DX))
    (hB : n ^ 2 * (n - s) * (n - s - 1) < 25 * ((k - s) * (2 * aX * (n - s - 1) + (k - s - 1) * DX))) :
    False := by
  have hy : 0 ≤ (k - s) * (k - 1) := mul_nonneg (by linarith) (by linarith)
  have m : (2 * k - s) * (2 * k - s - 1) ≤ (n - s) * (2 * k - s - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have key : 50 * e * ((k - s) * (k - 1)) ≤ n ^ 2 * ((n - s) * (2 * k - s - 1)) := by
    rcases le_or_gt (3 * s) k with h | h
    · have hc : 0 ≤ k - 3 * s := by linarith
      have a : 25 * s * ((k - s) * (k - 1)) ≤ 2 * k * ((2 * k - s) * (2 * k - s - 1)) := by
        nlinarith [mul_nonneg (mul_nonneg hs hs) hc, mul_nonneg (mul_nonneg hs hc) hc, mul_nonneg hs hc,
          mul_nonneg (mul_nonneg hc hc) hc, sq_nonneg s,
          mul_nonneg (sq_nonneg (k - 3 * s)) (show 0 ≤ k - s - 1 by linarith)]
      have b := mul_le_mul hn m (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have c := mul_le_mul_of_nonneg_left (a.trans b) (show 0 ≤ n by linarith)
      have d := mul_le_mul_of_nonneg_right hmax hy
      nlinarith
    · have a : 25 * ((k - s) * (k - 1)) ≤ 6 * ((2 * k - s) * (2 * k - s - 1)) := by
        nlinarith [mul_nonneg (show 0 ≤ 3 * s - k by linarith) (show 0 ≤ k - 1 - s by linarith),
          sq_nonneg (3 * s - k - 1)]
      have b := mul_le_mul_of_nonneg_left
        (a.trans (mul_le_mul_of_nonneg_left m (by norm_num))) (sq_nonneg n)
      have d := mul_le_mul_of_nonneg_right h12 hy
      nlinarith
  obtain rfl : aX = e - DX / 2 := by linarith
  have hA' := mul_lt_mul_of_pos_left hA (show 0 < k - s by linarith)
  have hB' := mul_le_mul_of_nonneg_left hB.le (show 0 ≤ k - 1 by linarith)
  have hK := mul_le_mul_of_nonneg_right key (show 0 ≤ n - s - 1 by linarith)
  have := mul_nonneg (mul_nonneg hy (show 0 ≤ n - 2 * k by linarith)) hDX
  nlinarith

end Aux

open Finset Aux OMA.R_Erdos128_erdos_128_R1 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R8.H1 := by
  classical
  intro V _ G hcf hbd _ hlo hhi
  obtain ⟨z, -⟩ := Set.nonempty_of_ncard_ne_zero (show G.edgeSet.ncard ≠ 0 by omega)
  obtain ⟨v, -, hv⟩ := exists_max_image univ (fun v => (G.neighborFinset v).card) ⟨z.out.1, mem_univ _⟩
  have hsk := hbd v
  set N := G.neighborFinset v
  set n := Fintype.card V
  have hX : Nᶜ.card = n - N.card := card_compl N
  have hU : ∀ Y ⊆ Nᶜ, D G (N ∪ Y) = D G Y + 2 * ∑ u ∈ Y, (N.filter (G.Adj u)).card := by
    intro Y hY
    have hd : Disjoint N Y := disjoint_compl_right.mono_right hY
    have h0 : ∑ u ∈ N, (N.filter (G.Adj u)).card = 0 := sum_eq_zero fun u hu =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw =>
        OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R8.nbhd_indep G hcf v u hu w hw)
    have hc : ∑ u ∈ N, (Y.filter (G.Adj u)).card = ∑ u ∈ Y, (N.filter (G.Adj u)).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).trans
        (by simp only [bipartiteBelow, G.adj_comm])
    simp only [D, filter_union, card_union_of_disjoint (disjoint_filter_filter hd), sum_union hd,
      sum_add_distrib, h0, hc]
    omega
  have h2e : D G univ = 2 * G.edgeSet.ncard := deg_sum_univ G
  have hmax : D G univ ≤ n * N.card :=
    sum_le_card_nsmul univ _ _ fun u _ => by rw [← G.neighborFinset_eq_filter]; exact hv u (mem_univ u)
  have hdec := hU Nᶜ subset_rfl
  rw [union_compl] at hdec
  obtain ⟨A, -, hAc, hA⟩ := avg G 0 (y := n / 2) (by omega) Nᶜ (by omega)
  obtain ⟨B, hBX, hBc, hB⟩ := avg G (fun u => (N.filter (G.Adj u)).card) (y := n / 2 - N.card)
    (by omega) Nᶜ (by omega)
  by_cases h1 : 25 * D G A ≤ n ^ 2
  · exact ⟨A, by omega, h1⟩
  by_cases h2 : 25 * D G (N ∪ B) ≤ n ^ 2
  · refine ⟨N ∪ B, ?_, h2⟩
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hBX)]
    omega
  rw [hU B hBX, not_le] at h2
  rw [not_le] at h1
  have hx : (Nᶜ.card : ℚ) = n - N.card := by rw [hX, Nat.cast_sub (by omega)]
  have x1 : (0 : ℚ) < n - N.card - 1 := by
    rw [← hx, sub_pos]
    exact_mod_cast (show 1 < Nᶜ.card by omega)
  have x0 : (0 : ℚ) < n - N.card := by linarith
  rw [bnd, hx] at hA hB
  rw [Nat.cast_sub (show N.card ≤ n / 2 by omega)] at hB
  simp only [Pi.zero_apply, sum_const_zero, mul_zero, zero_add] at hA
  have hA' : (n : ℚ) ^ 2 < 25 * D G A := by exact_mod_cast h1
  have hB' : (n : ℚ) ^ 2 < 25 * (D G B + 2 * ∑ u ∈ B, ((N.filter (G.Adj u)).card : ℚ)) := by
    exact_mod_cast h2
  replace hA := hA'.trans_le (mul_le_mul_of_nonneg_left hA (by norm_num))
  replace hB := hB'.trans_le (mul_le_mul_of_nonneg_left (add_comm (G := ℚ) _ _ ▸ hB) (by norm_num))
  field_simp at hA hB
  exact (endgame n (n / 2 : ℕ) N.card G.edgeSet.ncard (D G Nᶜ) (∑ u ∈ Nᶜ, ((N.filter (G.Adj u)).card : ℚ))
    (by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)) (by positivity)
    (by exact_mod_cast (show N.card + 1 ≤ n / 2 by omega)) (by positivity)
    (by exact_mod_cast h2e.symm.trans hdec) (by exact_mod_cast h2e ▸ hmax) (by exact_mod_cast hhi)
    (by linarith) (by linarith)).elim
