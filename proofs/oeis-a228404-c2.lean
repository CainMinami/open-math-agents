import OMAStatements.S_oeis_a228404_c2
import Mathlib

-- Source: https://oeis.org/A228404
-- Credit: Louis Shapiro (sequence and generating function); R. J. Mathar (recurrence); Ekhad and Yang (algebraic series); completing edition by @pankajarm; former edition by @vivanpoddar and @caa1982

/-!
The tree weights give the Catalan generating function. Then S = 1 - 2 x C is the square root of
1 - 4 x, and Mathar's recurrence is the coefficient form of the former differential equation.
-/

namespace OMA.P_oeis_a228404_c2
open OMA.S_oeis_a228404_c2 BinaryTree PowerSeries Finset

noncomputable def W (f : BinaryTree Unit → ℚ) (n : ℕ) : ℚ := ∑ t ∈ treesOfNumNodesEq n, f t

lemma sum_succ (f : BinaryTree Unit → ℚ) (n : ℕ) :
    ∑ t ∈ treesOfNumNodesEq (n + 1), f t =
      ∑ ij ∈ antidiagonal n, ∑ p ∈ treesOfNumNodesEq ij.1 ×ˢ treesOfNumNodesEq ij.2,
        f (node () p.1 p.2) := by
  rw [treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    rw [pairwiseNode, Finset.sum_map]
    rfl
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left]
    aesop

lemma mk_W2 (f g1 h1 g2 h2 : BinaryTree Unit → ℚ)
    (hf : ∀ l r, f (node () l r) = g1 l * h1 r + g2 l * h2 r) :
    PowerSeries.mk (W f) = C (f nil) + X * (PowerSeries.mk (W g1) * PowerSeries.mk (W h1)
      + PowerSeries.mk (W g2) * PowerSeries.mk (W h2)) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [W]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero n), zero_add, map_add,
      coeff_mul, coeff_mul, ← Finset.sum_add_distrib, coeff_mk, W, sum_succ]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Finset.sum_product]
    simp only [hf, Finset.sum_add_distrib, coeff_mk, W, Finset.sum_mul_sum]

lemma lTw_node (l r : BinaryTree Unit) : lTw (node () l r) = leafInd r + lTw l := by simp [lTw]
lemma rTw_node (l r : BinaryTree Unit) : rTw (node () l r) = leafInd l + rTw r := by simp [rTw]
lemma leafInd_node (l r : BinaryTree Unit) : leafInd (node () l r) = 0 := by simp [leafInd]

lemma tw_node (l r : BinaryTree Unit) :
    (2 : ℚ) ^ twigs (node () l r) = (leafInd l : ℚ) * (2 * 2 ^ rTw r - 2 ^ (leafInd r + rTw r))
      + 2 ^ lTw l * 2 ^ (leafInd r + rTw r) := by
  cases l with
  | nil => simp [twigs, leafInd, lTw, pow_add]
  | node u l1 l2 => simp [twigs, leafInd, pow_add]; ring

noncomputable def Cs : ℚ⟦X⟧ := PowerSeries.mk (W fun _ => 1)
noncomputable def Es : ℚ⟦X⟧ := PowerSeries.mk (W fun t => 2 ^ leafInd t)
noncomputable def Ps : ℚ⟦X⟧ := PowerSeries.mk (W fun t => 2 ^ lTw t)
noncomputable def Qs : ℚ⟦X⟧ := PowerSeries.mk (W fun t => 2 ^ rTw t)
noncomputable def Fs : ℚ⟦X⟧ := PowerSeries.mk (W fun t => 2 ^ (leafInd t + rTw t))
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk (W fun t => (leafInd t : ℚ))
noncomputable def As : ℚ⟦X⟧ := PowerSeries.mk (W fun t => 2 ^ twigs t)

lemma mk_zero : PowerSeries.mk (W fun _ => 0) = 0 := by ext n; simp [W]

lemma mk_QF : PowerSeries.mk (W fun t => 2 * 2 ^ rTw t - 2 ^ (leafInd t + rTw t)) = 2 * Qs - Fs := by
  ext n
  rw [coeff_mk, W, Finset.sum_sub_distrib, ← Finset.mul_sum, map_sub, Qs, Fs,
    show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat _ 2).symm, coeff_C_mul, coeff_mk, coeff_mk, W, W]

lemma C2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat _ 2

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := by
  have h := mk_W2 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun l r => by ring)
  rw [mk_zero] at h
  simpa [Cs] using h

lemma Es_eq : Es = 2 + X * (Cs * Cs) := by
  have h := mk_W2 (fun t => 2 ^ leafInd t) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun l r => by simp [leafInd_node])
  rw [mk_zero] at h
  simpa [Cs, Es, leafInd, C2] using h

lemma Ps_eq : Ps = 1 + X * (Ps * Es) := by
  have h := mk_W2 (fun t => 2 ^ lTw t) (fun t => 2 ^ lTw t) (fun t => 2 ^ leafInd t)
    (fun _ => 0) (fun _ => 0) (fun l r => by simp [lTw_node, pow_add]; ring)
  rw [mk_zero] at h
  simpa [Ps, Es, lTw] using h

lemma Qs_eq : Qs = 1 + X * (Es * Qs) := by
  have h := mk_W2 (fun t => 2 ^ rTw t) (fun t => 2 ^ leafInd t) (fun t => 2 ^ rTw t)
    (fun _ => 0) (fun _ => 0) (fun l r => by simp [rTw_node, pow_add])
  rw [mk_zero] at h
  simpa [Qs, Es, rTw] using h

lemma Fs_eq : Fs = 2 + X * (Es * Qs) := by
  have h := mk_W2 (fun t => 2 ^ (leafInd t + rTw t)) (fun t => 2 ^ leafInd t) (fun t => 2 ^ rTw t)
    (fun _ => 0) (fun _ => 0) (fun l r => by simp [rTw_node, leafInd_node, pow_add])
  rw [mk_zero] at h
  simpa [Fs, Qs, Es, rTw, leafInd, C2] using h

lemma Ls_eq : Ls = 1 := by
  have h := mk_W2 (fun t => (leafInd t : ℚ)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun l r => by simp [leafInd_node])
  rw [mk_zero] at h
  simpa [Ls, leafInd] using h

lemma As_eq : As = 1 + X * (2 * Qs - Fs + Ps * Fs) := by
  have h := mk_W2 (fun t => 2 ^ twigs t) (fun t => (leafInd t : ℚ))
    (fun t => 2 * 2 ^ rTw t - 2 ^ (leafInd t + rTw t)) (fun t => 2 ^ lTw t)
    (fun t => 2 ^ (leafInd t + rTw t)) tw_node
  rw [mk_QF, show PowerSeries.mk (W fun t => (leafInd t : ℚ)) = Ls from rfl, Ls_eq] at h
  simpa [As, Ps, Fs, twigs] using h

lemma Es_val : Es = 1 + Cs := by
  have hE := Es_eq
  have hC := Cs_eq
  linear_combination hE - hC

lemma Ps_val : Ps = Cs ^ 2 := by
  have hP := Ps_eq
  have hE := Es_val
  have hC := Cs_eq
  linear_combination Cs ^ 2 * (hP + X * Ps * hE) - Ps * (Cs + 1) * hC

lemma Qs_val : Qs = Cs ^ 2 := by
  have hQ := Qs_eq
  have hE := Es_val
  have hC := Cs_eq
  linear_combination Cs ^ 2 * (hQ + X * Qs * hE) - Qs * (Cs + 1) * hC

lemma Fs_val : Fs = 1 + Qs := by
  have hF := Fs_eq
  have hQ := Qs_eq
  linear_combination hF - hQ

lemma gf : As = 1 - X + 2 * X * Cs ^ 2 + X * Cs ^ 4 := by
  have hA := As_eq
  have hF := Fs_val
  have hP := Ps_val
  have hQ := Qs_val
  linear_combination hA - X * (1 - Ps) * hF + X * (1 + Qs) * hP + X * (1 + Cs ^ 2) * hQ

lemma cat_unique (T : ℚ⟦X⟧) (hT : T = 1 + X * T ^ 2) : T = Cs := by
  have hC := Cs_eq
  have h : (T - Cs) * (1 - X * (T + Cs)) = 0 := by linear_combination hT - hC
  rcases mul_eq_zero.1 h with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have := congrArg constantCoeff h1
    simp at this

lemma a_eq (n : ℕ) : (a n : ℚ) = W (fun t => 2 ^ twigs t) n := by
  rw [a, ← coe_treesOfNumNodesEq, finsum_mem_coe_finset, W]
  push_cast
  rfl

noncomputable def S : PowerSeries ℚ := 1 - 2 * X * Cs

noncomputable def aP (n : ℕ) : ℚ :=
  coeff (n + 3)
    ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + (-1 + 2 * X - 2 * X ^ 2) * S)
      * (2 : PowerSeries ℚ)⁻¹)

lemma S_sq : S ^ 2 = 1 - 4 * X := by
  have hC := Cs_eq
  rw [S]
  simp only [sq]
  linear_combination (-4 * X) * hC

lemma num_eq : X ^ 3 * As * 2 =
    1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + (-1 + 2 * X - 2 * X ^ 2) * S := by
  have hC := Cs_eq
  have hg := gf
  rw [S]
  simp only [sq]
  linear_combination 2 * X ^ 3 * hg
    - 2 * X * (Cs * Cs * X ^ 2 + Cs * X + 2 * X ^ 2 - X + 1) * hC

lemma aP_eq (n : ℕ) : aP n = W (fun t => 2 ^ twigs t) n := by
  have hu : (2 : PowerSeries ℚ) * (2 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [map_ofNat]; norm_num)
  rw [aP, ← num_eq, mul_assoc, hu, mul_one, coeff_X_pow_mul', if_pos (by omega),
    show n + 3 - 3 = n by omega, As, coeff_mk]

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 7 ≤ n →
    (-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 30) * aP n
      + (-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 90) * aP (n - 1)
      + (-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 240) * aP (n - 2)
      + (-5 * (n : ℚ) ^ 2 + 20029 * (n : ℚ) + 720) * aP (n - 3)
      + (-5 * (n : ℚ) ^ 2 - 104153 * (n : ℚ) + 186654) * aP (n - 4)
      + (-5 * (n : ℚ) ^ 2 + 130153 * (n : ℚ) - 508806) * aP (n - 5)
      + (27300 * (n : ℚ) ^ 2 - 341250 * (n : ℚ) + 1051050) * aP (n - 6) = 0 := by
  have s : S ^ 2 = 1 - 4 * X := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold aP
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 20 * D (D A) * X - C 20 * D (D A) * X ^ 2 - C 20 * D (D A) * X ^ 3
        - C 20 * D (D A) * X ^ 4 - C 20 * D (D A) * X ^ 5 - C 20 * D (D A) * X ^ 6
        + C 109200 * D (D A) * X ^ 7 + C 80 * D A + C 40 * D A * X + C 80096 * D A * X ^ 3
        - C 416672 * D A * X ^ 4 + C 520512 * D A * X ^ 5 - C 600600 * D A * X ^ 6 + C 320 * A
        + C 960 * A * X + C 2880 * A * X ^ 2 + C 329984 * A * X ^ 3 - C 994080 * A * X ^ 4
        + C 1092000 * A * X ^ 5 =
      C 120 * X ^ 2 + C 480 * X ^ 3 + C 1320 * X ^ 4 + C 242568 * X ^ 5 - C 291864 * X ^ 6
        + C 988008 * X ^ 7 - C 1033128 * X ^ 8 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X + 2 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 2 * X - 2 * X ^ 2)
      (A * (2) - (1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (5 * X + 25 * X ^ 2 + 105 * X ^ 3 + 425 * X ^ 4 + 1705 * X ^ 5
      + 6825 * X ^ 6) * h2 + (-20 - 80 * X - 270 * X ^ 2 - 20894 * X ^ 3 + 21442 * X ^ 4
      - 40950 * X ^ 5) * h
  have c := congrArg (coeff (k + 9)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a228404_c2

open OMA.P_oeis_a228404_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228404_c2.main := by
  have hmk : PowerSeries.mk (fun n => (OMA.S_oeis_a228404_c2.a n : ℚ)) = As := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, a_eq, As, PowerSeries.coeff_mk]
  refine ⟨fun T hT => ?_, fun n hn => ?_⟩
  · rw [cat_unique T hT, hmk]
    exact gf
  · have h := former_rec n hn
    simp only [aP_eq, ← a_eq] at h
    exact h
