import OMAStatements.S_oeis_a248121
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

private noncomputable def f (c x : ℝ) : ℝ :=
  (x+1/2)⁻¹ - (x+1/2)⁻¹^3/12 + c*(x+1/2)⁻¹^5

private lemma key (x : ℝ) (h : 0 ≤ x) :
    f 0 x - f 0 (x+1) < 1/(x+1)^2 ∧ 1/(x+1)^2 < f (1/20) x - f (1/20) (x+1) ∧
    (0 < x → (6*x^2+2*x)/3 * (1/x - f 0 x) < 1 ∧ 1 < (6*x^2+2*x+1)/3 * (1/x - f (1/20) x)) := by
  unfold f
  refine ⟨?_, ?_, fun hx => ⟨?_, ?_⟩⟩
  all_goals field_simp; rw [← sub_pos]; ring_nf; positivity

open Filter in
private lemma tail (n : ℕ) :
    Real.pi^2/6 - ∑ k ∈ Finset.Icc 1 n, 1/(k:ℝ)^2 ∈ Set.Icc (f 0 n) (f (1/20) n) := by
  have ht := (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1/2:ℝ)))).inv_tendsto_atTop
  have h (c) : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, 1/(k:ℝ)^2 + f c N) atTop
      (nhds (Real.pi^2/6)) := by
    simpa [f, Finset.sum_range_eq_add_Ico, ← Finset.Ico_succ_right_eq_Icc] using
      ((tendsto_add_atTop_iff_nat 1).2 hasSum_zeta_two.tendsto_sum_nat).add
      ((ht.sub ((ht.pow 3).div_const 12)).add ((ht.pow 5).const_mul c))
  have h1 := Monotone.ge_of_tendsto (monotone_nat_of_le_succ fun N => ?_) (h 0) n
  have h2 := Antitone.le_of_tendsto (antitone_nat_of_succ_le fun N => ?_) (h (1/20)) n
  constructor <;> linarith
  all_goals
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]; push_cast
    linarith [key N N.cast_nonneg]

private def b (n : ℕ) : ℤ := 2*n^2+2*n/3

private lemma a_eq_b (n : ℕ) : OMA.S_oeis_a248121.a n = b n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  obtain ⟨hA, hB⟩ := (key n n.cast_nonneg).2.2 (Nat.cast_pos.2 hn)
  have h0 : 0 ≤ b n := by unfold b; positivity
  have hz : b n*3 ≤ 6*n^2+2*n ∧ 6*n^2+2*n ≤ b n*3+2 := by unfold b; omega
  rify at hz h0
  obtain ⟨t1, t2⟩ := tail n
  rw [OMA.S_oeis_a248121.a, if_neg hn.ne', Int.floor_eq_iff]
  generalize hd : (_ - _ + _ : ℝ) = d
  have g : 0 < 1/(n:ℝ) - f (1/20) n := pos_of_mul_pos_right (one_pos.trans hB) (by positivity)
  have d0 : 0 < d := by linarith
  rw [le_div_iff₀ d0, div_lt_iff₀ d0]
  exact ⟨((mul_le_mul (by linarith) (by linarith) d0.le (by positivity)).trans_lt hA).le,
    hB.trans_le (mul_le_mul (by linarith) (by linarith) g.le (by linarith))⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a248121.main := by
  rw [show S_oeis_a248121.a = b from funext a_eq_b]
  have r (k : ℕ) : b (k+6) = 2*b (k+5) - b (k+4) + b (k+3) - 2*b (k+2) + b (k+1) := by
    obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, k = 3*m ∨ k = 3*m+1 ∨ k = 3*m+2 := ⟨k/3, by omega⟩
    all_goals simp [b]; ring_nf; omega
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact r k
  · open PowerSeries in
    have e (F : ℤ⟦X⟧) : (1-X)^3*(1+X+X^2)*F =
        F - X*(F+F - X*(F - X*(F - X*(F+F - X*F)))) := by ring
    have e' : X*(X+1)^2*(X+2) = (X*(C 2+X*(C 5+X*(C 4+X))) : ℤ⟦X⟧) := by
      simp only [map_ofNat]; ring
    rw [e, e']
    ext n
    rcases n with _|_|_|_|_|_|n
    all_goals simp [coeff_succ_X_mul, coeff_X, -eq_intCast]
    all_goals try rfl
    linarith [r n]
