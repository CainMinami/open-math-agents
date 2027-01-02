import OMAStatements.S_oeis_a054977_c2
-- Problem: oeis-a054977-c2
-- Upstream: open-math-agents statements/oeis-a054977-c2.lean (declaration OMA.S_oeis_a054977_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
(1) `(3+√5)/2 = φ + 1`, so its floor is `2` (`of_h_eq_floor`), and `fract(φ+1) = fract φ = φ - 1` with `(φ - 1)⁻¹ = φ` (`inv_goldenConj`); `of_s_head` and `of_s_succ` then give every partial quotient `⟨1, ⌊φ⌋⟩ = ⟨1, 1⟩` by induction. (2) `B₁ = -1/2` and `B_{2n+1} = 0` for `n ≥ 1` (`bernoulli_eq_zero_of_odd`). (3) the sum is `1/10` plus the geometric series `Σ 10^{-(n+1)} = 1/9` (`hasSum_geometric_of_lt_one`, `hasSum_ite_eq`). (4) by induction every row `k ≥ 1` of the Akiyama–Tanigawa table is `1, 0, 0, …`.
-/

namespace OMA.P549
open OMA.S_oeis_a054977_c2 GenContFract Real

lemma floor_gold : ⌊goldenRatio⌋ = 1 := by
  rw [Int.floor_eq_iff]; push_cast
  exact ⟨one_lt_goldenRatio.le, by linarith [goldenRatio_lt_two]⟩

lemma fract_gold : Int.fract goldenRatio = goldenRatio - 1 := by
  rw [Int.fract, floor_gold]; push_cast; ring

lemma inv_fract_gold : (Int.fract goldenRatio)⁻¹ = goldenRatio := by
  rw [fract_gold, show goldenRatio - 1 = -goldenConj by linarith [one_sub_goldenConj],
    inv_neg, inv_goldenConj, neg_neg]

lemma fract_gold_ne : Int.fract goldenRatio ≠ 0 := by
  rw [fract_gold]; linarith [one_lt_goldenRatio]

lemma of_gold (n : ℕ) : (GenContFract.of goldenRatio).s.get? n = some ⟨1, 1⟩ := by
  induction n with
  | zero =>
    have := of_s_head (K := ℝ) fract_gold_ne
    rw [inv_fract_gold, floor_gold] at this
    simp only [Int.cast_one] at this
    exact this
  | succ n ih => rw [of_s_succ, inv_fract_gold, ih]

lemma x_eq : (3 + √5) / 2 = goldenRatio + 1 := by unfold goldenRatio; ring

theorem sol_aux :
    ((GenContFract.of ((3 + √5) / 2)).h = (a 0 : ℝ) ∧
      ∀ n : ℕ, (GenContFract.of ((3 + √5) / 2)).s.get? n = some ⟨1, (a (n + 1) : ℝ)⟩) ∧
    (∀ n : ℕ, (bernoulli (2 * n + 1)).den = a n) ∧
    HasSum (fun n : ℕ => (a n : ℝ) / 10 ^ (n + 1)) (19 / 90) ∧
    (∀ k : ℕ, akiyamaTanigawa (fun n => (a n : ℤ)) k 0 = a k) := by
  have hfx : Int.fract (goldenRatio + 1) = Int.fract goldenRatio := Int.fract_add_one _
  refine ⟨⟨?_, fun n => ?_⟩, fun n => ?_, ?_, ?_⟩
  · rw [of_h_eq_floor, x_eq, Int.floor_add_one, floor_gold]; simp [a]
  · have ha : (a (n + 1) : ℝ) = 1 := by simp [a]
    rw [ha, x_eq]
    rcases n with _ | n
    · have := of_s_head (K := ℝ) (v := goldenRatio + 1) (by rw [hfx]; exact fract_gold_ne)
      rw [hfx, inv_fract_gold, floor_gold] at this
      simp only [Int.cast_one] at this
      exact this
    · rw [of_s_succ, hfx, inv_fract_gold, of_gold]
  · rcases n with _ | n
    · rw [show 2 * 0 + 1 = 1 from rfl, bernoulli_one]; simp only [a, if_true]; norm_num [Rat.den_div_eq_of_coprime]
    · rw [bernoulli_eq_zero_of_odd ⟨n + 1, by ring⟩ (by omega)]; simp [a]
  · have hg : HasSum (fun n : ℕ => (1 / 10 : ℝ) * (1 / 10) ^ n) ((1 / 10) * (1 - 1 / 10)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hi : HasSum (fun n : ℕ => if n = 0 then (1 / 10 : ℝ) else 0) (1 / 10) :=
      hasSum_ite_eq 0 _
    have := hg.add hi
    convert this using 1
    · funext n
      rcases n with _ | n
      · simp [a]; norm_num
      · simp [a, pow_succ]; ring
    · norm_num
  · have key : ∀ k, 1 ≤ k → ∀ j, akiyamaTanigawa (fun n => (a n : ℤ)) k j = if j = 0 then 1 else 0 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro j
        rcases j with _ | j <;> simp [akiyamaTanigawa, a]
      | succ k _ ih =>
        intro j
        rcases j with _ | j <;> simp [akiyamaTanigawa, ih]
    intro k
    rcases k with _ | k
    · simp [akiyamaTanigawa, a]
    · rw [key (k + 1) (by omega) 0]; simp [a]

end OMA.P549

theorem OMA.solution : type_of% @OMA.S_oeis_a054977_c2.main := OMA.P549.sol_aux
