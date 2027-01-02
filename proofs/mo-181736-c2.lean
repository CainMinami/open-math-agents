import OMAStatements.S_mo_181736_c2

open OMA.S_mo_181736_c2

namespace LengthProof

variable {G A : Type} [Group G] [TopologicalSpace G] [CStarAlgebra A]
  {n : ℕ} {φ : ℕ → G → A}

private lemma invRight (h : Sequence n φ) (a : G) : φ 0 a * φ 0 a⁻¹ = 1 := by
  simpa [h.unit 0 (Nat.zero_le n)] using (h.prod 0 (Nat.zero_le n) a a⁻¹).symm

private lemma self (h : Sequence n φ) (hn : 2 ≤ n) (a : G) :
    star (φ 1 a) = φ 1 a := by
  let u := φ 0 a
  let v := φ 0 a⁻¹
  let p := φ 1 a
  let q := φ 2 a
  have uv : u * v = 1 := invRight h a
  have sv : star v = u := by simp [v, u, h.star0]
  have cq : v * q = q * v := h.comm 2 hn (by decide) a⁻¹ a
  have sp : star p = -(v ^ 2 * p) := h.star1 (by omega) a
  have qstar : star q = -(v ^ 2 * q) + v ^ 3 * p := h.star2 hn a
  have e : v ^ 2 * p = star (q * v) + q * v := by
    rw [star_mul, sv, qstar, mul_add, mul_neg, pow_succ v 2, sq v]
    simp only [← mul_assoc, uv, one_mul, cq]
    abel
  have s : star (v ^ 2 * p) = v ^ 2 * p := by
    rw [e, star_add, star_star, add_comm]
  change star p = p
  calc
    star p = -(v ^ 2 * p) := sp
    _ = star (-(v ^ 2 * p)) := by rw [star_neg, s]
    _ = p := by rw [← sp, star_star]

private lemma obstruction (h : Sequence n φ) (hn : 2 ≤ n) : φ 1 = 0 := by
  funext a
  change φ 1 a = 0
  have h1 : 1 ≤ n := by omega
  let u := φ 0 a
  let v := φ 0 a⁻¹
  let p := φ 1 a
  have uv : u * v = 1 := invRight h a
  have cv : v * p = p * v := h.comm 1 h1 le_rfl a⁻¹ a
  have sp : star p = p := self h hn a
  have su : star u = v := h.star0 a
  have neg : u * p = -(v * p) := by
    have e : p = -(v ^ 2 * p) := sp.symm.trans (h.star1 h1 a)
    calc
      _ = u * -(v ^ 2 * p) := congrArg (u * ·) e
      _ = _ := by rw [mul_neg, pow_two, ← mul_assoc, ← mul_assoc, uv, one_mul]
  have d : φ 1 (a * a) = u * p + u * p := by
    simpa [Finset.sum_range_succ, u, p, ← h.comm 1 h1 le_rfl a a] using h.prod 1 h1 a a
  have e := self h hn (a * a)
  rw [d, star_add, star_mul, sp, su, ← cv, neg] at e
  have z : (4 : ℝ) • (v * p) = 0 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    calc
      _ = (v * p + v * p) + (v * p + v * p) := by abel
      _ = 0 := by
        conv => lhs; lhs; rw [e]
        abel
  have w := (smul_eq_zero.mp z).resolve_left (by norm_num)
  simpa [← mul_assoc, uv, p] using congrArg (u * ·) w

end LengthProof

theorem OMA.solution : type_of% @OMA.S_mo_181736_c2.main := by
  constructor
  · intro G A _ _ _ _ _ _ n φ h hn
    exact LengthProof.obstruction h hn
  intro n
  constructor
  · rintro ⟨φ, h, nz⟩
    by_contra! hn
    exact nz 1 (by omega) (LengthProof.obstruction h hn)
  intro hn
  let φ : ℕ → Multiplicative ℝ → ℂ := fun k a =>
    if k = 0 then 1 else (a.toAdd : ℂ) * Complex.I
  refine ⟨φ, ?_, ?_⟩
  · constructor
    · intro k hk
      have hk1 : k ≤ 1 := hk.trans hn; interval_cases k
      · exact continuous_const
      · exact (Complex.continuous_ofReal.comp continuous_toAdd).mul continuous_const
    · intro k hk
      simp [φ]
    · intro k hk a b
      have hk1 : k ≤ 1 := hk.trans hn; interval_cases k
      · simp [φ]
      · simp [φ, Finset.sum_range_succ, add_mul, add_comm]
    · intro k hk hpos a b
      exact mul_comm _ _
    · intro a
      simp [φ]
    · intro h a
      simp [φ]
    · intro h
      omega
  · intro k hk z
    have e := congrFun z (Multiplicative.ofAdd (1 : ℝ))
    have hk1 : k ≤ 1 := hk.trans hn; interval_cases k <;> simp [φ, Complex.I_ne_zero] at e
