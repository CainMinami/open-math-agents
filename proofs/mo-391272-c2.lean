import OMAStatements.S_mo_391272_c2
open Polynomial OMA.S_mo_391272_c2

private theorem clearValues (f : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ z : ℤ, ∃ b : ℤ, (D : ℚ) * f.eval (z : ℚ) = b := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨a.den, a.den_pos, fun z => ⟨a.num, by simp⟩⟩
  | add f g hf hg =>
    obtain ⟨D, hD, hd⟩ := hf
    obtain ⟨E, hE, he⟩ := hg
    refine ⟨D * E, by positivity, fun z => ?_⟩
    obtain ⟨a, ha⟩ := hd z
    obtain ⟨b, hb⟩ := he z
    refine ⟨E * a + D * b, ?_⟩
    rw [eval_add]
    push_cast
    rw [← ha, ← hb]
    ring
  | monomial n a ih =>
    obtain ⟨D, hD, hd⟩ := ih
    refine ⟨D, hD, fun z => ?_⟩
    obtain ⟨b, hb⟩ := hd z
    exact ⟨b * z, by rw [pow_succ, ← mul_assoc, eval_mul, eval_X, ← mul_assoc, hb, Int.cast_mul]⟩


private theorem detect {p D I m u : ℕ} (hp : p.Prime) (hD : 0 < D) (hDp : D < p)
    (hu : ¬ p ∣ u) (h : D * I = p ^ m * u) (k : ℕ) : p ^ k ∣ I ↔ k ≤ m := by
  constructor
  · intro hk
    by_contra! hlt
    have hh : p ^ (m+1) ∣ D * I :=
      dvd_mul_of_dvd_right ((pow_dvd_pow p hlt).trans hk) _
    rw [h, pow_succ] at hh
    obtain ⟨v, hv⟩ := hh
    rw [mul_assoc] at hv
    exact hu ⟨v, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) hv⟩
  · intro hk
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ D from
      fun hd => (Nat.le_of_dvd hD hd).not_gt hDp)
    apply (hc.pow_left k).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hk) _

private theorem atZero {d : ℕ} {P : Set (Fin d → ℝ)} (hne : P.Nonempty) :
    latticeCount P 0 = 1 := by
  unfold latticeCount
  have he : {z : Fin d → ℤ | ∃ x ∈ P, (fun i => (z i : ℝ)) = ((0 : ℕ) : ℝ) • x} =
      {0} := by
    ext z
    simp [funext_iff]
    exact fun _ => hne
  rw [he, Set.ncard_singleton]

private theorem affineValues (q : ℚ[X]) (x : ℤ) (hq : q.eval (x : ℚ) ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∃ A : ℤ, A ≠ 0 ∧ ∀ p : ℕ, ∃ b : ℤ,
      (D : ℚ) * q.eval ((x : ℚ) - p) = (A : ℚ) - p * (b : ℚ) := by
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := (x : ℚ))
  obtain ⟨E, hE, he⟩ := clearValues r
  let a := q.eval (x : ℚ)
  have ha : a.num ≠ 0 := by
    intro hz
    have hh := a.den_mul_eq_num
    rw [hz, Int.cast_zero] at hh
    exact hq ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast a.den_ne_zero))
  refine ⟨E * a.den, Nat.mul_pos hE a.den_pos, E * a.num,
    mul_ne_zero (by positivity) ha, fun p => ?_⟩
  obtain ⟨b, hb⟩ := he (x - (p : ℤ))
  push_cast at hb
  refine ⟨a.den * b, ?_⟩
  have hh := congrArg (Polynomial.eval ((x : ℚ) - p)) hr
  simp only [eval_sub, eval_mul, eval_C, eval_X] at hh
  push_cast
  rw [sub_eq_iff_eq_add.mp hh, ← hb, ← Rat.den_mul_eq_num a]
  dsimp [a]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_391272_c2.main := by
  intro d V P _ hne L hclosed hrec n
  have hL : L ≠ 0 := by
    intro hz
    have h := hclosed 0
    simp [hz, atZero hne] at h
  let m := L.rootMultiplicity (-(n : ℚ))
  obtain ⟨q, hf, hq⟩ := L.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hL (-(n : ℚ))
  have hn : q.eval ((-(n : ℤ) : ℤ) : ℚ) ≠ 0 := by
    push_cast
    exact fun h => hq (dvd_iff_isRoot.mpr h)
  obtain ⟨D, hD, A, hA, ha⟩ := affineValues q _ hn
  refine ⟨max D A.natAbs, fun p hp hB => ?_⟩
  obtain ⟨hd, hsmall⟩ := max_lt_iff.mp hB
  obtain ⟨b, hb⟩ := ha p
  push_cast at hb
  let I := latticeCount (intrinsicInterior ℝ P) (n+p)
  have hu : ¬ p ∣ (A - p * b).natAbs := by
    intro h
    have hdv : (p : ℤ) ∣ A - p * b :=
      Int.natAbs_dvd_natAbs.mp (by simpa using h)
    have hdA : (p : ℤ) ∣ A := (dvd_sub_left (dvd_mul_right (p : ℤ) b)).mp hdv
    have hh : p ∣ A.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdA
    exact hsmall.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hA) hh)
  have hr : L.eval (-((n+p : ℕ) : ℚ)) = (-1 : ℚ) ^ L.natDegree * I :=
    hrec _ (by have := hp.pos; omega)
  conv_lhs at hr => rw [hf, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [Nat.cast_add, show -((n : ℚ)+p) = -↑n - (p : ℚ) by ring,
    show -(n : ℚ) - p - -↑n = -(p : ℚ) by ring] at hr
  have he : (D : ℚ) * ((-1 : ℚ) ^ L.natDegree * I) =
      (-(p : ℚ)) ^ m * ((A : ℚ) - p * (b : ℚ)) := by
    rw [← hr, ← hb, mul_left_comm]
  have hi : (D : ℤ) * ((-1 : ℤ) ^ L.natDegree * I) =
      (-(p : ℤ)) ^ m * (A - p * b) := by exact_mod_cast he
  have hab := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    Int.natAbs_natCast, one_pow, one_mul] at hab
  exact detect hp hD hd hu hab
