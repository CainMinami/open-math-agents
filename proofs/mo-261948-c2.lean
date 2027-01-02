import OMAStatements.S_mo_261948_c2

namespace OMA.S_mo_261948_c2
open PowerSeries
variable {A : Type} [CommRing A]

private lemma slice_add (n : ℕ) (f g : (PowerSeries (PowerSeries A))) :
    slice n (f + g) = slice n f + slice n g := by
  simp only [slice, map_add, add_mul, Finset.sum_add_distrib]

private lemma slice_const (n : ℕ) (f : (PowerSeries (PowerSeries A))) (a : A) :
    slice n (f * C (C a)) = slice n f * Polynomial.C a := by
  simp only [slice, coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private lemma slice_u (n : ℕ) (f : (PowerSeries (PowerSeries A))) :
    slice (n+1) (f * C X) = slice n f := by
  unfold slice
  rw [Finset.sum_range_succ]
  simp only [coeff_mul_C, Nat.sub_self, coeff_zero_mul_X, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n+1-i = (n-i)+1 by have := Finset.mem_range.mp hi; omega, coeff_succ_mul_X]

private lemma slice_v (n : ℕ) (f : (PowerSeries (PowerSeries A))) :
    slice (n+1) (f * X) = slice n f * Polynomial.X := by
  unfold slice
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [coeff_zero_mul_X, map_zero, zero_mul, add_zero, coeff_succ_mul_X,
    Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc]

/- 齐次提升的特征公式，允许用 U 补齐次数。 -/
private def LiftAt (p : Polynomial A) (d : ℕ) (f : (PowerSeries (PowerSeries A))) : Prop :=
  ∀ (g : (PowerSeries (PowerSeries A))) (n : ℕ), slice n (g * f) =
    if d ≤ n then slice (n-d) g * p else 0

private lemma pad {p : Polynomial A} {d : ℕ} {f : (PowerSeries (PowerSeries A))} (h : LiftAt p d f)
    (m : ℕ) (hm : d ≤ m) : ∃ F : (PowerSeries (PowerSeries A)), LiftAt p m F := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨f, h⟩
  | succ m _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F * C X, fun g n => ?_⟩
    rw [← mul_assoc]
    cases n with
    | zero => simp [slice, coeff_mul_C, coeff_zero_mul_X]
    | succ n => rw [slice_u, hF]; simp

private lemma lift_exists (p : Polynomial A) : ∃ d, ∃ f : (PowerSeries (PowerSeries A)), LiftAt p d f := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0, C (C a), fun g n => ?_⟩
    simp only [slice_const, Nat.zero_le, Nat.sub_zero, if_true]
  | add p q hp hq =>
    obtain ⟨d, f, hf⟩ := hp
    obtain ⟨e, k, hk⟩ := hq
    obtain ⟨F, hF⟩ := pad hf (max d e) (le_max_left _ _)
    obtain ⟨K, hK⟩ := pad hk (max d e) (le_max_right _ _)
    refine ⟨max d e, F + K, fun g n => ?_⟩
    rw [mul_add, slice_add, hF, hK]
    split <;> simp [mul_add]
  | monomial i a ih =>
    obtain ⟨d, f, hf⟩ := ih
    refine ⟨d+1, f * X, fun g n => ?_⟩
    rw [← mul_assoc]
    cases n with
    | zero => simp [slice, coeff_zero_mul_X]
    | succ n =>
      rw [slice_v, hf g n]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      split <;> simp [pow_succ, mul_assoc]

private def lifted (I : Ideal (Polynomial A)) : Ideal (PowerSeries (PowerSeries A)) where
  carrier := {f | ∀ (g : (PowerSeries (PowerSeries A))) (n : ℕ), slice n (g * f) ∈ I}
  zero_mem' := by intro g n; simp [slice]
  add_mem' := by
    intro f k hf hk g n
    rw [mul_add, slice_add]
    exact I.add_mem (hf g n) (hk g n)
  smul_mem' := by
    intro a f hf g n
    rw [smul_eq_mul, ← mul_assoc]
    exact hf (g*a) n

private lemma lifted_le (I J : Ideal (Polynomial A)) :
    lifted I ≤ lifted J ↔ I ≤ J := by
  constructor
  · intro h p hp
    obtain ⟨d, f, hf⟩ := lift_exists p
    have hi : f ∈ lifted I := by
      intro g n
      rw [hf]
      split
      · exact I.mul_mem_left _ hp
      · exact I.zero_mem
    have hj : ∀ (g : (PowerSeries (PowerSeries A))) (n : ℕ), slice n (g * f) ∈ J := h hi
    specialize hj 1 d
    rw [hf, if_pos le_rfl, Nat.sub_self] at hj
    simpa [slice] using hj
  · intro h f hf g n
    exact h (hf g n)

end OMA.S_mo_261948_c2

open OMA.S_mo_261948_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_261948_c2.main := by
  intro A _ h
  let e : Ideal (Polynomial A) ↪o Ideal (PowerSeries (PowerSeries A)) :=
    OrderEmbedding.ofMapLEIff lifted lifted_le
  refine ⟨⟨e, fun _ _ => Iff.rfl⟩, ?_⟩
  have H : IsNoetherianRing (PowerSeries (PowerSeries A)) := inferInstance
  exact isNoetherian_mk ⟨e.dual.wellFounded H.wf⟩
