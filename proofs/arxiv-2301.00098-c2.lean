import OMAStatements.S_arxiv_2301_00098_c2
import Mathlib

/-
Idea. A regular difference equation of order r can be solved uniquely from the values at 0, ..., r - 1, upwards with
the last coefficient and downwards with the first one. Apply this in each variable.
-/

namespace P230100098
open OMA.S_arxiv_2301_00098_c2

/-- size of an index, measured from the window `[0, r)` -/
private def sz (r : ℕ) (z : ℤ) : ℕ := if z < 0 then r + z.natAbs else z.natAbs

section
variable {F : Type} [Field F]

private noncomputable def sol (r : ℕ) (a : ℕ → ℤ → F) (v : ℤ → F) (z : ℤ) : F :=
  if h0 : z < 0 then -(∑ j : Fin r, a (j + 1) z * sol r a v (z + (j + 1 : ℕ))) / a 0 z
  else if hr : z < r then v z
  else -(∑ j : Fin r, a j (z - r) * sol r a v (z - r + (j : ℕ))) / a r (z - r)
termination_by sz r z
decreasing_by
  · have := j.2; unfold sz; split_ifs <;> omega
  · have := j.2; unfold sz; split_ifs <;> omega

private lemma sol_win (r : ℕ) (a : ℕ → ℤ → F) (v : ℤ → F) (z : ℤ) (h0 : 0 ≤ z) (h1 : z < r) :
    sol r a v z = v z := by
  rw [sol, dif_neg (by omega), dif_pos h1]

private lemma sol_solves (r : ℕ) (a : ℕ → ℤ → F) (v : ℤ → F) (ha : Regular r a) :
    Solves (K := F) r a (sol r a v) := by
  intro n
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h : n < 0
  · rw [Finset.sum_range_succ', Nat.cast_zero, add_zero]
    have e : sol r a v n = -(∑ j : Fin r, a (j + 1) n * sol r a v (n + (j + 1 : ℕ))) / a 0 n := by
      rw [sol, dif_pos h]
    rw [e, Finset.sum_range, mul_div_cancel₀ _ (ha n).1]
    ring
  · rw [Finset.sum_range_succ]
    have e : sol r a v (n + r)
        = -(∑ j : Fin r, a j n * sol r a v (n + (j : ℕ))) / a r n := by
      rw [sol, dif_neg (by omega), dif_neg (by omega), add_sub_cancel_right]
    rw [e, Finset.sum_range, mul_div_cancel₀ _ (ha n).2]
    ring

variable {K : Type} [Field K] [Algebra F K]

private lemma uniq (r : ℕ) (a : ℕ → ℤ → F) (ha : Regular r a) (y : ℤ → K) (hy : Solves r a y)
    (h0 : ∀ i < r, y (i : ℕ) = 0) : ∀ z, y z = 0 := by
  have key : ∀ m : ℕ, ∀ z : ℤ, sz r z = m → y z = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro z hz
    have hne : ∀ c : F, c ≠ 0 → algebraMap F K c ≠ 0 := fun c hc => by simpa using hc
    by_cases h : z < 0
    · have h1 := hy z
      rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, Nat.cast_zero, add_zero] at h1
      · exact (mul_eq_zero.1 h1).resolve_left (hne _ (ha z).1)
      · intro j hj
        have hj := Finset.mem_range.1 hj
        rw [ih (sz r (z + (j + 1 : ℕ))) (by rw [← hz]; unfold sz; split_ifs <;> omega) _ rfl, mul_zero]
    · by_cases h2 : z < r
      · have := h0 z.toNat (by omega)
        rwa [Int.toNat_of_nonneg (by omega)] at this
      · have h1 := hy (z - r)
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, sub_add_cancel] at h1
        · exact (mul_eq_zero.1 h1).resolve_left (hne _ (ha _).2)
        · intro j hj
          have hj := Finset.mem_range.1 hj
          rw [ih (sz r (z - r + (j : ℕ))) (by rw [← hz]; unfold sz; split_ifs <;> omega) _ rfl, mul_zero]
  exact fun z => key _ z rfl

private lemma comb (r : ℕ) (a : ℕ → ℤ → F) (P : ℕ → ℤ → F)
    (hP : ∀ i < r, Solves (K := F) r a (P i)) (c : ℕ → K) :
    Solves r a (fun n => ∑ i ∈ Finset.range r, algebraMap F K (P i n) * c i) := by
  intro n
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := congrArg (algebraMap F K) (hP i (Finset.mem_range.1 hi) n)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_sum, map_mul, map_zero] at h
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, h, zero_mul]

private lemma expand (r : ℕ) (a : ℕ → ℤ → F) (ha : Regular r a) (P : ℕ → ℤ → F)
    (hP : ∀ i < r, Solves (K := F) r a (P i) ∧ ∀ j < r, P i (j : ℕ) = if i = j then 1 else 0)
    (y : ℤ → K) (hy : Solves r a y) (n : ℤ) :
    y n = ∑ i ∈ Finset.range r, algebraMap F K (P i n) * y (i : ℕ) := by
  have h := uniq r a ha (fun n => y n - ∑ i ∈ Finset.range r, algebraMap F K (P i n) * y (i : ℕ)) (by
      intro n
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hy n, comb r a P (fun i hi => (hP i hi).1) (fun i => y (i : ℕ)) n, sub_zero]) (by
      intro j hj
      rw [Finset.sum_eq_single j]
      · rw [(hP j hj).2 j hj, if_pos rfl, map_one, one_mul, sub_self]
      · intro i hi hne
        rw [(hP i (Finset.mem_range.1 hi)).2 j hj, if_neg hne, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 hj) h) n
  exact sub_eq_zero.1 h

private lemma exP (r : ℕ) (a : ℕ → ℤ → F) (ha : Regular r a) : ∃ P : ℕ → ℤ → F,
    ∀ i < r, Solves (K := F) r a (P i) ∧ ∀ j < r, P i (j : ℕ) = if i = j then 1 else 0 := by
  refine ⟨fun i => sol r a (fun z => if (i : ℤ) = z then 1 else 0), fun i _ => ⟨sol_solves r a _ ha, ?_⟩⟩
  intro j hj
  beta_reduce
  rw [sol_win r a _ _ (by omega) (by omega)]
  simp only [Nat.cast_inj]

end
end P230100098

open P230100098 OMA.S_arxiv_2301_00098_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00098_c2.main := by
  intro F K _ _ _ r s a b ha hb
  obtain ⟨P, hP⟩ := exP r a ha
  obtain ⟨Q, hQ⟩ := exP s b hb
  refine ⟨P, Q, hP, hQ, fun I => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩ n n'
    rw [expand r a ha P hP (fun n => I n n') (h1 n') n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expand s b hb Q hQ (fun n' => I i n') (h2 i) n', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro h
    constructor
    · intro n'
      have e : (fun n => I n n') = fun n => ∑ i ∈ Finset.range r, algebraMap F K (P i n) *
          ∑ j ∈ Finset.range s, I i j * algebraMap F K (Q j n') := by
        funext n
        rw [h n n']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]; exact comb r a P (fun i hi => (hP i hi).1) _
    · intro n
      have e : (fun n' => I n n') = fun n' => ∑ j ∈ Finset.range s, algebraMap F K (Q j n') *
          ∑ i ∈ Finset.range r, algebraMap F K (P i n) * I i j := by
        funext n'
        rw [h n n', Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]; exact comb s b Q (fun i hi => (hQ i hi).1) _
