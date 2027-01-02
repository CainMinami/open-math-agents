import OMAStatements.S_mo_363158
import Mathlib

open MvPolynomial Finset
open scoped nonZeroDivisors
private abbrev Poly3 (k : Type*) [Field k] := MvPolynomial (Fin 3) k
private abbrev Rat3 (k : Type*) [Field k] := FractionRing (Poly3 k)

-- Clear one common denominator. Differentiating with respect to X i
-- then leaves just the square of the i-th numerator.
private lemma recover {k : Type*} [Field k] [CharP k 2] (z : Fin 3 → Rat3 k)
    (h : ∑ i, algebraMap (Poly3 k) (Rat3 k) (X i) * z i ^ 2 = 0) : ∀ i, z i = 0 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Poly3 k)⁰ z
  change ∀ i, ∃ u : Poly3 k, algebraMap (Poly3 k) (Rat3 k) u = (d : Poly3 k) • z i at hd
  choose p hp using hd
  have e : ∑ i, (X i : Poly3 k) * p i ^ 2 = 0 := by
    apply IsFractionRing.injective (Poly3 k) (Rat3 k)
    rw [map_sum,map_zero]
    refine Eq.trans ?_ (show algebraMap (Poly3 k) (Rat3 k) (d : Poly3 k) ^ 2 *
        (∑ i, algebraMap (Poly3 k) (Rat3 k) (X i) * z i ^ 2) = 0 by rw [h,mul_zero])
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,map_pow,hp,Algebra.smul_def]
    ring
  intro i
  have a := congrArg (pderiv i) e
  have b : p i ^ 2 = 0 := by
    simpa only [map_sum, map_zero, pderiv_mul, pderiv_X, pderiv_pow,
      CharP.cast_eq_zero (Poly3 k) 2, zero_mul, mul_zero, add_zero, Pi.single_apply,
      ite_mul, one_mul, sum_ite_eq', mem_univ, if_true] using a
  have t := hp i
  rw [sq_eq_zero_iff.mp b, map_zero, Algebra.smul_def] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (IsLocalization.map_units (Rat3 k) d).ne_zero

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363158.main) := by
  intro h
  let k := ULift (ZMod 2)
  let t (i : Fin 3) : Rat3 k := algebraMap (Poly3 k) (Rat3 k) (X i)
  let Q : MvPolynomial (Fin 3) (Rat3 k) := ∑ i, C (t i) * X i ^ 2
  let P (i : Fin 3) := if i = 0 then Q else 0
  let L : Fin 3 → (Fin 3 → Rat3 k) →ₗ[Rat3 k] Rat3 k := fun i => LinearMap.proj i
  have li : LinearIndependent (Rat3 k) L := by
    rw [Fintype.linearIndependent_iff]
    intro c e i
    have a := LinearMap.congr_fun e (fun j => if i = j then 1 else 0)
    simpa [L,LinearMap.sum_apply,mul_ite] using a
  have small : (∑ i, (P i).totalDegree) ≤ 2 := by
    simp [P]
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow ..).trans (by simp)
  apply (show ¬ 3 ≤ ∑ i, (P i).totalDegree by omega)
  apply h (Rat3 k) 3 L li P
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have same := congrFun eq 0
  have e : ∑ i, t i * y i ^ 2 = ∑ i, t i * x i ^ 2 := by
    simpa [P,Q,map_sum] using same
  have hz : ∑ i, t i * (y i - x i)^2 = 0 := by
    simp only [sub_pow_char, mul_sub, sum_sub_distrib, e, sub_self]
  have he : y = x := funext fun i => sub_eq_zero.mp (recover (k := k) (y-x) hz i)
  exact hy (he.symm ▸ hx)
