import OMAStatements.S_mo_440759_c2

open OMA.S_mo_440759_c2 MvPolynomial

namespace Plane

abbrev K := ZMod 2
abbrev A := MvPolynomial Bool K

def origin : A →ₐ[K] K :=
  { (constantCoeff : A →+* K) with
    commutes' := fun r => constantCoeff_C Bool r }

lemma origin_X (i : Bool) : origin (X i) = 0 := constantCoeff_X K i
lemma origin_C (r : K) : origin (C r) = r := constantCoeff_C Bool r

lemma ord_zero (n : ℕ) : orderAtMost origin n (fun _ => 0) := by
  induction n with
  | zero => simp [orderAtMost]
  | succ n ih => simpa [orderAtMost] using ih

lemma ord_add (n : ℕ) (f h : A → K) (hf : orderAtMost origin n f)
    (hh : orderAtMost origin n h) : orderAtMost origin n (fun b => f b + h b) := by
  induction n generalizing f h with
  | zero =>
    intro a b
    dsimp only
    rw [hf a b, hh a b, mul_add]
  | succ n ih =>
    intro a
    simp only [mul_add, add_sub_add_comm]
    exact ih _ _ (hf a) (hh a)

-- Allow a polynomial weight so multiplication by a variable lowers the index.
lemma ord_coeff (n : ℕ) (m : Bool →₀ ℕ) (hm : m false + m true = n) (w : A) :
    orderAtMost origin n (fun b => coeff m (w * b)) := by
  induction n generalizing m w with
  | zero =>
    have h : m = 0 := by
      ext i
      cases i <;> simp <;> omega
    subst m
    intro a b
    change origin (w * (a * b)) = origin a * origin (w * b)
    simp only [map_mul]
    ring
  | succ n ih =>
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      simp only [origin_C, mul_left_comm w (C r), coeff_C_mul, sub_self]
      exact ord_zero n
    | add a b ha hb =>
      simp only [add_mul, mul_add, coeff_add, map_add, add_sub_add_comm]
      exact ord_add n _ _ ha hb
    | mul_X a i _ =>
      have rearr (b : A) : w * (a * X i * b) = (w * a * b) * X i := by ring
      simp only [map_mul, origin_X, mul_zero, zero_mul, sub_zero, rearr, coeff_mul_X']
      by_cases hi : i ∈ m.support
      · simp only [if_pos hi]
        apply ih
        rw [Finsupp.mem_support_iff] at hi
        cases i <;> simp <;> omega
      · simp only [if_neg hi]
        exact ord_zero n

noncomputable def idx : Bool →₀ ℕ :=
  (Finsupp.single false 1 + Finsupp.single false 1) + Finsupp.single true 1

noncomputable def test : A →ₗ[K] K := lcoeff K idx

lemma test_order : orderAtMost origin 3 test := by
  have h := ord_coeff 3 idx (by simp [idx]) 1
  simp only [one_mul] at h
  exact h

noncomputable def cubic (i j : Bool) : A := X i * X i * X j

lemma separates : test (cubic false true) ≠ test (cubic true false) := by
  change coeff idx (cubic false true) ≠ coeff idx (cubic true false)
  have h : cubic true false = (X false * X true : A) * X true := by
    unfold cubic
    ring
  rw [h]
  unfold idx cubic
  rw [coeff_mul_X, coeff_mul_X, coeff_mul_X, coeff_mul_X']
  simp

-- The cubic symbol is u²v, symmetric in u,v over the two-element field.
lemma invariant (k : ℕ) (hk : k ≤ 3) (D : ℕ → (A →ₗ[K] K))
    (h0 : D 0 = origin.toLinearMap)
    (law : ∀ i ≤ k, ∀ a b : A,
      D i (a*b) = ∑ j ∈ Finset.range (i+1), D j a * D (i-j) b) :
    D k (cubic false true) = D k (cubic true false) := by
  have symm : ∀ u v : ZMod 2, u * u * v = v * v * u := by decide
  have z (i : Bool) : D 0 (X i) = 0 := by rw [h0]; exact origin_X i
  unfold cubic
  interval_cases k <;>
    simp (disch := omega) [law, Finset.sum_range_succ, z]
  exact symm _ _

end Plane

open Plane

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440759_c2.main) := by
  intro claim
  let : Algebra.Smooth K A := ⟨inferInstance, inferInstance⟩
  have pos : 0 < ringChar K := by rw [ZMod.ringChar_zmod_n]; decide
  have mem := (claim K A K pos origin 3 test).mp test_order
  apply separates
  generalize test = t at mem ⊢
  induction mem using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨k, hk, D, h0, rfl, law⟩ := hh
    exact invariant k hk D h0 law
  | zero => rfl
  | add f g _ _ hf hg => simp only [LinearMap.add_apply, hf, hg]
  | smul c f _ hf => simp only [LinearMap.smul_apply, hf]
