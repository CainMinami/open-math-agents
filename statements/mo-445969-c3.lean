-- corrects: mo-445969-c2
import Mathlib

/-!
# Dimension and structure of the kernel of a cocycle map over F_2

Original source: https://mathoverflow.net/questions/445969

The MathOverflow post asks to compute the kernel (or at least the dimension of the kernel) of the
linear map
  f_{k,n} : F_n[x_1, ..., x_k] -> F_n[x_1, ..., x_{k+1}]
over F_2, where F_n[x_1, ..., x_k] is spanned by monomials x_1^{a_1} ... x_k^{a_k} with
a_1 + ... + a_k = n and a_i >= 1, and
  f_{k,n}(p) = p(x_2, ..., x_{k+1})
             + sum_{i=1}^k p(x_1, ..., x_{i-1}, x_i + x_{i+1}, x_{i+2}, ..., x_{k+1})
             + p(x_1, ..., x_k).

Why mo-445969-c2 was insufficient: mo-445969-c2 only proved correctness of a generic row-reduction
procedure applied to the matrix of f_{k,n}, without computing ker f_{k,n} or a closed-form
formula for dim(ker f_{k,n}).

This corrected edition formalizes f_{k,n} directly on MvPolynomial (Fin k) (ZMod 2) and states:
1. f_{k,n} maps F_n[x_1, ..., x_k] into F_n[x_1, ..., x_{k+1}].
2. The exact direct-sum description of the kernel: ker f_{1,n} = H_{1,n} and
   ker f_{k+1,n} = im f_{k,n} ⊕ H_{k+1,n} for all k, n >= 1, where H_{k,n} is the span of the
   monomials x_1^{a_1} ... x_k^{a_k} indexed by nondecreasing k-tuples of powers of 2 summing to n,
   having dimension b(k, n) = binPartCount k n.
3. The exact closed-form dimension formula for dim_{F_2}(ker f_{k,n}) for all k, n >= 1, together
   with its simplified binomial form for k, n >= 2.
-/

namespace OMA.S_mo_445969_c3

/-- The subspace F_n[x_1, ..., x_k] of MvPolynomial (Fin k) (ZMod 2) spanned by monomials
x_1^{a_1} ... x_k^{a_k} with positive exponents summing to n. -/
noncomputable def polySpace (k n : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin k) (ZMod 2)) :=
  Submodule.span (ZMod 2)
    {p | ∃ a : Fin k → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i = n) ∧
      p = ∏ i : Fin k, MvPolynomial.X i ^ a i}

/-- The cocycle map f_k : F_2[x_1, ..., x_k] -> F_2[x_1, ..., x_{k+1}]. -/
noncomputable def fMap (k : ℕ) :
    MvPolynomial (Fin k) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin (k + 1)) (ZMod 2) :=
  (MvPolynomial.aeval (fun j : Fin k => MvPolynomial.X j.succ)).toLinearMap +
  (∑ i : Fin k,
    (MvPolynomial.aeval (fun j : Fin k =>
      if j < i then MvPolynomial.X j.castSucc
      else if j = i then MvPolynomial.X j.castSucc + MvPolynomial.X j.succ
      else MvPolynomial.X j.succ)).toLinearMap) +
  (MvPolynomial.aeval (fun j : Fin k => MvPolynomial.X j.castSucc)).toLinearMap

/-- The restriction f_{k,n} of fMap k to F_n[x_1, ..., x_k]. -/
noncomputable def f (k n : ℕ) :
    polySpace k n →ₗ[ZMod 2] MvPolynomial (Fin (k + 1)) (ZMod 2) :=
  (fMap k).domRestrict (polySpace k n)

/-- The cohomology representative subspace H_{k,n} spanned by monomials x_1^{a_1} ... x_k^{a_k}
where a_1 <= ... <= a_k are powers of 2 summing to n. -/
noncomputable def pow2Space (k n : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin k) (ZMod 2)) :=
  Submodule.span (ZMod 2)
    {p | ∃ a : Fin k → ℕ, (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ (∑ i, a i = n) ∧
      p = ∏ i : Fin k, MvPolynomial.X i ^ a i}

/-- The number b(k, n) of partitions of n into k powers of 2 (represented as nondecreasing
k-tuples of powers of 2 summing to n). -/
noncomputable def binPartCount (k n : ℕ) : ℕ :=
  Nat.card {a : Fin k → ℕ // (∀ i, ∃ r : ℕ, a i = 2 ^ r) ∧ Monotone a ∧ ∑ i, a i = n}

theorem main :
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      Submodule.map (fMap k) (polySpace k n) ≤ polySpace (k + 1) n) ∧
    (∀ n : ℕ, 1 ≤ n →
      polySpace 1 n ⊓ LinearMap.ker (fMap 1) = pow2Space 1 n) ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      polySpace (k + 1) n ⊓ LinearMap.ker (fMap (k + 1)) =
        Submodule.map (fMap k) (polySpace k n) ⊔ pow2Space (k + 1) n ∧
      Disjoint (Submodule.map (fMap k) (polySpace k n)) (pow2Space (k + 1) n)) ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      Module.finrank (ZMod 2) (pow2Space k n) = binPartCount k n) ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      (Module.finrank (ZMod 2) (LinearMap.ker (f k n)) : ℤ) =
        (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * (binPartCount j n : ℤ)) +
        (∑ j ∈ Finset.Icc 1 (k - 1),
          (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (n - 1) (j - 1) : ℤ))) ∧
    (∀ k n : ℕ, 2 ≤ k → 2 ≤ n →
      (Module.finrank (ZMod 2) (LinearMap.ker (f k n)) : ℤ) =
        (Nat.choose (n - 2) (k - 2) : ℤ) +
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * (binPartCount j n : ℤ)) := by
  sorry

end OMA.S_mo_445969_c3
