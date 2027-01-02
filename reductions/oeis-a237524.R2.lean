import OMAStatements.S_oeis_a237524
import Mathlib

/-!
# Totient powers by splitting a scaled power of two

Source: https://oeis.org/A237524 (Zhi-Wei Sun).
The use of equal-sum powers of two for adjusting exponents was also
described in the desk notes by @pankajarm. We use a binary tree with
two possible top splits. It realizes an entire interval of product
exponents of width floor((h−2)^2/4) for h summands. The other terms
can be arbitrary, provided the odd part of a single totient is a
k-th power. In particular this covers arbitrarily large powers of
two for every fixed k ≥ 7 by taking the prefix empty.

The residual test asks for k−2 parts and a product completing the
totient. The last two summands are recovered from a discriminant.
-/
namespace OMA.R_oeis_a237524_R2

/-- Construct the representation for both binary families. -/
def H1 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 2*k+1 < n → ((∃ b : ℕ, n-(2*k+1) < 2^b ∧ 2*b^2 ≤ k+1) ∨
        ∃ (l : List ℕ) (h a c u t : ℕ), l.length+h = k ∧ (∀ x ∈ l, 0 < x) ∧
          1 ≤ h ∧ h ≤ a ∧ 4*(k-1) ≤ (h-2)^2 ∧ 0 < c ∧
          l.sum + c*2^a = n ∧ Nat.totient (2*(l.prod*c^h)) = 2^u*t^k) →
    ∃ l : List ℕ, l.length = k ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧
      ∃ t : ℕ, Nat.totient l.prod = t^k

/-- Test a prefix product against a quadratic discriminant for the
remaining parameters. -/
def H2 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 2*k+1 < n → ¬ ((∃ b : ℕ, n-(2*k+1) < 2^b ∧ 2*b^2 ≤ k+1) ∨
        ∃ (l : List ℕ) (h a c u t : ℕ), l.length+h = k ∧ (∀ x ∈ l, 0 < x) ∧
          1 ≤ h ∧ h ≤ a ∧ 4*(k-1) ≤ (h-2)^2 ∧ 0 < c ∧
          l.sum + c*2^a = n ∧ Nat.totient (2*(l.prod*c^h)) = 2^u*t^k) →
    ∃ (l : List ℕ) (d y t : ℕ), l.length+2 = k ∧ (∀ x ∈ l, 0 < x) ∧
      0 < d ∧ (n-l.sum)^2 = y^2+4*d ∧ Nat.totient (l.prod*d) = t^k

theorem pair {s y d : ℕ} (hd : 0 < d) (eq : s^2 = y^2+4*d) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=s ∧ a*b=d := by
  have lt : y < s := by nlinarith
  have mod4 (x : ℕ) : x^2 % 4 = x % 2 := by
    rw [pow_two, Nat.mul_mod]
    have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> omega
  have mp : s%2 = y%2 := by
    rw [← mod4,← mod4 y,eq,Nat.add_mul_mod_self_left]
  let a := (s+y)/2
  let b := (s-y)/2
  have ea : 2*a = s+y := by dsimp [a]; omega
  have eb : 2*b+y = s := by dsimp [b]; omega
  exact ⟨a,b,by omega,by omega,by omega,by
    have es : a+b = s := by omega
    have ey : b+y = a := by omega
    rw [← es,← ey] at eq
    rw [← ey]
    nlinarith⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237524.main := by
  intro covered test k n hk hn
  have parts : ∃ l : List ℕ, l.length = k ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧
      ∃ t : ℕ, Nat.totient l.prod = t^k := by
    by_cases h : ((∃ b : ℕ, n-(2*k+1) < 2^b ∧ 2*b^2 ≤ k+1) ∨
        ∃ (l : List ℕ) (h a c u t : ℕ), l.length+h = k ∧ (∀ x ∈ l, 0 < x) ∧
          1 ≤ h ∧ h ≤ a ∧ 4*(k-1) ≤ (h-2)^2 ∧ 0 < c ∧
          l.sum + c*2^a = n ∧ Nat.totient (2*(l.prod*c^h)) = 2^u*t^k)
    · exact covered k n hk hn h
    obtain ⟨l,d,y,t,len,pos,hd,eq,tot⟩ := test k n hk hn h
    obtain ⟨a,b,ha,hb,sum,prod⟩ := pair hd eq
    refine ⟨l++[a,b],?_,?_,?_,t,?_⟩
    · simpa using len
    · intro x hx
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with hx|rfl|rfl
      · exact pos x hx
      · exact ha
      · exact hb
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      omega
    · simpa [prod] using tot
  obtain ⟨l,len,pos,sum,t,tot⟩ := parts
  subst k
  refine ⟨l.get,fun i => pos _ (l.get_mem i),?_,t,?_⟩
  · rwa [← List.sum_ofFn,List.ofFn_get]
  · rwa [← List.prod_ofFn,List.ofFn_get]
end OMA.R_oeis_a237524_R2
