import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
The search for supports beginning with 3, 5 and 17 is grouped by the
exponent of 3 to bound memory during kernel verification. Each group
has a separate exhaustive interval certificate for the two larger
primes and all five exponents.
-/

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ s t a b c d f : ℕ, s.Prime → t.Prime → 17 < s → s < t →
    2 ≤ a → a ≤ 8 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v 17 c * v s d * v t f ≠ 2

def H2 : Prop :=
  ∀ s t a b c d f : ℕ, s.Prime → t.Prime → 17 < s → s < t →
    9 ≤ a → a ≤ 11 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v 17 c * v s d * v t f ≠ 2

def H3 : Prop :=
  ∀ s t a b c d f : ℕ, s.Prime → t.Prime → 17 < s → s < t →
    12 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v 17 c * v s d * v t f ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 r s t a b c d f hrange hr hs ht hrs hst ha hb hc hd hf
  subst r
  by_cases ha0 : a ≤ 8
  · exact h1 s t a b c d f hs ht hrs hst (by omega) ha0 hb hc hd hf
  by_cases ha1 : a ≤ 11
  · exact h2 s t a b c d f hs ht hrs hst (by omega) ha1 hb hc hd hf
  exact h3 s t a b c d f hs ht hrs hst (by omega) hb hc hd hf

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
