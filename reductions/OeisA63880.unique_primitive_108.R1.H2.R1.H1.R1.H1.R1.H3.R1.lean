import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1

/-!
The interval certificate for the eight remaining choices of the third
prime exceeded the memory limit as a single proof. The cases r = 13
and r = 17 are especially large. For 13 the exponent of 3 determines
two further searches, with the limit of the other factors differing
very little from the target near exponent 5.
-/

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ r s t a b c d f : ℕ, (r=7 ∨ r=11 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31) →
    r.Prime → s.Prime → t.Prime → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v r c * v s d * v t f ≠ 2

def H2 : Prop :=
  ∀ r s t a b c d f : ℕ, r=17 →
    r.Prime → s.Prime → t.Prime → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v r c * v s d * v t f ≠ 2

def H3 : Prop :=
  ∀ r s t a b c d f : ℕ, r=13 → a≤5 →
    r.Prime → s.Prime → t.Prime → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v r c * v s d * v t f ≠ 2

def H4 : Prop :=
  ∀ r s t a b c d f : ℕ, r=13 → 6≤a →
    r.Prime → s.Prime → t.Prime → r < s → s < t →
    2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ f →
    let v := fun (m j : ℕ) => ((m:ℚ)*(m:ℚ)^j-1)/(((m:ℚ)-1)*((m:ℚ)^j+1))
    v 3 a * v 5 b * v r c * v s d * v t f ≠ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 q r s t a b c d f h hr hs ht hqr hrs hst ha hb hc hd hf
  obtain ⟨rfl,h⟩ := h
  by_cases h13 : r = 13
  · by_cases he : a ≤ 5
    · exact h3 r s t a b c d f h13 he hr hs ht hrs hst ha hb hc hd hf
    · exact h4 r s t a b c d f h13 (by omega) hr hs ht hrs hst ha hb hc hd hf
  by_cases h17 : r = 17
  · exact h2 r s t a b c d f h17 hr hs ht hrs hst ha hb hc hd hf
  have other : r=7 ∨ r=11 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31 := by
    interval_cases r <;> first | decide | omega | norm_num at hr
  exact h1 r s t a b c d f other hr hs ht hrs hst ha hb hc hd hf

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1
