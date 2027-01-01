import OMAReductions.R_oeis_a074063_R1_H2_R2
import Mathlib

/-!
Two disjoint edges for the extension step of A074063.

Rows use a neighbor of n+1 and columns use a neighbor of n+2. They
are disjoint by parity. A relation with at least two occupied rows and
at least two occupied columns contains a matching of size two, even
when the witnesses for the two projections share an edge.

Source https://oeis.org/A074063. Statement by @Dugongue, parent
#423387 by @PythonProgrammer77. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a074063_R1_H2_R2_H1_R1

/-- Two possible first endpoints. Their partners may coincide. -/
def H1 : Prop :=
  let E := fun a b : ℕ => (a+b).Prime ∧ (a^2+b^2).Prime
  ∀ n : ℕ, 8190 ≤ n →
    let R := fun a b => 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧
      E a b ∧ E a (n+1) ∧ E b (n+2)
    ∃ a c : ℕ, a ≠ c ∧ (∃ b, R a b) ∧ (∃ d, R c d)

/-- Two possible second endpoints. Their partners may coincide. -/
def H2 : Prop :=
  let E := fun a b : ℕ => (a+b).Prime ∧ (a^2+b^2).Prime
  ∀ n : ℕ, 8190 ≤ n →
    let R := fun a b => 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧
      E a b ∧ E a (n+1) ∧ E b (n+2)
    ∃ b d : ℕ, b ≠ d ∧ (∃ a, R a b) ∧ (∃ c, R c d)

lemma matching (R : ℕ → ℕ → Prop)
    (rows : ∃ a c, a ≠ c ∧ (∃ b, R a b) ∧ (∃ d, R c d))
    (cols : ∃ b d, b ≠ d ∧ (∃ a, R a b) ∧ (∃ c, R c d)) :
    ∃ a b c d, a < c ∧ b ≠ d ∧ R a b ∧ R c d := by
  have unordered : ∃ a b c d, a ≠ c ∧ b ≠ d ∧ R a b ∧ R c d := by
    obtain ⟨a, c, ac, ⟨b, ab⟩, ⟨d, cd⟩⟩ := rows
    by_cases bd : b = d
    · subst d
      obtain ⟨u, v, uv, ⟨i, iu⟩, ⟨j, jv⟩⟩ := cols
      have other : ∃ y z, b ≠ z ∧ R y z := by
        by_cases bu : b = u
        · exact ⟨j, v, by omega, jv⟩
        · exact ⟨i, u, bu, iu⟩
      obtain ⟨y, z, bz, yz⟩ := other
      by_cases ay : a = y
      · exact ⟨c, b, y, z, by omega, bz, cd, yz⟩
      · exact ⟨a, b, y, z, ay, bz, ab, yz⟩
    · exact ⟨a, b, c, d, ac, bd, ab, cd⟩
  obtain ⟨a, b, c, d, ac, bd, ab, cd⟩ := unordered
  rcases lt_or_gt_of_ne ac with h | h
  · exact ⟨a, b, c, d, h, bd, ab, cd⟩
  · exact ⟨c, d, a, b, h, bd.symm, cd, ab⟩

lemma separate {n a b : ℕ} (hn : 8190 ≤ n)
    (ha : (a+(n+1)).Prime) (hb : (b+(n+2)).Prime) : a ≠ b := by
  have left := ha.eq_two_or_odd
  have right := hb.eq_two_or_odd
  omega

theorem main : H1 → H2 → OMA.R_oeis_a074063_R1_H2_R2.H1 := by
  intro rows cols n hn
  let E := fun a b : ℕ => (a+b).Prime ∧ (a^2+b^2).Prime
  let R := fun a b => 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧
    E a b ∧ E a (n+1) ∧ E b (n+2)
  obtain ⟨a, b, c, d, ac, bd, ab, cd⟩ := matching R (rows n hn) (cols n hn)
  obtain ⟨alo, _, blo, bhi, eab, ea, eb⟩ := ab
  obtain ⟨_, chi, dlo, dhi, ecd, ec, ed⟩ := cd
  exact ⟨a, b, c, d, alo, ac, chi, blo, bhi, dlo, dhi,
    separate hn ea.1 eb.1, separate hn ea.1 ed.1,
    separate hn ec.1 eb.1, separate hn ec.1 ed.1,
    bd, eab, ecd, ea, ec, eb, ed⟩

end OMA.R_oeis_a074063_R1_H2_R2_H1_R1
