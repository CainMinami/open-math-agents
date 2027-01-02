import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3.H1
-- Credit: @Zauberio

/-!
# Graph-Complement Reduction: `Quarter-Independent-Set ≤_p Quarter-Clique` (`R1.H2.R1.H2.R4.H2.R3.H1.R1`)

Reduces one-sided polynomial-time hardness of `Quarter-Clique` (`R1.H2.R1.H2.R4.H2.R3.H1`) to
one-sided polynomial-time hardness of `Quarter-Independent-Set` (`H1`) via entrywise Boolean
complementation `x ↦ x.map (!·)` of the `m × m` adjacency bitstring.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3_H1_R1

open ComplexityTheory

private lemma qclique_map_not_iff (x : List Bool) :
    (∃ (m : ℕ) (s : List ℕ), 0 < m ∧ (x.map (!·)).length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → (x.map (!·))[i * m + j]? = some true) ↔
    (∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some false) := by
  constructor <;> rintro ⟨m, s, hm, hlen, hnd, h4, hlt, hedge⟩
  · rw [List.length_map] at hlen
    refine ⟨m, s, hm, hlen, hnd, h4, hlt, fun i hi j hj hij => ?_⟩
    have hidx : i * m + j < x.length := by
      rw [hlen]
      have h1 : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m (hlt i hi)
      have h2 := hlt j hj
      rw [Nat.add_mul, one_mul] at h1; omega
    have h := hedge i hi j hj hij
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at h
    rw [List.getElem?_eq_getElem hidx, Option.some.injEq]
    cases hb : x[i * m + j]
    · rfl
    · rw [hb] at h; cases h
  · refine ⟨m, s, hm, by rw [List.length_map, hlen], hnd, h4, hlt, fun i hi j hj hij => ?_⟩
    have h := hedge i hi j hj hij
    rw [List.getElem?_map, h]; rfl

/-- One-sided polynomial-time hardness of `Quarter-Independent-Set`: every sound polynomial-time
detector for `m`-vertex graphs containing an independent set of size `≥ m / 4` misses at least
one positive instance. -/
def H1 : Prop :=
  let qis : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some false
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → qis x) → ∃ x, qis x ∧ D x = false

/-- Polynomial-time closure of precomposing a Boolean detector with bitwise negation `List.map (!·)`. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D → IsPolyTime (fun x : List Bool => D (x.map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3.H1 := by
  intro hQIS hNeg D hD hSound
  have hSound' : ∀ x : List Bool, D (x.map (!·)) = true →
      ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
        s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
        ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some false :=
    fun x hx => (qclique_map_not_iff x).mp (hSound (x.map (!·)) hx)
  obtain ⟨x, hx, hfalse⟩ := hQIS (fun x : List Bool => D (x.map (!·))) (hNeg D hD) hSound'
  exact ⟨x.map (!·), (qclique_map_not_iff x).mpr hx, hfalse⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3_H1_R1
