import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3.H1
-- Credit: @Zauberio

/-!
# Gallai Complement Reduction: `Three-Quarter-Vertex-Cover ≤_p Quarter-Clique` (`R1.H2.R1.H2.R4.H2.R3.H1.R2`)

Reduces one-sided polynomial-time hardness of `Quarter-Clique` (`R1.H2.R1.H2.R4.H2.R3.H1`) to
one-sided polynomial-time hardness of `Three-Quarter-Vertex-Cover` (`4 * |c| ≤ 3 * m`) (`H1`):
an `m`-vertex graph `G` has a vertex cover `c` of size `≤ 3 * m / 4` if and only if its complement
`Ḡ` (`x.map (!·)`) has a clique `s = [0, m) \ c` of size `≥ m / 4`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3_H1_R2

open ComplexityTheory

private lemma qclique_map_not_iff_vc34 (x : List Bool) :
    (∃ (m : ℕ) (s : List ℕ), 0 < m ∧ (x.map (!·)).length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → (x.map (!·))[i * m + j]? = some true) ↔
    (∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 4 * c.length ≤ 3 * m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c) := by
  constructor
  · rintro ⟨m, s, hm, hlen, hnd, h4, hlt, hedge⟩
    rw [List.length_map] at hlen
    let c := (List.range m).filter (fun i => decide (i ∉ s))
    have hc_nd : c.Nodup := (List.nodup_range).filter _
    have hc_sub : ∀ i ∈ c, i < m := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hcard : c.length + s.length = m := by
      have hsc : s.toFinset ⊆ Finset.range m := by
        intro i hi; exact Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
      have hcf : c.toFinset = Finset.range m \ s.toFinset := by
        ext i
        simp only [c, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_range]
      have h1 : c.length = c.toFinset.card := (List.toFinset_card_of_nodup hc_nd).symm
      have h2 : s.length = s.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      rw [h1, h2, hcf, Finset.card_sdiff_add_card_eq_card hsc, Finset.card_range]
    refine ⟨m, c, hm, hlen, hc_nd, by omega, hc_sub, fun i hi j hj hij hxy => ?_⟩
    by_contra hnot
    push_neg at hnot
    have his : i ∈ s := by
      by_contra hni
      exact hnot.1 (List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hni⟩)
    have hjs : j ∈ s := by
      by_contra hnj
      exact hnot.2 (List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hnj⟩)
    have hcl := hedge i his j hjs hij
    rw [List.getElem?_map, hxy] at hcl
    cases hcl
  · rintro ⟨m, c, hm, hlen, hnd, h34, hlt, hcov⟩
    let s := (List.range m).filter (fun i => decide (i ∉ c))
    have hs_nd : s.Nodup := (List.nodup_range).filter _
    have hs_sub : ∀ i ∈ s, i < m := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hcard : s.length + c.length = m := by
      have hcc : c.toFinset ⊆ Finset.range m := by
        intro i hi; exact Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
      have hsf : s.toFinset = Finset.range m \ c.toFinset := by
        ext i
        simp only [s, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_range]
      have h1 : s.length = s.toFinset.card := (List.toFinset_card_of_nodup hs_nd).symm
      have h2 : c.length = c.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      rw [h1, h2, hsf, Finset.card_sdiff_add_card_eq_card hcc, Finset.card_range]
    refine ⟨m, s, hm, by rw [List.length_map, hlen], hs_nd, by omega, hs_sub, fun i hi j hj hij => ?_⟩
    have hi_m : i < m := hs_sub i hi
    have hj_m : j < m := hs_sub j hj
    have hni : i ∉ c := of_decide_eq_true (List.mem_filter.mp hi).2
    have hnj : j ∉ c := of_decide_eq_true (List.mem_filter.mp hj).2
    have hidx : i * m + j < x.length := by
      rw [hlen]
      have h1 : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi_m
      rw [Nat.add_mul, one_mul] at h1; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq]
    cases hb : x[i * m + j]
    · rfl
    · exfalso
      have htrue : x[i * m + j]? = some true := by
        rw [List.getElem?_eq_getElem hidx, hb]
      rcases hcov i hi_m j hj_m hij htrue with hc | hc
      · exact hni hc
      · exact hnj hc

/-- One-sided polynomial-time hardness of `Three-Quarter-Vertex-Cover`: every sound polynomial-time
detector for `m`-vertex graphs admitting a vertex cover of size `≤ 3 * m / 4` misses at least
one positive instance. -/
def H1 : Prop :=
  let vc34 : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 4 * c.length ≤ 3 * m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → vc34 x) → ∃ x, vc34 x ∧ D x = false

/-- Polynomial-time closure of precomposing a Boolean detector with bitwise negation `List.map (!·)`. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D → IsPolyTime (fun x : List Bool => D (x.map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3.H1 := by
  intro hVC hNeg D hD hSound
  have hSound' : ∀ x : List Bool, D (x.map (!·)) = true →
      ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
        c.Nodup ∧ 4 * c.length ≤ 3 * m ∧ (∀ i ∈ c, i < m) ∧
        ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c :=
    fun x hx => (qclique_map_not_iff_vc34 x).mp (hSound (x.map (!·)) hx)
  obtain ⟨x, hx, hfalse⟩ := hVC (fun x : List Bool => D (x.map (!·))) (hNeg D hD) hSound'
  exact ⟨x.map (!·), (qclique_map_not_iff_vc34 x).mpr hx, hfalse⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3_H1_R2
