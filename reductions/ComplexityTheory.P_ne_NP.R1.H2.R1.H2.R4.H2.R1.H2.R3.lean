import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R1.H2
-- Karp triangle-padding reduction: Quarter-Vertex-Cover (`4 * |c| ≤ m`) to
-- Half-Vertex-Cover (`2 * |c'| ≤ 5m`) via `G ⊔ G ⊔ m·K_3`.

/-!
# Quarter-Vertex-Cover to Half-Vertex-Cover via `G ⊔ G ⊔ m·K_3`

Given an `m × m` adjacency matrix `x` of a graph `G` (`m ≥ 1`), build the `5m × 5m`
adjacency matrix `y` of `H := G ⊔ G ⊔ m·K_3`:
- Vertices `{0, ..., m - 1}` form copy 1 of `G`;
- Vertices `{m, ..., 2m - 1}` form copy 2 of `G`;
- For each `t < m`, vertices `{2m + 3t, 2m + 3t + 1, 2m + 3t + 2}` form a triangle `K_3`.

Forward: any vertex cover `c` of `G` with `4 * |c| ≤ m` lifts to
`c' := c ∪ (c + m) ∪ {2m + 3t, 2m + 3t + 1 | t < m}` of size `2 * |c| + 2m`,
satisfying `2 * |c'| = 4 * |c| + 4m ≤ 5m`.
Backward: any vertex cover `c'` of `H` with `2 * |c'| ≤ 5m` must contain at least `2`
vertices from each of the `m` disjoint triangles `T_t` (at least `2m` vertices total in
`{2m, ..., 5m - 1}`). Thus the projections `c₁ = c' ∩ [0, m)` and `c₂ = (c' ∩ [m, 2m)) - m`
are both vertex covers of `G` with `|c₁| + |c₂| ≤ |c'| - 2m`, hence
`2 * (|c₁| + |c₂|) ≤ 2 * |c'| - 4m ≤ m`, so the smaller of `c₁, c₂` satisfies
`4 * |c| ≤ m`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1_H2_R3

open ComplexityTheory

private lemma tri_cover_ge2 (m : ℕ) (c' : Finset ℕ)
    (hcov : ∀ i < 5 * m, ∀ j < 5 * m, i < j →
      2 * m ≤ i → (i - 2 * m) / 3 = (j - 2 * m) / 3 → i ∈ c' ∨ j ∈ c') (t : ℕ) (ht : t < m) :
    2 ≤ (c'.filter (fun v => 2 * m + 3 * t ≤ v ∧ v < 2 * m + 3 * t + 3)).card := by
  let a := 2 * m + 3 * t
  let b := 2 * m + 3 * t + 1
  let d := 2 * m + 3 * t + 2
  let S := c'.filter (fun v => a ≤ v ∧ v < a + 3)
  have hab : a ∈ c' ∨ b ∈ c' := hcov a (by omega) b (by omega) (by omega) (by omega) (by omega)
  have had : a ∈ c' ∨ d ∈ c' := hcov a (by omega) d (by omega) (by omega) (by omega) (by omega)
  have hbd : b ∈ c' ∨ d ∈ c' := hcov b (by omega) d (by omega) (by omega) (by omega) (by omega)
  have hpair : ∀ u v, u ≠ v → u ∈ c' → v ∈ c' → a ≤ u → u < a + 3 → a ≤ v → v < a + 3 → 2 ≤ S.card := by
    intro u v huv hu hv hua1 hua2 hva1 hva2
    have hsub : ({u, v} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, hua1, hua2⟩
      · exact Finset.mem_filter.mpr ⟨hv, hva1, hva2⟩
    calc 2 = ({u, v} : Finset ℕ).card := (Finset.card_pair huv).symm
      _ ≤ S.card := Finset.card_le_card hsub
  rcases hab with ha | hb
  · rcases hbd with hb | hd
    · exact hpair a b (by omega) ha hb (by omega) (by omega) (by omega) (by omega)
    · exact hpair a d (by omega) ha hd (by omega) (by omega) (by omega) (by omega)
  · rcases had with ha | hd
    · exact hpair a b (by omega) ha hb (by omega) (by omega) (by omega) (by omega)
    · exact hpair b d (by omega) hb hd (by omega) (by omega) (by omega) (by omega)

/-- One-sided polynomial-time detection hardness for Quarter-Vertex-Cover (`4 * |c| ≤ m`). -/
def H1 : Prop :=
  let qvcover : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 4 * c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → qvcover x) → ∃ x, qvcover x ∧ D x = false

/-- Polynomial-time compilation of the `G ⊔ G ⊔ m·K_3` graph-padding reduction. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    ∃ D' : List Bool → Bool, IsPolyTime D' ∧
    ∀ x : List Bool,
      (∀ m : ℕ, 0 < m → x.length = m * m →
        ∃ y : List Bool, y.length = (5 * m) * (5 * m) ∧
          (∀ i < 5 * m, ∀ j < 5 * m, i < j →
            (y[i * (5 * m) + j]? = some true ↔
              (j < m ∧ x[i * m + j]? = some true) ∨
              (m ≤ i ∧ j < 2 * m ∧ x[(i - m) * m + (j - m)]? = some true) ∨
              (2 * m ≤ i ∧ (i - 2 * m) / 3 = (j - 2 * m) / 3))) ∧
          D' x = D y) ∧
      ((¬ ∃ m : ℕ, 0 < m ∧ x.length = m * m) → D' x = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1.H2 := by
  intro hQVC hComp D hD hDsound
  obtain ⟨D', hD', hDspec⟩ := hComp D hD
  let qvcover : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (c : List ℕ), 0 < m ∧ x.length = m * m ∧
      c.Nodup ∧ 4 * c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i * m + j]? = some true → i ∈ c ∨ j ∈ c
  have hD'sound : ∀ x, D' x = true → qvcover x := by
    intro x hD'x
    by_cases hsq : ∃ m : ℕ, 0 < m ∧ x.length = m * m
    · obtain ⟨m, hm, hxlen⟩ := hsq
      obtain ⟨y, hylen, hyedge, hDeq⟩ := (hDspec x).1 m hm hxlen
      rw [hDeq] at hD'x
      obtain ⟨m', c', hm', hylen', hc'nd, hc'sz, hc'lt, hc'cov⟩ := hDsound y hD'x
      have hmm : m' = 5 * m := by
        have hsq_eq : m' * m' = (5 * m) * (5 * m) := by omega
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by simpa [pow_two] using hsq_eq)
      subst hmm
      let cFin : Finset ℕ := c'.toFinset
      have hcFin_card : cFin.card = c'.length := List.toFinset_card_of_nodup hc'nd
      let c1Fin : Finset ℕ := cFin.filter (fun v => v < m)
      let c2Raw : Finset ℕ := cFin.filter (fun v => m ≤ v ∧ v < 2 * m)
      let cTri : Finset ℕ := cFin.filter (fun v => 2 * m ≤ v)
      have hdisj12 : Disjoint c1Fin c2Raw := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.mp hv1).2
        have h2 := (Finset.mem_filter.mp hv2).2
        omega
      have hdisj12_tri : Disjoint (c1Fin ∪ c2Raw) cTri := by
        rw [Finset.disjoint_left]
        intro v hv12 hv3
        have h3 := (Finset.mem_filter.mp hv3).2
        rcases Finset.mem_union.mp hv12 with hv1 | hv2
        · have h1 := (Finset.mem_filter.mp hv1).2; omega
        · have h2 := (Finset.mem_filter.mp hv2).2; omega
      have hsub_all : (c1Fin ∪ c2Raw) ∪ cTri ⊆ cFin := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv12 | hv3
        · rcases Finset.mem_union.mp hv12 with hv1 | hv2
          · exact (Finset.mem_filter.mp hv1).1
          · exact (Finset.mem_filter.mp hv2).1
        · exact (Finset.mem_filter.mp hv3).1
      have hsum_card : c1Fin.card + c2Raw.card + cTri.card ≤ cFin.card := by
        have h1 := Finset.card_le_card hsub_all
        rw [Finset.card_union_of_disjoint hdisj12_tri, Finset.card_union_of_disjoint hdisj12] at h1
        exact h1
      have htri_ge : 2 * m ≤ cTri.card := by
        have hcov_tri : ∀ i < 5 * m, ∀ j < 5 * m, i < j →
            2 * m ≤ i → (i - 2 * m) / 3 = (j - 2 * m) / 3 → i ∈ cFin ∨ j ∈ cFin := by
          intro i hi j hj hij hi2m hdiv
          have hedge : y[i * (5 * m) + j]? = some true :=
            (hyedge i hi j hj hij).mpr (Or.inr (Or.inr ⟨hi2m, hdiv⟩))
          rcases hc'cov i hi j hj hij hedge with hi' | hj'
          · exact Or.inl (List.mem_toFinset.mpr hi')
          · exact Or.inr (List.mem_toFinset.mpr hj')
        have hmaps : ∀ v ∈ cTri, (v - 2 * m) / 3 ∈ Finset.range m := by
          intro v hv
          obtain ⟨hvc, hv2m⟩ := Finset.mem_filter.mp hv
          have hv5m : v < 5 * m := hc'lt v (List.mem_toFinset.mp hvc)
          exact Finset.mem_range.mpr (by omega)
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun v => (v - 2 * m) / 3) hmaps
        rw [hfib]
        calc 2 * m = ∑ _t ∈ Finset.range m, 2 := by simp [mul_comm]
          _ ≤ ∑ t ∈ Finset.range m, (cTri.filter (fun v => (v - 2 * m) / 3 = t)).card := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htm : t < m := Finset.mem_range.mp ht
              have h2 := tri_cover_ge2 m cFin hcov_tri t htm
              refine h2.trans (Finset.card_le_card fun v hv => ?_)
              obtain ⟨hvc, hlo, hhi⟩ := Finset.mem_filter.mp hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvc, by omega⟩, by omega⟩
      let c2Fin : Finset ℕ := c2Raw.image (fun v => v - m)
      have hc2_card : c2Fin.card = c2Raw.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
      by_cases hcmp : c1Fin.card ≤ c2Fin.card
      · refine ⟨m, c1Fin.toList, hm, hxlen, Finset.nodup_toList _, ?_, ?_, ?_⟩
        · rw [Finset.length_toList]; omega
        · intro i hi
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        · intro i hi j hj hij hxe
          have hedge : y[i * (5 * m) + j]? = some true :=
            (hyedge i (by omega) j (by omega) hij).mpr (Or.inl ⟨hj, hxe⟩)
          rcases hc'cov i (by omega) j (by omega) hij hedge with hi' | hj'
          · exact Or.inl (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi', hi⟩))
          · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj', hj⟩))
      · refine ⟨m, c2Fin.toList, hm, hxlen, Finset.nodup_toList _, ?_, ?_, ?_⟩
        · rw [Finset.length_toList]; omega
        · intro i hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hi)
          have hv' := (Finset.mem_filter.mp hv).2
          omega
        · intro i hi j hj hij hxe
          have hedge : y[(i + m) * (5 * m) + (j + m)]? = some true := by
            refine (hyedge (i + m) (by omega) (j + m) (by omega) (by omega)).mpr ?_
            right; left
            refine ⟨by omega, by omega, ?_⟩
            simpa [Nat.add_sub_cancel] using hxe
          rcases hc'cov (i + m) (by omega) (j + m) (by omega) (by omega) hedge with hi' | hj'
          · left
            refine Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i + m, ?_, by omega⟩)
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi', by omega, by omega⟩
          · right
            refine Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j + m, ?_, by omega⟩)
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj', by omega, by omega⟩
    · exfalso
      have hfalse := (hDspec x).2 hsq
      rw [hfalse] at hD'x
      exact Bool.false_ne_true hD'x
  obtain ⟨x, hxQVC, hD'x⟩ := hQVC D' hD' hD'sound
  obtain ⟨m, c, hm, hxlen, hcnd, hcsz, hclt, hccov⟩ := hxQVC
  obtain ⟨y, hylen, hyedge, hDeq⟩ := (hDspec x).1 m hm hxlen
  rw [hDeq] at hD'x
  let c1Fin : Finset ℕ := c.toFinset
  let c2Fin : Finset ℕ := c1Fin.image (fun v => v + m)
  let t0Fin : Finset ℕ := (Finset.range m).image (fun t => 2 * m + 3 * t)
  let t1Fin : Finset ℕ := (Finset.range m).image (fun t => 2 * m + 3 * t + 1)
  let c'Fin : Finset ℕ := (c1Fin ∪ c2Fin) ∪ (t0Fin ∪ t1Fin)
  have hc1_card : c1Fin.card = c.length := List.toFinset_card_of_nodup hcnd
  have hc2_card : c2Fin.card = c1Fin.card :=
    Finset.card_image_of_injOn (fun a _ b _ h => by omega)
  have ht0_card : t0Fin.card = m := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), Finset.card_range]
  have ht1_card : t1Fin.card = m := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), Finset.card_range]
  have hcard_le : c'Fin.card ≤ 2 * c.length + 2 * m := by
    calc c'Fin.card ≤ (c1Fin ∪ c2Fin).card + (t0Fin ∪ t1Fin).card := Finset.card_union_le _ _
      _ ≤ (c1Fin.card + c2Fin.card) + (t0Fin.card + t1Fin.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = 2 * c.length + 2 * m := by omega
  refine ⟨y, ⟨5 * m, c'Fin.toList, by omega, hylen, Finset.nodup_toList _, ?_, ?_, ?_⟩, hD'x⟩
  · rw [Finset.length_toList]; omega
  · intro v hv
    have hv' := Finset.mem_toList.mp hv
    rcases Finset.mem_union.mp hv' with hv12 | hvt
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · have := hclt v (List.mem_toFinset.mp hv1); omega
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv2
        have := hclt u (List.mem_toFinset.mp hu); omega
    · rcases Finset.mem_union.mp hvt with h0 | h1
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h0
        have := Finset.mem_range.mp ht; omega
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
        have := Finset.mem_range.mp ht; omega
  · intro i hi j hj hij hye
    rcases (hyedge i hi j hj hij).mp hye with ⟨hjm, hxe⟩ | ⟨him, hj2m, hxe⟩ | ⟨hi2m, hdiv⟩
    · rcases hccov i (by omega) j hjm hij hxe with hi' | hj'
      · exact Or.inl (Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hi'))))
      · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hj'))))
    · rcases hccov (i - m) (by omega) (j - m) (by omega) (by omega) hxe with hi' | hj'
      · left
        refine Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.mpr ⟨i - m, List.mem_toFinset.mpr hi', by omega⟩
      · right
        refine Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.mpr ⟨j - m, List.mem_toFinset.mpr hj', by omega⟩
    · set t := (i - 2 * m) / 3
      have ht : t < m := by omega
      have hmod_i : (i - 2 * m) % 3 = 0 ∨ (i - 2 * m) % 3 = 1 := by omega
      rcases hmod_i with h0 | h1
      · left
        refine Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, by omega⟩
      · left
        refine Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, by omega⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1_H2_R3
