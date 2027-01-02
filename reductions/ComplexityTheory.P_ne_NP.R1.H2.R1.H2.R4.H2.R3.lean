import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2
-- Credit: @Zauberio

/-!
# Karp Padding & `K_2`-Blowup Reduction: `Quarter-Clique ≤_p Half-Clique` (`R1.H2.R1.H2.R4.H2.R3`)

Reduces one-sided polynomial-time detection hardness of `Half-Clique`
(`OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4.H2`) to one-sided polynomial-time detection
hardness of `Quarter-Clique` (`m ≤ 4 * |s|`) via the exact `(G ⊠ K_2) + K_m` graph blowup on
`3 * m` vertices:

* Vertices `0, ..., 2*m - 1` form a `K_2`-blowup of `G` (each vertex `v < m` becomes an adjacent
  twin pair `{2*v, 2*v + 1}`, with all edges between twin pairs corresponding to edges of `G`).
* Vertices `2*m, ..., 3*m - 1` form a universal apex clique `K_m` adjacent to every vertex.
* Consequently `ω((G ⊠ K_2) + K_m) = 2 * ω(G) + m`, so for every `m ≥ 1` (even or odd):
  `3 * m ≤ 2 * ω((G ⊠ K_2) + K_m)  ↔  m ≤ 4 * ω(G)`.

## Hypotheses
* `H1` (open core): one-sided polynomial-time hardness of `Quarter-Clique` (`m ≤ 4 * |s|`).
* `H2` (provable TM2 compilation): polynomial-time compilation of any `Half-Clique` detector `D`
  into a detector `D'` evaluating `D` on `(G ⊠ K_2) + K_m` (and returning `false` on non-square
  or empty inputs).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3

open ComplexityTheory Finset

private lemma mul_sq_inj {a b : ℕ} (h : a * a = b * b) : a = b :=
  Nat.pow_left_injective (by decide : 2 ≠ 0) (by simpa [pow_two] using h)

private lemma nodup_flatMap_twin (s : List ℕ) (hs : s.Nodup) :
    (s.flatMap (fun v => [2 * v, 2 * v + 1])).Nodup := by
  induction s with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hs
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ih hs.2⟩
    · simp only [List.mem_cons, List.mem_flatMap, not_or]
      refine ⟨by omega, ?_⟩
      rintro ⟨b, hb, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · exact hs.1 ((by omega : a = b) ▸ hb)
      · omega
    · simp only [List.mem_flatMap]
      rintro ⟨b, hb, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · omega
      · exact hs.1 ((by omega : a = b) ▸ hb)

private lemma card_div2_bound (A : Finset ℕ) :
    A.card ≤ 2 * (A.image (· / 2)).card := by
  have hfib : A.card = ∑ v ∈ A.image (· / 2), (A.filter fun a => a / 2 = v).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := (· / 2))
      (fun a ha => Finset.mem_image_of_mem _ ha)]
    congr 1; ext v; rw [Finset.card_eq_sum_ones]
  rw [hfib]
  calc ∑ v ∈ A.image (· / 2), (A.filter fun a => a / 2 = v).card
      ≤ ∑ _v ∈ A.image (· / 2), 2 := by
        apply Finset.sum_le_sum
        intro v _
        have hsub : (A.filter fun a => a / 2 = v) ⊆ {2 * v, 2 * v + 1} := by
          intro a ha
          have hd : a / 2 = v := (mem_filter.mp ha).2
          simp only [mem_insert, mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = (A.image (· / 2)).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (A.image (· / 2)).card := mul_comm _ _

/-- One-sided polynomial-time hardness of `Quarter-Clique`: every sound polynomial-time
detector for `m`-vertex graphs containing a clique of size at least `m / 4` misses at least
one positive instance. -/
def H1 : Prop :=
  let qclique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → qclique x) → ∃ x, qclique x ∧ D x = false

/-- Polynomial-time `(G ⊠ K_2) + K_m` compiler from any `Half-Clique` detector `D` to a
`Quarter-Clique` detector `D'`. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    ∃ D' : List Bool → Bool, IsPolyTime D' ∧
    ∀ x : List Bool,
      (∀ m : ℕ, 0 < m → x.length = m * m →
        ∃ y : List Bool, y.length = (3 * m) * (3 * m) ∧
          (∀ i < 3 * m, ∀ j < 3 * m, i < j →
            (y[i * (3 * m) + j]? = some true ↔
              2 * m ≤ j ∨ i / 2 = j / 2 ∨ x[(i / 2) * m + (j / 2)]? = some true)) ∧
          D' x = D y) ∧
      ((¬ ∃ m : ℕ, 0 < m ∧ x.length = m * m) → D' x = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4.H2 := by
  intro hQC hComp D hD hDsound
  obtain ⟨D', hD', hDspec⟩ := hComp D hD
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  let qclique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  have hEquiv : ∀ (x y : List Bool) (m : ℕ), 0 < m → x.length = m * m →
      y.length = (3 * m) * (3 * m) →
      (∀ i < 3 * m, ∀ j < 3 * m, i < j →
        (y[i * (3 * m) + j]? = some true ↔
          2 * m ≤ j ∨ i / 2 = j / 2 ∨ x[(i / 2) * m + (j / 2)]? = some true)) →
      (qclique x ↔ clique y) := by
    intro x y m hm hxlen hylen hyspec
    constructor
    · rintro ⟨m', s, _, hxlen', hsnd, hssz, hslt, hsclq⟩
      have hmm : m' = m := mul_sq_inj (hxlen'.symm.trans hxlen)
      subst m'
      let s1 := s.flatMap (fun v => [2 * v, 2 * v + 1])
      let s2 := List.range' (2 * m) m
      let s' := s1 ++ s2
      have hs1_len : s1.length = 2 * s.length := by
        dsimp only [s1]
        induction s with
        | nil => simp
        | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      have hs2_len : s2.length = m := List.length_range'
      have hs1_nd : s1.Nodup := nodup_flatMap_twin s hsnd
      have hs2_nd : s2.Nodup := List.nodup_range'
      have hs1_lt : ∀ a ∈ s1, a < 2 * m := by
        intro a ha
        obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp ha
        have hvlt := hslt v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> omega
      have hs2_mem : ∀ a ∈ s2, 2 * m ≤ a ∧ a < 3 * m := by
        intro a ha
        rw [List.mem_range'] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        omega
      have hs'_nd : s'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hs1_nd, hs2_nd, ?_⟩
        intro a ha1 b hb2 hab
        have h1 := hs1_lt a ha1
        have h2 := (hs2_mem b hb2).1
        omega
      have hs'_lt : ∀ a ∈ s', a < 3 * m := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · have := hs1_lt a h1; omega
        · exact (hs2_mem a h2).2
      refine ⟨3 * m, s', by omega, hylen, hs'_nd, ?_, hs'_lt, ?_⟩
      · simp only [s', List.length_append, hs1_len, hs2_len]; omega
      · intro a ha b hb hab
        rw [hyspec a (hs'_lt a ha) b (hs'_lt b hb) hab]
        by_cases hb2m : 2 * m ≤ b
        · exact Or.inl hb2m
        · right
          by_cases hdiv : a / 2 = b / 2
          · exact Or.inl hdiv
          · right
            have ha1 : a ∈ s1 := by
              rcases List.mem_append.mp ha with h1 | h2
              · exact h1
              · exfalso; have := (hs2_mem a h2).1; omega
            have hb1 : b ∈ s1 := by
              rcases List.mem_append.mp hb with h1 | h2
              · exact h1
              · exfalso; have := (hs2_mem b h2).1; omega
            obtain ⟨u, hu, hua⟩ := List.mem_flatMap.mp ha1
            obtain ⟨v, hv, hvb⟩ := List.mem_flatMap.mp hb1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hua hvb
            have hau : a / 2 = u := by rcases hua with rfl | rfl <;> omega
            have hbv : b / 2 = v := by rcases hvb with rfl | rfl <;> omega
            rw [hau, hbv]
            exact hsclq u hu v hv (by omega)
    · rintro ⟨m', S', _, hylen', hSnd, hSsz, hSlt, hSclq⟩
      have hmm : m' = 3 * m := mul_sq_inj (hylen'.symm.trans hylen)
      subst m'
      let A := S'.toFinset.filter (fun v => v < 2 * m)
      let B := S'.toFinset.filter (fun v => ¬ v < 2 * m)
      have hAB : A.card + B.card = S'.length := by
        have hsum := Finset.card_filter_add_card_filter_not (s := S'.toFinset) (fun v => v < 2 * m)
        rw [List.toFinset_card_of_nodup hSnd] at hsum
        exact hsum
      have hB_le : B.card ≤ m := by
        have hsub : B ⊆ Finset.Ico (2 * m) (3 * m) := by
          intro v hv
          obtain ⟨hvS, hvge⟩ := mem_filter.mp hv
          have hvlt := hSlt v (List.mem_toFinset.mp hvS)
          exact Finset.mem_Ico.mpr ⟨by omega, hvlt⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hc
        omega
      let sFin := A.image (· / 2)
      let s := sFin.toList
      have hAsz : A.card ≤ 2 * s.length := by
        have h1 := card_div2_bound A
        have h2 : s.length = sFin.card := Finset.length_toList sFin
        dsimp only [sFin] at h2
        omega
      refine ⟨m, s, hm, hxlen, Finset.nodup_toList sFin, by omega, ?_, ?_⟩
      · intro u hu
        obtain ⟨a, ha, rfl⟩ := mem_image.mp (Finset.mem_toList.mp hu)
        have halt := (mem_filter.mp ha).2
        omega
      · intro u hu v hv huv
        obtain ⟨a, ha, hau⟩ := mem_image.mp (Finset.mem_toList.mp hu)
        obtain ⟨b, hb, hbv⟩ := mem_image.mp (Finset.mem_toList.mp hv)
        have haS : a ∈ S' := List.mem_toFinset.mp (mem_filter.mp ha).1
        have hbS : b ∈ S' := List.mem_toFinset.mp (mem_filter.mp hb).1
        have halt : a < 2 * m := (mem_filter.mp ha).2
        have hblt : b < 2 * m := (mem_filter.mp hb).2
        have hab : a < b := by omega
        have hedge := (hyspec a (by omega) b (by omega) hab).mp (hSclq a haS b hbS hab)
        rcases hedge with h1 | h2 | h3
        · omega
        · omega
        · rwa [hau, hbv] at h3
  have hD'sound : ∀ x, D' x = true → qclique x := by
    intro x hx
    by_cases hsq : ∃ m : ℕ, 0 < m ∧ x.length = m * m
    · obtain ⟨m, hm, hxlen⟩ := hsq
      obtain ⟨y, hylen, hyspec, hDeq⟩ := (hDspec x).1 m hm hxlen
      rw [hDeq] at hx
      exact (hEquiv x y m hm hxlen hylen hyspec).mpr (hDsound y hx)
    · have hfalse := (hDspec x).2 hsq
      rw [hfalse] at hx
      cases hx
  obtain ⟨x, hxQC, hxMiss⟩ := hQC D' hD' hD'sound
  have ⟨m, _, hm, hxlen, _⟩ := hxQC
  obtain ⟨y, hylen, hyspec, hDeq⟩ := (hDspec x).1 m hm hxlen
  refine ⟨y, (hEquiv x y m hm hxlen hylen hyspec).mp hxQC, ?_⟩
  rw [← hDeq]
  exact hxMiss

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3
