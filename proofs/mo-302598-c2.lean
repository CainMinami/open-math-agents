import OMAStatements.S_mo_302598_c2
import Mathlib

namespace Pf302598
open OMA.S_mo_302598_c2 PowerSeries


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma elt_inj : Function.Injective elt := by
  have : ∀ p q, elt p = elt q → p = q := by decide +kernel
  exact fun p q => this p q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma group_facts : G.card = 32 ∧ 1 ∈ G ∧ (∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) ∧ XI ∈ G ∧ ZI ∈ G ∧ IX ∈ G ∧ IZ ∈ G := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G, Finset.card_image_of_injective _ elt_inj]; rfl
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel

/-- kind of an element: 0,1 central, 2 involution, 3 order four. -/
def kind (p : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) : Fin 4 :=
  if p.2 = (0,0,0,0) then (if p.1 = 0 then 0 else 1)
  else if (p.2.1.val * p.2.2.1.val + p.2.2.2.1.val * p.2.2.2.2.val) % 2 = 0 then 2 else 3

noncomputable def den (i : Fin 4) : PowerSeries ℚ :=
  ![(1 - X) ^ 4, (1 + X) ^ 4, (1 - X ^ 2) ^ 2, (1 + X ^ 2) ^ 2] i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma det4 {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : M.det =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
      + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
    - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
    + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
    - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
      + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma det_elt (p) : Matrix.det (1 - (X : PowerSeries ℚ) • (elt p).map (fun z : ℤ => (z : PowerSeries ℚ)))
    = den (kind p) := by
  obtain ⟨s, a, b, c, d⟩ := p
  rw [det4]
  fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (simp [elt, kind, den, XI, ZI, IX, IZ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]; try ring)

/-- coefficients of the inverses -/
def co (i : Fin 4) (n : ℕ) : ℚ :=
  ![((3 + n).choose 3 : ℚ), (-1) ^ n * ((3 + n).choose 3 : ℚ),
    if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) + 1 else 0,
    if n % 2 = 0 then (-1) ^ (n / 2) * (((n / 2 : ℕ) : ℚ) + 1) else 0] i

lemma choose3 (n : ℕ) : ((3 + n).choose 3 : ℚ) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  rw [Nat.cast_add_choose, show 3 + n = n + 1 + 1 + 1 by ring]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  simp [Nat.factorial_succ]
  field_simp
  ring

lemma mul4 (f : ℕ → ℚ) (a b c d : ℚ)
    (h0 : f 0 = 1) (h1 : f 1 + a * f 0 = 0) (h2 : f 2 + a * f 1 + b * f 0 = 0)
    (h3 : f 3 + a * f 2 + b * f 1 + c * f 0 = 0)
    (h : ∀ n, f (n + 4) + a * f (n + 3) + b * f (n + 2) + c * f (n + 1) + d * f n = 0) :
    (mk f) * (1 + PowerSeries.C a * X + PowerSeries.C b * X ^ 2 + PowerSeries.C c * X ^ 3
      + PowerSeries.C d * X ^ 4) = 1 := by
  have e : (mk f) * (1 + PowerSeries.C a * X + PowerSeries.C b * X ^ 2 + PowerSeries.C c * X ^ 3
      + PowerSeries.C d * X ^ 4) = mk f + PowerSeries.C a * (mk f * X ^ 1) + PowerSeries.C b * (mk f * X ^ 2)
      + PowerSeries.C c * (mk f * X ^ 3) + PowerSeries.C d * (mk f * X ^ 4) := by ring
  rw [e]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_one]
  rcases n with _ | _ | _ | _ | n
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma inv_den (i : Fin 4) : (den i)⁻¹ = mk (co i) := by
  have key : mk (co i) * den i = 1 := by
    fin_cases i
    · have := mul4 (co 0) (-4) 6 (-4) 1 (by simp [co]) (by simp only [co, choose3, Matrix.cons_val]; norm_num)
        (by simp only [co, choose3, Matrix.cons_val]; norm_num) (by simp only [co, choose3, Matrix.cons_val]; norm_num)
        (by intro n; simp only [co, choose3, Matrix.cons_val_zero]; push_cast; ring)
      rw [← this]; simp only [den, Matrix.cons_val, map_neg, map_zero, map_one, map_ofNat]; simp; ring_nf; try simp
    · have := mul4 (co 1) 4 6 4 1 (by simp [co]) (by simp only [co, choose3, Matrix.cons_val]; norm_num)
        (by simp only [co, choose3, Matrix.cons_val]; norm_num) (by simp only [co, choose3, Matrix.cons_val]; norm_num)
        (by intro n; simp only [co, choose3, Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring)
      rw [← this]; simp only [den, Matrix.cons_val, map_neg, map_zero, map_one, map_ofNat]; simp; ring_nf; try simp
    · have := mul4 (co 2) 0 (-2) 0 1 (by simp [co]) (by simp [co])
        (by simp [co]; norm_num) (by simp [co])
        (by
          intro n
          have a1 : (n + 4) % 2 = n % 2 := by omega
          have a2 : (n + 2) % 2 = n % 2 := by omega
          have a3 : (n + 4) / 2 = n / 2 + 2 := by omega
          have a4 : (n + 2) / 2 = n / 2 + 1 := by omega
          simp only [co, Matrix.cons_val, a1, a2, a3, a4]
          split_ifs <;> push_cast <;> ring)
      rw [← this]; simp only [den, Matrix.cons_val, map_neg, map_zero, map_one, map_ofNat]; simp; ring_nf; try simp
    · have := mul4 (co 3) 0 2 0 1 (by simp [co]) (by simp [co])
        (by simp [co]; norm_num) (by simp [co])
        (by
          intro n
          have a1 : (n + 4) % 2 = n % 2 := by omega
          have a2 : (n + 2) % 2 = n % 2 := by omega
          have a3 : (n + 4) / 2 = n / 2 + 2 := by omega
          have a4 : (n + 2) / 2 = n / 2 + 1 := by omega
          simp only [co, Matrix.cons_val, a1, a2, a3, a4]
          split_ifs <;> push_cast <;> ring)
      rw [← this]; simp only [den, Matrix.cons_val, map_neg, map_zero, map_one, map_ofNat]; simp; ring_nf; try simp
  have h0 : constantCoeff (den i) ≠ 0 := by
    intro h
    have := congrArg constantCoeff key
    simp [h] at this
  exact ((PowerSeries.eq_inv_iff_mul_eq_one h0).2 key).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma molien_eq : molien = (32 : ℚ)⁻¹ • ∑ i : Fin 4, (![1, 1, 18, 12] i : ℚ) • mk (co i) := by
  rw [molien, group_facts.1, G, Finset.sum_image (fun p _ q _ h => elt_inj h)]
  simp only [det_elt, inv_den]
  congr 1
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := kind)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => mk (co i)) (fun p hp => by rw [(Finset.mem_filter.1 hp).2])]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
  congr 1
  have : ∀ i : Fin 4, (Finset.univ.filter fun p => kind p = i).card = (![1, 1, 18, 12] i : ℕ) := by
    decide +kernel
  rw [this]
  fin_cases i <;> simp

lemma coeff_molien (k : ℕ) (hk : 0 < k) : coeff (2 * (k - 1)) molien =
      if Even k then (k : ℚ) * (k ^ 2 + 2) / 12 else (k : ℚ) * (k ^ 2 + 11) / 12 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have a1 : 2 * m % 2 = 0 := by omega
  have a2 : 2 * m / 2 = m := by omega
  rw [molien_eq]
  simp only [Nat.add_sub_cancel, Fin.sum_univ_succ, map_add, coeff_smul, coeff_mk, smul_eq_mul]
  simp only [co, choose3, a1, a2, pow_mul, Nat.even_add_one]
  rcases Nat.even_or_odd m with h | h
  · simp [h, h.neg_one_pow]; ring
  · simp [h, h.neg_one_pow]; ring

lemma tri {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {v k : ℕ}
    (h : Γ.IsSRGWith v k 1 2) : 6 * (Γ.cliqueFinset 3).card = v * k := by
  classical
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (V × V)).filter fun p => Γ.Adj p.1 p.2) (t := Γ.cliqueFinset 3)
    (fun p t => p.1 ∈ t ∧ p.2 ∈ t)
  have h1 : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => Γ.Adj p.1 p.2),
      (Finset.bipartiteAbove (fun (p : V × V) (t : Finset V) => p.1 ∈ t ∧ p.2 ∈ t) (Γ.cliqueFinset 3) p).card = 1 := by
    rintro ⟨a, b⟩ hp
    have hab : Γ.Adj a b := by simpa using hp
    have hc := h.of_adj a b hab
    rw [Fintype.card_eq_one_iff] at hc
    obtain ⟨⟨c, hc1⟩, hc2⟩ := hc
    rw [SimpleGraph.mem_commonNeighbors] at hc1
    rw [Finset.card_eq_one]
    refine ⟨{a, b, c}, ?_⟩
    ext t
    simp only [Finset.mem_bipartiteAbove, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hat, hbt⟩
      have hsub : ({a, b} : Finset V) ⊆ t := by
        intro x; simp; rintro (rfl | rfl) <;> assumption
      have hcard : (t \ {a, b}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, ht.card_eq, Finset.card_pair hab.ne]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.1 hcard
      have hdm : d ∈ t \ {a, b} := by rw [hd]; simp
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hdm
      have hda : Γ.Adj a d := ht.isClique hat hdm.1 (Ne.symm hdm.2.1)
      have hdb : Γ.Adj b d := ht.isClique hbt hdm.1 (Ne.symm hdm.2.2)
      have : d = c := congrArg Subtype.val (hc2 ⟨d, by rw [SimpleGraph.mem_commonNeighbors]; exact ⟨hda, hdb⟩⟩)
      subst this
      rw [← Finset.sdiff_union_of_subset hsub, hd]
      ext x; simp; tauto
    · rintro rfl
      refine ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hc1.1, hc1.2⟩, by simp, by simp⟩
  have h2 : ∀ t ∈ Γ.cliqueFinset 3,
      (Finset.bipartiteBelow (fun (p : V × V) (t : Finset V) => p.1 ∈ t ∧ p.2 ∈ t)
        ((Finset.univ : Finset (V × V)).filter fun p => Γ.Adj p.1 p.2) t).card = 6 := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    have : Finset.bipartiteBelow (fun (p : V × V) (t : Finset V) => p.1 ∈ t ∧ p.2 ∈ t)
        ((Finset.univ : Finset (V × V)).filter fun p => Γ.Adj p.1 p.2) t = t.offDiag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_bipartiteBelow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h1, h2, h.ne⟩
      · rintro ⟨h1, h2, h⟩; exact ⟨ht.isClique h1 h2 h, h1, h2⟩
    rw [this, Finset.offDiag_card, ht.card_eq]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at key
  have h3 : ((Finset.univ : Finset (V × V)).filter fun p => Γ.Adj p.1 p.2).card = v * k := by
    rw [← h.card, Finset.card_filter, Fintype.sum_prod_type]
    have : ∀ a : V, (∑ b : V, if Γ.Adj a b then 1 else 0) = k := by
      intro a
      rw [← Finset.card_filter, ← h.regular.degree_eq a, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext b; simp
    simp [this]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, h3] at key
  omega

lemma params {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {v k : ℕ}
    (hv : 0 < v) (hk : 0 < k) (h : Γ.IsSRGWith v k 1 2) : Even k ∧ 2 * v = k ^ 2 + 2 := by
  have hp := SimpleGraph.IsSRGWith.param_eq Γ h hv
  have hc := h.card
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a⟩ := hne
  have hlt : k < v := by rw [← h.card, ← h.regular.degree_eq a]; exact Γ.degree_lt_card_verts a
  have hk2 : 2 ≤ k := by
    have hd : 0 < Γ.degree a := by rw [h.regular.degree_eq a]; exact hk
    obtain ⟨b, hb⟩ := (Γ.degree_pos_iff_exists_adj a).1 hd
    have := hb.card_commonNeighbors_lt_degree
    rw [h.of_adj a b hb, h.regular.degree_eq a] at this
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have e1 : 2 + j - 1 - 1 = j := by omega
  have e2 : 2 + j + n + 1 - (2 + j) - 1 = n := by omega
  rw [e1, e2] at hp
  refine ⟨?_, by nlinarith⟩
  have : Even ((2 + j) * j) := ⟨n, by rw [hp]; ring⟩
  rcases Nat.even_mul.1 this with h | h
  · exact h
  · exact (by decide : Even 2).add h

end Pf302598

open Pf302598 in
theorem OMA.solution : type_of% @OMA.S_mo_302598_c2.main := by
  refine ⟨group_facts, coeff_molien, ?_⟩
  intro V _ _ Γ _ v k hv hk h
  obtain ⟨he, hp⟩ := params Γ hv hk h
  have ht := tri Γ h
  refine ⟨he, hp, ht, ?_⟩
  rw [coeff_molien k hk, if_pos he]
  have hp' : 2 * (v : ℚ) = k ^ 2 + 2 := by exact_mod_cast hp
  have ht' : 6 * ((Γ.cliqueFinset 3).card : ℚ) = v * k := by exact_mod_cast ht
  rw [← hp']; linarith
