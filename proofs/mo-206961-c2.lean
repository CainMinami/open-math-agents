import OMAStatements.S_mo_206961_c2
import Mathlib

namespace W5_206961

open OMA.S_mo_206961_c2

variable {G : Type} [CommGroup G] [DecidableEq G]

lemma count_cons (g : G) (L : List G) (x : G) :
    (prods (g :: L)).count x =
      ∑ k ∈ Finset.range (orderOf g), (prods L).count ((g ^ k)⁻¹ * x) := by
  rw [prods, Multiset.count_bind, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro k _
  have hinj : Function.Injective (fun y : G => g ^ k * y) := fun a b h => mul_left_cancel h
  have := Multiset.count_map_eq_count' (fun y : G => g ^ k * y) (prods L) hinj ((g ^ k)⁻¹ * x)
  simp only [mul_inv_cancel_left] at this
  exact this

/-- The translations that preserve a counting function. -/
def stab (C : G → ℕ) : Subgroup G where
  carrier := {h | ∀ x, C (h * x) = C x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    simp only [Set.mem_ofPred_eq] at *
    rw [← ha (a⁻¹ * x), mul_inv_cancel_left]

lemma invariant [Finite G] (L : List G) :
    ∀ h ∈ Subgroup.closure {g | g ∈ L}, ∀ x, (prods L).count (h * x) = (prods L).count x := by
  induction L with
  | nil =>
    intro h hh x
    have : h = 1 := by
      simpa using hh
    subst this
    simp
  | cons g L ih =>
    intro h hh
    have hle : Subgroup.closure {a | a ∈ g :: L} ≤ stab (fun x => (prods (g :: L)).count x) := by
      rw [Subgroup.closure_le]
      intro a ha
      simp only [List.mem_cons, Set.mem_ofPred_eq] at ha
      rcases ha with rfl | ha
      · intro x
        simp only
        rw [count_cons, count_cons]
        obtain ⟨m, hm⟩ : ∃ m, orderOf a = m + 1 :=
          Nat.exists_eq_succ_of_ne_zero (orderOf_pos a).ne'
        rw [hm, Finset.sum_range_succ', Finset.sum_range_succ]
        have h0 : (a ^ 0)⁻¹ * (a * x) = (a ^ m)⁻¹ * x := by
          have : a ^ m * a = 1 := by rw [← pow_succ, ← hm, pow_orderOf_eq_one]
          rw [pow_zero, inv_one, one_mul, inv_eq_of_mul_eq_one_right this]
        rw [h0]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        rw [pow_succ, mul_inv_rev, mul_left_comm, mul_assoc, mul_inv_cancel_left]
      · intro x
        simp only
        rw [count_cons, count_cons]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_left_comm]
        exact ih a (Subgroup.subset_closure ha) _
    exact hle hh

end W5_206961

open W5_206961 OMA.S_mo_206961_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_206961_c2.main := by
  intro G _ _ _ l hl
  have hall : ∀ x y : G, (prods l).count x = (prods l).count y := by
    intro x y
    have hmem : x * y⁻¹ ∈ Subgroup.closure {g | g ∈ l} := Subgroup.subset_closure (hl _)
    have := invariant l _ hmem y
    rwa [inv_mul_cancel_right] at this
  have hcard : Multiset.card (prods l) = (l.map orderOf).prod := by
    clear hl hall
    induction l with
    | nil => simp [prods]
    | cons g L ih =>
      rw [prods, Multiset.card_bind, List.map_cons, List.prod_cons, ← ih]
      simp
  have hval : ∀ x : G, Fintype.card G * (prods l).count x = (l.map orderOf).prod := by
    intro x
    rw [← hcard, ← Multiset.sum_count_eq_card (s := Finset.univ) (fun a _ => Finset.mem_univ a)]
    rw [Finset.sum_congr rfl (fun y _ => hall y x), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine ⟨hval, fun p hp hdvd => ?_⟩
  have h1 : p ∣ (l.map orderOf).prod := (hval 1) ▸ dvd_mul_of_dvd_left hdvd _
  obtain ⟨n, hn, hpn⟩ := (Prime.dvd_prod_iff hp.prime).mp h1
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hn
  refine ⟨g ^ (orderOf g / p), ?_⟩
  rw [orderOf_pow_orderOf_div (orderOf_pos g).ne' hpn]
