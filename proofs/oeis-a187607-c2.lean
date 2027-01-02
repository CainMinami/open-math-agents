import OMAStatements.S_oeis_a187607_c2
import Mathlib

/-
Route. The map sending a tour to its two moves and its starting square is a bijection onto the
pairs of moves together with a starting square in the product of the two coordinate ranges
`starts`; so the number of tours is the sum of the placements, which is the former edition's `a`.
The lemmas a_poly', a_small, gf3, rhs_coeff, a_rec and the proof of the second conjunct are the
former edition's proof by Genbox (site PR 43316), copied with its definitions renamed to this
namespace.
-/

namespace OMA.P_oeis_a187607_c2

open OMA.S_oeis_a187607_c2

section tours

open Finset
open scoped Classical

theorem mem_starts (n : ℕ) (d e t : ℤ) : t ∈ starts n d e ↔
    (0 ≤ t ∧ t ≤ (n : ℤ) - 1) ∧ (0 ≤ t + d ∧ t + d ≤ (n : ℤ) - 1) ∧
      (0 ≤ t + d + e ∧ t + d + e ≤ (n : ℤ) - 1) := by
  simp only [starts, Finset.mem_Icc]
  constructor <;> intro h <;> omega

theorem moves_ok (u v : ℤ × ℤ) (hu : u ∈ moves) (hv : v ∈ moves) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 := by
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- A point of the board from an integer coordinate in range. -/
def pt (n : ℕ) (t : ℤ) (h : 0 ≤ t ∧ t ≤ (n : ℤ) - 1) : Fin n := ⟨t.toNat, by omega⟩

theorem pt_val (n : ℕ) (t : ℤ) (h : 0 ≤ t ∧ t ≤ (n : ℤ) - 1) : (((pt n t h : Fin n) : ℕ) : ℤ) = t := by
  simp only [pt]; omega

theorem inj3 {β : Type*} (f : Fin 3 → β) (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem disp_eq {n : ℕ} (p q : Fin n × Fin n) (u : ℤ × ℤ) :
    disp p q = u ↔ (((q.1 : ℕ) : ℤ) = ((p.1 : ℕ) : ℤ) + u.1 ∧ ((q.2 : ℕ) : ℤ) = ((p.2 : ℕ) : ℤ) + u.2) := by
  obtain ⟨u1, u2⟩ := u
  simp only [disp, Prod.mk.injEq]
  constructor <;> intro h <;> omega

theorem fiber_card (n : ℕ) (u v : ℤ × ℤ) (hu : u ∈ moves) (hv : v ∈ moves) :
    ((univ.filter (IsTour n)).filter
      (fun f => (disp (f 0) (f 1), disp (f 1) (f 2)) = (u, v))).card =
      (starts n u.1 v.1).card * (starts n u.2 v.2).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_bij (fun f _ => ((((f 0).1 : ℕ) : ℤ), (((f 0).2 : ℕ) : ℤ))) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hf
    obtain ⟨-, h1, h2⟩ := hf
    rw [disp_eq] at h1 h2
    have a1 := (f 0).1.isLt; have a2 := (f 0).2.isLt
    have b1 := (f 1).1.isLt; have b2 := (f 1).2.isLt
    have c1 := (f 2).1.isLt; have c2 := (f 2).2.isLt
    simp only [Finset.mem_product, mem_starts]
    omega
  · intro f hf g hg hfg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hf hg hfg
    obtain ⟨-, hf1, hf2⟩ := hf
    obtain ⟨-, hg1, hg2⟩ := hg
    rw [disp_eq] at hf1 hf2 hg1 hg2
    have e0 : f 0 = g 0 := by
      apply Prod.ext <;> apply Fin.ext <;> omega
    have e1 : f 1 = g 1 := by
      apply Prod.ext <;> apply Fin.ext <;> omega
    have e2 : f 2 = g 2 := by
      apply Prod.ext <;> apply Fin.ext <;> omega
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  · intro b hb
    obtain ⟨t1, t2⟩ := b
    simp only [Finset.mem_product, mem_starts] at hb
    obtain ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ := hb
    let f : Fin 3 → Fin n × Fin n :=
      ![(pt n t1 h10, pt n t2 h20), (pt n (t1 + u.1) h11, pt n (t2 + u.2) h21),
        (pt n (t1 + u.1 + v.1) h12, pt n (t2 + u.2 + v.2) h22)]
    have f0 : f 0 = (pt n t1 h10, pt n t2 h20) := rfl
    have f1 : f 1 = (pt n (t1 + u.1) h11, pt n (t2 + u.2) h21) := rfl
    have f2 : f 2 = (pt n (t1 + u.1 + v.1) h12, pt n (t2 + u.2 + v.2) h22) := rfl
    have d01 : disp (f 0) (f 1) = u := by
      rw [disp_eq, f0, f1]; simp [pt_val]
    have d12 : disp (f 1) (f 2) = v := by
      rw [disp_eq, f1, f2]; simp [pt_val]
    obtain ⟨hu0, hv0, huv0⟩ := moves_ok u v hu hv
    refine ⟨f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply inj3
        · intro h; apply hu0; rw [← d01, h]; simp [disp]
        · intro h
          apply huv0
          have h' : disp (f 0) (f 2) = (0, 0) := by rw [h]; simp [disp]
          rw [disp_eq] at h' d01 d12
          obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
          simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at h' d01 d12 ⊢
          omega
        · intro h; apply hv0; rw [← d12, h]; simp [disp]
      · intro i
        fin_cases i
        · simpa using d01 ▸ hu
        · simpa using d12 ▸ hv
      · rw [d01, d12]
    · rw [f0]; simp only [pt_val]

theorem tourCount_eq (n : ℕ) : tourCount n = a n := by
  classical
  have hT : tourCount n = (univ.filter (IsTour n)).card := by
    rw [tourCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hT, Finset.card_eq_sum_card_fiberwise (f := fun f : Fin 3 → Fin n × Fin n =>
      (disp (f 0) (f 1), disp (f 1) (f 2))) (t := moves.toFinset ×ˢ moves.toFinset)]
  · rw [Finset.sum_product]
    have hnd : moves.Nodup := by decide
    rw [a, ← List.sum_toFinset _ hnd]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← List.sum_toFinset _ hnd]
    apply Finset.sum_congr rfl
    intro v hv
    rw [List.mem_toFinset] at hu hv
    rw [fiber_card n u v hu hv, placements, if_neg]
    obtain ⟨h1, h2, h3⟩ := moves_ok u v hu hv
    tauto
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    obtain ⟨-, h⟩ := hf
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset]
    exact ⟨h 0, h 1⟩

end tours

-- The following lemmas are the former edition's proof (Genbox, site PR 43316).

lemma a_poly' (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 16 * (n : ℚ) ^ 2 - 80 * n + 100 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [a, moves, placements, starts, Int.card_Icc]
  have e1 : ((k : ℤ) + 4 + -2).toNat = k + 2 := by omega
  have e2 : ((k : ℤ) + 4 - 1 + -1).toNat = k + 2 := by omega
  have e3 : ((k : ℤ) + 4 - 1 - 2 + 1).toNat = k + 2 := by omega
  have e4 : ((k : ℤ) + 4 - 1 - 4 + 1).toNat = k := by omega
  simp only [e1, e2, e3, e4]
  push_cast
  ring
lemma a_small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 9 ∧ a 4 = 36 ∧ a 5 = 100 ∧ a 6 = 196 := by
  simp [a, moves, placements, starts, Int.card_Icc]
section
open PowerSeries
lemma gf3 (b : ℕ → ℚ) (n : ℕ) : coeff n (mk b * (1 - X) ^ 3) =
    b n - 3 * (if 1 ≤ n then b (n - 1) else 0) + 3 * (if 2 ≤ n then b (n - 2) else 0)
      - (if 3 ≤ n then b (n - 3) else 0) := by
  have : (1 - X : ℚ⟦X⟧) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [mul_sub, mul_add, map_sub, map_add, mul_one]
  rw [show mk b * (C 3 * X ^ 1) = C 3 * (mk b * X ^ 1) by ring, show mk b * (C 3 * X ^ 2) = C 3 * (mk b * X ^ 2) by ring]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
lemma rhs_coeff (n : ℕ) : coeff n ((X : ℚ⟦X⟧) ^ 3 * (9 + 9 * X + 19 * X ^ 2 - 5 * X ^ 3)) =
    (if n = 3 then 9 else 0) + (if n = 4 then 9 else 0) + (if n = 5 then 19 else 0) - (if n = 6 then 5 else 0) := by
  have : (X : ℚ⟦X⟧) ^ 3 * (9 + 9 * X + 19 * X ^ 2 - 5 * X ^ 3) =
      C 9 * X ^ 3 + C 9 * X ^ 4 + C 19 * X ^ 5 - C 5 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp
end
lemma a_rec (k : ℕ) : (a (k + 7) : ℚ) = 3 * (a (k + 6) : ℚ) - 3 * (a (k + 5) : ℚ) + (a (k + 4) : ℚ) := by
  have h0 := a_poly' (k + 7) (by omega)
  have h1 := a_poly' (k + 6) (by omega)
  have h2 := a_poly' (k + 5) (by omega)
  have h3 := a_poly' (k + 4) (by omega)
  push_cast at *
  linarith
end OMA.P_oeis_a187607_c2

open OMA.P_oeis_a187607_c2 OMA.S_oeis_a187607_c2

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a187607_c2.main := by
  refine ⟨tourCount_eq, ?_⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := a_small
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_poly' n (by omega)
  · intro X
    ext n
    rw [gf3, rhs_coeff]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> norm_num [s0, s1, s2, s3, s4, s5, s6]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp
      rw [a_rec k]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
    exact a_rec k
