import OMAStatements.S_oeis_a321773
import Mathlib

section

open OMA.S_oeis_a321773
open PowerSeries

namespace P321773

open Finset

theorem dm_iff (x y z : ℕ) :
    ([x, y, z].dedup.map (fun v => [x, y, z].count v)).Nodup ↔ (x = y ∨ y = z ∨ x = z) := by
  by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> subst_vars <;>
    simp_all [List.dedup_cons_of_notMem, List.dedup_cons_of_mem, List.count_cons] <;>
    split_ifs <;> omega

theorem closed (n : ℕ) :
    a n = 3 * ((n - 1) / 2) - 2 * (if 0 < n ∧ n % 3 = 0 then 1 else 0) := by
  have hS : a n = ((Icc 1 ((n - 1) / 2)).biUnion fun x =>
      {(x, x, n - 2 * x), (x, n - 2 * x, x), (n - 2 * x, x, x)}).card := by
    unfold a
    congr 1
    ext ⟨x, y, z⟩
    simp only [mem_filter, mem_product, mem_range, mem_biUnion, mem_Icc, mem_insert,
      mem_singleton, Prod.mk.injEq, dm_iff]
    exact ⟨fun h => ⟨if x = y then x else z, by split_ifs <;> omega⟩, fun ⟨w, h⟩ => by omega⟩
  have key : ∀ m, (∑ x ∈ Icc 1 m, if 3 * x = n then 1 else 3) +
      (if 0 < n ∧ n % 3 = 0 ∧ n ≤ 3 * m then 2 else 0) = 3 * m := fun m => by
    induction m with
    | zero => simp; omega
    | succ k ih => rw [sum_Icc_succ_top (by omega)]; split_ifs at * <;> omega
  have h := key ((n - 1) / 2)
  rw [hS, card_biUnion, sum_congr rfl (g := fun x => if 3 * x = n then 1 else 3)]
  · split_ifs at h ⊢ <;> omega
  · intro x _
    split_ifs with h
    · simp [show n - 2 * x = x by omega]
    · rw [card_insert_of_notMem, card_pair] <;> simp [Prod.ext_iff] <;> omega
  · intro u _ v _ huv
    refine disjoint_left.2 fun t h h' => huv ?_
    simp [Prod.ext_iff] at h h'
    omega

end P321773

theorem OMA.solution : type_of% @OMA.S_oeis_a321773.main := by
  have hc := P321773.closed
  have hrec : ∀ n : ℕ, 7 < n → a n + a (n - 5) = a (n - 2) + a (n - 3) := by
    intro n hn
    rw [hc, hc, hc, hc]
    split_ifs <;> omega
  refine ⟨?_, hrec, ?_⟩
  · ring_nf
    ext (_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, Nat.add_assoc]
    all_goals try solve | norm_num [hc]
    have r := hrec (m + 8) (by omega)
    simp at r
    omega
  · intro n hn
    rw [hc]
    generalize hr : (n - 3) % 6 = r
    have h : r < 6 := by omega
    interval_cases r <;> simp [kk] <;> split_ifs <;> omega

end
