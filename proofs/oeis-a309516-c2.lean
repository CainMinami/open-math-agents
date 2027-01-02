import OMAStatements.S_oeis_a309516_c2
import Mathlib

/-!
Proof for A309516 on the odd parts of the partitions of n into 4 parts.

Credit: completing edition by @pankajarm (former edition by @ivillar and @Genbox).

Plan. `L m N c` lists the partitions of `N` into `m` parts `≥ c`, each written in increasing
order. A partition with parts `≥ 1` either starts with `1` or is a partition with every part raised
by one, which gives `rel` for the generating series `F g m` of any weight `g`. Applied to the
weights `1` (number of partitions) and `w` (number of odd parts) it determines `F w 4`, which is
Barker's rational generating function (`hD`). Hurt's triple sum is a re-indexing of the quadruples,
and unfolding `L 4 n 1` gives the same triple sum.
-/

namespace P309516
open PowerSeries Finset OMA.S_oeis_a309516_c2

def L : ℕ → ℕ → ℕ → Multiset (List ℕ)
  | 0, N, _ => if N = 0 then {[]} else 0
  | m+1, N, c => (Icc c (N/(m+1))).1.bind fun x => (L m (N-x) x).map (x :: ·)

lemma len : ∀ m N c, ∀ l ∈ L m N c, l.length = m
  | 0, N, c => by unfold L; split_ifs <;> simp
  | m+1, N, c => by
    simp only [L, Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨x, -, l, h, rfl⟩
    simp [len m _ _ l h]

lemma shift : ∀ m N c, L m (N+m) (c+1) = (L m N c).map (List.map (·+1))
  | 0, N, c => by simp [L, apply_ite]
  | m+1, N, c => by
    rw [L, L, Multiset.map_bind, Nat.add_div_right _ m.succ_pos, ← map_add_right_Icc, map_val,
      Multiset.bind_map]
    refine Multiset.bind_congr fun x hx => ?_
    have : x ≤ N := (mem_Icc.1 hx).2.trans (Nat.div_le_self _ _)
    rw [addRightEmbedding_apply, show N+(m+1)-(x+1) = N-x+m by omega, shift, Multiset.map_map,
      Multiset.map_map]
    rfl

lemma van (m N : ℕ) (h : N < m) : L m N 1 = 0 := by
  cases m
  · omega
  rw [L, Nat.div_eq_of_lt h]; rfl

def F (g : List ℕ → ℤ) (m : ℕ) : ℤ⟦X⟧ := mk fun n => ((L m n 1).map g).sum

lemma rel (g : List ℕ → ℤ) (m : ℕ) : F g (m+1) =
    X^(m+1) * F (fun l => g (l.map (·+1))) (m+1) + X * F (fun l => g (1 :: l)) m := by
  ext n
  rw [map_add, coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have split : L (m+1) (k+m+1) 1 =
        (L m (k+m) 1).map (1 :: ·) + (L (m+1) k 1).map (List.map (·+1)) := by
      show L (m+1) (k+(m+1)) 1 = _
      have h1 : 1 ≤ (k+(m+1))/(m+1) := Nat.div_pos (Nat.le_add_left _ _) m.succ_pos
      rw [← shift, L, L, ← Ioc_insert_left h1, insert_val_of_notMem left_notMem_Ioc,
        Multiset.cons_bind]
      rfl
    rw [Nat.add_sub_cancel, ← add_assoc, coeff_succ_X_mul]
    simp only [F, coeff_mk, split, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    exact add_comm _ _
  · have h1 := van (m+1) n (by omega)
    rcases n with _ | k
    · simp [F, h1]
    · rw [coeff_succ_X_mul]; simp [F, h1, van m k (by omega)]

def w (l : List ℕ) : ℤ := ((l.map (·%2)).sum : ℕ)

lemma par (l : List ℕ) : ((l.map (·+1)).map (·%2)).sum + (l.map (·%2)).sum = l.length := by
  induction l <;> simp at * <;> omega

lemma relO (m : ℕ) : F w (m+1) = X^(m+1) * ((m+1) • F (fun _ => 1) (m+1) - F w (m+1)) +
    X * (F (fun _ => 1) m + F w m) := by
  have h1 : F (fun l => w (l.map (·+1))) (m+1) = (m+1) • F (fun _ => 1) (m+1) - F w (m+1) := by
    ext n
    have key : ∀ l ∈ L (m+1) n 1, w (l.map (·+1)) = m+1 - w l := fun l hl => by
      have := par l
      rw [len _ _ _ l hl] at this
      simp only [w]; omega
    rw [map_sub, map_nsmul]
    simp only [F, coeff_mk]
    rw [Multiset.map_congr rfl key, Multiset.sum_map_sub]
    simp [mul_comm]
  have h2 : F (fun l => w (1 :: l)) m = F (fun _ => 1) m + F w m := by
    ext; simp only [F, coeff_mk, map_add, ← Multiset.sum_map_add]; simp [w]
  rw [← h1, ← h2]; exact rel w m

lemma F0 (g : List ℕ → ℤ) : F g 0 = C (g []) := by
  ext n; rw [coeff_C]; cases n <;> simp [F, L]

lemma hD : (1 - 2*X^1 + X^2 - X^6 + 2*X^7 - 2*X^8 + 2*X^9 - X^10 + X^14 - 2*X^15 + X^16) * F w 4 =
    (4*X^4 - 5*X^5 + 4*X^6 - 2*X^7 + 4*X^8 - 3*X^9 + 2*X^10 : ℤ⟦X⟧) := by
  have P0 : F (fun _ => 1) 0 = 1 := by rw [F0, map_one]
  have O0 : F w 0 = 0 := by rw [F0]; simp [w]
  linear_combination (1-X)^3*(1-X^3) * (X^3*(relO 0 + X*O0) + (1+X) * (X^2*relO 1 +
      (1+X^2) * (X*relO 2 + (1+X^3)*relO 3))) +
    4*X^4*(1-X)^2*(1-X^6) * rel (fun _ => 1) 3 + X*(1-X^2)^2*(1-2*X+3*X^2) * rel (fun _ => 1) 2 +
    X^2*(1-X)*(2-2*X+4*X^2-X^3+X^4-3*X^5+3*X^6) * rel (fun _ => 1) 1 +
    X^3*(3-2*X+X^2+X^4+X^6) * rel (fun _ => 1) 0 +
    X^4*(4-5*X+4*X^2-2*X^3+4*X^4-3*X^5+2*X^6) * P0

lemma step (m N c : ℕ) (g : List ℕ → ℤ) : ((L (m+2) N c).map g).sum =
    ∑ x ∈ Icc c (N/(m+2)), ((L (m+1) (N-x) x).map fun l => g (x::l)).sum := by
  rw [L, Multiset.map_bind, Multiset.sum_bind]; simp only [Multiset.map_map]; rfl

lemma one (N c : ℕ) (g : List ℕ → ℤ) (h : c ≤ N) : ((L 1 N c).map g).sum = g [N] := by
  rw [L, Multiset.map_bind, Multiset.sum_bind, Nat.div_one]
  show ∑ x ∈ Icc c N, (((L 0 (N-x) x).map (x :: ·)).map g).sum = _
  rw [sum_eq_single_of_mem N (right_mem_Icc.2 h)]
  · simp [L]
  · intro x hx hn
    have : N - x ≠ 0 := by rw [mem_Icc] at hx; omega
    simp [L, this]

end P309516

open Finset PowerSeries P309516 OMA.S_oeis_a309516_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309516_c2.main := by
  refine (fun f => ⟨f, fun n hn => ?_⟩) fun n => ?_
  · unfold a
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun t _ => ⟨⟨t.1, t.2.1⟩, t.2.2.1⟩)
      (fun p _ => (p.1.1, p.1.2, p.2, n - p.2 - p.1.2 - p.1.1)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
    all_goals
      intro t h
      simp [parts4, oddParts, List.countP_cons, Prod.ext_iff] at h ⊢
      (try split_ifs) <;> omega
  · have e : F w 4 = mk fun n => (a n : ℤ) := by
      ext n
      simp only [F, coeff_mk, f, step, Nat.cast_sum]
      refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr (by congr 2; omega) fun i hi => ?_
      simp only [mem_Icc] at hk hj hi
      rw [one _ _ _ (by omega)]
      simp [w]; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m+16 := ⟨n-16, by omega⟩
    have h := congrArg (coeff (m+16)) hD
    rw [e] at h
    simp (disch := omega) only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
      ← map_ofNat (C (R := ℤ)), coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, if_pos,
      if_neg] at h ⊢
    linear_combination h
