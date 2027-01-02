import OMAStatements.S_oeis_a289329_c2
import Mathlib

/-!
Proof of the completing edition oeis-a289329-c2, by @pankajarm.

The move sequences satisfy the first-move recursion (`nim_eq`). The positivity argument is that of
the former edition oeis-a289329 (adapted from the merged proofs/oeis-a289329.lean, with credit),
with its coefficient tables written as the power series `F m = (g+1)^2 (g+3)^m`, where
`g = 1/(1-X)`. One has `2^x * [X^x] F m = 2^(m+2) * nim x (m+1)`, and for `x > 0` the number
`(m+1)! * [X^x] F m` is the value of a nonnegative combination `P m` of the rising products
`(x+1)...(x+i)`.
-/

namespace OMA.A289329

open OMA.S_oeis_a289329_c2 Finset Polynomial
open scoped Nat

def T : ℕ → ℕ → Finset (List (Bool × ℕ))
  | x, n => (if x = 0 ∧ n = 0 then {[]} else ∅) ∪
      (univ.biUnion fun i : Fin x => (T i n).image (List.cons (false, x - i))) ∪
      univ.biUnion fun j : Fin n => (T x j).image (List.cons (true, n - j))
termination_by x n => x + n

theorem mem_T : ∀ ms x n, ms ∈ T x n ↔ PlaysOut (x, n) ms
  | [], x, n => by rw [T]; split_ifs <;> simp [PlaysOut, *]
  | (b, k) :: ms, x, n => by
    have h : ∀ (y : ℕ) (f : ℕ → Prop),
        (∃ i : Fin y, f i ∧ y - i = k) ↔ (1 ≤ k ∧ k ≤ y) ∧ f (y - k) :=
      fun y f => ⟨fun ⟨i, h, e⟩ => ⟨by omega, by rwa [show y - k = i by omega]⟩,
        fun ⟨_, h⟩ => ⟨⟨y - k, by omega⟩, h, by simp; omega⟩⟩
    rw [T]
    cases b <;> split_ifs <;>
      simp [PlaysOut, IsMove, afterMove, mem_T ms, h _ (fun i => PlaysOut (i, n) ms),
        h _ (fun i => PlaysOut (x, i) ms)]

theorem nim_eq (x n : ℕ) : nim x n = (if x = 0 ∧ n = 0 then 1 else 0)
    + ∑ i ∈ range x, nim i n + ∑ j ∈ range n, nim x j := by
  have h : ∀ x n, nim x n = (T x n).card := fun x n => by
    rw [nim, ← Set.ncard_coe_finset]; congr; ext; simp [mem_T]
  simp only [h, ← Fin.sum_univ_eq_sum_range (fun i => (T i n).card),
    ← Fin.sum_univ_eq_sum_range (fun j => (T x j).card)]
  rw [T, card_union_of_disjoint, card_union_of_disjoint, card_biUnion, card_biUnion]
  · simp [card_image_of_injective _ List.cons_injective, apply_ite]
  all_goals simp [disjoint_left, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]
  all_goals grind

theorem nim_rec (x n : ℕ) : nim (x+1) (n+1) + 3 * nim x n
    = 2 * nim x (n+1) + 2 * nim (x+1) n + (if x = 0 ∧ n = 0 then 1 else 0) := by
  have h := nim_eq x n
  have h1 := nim_eq (x+1) (n+1)
  have h2 := nim_eq x (n+1)
  have h3 := nim_eq (x+1) n
  simp [sum_range_succ] at h1 h2 h3
  omega

theorem nim_succ_zero : ∀ x, nim (x+1) 0 = 2^x
  | 0 => by simp [nim_eq 1 0, nim_eq 0 0]
  | x+1 => by
    have h := nim_eq (x+1+1) 0
    have h' := nim_eq (x+1) 0
    simp [sum_range_succ _ (x+1)] at h h'
    rw [pow_succ, ← nim_succ_zero x]; omega

noncomputable def q (m : ℕ) : ℕ[X] := (X + C 1)^2 * (X + C 3)^m

noncomputable def F (m : ℕ) : PowerSeries ℤ := aeval (PowerSeries.mk 1) (q m)

theorem F_rec (m : ℕ) : F (m+1) + (3:ℕ) • (PowerSeries.X * F m)
    = PowerSeries.X * F (m+1) + (4:ℕ) • F m := by
  rw [show F (m+1) = F m * (PowerSeries.mk 1 + 3) by
    rw [F, F, show q (m+1) = q m * (X + C 3) by unfold q; ring, map_mul, map_add, aeval_X, aeval_C,
      map_ofNat]]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination F m * PowerSeries.mk_one_mul_one_sub_eq_one ℤ

theorem K_eq : ∀ m x, 2^x * PowerSeries.coeff x (F m) = 2^(m+2) * nim x (m+1)
  | 0, x => by
    have h : ∀ x, PowerSeries.coeff x (F 0) = x + 3 + if x = 0 then 1 else 0 := fun x => by
      rw [F, show aeval (PowerSeries.mk 1) (q 0)
          = (PowerSeries.mk 1 : PowerSeries ℤ)^(1+1) + PowerSeries.mk 1 + PowerSeries.mk 1 + 1 by
        simp [q]; ring, PowerSeries.mk_one_pow_eq_mk_choose_add]
      simp [PowerSeries.coeff_one]; ring
    induction x with
    | zero => simp [h, nim_eq 0 1, nim_eq 0 0]
    | succ x ih =>
      have hr := nim_rec x 0
      rw [nim_succ_zero] at hr
      cases x with
      | zero => simp [h, nim_eq 0 1, nim_eq 0 0] at hr ⊢; omega
      | succ y =>
        rw [nim_succ_zero] at hr
        have hz := congrArg (Nat.cast : ℕ → ℤ) hr
        simp [h, pow_succ] at hz ih ⊢
        linear_combination 2 * ih - 4 * hz
  | m+1, 0 => by
    have h1 := nim_eq 0 (m+2)
    have h2 := nim_eq 0 (m+1)
    simp [sum_range_succ _ (m+1)] at h1 h2
    have e : nim 0 (m+2) = 2 * nim 0 (m+1) := by omega
    have h0 := congrArg (PowerSeries.coeff 0) (F_rec m)
    have ih := K_eq m 0
    simp only [map_add, map_nsmul, PowerSeries.coeff_zero_X_mul, smul_zero, add_zero, zero_add] at h0
    rw [e, h0, nsmul_eq_mul]; push_cast; linear_combination 4 * ih
  | m+1, x+1 => by
    have hr := congrArg (Nat.cast : ℕ → ℤ) (nim_rec x (m+1))
    have h := congrArg (PowerSeries.coeff (x+1)) (F_rec m)
    simp only [map_add, map_nsmul, PowerSeries.coeff_succ_X_mul] at h
    simp at hr
    linear_combination (2:ℤ)^(x+1) * h + 2 * K_eq (m+1) x + 4 * K_eq m (x+1) - 6 * K_eq m x
      - (2:ℤ)^(m+3) * hr

noncomputable def P (m : ℕ) : ℕ[X] :=
  ∑ i ∈ range (m+2), C ((q m).coeff (i+1) * ((m+1)! / i !)) * ∏ j ∈ range i, (X + C (j+1))

end OMA.A289329

open OMA.A289329 OMA.S_oeis_a289329_c2 Finset Polynomial in
open scoped Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a289329_c2.main := by
  intro n
  cases n with
  | zero =>
    refine ⟨1, by simp, fun k hk => by simp [Nat.le_zero.1 hk], fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    simp [nim_succ_zero]; ring
  | succ m =>
    have hm : (q m).Monic := ((monic_X_add_C 1).pow 2).mul ((monic_X_add_C 3).pow m)
    have hd : (q m).natDegree = m+2 := by
      rw [q, ((monic_X_add_C 1).pow 2).natDegree_mul ((monic_X_add_C 3).pow m),
        (monic_X_add_C 1).natDegree_pow, (monic_X_add_C 3).natDegree_pow, natDegree_X_add_C,
        natDegree_X_add_C]
      omega
    have hpos : ∀ k ≤ m+1, 0 < (P m).coeff k := fun k hk => by
      rw [P, finsetSum_coeff]
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨m+1, by simp, ?_⟩
      rw [coeff_C_mul, ← hd, hm.coeff_natDegree, Nat.div_self (Nat.factorial_pos _), one_mul, one_mul,
        prod_X_add_C_coeff _ _ (by simpa)]
      exact sum_pos (fun _ _ => prod_pos fun _ _ => Nat.succ_pos _)
        (powersetCard_nonempty.2 (by simp))
    refine ⟨(P m).map (Nat.castRingHom ℤ), ?_, fun k hk => by simpa using hpos k hk, fun x hx => ?_⟩
    · rw [natDegree_map_eq_of_injective Nat.cast_injective]
      refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
        (hpos _ le_rfl).ne'
      rw [mem_range] at hi
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _,
        sum_congr rfl fun _ _ => natDegree_X_add_C _]
      simp; omega
    have hK : PowerSeries.coeff x (F m)
        = ∑ i ∈ range (m+2), ((q m).coeff (i+1) : ℤ) * (i+x).choose i := by
      rw [F, aeval_eq_sum_range' (show (q m).natDegree < m+3 by omega), map_sum, sum_range_succ']
      simp [PowerSeries.mk_one_pow_eq_mk_choose_add, hx.ne']
    have he : (P m).eval x = (m+1)! * ∑ i ∈ range (m+2), (q m).coeff (i+1) * (i+x).choose i := by
      rw [P, eval_finsetSum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have e : ∏ j ∈ range i, (x+(j+1)) = i ! * (i+x).choose i := by
        rw [add_comm i, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
        simp only [add_comm, add_left_comm]
      obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show i ≤ m+1 by omega)
      simp [hd, Nat.factorial_pos, eval_prod, e]; ring
    have h := congrArg (Int.cast : ℤ → ℚ) (K_eq m x)
    rw [eval_natCast_map, Nat.cast_id, he]
    simp [hK] at h ⊢
    linear_combination ((m+1)! : ℚ) * h
