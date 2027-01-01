import OMAStatements.S_mo_424029_c2
open Finset OMA.S_mo_424029_c2

namespace WeylEvaluation
variable {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing ι ℂ M N}
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

-- A simple reflection permutes the remaining positive roots and reverses
-- their pairings with its own coroot.
omit [P.IsRootSystem] in
private theorem simple {j : ι} (hj : j ∈ b.support) :
    P.coroot' j (rho b) = 1 := by
  classical
  have pos (i : ι) : i ∈ positives b ↔ b.IsPos i := by simp [positives]
  have hp := RootPairing.Base.isPos_of_mem_support (b := b) hj
  let s := (positives b).erase j
  have perm (i : ι) (hi : i ∈ s) : P.reflectionPerm j i ∈ s := by
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    refine mem_erase.mpr ⟨?_, (pos _).mpr (((pos i).mp hi).reflectionPerm hj hne)⟩
    intro he
    have he' : i = P.reflectionPerm j j := by
      simpa only [P.reflectionPerm_self] using congrArg (P.reflectionPerm j) he
    have hn := (pos i).mp hi
    rw [he'] at hn
    exact (RootPairing.Base.IsPos.neg_iff_not (b := b) j).mp hn hp
  have hz : (∑ i ∈ s, P.pairing i j) = -(∑ i ∈ s, P.pairing i j) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun i _ => P.reflectionPerm j i) perm
      (fun _ _ _ _ h => (P.reflectionPerm j).injective h)
      (fun i hi => ⟨_, perm i hi, P.reflectionPerm_self j i⟩) ?_
    intro i _
    rw [← P.pairing_reflectionPerm, P.pairing_reflectionPerm_self_right, neg_neg]
  have zero : (∑ i ∈ s, P.pairing i j) = 0 := by
    apply (mul_eq_zero.mp (show (2 : ℂ) * (∑ i ∈ s, P.pairing i j) = 0 by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hz)).resolve_left
    norm_num
  rw [rho, map_smul, map_sum]
  change (2 : ℂ)⁻¹ • (∑ i ∈ positives b, P.pairing i j) = 1
  rw [← add_sum_erase _ _ ((pos j).mpr hp), zero, P.pairing_same, smul_eq_mul]
  norm_num

omit [P.IsRootSystem] in
private theorem heightPair (i : ι) :
    P.coroot' i (rho b) = (b.flip.height i : ℂ) := by
  obtain ⟨f, _, _, he⟩ := b.flip.exists_root_eq_sum_int i
  rw [RootPairing.Base.height_eq_sum (b := b.flip) he, Int.cast_sum]
  change P.toLinearMap (rho b) (P.flip.root i) = _
  rw [he, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_zsmul, zsmul_eq_mul]
  change (f j : ℂ) * P.coroot' j (rho b) = _
  rw [simple b hj, mul_one]

private theorem general (x : b.support) :
    let c := fun i => b.toCoweightBasis.repr (P.coroot i) x
    weyl b (omegaWeight b x) =
      ∏ i ∈ (positives b).filter (fun i => c i ≠ 0),
        (1 + c i / (b.flip.height i : ℂ)) := by
  intro c
  rw [weyl, ← prod_div_distrib, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  have hw : P.coroot' i (omegaWeight b x) = c i := by
    change P.toPerfPair (P.toPerfPair.symm (b.toCoweightBasis.coord x)) (P.coroot i) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hn : (b.flip.height i : ℂ) ≠ 0 := by exact_mod_cast b.flip.height_ne_zero i
  rw [map_add, hw, heightPair, add_div, div_self hn, add_comm]
  split
  · rfl
  · rename_i h
    simp [not_ne_iff.mp h]

-- Each coordinate receives one contribution for every larger index,
-- and loses one for every smaller index.
private theorem coord {t n : ℕ} (ht : t < n) :
    rhoA n t = ((n : ℂ) - 1) / 2 - t := by
  unfold rhoA
  simp only [sum_sub_distrib, sum_ite_eq, mem_range, sum_const, card_range,
    nsmul_eq_mul, mul_ite, mul_one, mul_zero, if_pos ht]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [sum_range_add]
  have h : (∑ j ∈ range (t + 1), if t < j then (1 : ℂ) else 0) = 0 := by
    refine sum_eq_zero fun j hj => if_neg ?_
    exact Nat.not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [h]
  simp [show ∀ j : ℕ, t < t + 1 + j from fun j => by omega]
  ring

private theorem diff_ne {i j : ℕ} (h : i < j) : (j : ℂ) - i ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast h.ne')

private theorem telescope {k j : ℕ} (h : k ≤ j) :
    (∏ i ∈ range k, ((j : ℂ) + 1 - i) / (j - (i : ℂ))) =
      ((j : ℂ) + 1) / (j + 1 - (k : ℂ)) := by
  induction k with
  | zero => simp [show (j : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero j]
  | succ k ih =>
    rw [prod_range_succ, ih (by omega), Nat.cast_succ,
      show (j : ℂ) + 1 - (k + 1) = j - (k : ℂ) by ring]
    have hn : (j : ℂ) + 1 - k ≠ 0 := by
      simpa using diff_ne (show k < j + 1 by omega)
    rw [div_mul_div_cancel₀ hn]

private noncomputable def row (k j : ℕ) : ℂ :=
  ∏ i ∈ range j, (((if i < k then (1 : ℂ) else 0) -
    (if j < k then 1 else 0) + (j - (i : ℂ))) / (j - (i : ℂ)))

private theorem rows {k n : ℕ} (h : k ≤ n) :
    (∏ j ∈ range n, row k j) = (n.choose k : ℂ) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Nat.choose_self, Nat.cast_one]
    refine prod_eq_one fun j hj => ?_
    have hjk := mem_range.mp hj
    unfold row
    refine prod_eq_one fun i hi => ?_
    have hij := mem_range.mp hi
    simp [hjk, hij.trans hjk, diff_ne hij]
  | succ n hn ih =>
    have hr : row k n = ((n : ℂ) + 1) / (n + 1 - (k : ℂ)) := by
      unfold row
      rw [← telescope hn, ← prod_subset (range_mono hn)]
      · refine prod_congr rfl fun i hi => ?_
        rw [if_pos (mem_range.mp hi), if_neg (not_lt.mpr hn)]
        ring
      · intro i hi hik
        simp [show ¬i < k by simpa using hik, not_lt.mpr hn, diff_ne (mem_range.mp hi)]
    rw [prod_range_succ, ih, hr, ← mul_div_assoc]
    have hn' : (n : ℂ) + 1 - k ≠ 0 := by
      simpa using diff_ne (show k < n + 1 by omega)
    apply (div_eq_iff hn').mpr
    have hc := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_sub (show k ≤ n + 1 by omega), Nat.cast_add,
      Nat.cast_one] using hc

private theorem typeA {n k : ℕ} (hk : k < n) :
    numeratorA n (weightA n k + rhoA n) / numeratorA n (rhoA n) =
      (n.choose k : ℂ) := by
  rw [← rows hk.le, numeratorA, numeratorA, ← prod_div_distrib]
  refine prod_congr rfl fun j hj => ?_
  rw [← prod_div_distrib, row]
  refine prod_congr rfl fun i hi => ?_
  have hjn := mem_range.mp hj
  have hin := (mem_range.mp hi).trans hjn
  rw [Pi.add_apply, Pi.add_apply, coord hin, coord hjn, weightA, weightA]
  ring

end WeylEvaluation

theorem OMA.solution : type_of% @OMA.S_mo_424029_c2.main := by
  constructor
  · intro ι M N _ _ _ _ _ P _ _ _ b x
    exact WeylEvaluation.general b x
  · intro n k _ hk
    refine ⟨?_, WeylEvaluation.typeA hk⟩
    intro i _
    unfold weightA
    split_ifs <;> first | omega | ring
