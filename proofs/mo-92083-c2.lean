import OMAStatements.S_mo_92083_c2

namespace OMA.S_mo_92083_c2

lemma rank_eq (k n : ℕ) (h : n ≤ k) (i : Fin n) :
    digitSum k i.val (n-1-i.val) = ((indices n).symm i).val := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    match n with
    | 0 => exact Fin.elim0 i
    | 1 =>
      have hz : ∀ m, digitSum m 0 0 = 0 := by
        intro m
        induction m <;> simp_all only [digitSum, Nat.zero_mod, Nat.zero_mul, Nat.zero_div, zero_add]
      rw [show i.val = 0 by omega, hz]
      omega
    | n+2 =>
      rw [digitSum, indices]
      by_cases he : i.val % 2 = 0
      · let j : Fin ((n+2+1)/2) := ⟨i.val/2, by omega⟩
        have e := ih _ (by omega : (n+2+1)/2 ≤ k) j
        rw [show (n+2-1-i.val)/2 = (n+2+1)/2-1-j.val by dsimp [j]; omega]
        simp [interleave, he, j, finCongr] at e ⊢
        exact e
      · let j : Fin ((n+2)/2) := ⟨i.val/2, by omega⟩
        have e := ih _ (by omega : (n+2)/2 ≤ k) j
        rw [show (n+2-1-i.val)/2 = (n+2)/2-1-j.val by dsimp [j]; omega]
        simp [interleave, he, j, finCongr] at e ⊢
        simp only [e, show i.val % 2 = 1 by omega, one_mul]
        omega

open Function

lemma test {n : ℕ} (i : Fin n) (t : ℕ) :
    (move n)^[t] i.val = i.val ↔ minimalPeriod (indices n) i ∣ t := by
  have eq : ∀ j : Fin n, (move n)^[t] j.val = ((indices n).symm^[t] j).val := by
    induction t with
    | zero => intro j; rfl
    | succ t ih =>
      intro j
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact rank_eq n n le_rfl _
  rw [eq, Fin.val_inj, ← isPeriodicPt_iff_minimalPeriod_dvd]
  change _ ↔ (indices n)^[t] i = i
  constructor
  · intro h
    exact (congrArg ((indices n)^[t]) h).symm.trans ((indices n).symm.left_inv.iterate t i)
  · intro h
    exact (congrArg ((indices n).symm^[t]) h).symm.trans ((indices n).left_inv.iterate t i)

lemma positive {n : ℕ} (i : Fin n) : 0 < minimalPeriod (indices n) i := by
  apply minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf (indices n), orderOf_pos _, ?_⟩
  change (indices n)^[orderOf (indices n)] i = i
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

lemma local_eq {n : ℕ} (i : Fin n) :
    ((Finset.range n).gcd fun k => if (move n)^[k+1] i.val = i.val then k+1 else 0) =
      minimalPeriod (indices n) i := by
  let p := minimalPeriod (indices n) i
  have hp : 0 < p := positive i
  have hb : p ≤ n := by simpa using (minimalPeriod_le_card (f := indices n) (x := i))
  apply Nat.dvd_antisymm
  · let f := fun k : ℕ => if (move n)^[k+1] i.val = i.val then k+1 else 0
    have h := Finset.gcd_dvd (f := f) (Finset.mem_range.mpr (show p-1 < n by omega))
    have e : f (p-1) = p := by
      unfold f
      rw [Nat.sub_add_cancel hp, if_pos ((test i p).mpr (dvd_refl p))]
    rw [e] at h
    exact h
  · apply Finset.dvd_gcd
    intro k _
    split
    · exact (test i _).mp ‹_›
    · exact dvd_zero _

lemma word {n : ℕ} {α : Type} (s : Fin n → α) (t : ℕ) (i : Fin n) :
    reorder^[t] s i = s ((indices n)^[t] i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply (indices n)]
    exact ih _

end OMA.S_mo_92083_c2

open OMA.S_mo_92083_c2 Function

theorem OMA.solution : type_of% @OMA.S_mo_92083_c2.main := by
  intro n
  unfold answer
  constructor
  · apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    rw [local_eq (⟨i, Finset.mem_range.mp hi⟩ : Fin n)]
    exact (positive _).ne'
  intro t
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h i hi
    let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    rw [local_eq j, ← isPeriodicPt_iff_minimalPeriod_dvd]
    have e := congrFun (h (Fin n) id) j
    rw [word] at e
    exact e
  · intro h α s
    funext i
    have e := h i.val (Finset.mem_range.mpr i.isLt)
    rw [local_eq i, ← isPeriodicPt_iff_minimalPeriod_dvd] at e
    rw [word]
    exact congrArg s (show (indices n)^[t] i = i from e)
