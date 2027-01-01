import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R5
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic

/-
Proof of LovaszPlummerConjecture.sheehan_conjecture.R5.H1
Credit: @para1lel

Parallel-chord 2-switch theorem: given a 2-regular simple chord graph H on Fin n (n >= 5)
disjoint from the standard cycle i ~ i + 1 and containing parallel chords (i, j) and
(i + 1, j + 1), shifting by i and reversing the arc from 1 to d = j - i yields a
chord-using cyclic bijection f : Fin n ≃ Fin n.
-/

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R5.H1 := by
  intro n _ hn H _ _ hno ⟨i0, j0, hij, hij1⟩
  let d : Fin n := j0 - i0
  have hd_ne0 : d ≠ 0 := by
    intro h
    have : j0 = i0 := sub_eq_zero.mp h
    exact hij.ne this.symm
  have hd_ne1 : d ≠ 1 := by
    intro h
    have : j0 = i0 + 1 := eq_add_of_sub_eq' h
    exact hno i0 (this ▸ hij)
  have hd_ne_last : d.val ≠ n - 1 := by
    intro h
    have h1 : j0 + 1 = i0 := by
      have : j0 = i0 + d := (add_sub_cancel i0 j0).symm
      rw [this, add_assoc]
      have hd1 : d + 1 = 0 := by
        apply Fin.ext
        change (d.val + 1 % n) % n = 0
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), h, show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hd1, add_zero]
    exact hno j0 (h1 ▸ hij.symm)
  have hd_ge2 : 2 ≤ d.val := by
    by_contra hlt
    have h01 : d.val = 0 ∨ d.val = 1 := by omega
    rcases h01 with h0 | h1
    · exact hd_ne0 (Fin.ext h0)
    · exact hd_ne1 (Fin.ext (by simp [h1, Nat.mod_eq_of_lt (by omega : 1 < n)]))
  have hd_lt_last : d.val + 1 < n := by omega
  -- Define the arc-reversal bijection r : Fin n -> Fin n fixing 0 and reversing {1, ..., d}.
  let r : Fin n → Fin n := fun k =>
    if hk0 : k.val = 0 then ⟨0, by omega⟩
    else if hkd : k.val ≤ d.val then ⟨d.val + 1 - k.val, by omega⟩
    else k
  have hr_inv : ∀ k : Fin n, r (r k) = k := by
    intro k
    by_cases hk0 : k.val = 0
    · have hrk : r k = ⟨0, by omega⟩ := by simp only [r, hk0, ↓reduceDIte]
      rw [hrk]
      apply Fin.ext
      simp only [r, ↓reduceDIte]
      omega
    · by_cases hkd : k.val ≤ d.val
      · have hrk : r k = ⟨d.val + 1 - k.val, by omega⟩ := by
          simp only [r, hk0, ↓reduceDIte, hkd]
        rw [hrk]
        apply Fin.ext
        simp only [r, show d.val + 1 - k.val ≠ 0 by omega, ↓reduceDIte,
          show d.val + 1 - k.val ≤ d.val by omega]
        omega
      · have hrk : r k = k := by simp only [r, hk0, ↓reduceDIte, hkd]
        rw [hrk, hrk]
  let rEquiv : Fin n ≃ Fin n := ⟨r, r, hr_inv, hr_inv⟩
  let f : Fin n ≃ Fin n := rEquiv.trans (Equiv.addLeft i0)
  have hf_apply : ∀ k : Fin n, f k = i0 + r k := fun _ => rfl
  have hr0 : r ⟨0, by omega⟩ = 0 := by
    apply Fin.ext; simp [r]
  have hr1 : r ⟨1, by omega⟩ = d := by
    apply Fin.ext
    simp only [r, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, show (1 : ℕ) ≤ d.val by omega]
    omega
  have hrd : r d = ⟨1, by omega⟩ := by
    apply Fin.ext
    simp only [r, show d.val ≠ 0 by omega, ↓reduceDIte, le_refl]
    omega
  have hrd1 : r ⟨d.val + 1, hd_lt_last⟩ = ⟨d.val + 1, hd_lt_last⟩ := by
    apply Fin.ext
    simp only [r, show d.val + 1 ≠ 0 by omega, ↓reduceDIte, show ¬ d.val + 1 ≤ d.val by omega]
  have hi0_d : i0 + d = j0 := add_sub_cancel i0 j0
  have h1_fin : (⟨1, by omega⟩ : Fin n) = 1 := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hd1_fin : (⟨d.val + 1, hd_lt_last⟩ : Fin n) = d + 1 := by
    apply Fin.ext
    change d.val + 1 = (d.val + 1 % n) % n
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hd_lt_last]
  refine ⟨f, ?_, ⟨0, by omega⟩, ?_⟩
  · intro k
    by_cases hk0 : k.val = 0
    · right; right
      have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hk1_eq : k + 1 = ⟨1, by omega⟩ := by rw [hk_eq, ← h1_fin]; apply Fin.ext; simp
      rw [hf_apply, hf_apply, hk1_eq, hk_eq, hr0, hr1, add_zero, hi0_d]
      exact hij
    · by_cases hkd_lt : k.val < d.val
      · right; left
        have hk1_val : (k + 1).val = k.val + 1 := by
          change (k.val + 1 % n) % n = k.val + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
        rw [hf_apply, hf_apply, add_assoc]
        congr 1
        apply Fin.ext
        have hrk : (r k).val = d.val + 1 - k.val := by
          simp only [r, hk0, ↓reduceDIte, show k.val ≤ d.val by omega]
        have hrk1 : (r (k + 1)).val = d.val + 1 - (k.val + 1) := by
          simp only [r, hk1_val, show k.val + 1 ≠ 0 by omega, ↓reduceDIte,
            show k.val + 1 ≤ d.val by omega]
        change (r k).val = ((r (k + 1)).val + 1 % n) % n
        rw [hrk, hrk1, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hkd_eq : k.val = d.val
        · right; right
          have hk_eq : k = d := Fin.ext hkd_eq
          have hk1_eq : k + 1 = ⟨d.val + 1, hd_lt_last⟩ := by rw [hk_eq, ← hd1_fin]
          rw [hf_apply, hf_apply, hk1_eq, hk_eq, hrd, hrd1, h1_fin, hd1_fin, ← add_assoc, hi0_d]
          exact hij1
        · left
          have hk_gt : d.val < k.val := by omega
          have hrk : r k = k := by
            simp only [r, hk0, ↓reduceDIte, show ¬ k.val ≤ d.val by omega]
          rw [hf_apply, hf_apply, hrk, add_assoc]
          congr 1
          by_cases hk_last : k.val + 1 = n
          · have hk1_eq : k + 1 = ⟨0, by omega⟩ := by
              apply Fin.ext
              change (k.val + 1 % n) % n = 0
              rw [Nat.mod_eq_of_lt (by omega : 1 < n), hk_last, Nat.mod_self]
            rw [hk1_eq, hr0]
            exact Fin.ext rfl
          · have hk1_val : (k + 1).val = k.val + 1 := by
              change (k.val + 1 % n) % n = k.val + 1
              rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
            simp only [r, hk1_val, show k.val + 1 ≠ 0 by omega, ↓reduceDIte,
              show ¬ k.val + 1 ≤ d.val by omega]
  · have h01 : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
      rw [← h1_fin]; apply Fin.ext; simp
    rw [hf_apply, hf_apply, h01, hr0, hr1, add_zero, hi0_d]
    exact hij
