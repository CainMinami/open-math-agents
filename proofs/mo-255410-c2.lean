import OMAStatements.S_mo_255410_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255410_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n k G _ _ φ hcard
    let f : (Fin n → Fin (k + 1)) → G := fun u => φ (fun i => ((u i : ℕ) : ℤ))
    have hc : Fintype.card G < Fintype.card (Fin n → Fin (k + 1)) := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    obtain ⟨u, v, huv, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
    refine ⟨fun i => ((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ), ?_, ?_, ?_⟩
    · intro h
      apply huv
      funext i
      have := congrFun h i
      simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
      exact Fin.ext this
    · intro i
      have hu : (u i : ℕ) ≤ k := Nat.lt_succ_iff.mp (u i).isLt
      have hv : (v i : ℕ) ≤ k := Nat.lt_succ_iff.mp (v i).isLt
      show |((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)| ≤ k
      rw [abs_le]
      constructor <;> omega
    · have : (fun i => ((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)) =
          (fun i => ((u i : ℕ) : ℤ)) - (fun i => ((v i : ℕ) : ℤ)) := rfl
      rw [this, map_sub]
      exact sub_eq_zero.mpr hf
  · rintro k ⟨x, hx, hb, h0⟩
    apply hx
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨c, hc⟩ := h0
    have hb0 := hb 0
    rw [hc, abs_mul] at hb0
    have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
    rw [abs_of_pos hk] at hb0
    have hc0 : c = 0 := by
      by_contra hne
      have : 1 ≤ |c| := Int.one_le_abs hne
      push_cast at hb0
      nlinarith
    simp [hc, hc0]
