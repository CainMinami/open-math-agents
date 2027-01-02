import OMAReductions.R_oeis_a088259_R1_H1_R1
import Mathlib

/-! Recover the values by the strictly increasing map i ↦ (2i)²+1. -/
open Finset

theorem OMA.solution : OMA.R_oeis_a088259_R1_H1_R1.H2 := by
  intro m S P T
  let f := fun i : ℕ => (2*i)^2+1
  have hin : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    by_contra he
    rcases lt_or_gt_of_ne he with hlt|hlt <;> nlinarith
  refine ⟨T.image f, (card_image_of_injective _ hin).symm, ?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hS,hs⟩ := mem_filter.mp hi
  obtain ⟨hi1,hi2⟩ := mem_Ico.mp hS
  have hi0 : 0 < 2*i := by omega
  refine ⟨⟨2*i,by omega,rfl⟩,?_,?_⟩
  · have hx : 2*i < 2^(3*m) := by omega
    have hu := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
    have he : (2^(3*m):ℕ)^2 = (2^(2*m))^3 := by
      rw [← pow_mul, ← pow_mul, show 3*m*2 = 2*m*3 by ring]
    exact (Nat.succ_le_of_lt hu).trans he.le
  · let q := (f i).minFac
    have hp : q.Prime := Nat.minFac_prime (by
      have hsq : 0 < (2*i)^2 := by positivity
      dsimp [f]
      omega)
    have hd : q ∣ (2*i)^2 + 1 := Nat.minFac_dvd _
    have hodd : q ≠ 2 := by
      intro he
      rw [he] at hd
      have h2 : 2 ∣ (2*i)^2 := dvd_pow (dvd_mul_right _ _) (by decide)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h2).mpr hd)
    have : Fact q.Prime := ⟨hp⟩
    have hz : ((↑(2*i:ℕ)) : ZMod q)^2 = -1 := by
      have ht := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at ht
      exact eq_neg_of_add_eq_zero_left ht
    have hn : q%4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp
      ⟨(↑(2*i:ℕ) : ZMod q),by rw [← sq,hz]⟩
    have hq := hp.mod_two_eq_one_iff_ne_two.mpr hodd
    by_contra! h
    change q ≤ 2^(2*m) at h
    exact hs q (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,by omega⟩) hd
