import OMAReductions.R_OeisA253187_conjecture_2_R1_H2_R1_H1_R1
import Mathlib

open Finset

private theorem residue_table :
    ∀ k : Fin 8, 5 ≤ k.val → ∀ a b : Fin 20,
      (a.val ^ 2 + b.val ^ 2) % (4 * (k.val - 2)) =
        (2 * (k.val - 4) ^ 2) % (4 * (k.val - 2)) →
      (2 * (k.val - 2)) ∣ a.val + (k.val - 4) ∨
        (2 * (k.val - 2)) ∣ a.val + (2 * (k.val - 2) - (k.val - 4)) := by
  decide +kernel

private theorem lift_square (k : ℕ) (hk : 5 ≤ k) (hk' : k ≤ 7) (u v N : ℕ)
    (he : u^2 + v^2 = 8 * (k-2)*N + 2*(k-4)^2) :
    ∃ x : ℤ, (2*((k : ℤ)-2)*x - ((k : ℤ)-4))^2 = (u : ℤ)^2 := by
  let d := 2 * (k-2)
  let M := 4 * (k-2)
  have hb : 0 < M ∧ M ≤ 20 := by unfold M; omega
  have hd : d ∣ M := ⟨2,by unfold M d; omega⟩
  have hm : u^2 + v^2 ≡ 2*(k-4)^2 [MOD M] := by
    rw [he]
    have hx : M ∣ 8 * (k-2)*N := ⟨2*N, by unfold M; ring⟩
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr hx).add_right (2*(k-4)^2)
  have hred := (((Nat.mod_modEq u M).pow 2).add ((Nat.mod_modEq v M).pow 2)).trans hm
  have hu := Nat.mod_modEq u M
  have hv := Nat.mod_lt v hb.1
  have ht := residue_table ⟨k, by omega⟩ hk
    ⟨u % M,(Nat.mod_lt u hb.1).trans_le hb.2⟩ ⟨v % M,hv.trans_le hb.2⟩ hred
  have hc : (↑d : ℤ) = 2 * ((k : ℤ)-2) := by unfold d; omega
  have ha : (↑(k-4) : ℤ) = (k : ℤ)-4 := by omega
  rcases ht with h | h
  · obtain ⟨l,hl⟩ := ((hu.add_right (k-4)).dvd_iff hd).mp h
    have he' := congrArg (fun r : ℕ => (r : ℤ)) hl
    simp only [Nat.cast_add, Nat.cast_mul, hc, ha] at he'
    exact ⟨l,by rw [show 2*((k : ℤ)-2)*l - ((k : ℤ)-4) = u by linarith]⟩
  · obtain ⟨l,hl⟩ := ((hu.add_right (d-(k-4))).dvd_iff hd).mp h
    have he' := congrArg (fun r : ℕ => (r : ℤ)) hl
    have hlt : k-4 ≤ d := by unfold d; omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlt, hc, ha] at he'
    refine ⟨1-(l : ℤ), ?_⟩
    rw [show 2*((k : ℤ)-2)*(1-l) - ((k : ℤ)-4) = -(u : ℤ) by linarith, neg_sq]

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R1_H2_R1_H1_R1.H2 := by
  intro k hk hk' N T h
  unfold T at h
  obtain ⟨u,v,he⟩ := Nat.eq_sq_add_sq_iff.mpr h
  obtain ⟨x,hx⟩ := lift_square k hk hk' u v N he.symm
  obtain ⟨y,hy⟩ := lift_square k hk hk' v u N (by rw [add_comm,he])
  refine ⟨x,y,?_⟩
  rw [hx,hy]
  have hh := congrArg (fun r : ℕ => (r : ℤ)) he.symm
  push_cast [Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 4 ≤ k by omega)] at hh
  exact hh
