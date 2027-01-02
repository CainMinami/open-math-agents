import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

lemma reflect_gcd (u v : ℕ) (hv : 200560490130 ∣ (2*u+1)+(2*v+1))
    (hg : Nat.gcd (2*v+1) 200560490130 = 1) : Nat.gcd (2*u+1) 200560490130 = 1 := by
  have h := Nat.dvd_trans (Nat.gcd_dvd_right (2*u+1) 200560490130) hv
  have hw := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp h
  have hd := Nat.dvd_gcd hw (Nat.gcd_dvd_right (2*u+1) 200560490130)
  rw [hg] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro t k ht hk hg
  by_cases hor : t%255255 < 127628 ∨ 254804 ≤ t%255255
  · exact ⟨t, ht, hor, hg, k, le_rfl, Or.inl rfl, le_rfl⟩
  let S := (Finset.range k).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, by simpa using hg⟩⟩
  let b := S.max' hS
  have hb : b < k ∧ Nat.gcd (2*(t+b)+1) 200560490130 = 1 := by
    have he := Finset.mem_filter.mp (Finset.max'_mem S hS)
    exact ⟨Finset.mem_range.mp he.1, he.2⟩
  let u := 100280245065-1-t-b
  have hu : u + (t+b) + 1 = 100280245065 := by
    have := Nat.mod_add_div t 255255
    omega
  have hr : u%255255 < 127628 := by omega
  refine ⟨u, by omega, Or.inl hr, reflect_gcd _ _ ⟨1, by omega⟩ hb.2,
    b+1, hb.1, Or.inr (by omega), ?_⟩
  change S.card ≤ _
  apply Finset.card_le_card_of_injOn (fun i => b-i)
  · intro i hi
    have him : i ≤ b := Finset.le_max' S i hi
    have hg' := (Finset.mem_filter.mp (show i ∈ S from hi)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show b-i < b+1 by omega),
      reflect_gcd (u+(b-i)) _ ⟨1, by omega⟩ hg'⟩
  · intro i hi j hj he
    have him : i ≤ b := Finset.le_max' S i hi
    have hjm : j ≤ b := Finset.le_max' S j hj
    dsimp at he
    omega

