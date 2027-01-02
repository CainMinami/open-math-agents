import OMAReductions.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.Pairs2

def candidates : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,61,103]

lemma prime (p : ℕ) (h : p ∈ candidates) : p.Prime :=
  (show ∀ q ∈ candidates, Nat.Prime q by decide +kernel) p h

def valid (n : ℕ) : Bool :=
  103 < n && n < 55^2 && (List.range 53).all (fun i => n % (i+2) != 0)

lemma sound {n : ℕ} (h : valid n = true) : n.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hm := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hu : n.minFac < 55 := by nlinarith [h.1.2]
  have hx := List.all_eq_true.mp h.2 (n.minFac-2) (List.mem_range.mpr (by omega))
  simp [Nat.sub_add_cancel hm, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at hx

set_option maxRecDepth 4096 in
lemma table : ((List.range 355).all fun i =>
    candidates.any fun p => valid (4*(356+i)+2-p)) = true := by decide +kernel

end OMA.Pairs2

open OMA.Pairs2 in
theorem OMA.solution : OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hu _
  have h := List.all_eq_true.mp table (m-356) (List.mem_range.mpr (by omega))
  rw [show 356+(m-356) = m by omega] at h
  obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp h
  have hp' : p ≤ 103 := (show ∀ p ∈ candidates, p ≤ 103 by decide +kernel) p hp
  exact ⟨p, _, prime p hp, sound hq, by omega⟩
