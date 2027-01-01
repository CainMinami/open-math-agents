import OMAReductions.R_oeis_a232270_R1_H2_R1_H2_R1

/-! Two witnesses per input in the interval 301..600. Compute the
totient by adjoining prime factors one at a time. -/
namespace TwoWays
open Finset ArithmeticFunction

def phi : List ℕ → ℕ
  | [] => 1
  | p :: ps => (if p ∣ ps.prod then p else p-1) * phi ps

theorem phi_eq (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    phi ps = ps.prod.totient := by
  induction ps with
  | nil => simp [phi]
  | cons p ps ih =>
    have hp := h p (by simp)
    rw [phi, List.prod_cons, ih (fun q hq => h q (by simp [hq]))]
    split
    · exact (Nat.totient_mul_of_prime_of_dvd hp ‹_›).symm
    · exact (Nat.totient_mul_of_prime_of_not_dvd hp ‹_›).symm

def data : List ℕ := [
  2312, 4098, 1025, 6416, 6409, 1025, 4097, 1025, 25681, 9220,
  2308, 1025, 513, 1025, 1025, 6404, 4097, 1025, 9220, 513,
  2306, 4098, 6416, 4105, 2049, 1025, 6401, 4105, 4616, 513,
  6404, 513, 4100, 9218, 1025, 36873, 1025, 1025, 1025, 2052,
  4098, 1026, 2305, 4105, 2308, 4617, 513, 12801, 513, 1025,
  6404, 4105, 2312, 513, 20740, 1025, 1026, 513, 6401, 513,
  1025, 6408, 9217, 2052, 1026, 4104, 2052, 1025, 4105, 513,
  2308, 2305, 4105, 1025, 6416, 1026, 4100, 1025, 2305, 1025,
  31040, 6416, 2305, 513, 4105, 513, 1025, 6416, 2305, 1025,
  2049, 1025, 4624, 4100, 513, 513, 6416, 2305, 2049, 4612,
  4105, 513, 4100, 4100, 9232, 2308, 2308, 4105, 2308, 513,
  6404, 2306, 12825, 1025, 6409, 2308, 513, 1025, 2305, 1025,
  513, 4097, 6401, 1025, 6416, 4098, 2052, 4617, 4105, 2305,
  2308, 2049, 4098, 4097, 4097, 2052, 1026, 4097, 4105, 1025,
  6409, 1026, 2049, 1025, 4105, 1025, 1025, 6404, 1025, 1025,
  9224, 1025, 2312, 1026, 2049, 4098, 2052, 1025, 6401, 2052,
  4100, 513, 2306, 4097, 2308, 513, 2305, 2049, 4624, 1025,
  36928, 1025, 4097, 1025, 6401, 2308, 2305, 1025, 1025, 513,
  9232, 513, 8193, 4617, 12804, 6402, 1025, 1025, 25089, 6418,
  9241, 2305, 2308, 513, 9232, 1025, 4097, 1025, 12809, 513,
  2312, 4105, 2305, 4097, 16420, 1025, 4100, 513, 4104, 1025,
  4105, 513, 2305, 25650, 1025, 1025, 2052, 1025, 12546, 6408,
  513, 1025, 2306, 1025, 16393, 513, 2049, 9234, 16434, 1026,
  1026, 513, 6416, 8200, 16402, 1026, 2052, 4104, 513, 513,
  4105, 2049, 2049, 4100, 1025, 1025, 2308, 1025, 2308, 6404,
  6409, 2312, 2308, 9218, 2305, 6418, 4097, 1025, 9217, 2052,
  1025, 9248, 4097, 513, 18440, 2305, 1025, 4612, 4097, 513,
  1026, 2049, 2049, 2308, 513, 4105, 513, 4097, 4105, 9220,
  4624, 4098, 4609, 4097, 1026, 20740, 4097, 2049, 16416, 4097,
  1025, 9232, 4100, 1025, 2049, 4617, 2308, 4097, 9241, 12801]

def valid (n x : ℕ) := 1 ≤ x ∧ x ≤ n/2 ∧
  Nat.Prime (sigma 1 x + phi (n-x).primeFactorsList)

section
local instance (priority := 2000) (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem cert : ∀ i : Fin 300,
    let z := data.getD i 0
    z%256 < z/256 ∧ valid (301+i.val) (z%256) ∧ valid (301+i.val) (z/256) := by
  unfold valid
  decide +kernel
end

theorem lower (n : ℕ) (hl : 300 < n) (hu : n ≤ 600) : 2 ≤ OMA.S_oeis_a232270.a n := by
  let i : Fin 300 := ⟨n-301, by omega⟩
  have h := cert i
  have e : 301+i.val = n := by dsimp [i]; omega
  dsimp only at h
  rw [e] at h
  let z := data.getD i 0
  let S := (Icc 1 (n/2)).filter fun x => (sigma 1 x + (n-x).totient).Prime
  have mem (x : ℕ) (hx : valid n x) : x ∈ S := by
    obtain ⟨a,b,c⟩ := hx
    rw [phi_eq _ (fun _ hp => Nat.prime_of_mem_primeFactorsList hp),
      Nat.prod_primeFactorsList (by omega)] at c
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,c⟩
  have sub : ({z%256,z/256} : Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem _ h.2.1,mem _ h.2.2⟩
  have ne : z%256 ≠ z/256 := h.1.ne
  change 2 ≤ S.card
  simpa only [card_pair ne] using card_le_card sub

end TwoWays

theorem OMA.solution : OMA.R_oeis_a232270_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h
  have := TwoWays.lower n hl hu
  omega


