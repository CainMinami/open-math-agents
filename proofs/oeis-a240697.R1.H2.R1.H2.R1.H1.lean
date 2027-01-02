import OMAReductions.R_oeis_a240697_R1_H2_R1_H2_R1

namespace OMA.FourPrime

def candidates : List ℕ :=
  [5,7,11,13,17,23,31,37,41,47,53,61,67,73,83,97,101,103,107,131,151,157,
   167,173,191,193,223,227,233,251,263,271,331,353,367,373,541,571]

lemma first : ∀ p ∈ candidates, Nat.Prime p ∧ Nat.Prime (p+6) := by decide +kernel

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


def witness (n p : ℕ) : Bool :=
  let q := 2*n-6-p
  p % 3 == n % 3 && q % 3 == n % 3 && p+6 ≤ q && valid q && valid (q+6)

def skip : List ℕ := [314,391,404,484,499]

lemma listed : ∀ i ∈ skip, i ∈ OMA.S_oeis_a240697.listed := by decide +kernel

set_option maxRecDepth 4096 in
lemma table : ((List.range 301).all fun i =>
    let n := 302+i
    n % 3 == 0 || skip.contains n || candidates.any (witness n)) = true := by decide +kernel

end OMA.FourPrime

open OMA.FourPrime in
theorem OMA.solution : OMA.R_oeis_a240697_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hu hn _ hr
  have h := List.all_eq_true.mp table (n-302) (List.mem_range.mpr (by omega))
  have hs : n ∉ skip := fun h => hn (listed _ h)
  simp only [show 302+(n-302) = n by omega, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, hr, hs, false_or] at h
  obtain ⟨p,hp,hw⟩ := List.any_eq_true.mp h
  simp only [witness, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h1,h2⟩,hle⟩,hq⟩,hq'⟩ := hw
  exact ⟨p, _, h1, h2, (first p hp).1, (first p hp).2, sound hq, sound hq', hle, by omega⟩
