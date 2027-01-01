import OMAReductions.R_oeis_a308376_R2_H1_R1_H2_R1_H2_R1

/-!
Idea: every prime p with 600 < p ≤ 1200 outside {2,5,7,11,43,79} has k, m with
1 ≤ k, m ≤ p - 1, k*m ≡ 1 mod p and k + m a perfect square (s^2 with s ≤ 27):
a kernel search over s, k (m = s^2 - k) finds a pair for each prime.  Primality in
the kernel is tested by trial division up to 35 (enough since p ≤ 1200).  The
hypothesis about a, b is not needed.
-/

namespace Aux

def isPrimeLt (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range 35).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

lemma isPrimeLt_of_prime (p : ℕ) (hp : p.Prime) (hbig : 35 ≤ p) : isPrimeLt p = true := by
  rw [isPrimeLt, Bool.and_eq_true]
  refine ⟨decide_eq_true hp.two_le, List.all_eq_true.mpr ?_⟩
  intro d hd
  have hdlt : d < 35 := List.mem_range.mp hd
  rcases Nat.lt_or_ge d 2 with hlt | hge
  · rw [Bool.or_eq_true]; left; exact decide_eq_true hlt
  · have hnd : ¬ (d ∣ p) := by
      intro hdv
      rcases hp.eq_one_or_self_of_dvd d hdv with h1 | h1
      · omega
      · omega
    have hmod : p % d ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    rw [Bool.or_eq_true]; right; exact decide_eq_true hmod

def hasKM (p : ℕ) : Bool :=
  (List.range 28).any (fun s =>
    (List.range (s * s)).any (fun k =>
      let m := s * s - k
      decide (1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧ (k * m) % p = 1)))

def okp (p : ℕ) : Bool :=
  if isPrimeLt p then
    if p ∈ ({2, 5, 7, 11, 43, 79} : Finset ℕ) then true else hasKM p
  else true

def chunk (a : ℕ) : Bool := (List.range 100).all (fun i => okp (a + i))

lemma c601 : chunk 601 = true := by decide +kernel
lemma c701 : chunk 701 = true := by decide +kernel
lemma c801 : chunk 801 = true := by decide +kernel
lemma c901 : chunk 901 = true := by decide +kernel
lemma c1001 : chunk 1001 = true := by decide +kernel
lemma c1101 : chunk 1101 = true := by decide +kernel

lemma chunk_spec (a i : ℕ) (h : chunk a = true) (hi : i < 100) : okp (a + i) = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

lemma okp_of_range (p : ℕ) (h1 : 600 < p) (h2 : p ≤ 1200) : okp p = true := by
  have hp601 : 601 ≤ p := by omega
  have hd := Nat.div_add_mod (p - 601) 100
  have hmod := Nat.mod_lt (p - 601) (by norm_num : 0 < 100)
  have hlt : (p - 601) / 100 < 6 := by omega
  interval_cases h : (p - 601) / 100
  · have hi : p - 601 < 100 := by omega
    have hc := chunk_spec 601 (p - 601) c601 hi
    rwa [show 601 + (p - 601) = p by omega] at hc
  · have hi : p - 701 < 100 := by omega
    have hc := chunk_spec 701 (p - 701) c701 hi
    rwa [show 701 + (p - 701) = p by omega] at hc
  · have hi : p - 801 < 100 := by omega
    have hc := chunk_spec 801 (p - 801) c801 hi
    rwa [show 801 + (p - 801) = p by omega] at hc
  · have hi : p - 901 < 100 := by omega
    have hc := chunk_spec 901 (p - 901) c901 hi
    rwa [show 901 + (p - 901) = p by omega] at hc
  · have hi : p - 1001 < 100 := by omega
    have hc := chunk_spec 1001 (p - 1001) c1001 hi
    rwa [show 1001 + (p - 1001) = p by omega] at hc
  · have hi : p - 1101 < 100 := by omega
    have hc := chunk_spec 1101 (p - 1101) c1101 hi
    rwa [show 1101 + (p - 1101) = p by omega] at hc

lemma okp_spec (p : ℕ) (hp : okp p = true) (hprime : p.Prime) (hbig : 600 < p)
    (hexcl : p ∉ ({2, 5, 7, 11, 43, 79} : Finset ℕ)) :
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧ k * m ≡ 1 [MOD p] ∧
      IsSquare (k + m) := by
  have hip : isPrimeLt p = true := isPrimeLt_of_prime p hprime (by omega)
  simp only [okp] at hp
  rw [if_pos hip] at hp
  rw [if_neg hexcl] at hp
  simp only [hasKM] at hp
  rw [List.any_eq_true] at hp
  obtain ⟨s, hs, hp'⟩ := hp
  rw [List.any_eq_true] at hp'
  obtain ⟨k, hk, hk'⟩ := hp'
  rw [decide_eq_true_eq] at hk'
  obtain ⟨hk1, hk2, hm1, hm2, hmod⟩ := hk'
  have hks : k < s * s := List.mem_range.mp hk
  refine ⟨k, s * s - k, hk1, hk2, hm1, hm2, ?_, ?_⟩
  · rw [Nat.ModEq]
    rw [hmod, Nat.mod_eq_of_lt (by have := hprime.two_le; omega)]
  · refine ⟨s, ?_⟩
    omega

end Aux

theorem OMA.solution :
    OMA.R_oeis_a308376_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hp600 hp1200 hprime hexcl hno
  exact Aux.okp_spec p (Aux.okp_of_range p hp600 hp1200) hprime hp600 hexcl
