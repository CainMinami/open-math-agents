import OMAReductions.R_oeis_a124129_R1

-- Reduction oeis-a124129.R1.H1.R1 of step oeis-a124129.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a124129_R1_H1_R1

-- Sift out every n with a prime factor at most its cube root.
-- The interval has h terms and exactly encodes (n - p)^2 < p.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 16384 ≤ p →
    let h := Nat.sqrt (p - 1)
    let sift := (Finset.Ioc p (p+h)).filter (fun n => n < n.minFac ^ 3)
    5 * h ≤ 3 * Nat.log2 p * sift.card

-- Independently count products of two primes a ≤ b with b < a^2.
-- The smaller factor a lies at or below sqrt(n).
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 16384 ≤ p →
    let h := Nat.sqrt (p - 1)
    let products := (Finset.Ioc p (p+h)).filter (fun n =>
      ∃ a ∈ Finset.Icc 2 n.sqrt, a.Prime ∧ a ∣ n ∧ (n / a).Prime ∧ n / a < a^2)
    3 * Nat.log2 p * products.card < 5 * h

-- A composite survivor has precisely two prime factors, counted with multiplicity.
theorem two_primes {n : ℕ} (hn : 2 ≤ n) (h : n < n.minFac ^ 3) (hc : ¬n.Prime) :
    ∃ a ∈ Finset.Icc 2 n.sqrt, a.Prime ∧ a ∣ n ∧ (n / a).Prime ∧ n / a < a^2 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd := Nat.minFac_dvd n
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hc
  have hlow := Nat.minFac_le_div (show 0 < n by omega) hc
  have hhigh : n / n.minFac < n.minFac ^ 2 := by
    by_contra! hge
    have t := Nat.mul_le_mul_left n.minFac hge
    rw [Nat.mul_div_cancel' hd, ← pow_succ'] at t
    exact (Nat.not_lt.mpr t) h
  refine ⟨n.minFac, Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr ?_⟩,
    hp, hd, ?_, hhigh⟩
  · simpa only [pow_two] using hs
  · by_contra hcomp
    have htwo := hp.two_le.trans hlow
    have hsmall := Nat.minFac_sq_le_self (show 0 < n / n.minFac by omega) hcomp
    have hdiv := dvd_trans (Nat.minFac_dvd (n / n.minFac)) (Nat.div_dvd_of_dvd hd)
    have hl := Nat.minFac_le_of_dvd (Nat.minFac_prime
      (show n / n.minFac ≠ 1 by omega)).two_le hdiv
    exact (Nat.not_lt.mpr ((Nat.pow_le_pow_left hl 2).trans hsmall)) hhigh

-- One short chain of primes covers every integer in the indicated interval.
theorem chain_cover (p x : ℕ) (xs : List ℕ) (hl : x ≤ p)
    (hc : (x :: xs).IsChain (fun a b => ((2 ≤ b ∧ b.minFac = b)) ∧ (b-a)^2 < a))
    (he : ∃ b ∈ x :: xs, p < b) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q-p)^2 < p := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨b,hb,hr⟩ := he
    simp only [List.mem_singleton] at hb
    omega
  | cons y ys ih =>
    obtain ⟨⟨hy,hd⟩,ht⟩ := List.isChain_cons_cons.mp hc
    by_cases h : p < y
    · exact ⟨y,Nat.prime_def_minFac.mpr hy,h,lt_of_le_of_lt (Nat.pow_le_pow_left
        (show y-p ≤ y-x by omega) 2) (lt_of_lt_of_le hd hl)⟩
    · refine ih y (by omega) ht ?_
      obtain ⟨b,hb,hr⟩ := he
      rcases List.mem_cons.mp hb with heq | hb
      · omega
      · exact ⟨b,hb,hr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem initial (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1)
    (he : p ∉ ([13, 113] : List ℕ)) (hlt : p < 16384) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q-p)^2 < p := by
  by_cases h0 : p < 117
  · have cert : ∀ k ∈ List.range 117, Nat.Prime k → k % 4 = 1 →
        k ∉ ([13, 113] : List ℕ) →
        ∃ q ∈ List.range 128, Nat.Prime q ∧ k < q ∧ (q-k)^2 < k := by decide +kernel
    obtain ⟨q,_,hq⟩ := cert p (List.mem_range.mpr h0) hp h4 he
    exact ⟨q,hq⟩
  · refine chain_cover p 117
      [127, 137, 139, 149, 157, 167, 179, 191, 199, 211, 223, 233,
       241, 251, 263, 277, 293, 307, 317, 331, 349, 367, 383, 401,
       421, 439, 457, 467, 487, 509, 523, 541, 563, 577, 601, 619,
       643, 661, 683, 709, 733, 757, 773, 797, 823, 839, 863, 887,
       911, 941, 971, 997, 1021, 1051, 1069, 1097, 1129, 1153, 1181, 1213,
       1237, 1259, 1291, 1321, 1327, 1361, 1381, 1409, 1439, 1471, 1499, 1531,
       1567, 1601, 1637, 1669, 1709, 1747, 1787, 1823, 1861, 1901, 1933, 1973,
       2017, 2053, 2089, 2131, 2161, 2207, 2251, 2297, 2341, 2389, 2437, 2477,
       2521, 2557, 2593, 2633, 2683, 2731, 2777, 2819, 2861, 2909, 2957, 3011,
       3061, 3109, 3163, 3217, 3271, 3323, 3373, 3413, 3469, 3527, 3583, 3637,
       3697, 3739, 3797, 3853, 3911, 3967, 4027, 4079, 4139, 4201, 4261, 4297,
       4357, 4423, 4483, 4549, 4603, 4663, 4729, 4793, 4861, 4919, 4987, 5051,
       5119, 5189, 5261, 5333, 5399, 5471, 5531, 5591, 5659, 5717, 5791, 5867,
       5939, 6011, 6079, 6151, 6229, 6301, 6379, 6451, 6529, 6607, 6679, 6737,
       6803, 6883, 6961, 7043, 7121, 7193, 7253, 7333, 7417, 7499, 7583, 7669,
       7753, 7841, 7927, 8011, 8093, 8179, 8269, 8353, 8443, 8527, 8609, 8699,
       8783, 8867, 8951, 9043, 9137, 9227, 9323, 9419, 9511, 9601, 9697, 9791,
       9887, 9973, 10069, 10169, 10267, 10357, 10457, 10559, 10657, 10753, 10853, 10957,
       11059, 11161, 11261, 11353, 11447, 11551, 11657, 11743, 11839, 11941, 12049, 12157,
       12263, 12373, 12479, 12589, 12697, 12809, 12919, 13009, 13121, 13229, 13339, 13451,
       13553, 13669, 13781, 13883, 13999, 14107, 14221, 14327, 14437, 14557, 14669, 14783,
       14897, 15017, 15139, 15259, 15377, 15497, 15619, 15739, 15859, 15973, 16097, 16223,
       16349, 16453]
      (by omega) (by decide +kernel) ⟨16453, by decide +kernel, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a124129_R1.H1 := by
  intro hlo hhi p hp h4 he
  by_cases ht : p < 16384
  · exact initial p hp h4 he ht
  have hbig : 16384 ≤ p := Nat.le_of_not_lt ht
  let h := Nat.sqrt (p-1)
  let I := Finset.Ioc p (p+h)
  let sift := I.filter (fun n => n < n.minFac ^ 3)
  let products := I.filter (fun n =>
    ∃ a ∈ Finset.Icc 2 n.sqrt, a.Prime ∧ a ∣ n ∧ (n / a).Prime ∧ n / a < a^2)
  have lower : 5*h ≤ 3*Nat.log2 p*sift.card := hlo p hp h4 hbig
  have upper : 3*Nat.log2 p*products.card < 5*h := hhi p hp h4 hbig
  by_contra hnone
  have sub : sift ⊆ products := by
    intro n hn
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpn,hnp⟩ := Finset.mem_Ioc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hi,two_primes (by omega) hs ?_⟩
    intro hpr
    have hsq := Nat.le_sqrt.mp (show n-p ≤ h by omega)
    rw [← pow_two] at hsq
    exact hnone ⟨n,hpr,hpn,by omega⟩
  exact (Nat.not_lt.mpr (lower.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))) upper

end OMA.R_oeis_a124129_R1_H1_R1
