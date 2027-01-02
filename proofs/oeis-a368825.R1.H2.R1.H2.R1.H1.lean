import OMAReductions.R_oeis_a368825_R1_H2_R1_H2_R1

-- Step oeis-a368825.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a368825.R1.H2.R1.H2.R1
-- Credit: @seionwon for the verified walk of the band 300 < m <= 600, which this file adapts to
-- 600 < m <= 1200 by enlarging the primorial, the value bound and the length of the walk.

namespace OMA_oeis_a368825_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a368825

/- ## 1. Properties of `pf` and witness extraction from `a (n + 1) = m` -/

private lemma pf_eq (k : ℕ) :
    pf k = ∏ p ∈ k.primeFactors, if k.factorization p = 1 then p else 1 := by
  unfold pf
  rw [Finset.prod_filter]

private lemma not_dvd_of_coprime {a b p : ℕ} (h : a.Coprime b) (hp : p.Prime) (ha : p ∣ a) :
    ¬ p ∣ b := fun hb => by
  have hd := Nat.dvd_gcd ha hb
  rw [h] at hd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd)

private lemma pf_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    pf (a * b) = pf a * pf b := by
  rw [pf_eq, pf_eq, pf_eq, Nat.Coprime.primeFactors_mul h,
    Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpa, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime h hpp hpa), add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpb, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime h.symm hpp hpb), zero_add]

private lemma pf_of_squarefree {k : ℕ} (hk : Squarefree k) : pf k = k := by
  rw [pf_eq]
  have h1 : ∀ p ∈ k.primeFactors, (if k.factorization p = 1 then p else 1) = p := by
    intro p hp
    obtain ⟨hpp, hpk, hk0⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpp.factorization_pos_of_dvd hk0 hpk
    have hle := hk.natFactorization_le_one p
    rw [if_pos (by omega)]
  rw [Finset.prod_congr rfl h1, Nat.prod_primeFactors_of_squarefree hk]

private lemma pf_of_powerful {k : ℕ} (hpow : ∀ p, p.Prime → p ∣ k → p * p ∣ k) : pf k = 1 := by
  rw [pf_eq]
  refine Finset.prod_eq_one fun p hp => ?_
  obtain ⟨hpp, hpk, hk0⟩ := Nat.mem_primeFactors.mp hp
  have h2 : p ^ 2 ∣ k := by rw [sq]; exact hpow p hpp hpk
  have hle : 2 ≤ k.factorization p := (hpp.pow_dvd_iff_le_factorization hk0).mp h2
  rw [if_neg (by omega)]

private lemma a_one : a 1 = 1 := a.eq_2

private lemma a_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = pf (a n + (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact a.eq_3 k

private lemma witness_of_a_succ {n m : ℕ} (hn : 1 ≤ n) (hm : a (n + 1) = m) :
    ∃ b : ℕ, a n + (n + 1) = m * b ∧ m.Coprime b ∧ ∀ p : ℕ, b.factorization p ≠ 1 := by
  set k := a n + (n + 1)
  have hk0 : k ≠ 0 := by omega
  have hm_eq : pf k = m := by rw [← a_succ hn, hm]
  set S := k.primeFactors.filter (fun p => k.factorization p = 1)
  have hmdvd : m ∣ k := by
    rw [← hm_eq, pf]
    have h1 : ∏ p ∈ S, p = ∏ p ∈ S, p ^ k.factorization p :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2, pow_one]
    rw [h1]
    have hsub : S ⊆ k.primeFactors := Finset.filter_subset _ _
    have hdvd := Finset.prod_dvd_prod_of_subset S k.primeFactors (fun p => p ^ k.factorization p) hsub
    have hprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hk0
    rwa [hprod] at hdvd
  set b := k / m
  have hkb : k = m * b := (Nat.mul_div_cancel' hmdvd).symm
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, zero_mul] at hkb; exact hk0 hkb
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hkb; exact hk0 hkb
  have hmf : ∀ p : ℕ, m.factorization p = if p ∈ S then 1 else 0 := by
    intro p
    rw [← hm_eq, pf]
    have hne : ∀ q ∈ S, q ≠ 0 := fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    by_cases hpS : p ∈ S
    · rw [if_pos hpS, Finset.sum_eq_single p]
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1).factorization_self
      · intro q hq hqp
        have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [hqp'.factorization, Finsupp.single_apply, if_neg hqp]
      · intro hp'; exact (hp' hpS).elim
    · rw [if_neg hpS]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hne' : q ≠ p := fun h => hpS (h ▸ hq)
      rw [hqp'.factorization, Finsupp.single_apply, if_neg hne']
  have hadd : ∀ p : ℕ, k.factorization p = m.factorization p + b.factorization p := fun p => by
    rw [hkb, Nat.factorization_mul hm0 hb0, Finsupp.add_apply]
  refine ⟨b, hkb, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpm hpb => ?_
    have hpos_m := hp.factorization_pos_of_dvd hm0 hpm
    have hpos_b := hp.factorization_pos_of_dvd hb0 hpb
    have hpS : p ∈ S := by
      by_contra hnot
      have := hmf p; rw [if_neg hnot] at this; omega
    have h1 := (Finset.mem_filter.mp hpS).2
    have h2 := hmf p; rw [if_pos hpS] at h2
    have h3 := hadd p
    omega
  · intro p
    have h3 := hadd p
    have h2 := hmf p
    by_cases hpS : p ∈ S
    · rw [if_pos hpS] at h2
      have h1 := (Finset.mem_filter.mp hpS).2
      omega
    · rw [if_neg hpS] at h2
      intro hb1
      have hk1 : k.factorization p = 1 := by omega
      have hp_supp : p ∈ k.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [Nat.support_factorization] at hp_supp
      exact hpS (Finset.mem_filter.mpr ⟨hp_supp, hk1⟩)

/- ## 2. Primorial `QAll` (product of all 292 primes `≤ 1907`) -/

private def hasDivUpto (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivUpto n f (d + 1)

private lemma hasDivUpto_false {n f d : ℕ} (h : hasDivUpto n f d = false)
    (hf : ∀ k, d ≤ k → k * k ≤ n → k < d + f) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction f generalizing d with
  | zero =>
    intro k hdk hsq
    have := hf k hdk hsq
    omega
  | succ f ih =>
    unfold hasDivUpto at h
    split at h
    · intro k hdk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · split at h
      · simp at h
      · rename_i hle hnd
        intro k hdk hsq
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          exact hnd (by simp [Nat.mod_eq_zero_of_dvd hdvd])
        · exact ih h (fun m hm hmsq => by have := hf m (by omega) hmsq; omega) k (by omega) hsq

private lemma prime_of_hasDivUpto_false {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 1907)
    (h : hasDivUpto n 45 2 = false) : n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hn2, fun m hm2 hmn hdvd => ?_⟩
  have hno := hasDivUpto_false h (fun k hk hsq => by nlinarith)
  by_cases hsq : m * m ≤ n
  · exact hno m hm2 hsq hdvd
  · have hm0 : 0 < m := by omega
    have hq : n / m * (n / m) ≤ n := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
      have hlt : n / m < m := by nlinarith
      nlinarith
    have hq2 : 2 ≤ n / m := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
      by_contra hlt
      have : n / m ≤ 1 := by omega
      have : m * (n / m) ≤ m * 1 := Nat.mul_le_mul_left m this
      omega
    exact hno (n / m) hq2 hq (Nat.div_dvd_of_dvd hdvd)

private lemma hasDivUpto_true_not_prime {n f d : ℕ} (hd : 2 ≤ d) (h : hasDivUpto n f d = true) :
    ¬ n.Prime := by
  induction f generalizing d with
  | zero => simp [hasDivUpto] at h
  | succ f ih =>
    unfold hasDivUpto at h
    split at h
    · simp at h
    · rename_i hle
      split at h
      · rename_i hmod
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        have hlt : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
      · exact ih (by omega) h

private def allPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907]

private def QAll : ℕ := 172660645581633800184267577593471794907817494806051837822625199167316669641257866193808339506153685004941852658061370593760284535414270242825478768689081871125926420649133968100530381350204366287338555335005915084063488609067574697586965348652686931810330656032136615136491836106097580839572952352105599427375902058624868067462434056191343714783066055063551422018874797087719537355939875758104263399541568578596941457097037934454751128422797131827353276433735418842279374397715941498951388291166007098662016796694606965233825982434137945078522257535491308114429575228764194647879885976459972660993961357065596338075640545129677173096157712180049992694828612028554331613202100368791512731618158171553953703177867939040001170738202804801252275330392094965685117640750340536250812619783505551791005951592693370

private lemma QAll_eq : QAll = allPrimes.prod := by decide +kernel

private lemma allPrimes_check :
    allPrimes.all (fun p => Nat.ble 2 p && Nat.ble p 1907 && !hasDivUpto p 45 2) = true := by
  decide +kernel

private lemma allPrimes_prime : ∀ p ∈ allPrimes, p.Prime := by
  intro p hp
  have hc := List.all_eq_true.mp allPrimes_check p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hc
  exact prime_of_hasDivUpto_false hc.1.1 hc.1.2 hc.2

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isSorted (b :: rest)

private lemma isSorted_pairwise : ∀ L : List ℕ, isSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := isSorted_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx)

private lemma allPrimes_sorted : allPrimes.Pairwise (· < ·) :=
  isSorted_pairwise allPrimes (by decide +kernel)

private lemma list_prod_prime_dvd {L : List ℕ} (hL : ∀ q ∈ L, q.Prime) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at hd
    exact (hp.not_dvd_one hd).elim
  | cons q rest ih =>
    simp only [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hpq | hpr
    · have hq := hL q (List.mem_cons_self ..)
      rcases hq.eq_one_or_self_of_dvd p hpq with h1 | rfl
      · exact (hp.ne_one h1).elim
      · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem q (ih (fun x hx => hL x (List.mem_cons_of_mem q hx)) hpr)

private lemma list_prod_squarefree {L : List ℕ} (hL : ∀ q ∈ L, q.Prime)
    (hpair : L.Pairwise (· < ·)) : Squarefree L.prod := by
  induction L with
  | nil => simp
  | cons q rest ih =>
    simp only [List.prod_cons]
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hq := hL q (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.Prime := fun x hx => hL x (List.mem_cons_of_mem q hx)
    have hnd : ¬ q ∣ rest.prod := fun hd => by
      have hmem := list_prod_prime_dvd hrest hq hd
      exact lt_irrefl q (hhead q hmem)
    exact Nat.squarefree_mul_iff.mpr ⟨hq.coprime_iff_not_dvd.mpr hnd, hq.squarefree, ih hrest htail⟩

private lemma QAll_sqfree : Squarefree QAll := by
  rw [QAll_eq]
  exact list_prod_squarefree allPrimes_prime allPrimes_sorted

private def cv0 : PLift ((List.range' 0 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv1 : PLift ((List.range' 200 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv2 : PLift ((List.range' 400 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv3 : PLift ((List.range' 600 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv4 : PLift ((List.range' 800 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv5 : PLift ((List.range' 1000 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv6 : PLift ((List.range' 1200 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv7 : PLift ((List.range' 1400 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv8 : PLift ((List.range' 1600 200).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩
private def cv9 : PLift ((List.range' 1800 108).all (fun n => Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true) :=
  ⟨by decide +kernel⟩

private lemma allPrimes_cov_check {n : ℕ} (hn : n ≤ 1907) :
    (Nat.ble n 1 || QAll % n == 0 || hasDivUpto n 45 2) = true := by
  by_cases c0 : n < 200
  · exact List.all_eq_true.mp cv0.down n (by rw [List.mem_range'_1]; omega)
  by_cases c1 : n < 400
  · exact List.all_eq_true.mp cv1.down n (by rw [List.mem_range'_1]; omega)
  by_cases c2 : n < 600
  · exact List.all_eq_true.mp cv2.down n (by rw [List.mem_range'_1]; omega)
  by_cases c3 : n < 800
  · exact List.all_eq_true.mp cv3.down n (by rw [List.mem_range'_1]; omega)
  by_cases c4 : n < 1000
  · exact List.all_eq_true.mp cv4.down n (by rw [List.mem_range'_1]; omega)
  by_cases c5 : n < 1200
  · exact List.all_eq_true.mp cv5.down n (by rw [List.mem_range'_1]; omega)
  by_cases c6 : n < 1400
  · exact List.all_eq_true.mp cv6.down n (by rw [List.mem_range'_1]; omega)
  by_cases c7 : n < 1600
  · exact List.all_eq_true.mp cv7.down n (by rw [List.mem_range'_1]; omega)
  by_cases c8 : n < 1800
  · exact List.all_eq_true.mp cv8.down n (by rw [List.mem_range'_1]; omega)
  by_cases c9 : n < 2000
  · exact List.all_eq_true.mp cv9.down n (by rw [List.mem_range'_1]; omega)
  omega

private lemma QAll_cov {p : ℕ} (hp : p.Prime) (hhi : p ≤ 1907) : p ∣ QAll := by
  have hc := allPrimes_cov_check hhi
  simp only [Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at hc
  rcases hc with (hle | hmem) | hdiv
  · have := hp.two_le; omega
  · exact Nat.dvd_of_mod_eq_zero hmem
  · exact (hasDivUpto_true_not_prime (by omega) hdiv hp).elim

/- ## 3. Native-GMP `Nat.gcd` powerfree oracle `pfRad` and its 40-line proof -/

private def stripRad : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | f + 1, m, h =>
    match Nat.beq (Nat.gcd m h) 1 with
    | true => m
    | false =>
      let d := Nat.gcd m h
      stripRad f (Nat.div m d) d

private lemma stripRad_spec :
    ∀ f m h, 0 < m → m < 2 ^ f → 0 < h →
      let r := stripRad f m h
      ∃ u : ℕ, 0 < r ∧ m = u * r ∧ (∀ p, p.Prime → p ∣ u → p ∣ h) ∧ r.Coprime h
  | 0, m, _, hm, hmb, _ => by
    simp only [pow_zero] at hmb
    omega
  | f + 1, m, h, hm, hmb, hh => by
    unfold stripRad
    dsimp only
    set d := Nat.gcd m h
    by_cases hd1 : d = 1
    · have hbt : Nat.beq d 1 = true := by simp [hd1]
      rw [hbt]
      exact ⟨1, hm, (one_mul m).symm, fun p hp hp1 => (hp.not_dvd_one hp1).elim, hd1⟩
    · have hbf : Nat.beq d 1 = false := by
        cases hb : Nat.beq d 1
        · rfl
        · exact (hd1 (Nat.eq_of_beq_eq_true hb)).elim
      rw [hbf]
      change ∃ u : ℕ, 0 < stripRad f (m / d) d ∧ m = u * stripRad f (m / d) d ∧
        (∀ p, p.Prime → p ∣ u → p ∣ h) ∧ (stripRad f (m / d) d).Coprime h
      have hdm : d ∣ m := Nat.gcd_dvd_left m h
      have hdh : d ∣ h := Nat.gcd_dvd_right m h
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hdm; exact hm.ne' (Nat.eq_zero_of_zero_dvd hdm))
      have hd2 : 2 ≤ d := by omega
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hm'0 : 0 < m / d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hm'b : m / d < 2 ^ f := by
        rw [pow_succ'] at hmb
        nlinarith
      obtain ⟨u, hr0, hmeq, hu_dvd, hr_cop⟩ := stripRad_spec f (m / d) d hm'0 hm'b hd0
      refine ⟨d * u, hr0, ?_, ?_, ?_⟩
      · rw [mul_assoc, ← hmeq, hmul]
      · intro p hp hpdu
        rcases hp.dvd_mul.mp hpdu with hpd | hpu
        · exact hpd.trans hdh
        · exact (hu_dvd p hp hpu).trans hdh
      · refine Nat.coprime_of_dvd fun p hp hpr hph => ?_
        have hpm : p ∣ m := hpr.trans ⟨d * u, by rw [mul_comm, mul_assoc, ← hmeq, hmul]⟩
        have hpd : p ∣ d := Nat.dvd_gcd hpm hph
        have h1 := Nat.dvd_gcd hpr hpd
        rw [hr_cop] at h1
        exact hp.not_dvd_one h1

private def pfRad (k : ℕ) : ℕ :=
  let g := Nat.gcd k QAll
  let h := Nat.gcd g (Nat.div k g)
  match Nat.beq h 1 with
  | true => k
  | false => stripRad 22 (Nat.div k (Nat.mul h h)) h

private lemma prime_dvd_div_of_sq_dvd {p g k : ℕ} (hp : p.Prime) (hgk : g ∣ k)
    (hpg : p ∣ g) (hnsq : ¬ p * p ∣ g) (hpsq : p * p ∣ k) : p ∣ k / g := by
  obtain ⟨g', rfl⟩ := hpg
  have hndg' : ¬ p ∣ g' := fun hd => hnsq (mul_dvd_mul_left p hd)
  have hmul : p * g' * (k / (p * g')) = k := Nat.mul_div_cancel' hgk
  rw [← hmul, mul_assoc] at hpsq
  have hd : p ∣ g' * (k / (p * g')) := (mul_dvd_mul_iff_left hp.ne_zero).mp hpsq
  exact (hp.dvd_mul.mp hd).resolve_left hndg'

private lemma pfRad_spec {k : ℕ} (hk : 0 < k) (hkb : k ≤ 3636648) : pf k = pfRad k := by
  unfold pfRad
  dsimp only
  set g := Nat.gcd k QAll
  set h := Nat.gcd g (k / g)
  change pf k = match Nat.beq h 1 with | true => k | false => stripRad 22 (k / (h * h)) h
  have hgk : g ∣ k := Nat.gcd_dvd_left k QAll
  have hgQ : g ∣ QAll := Nat.gcd_dvd_right k QAll
  have hg_sqfree : Squarefree g := QAll_sqfree.squarefree_of_dvd hgQ
  have hhg : h ∣ g := Nat.gcd_dvd_left g (k / g)
  have hhdiv : h ∣ k / g := Nat.gcd_dvd_right g (k / g)
  have hh_char : ∀ p : ℕ, p.Prime → (p ∣ h ↔ p * p ∣ k) := by
    intro p hp
    constructor
    · intro hph
      have hmul : g * (k / g) = k := Nat.mul_div_cancel' hgk
      rw [← hmul]
      exact mul_dvd_mul (hph.trans hhg) (hph.trans hhdiv)
    · intro hpsq
      have hpB : p ≤ 1907 := by
        have hle := Nat.le_of_dvd hk hpsq
        nlinarith
      have hpQ : p ∣ QAll := QAll_cov hp hpB
      have hpg : p ∣ g := Nat.dvd_gcd ((dvd_mul_right p p).trans hpsq) hpQ
      have hnsq : ¬ p * p ∣ g := fun h2 => hp.not_isUnit (hg_sqfree p h2)
      exact Nat.dvd_gcd hpg (prime_dvd_div_of_sq_dvd hp hgk hpg hnsq hpsq)
  by_cases hh1 : h = 1
  · have hbt : Nat.beq h 1 = true := by simp [hh1]
    rw [hbt]
    dsimp only
    apply pf_of_squarefree
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpsq
    have hph := (hh_char p hp).mpr hpsq
    rw [hh1] at hph
    exact hp.not_dvd_one hph
  · have hbf : Nat.beq h 1 = false := by
      cases hb : Nat.beq h 1
      · rfl
      · exact (hh1 (Nat.eq_of_beq_eq_true hb)).elim
    rw [hbf]
    dsimp only
    have hh2k : h * h ∣ k := by
      have hmul : g * (k / g) = k := Nat.mul_div_cancel' hgk
      rw [← hmul]
      exact mul_dvd_mul hhg hhdiv
    have hkmul : h * h * (k / (h * h)) = k := Nat.mul_div_cancel' hh2k
    have hh0 : 0 < h := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_mul] at hkmul; omega)
    have hm0 : 0 < k / (h * h) := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hkmul; omega)
    have hmb : k / (h * h) < 2 ^ 22 := by
      have hle : k / (h * h) ≤ k := Nat.div_le_self k (h * h)
      omega
    obtain ⟨u, hr0, hmeq, hu_dvd, hr_cop⟩ := stripRad_spec 22 (k / (h * h)) h hm0 hmb hh0
    set r := stripRad 22 (k / (h * h)) h
    set U := h * h * u
    have hkeq : k = U * r := by
      calc k = h * h * (k / (h * h)) := hkmul.symm
        _ = h * h * (u * r) := by rw [hmeq]
        _ = U * r := by ring
    have hU0 : U ≠ 0 := fun h0 => by rw [h0, zero_mul] at hkeq; omega
    have hU_dvd : ∀ p, p.Prime → p ∣ U → p ∣ h := by
      intro p hp hpU
      rcases hp.dvd_mul.mp hpU with hph2 | hpu
      · rcases hp.dvd_mul.mp hph2 with h1 | h2 <;> assumption
      · exact hu_dvd p hp hpu
    have hcop : U.Coprime r := by
      refine Nat.coprime_of_dvd fun p hp hpU hpr => ?_
      have hph := hU_dvd p hp hpU
      have h1 := Nat.dvd_gcd hpr hph
      rw [hr_cop] at h1
      exact hp.not_dvd_one h1
    have hU_pow : ∀ p, p.Prime → p ∣ U → p * p ∣ U := by
      intro p hp hpU
      have hph := hU_dvd p hp hpU
      exact (mul_dvd_mul hph hph).trans (dvd_mul_right (h * h) u)
    have hr_sqfree : Squarefree r := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpr2
      have hpk2 : p * p ∣ k := hpr2.trans ⟨U, by rw [hkeq, mul_comm]⟩
      have hph := (hh_char p hp).mpr hpk2
      have hpr := (dvd_mul_right p p).trans hpr2
      have h1 := Nat.dvd_gcd hpr hph
      rw [hr_cop] at h1
      exact hp.not_dvd_one h1
    rw [hkeq, pf_mul hU0 hr0.ne' hcop, pf_of_powerful hU_pow, pf_of_squarefree hr_sqfree, one_mul]

/- ## 4. Strict binary-split walk `scanD` and verified chunks (`n = 1..528311`) -/

private def scanD : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, n, v, L =>
    let k := Nat.add v (Nat.add n 1)
    match Nat.ble k 3636648 with
    | false => none
    | true =>
      let v' := pfRad k
      match Nat.beq v' 0 with
      | true => none
      | false =>
        match L with
        | [] => some (v', [])
        | (m, n0) :: rest =>
          match Nat.beq n0 n with
          | true =>
            match Nat.beq v' m with
            | true => some (v', rest)
            | false => some (v', (m, n0) :: rest)
          | false => some (v', (m, n0) :: rest)
  | d + 1, n, v, L =>
    match scanD d n v L with
    | none => none
    | some (v1, L1) =>
      match Nat.beq v1 0 with
      | true => none
      | false =>
        match L1 with
        | [] => scanD d (Nat.add n (Nat.pow 2 d)) v1 []
        | x :: xs => scanD d (Nat.add n (Nat.pow 2 d)) v1 (x :: xs)

private lemma scanD_spec (d : ℕ) :
    ∀ n v L v' L', scanD d n v L = some (v', L') → 1 ≤ n → a n = v →
      a (n + 2 ^ d) = v' ∧ ∀ p ∈ L, p ∈ L' ∨ (1 ≤ p.2 ∧ a (p.2 + 1) = p.1) := by
  induction d with
  | zero =>
    intro n v L v' L' h hn hv
    simp only [scanD] at h
    set k := Nat.add v (Nat.add n 1)
    cases hle : Nat.ble k 3636648
    · rw [hle] at h; simp at h
    · rw [hle] at h
      have hkb : k ≤ 3636648 := Nat.ble_eq.mp hle
      set w := pfRad k
      cases hw0 : Nat.beq w 0
      · rw [hw0] at h
        have haw : a (n + 1) = w := by
          rw [a_succ hn, hv]
          exact pfRad_spec (by omega) hkb
        cases L with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simpa using haw, fun p hp => by simp at hp⟩
        | cons hd rest =>
          rcases hd with ⟨m, n0⟩
          dsimp only at h
          cases h1 : Nat.beq n0 n
          · rw [h1] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by simpa using haw, fun p hp => Or.inl hp⟩
          · rw [h1] at h
            cases h2 : Nat.beq w m
            · rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by simpa using haw, fun p hp => Or.inl hp⟩
            · rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hn0 : n0 = n := Nat.eq_of_beq_eq_true h1
              have hwm : w = m := Nat.eq_of_beq_eq_true h2
              subst hn0; subst hwm
              refine ⟨by simpa using haw, fun p hp => ?_⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hmem
              · exact Or.inr ⟨hn, haw⟩
              · exact Or.inl hmem
      · rw [hw0] at h; simp at h
  | succ d ih =>
    intro n v L v' L' h hn hv
    simp only [scanD] at h
    cases h1 : scanD d n v L with
    | none => rw [h1] at h; simp at h
    | some p1 =>
      rw [h1] at h
      rcases p1 with ⟨v1, L1⟩
      dsimp only at h
      cases hv1 : Nat.beq v1 0
      · rw [hv1] at h
        have hstep : scanD d (Nat.add n (Nat.pow 2 d)) v1 L1 = some (v', L') := by
          cases L1 <;> exact h
        obtain ⟨ha1, hL1⟩ := ih n v L v1 L1 h1 hn hv
        obtain ⟨ha2, hL2⟩ := ih (n + 2 ^ d) v1 L1 v' L' hstep (Nat.le_add_right_of_le hn) ha1
        refine ⟨?_, ?_⟩
        · have hpow : n + 2 ^ d + 2 ^ d = n + 2 ^ (d + 1) := by ring
          rwa [← hpow]
        · intro p hp
          rcases hL1 p hp with hmem | hok
          · exact hL2 p hmem
          · exact Or.inr hok
      · rw [hv1] at h; simp at h

private lemma chunkD {d n v v' : ℕ} {L : List (ℕ × ℕ)}
    (h : scanD d n v L = some (v', [])) (hn : 1 ≤ n) (hv : a n = v) :
    a (n + 2 ^ d) = v' ∧ ∀ p ∈ L, 1 ≤ p.2 ∧ a (p.2 + 1) = p.1 := by
  obtain ⟨h1, h2⟩ := scanD_spec d n v L v' [] h hn hv
  exact ⟨h1, fun p hp => (h2 p hp).resolve_left (by simp)⟩

private def L0 : List (ℕ × ℕ) := [(697, 145), (622, 175), (799, 176), (977, 177), (703, 188), (893, 189), (626, 195), (823, 196), (1021, 197), (706, 200), (634, 203), (839, 204), (1045, 205), (730, 208), (658, 211), (871, 212), (1085, 213), (755, 236), (993, 237), (751, 244), (997, 245), (802, 267), (710, 272), (674, 275), (951, 276), (694, 292), (838, 295), (1135, 296), (733, 299), (1034, 300), (673, 313), (814, 320), (718, 323), (1043, 324), (667, 332), (1001, 333), (782, 338), (1122, 339), (790, 346), (1138, 347), (899, 351), (1022, 354), (613, 358), (973, 359), (742, 364), (970, 374), (611, 381), (994, 382), (705, 387), (1094, 388), (762, 390), (1154, 391), (866, 396), (878, 399), (910, 404), (926, 410), (645, 414), (1061, 415), (854, 426), (643, 430), (683, 435), (938, 440), (641, 443), (1086, 444), (830, 446), (1041, 449), (914, 456), (1165, 467), (734, 470), (607, 472), (1081, 473), (865, 475), (934, 478), (715, 482), (1199, 483), (907, 485), (911, 491), (1006, 500), (1019, 508), (767, 511), (1097, 517), (665, 531), (1198, 532), (1074, 536), (942, 538), (695, 543), (701, 545), (1126, 551), (709, 559), (1169, 573), (685, 575), (1189, 581), (1027, 583), (989, 585), (785, 587), (1082, 590), (655, 592), (1057, 595), (1162, 598), (827, 603), (773, 609), (1118, 614), (623, 616), (1055, 627), (1051, 629), (953, 635), (939, 639), (1037, 641), (749, 643), (902, 646), (815, 651), (991, 659), (670, 668), (677, 675), (806, 678), (883, 682), (689, 687), (843, 691), (879, 702), (849, 705), (629, 709), (1047, 711), (769, 713), (1087, 715), (779, 719), (771, 723), (913, 725), (933, 727), (1030, 730), (754, 746), (862, 758), (1155, 769), (986, 771), (1049, 779), (653, 781), (998, 794), (1133, 801), (805, 803), (958, 806), (831, 816), (617, 818), (1063, 833), (881, 839), (863, 848), (1099, 857), (1121, 870), (935, 873), (1115, 891), (1145, 893), (1151, 895), (699, 909), (1153, 921), (1147, 928), (979, 931), (1173, 933), (941, 937), (967, 947), (955, 953), (691, 962), (647, 966), (1129, 989), (1111, 1007), (1130, 1011), (943, 1024), (959, 1029), (901, 1036), (1123, 1040), (1181, 1047), (829, 1053), (919, 1093), (1182, 1119), (987, 1125), (887, 1137), (1149, 1147), (1177, 1153), (965, 1182), (649, 1188), (601, 1194), (985, 1274), (741, 1308), (669, 1328), (713, 1334), (679, 1348), (795, 1413), (721, 1436), (651, 1488), (763, 1516), (789, 1532), (809, 1540), (905, 1592), (1067, 1624), (635, 1693), (869, 1718), (923, 1737), (659, 1757), (947, 1782), (1003, 1840), (745, 1849), (631, 1892), (1073, 1896), (1131, 1916), (614, 2007), (1139, 2016), (739, 2032), (1059, 2082), (793, 2089), (853, 2100), (1009, 2129), (949, 2210), (877, 2241), (1163, 2324), (727, 2326), (615, 2352), (633, 2382), (609, 2406), (766, 2451), (1079, 2488), (971, 2554), (682, 2576), (1117, 2621), (929, 2642), (610, 2676), (737, 2701), (1105, 2746), (1033, 2753), (781, 2776), (969, 2784), (753, 2814), (787, 2821), (707, 2826), (917, 2918), (859, 2986), (797, 3010), (758, 3012), (803, 3080), (886, 3111), (813, 3121), (1103, 3202), (761, 3213), (770, 3216), (719, 3225), (811, 3242), (661, 3350), (885, 3522), (895, 3574), (743, 3586), (1023, 3592), (1141, 3644), (982, 3720), (946, 3772), (957, 3797), (821, 3813), (1159, 3814), (1031, 3872), (851, 3886), (807, 3912), (1191, 3976), (1039, 3988), (1070, 4023), (1193, 4478), (731, 4506), (903, 4613), (1171, 4664), (619, 4824), (791, 4938), (1007, 5357), (681, 5368), (857, 5616), (1186, 6090), (1185, 6189), (602, 6486), (835, 6557), (921, 6654), (1113, 6877), (1095, 7017), (794, 7063), (937, 7154), (897, 7168), (662, 7276), (698, 7342), (1042, 7494), (889, 7546), (1015, 7557), (757, 7571), (671, 7614), (1093, 7702), (618, 7722), (1066, 7736), (962, 7843), (983, 7861), (1065, 7872)]
private def L1 : List (ℕ × ℕ) := [(1195, 8193), (1137, 8242), (1187, 8524), (834, 8732), (1157, 9226), (1167, 9237), (1109, 9817), (898, 10031), (818, 10143), (1142, 10320), (1010, 11331), (1174, 11588), (606, 12390), (974, 12850), (817, 12916), (861, 13146), (1178, 13218), (687, 13617), (922, 13784), (646, 14135), (1102, 14207), (826, 14282), (663, 14697), (1069, 14994), (642, 15142), (1077, 15502)]
private def L2 : List (ℕ × ℕ) := [(1091, 16644), (1013, 16883), (842, 18200), (995, 20003), (870, 20510), (874, 21847), (1166, 22258), (1119, 22555), (1146, 22858), (1114, 23395), (978, 23574), (759, 24120), (1106, 24423), (1054, 24527)]
private def L3 : List (ℕ × ℕ) := [(1011, 25159), (627, 27864), (717, 28035), (915, 29154), (1090, 29394), (778, 29799)]
private def L4 : List (ℕ × ℕ) := [(1101, 35213), (890, 35660), (1018, 36410), (746, 36496)]
private def L5 : List (ℕ × ℕ) := [(678, 48195), (723, 48885)]
private def L6 : List (ℕ × ℕ) := [(822, 49710), (1046, 50055), (894, 54060)]
private def L7 : List (ℕ × ℕ) := [(714, 60426), (1158, 63947), (1005, 64250), (690, 65322)]
private def L8 : List (ℕ × ℕ) := [(1190, 67019)]
private def L9 : List (ℕ × ℕ) := [(1110, 74722), (930, 76752)]
private def L13 : List (ℕ × ℕ) := [(654, 108928), (777, 109671), (966, 110100), (1002, 113518)]
private def L15 : List (ℕ × ℕ) := [(858, 123072), (638, 128264)]
private def L22 : List (ℕ × ℕ) := [(1038, 187140)]
private def L24 : List (ℕ × ℕ) := [(1194, 202551)]
private def L26 : List (ℕ × ℕ) := [(786, 220242)]
private def L28 : List (ℕ × ℕ) := [(906, 235887)]
private def L72 : List (ℕ × ℕ) := [(798, 528310)]

private def s0 : PLift (scanD 13 1 1 L0 = some (2561, [])) := ⟨by decide +kernel⟩
private def s1 : PLift (scanD 13 8193 2561 L1 = some (17034, [])) := ⟨by decide +kernel⟩
private def s2 : PLift (scanD 13 16385 17034 L2 = some (3189, [])) := ⟨by decide +kernel⟩
private def s3 : PLift (scanD 13 24577 3189 L3 = some (71174, [])) := ⟨by decide +kernel⟩
private def s4 : PLift (scanD 13 32769 71174 L4 = some (2245, [])) := ⟨by decide +kernel⟩
private def s5 : PLift (scanD 13 40961 2245 L5 = some (135242, [])) := ⟨by decide +kernel⟩
private def s6 : PLift (scanD 13 49153 135242 L6 = some (299, [])) := ⟨by decide +kernel⟩
private def s7 : PLift (scanD 13 57345 299 L7 = some (367, [])) := ⟨by decide +kernel⟩
private def s8 : PLift (scanD 13 65537 367 L8 = some (175866, [])) := ⟨by decide +kernel⟩
private def s9 : PLift (scanD 13 73729 175866 L9 = some (230974, [])) := ⟨by decide +kernel⟩
private def s10 : PLift (scanD 13 81921 230974 [] = some (45349, [])) := ⟨by decide +kernel⟩
private def s11 : PLift (scanD 13 90113 45349 [] = some (273414, [])) := ⟨by decide +kernel⟩
private def s12 : PLift (scanD 13 98305 273414 [] = some (74731, [])) := ⟨by decide +kernel⟩
private def s13 : PLift (scanD 13 106497 74731 L13 = some (445303, [])) := ⟨by decide +kernel⟩
private def s14 : PLift (scanD 13 114689 445303 [] = some (568787, [])) := ⟨by decide +kernel⟩
private def s15 : PLift (scanD 13 122881 568787 L15 = some (53273, [])) := ⟨by decide +kernel⟩
private def s16 : PLift (scanD 13 131073 53273 [] = some (2567, [])) := ⟨by decide +kernel⟩
private def s17 : PLift (scanD 13 139265 2567 [] = some (475223, [])) := ⟨by decide +kernel⟩
private def s18 : PLift (scanD 13 147457 475223 [] = some (579442, [])) := ⟨by decide +kernel⟩
private def s19 : PLift (scanD 13 155649 579442 [] = some (13085, [])) := ⟨by decide +kernel⟩
private def s20 : PLift (scanD 13 163841 13085 [] = some (86621, [])) := ⟨by decide +kernel⟩
private def s21 : PLift (scanD 13 172033 86621 [] = some (843827, [])) := ⟨by decide +kernel⟩
private def s22 : PLift (scanD 13 180225 843827 L22 = some (24069, [])) := ⟨by decide +kernel⟩
private def s23 : PLift (scanD 13 188417 24069 [] = some (445922, [])) := ⟨by decide +kernel⟩
private def s24 : PLift (scanD 13 196609 445922 L24 = some (724315, [])) := ⟨by decide +kernel⟩
private def s25 : PLift (scanD 13 204801 724315 [] = some (3338, [])) := ⟨by decide +kernel⟩
private def s26 : PLift (scanD 13 212993 3338 L26 = some (1895, [])) := ⟨by decide +kernel⟩
private def s27 : PLift (scanD 13 221185 1895 [] = some (1074079, [])) := ⟨by decide +kernel⟩
private def s28 : PLift (scanD 13 229377 1074079 L28 = some (284590, [])) := ⟨by decide +kernel⟩
private def s29 : PLift (scanD 13 237569 284590 [] = some (534854, [])) := ⟨by decide +kernel⟩
private def s30 : PLift (scanD 13 245761 534854 [] = some (557, [])) := ⟨by decide +kernel⟩
private def s31 : PLift (scanD 13 253953 557 [] = some (1123487, [])) := ⟨by decide +kernel⟩
private def s32 : PLift (scanD 13 262145 1123487 [] = some (180843, [])) := ⟨by decide +kernel⟩
private def s33 : PLift (scanD 13 270337 180843 [] = some (629486, [])) := ⟨by decide +kernel⟩
private def s34 : PLift (scanD 13 278529 629486 [] = some (1577, [])) := ⟨by decide +kernel⟩
private def s35 : PLift (scanD 13 286721 1577 [] = some (1, [])) := ⟨by decide +kernel⟩
private def s36 : PLift (scanD 13 294913 1 [] = some (21641, [])) := ⟨by decide +kernel⟩
private def s37 : PLift (scanD 13 303105 21641 [] = some (318187, [])) := ⟨by decide +kernel⟩
private def s38 : PLift (scanD 13 311297 318187 [] = some (643415, [])) := ⟨by decide +kernel⟩
private def s39 : PLift (scanD 13 319489 643415 [] = some (41295, [])) := ⟨by decide +kernel⟩
private def s40 : PLift (scanD 13 327681 41295 [] = some (34121, [])) := ⟨by decide +kernel⟩
private def s41 : PLift (scanD 13 335873 34121 [] = some (1379363, [])) := ⟨by decide +kernel⟩
private def s42 : PLift (scanD 13 344065 1379363 [] = some (185771, [])) := ⟨by decide +kernel⟩
private def s43 : PLift (scanD 13 352257 185771 [] = some (1233443, [])) := ⟨by decide +kernel⟩
private def s44 : PLift (scanD 13 360449 1233443 [] = some (326195, [])) := ⟨by decide +kernel⟩
private def s45 : PLift (scanD 13 368641 326195 [] = some (83854, [])) := ⟨by decide +kernel⟩
private def s46 : PLift (scanD 13 376833 83854 [] = some (772066, [])) := ⟨by decide +kernel⟩
private def s47 : PLift (scanD 13 385025 772066 [] = some (1480403, [])) := ⟨by decide +kernel⟩
private def s48 : PLift (scanD 13 393217 1480403 [] = some (186809, [])) := ⟨by decide +kernel⟩
private def s49 : PLift (scanD 13 401409 186809 [] = some (109081, [])) := ⟨by decide +kernel⟩
private def s50 : PLift (scanD 13 409601 109081 [] = some (1639239, [])) := ⟨by decide +kernel⟩
private def s51 : PLift (scanD 13 417793 1639239 [] = some (217153, [])) := ⟨by decide +kernel⟩
private def s52 : PLift (scanD 13 425985 217153 [] = some (488478, [])) := ⟨by decide +kernel⟩
private def s53 : PLift (scanD 13 434177 488478 [] = some (12414, [])) := ⟨by decide +kernel⟩
private def s54 : PLift (scanD 13 442369 12414 [] = some (1176562, [])) := ⟨by decide +kernel⟩
private def s55 : PLift (scanD 13 450561 1176562 [] = some (2066827, [])) := ⟨by decide +kernel⟩
private def s56 : PLift (scanD 13 458753 2066827 [] = some (74711, [])) := ⟨by decide +kernel⟩
private def s57 : PLift (scanD 13 466945 74711 [] = some (494738, [])) := ⟨by decide +kernel⟩
private def s58 : PLift (scanD 13 475137 494738 [] = some (1997691, [])) := ⟨by decide +kernel⟩
private def s59 : PLift (scanD 13 483329 1997691 [] = some (261357, [])) := ⟨by decide +kernel⟩
private def s60 : PLift (scanD 13 491521 261357 [] = some (187727, [])) := ⟨by decide +kernel⟩
private def s61 : PLift (scanD 13 499713 187727 [] = some (341773, [])) := ⟨by decide +kernel⟩
private def s62 : PLift (scanD 13 507905 341773 [] = some (52201, [])) := ⟨by decide +kernel⟩
private def s63 : PLift (scanD 13 516097 52201 [] = some (593674, [])) := ⟨by decide +kernel⟩
private def s64 : PLift (scanD 11 524289 593674 [] = some (1062970, [])) := ⟨by decide +kernel⟩
private def s65 : PLift (scanD 10 526337 1062970 [] = some (2109439, [])) := ⟨by decide +kernel⟩
private def s66 : PLift (scanD 9 527361 2109439 [] = some (2112155, [])) := ⟨by decide +kernel⟩
private def s67 : PLift (scanD 8 527873 2112155 [] = some (587467, [])) := ⟨by decide +kernel⟩
private def s68 : PLift (scanD 7 528129 587467 [] = some (588679, [])) := ⟨by decide +kernel⟩
private def s69 : PLift (scanD 5 528257 588679 [] = some (529071, [])) := ⟨by decide +kernel⟩
private def s70 : PLift (scanD 4 528289 529071 [] = some (2396063, [])) := ⟨by decide +kernel⟩
private def s71 : PLift (scanD 2 528305 2396063 [] = some (42918, [])) := ⟨by decide +kernel⟩
private def s72 : PLift (scanD 1 528309 42918 L72 = some (798, [])) := ⟨by decide +kernel⟩

private def Lall : List (ℕ × ℕ) := L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7 ++ L8 ++ L9 ++ L13 ++ L15 ++ L22 ++ L24 ++ L26 ++ L28 ++ L72

private lemma all_ok : ∀ p ∈ Lall, 1 ≤ p.2 ∧ a (p.2 + 1) = p.1 := by
  obtain ⟨e0, h0⟩ := chunkD s0.down le_rfl a_one
  obtain ⟨e1, h1⟩ := chunkD s1.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e0)
  obtain ⟨e2, h2⟩ := chunkD s2.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e1)
  obtain ⟨e3, h3⟩ := chunkD s3.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e2)
  obtain ⟨e4, h4⟩ := chunkD s4.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e3)
  obtain ⟨e5, h5⟩ := chunkD s5.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e4)
  obtain ⟨e6, h6⟩ := chunkD s6.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e5)
  obtain ⟨e7, h7⟩ := chunkD s7.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e6)
  obtain ⟨e8, h8⟩ := chunkD s8.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e7)
  obtain ⟨e9, h9⟩ := chunkD s9.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e8)
  obtain ⟨e10, h10⟩ := chunkD s10.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e9)
  obtain ⟨e11, h11⟩ := chunkD s11.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e10)
  obtain ⟨e12, h12⟩ := chunkD s12.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e11)
  obtain ⟨e13, h13⟩ := chunkD s13.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e12)
  obtain ⟨e14, h14⟩ := chunkD s14.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e13)
  obtain ⟨e15, h15⟩ := chunkD s15.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e14)
  obtain ⟨e16, h16⟩ := chunkD s16.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e15)
  obtain ⟨e17, h17⟩ := chunkD s17.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e16)
  obtain ⟨e18, h18⟩ := chunkD s18.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e17)
  obtain ⟨e19, h19⟩ := chunkD s19.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e18)
  obtain ⟨e20, h20⟩ := chunkD s20.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e19)
  obtain ⟨e21, h21⟩ := chunkD s21.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e20)
  obtain ⟨e22, h22⟩ := chunkD s22.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e21)
  obtain ⟨e23, h23⟩ := chunkD s23.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e22)
  obtain ⟨e24, h24⟩ := chunkD s24.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e23)
  obtain ⟨e25, h25⟩ := chunkD s25.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e24)
  obtain ⟨e26, h26⟩ := chunkD s26.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e25)
  obtain ⟨e27, h27⟩ := chunkD s27.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e26)
  obtain ⟨e28, h28⟩ := chunkD s28.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e27)
  obtain ⟨e29, h29⟩ := chunkD s29.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e28)
  obtain ⟨e30, h30⟩ := chunkD s30.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e29)
  obtain ⟨e31, h31⟩ := chunkD s31.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e30)
  obtain ⟨e32, h32⟩ := chunkD s32.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e31)
  obtain ⟨e33, h33⟩ := chunkD s33.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e32)
  obtain ⟨e34, h34⟩ := chunkD s34.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e33)
  obtain ⟨e35, h35⟩ := chunkD s35.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e34)
  obtain ⟨e36, h36⟩ := chunkD s36.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e35)
  obtain ⟨e37, h37⟩ := chunkD s37.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e36)
  obtain ⟨e38, h38⟩ := chunkD s38.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e37)
  obtain ⟨e39, h39⟩ := chunkD s39.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e38)
  obtain ⟨e40, h40⟩ := chunkD s40.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e39)
  obtain ⟨e41, h41⟩ := chunkD s41.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e40)
  obtain ⟨e42, h42⟩ := chunkD s42.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e41)
  obtain ⟨e43, h43⟩ := chunkD s43.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e42)
  obtain ⟨e44, h44⟩ := chunkD s44.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e43)
  obtain ⟨e45, h45⟩ := chunkD s45.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e44)
  obtain ⟨e46, h46⟩ := chunkD s46.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e45)
  obtain ⟨e47, h47⟩ := chunkD s47.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e46)
  obtain ⟨e48, h48⟩ := chunkD s48.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e47)
  obtain ⟨e49, h49⟩ := chunkD s49.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e48)
  obtain ⟨e50, h50⟩ := chunkD s50.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e49)
  obtain ⟨e51, h51⟩ := chunkD s51.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e50)
  obtain ⟨e52, h52⟩ := chunkD s52.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e51)
  obtain ⟨e53, h53⟩ := chunkD s53.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e52)
  obtain ⟨e54, h54⟩ := chunkD s54.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e53)
  obtain ⟨e55, h55⟩ := chunkD s55.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e54)
  obtain ⟨e56, h56⟩ := chunkD s56.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e55)
  obtain ⟨e57, h57⟩ := chunkD s57.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e56)
  obtain ⟨e58, h58⟩ := chunkD s58.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e57)
  obtain ⟨e59, h59⟩ := chunkD s59.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e58)
  obtain ⟨e60, h60⟩ := chunkD s60.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e59)
  obtain ⟨e61, h61⟩ := chunkD s61.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e60)
  obtain ⟨e62, h62⟩ := chunkD s62.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e61)
  obtain ⟨e63, h63⟩ := chunkD s63.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e62)
  obtain ⟨e64, h64⟩ := chunkD s64.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e63)
  obtain ⟨e65, h65⟩ := chunkD s65.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e64)
  obtain ⟨e66, h66⟩ := chunkD s66.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e65)
  obtain ⟨e67, h67⟩ := chunkD s67.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e66)
  obtain ⟨e68, h68⟩ := chunkD s68.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e67)
  obtain ⟨e69, h69⟩ := chunkD s69.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e68)
  obtain ⟨e70, h70⟩ := chunkD s70.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e69)
  obtain ⟨e71, h71⟩ := chunkD s71.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e70)
  obtain ⟨e72, h72⟩ := chunkD s72.down (by norm_num) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e71)
  intro p hp
  simp only [Lall, List.mem_append] at hp
  rcases hp with (((((((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp
  exacts [h0 p hp, h1 p hp, h2 p hp, h3 p hp, h4 p hp, h5 p hp, h6 p hp, h7 p hp, h8 p hp, h9 p hp, h13 p hp, h15 p hp, h22 p hp, h24 p hp, h26 p hp, h28 p hp, h72 p hp]

private def nsq (m : ℕ) : Bool := (List.range 35).any (fun d => Nat.ble 2 d && m % (d * d) == 0)

private def cov (m : ℕ) : Bool := Lall.any (fun p => p.1 == m)

private lemma table_check :
    (List.range 600).all (fun i => nsq (601 + i) || cov (601 + i)) = true := by
  decide +kernel

end OMA_oeis_a368825_R1_H2_R1_H2_R1_H1

open OMA_oeis_a368825_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a368825_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hsq
  have ht := List.all_eq_true.mp table_check (m - 601) (List.mem_range.mpr (by omega))
  have hm_eq : 601 + (m - 601) = m := by omega
  rw [hm_eq, Bool.or_eq_true] at ht
  rcases ht with hnsq | hcov
  · exfalso
    simp only [nsq, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hnsq
    obtain ⟨d, -, hd2, hdm⟩ := hnsq
    have hunit := hsq d (Nat.dvd_of_mod_eq_zero hdm)
    rw [Nat.isUnit_iff] at hunit
    omega
  · simp only [cov, List.any_eq_true, beq_iff_eq] at hcov
    obtain ⟨p, hp, rfl⟩ := hcov
    obtain ⟨hn, ha⟩ := all_ok p hp
    obtain ⟨b, heq, hcop, hfac⟩ := witness_of_a_succ hn ha
    exact ⟨p.2, b, hn, heq, hcop, hfac⟩
