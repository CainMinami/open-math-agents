import OMAReductions.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Computational split of OeisA191004.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2 at m = 12300

Discharges all 1,000 odd integers 10300 < m <= 12300 via explicit prime witnesses (p, q)
and square roots s with s^2 = q (mod m), leaving H2 (m > 12300) as the open tail.
-/

namespace OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 56)

private lemma noOddDivUp_sound (n : ℕ) :
    ∀ (fuel d : ℕ), Odd d → Nat.sqrt n + 1 ≤ d + 2 * fuel →
      noOddDivUp n d fuel = true →
      ∀ m : ℕ, Odd m → d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hcov _ m _ hm hmsq _
    have h1 : Nat.sqrt n + 1 ≤ m := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  | succ k ih =>
    intro d hd hcov hres m hm hdm hmsq hdvd
    dsimp only [noOddDivUp] at hres
    split_ifs at hres with hlt
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hres
      rcases eq_or_lt_of_le hdm with rfl | hlt_m
      · exact hres.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · have hd2 : Odd (d + 2) := by
          obtain ⟨j, rfl⟩ := hd
          exact ⟨j + 1, by ring⟩
        have hdm2 : d + 2 ≤ m := by
          obtain ⟨j, rfl⟩ := hd
          obtain ⟨l, rfl⟩ := hm
          omega
        exact ih (d + 2) hd2 (by omega) hres.2 m hm hdm2 hmsq hdvd

private lemma isPrimeFast_sound {n : ℕ} (hbound : n ≤ 12300) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hn3, hn2⟩, hno⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hm_dvd
      exact hn2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd n.minFac := Nat.odd_iff.mpr (hm_prime.eq_two_or_odd.resolve_left hm_ne2)
    have hm3 : 3 ≤ n.minFac := by
      have := hm_prime.two_le
      omega
    have hsqrt : Nat.sqrt n ≤ 114 := by have := Nat.sqrt_le n; nlinarith
    exact noOddDivUp_sound n 56 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private theorem jacobi_of_sq (m q s : ℕ) (hc : Nat.gcd q m = 1) (hs : s * s % m = q % m) :
    ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  intro p' hp'
  rw [Nat.mem_primeFactors] at hp'
  obtain ⟨hpp, hdvd, _⟩ := hp'
  have := Fact.mk hpp
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hmod : s * s ≡ q [MOD p'] := Nat.ModEq.of_dvd hdvd hs
  have hcast : ((s * s : ℕ) : ZMod p') = ((q : ℕ) : ZMod p') :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
  have hne : ((q : ℕ) : ZMod p') ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h1 : p' ∣ Nat.gcd q m := Nat.dvd_gcd h hdvd
    rw [hc] at h1
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
  refine (legendreSym.eq_one_iff' (p := p') hne).mpr ⟨(s : ZMod p'), ?_⟩
  rw [← Nat.cast_mul]
  exact hcast.symm

private def checkBlockN (start : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, (q, s) :: qs =>
      decide (2 * q < start) && isPrimeFast q && isPrimeFast (start - 2 * q) &&
      (start % q != 0) && (s * s % start == q % start) && checkBlockN (start + 2) k qs

private lemma checkBlockN_sound :
    ∀ (k : ℕ) (qs : List (ℕ × ℕ)) (start j : ℕ), start + 2 * j ≤ 12300 → checkBlockN start k qs = true → j < k →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ start + 2 * j = p + 2 * q ∧ ∀ p' ∈ (start + 2 * j).primeFactors, jacobiSym (q : ℤ) p' = 1
  | 0, _, _, _, _, _, hj => by omega
  | _ + 1, [], _, _, _, h, _ => by simp [checkBlockN] at h
  | k + 1, (q, s) :: qs, start, 0, hbd, h, _ => by
      simp only [checkBlockN, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
      refine ⟨start - 2 * q, q, isPrimeFast_sound (by omega) h.1.1.1.2, isPrimeFast_sound (by omega) h.1.1.1.1.2, by omega, ?_⟩
      have hqprime : q.Prime := isPrimeFast_sound (by omega) h.1.1.1.1.2
      have hcop : Nat.gcd q start = 1 := hqprime.coprime_iff_not_dvd.2 (fun hdvd => h.1.1.2 (Nat.mod_eq_zero_of_dvd hdvd))
      simpa using jacobi_of_sq start q s hcop h.1.2
  | k + 1, (q, s) :: qs, start, j + 1, hbd, h, hj => by
      simp only [checkBlockN, Bool.and_eq_true] at h
      have ih := checkBlockN_sound k qs (start + 2) j (by omega) h.2 (by omega)
      have heq : start + 2 + 2 * j = start + 2 * (j + 1) := by omega
      rw [heq] at ih; exact ih

private def ws0 : List (ℕ × ℕ) := [(17,2885),(7,3982),(19,1457),(3,1799),(3,2981),(331,1193),(23,1889),(31,176),(139,508),(89,508),(79,4190),(157,3697),(29,1198),(193,1521),(181,733),(5,4541),(31,1740),(991,251),(2,269),(43,659),(19,557),(3,1052),(61,394),(13,2927),(239,228),(157,3657),(457,1319),(131,519),(7,1709),(43,4514),(131,2718),(97,2214),(61,1676),(23,381),(61,3388),(97,499),(863,106),(31,2716),(67,1991),(11,4402),(79,228),(13,353),(59,228),(103,749),(61,2167),(11,1265),(73,4526),(331,661),(149,889),(103,4228),(67,3311),(17,1471),(31,586),(19,1613),(71,2295),(241,3135),(157,677),(29,368),(103,1674),(31,884),(89,1056),(67,2403),(79,323),(29,4279),(19,3882),(229,457),(2,4859),(61,3724),(277,205),(3,490),(7,879),(7,1456),(71,1509),(7,1467),(103,3287),(137,3141),(13,2055),(661,874),(2,926),(163,2925),(31,2071),(2,3166),(1381,459),(97,1436),(5,446),(7,786),(7,1511),(59,1828),(67,1934),(151,838),(2,1323),(157,1843),(109,2017),(17,4777),(349,1136),(61,205),(113,1359),(31,251),(19,251),(23,3853)]
private lemma ok0 : checkBlockN 10301 100 ws0 = true := by decide +kernel
private lemma block0 {m : ℕ} (hlo : 10301 ≤ m) (hhi : m < 10501) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 10301 + 2 * (t - 5150) ≤ 12300 := by omega
  have hj2 : t - 5150 < 100 := by omega
  have h := checkBlockN_sound 100 ws0 10301 (t - 5150) hj1 ok0 hj2
  have heq : 10301 + 2 * (t - 5150) = m := by omega
  rw [heq] at h; exact h
private def ws1 : List (ℕ × ℕ) := [(7,4090),(13,205),(269,1247),(163,178),(439,688),(29,1575),(13,2734),(19,1337),(179,370),(193,308),(127,370),(101,370),(31,1566),(103,178),(131,3587),(181,3168),(37,2320),(11,1699),(73,178),(13,308),(41,1042),(43,2312),(139,907),(47,1262),(379,755),(97,1669),(47,1634),(349,2687),(13,178),(113,3132),(199,776),(43,272),(389,2702),(19,2084),(823,626),(47,2755),(3,1368),(61,2281),(137,2616),(73,3065),(7,1712),(131,4402),(181,1659),(127,2173),(29,4432),(67,667),(163,1306),(131,1884),(103,525),(61,1856),(2,5249),(73,4000),(631,106),(3,4144),(61,2860),(7,635),(173,743),(181,1206),(79,2627),(359,676),(139,660),(61,461),(179,2077),(97,1675),(163,2204),(2,4682),(67,1451),(19,1498),(53,2269),(19,1380),(7,2149),(23,4312),(19,3583),(277,310),(59,1121),(109,3368),(307,1562),(89,413),(3,2257),(463,274),(179,1083),(31,253),(19,253),(83,2164),(3,858),(7,1868),(23,1930),(109,947),(7,310),(251,147),(37,2748),(13,1118),(11,1964),(193,1895),(211,1156),(17,2560),(67,387),(211,274),(17,4972),(181,694)]
private lemma ok1 : checkBlockN 10501 100 ws1 = true := by decide +kernel
private lemma block1 {m : ℕ} (hlo : 10501 ≤ m) (hhi : m < 10701) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 10501 + 2 * (t - 5250) ≤ 12300 := by omega
  have hj2 : t - 5250 < 100 := by omega
  have h := checkBlockN_sound 100 ws1 10501 (t - 5250) hj1 ok1 hj2
  have heq : 10501 + 2 * (t - 5250) = m := by omega
  rw [heq] at h; exact h
private def ws2 : List (ℕ × ℕ) := [(631,1349),(113,104),(229,2302),(127,274),(41,1309),(61,3743),(13,2785),(101,104),(43,4159),(31,538),(5,1153),(7,4816),(829,2048),(2,725),(3,4960),(37,1298),(41,3843),(61,359),(13,740),(3,5121),(127,147),(7,1222),(11,639),(67,4808),(61,1391),(191,1895),(7,3619),(211,529),(59,104),(673,862),(19,232),(17,415),(79,147),(379,1292),(53,1361),(79,1165),(43,104),(11,3294),(3,2058),(139,1012),(5,2898),(37,756),(31,104),(29,104),(79,4927),(31,569),(41,2295),(271,2044),(199,1643),(5,3019),(67,912),(313,560),(89,3027),(13,3873),(19,1286),(239,3337),(37,3012),(79,682),(83,1368),(19,2750),(97,2248),(563,531),(79,698),(229,2878),(53,1468),(61,5145),(31,1922),(191,871),(3,255),(43,3388),(107,4082),(127,2897),(61,454),(29,1705),(463,4169),(127,3251),(83,1881),(61,361),(379,106),(3,1151),(7,3978),(103,1514),(449,1118),(7,3975),(19,3272),(2,4470),(3,2975),(109,478),(173,209),(1153,591),(157,209),(47,5151),(109,1692),(277,1603),(83,5127),(79,4435),(13,2461),(29,2793),(103,443),(151,1885)]
private lemma ok2 : checkBlockN 10701 100 ws2 = true := by decide +kernel
private lemma block2 {m : ℕ} (hlo : 10701 ≤ m) (hhi : m < 10901) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 10701 + 2 * (t - 5350) ≤ 12300 := by omega
  have hj2 : t - 5350 < 100 := by omega
  have h := checkBlockN_sound 100 ws2 10701 (t - 5350) hj1 ok2 hj2
  have heq : 10701 + 2 * (t - 5350) = m := by omega
  rw [heq] at h; exact h
private def ws3 : List (ℕ × ℕ) := [(5,928),(61,1110),(109,2057),(23,1488),(3,600),(37,209),(2,501),(619,1398),(7,1688),(5,209),(421,1040),(31,2285),(101,2826),(37,1201),(13,1633),(89,1702),(523,3943),(139,947),(23,2371),(79,3739),(37,1082),(2,3697),(31,234),(223,502),(5,3274),(7,769),(31,331),(389,432),(79,2619),(181,811),(2,277),(313,1612),(661,211),(53,564),(43,925),(271,406),(17,2254),(19,3162),(37,695),(3,4863),(67,2385),(193,593),(131,1249),(67,4096),(181,469),(167,1697),(3,4874),(19,932),(29,1611),(13,5125),(7,445),(47,3060),(379,393),(7,257),(71,4016),(757,316),(193,278),(29,1412),(139,1772),(601,236),(41,297),(37,2977),(79,2677),(83,3726),(73,3963),(97,2183),(251,1504),(31,3514),(103,1786),(23,458),(241,515),(103,493),(71,2276),(37,3612),(199,604),(197,736),(37,1166),(199,958),(173,1171),(43,1890),(7,2191),(3,1088),(19,773),(373,557),(5,4774),(241,706),(13,3190),(41,421),(367,537),(43,149),(11,1451),(67,1691),(181,211),(2,3827),(3,1569),(331,1708),(11,1357),(79,577),(7,149),(3,149)]
private lemma ok3 : checkBlockN 10901 100 ws3 = true := by decide +kernel
private lemma block3 {m : ℕ} (hlo : 10901 ≤ m) (hhi : m < 11101) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 10901 + 2 * (t - 5450) ≤ 12300 := by omega
  have hj2 : t - 5450 < 100 := by omega
  have h := checkBlockN_sound 100 ws3 10901 (t - 5450) hj1 ok3 hj2
  have heq : 10901 + 2 * (t - 5450) = m := by omega
  rw [heq] at h; exact h
private def ws4 : List (ℕ × ℕ) := [(127,4680),(157,869),(101,211),(7,1183),(193,1906),(419,782),(127,1304),(61,211),(17,1687),(13,3671),(37,211),(263,460),(139,1833),(67,857),(5,211),(79,5361),(31,236),(89,597),(67,831),(241,950),(29,2726),(97,2082),(31,676),(659,747),(31,1770),(79,724),(17,1077),(31,1761),(13,1072),(5,1162),(67,1067),(103,259),(1499,1182),(277,1406),(19,3457),(5,4233),(7,3689),(31,259),(2,1750),(43,2841),(67,1810),(11,2446),(79,1047),(97,1642),(29,3521),(7,3276),(127,449),(11,2306),(13,2166),(19,449),(2,396),(13,570),(61,1174),(29,106),(181,367),(211,508),(41,1212),(61,2291),(73,508),(3,3046),(277,971),(13,106),(89,3342),(7,3939),(163,1532),(251,1554),(271,4459),(571,541),(53,1706),(31,4163),(79,3082),(23,3880),(571,1399),(397,1391),(179,2679),(19,1383),(67,397),(41,671),(3,4208),(31,5236),(5,1304),(463,1098),(109,628),(1109,4210),(193,1471),(157,610),(11,2845),(31,184),(193,425),(3,1270),(1231,1953),(13,956),(149,1183),(7,2574),(199,238),(149,830),(3,2077),(271,721),(23,1319),(19,451)]
private lemma ok4 : checkBlockN 11101 100 ws4 = true := by decide +kernel
private lemma block4 {m : ℕ} (hlo : 11101 ≤ m) (hhi : m < 11301) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 11101 + 2 * (t - 5550) ≤ 12300 := by omega
  have hj2 : t - 5550 < 100 := by omega
  have h := checkBlockN_sound 100 ws4 11101 (t - 5550) hj1 ok4 hj2
  have heq : 11101 + 2 * (t - 5550) = m := by omega
  rw [heq] at h; exact h
private def ws5 : List (ℕ × ℕ) := [(109,1145),(2,2556),(919,543),(67,1160),(11,2989),(109,3842),(7,4495),(71,499),(3,3606),(163,151),(2,4232),(103,1669),(19,238),(3,4876),(79,3272),(7,464),(11,3295),(109,488),(13,3656),(239,1038),(157,2547),(7,2500),(29,2703),(37,1551),(313,3847),(11,3834),(97,5141),(19,337),(23,746),(373,977),(151,320),(317,1895),(61,554),(7,554),(29,4249),(151,2427),(43,320),(29,477),(67,936),(13,1399),(47,2511),(31,1119),(331,716),(107,1018),(151,716),(19,151),(41,427),(229,827),(7,151),(3,151),(79,1013),(37,1495),(11,1194),(229,641),(139,785),(131,4866),(31,1255),(79,1343),(263,2823),(541,2695),(61,2795),(53,5361),(409,303),(283,1489),(191,1219),(499,556),(223,1516),(41,3174),(13,5498),(163,2123),(2,283),(37,1688),(571,401),(2,107),(3,945),(67,815),(107,386),(181,371),(73,1448),(11,2476),(19,4208),(13,1076),(11,2341),(37,371),(13,371),(2,2566),(37,2257),(19,2663),(47,1103),(79,4252),(97,1741),(263,5265),(19,587),(67,625),(11,652),(109,2397),(13,1339),(191,284),(3,2400),(31,503)]
private lemma ok5 : checkBlockN 11301 100 ws5 = true := by decide +kernel
private lemma block5 {m : ℕ} (hlo : 11301 ≤ m) (hhi : m < 11501) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 11301 + 2 * (t - 5650) ≤ 12300 := by omega
  have hj2 : t - 5650 < 100 := by omega
  have h := checkBlockN_sound 100 ws5 11301 (t - 5650) hj1 ok5 hj2
  have heq : 11301 + 2 * (t - 5650) = m := by omega
  rw [heq] at h; exact h
private def ws6 : List (ℕ × ℕ) := [(107,1165),(67,1130),(439,578),(173,3399),(13,1029),(7,3775),(23,2851),(331,416),(37,284),(11,1105),(271,3726),(397,1552),(41,679),(19,3439),(109,215),(101,215),(7,3317),(19,598),(113,1425),(163,1147),(37,3121),(53,215),(61,3391),(97,1489),(23,5028),(79,5682),(13,215),(29,4012),(79,1299),(31,2503),(5,906),(7,2180),(31,2621),(353,1459),(73,527),(457,305),(131,4147),(181,2141),(43,388),(113,4793),(151,1021),(313,1184),(71,1184),(97,609),(61,373),(47,2172),(3,1792),(79,403),(53,4753),(211,153),(7,2542),(83,1270),(631,1384),(223,1900),(263,927),(577,4016),(151,341),(131,341),(67,2823),(13,4777),(47,1677),(127,770),(19,1262),(137,656),(103,1040),(19,2032),(23,5622),(601,529),(97,1057),(239,2410),(109,418),(73,3371),(59,3548),(7,1626),(181,2545),(107,153),(67,1519),(151,1391),(83,3737),(271,265),(139,1264),(3,2229),(331,4141),(37,1241),(71,153),(37,948),(61,3766),(41,2629),(79,5028),(43,286),(2,1179),(43,153),(349,217),(257,865),(103,1228),(37,991),(71,1720),(19,153),(127,701),(5,4491)]
private lemma ok6 : checkBlockN 11501 100 ws6 = true := by decide +kernel
private lemma block6 {m : ℕ} (hlo : 11501 ≤ m) (hhi : m < 11701) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 11501 + 2 * (t - 5750) ≤ 12300 := by omega
  have hj2 : t - 5750 < 100 := by omega
  have h := checkBlockN_sound 100 ws6 11501 (t - 5750) hj1 ok6 hj2
  have heq : 11501 + 2 * (t - 5750) = m := by omega
  rw [heq] at h; exact h
private def ws7 : List (ℕ × ℕ) := [(109,1971),(7,265),(131,1049),(223,188),(61,3415),(11,4492),(433,2494),(199,188),(137,3167),(19,1027),(97,710),(11,710),(151,1374),(13,893),(101,5669),(7,2003),(7,1793),(149,217),(3,3482),(823,509),(5,2663),(13,3842),(109,188),(647,509),(751,703),(79,907),(317,360),(19,4432),(7,2815),(71,2185),(157,1549),(37,217),(389,642),(43,188),(13,217),(431,3549),(97,360),(331,1484),(17,744),(31,360),(331,760),(2,3351),(181,841),(43,1603),(5,834),(211,862),(37,1489),(149,928),(7,2803),(271,3619),(11,5779),(1321,1396),(31,326),(3,3561),(193,3491),(157,721),(17,5852),(349,377),(43,392),(281,110),(61,5500),(67,1790),(269,1613),(13,5162),(43,407),(2,2388),(3,2931),(109,377),(263,110),(13,2187),(7,586),(113,2701),(409,422),(367,680),(59,4459),(37,4806),(7,4225),(11,1121),(223,2707),(19,635),(71,3635),(31,1858),(211,244),(17,4326),(3,511),(19,422),(71,3314),(139,1458),(373,577),(23,3042),(7,3176),(727,1538),(11,1011),(37,2628),(31,1748),(269,3469),(43,4922),(199,362),(29,2222),(61,3835)]
private lemma ok7 : checkBlockN 11701 100 ws7 = true := by decide +kernel
private lemma block7 {m : ℕ} (hlo : 11701 ≤ m) (hhi : m < 11901) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 11701 + 2 * (t - 5850) ≤ 12300 := by omega
  have hj2 : t - 5850 < 100 := by omega
  have h := checkBlockN_sound 100 ws7 11701 (t - 5850) hj1 ok7 hj2
  have heq : 11701 + 2 * (t - 5850) = m := by omega
  rw [heq] at h; exact h
private def ws8 : List (ℕ × ℕ) := [(7,707),(3,5857),(19,982),(37,2573),(23,3918),(67,1018),(163,1532),(41,664),(43,2604),(109,1030),(599,989),(73,535),(199,557),(2,3054),(31,4552),(307,190),(47,637),(379,568),(607,112),(3,3389),(19,1899),(61,1958),(59,1858),(277,379),(43,328),(137,1157),(7,328),(61,854),(257,1916),(13,5589),(37,2465),(11,2900),(79,1757),(67,709),(5,1954),(127,3594),(127,110),(11,4369),(277,1367),(181,2350),(5,1880),(151,190),(271,1169),(3,3207),(43,675),(331,1039),(17,1239),(31,2951),(67,502),(29,4463),(31,910),(31,1364),(71,3149),(19,5529),(19,3517),(29,548),(37,1622),(199,478),(47,2976),(43,190),(7,835),(353,439),(571,411),(43,2347),(29,2450),(271,601),(457,311),(419,2243),(13,3157),(43,1468),(2,2286),(31,4186),(499,112),(2,640),(3,3369),(367,1777),(47,110),(79,3712),(43,110),(5,4365),(37,4623),(13,659),(11,411),(67,945),(31,110),(17,3920),(31,2508),(541,221),(53,729),(241,2763),(19,110),(17,110),(139,2538),(19,1043),(113,4516),(61,246),(67,1273),(251,561),(43,3107),(73,2596)]
private lemma ok8 : checkBlockN 11901 100 ws8 = true := by decide +kernel
private lemma block8 {m : ℕ} (hlo : 11901 ≤ m) (hhi : m < 12101) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 11901 + 2 * (t - 5950) ≤ 12300 := by omega
  have hj2 : t - 5950 < 100 := by omega
  have h := checkBlockN_sound 100 ws8 11901 (t - 5950) hj1 ok8 hj2
  have heq : 11901 + 2 * (t - 5950) = m := by omega
  rw [heq] at h; exact h
private def ws9 : List (ℕ × ℕ) := [(107,1195),(277,1038),(331,454),(3,3118),(19,1606),(31,1669),(2,2646),(109,2522),(127,454),(3,947),(349,853),(7,2983),(101,3199),(73,763),(79,1652),(29,888),(97,2043),(19,1118),(149,1980),(13,1145),(157,731),(23,902),(109,2168),(37,1543),(71,4836),(439,756),(73,2830),(599,818),(19,4590),(43,643),(2,5105),(31,3292),(151,349),(2,156),(13,2729),(7,3163),(197,1413),(31,366),(103,398),(11,292),(859,456),(283,157),(89,2273),(43,3095),(349,428),(251,1259),(373,383),(61,221),(17,904),(199,428),(739,2840),(3,5441),(109,428),(79,428),(239,4124),(7,2388),(127,469),(29,797),(7,4457),(61,383),(5,1863),(13,383),(151,1049),(59,3401),(43,456),(37,2006),(467,1438),(19,3468),(13,790),(41,2748),(19,5587),(757,223),(101,2806),(67,1682),(163,2366),(5,495),(67,2914),(541,554),(2,759),(139,783),(127,157),(83,3770),(31,1301),(7,1427),(173,1482),(277,3768),(31,1051),(11,4144),(37,735),(103,2143),(2,2123),(43,4631),(211,776),(3,192),(13,1034),(67,157),(233,5557),(181,859),(67,415),(23,2363)]
private lemma ok9 : checkBlockN 12101 100 ws9 = true := by decide +kernel
private lemma block9 {m : ℕ} (hlo : 12101 ≤ m) (hhi : m < 12301) (hodd : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  obtain ⟨t, ht⟩ := hodd
  have hj1 : 12101 + 2 * (t - 6050) ≤ 12300 := by omega
  have hj2 : t - 6050 < 100 := by omega
  have h := checkBlockN_sound 100 ws9 12101 (t - 6050) hj1 ok9 hj2
  have heq : 12101 + 2 * (t - 6050) = m := by omega
  rw [heq] at h; exact h

def H1 : Prop :=
  ∀ m : ℕ, 10300 < m → m ≤ 12300 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1

def H2 : Prop :=
  ∀ m : ℕ, 12300 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧ ∀ p' ∈ (m).primeFactors, jacobiSym (q : ℤ) p' = 1

theorem H1_holds : H1 := by
  intro m hlo hhi hodd _
  obtain ⟨t, ht⟩ := hodd
  let j := t - 5150
  have hj : 10301 + 2 * j = m := by omega
  have hodd' : Odd m := ⟨t, ht⟩
  by_cases h_0_5 : j < 500
  ·
    by_cases h_0_2 : j < 200
    ·
      by_cases h_0_1 : j < 100
      ·
        exact block0 (by omega) (by omega) hodd'
      ·
        exact block1 (by omega) (by omega) hodd'
    ·
      by_cases h_2_3 : j < 300
      ·
        exact block2 (by omega) (by omega) hodd'
      ·
        by_cases h_3_4 : j < 400
        ·
          exact block3 (by omega) (by omega) hodd'
        ·
          exact block4 (by omega) (by omega) hodd'
  ·
    by_cases h_5_7 : j < 700
    ·
      by_cases h_5_6 : j < 600
      ·
        exact block5 (by omega) (by omega) hodd'
      ·
        exact block6 (by omega) (by omega) hodd'
    ·
      by_cases h_7_8 : j < 800
      ·
        exact block7 (by omega) (by omega) hodd'
      ·
        by_cases h_8_9 : j < 900
        ·
          exact block8 (by omega) (by omega) hodd'
        ·
          exact block9 (by omega) (by omega) hodd'

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo hodd hmem
  by_cases hle : m ≤ 12300
  · exact h1 m hlo hle hodd hmem
  · exact h2 m (by omega) hodd hmem

end OMA.R_OeisA191004_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1
