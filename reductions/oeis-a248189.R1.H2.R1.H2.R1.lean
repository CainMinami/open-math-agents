import OMAReductions.R_oeis_a248189_R1_H2_R1

-- Reduction oeis-a248189.R1.H2.R1.H2.R1 of step oeis-a248189.R1.H2.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a248189_R1_H2_R1_H2_R1

open ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc4b91788467dddd5386bff35d0fa2d2d14cb1d6/proofs/oeis-a248189.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @Interne52105110
private theorem sigma_prime_power_unit {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ sigma 1 (p^e) := by
  have hdiv : p ∣ ∑ i ∈ Finset.range e, p^(i+1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  have hsum : sigma 1 (p^e) = (∑ i ∈ Finset.range e, p^(i+1)) + 1 := by
    rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ']
    simp [add_comm]
  intro h
  have hsub := Nat.dvd_sub h hdiv
  rw [hsum, Nat.add_sub_cancel_left] at hsub
  exact hp.ne_one (Nat.dvd_one.mp hsub)

private theorem sigma_scale_val {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (j : ℕ) :
    (sigma 1 (p^j*N)).factorization p = (sigma 1 N).factorization p := by
  let e := N.factorization p
  let r := ordCompl[p] N
  have hN_eq : p^e*r = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr : r ≠ 0 := (Nat.ordCompl_pos p hN.ne').ne'
  have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hN.ne')
  have hv (i : ℕ) : (sigma 1 (p^i*r)).factorization p = (sigma 1 r).factorization p := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left i)]
    rw [Nat.factorization_mul (sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)).ne' (sigma_pos _ _ hr).ne']
    simp [Nat.factorization_eq_zero_of_not_dvd (sigma_prime_power_unit hp i)]
  calc
    (sigma 1 (p^j*N)).factorization p = (sigma 1 (p^(j+e)*r)).factorization p := by
      rw [pow_add,mul_assoc,hN_eq]
    _ = (sigma 1 r).factorization p := hv (j+e)
    _ = (sigma 1 N).factorization p := by rw [← hv e,hN_eq]

private theorem scale_bound (p k a b : ℕ) (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hw : (p^k*a)*(p^k*b) ∣ sigma 1 ((p^k*a)^2+(p^k*b)^2)) :
    p^(2*k+(a*b).factorization p) ∣ sigma 1 (a^2+b^2) := by
  have hsq : p^(2*k) = (p^k)^2 := by rw [Nat.mul_comm, pow_mul]
  have hdom : p^(2*k+(a*b).factorization p) ∣ (p^k*a)*(p^k*b) := by
    rw [pow_add, show (p^k*a)*(p^k*b) = p^(2*k)*(a*b) by rw [hsq]; ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd (a*b) p)
  have hS : 0 < a^2+b^2 := by positivity
  have hbig : 0 < p^(2*k)*(a^2+b^2) := Nat.mul_pos (pow_pos hp.pos _) hS
  have hs : (p^k*a)^2+(p^k*b)^2 = p^(2*k)*(a^2+b^2) := by rw [hsq]; ring
  have hdiv := hdom.trans hw
  rw [hs] at hdiv
  have hl := (hp.pow_dvd_iff_le_factorization (sigma_pos _ _ hbig.ne').ne').mp hdiv
  rw [sigma_scale_val hS hp] at hl
  exact (hp.pow_dvd_iff_le_factorization (sigma_pos _ _ hS.ne').ne').mpr hl


private lemma lift_witness (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hw : m*n ∣ sigma 1 (m^2+n^2)) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) ∧
      ∀ p k : ℕ, p.Prime → p^k ∣ m → p^k ∣ n →
        p^(2*k+((m/p^k)*(n/p^k)).factorization p) ∣
          sigma 1 ((m/p^k)^2+(n/p^k)^2) := by
  refine ⟨m,hm,hw,?_⟩
  intro p k hp hm' hn'
  apply scale_bound p k _ _ hp
    (Nat.div_pos (Nat.le_of_dvd hm hm') (pow_pos hp.pos _))
    (Nat.div_pos (Nat.le_of_dvd hn hn') (pow_pos hp.pos _))
  rwa [Nat.mul_div_cancel' hm',Nat.mul_div_cancel' hn']

private lemma attachPower {q b p : ℕ} (e : ℕ) (hp : p.Prime)
    (hr : sigma 1 q = b) (hc : Nat.Coprime (p^e) q) :
    sigma 1 (p^e*q) = (∑ i ∈ Finset.range (e+1), p^i)*b := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp, hr]

private lemma unitSigma : sigma 1 1 = 1 := isMultiplicative_sigma.map_one

private lemma certifyPair (m n : ℕ) {q b : ℕ} (hr : sigma 1 q = b)
    (test : 0 < m ∧ q = m^2+n^2 ∧ m*n ∣ b) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  obtain ⟨hm,rfl,h⟩ := test
  exact ⟨m,hm,hr.symm ▸ h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378388
-- Credit: @kumagi
theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]


private lemma certify {p : ℕ} (a k : ℕ) (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, Nat.Prime f.1)
    (test :
      let run := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % p) k
      (fs.map (fun f => f.1 ^ f.2)).prod = p-1 ∧ p < 2^k ∧
      run (p-1) = 1 ∧
      (fs.all fun f => decide (run ((p-1)/f.1) % p ≠ 1 % p)) = true) :
    Nat.Prime p := by
  dsimp only at test
  obtain ⟨hprod,hk,hpow,hne⟩ := test
  apply lucas_primality p (a : ZMod p)
  · rw [← power_correct p a k _ (by omega : p-1 < 2^k),hpow,Nat.cast_one]
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v,hv,hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  rw [eq,← power_correct p a k _ ((Nat.div_le_self (p-1) f.1).trans_lt (by omega))]
  intro h
  rw [← Nat.cast_one (R := ZMod p)] at h
  exact of_decide_eq_true (List.all_eq_true.mp hne f hf) ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)

private lemma consP {q e : ℕ} {fs : List (ℕ × ℕ)}
    (h : Nat.Prime q) (hs : ∀ f ∈ fs, Nat.Prime f.1) :
    ∀ f ∈ (q,e)::fs, Nat.Prime f.1 := by
  simp only [List.forall_mem_cons]
  exact ⟨h,hs⟩

private lemma nilP : ∀ f ∈ ([] : List (ℕ × ℕ)), Nat.Prime f.1 := by simp

private lemma pr0 : Nat.Prime 2 := by norm_num
private lemma pr1 : Nat.Prime 3 := by norm_num
private lemma pr2 : Nat.Prime 5 := by norm_num
private lemma pr3 : Nat.Prime 7 := by norm_num
private lemma pr4 : Nat.Prime 11 := by norm_num
private lemma pr5 : Nat.Prime 13 := by norm_num
private lemma pr6 : Nat.Prime 17 := by norm_num
private lemma pr7 : Nat.Prime 19 := by norm_num
private lemma pr8 : Nat.Prime 23 := by norm_num
private lemma pr9 : Nat.Prime 29 := by norm_num
private lemma pr10 : Nat.Prime 31 := by norm_num
private lemma pr11 : Nat.Prime 37 := by norm_num
private lemma pr12 : Nat.Prime 41 := by norm_num
private lemma pr13 : Nat.Prime 43 := by norm_num
private lemma pr14 : Nat.Prime 47 := by norm_num
private lemma pr15 : Nat.Prime 53 := by norm_num
private lemma pr16 : Nat.Prime 59 := by norm_num
private lemma pr17 : Nat.Prime 61 := by norm_num
private lemma pr18 : Nat.Prime 67 := by norm_num
private lemma pr19 : Nat.Prime 71 := by norm_num
private lemma pr20 : Nat.Prime 73 := by norm_num
private lemma pr21 : Nat.Prime 79 := by norm_num
private lemma pr22 : Nat.Prime 83 := by norm_num
private lemma pr23 : Nat.Prime 89 := by norm_num
private lemma pr24 : Nat.Prime 97 := by norm_num
private lemma pr25 : Nat.Prime 101 := by norm_num
private lemma pr26 : Nat.Prime 103 := by norm_num
private lemma pr27 : Nat.Prime 107 := by norm_num
private lemma pr28 : Nat.Prime 109 := by norm_num
private lemma pr29 : Nat.Prime 113 := by norm_num
private lemma pr30 : Nat.Prime 137 := by norm_num
private lemma pr31 : Nat.Prime 149 := by norm_num
private lemma pr32 : Nat.Prime 151 := by norm_num
private lemma pr33 : Nat.Prime 157 := by norm_num
private lemma pr34 : Nat.Prime 163 := by norm_num
private lemma pr35 : Nat.Prime 173 := by norm_num
private lemma pr36 : Nat.Prime 181 := by norm_num
private lemma pr37 : Nat.Prime 193 := by norm_num
private lemma pr38 : Nat.Prime 197 := by norm_num
private lemma pr39 : Nat.Prime 199 := by norm_num
private lemma pr40 : Nat.Prime 211 := by norm_num
private lemma pr41 : Nat.Prime 227 := by norm_num
private lemma pr42 : Nat.Prime 229 := by norm_num
private lemma pr43 : Nat.Prime 233 := by norm_num
private lemma pr44 : Nat.Prime 239 := by norm_num
private lemma pr45 : Nat.Prime 241 := by norm_num
private lemma pr46 : Nat.Prime 251 := by norm_num
private lemma pr47 : Nat.Prime 257 := by norm_num
private lemma pr48 : Nat.Prime 269 := by norm_num
private lemma pr49 : Nat.Prime 271 := by norm_num
private lemma pr50 : Nat.Prime 277 := by norm_num
private lemma pr51 : Nat.Prime 281 := by norm_num
private lemma pr52 : Nat.Prime 293 := by norm_num
private lemma pr53 : Nat.Prime 307 := by norm_num
private lemma pr54 : Nat.Prime 311 := by norm_num
private lemma pr55 : Nat.Prime 317 := by norm_num
private lemma pr56 : Nat.Prime 331 := by norm_num
private lemma pr57 : Nat.Prime 337 := by norm_num
private lemma pr58 : Nat.Prime 349 := by norm_num
private lemma pr59 : Nat.Prime 353 := by norm_num
private lemma pr60 : Nat.Prime 373 := by norm_num
private lemma pr61 : Nat.Prime 397 := by norm_num
private lemma pr62 : Nat.Prime 409 := by norm_num
private lemma pr63 : Nat.Prime 433 := by norm_num
private lemma pr64 : Nat.Prime 439 := by norm_num
private lemma pr65 : Nat.Prime 449 := by norm_num
private lemma pr66 : Nat.Prime 461 := by norm_num
private lemma pr67 : Nat.Prime 479 := by norm_num
private lemma pr68 : Nat.Prime 487 := by norm_num
private lemma pr69 : Nat.Prime 499 := by norm_num
private lemma pr70 : Nat.Prime 509 := by norm_num
private lemma pr71 : Nat.Prime 521 := by norm_num
private lemma pr72 : Nat.Prime 541 := by norm_num
private lemma pr73 : Nat.Prime 569 := by norm_num
private lemma pr74 : Nat.Prime 577 := by norm_num
private lemma pr75 : Nat.Prime 593 := by norm_num
private lemma pr76 : Nat.Prime 601 := by norm_num
private lemma pr77 : Nat.Prime 613 := by norm_num
private lemma pr78 : Nat.Prime 617 := by norm_num
private lemma pr79 : Nat.Prime 619 := by norm_num
private lemma pr80 : Nat.Prime 653 := by norm_num
private lemma pr81 : Nat.Prime 661 := by norm_num
private lemma pr82 : Nat.Prime 673 := by norm_num
private lemma pr83 : Nat.Prime 683 := by norm_num
private lemma pr84 : Nat.Prime 709 := by norm_num
private lemma pr85 : Nat.Prime 743 := by norm_num
private lemma pr86 : Nat.Prime 761 := by norm_num
private lemma pr87 : Nat.Prime 769 := by norm_num
private lemma pr88 : Nat.Prime 797 := by norm_num
private lemma pr89 : Nat.Prime 821 := by norm_num
private lemma pr90 : Nat.Prime 829 := by norm_num
private lemma pr91 : Nat.Prime 857 := by norm_num
private lemma pr92 : Nat.Prime 881 := by norm_num
private lemma pr93 : Nat.Prime 883 := by norm_num
private lemma pr94 : Nat.Prime 937 := by norm_num
private lemma pr95 : Nat.Prime 1009 := by norm_num
private lemma pr96 : Nat.Prime 1033 := by norm_num
private lemma pr97 : Nat.Prime 1087 := by norm_num
private lemma pr98 : Nat.Prime 1093 := by norm_num
private lemma pr99 : Nat.Prime 1097 := by norm_num
private lemma pr100 : Nat.Prime 1109 := by norm_num
private lemma pr101 : Nat.Prime 1117 := by norm_num
private lemma pr102 : Nat.Prime 1129 := by norm_num
private lemma pr103 : Nat.Prime 1163 := by norm_num
private lemma pr104 : Nat.Prime 1171 := by norm_num
private lemma pr105 : Nat.Prime 1181 := by norm_num
private lemma pr106 : Nat.Prime 1229 :=
  certify 2 11 [(2,2),(307,1)] (consP pr0 (consP pr53 nilP)) (by decide +kernel)
private lemma pr107 : Nat.Prime 1231 :=
  certify 3 11 [(2,1),(3,1),(5,1),(41,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr12 nilP)))) (by decide +kernel)
private lemma pr108 : Nat.Prime 1277 :=
  certify 2 11 [(2,2),(11,1),(29,1)] (consP pr0 (consP pr4 (consP pr9 nilP))) (by decide +kernel)
private lemma pr109 : Nat.Prime 1289 :=
  certify 6 11 [(2,3),(7,1),(23,1)] (consP pr0 (consP pr3 (consP pr8 nilP))) (by decide +kernel)
private lemma pr110 : Nat.Prime 1297 :=
  certify 10 11 [(2,4),(3,4)] (consP pr0 (consP pr1 nilP)) (by decide +kernel)
private lemma pr111 : Nat.Prime 1301 :=
  certify 2 11 [(2,2),(5,2),(13,1)] (consP pr0 (consP pr2 (consP pr5 nilP))) (by decide +kernel)
private lemma pr112 : Nat.Prime 1307 :=
  certify 2 11 [(2,1),(653,1)] (consP pr0 (consP pr80 nilP)) (by decide +kernel)
private lemma pr113 : Nat.Prime 1321 :=
  certify 13 11 [(2,3),(3,1),(5,1),(11,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr4 nilP)))) (by decide +kernel)
private lemma pr114 : Nat.Prime 1367 :=
  certify 5 11 [(2,1),(683,1)] (consP pr0 (consP pr83 nilP)) (by decide +kernel)
private lemma pr115 : Nat.Prime 1409 :=
  certify 3 11 [(2,7),(11,1)] (consP pr0 (consP pr4 nilP)) (by decide +kernel)
private lemma pr116 : Nat.Prime 1429 :=
  certify 6 11 [(2,2),(3,1),(7,1),(17,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr6 nilP)))) (by decide +kernel)
private lemma pr117 : Nat.Prime 1451 :=
  certify 2 11 [(2,1),(5,2),(29,1)] (consP pr0 (consP pr2 (consP pr9 nilP))) (by decide +kernel)
private lemma pr118 : Nat.Prime 1481 :=
  certify 3 11 [(2,3),(5,1),(37,1)] (consP pr0 (consP pr2 (consP pr11 nilP))) (by decide +kernel)
private lemma pr119 : Nat.Prime 1511 :=
  certify 11 11 [(2,1),(5,1),(151,1)] (consP pr0 (consP pr2 (consP pr32 nilP))) (by decide +kernel)
private lemma pr120 : Nat.Prime 1553 :=
  certify 3 11 [(2,4),(97,1)] (consP pr0 (consP pr24 nilP)) (by decide +kernel)
private lemma pr121 : Nat.Prime 1567 :=
  certify 3 11 [(2,1),(3,3),(29,1)] (consP pr0 (consP pr1 (consP pr9 nilP))) (by decide +kernel)
private lemma pr122 : Nat.Prime 1597 :=
  certify 11 11 [(2,2),(3,1),(7,1),(19,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr7 nilP)))) (by decide +kernel)
private lemma pr123 : Nat.Prime 1609 :=
  certify 7 11 [(2,3),(3,1),(67,1)] (consP pr0 (consP pr1 (consP pr18 nilP))) (by decide +kernel)
private lemma pr124 : Nat.Prime 1697 :=
  certify 3 11 [(2,5),(53,1)] (consP pr0 (consP pr15 nilP)) (by decide +kernel)
private lemma pr125 : Nat.Prime 1709 :=
  certify 3 11 [(2,2),(7,1),(61,1)] (consP pr0 (consP pr3 (consP pr17 nilP))) (by decide +kernel)
private lemma pr126 : Nat.Prime 1733 :=
  certify 2 11 [(2,2),(433,1)] (consP pr0 (consP pr63 nilP)) (by decide +kernel)
private lemma pr127 : Nat.Prime 1759 :=
  certify 6 11 [(2,1),(3,1),(293,1)] (consP pr0 (consP pr1 (consP pr52 nilP))) (by decide +kernel)
private lemma pr128 : Nat.Prime 1777 :=
  certify 5 11 [(2,4),(3,1),(37,1)] (consP pr0 (consP pr1 (consP pr11 nilP))) (by decide +kernel)
private lemma pr129 : Nat.Prime 1789 :=
  certify 6 11 [(2,2),(3,1),(149,1)] (consP pr0 (consP pr1 (consP pr31 nilP))) (by decide +kernel)
private lemma pr130 : Nat.Prime 1861 :=
  certify 2 11 [(2,2),(3,1),(5,1),(31,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr10 nilP)))) (by decide +kernel)
private lemma pr131 : Nat.Prime 1889 :=
  certify 3 11 [(2,5),(59,1)] (consP pr0 (consP pr16 nilP)) (by decide +kernel)
private lemma pr132 : Nat.Prime 1913 :=
  certify 3 11 [(2,3),(239,1)] (consP pr0 (consP pr44 nilP)) (by decide +kernel)
private lemma pr133 : Nat.Prime 1949 :=
  certify 2 11 [(2,2),(487,1)] (consP pr0 (consP pr68 nilP)) (by decide +kernel)
private lemma pr134 : Nat.Prime 1997 :=
  certify 2 11 [(2,2),(499,1)] (consP pr0 (consP pr69 nilP)) (by decide +kernel)
private lemma pr135 : Nat.Prime 2029 :=
  certify 2 11 [(2,2),(3,1),(13,2)] (consP pr0 (consP pr1 (consP pr5 nilP))) (by decide +kernel)
private lemma pr136 : Nat.Prime 2129 :=
  certify 3 12 [(2,4),(7,1),(19,1)] (consP pr0 (consP pr3 (consP pr7 nilP))) (by decide +kernel)
private lemma pr137 : Nat.Prime 2143 :=
  certify 3 12 [(2,1),(3,2),(7,1),(17,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr6 nilP)))) (by decide +kernel)
private lemma pr138 : Nat.Prime 2269 :=
  certify 2 12 [(2,2),(3,4),(7,1)] (consP pr0 (consP pr1 (consP pr3 nilP))) (by decide +kernel)
private lemma pr139 : Nat.Prime 2309 :=
  certify 2 12 [(2,2),(577,1)] (consP pr0 (consP pr74 nilP)) (by decide +kernel)
private lemma pr140 : Nat.Prime 2333 :=
  certify 2 12 [(2,2),(11,1),(53,1)] (consP pr0 (consP pr4 (consP pr15 nilP))) (by decide +kernel)
private lemma pr141 : Nat.Prime 2371 :=
  certify 2 12 [(2,1),(3,1),(5,1),(79,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr21 nilP)))) (by decide +kernel)
private lemma pr142 : Nat.Prime 2437 :=
  certify 2 12 [(2,2),(3,1),(7,1),(29,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr9 nilP)))) (by decide +kernel)
private lemma pr143 : Nat.Prime 2609 :=
  certify 3 12 [(2,4),(163,1)] (consP pr0 (consP pr34 nilP)) (by decide +kernel)
private lemma pr144 : Nat.Prime 2647 :=
  certify 3 12 [(2,1),(3,3),(7,2)] (consP pr0 (consP pr1 (consP pr3 nilP))) (by decide +kernel)
private lemma pr145 : Nat.Prime 2693 :=
  certify 2 12 [(2,2),(673,1)] (consP pr0 (consP pr82 nilP)) (by decide +kernel)
private lemma pr146 : Nat.Prime 2699 :=
  certify 2 12 [(2,1),(19,1),(71,1)] (consP pr0 (consP pr7 (consP pr19 nilP))) (by decide +kernel)
private lemma pr147 : Nat.Prime 2729 :=
  certify 3 12 [(2,3),(11,1),(31,1)] (consP pr0 (consP pr4 (consP pr10 nilP))) (by decide +kernel)
private lemma pr148 : Nat.Prime 2753 :=
  certify 3 12 [(2,6),(43,1)] (consP pr0 (consP pr13 nilP)) (by decide +kernel)
private lemma pr149 : Nat.Prime 3041 :=
  certify 3 12 [(2,5),(5,1),(19,1)] (consP pr0 (consP pr2 (consP pr7 nilP))) (by decide +kernel)
private lemma pr150 : Nat.Prime 3067 :=
  certify 2 12 [(2,1),(3,1),(7,1),(73,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr20 nilP)))) (by decide +kernel)
private lemma pr151 : Nat.Prime 3137 :=
  certify 3 12 [(2,6),(7,2)] (consP pr0 (consP pr3 nilP)) (by decide +kernel)
private lemma pr152 : Nat.Prime 3221 :=
  certify 10 12 [(2,2),(5,1),(7,1),(23,1)] (consP pr0 (consP pr2 (consP pr3 (consP pr8 nilP)))) (by decide +kernel)
private lemma pr153 : Nat.Prime 3329 :=
  certify 3 12 [(2,8),(13,1)] (consP pr0 (consP pr5 nilP)) (by decide +kernel)
private lemma pr154 : Nat.Prime 3457 :=
  certify 7 12 [(2,7),(3,3)] (consP pr0 (consP pr1 nilP)) (by decide +kernel)
private lemma pr155 : Nat.Prime 3499 :=
  certify 2 12 [(2,1),(3,1),(11,1),(53,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr15 nilP)))) (by decide +kernel)
private lemma pr156 : Nat.Prime 3539 :=
  certify 2 12 [(2,1),(29,1),(61,1)] (consP pr0 (consP pr9 (consP pr17 nilP))) (by decide +kernel)
private lemma pr157 : Nat.Prime 3617 :=
  certify 3 12 [(2,5),(113,1)] (consP pr0 (consP pr29 nilP)) (by decide +kernel)
private lemma pr158 : Nat.Prime 3761 :=
  certify 3 12 [(2,4),(5,1),(47,1)] (consP pr0 (consP pr2 (consP pr14 nilP))) (by decide +kernel)
private lemma pr159 : Nat.Prime 3833 :=
  certify 3 12 [(2,3),(479,1)] (consP pr0 (consP pr67 nilP)) (by decide +kernel)
private lemma pr160 : Nat.Prime 3853 :=
  certify 2 12 [(2,2),(3,2),(107,1)] (consP pr0 (consP pr1 (consP pr27 nilP))) (by decide +kernel)
private lemma pr161 : Nat.Prime 4201 :=
  certify 11 13 [(2,3),(3,1),(5,2),(7,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr3 nilP)))) (by decide +kernel)
private lemma pr162 : Nat.Prime 4229 :=
  certify 2 13 [(2,2),(7,1),(151,1)] (consP pr0 (consP pr3 (consP pr32 nilP))) (by decide +kernel)
private lemma pr163 : Nat.Prime 4261 :=
  certify 2 13 [(2,2),(3,1),(5,1),(71,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr19 nilP)))) (by decide +kernel)
private lemma pr164 : Nat.Prime 4349 :=
  certify 2 13 [(2,2),(1087,1)] (consP pr0 (consP pr97 nilP)) (by decide +kernel)
private lemma pr165 : Nat.Prime 4969 :=
  certify 11 13 [(2,3),(3,3),(23,1)] (consP pr0 (consP pr1 (consP pr8 nilP))) (by decide +kernel)
private lemma pr166 : Nat.Prime 5189 :=
  certify 2 13 [(2,2),(1297,1)] (consP pr0 (consP pr110 nilP)) (by decide +kernel)
private lemma pr167 : Nat.Prime 5387 :=
  certify 2 13 [(2,1),(2693,1)] (consP pr0 (consP pr145 nilP)) (by decide +kernel)
private lemma pr168 : Nat.Prime 5393 :=
  certify 3 13 [(2,4),(337,1)] (consP pr0 (consP pr57 nilP)) (by decide +kernel)
private lemma pr169 : Nat.Prime 5657 :=
  certify 3 13 [(2,3),(7,1),(101,1)] (consP pr0 (consP pr3 (consP pr25 nilP))) (by decide +kernel)
private lemma pr170 : Nat.Prime 5897 :=
  certify 3 13 [(2,3),(11,1),(67,1)] (consP pr0 (consP pr4 (consP pr18 nilP))) (by decide +kernel)
private lemma pr171 : Nat.Prime 6221 :=
  certify 3 13 [(2,2),(5,1),(311,1)] (consP pr0 (consP pr2 (consP pr54 nilP))) (by decide +kernel)
private lemma pr172 : Nat.Prime 6269 :=
  certify 2 13 [(2,2),(1567,1)] (consP pr0 (consP pr121 nilP)) (by decide +kernel)
private lemma pr173 : Nat.Prime 6329 :=
  certify 3 13 [(2,3),(7,1),(113,1)] (consP pr0 (consP pr3 (consP pr29 nilP))) (by decide +kernel)
private lemma pr174 : Nat.Prime 6389 :=
  certify 2 13 [(2,2),(1597,1)] (consP pr0 (consP pr122 nilP)) (by decide +kernel)
private lemma pr175 : Nat.Prime 7297 :=
  certify 5 13 [(2,7),(3,1),(19,1)] (consP pr0 (consP pr1 (consP pr7 nilP))) (by decide +kernel)
private lemma pr176 : Nat.Prime 7417 :=
  certify 5 13 [(2,3),(3,2),(103,1)] (consP pr0 (consP pr1 (consP pr26 nilP))) (by decide +kernel)
private lemma pr177 : Nat.Prime 7589 :=
  certify 2 13 [(2,2),(7,1),(271,1)] (consP pr0 (consP pr3 (consP pr49 nilP))) (by decide +kernel)
private lemma pr178 : Nat.Prime 7649 :=
  certify 3 13 [(2,5),(239,1)] (consP pr0 (consP pr44 nilP)) (by decide +kernel)
private lemma pr179 : Nat.Prime 8311 :=
  certify 3 14 [(2,1),(3,1),(5,1),(277,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr50 nilP)))) (by decide +kernel)
private lemma pr180 : Nat.Prime 8669 :=
  certify 2 14 [(2,2),(11,1),(197,1)] (consP pr0 (consP pr4 (consP pr38 nilP))) (by decide +kernel)
private lemma pr181 : Nat.Prime 8969 :=
  certify 3 14 [(2,3),(19,1),(59,1)] (consP pr0 (consP pr7 (consP pr16 nilP))) (by decide +kernel)
private lemma pr182 : Nat.Prime 9221 :=
  certify 2 14 [(2,2),(5,1),(461,1)] (consP pr0 (consP pr2 (consP pr66 nilP))) (by decide +kernel)
private lemma pr183 : Nat.Prime 9749 :=
  certify 2 14 [(2,2),(2437,1)] (consP pr0 (consP pr142 nilP)) (by decide +kernel)
private lemma pr184 : Nat.Prime 10313 :=
  certify 3 14 [(2,3),(1289,1)] (consP pr0 (consP pr109 nilP)) (by decide +kernel)
private lemma pr185 : Nat.Prime 10457 :=
  certify 3 14 [(2,3),(1307,1)] (consP pr0 (consP pr112 nilP)) (by decide +kernel)
private lemma pr186 : Nat.Prime 10589 :=
  certify 2 14 [(2,2),(2647,1)] (consP pr0 (consP pr144 nilP)) (by decide +kernel)
private lemma pr187 : Nat.Prime 12097 :=
  certify 5 14 [(2,6),(3,3),(7,1)] (consP pr0 (consP pr1 (consP pr3 nilP))) (by decide +kernel)
private lemma pr188 : Nat.Prime 12109 :=
  certify 6 14 [(2,2),(3,1),(1009,1)] (consP pr0 (consP pr1 (consP pr95 nilP))) (by decide +kernel)
private lemma pr189 : Nat.Prime 12269 :=
  certify 2 14 [(2,2),(3067,1)] (consP pr0 (consP pr150 nilP)) (by decide +kernel)
private lemma pr190 : Nat.Prime 12539 :=
  certify 2 14 [(2,1),(6269,1)] (consP pr0 (consP pr172 nilP)) (by decide +kernel)
private lemma pr191 : Nat.Prime 12659 :=
  certify 2 14 [(2,1),(6329,1)] (consP pr0 (consP pr173 nilP)) (by decide +kernel)
private lemma pr192 : Nat.Prime 13099 :=
  certify 3 14 [(2,1),(3,1),(37,1),(59,1)] (consP pr0 (consP pr1 (consP pr11 (consP pr16 nilP)))) (by decide +kernel)
private lemma pr193 : Nat.Prime 13267 :=
  certify 3 14 [(2,1),(3,2),(11,1),(67,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr18 nilP)))) (by decide +kernel)
private lemma pr194 : Nat.Prime 13487 :=
  certify 5 14 [(2,1),(11,1),(613,1)] (consP pr0 (consP pr4 (consP pr77 nilP))) (by decide +kernel)
private lemma pr195 : Nat.Prime 13619 :=
  certify 2 14 [(2,1),(11,1),(619,1)] (consP pr0 (consP pr4 (consP pr79 nilP))) (by decide +kernel)
private lemma pr196 : Nat.Prime 13997 :=
  certify 2 14 [(2,2),(3499,1)] (consP pr0 (consP pr155 nilP)) (by decide +kernel)
private lemma pr197 : Nat.Prime 14449 :=
  certify 22 14 [(2,4),(3,1),(7,1),(43,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr13 nilP)))) (by decide +kernel)
private lemma pr198 : Nat.Prime 15053 :=
  certify 2 14 [(2,2),(53,1),(71,1)] (consP pr0 (consP pr15 (consP pr19 nilP))) (by decide +kernel)
private lemma pr199 : Nat.Prime 15149 :=
  certify 2 14 [(2,2),(7,1),(541,1)] (consP pr0 (consP pr3 (consP pr72 nilP))) (by decide +kernel)
private lemma pr200 : Nat.Prime 15329 :=
  certify 3 14 [(2,5),(479,1)] (consP pr0 (consP pr67 nilP)) (by decide +kernel)
private lemma pr201 : Nat.Prime 15581 :=
  certify 2 14 [(2,2),(5,1),(19,1),(41,1)] (consP pr0 (consP pr2 (consP pr7 (consP pr12 nilP)))) (by decide +kernel)
private lemma pr202 : Nat.Prime 15809 :=
  certify 3 14 [(2,6),(13,1),(19,1)] (consP pr0 (consP pr5 (consP pr7 nilP))) (by decide +kernel)
private lemma pr203 : Nat.Prime 18133 :=
  certify 5 15 [(2,2),(3,1),(1511,1)] (consP pr0 (consP pr1 (consP pr119 nilP))) (by decide +kernel)
private lemma pr204 : Nat.Prime 18257 :=
  certify 5 15 [(2,4),(7,1),(163,1)] (consP pr0 (consP pr3 (consP pr34 nilP))) (by decide +kernel)
private lemma pr205 : Nat.Prime 18329 :=
  certify 3 15 [(2,3),(29,1),(79,1)] (consP pr0 (consP pr9 (consP pr21 nilP))) (by decide +kernel)
private lemma pr206 : Nat.Prime 18461 :=
  certify 2 15 [(2,2),(5,1),(13,1),(71,1)] (consP pr0 (consP pr2 (consP pr5 (consP pr19 nilP)))) (by decide +kernel)
private lemma pr207 : Nat.Prime 19031 :=
  certify 11 15 [(2,1),(5,1),(11,1),(173,1)] (consP pr0 (consP pr2 (consP pr4 (consP pr35 nilP)))) (by decide +kernel)
private lemma pr208 : Nat.Prime 19553 :=
  certify 3 15 [(2,5),(13,1),(47,1)] (consP pr0 (consP pr5 (consP pr14 nilP))) (by decide +kernel)
private lemma pr209 : Nat.Prime 19801 :=
  certify 13 15 [(2,3),(3,2),(5,2),(11,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr4 nilP)))) (by decide +kernel)
private lemma pr210 : Nat.Prime 20749 :=
  certify 2 15 [(2,2),(3,1),(7,1),(13,1),(19,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr5 (consP pr7 nilP))))) (by decide +kernel)
private lemma pr211 : Nat.Prime 21517 :=
  certify 5 15 [(2,2),(3,1),(11,1),(163,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr34 nilP)))) (by decide +kernel)
private lemma pr212 : Nat.Prime 22573 :=
  certify 6 15 [(2,2),(3,3),(11,1),(19,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr7 nilP)))) (by decide +kernel)
private lemma pr213 : Nat.Prime 25097 :=
  certify 3 15 [(2,3),(3137,1)] (consP pr0 (consP pr151 nilP)) (by decide +kernel)
private lemma pr214 : Nat.Prime 27239 :=
  certify 7 15 [(2,1),(13619,1)] (consP pr0 (consP pr195 nilP)) (by decide +kernel)
private lemma pr215 : Nat.Prime 27397 :=
  certify 2 15 [(2,2),(3,2),(761,1)] (consP pr0 (consP pr1 (consP pr86 nilP))) (by decide +kernel)
private lemma pr216 : Nat.Prime 29021 :=
  certify 2 15 [(2,2),(5,1),(1451,1)] (consP pr0 (consP pr2 (consP pr117 nilP))) (by decide +kernel)
private lemma pr217 : Nat.Prime 29717 :=
  certify 2 15 [(2,2),(17,1),(19,1),(23,1)] (consP pr0 (consP pr6 (consP pr7 (consP pr8 nilP)))) (by decide +kernel)
private lemma pr218 : Nat.Prime 31189 :=
  certify 13 15 [(2,2),(3,1),(23,1),(113,1)] (consP pr0 (consP pr1 (consP pr8 (consP pr29 nilP)))) (by decide +kernel)
private lemma pr219 : Nat.Prime 32941 :=
  certify 2 16 [(2,2),(3,3),(5,1),(61,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr17 nilP)))) (by decide +kernel)
private lemma pr220 : Nat.Prime 34781 :=
  certify 2 16 [(2,2),(5,1),(37,1),(47,1)] (consP pr0 (consP pr2 (consP pr11 (consP pr14 nilP)))) (by decide +kernel)
private lemma pr221 : Nat.Prime 36931 :=
  certify 2 16 [(2,1),(3,1),(5,1),(1231,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr107 nilP)))) (by decide +kernel)
private lemma pr222 : Nat.Prime 38069 :=
  certify 2 16 [(2,2),(31,1),(307,1)] (consP pr0 (consP pr10 (consP pr53 nilP))) (by decide +kernel)
private lemma pr223 : Nat.Prime 39107 :=
  certify 2 16 [(2,1),(19553,1)] (consP pr0 (consP pr208 nilP)) (by decide +kernel)
private lemma pr224 : Nat.Prime 39631 :=
  certify 3 16 [(2,1),(3,1),(5,1),(1321,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr113 nilP)))) (by decide +kernel)
private lemma pr225 : Nat.Prime 42649 :=
  certify 11 16 [(2,3),(3,1),(1777,1)] (consP pr0 (consP pr1 (consP pr128 nilP))) (by decide +kernel)
private lemma pr226 : Nat.Prime 43961 :=
  certify 6 16 [(2,3),(5,1),(7,1),(157,1)] (consP pr0 (consP pr2 (consP pr3 (consP pr33 nilP)))) (by decide +kernel)
private lemma pr227 : Nat.Prime 46687 :=
  certify 3 16 [(2,1),(3,1),(31,1),(251,1)] (consP pr0 (consP pr1 (consP pr10 (consP pr46 nilP)))) (by decide +kernel)
private lemma pr228 : Nat.Prime 47147 :=
  certify 2 16 [(2,1),(11,1),(2143,1)] (consP pr0 (consP pr4 (consP pr137 nilP))) (by decide +kernel)
private lemma pr229 : Nat.Prime 53069 :=
  certify 2 16 [(2,2),(13267,1)] (consP pr0 (consP pr193 nilP)) (by decide +kernel)
private lemma pr230 : Nat.Prime 56209 :=
  certify 7 16 [(2,4),(3,1),(1171,1)] (consP pr0 (consP pr1 (consP pr104 nilP))) (by decide +kernel)
private lemma pr231 : Nat.Prime 57901 :=
  certify 2 16 [(2,2),(3,1),(5,2),(193,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr37 nilP)))) (by decide +kernel)
private lemma pr232 : Nat.Prime 60821 :=
  certify 2 16 [(2,2),(5,1),(3041,1)] (consP pr0 (consP pr2 (consP pr149 nilP))) (by decide +kernel)
private lemma pr233 : Nat.Prime 60859 :=
  certify 3 16 [(2,1),(3,3),(7,2),(23,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr8 nilP)))) (by decide +kernel)
private lemma pr234 : Nat.Prime 65617 :=
  certify 13 17 [(2,4),(3,1),(1367,1)] (consP pr0 (consP pr1 (consP pr114 nilP))) (by decide +kernel)
private lemma pr235 : Nat.Prime 72533 :=
  certify 2 17 [(2,2),(18133,1)] (consP pr0 (consP pr203 nilP)) (by decide +kernel)
private lemma pr236 : Nat.Prime 73721 :=
  certify 6 17 [(2,3),(5,1),(19,1),(97,1)] (consP pr0 (consP pr2 (consP pr7 (consP pr24 nilP)))) (by decide +kernel)
private lemma pr237 : Nat.Prime 73877 :=
  certify 2 17 [(2,2),(11,1),(23,1),(73,1)] (consP pr0 (consP pr4 (consP pr8 (consP pr20 nilP)))) (by decide +kernel)
private lemma pr238 : Nat.Prime 78241 :=
  certify 19 17 [(2,5),(3,1),(5,1),(163,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr34 nilP)))) (by decide +kernel)
private lemma pr239 : Nat.Prime 84737 :=
  certify 3 17 [(2,8),(331,1)] (consP pr0 (consP pr56 nilP)) (by decide +kernel)
private lemma pr240 : Nat.Prime 86069 :=
  certify 2 17 [(2,2),(21517,1)] (consP pr0 (consP pr211 nilP)) (by decide +kernel)
private lemma pr241 : Nat.Prime 92801 :=
  certify 3 17 [(2,7),(5,2),(29,1)] (consP pr0 (consP pr2 (consP pr9 nilP))) (by decide +kernel)
private lemma pr242 : Nat.Prime 100313 :=
  certify 3 17 [(2,3),(12539,1)] (consP pr0 (consP pr190 nilP)) (by decide +kernel)
private lemma pr243 : Nat.Prime 107897 :=
  certify 3 17 [(2,3),(13487,1)] (consP pr0 (consP pr194 nilP)) (by decide +kernel)
private lemma pr244 : Nat.Prime 109589 :=
  certify 2 17 [(2,2),(27397,1)] (consP pr0 (consP pr215 nilP)) (by decide +kernel)
private lemma pr245 : Nat.Prime 111043 :=
  certify 2 17 [(2,1),(3,2),(31,1),(199,1)] (consP pr0 (consP pr1 (consP pr10 (consP pr39 nilP)))) (by decide +kernel)
private lemma pr246 : Nat.Prime 134129 :=
  certify 3 18 [(2,4),(83,1),(101,1)] (consP pr0 (consP pr22 (consP pr25 nilP))) (by decide +kernel)
private lemma pr247 : Nat.Prime 134909 :=
  certify 2 18 [(2,2),(29,1),(1163,1)] (consP pr0 (consP pr9 (consP pr103 nilP))) (by decide +kernel)
private lemma pr248 : Nat.Prime 141277 :=
  certify 2 18 [(2,2),(3,1),(61,1),(193,1)] (consP pr0 (consP pr1 (consP pr17 (consP pr37 nilP)))) (by decide +kernel)
private lemma pr249 : Nat.Prime 152249 :=
  certify 3 18 [(2,3),(19031,1)] (consP pr0 (consP pr207 nilP)) (by decide +kernel)
private lemma pr250 : Nat.Prime 155717 :=
  certify 2 18 [(2,2),(11,1),(3539,1)] (consP pr0 (consP pr4 (consP pr156 nilP))) (by decide +kernel)
private lemma pr251 : Nat.Prime 183949 :=
  certify 6 18 [(2,2),(3,1),(15329,1)] (consP pr0 (consP pr1 (consP pr200 nilP))) (by decide +kernel)
private lemma pr252 : Nat.Prime 201449 :=
  certify 3 18 [(2,3),(13,2),(149,1)] (consP pr0 (consP pr5 (consP pr31 nilP))) (by decide +kernel)
private lemma pr253 : Nat.Prime 221587 :=
  certify 3 18 [(2,1),(3,1),(36931,1)] (consP pr0 (consP pr1 (consP pr221 nilP))) (by decide +kernel)
private lemma pr254 : Nat.Prime 247609 :=
  certify 13 18 [(2,3),(3,2),(19,1),(181,1)] (consP pr0 (consP pr1 (consP pr7 (consP pr36 nilP)))) (by decide +kernel)
private lemma pr255 : Nat.Prime 250409 :=
  certify 3 18 [(2,3),(113,1),(277,1)] (consP pr0 (consP pr29 (consP pr50 nilP))) (by decide +kernel)
private lemma pr256 : Nat.Prime 251513 :=
  certify 3 18 [(2,3),(149,1),(211,1)] (consP pr0 (consP pr31 (consP pr40 nilP))) (by decide +kernel)
private lemma pr257 : Nat.Prime 256577 :=
  certify 3 18 [(2,6),(19,1),(211,1)] (consP pr0 (consP pr7 (consP pr40 nilP))) (by decide +kernel)
private lemma pr258 : Nat.Prime 277577 :=
  certify 5 19 [(2,3),(13,1),(17,1),(157,1)] (consP pr0 (consP pr5 (consP pr6 (consP pr33 nilP)))) (by decide +kernel)
private lemma pr259 : Nat.Prime 312857 :=
  certify 3 19 [(2,3),(39107,1)] (consP pr0 (consP pr223 nilP)) (by decide +kernel)
private lemma pr260 : Nat.Prime 332009 :=
  certify 3 19 [(2,3),(47,1),(883,1)] (consP pr0 (consP pr14 (consP pr93 nilP))) (by decide +kernel)
private lemma pr261 : Nat.Prime 348253 :=
  certify 2 19 [(2,2),(3,1),(29021,1)] (consP pr0 (consP pr1 (consP pr216 nilP))) (by decide +kernel)
private lemma pr262 : Nat.Prime 398249 :=
  certify 3 19 [(2,3),(67,1),(743,1)] (consP pr0 (consP pr18 (consP pr85 nilP))) (by decide +kernel)
private lemma pr263 : Nat.Prime 405089 :=
  certify 3 19 [(2,5),(12659,1)] (consP pr0 (consP pr191 nilP)) (by decide +kernel)
private lemma pr264 : Nat.Prime 435623 :=
  certify 5 19 [(2,1),(11,1),(19801,1)] (consP pr0 (consP pr4 (consP pr209 nilP))) (by decide +kernel)
private lemma pr265 : Nat.Prime 544781 :=
  certify 2 20 [(2,2),(5,1),(27239,1)] (consP pr0 (consP pr2 (consP pr214 nilP))) (by decide +kernel)
private lemma pr266 : Nat.Prime 565109 :=
  certify 2 20 [(2,2),(141277,1)] (consP pr0 (consP pr248 nilP)) (by decide +kernel)
private lemma pr267 : Nat.Prime 608591 :=
  certify 7 20 [(2,1),(5,1),(60859,1)] (consP pr0 (consP pr2 (consP pr233 nilP))) (by decide +kernel)
private lemma pr268 : Nat.Prime 684053 :=
  certify 2 20 [(2,2),(29,1),(5897,1)] (consP pr0 (consP pr9 (consP pr170 nilP))) (by decide +kernel)
private lemma pr269 : Nat.Prime 686449 :=
  certify 17 20 [(2,4),(3,3),(7,1),(227,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr41 nilP)))) (by decide +kernel)
private lemma pr270 : Nat.Prime 701741 :=
  certify 10 20 [(2,2),(5,1),(13,1),(2699,1)] (consP pr0 (consP pr2 (consP pr5 (consP pr146 nilP)))) (by decide +kernel)
private lemma pr271 : Nat.Prime 767521 :=
  certify 7 20 [(2,5),(3,2),(5,1),(13,1),(41,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr5 (consP pr12 nilP))))) (by decide +kernel)
private lemma pr272 : Nat.Prime 784097 :=
  certify 3 20 [(2,5),(107,1),(229,1)] (consP pr0 (consP pr27 (consP pr42 nilP))) (by decide +kernel)
private lemma pr273 : Nat.Prime 795149 :=
  certify 2 20 [(2,2),(137,1),(1451,1)] (consP pr0 (consP pr30 (consP pr117 nilP))) (by decide +kernel)
private lemma pr274 : Nat.Prime 812393 :=
  certify 3 20 [(2,3),(7,1),(89,1),(163,1)] (consP pr0 (consP pr3 (consP pr23 (consP pr34 nilP)))) (by decide +kernel)
private lemma pr275 : Nat.Prime 886349 :=
  certify 2 20 [(2,2),(221587,1)] (consP pr0 (consP pr253 nilP)) (by decide +kernel)
private lemma pr276 : Nat.Prime 962627 :=
  certify 2 20 [(2,1),(7,1),(29,1),(2371,1)] (consP pr0 (consP pr3 (consP pr9 (consP pr141 nilP)))) (by decide +kernel)
private lemma pr277 : Nat.Prime 1137341 :=
  certify 2 21 [(2,2),(5,1),(19,1),(41,1),(73,1)] (consP pr0 (consP pr2 (consP pr7 (consP pr12 (consP pr20 nilP))))) (by decide +kernel)
private lemma pr278 : Nat.Prime 1618909 :=
  certify 2 21 [(2,2),(3,1),(134909,1)] (consP pr0 (consP pr1 (consP pr247 nilP))) (by decide +kernel)
private lemma pr279 : Nat.Prime 1728689 :=
  certify 3 21 [(2,4),(13,1),(8311,1)] (consP pr0 (consP pr5 (consP pr179 nilP))) (by decide +kernel)
private lemma pr280 : Nat.Prime 2019401 :=
  certify 3 21 [(2,3),(5,2),(23,1),(439,1)] (consP pr0 (consP pr2 (consP pr8 (consP pr64 nilP)))) (by decide +kernel)
private lemma pr281 : Nat.Prime 2448529 :=
  certify 13 22 [(2,4),(3,1),(29,1),(1759,1)] (consP pr0 (consP pr1 (consP pr9 (consP pr127 nilP)))) (by decide +kernel)
private lemma pr282 : Nat.Prime 3487529 :=
  certify 3 22 [(2,3),(11,1),(39631,1)] (consP pr0 (consP pr4 (consP pr224 nilP))) (by decide +kernel)
private lemma pr283 : Nat.Prime 3997549 :=
  certify 2 22 [(2,2),(3,2),(111043,1)] (consP pr0 (consP pr1 (consP pr245 nilP))) (by decide +kernel)
private lemma pr284 : Nat.Prime 4108457 :=
  certify 3 22 [(2,3),(11,1),(46687,1)] (consP pr0 (consP pr4 (consP pr227 nilP))) (by decide +kernel)
private lemma pr285 : Nat.Prime 4296473 :=
  certify 3 23 [(2,3),(41,1),(13099,1)] (consP pr0 (consP pr12 (consP pr192 nilP))) (by decide +kernel)
private lemma pr286 : Nat.Prime 4868729 :=
  certify 3 23 [(2,3),(608591,1)] (consP pr0 (consP pr267 nilP)) (by decide +kernel)
private lemma pr287 : Nat.Prime 6317699 :=
  certify 2 23 [(2,1),(67,1),(47147,1)] (consP pr0 (consP pr18 (consP pr228 nilP))) (by decide +kernel)
private lemma pr288 : Nat.Prime 8097977 :=
  certify 3 23 [(2,3),(53,1),(71,1),(269,1)] (consP pr0 (consP pr15 (consP pr19 (consP pr48 nilP)))) (by decide +kernel)
private lemma pr289 : Nat.Prime 22272241 :=
  certify 7 25 [(2,4),(3,1),(5,1),(92801,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr241 nilP)))) (by decide +kernel)
private lemma pr290 : Nat.Prime 42355589 :=
  certify 2 26 [(2,2),(11,1),(962627,1)] (consP pr0 (consP pr4 (consP pr276 nilP))) (by decide +kernel)
private lemma pr291 : Nat.Prime 170703257 :=
  certify 3 28 [(2,3),(17,1),(233,1),(5387,1)] (consP pr0 (consP pr6 (consP pr43 (consP pr167 nilP)))) (by decide +kernel)
private lemma pr292 : Nat.Prime 365923321 :=
  certify 19 29 [(2,3),(3,1),(5,1),(7,1),(435623,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr3 (consP pr264 nilP))))) (by decide +kernel)
private lemma pr293 : Nat.Prime 429603533 :=
  certify 2 29 [(2,2),(17,1),(6317699,1)] (consP pr0 (consP pr6 (consP pr287 nilP))) (by decide +kernel)
private lemma pr294 : Nat.Prime 7832879892809 :=
  certify 3 43 [(2,3),(43961,1),(22272241,1)] (consP pr0 (consP pr226 (consP pr289 nilP))) (by decide +kernel)

/- For n through 100, use the m in Zhi-Wei Sun's table
https://oeis.org/A248189/b248189.txt. For the additional inputs the
witnesses were found by divisor-pair search or by sieving m along square roots of minus one times n
modulo small primes. Only existence is claimed. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block0 (n : ℕ) (hl : 16 ≤ n) (hu : n ≤ 20) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 26505 16
      (attachPower 1 pr5 (attachPower 1 pr20 (attachPower 1 pr73 (attachPower 1 pr111 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1554 17
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr20 (attachPower 1 pr70 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14 18
      (attachPower 3 pr0 (attachPower 1 pr2 (attachPower 1 pr5 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3 19
      (attachPower 1 pr0 (attachPower 1 pr2 (attachPower 1 pr11 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 243 20
      (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr48 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block1 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 40) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 1 21
      (attachPower 1 pr0 (attachPower 1 pr5 (attachPower 1 pr6 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 650 22
      (attachPower 3 pr0 (attachPower 1 pr11 (attachPower 1 pr116 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 108 23
      (attachPower 1 pr23 (attachPower 1 pr30 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1833 24
      (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr15 (attachPower 1 pr115 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 34542 25
      (attachPower 1 pr6 (attachPower 1 pr12 (attachPower 1 pr29 (attachPower 1 pr199 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 18 26
      (attachPower 3 pr0 (attachPower 3 pr2 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 68 27
      (attachPower 1 pr15 (attachPower 1 pr25 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 186 28
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr9 (attachPower 1 pr17 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 7252 29
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr71 (attachPower 1 pr120 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 39 30
      (attachPower 2 pr1 (attachPower 1 pr48 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 58 31
      (attachPower 2 pr2 (attachPower 1 pr35 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 736839 32
      (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr9 (attachPower 1 pr50 (attachPower 1 pr273 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1 33
      (attachPower 1 pr0 (attachPower 1 pr2 (attachPower 1 pr28 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3108 34
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr20 (attachPower 1 pr70 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 72 35
      (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr9 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 778 36
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr140 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 210 37
      (attachPower 1 pr12 (attachPower 1 pr100 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6 38
      (attachPower 3 pr0 (attachPower 1 pr2 (attachPower 1 pr11 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3 39
      (attachPower 1 pr0 (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr6 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4830 40
      (attachPower 2 pr0 (attachPower 3 pr2 (attachPower 1 pr9 (attachPower 1 pr123 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block2 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 60) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 267 41
      (attachPower 1 pr0 (attachPower 1 pr2 (attachPower 1 pr175 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2 42
      (attachPower 3 pr0 (attachPower 1 pr5 (attachPower 1 pr6 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 567 43
      (attachPower 1 pr0 (attachPower 1 pr48 (attachPower 1 pr76 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 5859 44
      (attachPower 1 pr6 (attachPower 1 pr280 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6640 45
      (attachPower 3 pr2 (attachPower 1 pr6 (attachPower 1 pr210 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6363 46
      (attachPower 1 pr2 (attachPower 1 pr288 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3178412 47
      (attachPower 1 pr160 (attachPower 1 pr186 (attachPower 1 pr254 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 155771 48
      (attachPower 1 pr2 (attachPower 1 pr24 (attachPower 1 pr60 (attachPower 1 pr246 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4964 49
      (attachPower 1 pr5 (attachPower 1 pr25 (attachPower 2 pr30 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 9 50
      (attachPower 1 pr9 (attachPower 1 pr23 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14012 51
      (attachPower 1 pr2 (attachPower 1 pr102 (attachPower 1 pr220 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 11214 52
      (attachPower 2 pr0 (attachPower 3 pr2 (attachPower 1 pr256 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 451530 53
      (attachPower 1 pr163 (attachPower 1 pr166 (attachPower 1 pr182 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 148 54
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr20 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3132 55
      (attachPower 1 pr143 (attachPower 1 pr158 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 97 56
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr37 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 66924 57
      (attachPower 2 pr1 (attachPower 2 pr2 (attachPower 1 pr11 (attachPower 1 pr43 (attachPower 1 pr139 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 31 58
      (attachPower 2 pr2 (attachPower 1 pr35 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 360 59
      (attachPower 1 pr5 (attachPower 1 pr9 (attachPower 1 pr59 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 7 60
      (attachPower 1 pr12 (attachPower 1 pr23 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block3 (n : ℕ) (hl : 61 ≤ n) (hu : n ≤ 80) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 43497 61
      (attachPower 1 pr0 (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr129 (attachPower 1 pr171 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 355 62
      (attachPower 1 pr17 (attachPower 1 pr136 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3 63
      (attachPower 1 pr0 (attachPower 2 pr1 (attachPower 1 pr5 (attachPower 1 pr6 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 5436147 64
      (attachPower 1 pr2 (attachPower 1 pr12 (attachPower 1 pr29 (attachPower 1 pr82 (attachPower 1 pr101 (attachPower 1 pr124 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 120 65
      (attachPower 3 pr2 (attachPower 1 pr31 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2 66
      (attachPower 3 pr0 (attachPower 1 pr2 (attachPower 1 pr28 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14 67
      (attachPower 1 pr2 (attachPower 1 pr94 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 27 68
      (attachPower 1 pr15 (attachPower 1 pr25 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 7960 69
      (attachPower 1 pr6 (attachPower 1 pr12 (attachPower 1 pr42 (attachPower 1 pr61 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 5277 70
      (attachPower 1 pr5 (attachPower 1 pr9 (attachPower 1 pr237 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1868650 71
      (attachPower 1 pr5 (attachPower 1 pr84 (attachPower 1 pr154 (attachPower 1 pr244 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1 72
      (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr17 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 13580 73
      (attachPower 1 pr6 (attachPower 1 pr37 (attachPower 1 pr230 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 27 74
      (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr20 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4046 75
      (attachPower 1 pr131 (attachPower 1 pr180 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 17883 76
      (attachPower 1 pr2 (attachPower 1 pr11 (attachPower 1 pr279 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 684 77
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr11 (attachPower 1 pr38 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6 78
      (attachPower 3 pr0 (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr6 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14 79
      (attachPower 1 pr12 (attachPower 1 pr33 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 9135 80
      (attachPower 3 pr2 (attachPower 1 pr58 (attachPower 1 pr132 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block4 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 100) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 8 81
      (attachPower 3 pr2 (attachPower 1 pr15 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 534 82
      (attachPower 3 pr0 (attachPower 1 pr2 (attachPower 1 pr175 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 27213165 83
      (attachPower 1 pr0 (attachPower 1 pr42 (attachPower 1 pr65 (attachPower 1 pr71 (attachPower 1 pr81 (attachPower 1 pr185 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 370 84
      (attachPower 2 pr0 (attachPower 1 pr6 (attachPower 1 pr9 (attachPower 1 pr20 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 108702 85
      (attachPower 2 pr5 (attachPower 1 pr28 (attachPower 1 pr43 (attachPower 1 pr148 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1134 86
      (attachPower 3 pr0 (attachPower 1 pr48 (attachPower 1 pr76 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6825 87
      (attachPower 1 pr0 (attachPower 2 pr1 (attachPower 1 pr6 (attachPower 1 pr249 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 21177 88
      (attachPower 1 pr6 (attachPower 1 pr116 (attachPower 1 pr206 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 11942874 89
      (attachPower 1 pr260 (attachPower 1 pr293 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 506 90
      (attachPower 3 pr0 (attachPower 1 pr30 (attachPower 1 pr45 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 5688 91
      (attachPower 3 pr2 (attachPower 1 pr6 (attachPower 1 pr24 (attachPower 1 pr33 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 21 92
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr30 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1 93
      (attachPower 1 pr0 (attachPower 2 pr2 (attachPower 1 pr35 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 77130 94
      (attachPower 3 pr0 (attachPower 1 pr36 (attachPower 1 pr284 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 792 95
      (attachPower 1 pr9 (attachPower 1 pr11 (attachPower 1 pr75 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 316975 96
      (attachPower 1 pr6 (attachPower 1 pr15 (attachPower 1 pr17 (attachPower 1 pr31 (attachPower 1 pr189 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 56 97
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr37 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4 98
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr11 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 215 99
      (attachPower 1 pr0 (attachPower 1 pr28 (attachPower 1 pr47 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 15162 100
      (attachPower 2 pr0 (attachPower 1 pr11 (attachPower 1 pr88 (attachPower 1 pr133 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block5 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 120) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 99573010 101
      (attachPower 1 pr204 (attachPower 1 pr250 (attachPower 1 pr282 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 10 102
      (attachPower 3 pr0 (attachPower 1 pr5 (attachPower 1 pr25 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 65640 103
      (attachPower 1 pr78 (attachPower 1 pr98 (attachPower 1 pr174 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3325 104
      (attachPower 1 pr11 (attachPower 1 pr58 (attachPower 1 pr91 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2 105
      (attachPower 1 pr12 (attachPower 1 pr48 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 903060 106
      (attachPower 2 pr0 (attachPower 1 pr163 (attachPower 1 pr166 (attachPower 1 pr182 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 834525 107
      (attachPower 1 pr0 (attachPower 1 pr9 (attachPower 1 pr176 (attachPower 1 pr278 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 7 108
      (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr15 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2723175 109
      (attachPower 1 pr0 (attachPower 1 pr11 (attachPower 1 pr251 (attachPower 1 pr265 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 35412 110
      (attachPower 2 pr0 (attachPower 1 pr43 (attachPower 1 pr75 (attachPower 1 pr138 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 31248 111
      (attachPower 2 pr1 (attachPower 2 pr2 (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr20 (attachPower 1 pr48 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14535 112
      (attachPower 1 pr5 (attachPower 1 pr11 (attachPower 1 pr25 (attachPower 1 pr164 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 202300 113
      (attachPower 1 pr5 (attachPower 1 pr102 (attachPower 1 pr123 (attachPower 1 pr126 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 490 114
      (attachPower 3 pr0 (attachPower 1 pr6 (attachPower 1 pr130 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 155246 115
      (attachPower 1 pr225 (attachPower 1 pr266 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1638 116
      (attachPower 2 pr0 (attachPower 3 pr2 (attachPower 1 pr168 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 12 117
      (attachPower 2 pr1 (attachPower 1 pr9 (attachPower 1 pr15 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 135828 118
      (attachPower 2 pr0 (attachPower 1 pr15 (attachPower 1 pr42 (attachPower 1 pr52 (attachPower 1 pr110 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14570 119
      (attachPower 1 pr5 (attachPower 1 pr96 (attachPower 1 pr202 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 65 120
      (attachPower 3 pr2 (attachPower 1 pr31 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block6 (n : ℕ) (hl : 121 ≤ n) (hu : n ≤ 140) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 6780 121
      (attachPower 2 pr5 (attachPower 1 pr45 (attachPower 1 pr102 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 86994 122
      (attachPower 3 pr0 (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr129 (attachPower 1 pr171 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 201894 123
      (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr28 (attachPower 1 pr29 (attachPower 1 pr169 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 207 124
      (attachPower 2 pr2 (attachPower 1 pr6 (attachPower 1 pr30 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 592578 125
      (attachPower 1 pr5 (attachPower 1 pr9 (attachPower 1 pr43 (attachPower 1 pr283 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6 126
      (attachPower 3 pr0 (attachPower 2 pr1 (attachPower 1 pr5 (attachPower 1 pr6 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 145683 127
      (attachPower 1 pr0 (attachPower 1 pr9 (attachPower 1 pr292 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 199329741 128
      (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr29 (attachPower 1 pr38 (attachPower 1 pr134 (attachPower 1 pr147 (attachPower 1 pr160 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 8 129
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr47 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4760 130
      (attachPower 2 pr0 (attachPower 3 pr2 (attachPower 1 pr25 (attachPower 1 pr65 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4942952 131
      (attachPower 1 pr2 (attachPower 1 pr277 (attachPower 1 pr285 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 343 132
      (attachPower 1 pr52 (attachPower 1 pr66 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3976 133
      (attachPower 1 pr2 (attachPower 2 pr3 (attachPower 1 pr5 (attachPower 1 pr165 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1026 134
      (attachPower 3 pr0 (attachPower 1 pr11 (attachPower 1 pr157 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4 135
      (attachPower 1 pr6 (attachPower 1 pr9 (attachPower 1 pr11 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 90846 136
      (attachPower 2 pr0 (attachPower 1 pr25 (attachPower 1 pr29 (attachPower 1 pr52 (attachPower 1 pr78 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3882905 137
      (attachPower 1 pr0 (attachPower 1 pr105 (attachPower 1 pr205 (attachPower 1 pr261 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 413946 138
      (attachPower 3 pr0 (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr181 (attachPower 1 pr229 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1554000 139
      (attachPower 1 pr5 (attachPower 1 pr50 (attachPower 1 pr153 (attachPower 1 pr252 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 10554 140
      (attachPower 2 pr0 (attachPower 1 pr5 (attachPower 1 pr9 (attachPower 1 pr237 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block7 (n : ℕ) (hl : 141 ≤ n) (hu : n ≤ 160) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 306166 141
      (attachPower 1 pr5 (attachPower 1 pr118 (attachPower 1 pr286 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3274950 142
      (attachPower 3 pr0 (attachPower 1 pr12 (attachPower 1 pr89 (attachPower 1 pr108 (attachPower 1 pr218 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 854964 143
      (attachPower 1 pr2 (attachPower 2 pr4 (attachPower 1 pr28 (attachPower 1 pr60 (attachPower 1 pr217 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6118 144
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr11 (attachPower 1 pr42 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 56658 145
      (attachPower 1 pr23 (attachPower 1 pr66 (attachPower 1 pr238 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 126168 146
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr17 (attachPower 1 pr271 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 12402 147
      (attachPower 2 pr1 (attachPower 1 pr99 (attachPower 1 pr201 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 54 148
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr20 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6888 149
      (attachPower 1 pr2 (attachPower 1 pr11 (attachPower 1 pr257 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2 150
      (attachPower 3 pr0 (attachPower 1 pr9 (attachPower 1 pr24 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 912249660 151
      (attachPower 1 pr92 (attachPower 1 pr196 (attachPower 1 pr240 (attachPower 1 pr272 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 13995 152
      (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr275 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3752 153
      (attachPower 1 pr25 (attachPower 1 pr31 (attachPower 1 pr94 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1368 154
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr11 (attachPower 1 pr38 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 28305 155
      (attachPower 1 pr0 (attachPower 2 pr2 (attachPower 1 pr100 (attachPower 1 pr197 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1953 156
      (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr38 (attachPower 1 pr63 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 60304398 157
      (attachPower 1 pr17 (attachPower 1 pr135 (attachPower 1 pr235 (attachPower 1 pr263 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 342 158
      (attachPower 3 pr0 (attachPower 1 pr29 (attachPower 1 pr33 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 229768 159
      (attachPower 1 pr2 (attachPower 1 pr12 (attachPower 1 pr55 (attachPower 1 pr274 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 105705 160
      (attachPower 3 pr2 (attachPower 1 pr15 (attachPower 1 pr35 (attachPower 1 pr183 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block8 (n : ℕ) (hl : 161 ≤ n) (hu : n ≤ 180) (he : n ∉ ({167} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 313650 161
      (attachPower 1 pr5 (attachPower 1 pr70 (attachPower 1 pr106 (attachPower 1 pr187 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 14707 162
      (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr43 (attachPower 1 pr161 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 30866095008 163
      (attachPower 1 pr20 (attachPower 1 pr23 (attachPower 1 pr24 (attachPower 1 pr37 (attachPower 1 pr294 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 269192 164
      (attachPower 4 pr0 (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr28 (attachPower 1 pr29 (attachPower 1 pr169 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 13702 165
      (attachPower 1 pr25 (attachPower 1 pr111 (attachPower 1 pr116 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 45089525 166
      (attachPower 1 pr90 (attachPower 1 pr231 (attachPower 1 pr290 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact (he (by decide)).elim
  · exact certifyPair 6885 168
      (attachPower 2 pr1 (attachPower 1 pr5 (attachPower 1 pr15 (attachPower 1 pr178 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 172059552 169
      (attachPower 1 pr2 (attachPower 1 pr31 (attachPower 1 pr36 (attachPower 1 pr259 (attachPower 1 pr270 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 217404 170
      (attachPower 2 pr0 (attachPower 2 pr5 (attachPower 1 pr28 (attachPower 1 pr43 (attachPower 1 pr148 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 39 171
      (attachPower 1 pr0 (attachPower 2 pr1 (attachPower 1 pr125 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2408355 172
      (attachPower 1 pr59 (attachPower 1 pr234 (attachPower 1 pr255 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 288309 173
      (attachPower 1 pr0 (attachPower 1 pr2 (attachPower 1 pr188 (attachPower 1 pr269 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 790 174
      (attachPower 3 pr0 (attachPower 1 pr33 (attachPower 1 pr71 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 68 175
      (attachPower 1 pr25 (attachPower 1 pr58 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 643188 176
      (attachPower 4 pr0 (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr11 (attachPower 1 pr15 (attachPower 1 pr36 (attachPower 1 pr91 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 52500 177
      (attachPower 2 pr1 (attachPower 1 pr87 (attachPower 1 pr262 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 24111 178
      (attachPower 1 pr2 (attachPower 1 pr12 (attachPower 1 pr29 (attachPower 1 pr213 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4506192 179
      (attachPower 1 pr2 (attachPower 2 pr5 (attachPower 1 pr6 (attachPower 1 pr9 (attachPower 1 pr11 (attachPower 1 pr62 (attachPower 1 pr152 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 21 180
      (attachPower 2 pr1 (attachPower 1 pr12 (attachPower 1 pr23 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block9 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 200) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  interval_cases n
  · exact certifyPair 1331143632 181
      (attachPower 1 pr2 (attachPower 1 pr6 (attachPower 1 pr25 (attachPower 1 pr212 (attachPower 1 pr219 (attachPower 1 pr258 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 19 182
      (attachPower 1 pr2 (attachPower 1 pr11 (attachPower 1 pr36 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 177021 183
      (attachPower 1 pr0 (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr70 (attachPower 1 pr268 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 3371665 184
      (attachPower 1 pr28 (attachPower 1 pr30 (attachPower 1 pr177 (attachPower 1 pr242 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 2360340 185
      (attachPower 2 pr2 (attachPower 1 pr6 (attachPower 1 pr15 (attachPower 1 pr20 (attachPower 1 pr23 (attachPower 1 pr222 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 28 186
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr9 (attachPower 1 pr17 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 9240 187
      (attachPower 2 pr4 (attachPower 1 pr9 (attachPower 1 pr25 (attachPower 1 pr45 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 117306 188
      (attachPower 2 pr0 (attachPower 1 pr2 (attachPower 1 pr51 (attachPower 1 pr281 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 5138 189
      (attachPower 1 pr2 (attachPower 2 pr3 (attachPower 1 pr243 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 5964 190
      (attachPower 2 pr0 (attachPower 1 pr11 (attachPower 1 pr29 (attachPower 1 pr136 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1368 191
      (attachPower 1 pr2 (attachPower 1 pr11 (attachPower 1 pr184 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 16308441 192
      (attachPower 2 pr1 (attachPower 1 pr2 (attachPower 1 pr12 (attachPower 1 pr29 (attachPower 1 pr82 (attachPower 1 pr101 (attachPower 1 pr124 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1715761278 193
      (attachPower 1 pr5 (attachPower 1 pr35 (attachPower 1 pr60 (attachPower 1 pr159 (attachPower 1 pr198 (attachPower 1 pr232 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 4165 194
      (attachPower 3 pr5 (attachPower 1 pr12 (attachPower 1 pr37 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 6 195
      (attachPower 2 pr1 (attachPower 1 pr162 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 1 196
      (attachPower 1 pr12 (attachPower 1 pr94 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 105336 197
      (attachPower 1 pr2 (attachPower 1 pr5 (attachPower 1 pr291 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 7 198
      (attachPower 1 pr6 (attachPower 1 pr139 unitSigma (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 80424 199
      (attachPower 1 pr5 (attachPower 1 pr6 (attachPower 1 pr61 (attachPower 1 pr236 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)
  · exact certifyPair 324829 200
      (attachPower 1 pr17 (attachPower 1 pr30 (attachPower 1 pr31 (attachPower 1 pr239 unitSigma (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)

theorem checked_range (n : ℕ) (hl : 15 < n) (hu : n ≤ 200) (he : n ∉ ({167} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) := by
  by_cases h0 : n ≤ 20
  · exact block0 n (by omega) h0
  by_cases h1 : n ≤ 40
  · exact block1 n (by omega) h1
  by_cases h2 : n ≤ 60
  · exact block2 n (by omega) h2
  by_cases h3 : n ≤ 80
  · exact block3 n (by omega) h3
  by_cases h4 : n ≤ 100
  · exact block4 n (by omega) h4
  by_cases h5 : n ≤ 120
  · exact block5 n (by omega) h5
  by_cases h6 : n ≤ 140
  · exact block6 n (by omega) h6
  by_cases h7 : n ≤ 160
  · exact block7 n (by omega) h7
  by_cases h8 : n ≤ 180
  · exact block8 n (by omega) h8 he
  exact block9 n (by omega) hu

/-- For a simple prime cofactor p of the norm, replace the original
condition by a divisor pair and one linear congruence. For fixed a and n
both factors are bounded before testing the primality of the quotient. -/
theorem divisor_pair (n d a p : ℕ) (hd : 0 < d) (ha : 0 < a)
    (hp : p.Prime) (hc : a.Coprime p) (hnorm : d^2+n^2 = a*p) :
    d*n ∣ sigma 1 (d^2+n^2) ↔
      ∃ t : ℕ, d*t = sigma 1 a * (n^2+a) ∧ n*a ∣ d*sigma 1 a + t := by
  have prime_eq : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hp)
  have key : a * sigma 1 (d^2+n^2) = d * (d*sigma 1 a) + sigma 1 a * (n^2+a) := by
    rw [hnorm,isMultiplicative_sigma.map_mul_of_coprime hc,prime_eq]
    calc
      _ = sigma 1 a * (a*p+a) := by ring
      _ = _ := by rw [← hnorm]; ring
  constructor
  · intro h
    have hd' : d ∣ a * sigma 1 (d^2+n^2) :=
      dvd_mul_of_dvd_right ((dvd_mul_right d n).trans h) a
    rw [key] at hd'
    obtain ⟨t,ht⟩ := (Nat.dvd_add_right (dvd_mul_right d (d*sigma 1 a))).mp hd'
    refine ⟨t,ht.symm,?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [mul_add, ← ht, ← key, ← mul_assoc, mul_comm (d*n)]
    exact Nat.mul_dvd_mul_left a h
  · rintro ⟨t,ht,ht'⟩
    apply Nat.dvd_of_mul_dvd_mul_left ha
    rw [key, ← ht, ← mul_add, mul_comm a, mul_assoc]
    exact Nat.mul_dvd_mul_left d ht'

/-- A version covering a prime power cofactor.
The two factors now have a signed product. It cannot vanish, since
the prime is coprime to a. -/
theorem power_pair (n d a p e : ℕ) (ha : 0 < a)
    (hp : p.Prime) (hc : a.Coprime p) (hnorm : d^2+n^2 = a*p^e) :
    d*n ∣ sigma 1 (d^2+n^2) ↔
      ∃ t : ℤ, (d:ℤ)*t = (sigma 1 a:ℤ)*((p:ℤ)*n^2-a) ∧
        ((n:ℤ)*a*(p-1)) ∣ (d:ℤ)*p*(sigma 1 a:ℤ)+t := by
  have hs : ((p:ℤ)-1)*(sigma 1 (p^e):ℤ) = (p:ℤ)^(e+1)-1 := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    exact mul_geom_sum (p:ℤ) e.succ
  have hn : (d:ℤ)^2+(n:ℤ)^2 = (a:ℤ)*p^e := by exact_mod_cast hnorm
  have key : (a:ℤ)*(p-1)*(sigma 1 (d^2+n^2):ℤ) =
      d*((d:ℤ)*p*(sigma 1 a:ℤ)) + (sigma 1 a:ℤ)*((p:ℤ)*n^2-a) := by
    rw [hnorm,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),Nat.cast_mul]
    linear_combination (a:ℤ)*(sigma 1 a:ℤ)*hs - (p:ℤ)*(sigma 1 a:ℤ)*hn
  have hp' : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have ha' : 0 < (a:ℤ) := by exact_mod_cast ha
  constructor
  · rintro ⟨v,hv⟩
    have hv' : (sigma 1 (d^2+n^2):ℤ) = (d:ℤ)*n*v := by exact_mod_cast hv
    refine ⟨(n:ℤ)*a*(p-1)*v - d*p*(sigma 1 a:ℤ), ?_, (v:ℤ), ?_⟩
    · rw [hv'] at key
      linear_combination key
    · ring
  · rintro ⟨t,ht,v,hv⟩
    have hh : ((d:ℤ)*n) ∣ (sigma 1 (d^2+n^2):ℤ) := by
      refine ⟨v, ?_⟩
      apply mul_left_cancel₀ (show (a:ℤ)*(p-1) ≠ 0 from ne_of_gt (mul_pos ha' (by omega)))
      linear_combination key - ht + (d:ℤ)*hv
    exact_mod_cast hh

/-- Every witness for n > 1 can be found by the prime-power test, by
taking the entire power of any prime dividing its norm. -/
theorem complete_search (n d : ℕ) (hn : 1 < n) :
    d*n ∣ sigma 1 (d^2+n^2) ↔
      ∃ a p e : ℕ, 0 < a ∧ p.Prime ∧ 0 < e ∧ a.Coprime p ∧
        d^2+n^2 = a*p^e ∧
        ∃ t : ℤ, (d:ℤ)*t = (sigma 1 a:ℤ)*((p:ℤ)*n^2-a) ∧
          ((n:ℤ)*a*(p-1)) ∣ (d:ℤ)*p*(sigma 1 a:ℤ)+t := by
  constructor
  · intro h
    let N := d^2+n^2
    have hn' : 1 < N := by unfold N; nlinarith
    have h0 : N ≠ 0 := by omega
    let p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have he : 0 < N.factorization p :=
      hp.factorization_pos_of_dvd h0 (Nat.minFac_dvd N)
    let a := ordCompl[p] N
    have ha : 0 < a := Nat.ordCompl_pos p h0
    have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp h0)).symm
    have hN : N = a*p^(N.factorization p) := by
      rw [mul_comm]
      exact (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    exact ⟨a,p,_,ha,hp,he,hc,hN,(power_pair n d a p _ ha hp hc hN).mp h⟩
  · rintro ⟨a,p,e,ha,hp,_,hc,hN,ht⟩
    exact (power_pair n d a p e ha hp hc hN).mpr ht


/-- Finite block certified by checked_range above. -/
def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 200 → n ≠ 167 → ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2)

/-- Search over a smaller cofactor a. For fixed n, a and p one enumerates
the signed factor pairs first, then checks the linear congruence and norm. -/
def H2 : Prop :=
  ∀ n : ℕ, n = 167 ∨ 200 < n →
    ∃ d a p e : ℕ, 0 < d ∧ 0 < a ∧ p.Prime ∧ 0 < e ∧ a.Coprime p ∧
      d^2+n^2 = a*p^e ∧
      ∃ t : ℤ, (d:ℤ)*t = (sigma 1 a:ℤ)*((p:ℤ)*n^2-a) ∧
        ((n:ℤ)*a*(p-1)) ∣ (d:ℤ)*p*(sigma 1 a:ℤ)+t

theorem finite_block : H1 := by
  intro n hl hu he
  exact checked_range n hl hu (by simpa only [Finset.mem_singleton] using he)

theorem main : H1 → H2 → OMA.R_oeis_a248189_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 167 ∨ 200 < n
  · obtain ⟨d,a,p,e,hd,ha,hp,he,hc,hN,ht⟩ := h2 n h
    exact lift_witness n d (by omega) hd
      ((complete_search n d (by omega)).mpr ⟨a,p,e,ha,hp,he,hc,hN,ht⟩)
  obtain ⟨m,hm,hw⟩ := h1 n hn (by omega) (by omega)
  exact lift_witness n m (by omega) hm hw

end OMA.R_oeis_a248189_R1_H2_R1_H2_R1
