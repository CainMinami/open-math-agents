import OMAStatements.S_oeis_a092559_c2

-- Credit: @kumagi
-- Source: https://oeis.org/A092559/b092559.txt (rows 1 through 57)
-- Additional six exponents from the 2017 comment on A092559.
-- Known factors of Fermat numbers F5 through F8 as in the earlier
-- A092559 reduction by @billylubanski. We verify both primes in each case.
namespace OMA.R_oeis_a092559_c2_R1
open OMA.S_oeis_a092559_c2

/-- For k = c times an odd number, a prescribed prime head factor
leaves a single primality statement. This also handles equal factors. -/
lemma term_iff (k c : ℕ) (he : c * (k / c) = k) (ho : k / c % 2 = 1)
    (hp : Nat.Prime (2^c+1)) :
    IsTerm k ↔ Nat.Prime ((2^k+1) / (2^c+1)) := by
  have hd : 2^c+1 ∣ (2^k+1 : ℕ) := by
    have h := Odd.nat_add_dvd_pow_add_pow (2^c) 1 (Nat.odd_iff.mpr ho)
    rwa [one_pow, ← pow_mul, he] at h
  constructor
  · rintro ⟨p,q,hp',hq,heq⟩
    rw [heq] at hd ⊢
    rcases hp.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp').mp h, Nat.mul_div_cancel_left _ hp'.pos]
      exact hq
    · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h, Nat.mul_div_cancel _ hq.pos]
      exact hp'
  · intro hq
    exact ⟨_,_,hp,hq,(Nat.mul_div_cancel' hd).symm⟩

lemma table_iff (rows : List (ℕ × ℕ))
    (h : ∀ x ∈ rows, x.2 * (x.1 / x.2) = x.1 ∧ x.1 / x.2 % 2 = 1 ∧
      x.2 ∈ ([1,4,8,16] : List ℕ)) :
    (∀ k ∈ rows.map Prod.fst, IsTerm k) ↔
    (∀ x ∈ rows, Nat.Prime ((2^x.1+1) / (2^x.2+1))) := by
  have hf (x : ℕ × ℕ) (hx : x ∈ rows) :
      IsTerm x.1 ↔ Nat.Prime ((2^x.1+1) / (2^x.2+1)) := by
    obtain ⟨hm,ho,hc⟩ := h x hx
    apply term_iff _ _ hm ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h|h|h|h <;> rw [h] <;> norm_num
  constructor
  · exact fun ht x hx => (hf x hx).mp (ht x.1 (List.mem_map_of_mem hx))
  · intro ht k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    exact (hf x hx).mpr (ht x hx)


/-- Odd exponents among rows 31 to 57. These are Wagstaff primalities. -/
def H1 : Prop :=
  ∀ x ∈ ([(347,1),(701,1),(1709,1),(2617,1),(3539,1),(5807,1),(10501,1),(10691,1),(11279,1),(12391,1),(14479,1),(42737,1),(83339,1),(95369,1),(117239,1),(127031,1),(138937,1),(141079,1)] : List (ℕ × ℕ)), Nat.Prime ((2^x.1+1) / (2^x.2+1))

lemma group1 : (∀ k ∈ ([347,701,1709,2617,3539,5807,10501,10691,11279,12391,14479,42737,83339,95369,117239,127031,138937,141079] : List ℕ), IsTerm k) ↔ H1 :=
  table_iff [(347,1),(701,1),(1709,1),(2617,1),(3539,1),(5807,1),(10501,1),(10691,1),(11279,1),(12391,1),(14479,1),(42737,1),(83339,1),(95369,1),(117239,1),(127031,1),(138937,1),(141079,1)] (by decide +kernel)

/-- Even exponents among rows 31 to 57. The head primes are 17, 257 or 65537. -/
def H2 : Prop :=
  ∀ x ∈ ([(356,4),(596,4),(692,4),(1004,4),(1228,4),(1268,4),(3824,16),(120788,4),(184232,8)] : List (ℕ × ℕ)), Nat.Prime ((2^x.1+1) / (2^x.2+1))

lemma group2 : (∀ k ∈ ([356,596,692,1004,1228,1268,3824,120788,184232] : List ℕ), IsTerm k) ↔ H2 :=
  table_iff [(356,4),(596,4),(692,4),(1004,4),(1228,4),(1268,4),(3824,16),(120788,4),(184232,8)] (by decide +kernel)

/-- The six additional exponents. The last column gives c, not the prime 2^c+1. -/
def H3 : Prop :=
  ∀ x ∈ ([(267017,1),(269987,1),(374321,1),(986191,1),(4031399,1),(4101572,4)] : List (ℕ × ℕ)), Nat.Prime ((2^x.1+1) / (2^x.2+1))

lemma group3 : (∀ k ∈ ([267017,269987,374321,986191,4031399,4101572] : List ℕ), IsTerm k) ↔ H3 :=
  table_iff [(267017,1),(269987,1),(374321,1),(986191,1),(4031399,1),(4101572,4)] (by decide +kernel)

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

-- Lucas data for the larger F8 prime from this verified file:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f63ae11d205bb16dc95530d377af35c375d5dfb/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H4.R1.H2.R1.H1.lean#L218-L223
private lemma cert3 : Nat.Prime 3 := by norm_num
private lemma cert4 : Nat.Prime 11 := by norm_num
private lemma cert5 : Nat.Prime 5 := by norm_num
private lemma cert6 : Nat.Prime 13 := by norm_num
private lemma cert7 : Nat.Prime 43 := by norm_num
private lemma cert8 : Nat.Prime 683 := by norm_num
private lemma cert9 : Nat.Prime 17 := by norm_num
private lemma cert10 : Nat.Prime 241 := by norm_num
private lemma cert11 : Nat.Prime 2731 := by norm_num
private lemma cert12 : Nat.Prime 257 := by norm_num
private lemma cert13 : Nat.Prime 2 := by norm_num
private lemma cert14 : Nat.Prime 43691 :=
  certify 6 16 [(2,1),(5,1),(17,1),(257,1)] (consP cert13 (consP cert5 (consP cert9 (consP cert12 nilP)))) (by decide +kernel)
private lemma cert15 : Nat.Prime 73 := by norm_num
private lemma cert16 : Nat.Prime 19 := by norm_num
private lemma cert17 : Nat.Prime 7 := by norm_num
private lemma cert18 : Nat.Prime 174763 :=
  certify 17 18 [(2,1),(3,2),(7,1),(19,1),(73,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert16 (consP cert15 nilP))))) (by decide +kernel)
private lemma cert19 : Nat.Prime 61681 :=
  certify 29 16 [(2,4),(3,1),(5,1),(257,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert12 nilP)))) (by decide +kernel)
private lemma cert20 : Nat.Prime 89 := by norm_num
private lemma cert21 : Nat.Prime 23 := by norm_num
private lemma cert22 : Nat.Prime 2796203 :=
  certify 5 22 [(2,1),(23,1),(89,1),(683,1)] (consP cert13 (consP cert21 (consP cert20 (consP cert8 nilP)))) (by decide +kernel)
private lemma cert23 : Nat.Prime 15790321 :=
  certify 19 24 [(2,4),(3,2),(5,1),(7,1),(13,1),(241,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert10 nilP)))))) (by decide +kernel)
private lemma cert24 : Nat.Prime 331 := by norm_num
private lemma cert25 : Nat.Prime 151 := by norm_num
private lemma cert26 : Nat.Prime 31 := by norm_num
private lemma cert27 : Nat.Prime 715827883 :=
  certify 5 30 [(2,1),(3,1),(7,1),(11,1),(31,1),(151,1),(331,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert4 (consP cert26 (consP cert25 (consP cert24 nilP))))))) (by decide +kernel)
private lemma cert28 : Nat.Prime 641 := by norm_num
private lemma cert29 : Nat.Prime 727 := by norm_num
private lemma cert30 : Nat.Prime 17449 :=
  certify 14 15 [(2,3),(3,1),(727,1)] (consP cert13 (consP cert3 (consP cert29 nilP))) (by decide +kernel)
private lemma cert31 : Nat.Prime 6700417 :=
  certify 5 23 [(2,7),(3,1),(17449,1)] (consP cert13 (consP cert3 (consP cert30 nilP))) (by decide +kernel)
private lemma cert32 : Nat.Prime 65537 :=
  certify 3 17 [(2,16)] (consP cert13 nilP) (by decide +kernel)
private lemma cert33 : Nat.Prime 4278255361 :=
  certify 23 32 [(2,8),(3,1),(5,1),(17,1),(65537,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert9 (consP cert32 nilP))))) (by decide +kernel)
private lemma cert34 : Nat.Prime 5419 :=
  certify 3 13 [(2,1),(3,2),(7,1),(43,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert7 nilP)))) (by decide +kernel)
private lemma cert35 : Nat.Prime 337 := by norm_num
private lemma cert36 : Nat.Prime 127 := by norm_num
private lemma cert37 : Nat.Prime 2932031007403 :=
  certify 3 42 [(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert7 (consP cert36 (consP cert35 (consP cert34 nilP))))))) (by decide +kernel)
private lemma cert38 : Nat.Prime 1321 := by norm_num
private lemma cert39 : Nat.Prime 61 := by norm_num
private lemma cert40 : Nat.Prime 41 := by norm_num
private lemma cert41 : Nat.Prime 768614336404564651 :=
  certify 3 60 [(2,1),(3,1),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert4 (consP cert6 (consP cert26 (consP cert40 (consP cert39 (consP cert25 (consP cert24 (consP cert38 nilP)))))))))))) (by decide +kernel)
private lemma cert42 : Nat.Prime 274177 :=
  certify 5 19 [(2,8),(3,2),(7,1),(17,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert9 nilP)))) (by decide +kernel)
private lemma cert43 : Nat.Prime 347 := by norm_num
private lemma cert44 : Nat.Prime 16657 :=
  certify 5 15 [(2,4),(3,1),(347,1)] (consP cert13 (consP cert3 (consP cert43 nilP))) (by decide +kernel)
private lemma cert45 : Nat.Prime 166571 :=
  certify 2 18 [(2,1),(5,1),(16657,1)] (consP cert13 (consP cert5 (consP cert44 nilP))) (by decide +kernel)
private lemma cert46 : Nat.Prime 2998279 :=
  certify 3 22 [(2,1),(3,2),(166571,1)] (consP cert13 (consP cert3 (consP cert45 nilP))) (by decide +kernel)
private lemma cert47 : Nat.Prime 373 := by norm_num
private lemma cert48 : Nat.Prime 47 := by norm_num
private lemma cert49 : Nat.Prime 67280421310721 :=
  certify 3 46 [(2,8),(5,1),(47,1),(373,1),(2998279,1)] (consP cert13 (consP cert5 (consP cert48 (consP cert47 (consP cert46 nilP))))) (by decide +kernel)
private lemma cert50 : Nat.Prime 22366891 :=
  certify 3 25 [(2,1),(3,2),(5,1),(7,1),(13,1),(2731,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert11 nilP)))))) (by decide +kernel)
private lemma cert51 : Nat.Prime 389 := by norm_num
private lemma cert52 : Nat.Prime 121369 :=
  certify 7 17 [(2,3),(3,1),(13,1),(389,1)] (consP cert13 (consP cert3 (consP cert6 (consP cert51 nilP)))) (by decide +kernel)
private lemma cert53 : Nat.Prime 8191 :=
  certify 17 13 [(2,1),(3,2),(5,1),(7,1),(13,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 nilP))))) (by decide +kernel)
private lemma cert54 : Nat.Prime 79 := by norm_num
private lemma cert55 : Nat.Prime 201487636602438195784363 :=
  certify 3 78 [(2,1),(3,1),(7,1),(79,1),(2731,1),(8191,1),(121369,1),(22366891,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert54 (consP cert11 (consP cert53 (consP cert52 (consP cert50 nilP)))))))) (by decide +kernel)
private lemma cert56 : Nat.Prime 1451 := by norm_num
private lemma cert57 : Nat.Prime 8707 :=
  certify 5 14 [(2,1),(3,1),(1451,1)] (consP cert13 (consP cert3 (consP cert56 nilP))) (by decide +kernel)
private lemma cert58 : Nat.Prime 1913 := by norm_num
private lemma cert59 : Nat.Prime 2931542417 :=
  certify 3 32 [(2,4),(11,1),(1913,1),(8707,1)] (consP cert13 (consP cert4 (consP cert58 (consP cert57 nilP)))) (by decide +kernel)
private lemma cert60 : Nat.Prime 2113 := by norm_num
private lemma cert61 : Nat.Prime 397 := by norm_num
private lemma cert62 : Nat.Prime 353 := by norm_num
private lemma cert63 : Nat.Prime 291280009243618888211558641 :=
  certify 17 88 [(2,4),(3,1),(5,1),(23,1),(89,1),(353,1),(397,1),(683,1),(2113,1),(2931542417,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert21 (consP cert20 (consP cert62 (consP cert61 (consP cert8 (consP cert60 (consP cert59 nilP)))))))))) (by decide +kernel)
private lemma cert64 : Nat.Prime 179 := by norm_num
private lemma cert65 : Nat.Prime 268501 :=
  certify 6 19 [(2,2),(3,1),(5,3),(179,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert64 nilP)))) (by decide +kernel)
private lemma cert66 : Nat.Prime 8101 :=
  certify 6 13 [(2,2),(3,4),(5,2)] (consP cert13 (consP cert3 (consP cert5 nilP))) (by decide +kernel)
private lemma cert67 : Nat.Prime 4051 :=
  certify 10 12 [(2,1),(3,4),(5,2)] (consP cert13 (consP cert3 (consP cert5 nilP))) (by decide +kernel)
private lemma cert68 : Nat.Prime 1801 := by norm_num
private lemma cert69 : Nat.Prime 601 := by norm_num
private lemma cert70 : Nat.Prime 251 := by norm_num
private lemma cert71 : Nat.Prime 101 := by norm_num
private lemma cert72 : Nat.Prime 845100400152152934331135470251 :=
  certify 6 100 [(2,1),(5,3),(11,1),(31,1),(41,1),(101,1),(251,1),(601,1),(1801,1),(4051,1),(8101,1),(268501,1)] (consP cert13 (consP cert5 (consP cert4 (consP cert26 (consP cert40 (consP cert71 (consP cert70 (consP cert69 (consP cert68 (consP cert67 (consP cert66 (consP cert65 nilP)))))))))))) (by decide +kernel)
private lemma cert73 : Nat.Prime 137 := by norm_num
private lemma cert74 : Nat.Prime 115903 :=
  certify 3 17 [(2,1),(3,2),(47,1),(137,1)] (consP cert13 (consP cert3 (consP cert48 (consP cert73 nilP)))) (by decide +kernel)
private lemma cert75 : Nat.Prime 22253377 :=
  certify 5 25 [(2,6),(3,1),(115903,1)] (consP cert13 (consP cert3 (consP cert74 nilP))) (by decide +kernel)
private lemma cert76 : Nat.Prime 673 := by norm_num
private lemma cert77 : Nat.Prime 193 := by norm_num
private lemma cert78 : Nat.Prime 97 := by norm_num
private lemma cert79 : Nat.Prime 78919881726271091143763623681 :=
  certify 47 96 [(2,8),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert9 (consP cert78 (consP cert77 (consP cert10 (consP cert76 (consP cert32 (consP cert75 nilP)))))))))))) (by decide +kernel)
private lemma cert80 : Nat.Prime 699053 :=
  certify 2 20 [(2,2),(174763,1)] (consP cert13 (consP cert18 nilP)) (by decide +kernel)
private lemma cert81 : Nat.Prime 77158673929 :=
  certify 11 37 [(2,3),(3,3),(7,1),(73,1),(699053,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert15 (consP cert80 nilP))))) (by decide +kernel)
private lemma cert82 : Nat.Prime 1289 := by norm_num
private lemma cert83 : Nat.Prime 649657 :=
  certify 5 20 [(2,3),(3,2),(7,1),(1289,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert82 nilP)))) (by decide +kernel)
private lemma cert84 : Nat.Prime 92737 :=
  certify 5 17 [(2,6),(3,2),(7,1),(23,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert21 nilP)))) (by decide +kernel)
private lemma cert85 : Nat.Prime 56713727820156410577229101238628035243 :=
  certify 3 126 [(2,1),(3,2),(7,2),(19,1),(43,1),(73,1),(127,1),(337,1),(5419,1),(92737,1),(649657,1),(77158673929,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert16 (consP cert7 (consP cert15 (consP cert36 (consP cert35 (consP cert34 (consP cert84 (consP cert83 (consP cert81 nilP)))))))))))) (by decide +kernel)
private lemma cert86 : Nat.Prime 823 := by norm_num
private lemma cert87 : Nat.Prime 52673 :=
  certify 3 16 [(2,6),(823,1)] (consP cert13 (consP cert86 nilP)) (by decide +kernel)
private lemma cert88 : Nat.Prime 1896229 :=
  certify 2 21 [(2,2),(3,2),(52673,1)] (consP cert13 (consP cert3 (consP cert87 nilP))) (by decide +kernel)
private lemma cert89 : Nat.Prime 181 := by norm_num
private lemma cert90 : Nat.Prime 18533742247 :=
  certify 6 35 [(2,1),(3,3),(181,1),(1896229,1)] (consP cert13 (consP cert3 (consP cert89 (consP cert88 nilP)))) (by decide +kernel)
private lemma cert91 : Nat.Prime 449 := by norm_num
private lemma cert92 : Nat.Prime 116503103764643 :=
  certify 2 47 [(2,1),(7,1),(449,1),(18533742247,1)] (consP cert13 (consP cert17 (consP cert91 (consP cert90 nilP)))) (by decide +kernel)
private lemma cert93 : Nat.Prime 59649589127497217 :=
  certify 3 56 [(2,9),(116503103764643,1)] (consP cert13 (consP cert92 nilP)) (by decide +kernel)
private lemma cert94 : Nat.Prime 1783 := by norm_num
private lemma cert95 : Nat.Prime 139 := by norm_num
private lemma cert96 : Nat.Prime 6939437 :=
  certify 2 23 [(2,2),(7,1),(139,1),(1783,1)] (consP cert13 (consP cert17 (consP cert95 (consP cert94 nilP)))) (by decide +kernel)
private lemma cert97 : Nat.Prime 55515497 :=
  certify 3 26 [(2,3),(6939437,1)] (consP cert13 (consP cert96 nilP)) (by decide +kernel)
private lemma cert98 : Nat.Prime 2203 := by norm_num
private lemma cert99 : Nat.Prime 733803839347 :=
  certify 2 40 [(2,1),(3,1),(2203,1),(55515497,1)] (consP cert13 (consP cert3 (consP cert98 (consP cert97 nilP)))) (by decide +kernel)
private lemma cert100 : Nat.Prime 71 := by norm_num
private lemma cert101 : Nat.Prime 12497 :=
  certify 3 14 [(2,4),(11,1),(71,1)] (consP cert13 (consP cert4 (consP cert100 nilP))) (by decide +kernel)
private lemma cert102 : Nat.Prime 5704689200685129054721 :=
  certify 21 73 [(2,9),(3,5),(5,1),(12497,1),(733803839347,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert101 (consP cert99 nilP))))) (by decide +kernel)
private lemma cert103 : Nat.Prime 28751 :=
  certify 14 15 [(2,1),(5,4),(23,1)] (consP cert13 (consP cert5 (consP cert21 nilP))) (by decide +kernel)
private lemma cert104 : Nat.Prime 1091 := by norm_num
private lemma cert105 : Nat.Prime 487824887233 :=
  certify 5 39 [(2,6),(3,5),(1091,1),(28751,1)] (consP cert13 (consP cert3 (consP cert104 (consP cert103 nilP)))) (by decide +kernel)
private lemma cert106 : Nat.Prime 269 := by norm_num
private lemma cert107 : Nat.Prime 38737 :=
  certify 5 16 [(2,4),(3,2),(269,1)] (consP cert13 (consP cert3 (consP cert106 nilP))) (by decide +kernel)
private lemma cert108 : Nat.Prime 577 := by norm_num
private lemma cert109 : Nat.Prime 433 := by norm_num
private lemma cert110 : Nat.Prime 109 := by norm_num
private lemma cert111 : Nat.Prime 37 := by norm_num
private lemma cert112 : Nat.Prime 20988936657440586486151264256610222593863921 :=
  certify 17 144 [(2,4),(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(97,1),(109,1),(241,1),(257,1),(433,1),(577,1),(673,1),(38737,1),(487824887233,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert16 (consP cert111 (consP cert15 (consP cert78 (consP cert110 (consP cert10 (consP cert12 (consP cert109 (consP cert108 (consP cert76 (consP cert107 (consP cert105 nilP))))))))))))))))) (by decide +kernel)
private lemma cert113 : Nat.Prime 4481 :=
  certify 3 13 [(2,7),(5,1),(7,1)] (consP cert13 (consP cert5 (consP cert17 nilP))) (by decide +kernel)
private lemma cert114 : Nat.Prime 8963 :=
  certify 2 14 [(2,1),(4481,1)] (consP cert13 (consP cert113 nilP)) (by decide +kernel)
private lemma cert115 : Nat.Prime 19628971 :=
  certify 2 25 [(2,1),(3,1),(5,1),(73,1),(8963,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert15 (consP cert114 nilP))))) (by decide +kernel)
private lemma cert116 : Nat.Prime 379 := by norm_num
private lemma cert117 : Nat.Prime 2812085643403 :=
  certify 3 42 [(2,1),(3,3),(7,1),(379,1),(19628971,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert116 (consP cert115 nilP))))) (by decide +kernel)
private lemma cert118 : Nat.Prime 11248342573613 :=
  certify 2 44 [(2,2),(2812085643403,1)] (consP cert13 (consP cert117 nilP)) (by decide +kernel)
private lemma cert119 : Nat.Prime 4049 :=
  certify 3 12 [(2,4),(11,1),(23,1)] (consP cert13 (consP cert4 (consP cert21 nilP))) (by decide +kernel)
private lemma cert120 : Nat.Prime 383 := by norm_num
private lemma cert121 : Nat.Prime 83 := by norm_num
private lemma cert122 : Nat.Prime 57912614113275649087721 :=
  certify 6 76 [(2,3),(5,1),(83,1),(383,1),(4049,1),(11248342573613,1)] (consP cert13 (consP cert5 (consP cert121 (consP cert120 (consP cert119 (consP cert118 nilP)))))) (by decide +kernel)
private lemma cert123 : Nat.Prime 2711 := by norm_num
private lemma cert124 : Nat.Prime 623531 :=
  certify 2 20 [(2,1),(5,1),(23,1),(2711,1)] (consP cert13 (consP cert5 (consP cert21 (consP cert123 nilP)))) (by decide +kernel)
private lemma cert125 : Nat.Prime 1247063 :=
  certify 5 21 [(2,1),(623531,1)] (consP cert13 (consP cert124 nilP)) (by decide +kernel)
private lemma cert126 : Nat.Prime 13455809771 :=
  certify 6 34 [(2,1),(5,1),(13,1),(83,1),(1247063,1)] (consP cert13 (consP cert5 (consP cert6 (consP cert121 (consP cert125 nilP))))) (by decide +kernel)
private lemma cert127 : Nat.Prime 155377 :=
  certify 5 18 [(2,4),(3,2),(13,1),(83,1)] (consP cert13 (consP cert3 (consP cert6 (consP cert121 nilP)))) (by decide +kernel)
private lemma cert128 : Nat.Prime 2657 := by norm_num
private lemma cert129 : Nat.Prime 1163 := by norm_num
private lemma cert130 : Nat.Prime 499 := by norm_num
private lemma cert131 : Nat.Prime 167 := by norm_num
private lemma cert132 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  certify 5 166 [(2,1),(167,1),(499,1),(1163,1),(2657,1),(155377,1),(13455809771,1),(57912614113275649087721,1)] (consP cert13 (consP cert131 (consP cert130 (consP cert129 (consP cert128 (consP cert127 (consP cert126 (consP cert122 nilP)))))))) (by decide +kernel)
private lemma cert133 : Nat.Prime 53 := by norm_num
private lemma cert134 : Nat.Prime 29 := by norm_num
private lemma cert135 : Nat.Prime 414991 :=
  certify 6 19 [(2,1),(3,3),(5,1),(29,1),(53,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert134 (consP cert133 nilP))))) (by decide +kernel)
private lemma cert136 : Nat.Prime 2489947 :=
  certify 3 22 [(2,1),(3,1),(414991,1)] (consP cert13 (consP cert3 (consP cert135 nilP))) (by decide +kernel)
private lemma cert137 : Nat.Prime 983 := by norm_num
private lemma cert138 : Nat.Prime 88114244437 :=
  certify 2 37 [(2,2),(3,2),(983,1),(2489947,1)] (consP cert13 (consP cert3 (consP cert137 (consP cert136 nilP)))) (by decide +kernel)
private lemma cert139 : Nat.Prime 1153 := by norm_num
private lemma cert140 : Nat.Prime 59957 :=
  certify 2 16 [(2,2),(13,1),(1153,1)] (consP cert13 (consP cert6 (consP cert139 nilP))) (by decide +kernel)
private lemma cert141 : Nat.Prime 3011347479614249131 :=
  certify 11 62 [(2,1),(3,1),(5,1),(19,1),(59957,1),(88114244437,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert16 (consP cert140 (consP cert138 nilP)))))) (by decide +kernel)
private lemma cert142 : Nat.Prime 2531 := by norm_num
private lemma cert143 : Nat.Prime 420778751 :=
  certify 7 29 [(2,1),(5,4),(7,1),(19,1),(2531,1)] (consP cert13 (consP cert5 (consP cert17 (consP cert16 (consP cert142 nilP))))) (by decide +kernel)
private lemma cert144 : Nat.Prime 67 := by norm_num
private lemma cert145 : Nat.Prime 2216897 :=
  certify 3 22 [(2,6),(11,1),(47,1),(67,1)] (consP cert13 (consP cert4 (consP cert48 (consP cert144 nilP)))) (by decide +kernel)
private lemma cert146 : Nat.Prime 17735177 :=
  certify 3 25 [(2,3),(2216897,1)] (consP cert13 (consP cert145 nilP)) (by decide +kernel)
private lemma cert147 : Nat.Prime 30327152671 :=
  certify 3 35 [(2,1),(3,2),(5,1),(19,1),(17735177,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert16 (consP cert146 nilP))))) (by decide +kernel)
private lemma cert148 : Nat.Prime 524287 :=
  certify 3 19 [(2,1),(3,3),(7,1),(19,1),(73,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert16 (consP cert15 nilP))))) (by decide +kernel)
private lemma cert149 : Nat.Prime 2281 := by norm_num
private lemma cert150 : Nat.Prime 191 := by norm_num
private lemma cert151 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 :=
  certify 5 190 [(2,1),(11,1),(31,1),(191,1),(2281,1),(174763,1),(524287,1),(30327152671,1),(420778751,1),(3011347479614249131,1)] (consP cert13 (consP cert4 (consP cert26 (consP cert150 (consP cert149 (consP cert18 (consP cert148 (consP cert147 (consP cert143 (consP cert141 nilP)))))))))) (by decide +kernel)
private lemma cert152 : Nat.Prime 81197 :=
  certify 2 17 [(2,2),(53,1),(383,1)] (consP cert13 (consP cert133 (consP cert120 nilP))) (by decide +kernel)
private lemma cert153 : Nat.Prime 29527 :=
  certify 3 15 [(2,1),(3,1),(7,1),(19,1),(37,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert16 (consP cert111 nilP))))) (by decide +kernel)
private lemma cert154 : Nat.Prime 71925114571 :=
  certify 2 37 [(2,1),(3,1),(5,1),(29527,1),(81197,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert153 (consP cert152 nilP))))) (by decide +kernel)
private lemma cert155 : Nat.Prime 242099935645987 :=
  certify 3 48 [(2,1),(3,2),(11,1),(17,1),(71925114571,1)] (consP cert13 (consP cert3 (consP cert4 (consP cert9 (consP cert154 nilP))))) (by decide +kernel)
private lemma cert156 : Nat.Prime 220553 :=
  certify 3 18 [(2,3),(19,1),(1451,1)] (consP cert13 (consP cert16 (consP cert56 nilP))) (by decide +kernel)
private lemma cert157 : Nat.Prime 757 := by norm_num
private lemma cert158 : Nat.Prime 33057806959 :=
  certify 3 35 [(2,1),(3,2),(11,1),(757,1),(220553,1)] (consP cert13 (consP cert3 (consP cert4 (consP cert157 (consP cert156 nilP))))) (by decide +kernel)
private lemma cert159 : Nat.Prime 293 := by norm_num
private lemma cert160 : Nat.Prime 599479 :=
  certify 6 20 [(2,1),(3,1),(11,1),(31,1),(293,1)] (consP cert13 (consP cert3 (consP cert4 (consP cert26 (consP cert159 nilP))))) (by decide +kernel)
private lemma cert161 : Nat.Prime 153649 :=
  certify 7 18 [(2,4),(3,2),(11,1),(97,1)] (consP cert13 (consP cert3 (consP cert4 (consP cert78 nilP)))) (by decide +kernel)
private lemma cert162 : Nat.Prime 20857 :=
  certify 10 15 [(2,3),(3,1),(11,1),(79,1)] (consP cert13 (consP cert3 (consP cert4 (consP cert54 nilP)))) (by decide +kernel)
private lemma cert163 : Nat.Prime 5347 :=
  certify 3 13 [(2,1),(3,5),(11,1)] (consP cert13 (consP cert3 (consP cert4 nilP))) (by decide +kernel)
private lemma cert164 : Nat.Prime 199 := by norm_num
private lemma cert165 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  certify 3 198 [(2,1),(3,2),(7,1),(19,1),(23,1),(67,1),(73,1),(89,1),(199,1),(683,1),(5347,1),(20857,1),(153649,1),(599479,1),(33057806959,1),(242099935645987,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert16 (consP cert21 (consP cert144 (consP cert15 (consP cert20 (consP cert164 (consP cert8 (consP cert163 (consP cert162 (consP cert161 (consP cert160 (consP cert158 (consP cert155 nilP)))))))))))))))) (by decide +kernel)
private lemma cert166 : Nat.Prime 2791 := by norm_num
private lemma cert167 : Nat.Prime 16747 :=
  certify 2 15 [(2,1),(3,1),(2791,1)] (consP cert13 (consP cert3 (consP cert166 nilP))) (by decide +kernel)
private lemma cert168 : Nat.Prime 719 := by norm_num
private lemma cert169 : Nat.Prime 3853149761 :=
  certify 6 32 [(2,6),(5,1),(719,1),(16747,1)] (consP cert13 (consP cert5 (consP cert168 (consP cert167 nilP)))) (by decide +kernel)
private lemma cert170 : Nat.Prime 157 := by norm_num
private lemma cert171 : Nat.Prime 1238926361552897 :=
  certify 3 51 [(2,11),(157,1),(3853149761,1)] (consP cert13 (consP cert170 (consP cert169 nilP))) (by decide +kernel)
private lemma cert172 : Nat.Prime 283 := by norm_num
private lemma cert173 : Nat.Prime 10948139 :=
  certify 2 24 [(2,1),(23,1),(29,2),(283,1)] (consP cert13 (consP cert21 (consP cert134 (consP cert172 nilP)))) (by decide +kernel)
private lemma cert174 : Nat.Prime 6130957841 :=
  certify 3 33 [(2,4),(5,1),(7,1),(10948139,1)] (consP cert13 (consP cert5 (consP cert17 (consP cert173 nilP)))) (by decide +kernel)
private lemma cert175 : Nat.Prime 220714482277 :=
  certify 5 38 [(2,2),(3,2),(6130957841,1)] (consP cert13 (consP cert3 (consP cert174 nilP))) (by decide +kernel)
private lemma cert176 : Nat.Prime 20939 :=
  certify 2 15 [(2,1),(19,2),(29,1)] (consP cert13 (consP cert16 (consP cert134 nilP))) (by decide +kernel)
private lemma cert177 : Nat.Prime 9243081088796207 :=
  certify 5 54 [(2,1),(20939,1),(220714482277,1)] (consP cert13 (consP cert176 (consP cert175 nilP))) (by decide +kernel)
private lemma cert178 : Nat.Prime 100297 :=
  certify 13 17 [(2,3),(3,2),(7,1),(199,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert164 nilP)))) (by decide +kernel)
private lemma cert179 : Nat.Prime 1604753 :=
  certify 3 21 [(2,4),(100297,1)] (consP cert13 (consP cert178 nilP)) (by decide +kernel)
private lemma cert180 : Nat.Prime 41723579 :=
  certify 2 26 [(2,1),(13,1),(1604753,1)] (consP cert13 (consP cert6 (consP cert179 nilP))) (by decide +kernel)
private lemma cert181 : Nat.Prime 83447159 :=
  certify 11 27 [(2,1),(41723579,1)] (consP cert13 (consP cert180 nilP)) (by decide +kernel)
private lemma cert182 : Nat.Prime 16879 :=
  certify 3 15 [(2,1),(3,1),(29,1),(97,1)] (consP cert13 (consP cert3 (consP cert134 (consP cert78 nilP)))) (by decide +kernel)
private lemma cert183 : Nat.Prime 25353082741699 :=
  certify 2 45 [(2,1),(3,2),(16879,1),(83447159,1)] (consP cert13 (consP cert3 (consP cert182 (consP cert181 nilP)))) (by decide +kernel)
private lemma cert184 : Nat.Prime 1699 := by norm_num
private lemma cert185 : Nat.Prime 223 := by norm_num
private lemma cert186 : Nat.Prime 10608557 :=
  certify 2 24 [(2,2),(7,1),(223,1),(1699,1)] (consP cert13 (consP cert17 (consP cert185 (consP cert184 nilP)))) (by decide +kernel)
private lemma cert187 : Nat.Prime 443 := by norm_num
private lemma cert188 : Nat.Prime 8861 :=
  certify 2 14 [(2,2),(5,1),(443,1)] (consP cert13 (consP cert5 (consP cert187 nilP))) (by decide +kernel)
private lemma cert189 : Nat.Prime 1057372046781162536274034354686893329625329 :=
  certify 11 140 [(2,4),(3,1),(8861,1),(10608557,1),(25353082741699,1),(9243081088796207,1)] (consP cert13 (consP cert3 (consP cert188 (consP cert186 (consP cert183 (consP cert177 nilP)))))) (by decide +kernel)
private lemma cert190 : Nat.Prime 761 := by norm_num
private lemma cert191 : Nat.Prime 9133 :=
  certify 6 14 [(2,2),(3,1),(761,1)] (consP cert13 (consP cert3 (consP cert190 nilP))) (by decide +kernel)
private lemma cert192 : Nat.Prime 876769 :=
  certify 7 20 [(2,5),(3,1),(9133,1)] (consP cert13 (consP cert3 (consP cert191 nilP))) (by decide +kernel)
private lemma cert193 : Nat.Prime 229 := by norm_num
private lemma cert194 : Nat.Prime 5039 :=
  certify 11 13 [(2,1),(11,1),(229,1)] (consP cert13 (consP cert4 (consP cert193 nilP))) (by decide +kernel)
private lemma cert195 : Nat.Prime 10079 :=
  certify 11 14 [(2,1),(5039,1)] (consP cert13 (consP cert194 nilP)) (by decide +kernel)
private lemma cert196 : Nat.Prime 1789 := by norm_num
private lemma cert197 : Nat.Prime 31618624099079 :=
  certify 17 45 [(2,1),(1789,1),(10079,1),(876769,1)] (consP cert13 (consP cert196 (consP cert195 (consP cert192 nilP)))) (by decide +kernel)
private lemma cert198 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 :=
  certify 43 206 [(2,11),(3,1),(5,1),(7,1),(13,1),(31618624099079,1),(1057372046781162536274034354686893329625329,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert197 (consP cert189 nilP))))))) (by decide +kernel)
private lemma cert199 : Nat.Prime 137089 :=
  certify 11 18 [(2,7),(3,2),(7,1),(17,1)] (consP cert13 (consP cert3 (consP cert17 (consP cert9 nilP)))) (by decide +kernel)
private lemma cert200 : Nat.Prime 90841 :=
  certify 17 17 [(2,3),(3,1),(5,1),(757,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert157 nilP)))) (by decide +kernel)
private lemma cert201 : Nat.Prime 859 := by norm_num
private lemma cert202 : Nat.Prime 421 := by norm_num
private lemma cert203 : Nat.Prime 84159375948762099254554456081 :=
  certify 83 97 [(2,4),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(257,1),(421,1),(673,1),(859,1),(90841,1),(137089,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert9 (consP cert78 (consP cert12 (consP cert202 (consP cert76 (consP cert201 (consP cert200 (consP cert199 nilP))))))))))))) (by decide +kernel)
private lemma cert204 : Nat.Prime 1237 := by norm_num
private lemma cert205 : Nat.Prime 49481 :=
  certify 3 16 [(2,3),(5,1),(1237,1)] (consP cert13 (consP cert5 (consP cert204 nilP))) (by decide +kernel)
private lemma cert206 : Nat.Prime 308761441 :=
  certify 17 29 [(2,5),(3,1),(5,1),(13,1),(49481,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert6 (consP cert205 nilP))))) (by decide +kernel)
private lemma cert207 : Nat.Prime 858001 :=
  certify 17 20 [(2,4),(3,1),(5,3),(11,1),(13,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert4 (consP cert6 nilP))))) (by decide +kernel)
private lemma cert208 : Nat.Prime 21841 :=
  certify 11 15 [(2,4),(3,1),(5,1),(7,1),(13,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 nilP))))) (by decide +kernel)
private lemma cert209 : Nat.Prime 3121 :=
  certify 7 12 [(2,4),(3,1),(5,1),(13,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert6 nilP)))) (by decide +kernel)
private lemma cert210 : Nat.Prime 1613 := by norm_num
private lemma cert211 : Nat.Prime 1249 := by norm_num
private lemma cert212 : Nat.Prime 313 := by norm_num
private lemma cert213 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 :=
  certify 7 312 [(2,1),(3,1),(5,1),(7,1),(13,2),(17,1),(53,1),(79,1),(157,1),(241,1),(313,1),(1249,1),(1613,1),(2731,1),(3121,1),(8191,1),(21841,1),(121369,1),(858001,1),(22366891,1),(308761441,1),(84159375948762099254554456081,1)] (consP cert13 (consP cert3 (consP cert5 (consP cert17 (consP cert6 (consP cert9 (consP cert133 (consP cert54 (consP cert170 (consP cert10 (consP cert212 (consP cert211 (consP cert210 (consP cert11 (consP cert209 (consP cert53 (consP cert208 (consP cert52 (consP cert207 (consP cert50 (consP cert206 (consP cert203 nilP)))))))))))))))))))))) (by decide +kernel)

/-- All thirty displayed exponents through 313, without any hypotheses. -/
theorem firstThirty : ∀ k ∈ ([3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313] : List ℕ), IsTerm k := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨3, 3, cert3, cert3, by decide +kernel⟩
  · exact ⟨3, 11, cert3, cert4, by decide +kernel⟩
  · exact ⟨5, 13, cert5, cert6, by decide +kernel⟩
  · exact ⟨3, 43, cert3, cert7, by decide +kernel⟩
  · exact ⟨3, 683, cert3, cert8, by decide +kernel⟩
  · exact ⟨17, 241, cert9, cert10, by decide +kernel⟩
  · exact ⟨3, 2731, cert3, cert11, by decide +kernel⟩
  · exact ⟨3, 43691, cert3, cert14, by decide +kernel⟩
  · exact ⟨3, 174763, cert3, cert18, by decide +kernel⟩
  · exact ⟨17, 61681, cert9, cert19, by decide +kernel⟩
  · exact ⟨3, 2796203, cert3, cert22, by decide +kernel⟩
  · exact ⟨17, 15790321, cert9, cert23, by decide +kernel⟩
  · exact ⟨3, 715827883, cert3, cert27, by decide +kernel⟩
  · exact ⟨641, 6700417, cert28, cert31, by decide +kernel⟩
  · exact ⟨257, 4278255361, cert12, cert33, by decide +kernel⟩
  · exact ⟨3, 2932031007403, cert3, cert37, by decide +kernel⟩
  · exact ⟨3, 768614336404564651, cert3, cert41, by decide +kernel⟩
  · exact ⟨274177, 67280421310721, cert42, cert49, by decide +kernel⟩
  · exact ⟨3, 201487636602438195784363, cert3, cert55, by decide +kernel⟩
  · exact ⟨17, 291280009243618888211558641, cert9, cert63, by decide +kernel⟩
  · exact ⟨3, 845100400152152934331135470251, cert3, cert72, by decide +kernel⟩
  · exact ⟨257, 78919881726271091143763623681, cert12, cert79, by decide +kernel⟩
  · exact ⟨3, 56713727820156410577229101238628035243, cert3, cert85, by decide +kernel⟩
  · exact ⟨59649589127497217, 5704689200685129054721, cert93, cert102, by decide +kernel⟩
  · exact ⟨17, 20988936657440586486151264256610222593863921, cert9, cert112, by decide +kernel⟩
  · exact ⟨3, 62357403192785191176690552862561408838653121833643, cert3, cert132, by decide +kernel⟩
  · exact ⟨3, 1046183622564446793972631570534611069350392574077339085483, cert3, cert151, by decide +kernel⟩
  · exact ⟨3, 267823007376498379256993682056860433753700498963798805883563, cert3, cert165, by decide +kernel⟩
  · exact ⟨1238926361552897, 93461639715357977769163558199606896584051237541638188580280321, cert171, cert198, by decide +kernel⟩
  · exact ⟨3, 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731, cert3, cert213, by decide +kernel⟩


/-- One common base suffices for all exclusions below the cut-off.
Only the necessary direction of Fermat's little theorem is used. -/
lemma screen (k d : ℕ) (hp : d.Prime) (hd : d ∣ 2^k+1) (ht : IsTerm k) :
    let q := (2^k+1)/d
    1 < q ∧ (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else 3)) % q)
      (k+1) q) % q = 3 % q := by
  let q := (2^k+1)/d
  have hq : q.Prime := by
    unfold q
    obtain ⟨r,s,hr,hs,e⟩ := ht
    rw [e] at hd ⊢
    rcases hp.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hr).mp h, Nat.mul_div_cancel_left _ hr.pos]
      exact hs
    · rw [(Nat.prime_dvd_prime_iff_eq hp hs).mp h, Nat.mul_div_cancel _ hs.pos]
      exact hr
  have : Fact q.Prime := ⟨hq⟩
  have hb : q < 2^(k+1) := by
    have ha := Nat.mul_div_cancel' hd
    change d*q = 2^k+1 at ha
    rw [pow_succ]
    nlinarith [hp.two_le, hq.two_le]
  refine ⟨hq.one_lt, ?_⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
    ((power_correct q 3 (k+1) q hb).trans (ZMod.pow_card ((3 : ℕ) : ZMod q)))

/- Exact classification on the complete interval 0 through 346,
including the repeated-prime case at 3 and all intermediate gaps. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem through346 (k : ℕ) (hk : k ≤ 346) :
    IsTerm k ↔ k ∈ ([3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313] : List ℕ) := by
  let ds : List ℕ := [2,3,5,17,257,65537,641,274177]
  have primes : ∀ d ∈ ds, Nat.Prime d := by
    simp only [ds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨cert13,cert3,cert5,cert9,cert12,cert32,cert28,cert42⟩
  let L : List ℕ := [3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313]
  have h : ∀ i ∈ List.range 347, i ∈ L ∨
      (let d : ℕ := if i = 0 then 2 else if i%2 = 1 then 3 else if i%4 = 2 then 5
        else if i%8 = 4 then 17 else if i%16 = 8 then 257 else if i%32 = 16 then 65537
        else if i%64 = 32 then 641 else 274177
       let q := (2^i+1)/d
       d ∈ ds ∧ d ∣ 2^i+1 ∧ ¬ (1 < q ∧
         (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % q)
           (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else 3)) % q)
           (i+1) q) % q = 3 % q)) := by decide +kernel
  refine ⟨fun ht => ?_, firstThirty k⟩
  rcases h k (List.mem_range.mpr (by omega)) with h|⟨hd,hv,hno⟩
  · exact h
  · exact (hno (screen _ _ (primes _ hd) hv ht)).elim


/-- The two remaining early groups suffice for the actual listed
witnesses, which is stronger than an anonymous cardinality bound. -/
theorem earlier (h₁ : H1) (h₂ : H2) :
    ∀ k ∈ ([3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313,347,356,596,692,701,1004,1228,1268,1709,2617,3539,3824,5807,10501,10691,11279,12391,14479,42737,83339,95369,117239,120788,127031,138937,141079,184232] : List ℕ), IsTerm k := by
  have cover : ∀ k ∈ ([3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313,347,356,596,692,701,1004,1228,1268,1709,2617,3539,3824,5807,10501,10691,11279,12391,14479,42737,83339,95369,117239,120788,127031,138937,141079,184232] : List ℕ),
      k ∈ ([3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313] : List ℕ) ∨ k ∈ ([347,701,1709,2617,3539,5807,10501,10691,11279,12391,14479,42737,83339,95369,117239,127031,138937,141079] : List ℕ) ∨
        k ∈ ([356,596,692,1004,1228,1268,3824,120788,184232] : List ℕ) := by decide +kernel
  intro k hk
  rcases cover k hk with h|h|h
  · exact firstThirty k h
  · exact group1.mpr h₁ k h
  · exact group2.mpr h₂ k h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a092559_c2.main := by
  intro h₁ h₂ h₃
  let L : List ℕ := [3,5,6,7,11,12,13,17,19,20,23,28,31,32,40,43,61,64,79,92,101,104,127,128,148,167,191,199,256,313,347,356,596,692,701,1004,1228,1268,1709,2617,3539,3824,5807,10501,10691,11279,12391,14479,42737,83339,95369,117239,120788,127031,138937,141079,184232]
  have lt : ∀ k ∈ L, k < 267017 := by decide +kernel
  refine ⟨group3.mpr h₃, L.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (show L.Nodup by decide +kernel)]
    decide +kernel
  · intro k hk
    have h := List.mem_toFinset.mp hk
    exact ⟨lt k h, earlier h₁ h₂ k h⟩

end OMA.R_oeis_a092559_c2_R1
