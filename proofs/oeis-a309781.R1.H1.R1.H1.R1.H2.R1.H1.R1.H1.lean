import OMAReductions.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a309781 Finset

private lemma good_of_mod {m p q : ℕ} (hq : 1 < q) (h : q < p) (e : m % q = p % q) :
    Good m p := by
  refine ⟨p-q,by omega,by omega,?_⟩
  have hq' : (p : ℤ) - ((p-q : ℕ) : ℤ) = q := by omega
  have hs : (q:ℤ) ∣ (m:ℤ) - p := Nat.modEq_iff_dvd.mp (show p ≡ m [MOD q] from e.symm)
  rw [show (m:ℤ) - ((p-q : ℕ) : ℤ) = (m-p:ℤ) + (p - ((p-q : ℕ) : ℤ)) by ring,hq']
  exact dvd_add hs (dvd_refl _)

/-- Independently checked by trial division through 148. -/
private def pool : List ℕ :=
  [31,61,151,181,211,241,271,331,421,541,571,601,631,661,
   691,751,811,991,1021,1051,1171,1201,1231,1291,1321,1381,1471,1531,
   1621,1741,1801,1831,1861,1951,2011,2131,2161,2221,2251,2281,2311,2341,
   2371,2521,2551,2671,2731,2791,2851,2971,3001,3061,3121,3181,3271,3301,
   3331,3361,3391,3511,3541,3571,3631,3691,3931,4021,4051,4111,4201,4231,
   4261,4441,4561,4591,4621,4651,4801,4831,4861,4951,5011,5101,5281,5431,
   5521,5581,5641,5701,5791,5821,5851,5881,6091,6121,6151,6211,6271,6301,
   6361,6421,6451,6481,6571,6661,6691,6781,6841,6871,6961,6991,7321,7351,
   7411,7561,7591,7621,7681,7741,7951,8011,8101,8161,8191,8221,8311,8431,
   8461,8521,8581,8641,8731,8761,8821,8941,8971,9001,9091,9151,9181,9241,
   9391,9421,9511,9601,9631,9661,9721,9781,9811,9871,9901,9931,10111,10141,
   10321,10501,10531,10651,10711,10771,10831,10861,10891,11071,11131,11161,11251,11311,
   11491,11551,11701,11731,11821,11941,11971,12211,12241,12301,12391,12421,12451,12511,
   12541,12601,12721,12781,12841,13171,13291,13381,13411,13441,13591,13681,13711,13831,
   13921,14011,14071,14221,14251,14281,14341,14401,14431,14461,14551,14731,14821,14851,
   15031,15061,15091,15121,15241,15271,15331,15361,15391,15451,15511,15541,15601,15661,
   15901,15991,16111,16141,16231,16381,16411,16561,16651,16741,16831,16921,16981,17011,
   17041,17191,17341,17401,17431,17491,17551,17581,17761,17791,17851,17881,17911,17971,
   18061,18121,18181,18211,18301,18451,18481,18541,18661,18691,19051,19081,19141,19231,
   19381,19441,19471,19501,19531,19681,19801,19861,19891,20011,20071,20101,20161,20341,
   20431,20521,20551,20611,20641,20731,21001,21031,21061,21121,21211,21391,21481,21601,
   21661,21751,21841,21871,21961,21991,22051]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
private lemma pool_checked : pool.Nodup ∧ pool.length = 301 ∧
    pool.all (fun p => decide (30 ≤ p ∧ p ≤ 22051 ∧ p%15=1) &&
      (List.range 149).all (fun d => decide (2 ≤ d → d < p → p%d ≠ 0))) = true := by
  decide +kernel

private lemma candidates (k : ℕ) (hk : k ≤ 301) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, p.Prime ∧ 30 ≤ p ∧ p ≤ 22051 ∧ p%15=1 := by
  obtain ⟨nd,len,h⟩ := pool_checked
  refine ⟨(pool.take k).toFinset,?_,?_⟩
  · rw [List.toFinset_card_of_nodup (nd.sublist (List.take_sublist k pool)),List.length_take,
        len,min_eq_left hk]
  intro p hp
  have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hp)
  have he := List.all_eq_true.mp h p hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨bounds,hd⟩ := he
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,bounds⟩
  intro m hm hm' hdiv
  have hl : p.sqrt < 149 := Nat.sqrt_lt.mpr (by omega)
  have hmd := of_decide_eq_true (List.all_eq_true.mp hd m (List.mem_range.mpr (by omega)))
  have sml : p.sqrt < p := Nat.sqrt_lt.mpr (by
    exact (mul_one p).symm.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  exact hmd hm (by omega) (Nat.mod_eq_zero_of_dvd hdiv)

private lemma prod_one (S : Finset ℕ) (h : ∀ p ∈ S, p%15=1) :
    (∏ p ∈ S, p) % 15 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,Nat.mul_mod,h p (mem_insert_self _ _),
      ih (fun r hr => h r (mem_insert_of_mem hr))]

private lemma odd_primes (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 30 ≤ p) :
    oddPF (286 * ∏ p ∈ S, p) = insert 11 (insert 13 S) := by
  have hp : 0 < ∏ p ∈ S, p := prod_pos (fun p h => (hs p h).1.pos)
  have hx : Nat.primeFactors 286 = {2,11,13} := by
    rw [show 286=2*(11*13) by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
      (by decide : Nat.Prime 11).primeFactors,(by decide : Nat.Prime 13).primeFactors]
    ext z
    simp only [mem_union,mem_insert,mem_singleton]
  unfold oddPF
  rw [Nat.primeFactors_mul (by decide) hp.ne',hx,
    Nat.primeFactors_prod (fun p h => (hs p h).1)]
  ext p
  have : p ∈ S → 30 ≤ p := fun h => (hs p h).2
  by_cases h : p ∈ S
  · have := this h
    simp [h,show p ≠ 2 by omega]
  · simp [h]
    omega

theorem OMA.solution : OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn hu
  obtain ⟨S,card,hs⟩ := candidates (n-2) (by omega)
  let P := ∏ p ∈ S, p
  have hP : P ≤ 22051^(n-2) := by
    simpa only [card] using prod_le_pow_card S (fun i => i) 22051 (fun p h => (hs p h).2.2.1)
  have hres : (286*P)%15 = 1 := by
    rw [Nat.mul_mod,show P%15=1 from prod_one S (fun p h => (hs p h).2.2.2)]
  have heq : oddPF (286*P) = insert 11 (insert 13 S) :=
    odd_primes S (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
  refine ⟨286*P,Nat.mul_le_mul_left _ hP,⟨143*P,by omega⟩,?_,?_⟩
  · have h11 : 11 ∉ S := fun h => by have := (hs 11 h).2.1; omega
    have h13 : 13 ∉ S := fun h => by have := (hs 13 h).2.1; omega
    rw [heq,card_insert_of_notMem (by simp [h11]),card_insert_of_notMem h13,card]
    omega
  intro p hp
  rw [heq,mem_insert,mem_insert] at hp
  rcases hp with rfl|rfl|h
  · exact good_of_mod (q := 5) (by decide) (by decide) (by omega)
  · exact good_of_mod (q := 3) (by decide) (by decide) (by omega)
  obtain ⟨_,hl,_,hr⟩ := hs p h
  exact good_of_mod (q := 3) (by decide) (by omega) (by omega)
