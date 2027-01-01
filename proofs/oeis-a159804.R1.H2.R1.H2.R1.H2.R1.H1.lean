import OMAReductions.R_oeis_a159804_R1_H2_R1_H2_R1_H2_R1

namespace ShortSieve
open Finset

/-!
A semiprime in the interval has least prime factor p ≤ m. If p > m/2,
the interval for its cofactor has length less than two. The cofactor
is odd, so it must be the first odd number above m*m/p.

The table contains the 544 possible small primes across all the intervals.
Only coverage is needed. The final count is an upper bound because we
retain every candidate cofactor coprime to 29!, without testing primality.
-/
private def tbl : ℕ := 0x1763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e7

private def entry (i : ℕ) := (tbl >>> (16*i)) % 65536

-- Binary search provides witnesses only. The coverage test checks every hit.
private def seek (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let i := seek p k
    let j := i + 2^(9-k)
    if 0 < entry j ∧ entry j ≤ p then j else i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma coverage : ∀ i : Fin 4502, let p := 1501+i.val
    Nat.gcd p (Nat.factorial 79) = 1 → seek p 10 < 544 ∧ entry (seek p 10) = p := by
  decide +kernel

private def mate (m p : ℕ) := (m*m/p+1)/2*2+1

private def keep (m i : ℕ) : Bool :=
  let p := entry i
  decide (m/2 < p) && decide (p ≤ m) && decide (Nat.gcd (mate m p) (Nat.factorial 29) = 1)

private def count (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => count m i + (keep m i).toNat

private def Slice (s n : ℕ) : Prop :=
  ∀ i : Fin n, let m := 3003+2*(s+i.val)
    count m 544 ≤ m/(3*m.log2)

private lemma pair {s : ℕ} (a b : ℕ) (u : Slice s a) (v : Slice (s+a) b) :
    Slice s (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact u ⟨i.val, h⟩
  · have t := v ⟨i.val-a, by omega⟩
    simp only [show s+a+(i.val-a) = s+i.val by omega] at t
    exact t
private lemma counted (m n : ℕ) :
    ((range n).filter fun i => keep m i).card = count m n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [range_add_one, count, filter_insert]
    cases h : keep m n <;> simp [h,ih]

private lemma cover (m : ℕ) (lo : 3001 < m) (hi : m ≤ 6002) :
    ((Ioc (m ^ 2) (m ^ 2 + m)).filter
      (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)).card ≤ count m 544 := by
  let S := (Ioc (m ^ 2) (m ^ 2 + m)).filter
    (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)
  let code := fun q : ℕ => seek q.minFac 10
  have info (q : ℕ) (hq : q ∈ S) :
      code q < 544 ∧ keep m (code q) ∧ q = entry (code q) * mate m (entry (code q)) := by
    obtain ⟨intv,ha,hb⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp intv
    let p := q.minFac
    let y := q / p
    have e : p*y = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have py : p ≤ y := Nat.minFac_le_of_dvd hb.two_le ⟨p, by rw [mul_comm,e]⟩
    have pm : p ≤ m := by
      by_contra! contra
      have := Nat.mul_le_mul contra (contra.trans_le py)
      nlinarith
    have ym : m < y := by
      by_contra! contra
      have := Nat.mul_le_mul pm contra
      nlinarith
    change m / 2 < p at ha
    change y.Prime at hb
    have hp : p.Prime := Nat.minFac_prime (by nlinarith : q ≠ 1)
    have hp0 : 0 < p := hp.pos
    have h1 : m*m/p < y := (Nat.div_lt_iff_lt_mul hp0).mpr (by rw [mul_comm y,e,←sq]; exact hl)
    have h2 : y ≤ m*m/p+2 := by
      have he := Nat.mod_add_div (m*m) p
      have hs := Nat.mod_lt (m*m) hp0
      by_contra! contra
      have hc := Nat.mul_le_mul_left p (show m*m/p+3 ≤ y from contra)
      rw [mul_add,e] at hc
      rw [sq] at hu
      omega
    have odd := hb.eq_two_or_odd.resolve_left (by omega)
    have hy : y = mate m p := by unfold mate; omega
    have hc := coverage ⟨p-1501,by omega⟩
    change Nat.gcd (1501+(p-1501)) _ = 1 → _ at hc
    simp only [show 1501+(p-1501) = p by omega] at hc
    obtain ⟨bound, hit⟩ := hc (hp.coprime_factorial_of_lt (by omega))
    change entry (code q) = p at hit
    refine ⟨bound, ?_, ?_⟩
    · have cop : Nat.gcd y (Nat.factorial 29) = 1 := hb.coprime_factorial_of_lt (by omega)
      simp [keep,hit,ha,pm,←hy,cop]
    · rw [hit,←hy,e]
  rw [← counted]
  refine card_le_card_of_injOn code ?_ ?_
  · intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr (info q hq).1, (info q hq).2.1⟩
  · intro q hq r hr he
    exact (info q hq).2.2.trans (by rw [he]; exact (info r hr).2.2.symm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p0 : Slice 0 187 :=
  (pair 93 94 (pair 46 47 (pair 23 23 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p187 : Slice 187 188 :=
  (pair 94 94 (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p375 : Slice 375 187 :=
  (pair 93 94 (pair 46 47 (pair 23 23 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p562 : Slice 562 188 :=
  (pair 94 94 (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p750 : Slice 750 187 :=
  (pair 93 94 (pair 46 47 (pair 23 23 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p937 : Slice 937 188 :=
  (pair 94 94 (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p1125 : Slice 1125 187 :=
  (pair 93 94 (pair 46 47 (pair 23 23 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private lemma p1312 : Slice 1312 188 :=
  (pair 94 94 (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 47 47 (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 23 24 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

private lemma total : Slice 0 1500 :=
  (pair 750 750 (pair 375 375 (pair 187 188 p0
    p187)
    (pair 187 188 p375
    p562))
    (pair 375 375 (pair 187 188 p750
    p937)
    (pair 187 188 p1125
    p1312)))

end ShortSieve

open ShortSieve

theorem OMA.solution : OMA.R_oeis_a159804_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm
  obtain ⟨k,hk⟩ := hm
  have t := total ⟨k-1501,by omega⟩
  change count (3003+2*(0+(k-1501))) 544 ≤ _ at t
  simp only [show 3003+2*(0+(k-1501)) = m by omega] at t
  exact (cover m lo hi).trans t

