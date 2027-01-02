import OMAReductions.R_oeis_a249669_R2_H2_R1_H2_R1

/-! Certify consecutive primes by the gap check from #429495.
Taking nth powers reduces the real inequality to a natural comparison. -/
-- Credit: @sashaMSU
namespace PrimeGrowth

-- Consecutive 16-bit entries, starting with the low bits.
private def P (i : ℕ) : ℕ :=
  (0x1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002 >>> (16*i)) % 65536

private def test (x : ℕ) : Bool :=
  if x ≤ 256 then decide x.Prime else x.gcd (Nat.factorial 256) == 1

private lemma correct {x : ℕ} (h : x < 65536) : test x = true ↔ x.Prime := by
  unfold test
  split
  · simp
  rw [beq_iff_eq]
  constructor
  · intro eq
    by_contra bad
    have le := Nat.minFac_sq_le_self (by omega : 0 < x) bad
    have b : x.minFac ≤ 256 := by
      by_contra! big
      exact (not_lt_of_ge (Nat.pow_le_pow_left big.le 2)) (le.trans_lt h)
    have pr := Nat.minFac_prime (by omega : x ≠ 1)
    have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (pr.dvd_factorial.mpr b)
    rw [eq] at dv
    exact pr.ne_one (Nat.dvd_one.mp dv)
  · intro pr
    exact pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega)

private def gap (p : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => !test (p+d+1) && gap p d

private lemma emptyGap (p d : ℕ) (h : gap p d = true) :
    ∀ x, p < x → x ≤ p+d → test x = false := by
  induction d with
  | zero => intros; omega
  | succ d ih =>
    simp only [gap, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x lo hi
    by_cases e : x = p+d+1
    · exact e.symm ▸ h.1
    exact ih h.2 x lo (by omega)

private def nextOK (i : ℕ) : Bool :=
  let p := P i
  let q := P (i+1)
  decide (p < q) && test q && gap p (q-p-1)

private def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && check f i

private lemma sound (f : ℕ → Bool) (n : ℕ) (h : check f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    · exact ih h.2 i lt

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 40000 in
private lemma cert : ∀ i < 602, nextOK i = true := sound nextOK 602 (by decide +kernel)

private lemma bound (i : ℕ) : P i < 65536 := Nat.mod_lt _ (by decide)

private lemma table (i : ℕ) (hi : i ≤ 602) : Nat.nth Nat.Prime i = P i := by
  induction i with
  | zero => rw [Nat.nth_prime_zero_eq_two]; decide +kernel
  | succ i ih =>
    have H := cert i hi
    simp only [nextOK,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨⟨lt,pr⟩,gapOK⟩ := H
    have e := ih (by omega)
    have l : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    rw [e] at l
    apply le_antisymm
    · by_contra! h
      have := Nat.le_nth_of_lt_nth_succ h ((correct (bound _)).mp pr)
      omega
    · by_contra! h
      have a := emptyGap _ _ gapOK (Nat.nth Nat.Prime (i+1)) l (by omega)
      have b := (correct (lt_trans h (bound _))).mpr (Nat.prime_nth_prime _)
      exact Bool.false_ne_true (a.symm.trans b)

private def growth (i : ℕ) : Bool :=
  let n := 302+i
  decide (P n ^ n ≤ P (n-1) ^ (n+1))

set_option maxRecDepth 8000 in
private lemma certificate : ∀ i < 301, growth i = true := sound growth 301 (by decide +kernel)

end PrimeGrowth

open PrimeGrowth OMA.S_oeis_a249669

theorem OMA.solution : OMA.R_oeis_a249669_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  have g := certificate (n-302) (by omega)
  simp only [growth, show 302 + (n-302) = n by omega, decide_eq_true_eq] at g
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ (show n ≠ 0 by omega) (by positivity)
  have e : (1 + 1 / (n : ℝ)) * n = ↑(n+1 : ℕ) := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  rw [← Real.rpow_mul_natCast (by positivity), e, Real.rpow_natCast]
  unfold pr
  rw [Nat.add_sub_cancel, table n hi, table (n-1) (by omega)]
  exact_mod_cast g

