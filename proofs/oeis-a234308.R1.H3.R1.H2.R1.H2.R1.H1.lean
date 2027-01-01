import OMAReductions.R_oeis_a234308_R1_H3_R1_H2_R1_H2_R1

/-! Totient distances for n from 361 to 720. Three nine-bit fields store
the two indices k and j and the prime q for the first distance 2*q.
The second distance lies strictly between twin primes.
Credit: @luciusacarr for the statement. The totient evaluator is adapted
from my A392283 proof, https://github.com/lefttosolve2/open-math-agents/pull/428228. -/

namespace TotientDistances

private def data : ℕ := 0xae82016ef07811de0701ba40a06458200ce915011d20801a2c0a03b0824069d0281eb6070493c36133585c0d5d09018d60d021ac0c03ae87c066d0201d5a03022b426039987016b306819be0905acc22045981c07370d0194e11034dc1c049b89806a70d00dc61501c3c360487824066b1200d2a07022541a033f844087f0b80d460d075442204a884c06b30e011660d01a9c3403418440ca30b01d06220220c2603358380d3305812660d019ac3a035188008a30480d7e2a01a740e092782c084f0680d121f0222462033582c0c670602cd616021ac14035189016b3040116624019940e0b35814086b0e80d061a0329c16045384806830580cfe0c032242a073f828087f0700d16080222c24037d83406670280df60901a740e039c81c0a950a0348e110211c1a036082416b306811660701c1c1a06358684d07048120e0d01b140e04628a8073306818ca0e021941c039983c06970d8156a240b93c12173f8244ca703819820705a9c5604538180725058492a040331406064a84c08950980d8a0e01b043c0e27844084f0900d060c0220c12036282806bf038117e0801964160345890170d02818a6090343412048681c06530380e020f039b41a098d848166d0681e320907afc1a064a8182ebf108117e0401c6c060a44834251b04822322204a240e098d8300b1b0c8188e0a0211c16038d820068b0900d3a0e04b7c0a046f838067f0704d16100222c12032c8240cfb03811f607019640e038a81c06890d80d120d0222428037481806fb04811f60401acc06045981006430182c8e160211c12033f870087f0380d661301c3414048688006470400d06380334c16064181408830580da60d01bbc260477870066b0980d5a150199c1a0327854084f0880dde1e0199c220b298980c4f1102ca60d0214c2e03358340ce50e018d612021ac1a037285006531400cfe0e021fc2a033f840087f0780d8a16049ac1207368680cc703818da11021b41a036383406470a80de2060793c3207778101aef01841de0d0793c1a0b358580cdf06818d624021ac2a036f844064f0680ca60d0214c2603788480a4f0d014da1c032fc16045f834066d1580d0612019244e0b2c8301ce5048412e0a05acc0e066082016b3060116608019640a07458282ec5028188e08033141c046281406470280dc60e049b41c0b728240ae50d0187607020ec12037282406e303818e207021c41a037189406470d00d8a0e03a5418044a84806c7050118e0b018ec10036f838066d038148e050310c260b2382408470480c9e07030f40e1327870084f0a80c8e0b0211c120362834066b0380cb21a021641c032389408470580ca61e0214c2a034e8180eb307011660401a2406063385408671280d1209018f41a0b1781c082f0b80cb2160216412034483406a303811461301ab40c045683406650200c9e030213c3403298380cb30581166060194c1a033581006b301811660c01b1c0e0463828064f0600cd60801b14140462834063b0280cc20d021842e032981408530a00c5e0d020bc160360838063d0801cb20f07184120e51830164f0384c8e0a031640e092382008470900c6a0d020d40a03538b406530202c9e030213c0e031d868083b0b80c8e090211c12035a81c0a2b0382c760b020ec1e032386c08471500cda0b01964180317854082f0500d122303a2c1006

private def phi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := n.minFac
    let q := n / p
    (if q % p = 0 then p else p-1) * phi k q

private theorem correct (k n : ℕ) (hn : 0 < n) (hb : n < 2^k) :
    phi k n = n.totient := by
  induction k generalizing n with
  | zero => simp at hb; omega
  | succ k ih =>
    rw [phi]
    split
    · subst n; simp
    next h =>
      let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime h
      have e : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq : 0 < q := Nat.pos_of_mul_pos_left (e.symm ▸ hn : 0 < p * q)
      have hsmall : q < 2^k := by
        rw [pow_succ] at hb
        have := Nat.mul_le_mul_right q hp.two_le
        omega
      change (if q % p = 0 then p else p-1) * phi k q = _
      rw [ih q hq hsmall]
      split
      · next hd => exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd)).symm.trans (congrArg Nat.totient e)
      · next hd => exact (Nat.totient_mul_of_prime_of_not_dvd hp (mt Nat.mod_eq_zero_of_dvd hd)).symm.trans (congrArg Nat.totient e)


-- Above 32 check a single gcd instead of trial division.
private def cert (p : ℕ) : Prop :=
  (p ≤ 32 ∧ p.Prime) ∨ (32 < p ∧ p ≤ 32^2 ∧ p.Coprime (32).factorial)

private theorem sound {p : ℕ} (h : cert p) : p.Prime := by
  have aux (b : ℕ) (hb : 1 < b) (lo : b < p) (hi : p ≤ b^2) (c : p.Coprime b.factorial) : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
    have le : m ≤ b := by nlinarith [Nat.le_sqrt.mp hs]
    have one := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) le)
    rw [c.gcd_eq_one] at one
    exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one one)
  rcases h with h | h
  · exact h.2
  · exact aux 32 (by decide) h.1 h.2.1 h.2.2

private def valid (n k j q : ℕ) : Prop :=
  0 < k ∧ k < n ∧ 0 < j ∧ j < n ∧ cert q ∧
  Nat.dist (phi 10 k) (phi 10 (n-k)) = 2*q ∧
  cert (Nat.dist (phi 10 j) (phi 10 (n-j)) - 1) ∧
  cert (Nat.dist (phi 10 j) (phi 10 (n-j)) + 1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem check : ∀ i : Fin 360,
    valid (i.val+361) ((data >>> (27*i.val)) % 512)
      ((data >>> (27*i.val+9)) % 512) ((data >>> (27*i.val+18)) % 512) := by
  unfold valid cert
  decide +kernel

theorem solve : OMA.R_oeis_a234308_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  let i : Fin 360 := ⟨n-361,by omega⟩
  let k := (data >>> (27*i.val)) % 512
  let j := (data >>> (27*i.val+9)) % 512
  let q := (data >>> (27*i.val+18)) % 512
  have h : valid n k j q := by
    have t := check i
    rwa [show i.val+361 = n by dsimp [i]; omega] at t
  obtain ⟨a,b,c,d,p,e⟩ := h
  rw [correct 10 _ a (by norm_num; omega), correct 10 (n-k) (by omega) (by norm_num; omega),
    correct 10 _ c (by norm_num; omega), correct 10 (n-j) (by omega) (by norm_num; omega)] at e
  exact ⟨⟨k,q,a,b,sound p,e.1⟩,⟨j,c,d,sound e.2.1,sound e.2.2⟩⟩

end TotientDistances

theorem OMA.solution : OMA.R_oeis_a234308_R1_H3_R1_H2_R1_H2_R1.H1 := TotientDistances.solve
