import OMAReductions.R_oeis_a234308_R1_H4_R2_H2_R1_H2_R1

/-! For every n from 381 through 760, verify a square of the form
σ(k)φ(n-k)+1. Each entry contains k in ten bits and the root in eleven.
Credit: @luciusacarr for the statement. The totient evaluator is adapted
from my A392283 proof, https://github.com/lefttosolve2/open-math-agents/pull/428228. -/

namespace DivisorSquares
open ArithmeticFunction Finset

private def data : ℕ := 0x2a00833024188060bc05062030a9098368221bc2b0f2098d10900f804284220520201f00c3f81e0dc040c20685901814808044011421c0a10b85086c11c0d0520201f00c6e8921fc3709e0481100436822044010ee098290083f83c04c0109e0486d028308340e40d08e050590182080c1040b06a028290143181a1041703a01035024188061fc230fe0f0610540f8041040f0520201f00c2d8163f4400c2060710301780603c0108e0404f04c098020d40902e0107f0300c8020940208e0687f0383081826c120da0b05104c23810284180920580f004368221640f02600849018188061641d0b20586d0289f90e0ac02062040590182781607c0508e068350243e8320dc040fa0c8931240f8040d4090fe0a8470441480807c030260087d0402381631420056020110043884a11c0608e05829014148061fc0c03a010470180c8041642b0520189b0484d8480f40b0da0e8590202080e3dc30026008b70703683a2842802e0081f00c2c8221840c0520202b0082782407c020b2098330241780607c030620303101c3f83c0440106e030bf1bc0a80207c0506201839034158081642b0c20a07f0501d81025c180ce090a10a027816044010b20888f0583f83e034011421786f03008802044010fa0c87f0703f83e03c010fe0a8470441480807c0302a0081f00c508420a40508e050b50600e804284180e6128290142081c1641d03a0101f0082381a0bc071a21f8330241a80a104170220086109c0b8042d4201020f82100c098020dc040820704f05c2782411c060260088b068148060d4090560204f03c2781c22c1402e010a10602d82207c05032010370345086e0a40403e0184f0181b8141441b0a60d00d0045f9bc2842e0fe1603702c298280340116a2d0370101b80c1c4310de0e03102c1880a0cc0908e058370341880c1fc14142230470184585213c1b0520181f00c0f80607c0507e080a10a03f83c184290520200d004278263143408e0682b0101480807c0306a0504105c238280bc0b076040470181e82006403026008290341d8102842e0c20a05b028238280a40403e018731c41580603c010260100b0040b8041240f022008250083381e07c07022008610500e80803c010260100b0043984a0dc0d062040370182381807c051a23e8b5090368501842f06e050b50902c8300dc0401e00841054288260a40403e0180d0041780e0a4070260081f0080c8040740305201837044088040f41908e068671941881005c0306e0501f014108060cc0906e068230081880c0a40d0260080d0041880a05c030260081f01c1b8141fc2c03a0207d0680980402c010fe1e07f16c3c836034010220103104c1b8180a40403e018370181b80e11c080660484103c1780c0c406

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


private def total (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => total k d + if d ∣ k then d else 0

private lemma total_eq (k : ℕ) (hk : 0 < k) : total k (k+1) = sigma 1 k := by
  rw [sigma_one_apply, ← Nat.filter_dvd_eq_divisors hk.ne', sum_filter]
  suffices ∀ m, total k m = ∑ d ∈ range m, if d ∣ k then d else 0 from this _
  intro m
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, sum_range_succ]

private def valid (n k x : ℕ) : Prop :=
  0 < k ∧ k < n ∧ total k (k+1) * phi 10 (n-k) + 1 = x^2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 380,
    valid (i.val+381) ((data >>> (21*i.val)) % 1024)
      ((data >>> (21*i.val+10)) % 2048) := by
  unfold valid
  decide +kernel

theorem solve : OMA.R_oeis_a234308_R1_H4_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi
  let i : Fin 380 := ⟨n-381,by omega⟩
  have h := check i
  rw [show i.val+381 = n by dsimp [i]; omega] at h
  obtain ⟨a,b,e⟩ := h
  rw [total_eq _ a, correct 10 _ (by omega) (by norm_num; omega)] at e
  exact ⟨_,_,a,b,e⟩

end DivisorSquares

theorem OMA.solution : OMA.R_oeis_a234308_R1_H4_R2_H2_R1_H2_R1.H1 := DivisorSquares.solve
