import OMAReductions.R_mo_327108_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_mo_327108_H2

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

private def a (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

private def M_all : ℕ := 3038300928

private def signedPentagonal (g : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (g + 1),
    ((if j ≠ 0 ∧ 2 * g = j * (3 * j - 1) then (-1) ^ (j + 1) else 0) +
      (if j ≠ 0 ∧ 2 * g = j * (3 * j + 1) then (-1) ^ (j + 1) else 0))

private theorem signedPentagonal_eq_neg_coeff {g : ℕ} (hg : 1 ≤ g) :
    signedPentagonal g = -(PowerSeries.pentagonalSeries ℤ).coeff g := by
  unfold signedPentagonal
  by_cases hmem : g ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hmem
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [pentagonal] at hg
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    have hj_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    have hj_le : k.natAbs ≤ pentagonal k := by
      rcases lt_or_gt_of_ne hk0 with hk | hk
      · have hkne : k = -(k.natAbs : ℤ) := by omega
        have h2 := two_mul_natCast_pentagonal_neg (k.natAbs : ℤ)
        rw [← hkne] at h2
        have hposZ : (1 : ℤ) ≤ k.natAbs := by exact_mod_cast hj_pos
        exact_mod_cast (by nlinarith : (k.natAbs : ℤ) ≤ (pentagonal k : ℤ))
      · have hkeq : k = (k.natAbs : ℤ) := by omega
        have h2 := two_mul_natCast_pentagonal (k.natAbs : ℤ)
        rw [← hkeq] at h2
        have hposZ : (1 : ℤ) ≤ k.natAbs := by exact_mod_cast hj_pos
        exact_mod_cast (by nlinarith : (k.natAbs : ℤ) ≤ (pentagonal k : ℤ))
    rw [Finset.sum_eq_single k.natAbs]
    · rcases lt_or_gt_of_ne hk0 with hk | hk
      · have hkne : k = -(k.natAbs : ℤ) := by omega
        have h1 : ¬ (k.natAbs ≠ 0 ∧ 2 * pentagonal k = k.natAbs * (3 * k.natAbs - 1)) := by
          rintro ⟨_, heq⟩
          have hle : 1 ≤ 3 * k.natAbs := by omega
          have heqZ : 2 * (pentagonal k : ℤ) = (k.natAbs : ℤ) * (3 * (k.natAbs : ℤ) - 1) := by
            have hcast : ((2 * pentagonal k : ℕ) : ℤ) = ((k.natAbs * (3 * k.natAbs - 1) : ℕ) : ℤ) :=
              congrArg Nat.cast heq
            simpa [Nat.cast_sub hle] using hcast
          rw [← two_mul_natCast_pentagonal (k.natAbs : ℤ)] at heqZ
          have hinj : pentagonal k = pentagonal (k.natAbs : ℤ) := by
            exact_mod_cast (by linarith : (pentagonal k : ℤ) = pentagonal (k.natAbs : ℤ))
          have := pentagonal_injective hinj
          omega
        have h2 : k.natAbs ≠ 0 ∧ 2 * pentagonal k = k.natAbs * (3 * k.natAbs + 1) := by
          refine ⟨hj_pos.ne', ?_⟩
          have h2Z := two_mul_natCast_pentagonal_neg (k.natAbs : ℤ)
          rw [← hkne] at h2Z
          exact_mod_cast h2Z
        rw [if_neg h1, if_pos h2, zero_add, pow_succ]
        ring
      · have hkeq : k = (k.natAbs : ℤ) := by omega
        have h1 : k.natAbs ≠ 0 ∧ 2 * pentagonal k = k.natAbs * (3 * k.natAbs - 1) := by
          refine ⟨hj_pos.ne', ?_⟩
          have h1Z := two_mul_natCast_pentagonal (k.natAbs : ℤ)
          have hpk : pentagonal (k.natAbs : ℤ) = pentagonal k := congrArg pentagonal hkeq.symm
          rw [hpk] at h1Z
          have hle : 1 ≤ 3 * k.natAbs := by omega
          have hcast : ((2 * pentagonal k : ℕ) : ℤ) = ((k.natAbs * (3 * k.natAbs - 1) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hle]
            rw [Int.abs_eq_natAbs]
            exact h1Z
          exact Nat.cast_injective hcast
        have h2 : ¬ (k.natAbs ≠ 0 ∧ 2 * pentagonal k = k.natAbs * (3 * k.natAbs + 1)) := by
          rintro ⟨_, heq⟩
          have heqZ : 2 * (pentagonal k : ℤ) = (k.natAbs : ℤ) * (3 * (k.natAbs : ℤ) + 1) := by
            exact_mod_cast heq
          rw [← two_mul_natCast_pentagonal_neg (k.natAbs : ℤ)] at heqZ
          have hinj : pentagonal k = pentagonal (-(k.natAbs : ℤ)) := by
            exact_mod_cast (by linarith : (pentagonal k : ℤ) = pentagonal (-(k.natAbs : ℤ)))
          have := pentagonal_injective hinj
          omega
        rw [if_pos h1, if_neg h2, add_zero, pow_succ]
        ring
    · intro j _ hjne
      have h1 : ¬ (j ≠ 0 ∧ 2 * pentagonal k = j * (3 * j - 1)) := by
        rintro ⟨_, heq⟩
        have hle : 1 ≤ 3 * j := by omega
        have heqZ : 2 * (pentagonal k : ℤ) = (j : ℤ) * (3 * (j : ℤ) - 1) := by
          have hcast : ((2 * pentagonal k : ℕ) : ℤ) = ((j * (3 * j - 1) : ℕ) : ℤ) :=
            congrArg Nat.cast heq
          simpa [Nat.cast_sub hle] using hcast
        rw [← two_mul_natCast_pentagonal (j : ℤ)] at heqZ
        have hinj : pentagonal k = pentagonal (j : ℤ) := by
          exact_mod_cast (by linarith : (pentagonal k : ℤ) = pentagonal (j : ℤ))
        have := pentagonal_injective hinj
        omega
      have h2 : ¬ (j ≠ 0 ∧ 2 * pentagonal k = j * (3 * j + 1)) := by
        rintro ⟨_, heq⟩
        have heqZ : 2 * (pentagonal k : ℤ) = (j : ℤ) * (3 * (j : ℤ) + 1) := by exact_mod_cast heq
        rw [← two_mul_natCast_pentagonal_neg (j : ℤ)] at heqZ
        have hinj : pentagonal k = pentagonal (-(j : ℤ)) := by
          exact_mod_cast (by linarith : (pentagonal k : ℤ) = pentagonal (-(j : ℤ)))
        have := pentagonal_injective hinj
        omega
      rw [if_neg h1, if_neg h2, add_zero]
    · intro habs
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)) habs
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem, neg_zero]
    apply Finset.sum_eq_zero
    intro j _
    have h1 : ¬ (j ≠ 0 ∧ 2 * g = j * (3 * j - 1)) := by
      rintro ⟨_, heq⟩
      apply hmem
      refine ⟨(j : ℤ), ?_⟩
      have hle : 1 ≤ 3 * j := by omega
      have heqZ : 2 * (g : ℤ) = (j : ℤ) * (3 * (j : ℤ) - 1) := by
        have hcast : ((2 * g : ℕ) : ℤ) = ((j * (3 * j - 1) : ℕ) : ℤ) := congrArg Nat.cast heq
        simpa [Nat.cast_sub hle] using hcast
      rw [← two_mul_natCast_pentagonal (j : ℤ)] at heqZ
      exact_mod_cast (by linarith : (pentagonal (j : ℤ) : ℤ) = g)
    have h2 : ¬ (j ≠ 0 ∧ 2 * g = j * (3 * j + 1)) := by
      rintro ⟨_, heq⟩
      apply hmem
      refine ⟨-(j : ℤ), ?_⟩
      have heqZ : 2 * (g : ℤ) = (j : ℤ) * (3 * (j : ℤ) + 1) := by exact_mod_cast heq
      rw [← two_mul_natCast_pentagonal_neg (j : ℤ)] at heqZ
      exact_mod_cast (by linarith : (pentagonal (-(j : ℤ)) : ℤ) = g)
    rw [if_neg h1, if_neg h2, add_zero]

private theorem pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfactor : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    rw [mul_comm]
    set d := i + 1
    have hd : 0 < d := Nat.succ_pos i
    let f1 : ℕ → ℕ → ℤ := fun _ _ => 1
    set S : ℤ⟦X⟧ := 1 + ∑' j : ℕ, f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))
    have hS_coeff : ∀ m : ℕ, S.coeff m = if d ∣ m then 1 else 0 := by
      intro m
      have hsum := (Nat.Partition.summable_genFun_term f1 i).map_tsum _
        (PowerSeries.WithPiTopology.continuous_coeff ℤ m)
      have hadd : S.coeff m = (1 : ℤ⟦X⟧).coeff m +
          ∑' j : ℕ, (coeff m) (f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) :=
        (map_add (coeff m) 1 _).trans (congrArg ((coeff m 1) + ·) hsum)
      rw [hadd, coeff_one]
      simp only [f1, one_smul, coeff_X_pow]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, dvd_zero]
        have : ∀ x : ℕ, 0 ≠ (i + 1) * (x + 1) := fun x => (Nat.mul_pos hd (Nat.succ_pos x)).ne
        simp [this]
      · simp only [hm0, ↓reduceIte, zero_add]
        by_cases hdm : d ∣ m
        · obtain ⟨q, rfl⟩ := hdm
          have hq : 0 < q := by
            rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
            · simp at hm0
            · exact hq
          rw [if_pos ⟨q, rfl⟩, tsum_eq_single (q - 1)]
          · simp [d, Nat.sub_add_cancel hq]
          · intro b hb
            have : (i + 1) * q ≠ (i + 1) * (b + 1) := by
              intro heq
              have := Nat.eq_of_mul_eq_mul_left hd heq
              omega
            simp [d, this]
        · rw [if_neg hdm]
          convert tsum_zero with b
          have : m ≠ (i + 1) * (b + 1) := fun h => hdm ⟨b + 1, h⟩
          simp [this]
    ext m
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hS_coeff]
    rcases eq_or_ne m 0 with rfl | hm0
    · have : ¬ d ≤ 0 := by omega
      simp [this]
    · simp only [coeff_one, hm0, ↓reduceIte]
      by_cases hdm : d ≤ m
      · rw [if_pos hdm, hS_coeff]
        by_cases h : d ∣ m
        · obtain ⟨q, rfl⟩ := h
          have hsub_dvd : d ∣ d * q - d := ⟨q - 1, (Nat.mul_sub_one d q).symm⟩
          rw [if_pos ⟨q, rfl⟩, if_pos hsub_dvd, sub_self]
        · have hsub_ndvd : ¬ d ∣ m - d := by
            rintro ⟨q, hq⟩
            exact h ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
          rw [if_neg h, if_neg hsub_ndvd, sub_self]
      · have hndvd : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
        simp [hdm, hndvd]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧))
      (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) :=
    (h1.mul h2).congr fun s => Finset.prod_congr rfl fun i _ => hfactor i
  exact hmul.unique hasProd_one

private theorem partition_pentagonal_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℤ) =
      ∑ k ∈ Finset.range n, signedPentagonal (k + 1) *
        (a (n - 1 - k) : ℤ) := by
  have hcoeff_gen : ∀ m : ℕ, (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff m =
      (a m : ℤ) := by
    intro m
    rw [Nat.Partition.coeff_genFun]
    simp [a, Finsupp.prod]
  have hmul := congrArg (PowerSeries.coeff n) pentagonalSeries_mul_genFun
  have hn0 : n ≠ 0 := by omega
  rw [PowerSeries.coeff_one, if_neg hn0, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (PowerSeries.pentagonalSeries ℤ).coeff i *
          (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff j),
      Finset.sum_range_succ'] at hmul
  have hc0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
    have h0 : pentagonal 0 = 0 := rfl
    rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
    rfl
  rw [hc0, one_mul, Nat.sub_zero, hcoeff_gen n] at hmul
  have hsum_eq :
      ∑ k ∈ Finset.range n,
        (PowerSeries.pentagonalSeries ℤ).coeff (k + 1) *
          (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff (n - (k + 1)) =
      -∑ k ∈ Finset.range n,
        signedPentagonal (k + 1) *
          (a (n - 1 - k) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsp := signedPentagonal_eq_neg_coeff (by omega : 1 ≤ k + 1)
    have hsub : n - (k + 1) = n - 1 - k := by omega
    rw [hsub, hcoeff_gen, hsp]
    ring
  rw [hsum_eq] at hmul
  linarith

private def packed (q : ℕ) : ℕ :=
  if q < 7 then
    if q < 3 then
      if q < 1 then
        0x343009671caa48a40770b338a9649214982197418892c8507a8e54536dee8a786290fb395856a81f4f233f7c46dd4cd83f6d8e4338bf23e932bef9f42d5bf8ac28867fe324309562204d71801cd1aafc19b2d14d16e79770146779cd122ae655102aee360e616ae30cc8b8e60b5bdb4c0a163e3308f3d77807f0f152070a4800063cda9b0586071804e360410452c72f03d246e703602b3d02fae09502a1094d025160f9020acfb201cc513d0195062c01641de50138e68f0112b96700f108fc00d3504a00b91f4400a20bd7008dbd83007bdff8006c2d5c005e62d90052498f0047ac75003e60a000363c29002f1d770028e38900237440001eb58e001a933e0016f8db0013d6bc00111ce1000ebf43000cb14c000ae9d400095f0a000809e70006e2cc0005e46b000508cb00044bf50003a94700031dc20002a5d500023f490001e75200019c5600015c2e000125a70000f71d0000cfb60000ae27000091da000079d10000659f000054850000463900003a23000030160000279f0000209d00001aba000015e4000011d500000e8600000bc200000984000007a600000627000004e7000003ea0000031800000273000001ea0000018100000129000000e7000000b000000087000000650000004d000000380000002a0000001e000000160000000f0000000b000000070000000500000003000000020000000100000001
      else
        if q < 2 then
          0x63efac687c395ca93f00d2d0a5aa97e371262c2f463056096cfab351b33e14c84f5b104a9aa7ba02048c1d4a59a9063d4ff78df866aee58bb3c7174e1daa09ad8909b0a16c094551686a686f6a27afd84fd4a7a79469bd6324e4acf9950e09e36d0c21f8148dd08060323c9f6add596262cb9aea18fb97576503aadd4b2573f680425daf90adeb6f4590fed955de1d5742d9ff7973d184bf132ed90a94de0e610a6094d7331a70871bb749365a728e8b38552b47839d96fb04353b676da99b59b49d46fa96cc8588998181bc9e20353795e82b2580dfbdc36caadd97739db98c06a295fd0bb8d2d208b2e30241d2b6474ed72eed849901558a322bbd0d97c22b2d3b0d6ca33a203d79fba0892b1cf7a334d4a6dc648b0f958b95c2817ef4f0ae17028f77996b7e237a54e3054fd9ed58b28508601ddd211798f7bc9ba35f018a289220267fe8a93e2dd6c3778c9b795d23589e004ec500aa4d61b53b13cc684f4ca62586393af4b385cf313f7530bb5fb50747da89678ffda1262b0b416c756a1a0d996b2635acf26176442112a8542fa044c9919cb2ae0004d2bc443ffbe825967776c650c8977121d7164007a2cae9005667ea0a45c3b723e8aa994bd98a6d80d0f2650c8bc9c8582a90b8ad9be27756e37107084b1447762e3ed835af44f0b06254ac7b86e8374bb31588207046a9ae6adb708b0ef9c86b1b99be4e3f65c8
        else
          0x2cd40b70575a058b16e90bcd867077140a93363620553f953d1a9db73dbbe85948562c166ff24a5c0a306e5d841b2562767f47a6493f7fd250e59d7d9303961d5e6076ab482872f795c611141a9294f8445a0faf03a4a84585840a378111d0316c33ae94a02a3cbc811e4365b23e799a9e3d70e7767d53b5b40e909479b8b07caadc25bc5ee9ce885918a5bd1064d186900bddfe74baa81b2cc4135757f8397444192fe114101914905a6cdea71b2d28128136901a68ee030750efb4a12f62e44fc6209d2b9964081147cbf79ce8ca5f374d0677b111efe3b2bd96fa6588d8b629d0ea7079d42731acaa56e12eb59ff39c2f5fac4c68eb084179fab74f22d42d310bb53ea838009e40fe301488923ba37af08b7602ef8b9a6a914b695c2674bb16e30631707f60ec1636729f497ed69f08cd84ea12a460051f150328aaa452190e1903985d0d18e70c744c2d4b639b923c32fa412fd429c0194a46f8541877f771d429b054ed729b02f4cf0d54c9a0483acb1214832d5896a7255d57abfcf10e46523f8d3946ee553fe472c59971f2531d7b8a8f0f4001023804c36f09342fd480996c6375b6d8a00564e2f583d93f5339ead9e717d282ca3e2a7b571cfb006d0454182ea0c9976d5eff6c31a1378ec85de57f5eae752c3730853004565aacca1eebf2af072edd60561619c123e3ff8ea3062423a66dd50ca79585fd7399cbfe
    else
      if q < 5 then
        if q < 4 then
          0x9c262bb22a65171c1d818fd669224de76c024c75741896fc7649f6c672dc761d3775e7c496a2aa81793d4c84b259d29320380bf91b064fbb46171e873313340a13fd30c327c851e88f80045da0653eec362a15eb9217a5873c3e93717d614e16a5d09618723fef519f0981c4aa04bb0731c437e6adccbcaf272a277439119bd71b12ebb50a23d3004bcab26780b656fe68dd45bb8bc401ad80e21436014db8893389b61880b7ece9920507d890ba77cd214fb8c5725b01e503fd6b3097fe8ebd05c5b7ef0685ae278ecc97a7483350916661e09d07650c4c1c713175178f539a9fbbf2ce4a2e21850beacc8111efe78e51b75bc5670396c0ae42bf109bb6c9826dddebba011a9af54d8570f40b4c484c745385636b08c285920222000b3b9a596923fbd632f5df1711ae3f2fab9ce3d517f075c04c54e7dd676c83fb9819b81798fac6b636fab16a2e9c259100832d8d3201ff7e3b96f77d13bfd85b3fc3b4c62787a2eb28fac29e37d3a8f9589f8eabb4bc51609faa705b845460adb419ac2415a767d82eb9447a2d31bd28897416706dd77536221b1d6e2a592f547fddfed221aea2e94181e361acd7e9224ddc30d4837b13adb4340665495e4a3169465806546f9eb57f019925b081d0c8a317763b5716eba716db4c5b97232d529e4723e70b49d142399ec8c704b4969320b98c9a2f6b10620b224b088e3ab5359f938dc4
        else
          0x4e4d4be449dcf0ca971001666a704bf11e10b3836069d2674e08e06e2ec20e703d489fb80ad2204775702c3716ae87d84df5f2c56f8b93b937e5f4b3a83aa94f0d76582c652a159f737c3231292254cd1cfdcfc100350e2680079fa55461172e57a52b404f46dac3049131bf7ec05a3b2e3062ef1add6339a4e6a6981d2474dd066e864c2db07418511647f88894726c0f0cd94b2d0993907f7467db1350f2961e6872b039d6366b76d6b034a33fb13691d188eb40d63b67a3a3ae77662339a79520bdfca7e7157231a56d6eb34a09e27d3dc381283b700754aabe4152ef8f0f26796b05a37f260f9888cd10b29857f04edca07c1e1e526f824efe3ea1fa67213042fefdb20b6e457bf16c3ba2f4dc856af2ef3e346b62049c23273c47bba845ab04f2115fb5e1ff3141c5b5025eb032385c028e9f8e81e6333c62e06a78615732fb0bf38ac8930f0cb3d3805db11a125458982b80bfee9860eac072b27b45329d14b630ad7380b850890364a36c7ab4a8fb36b976afafd787035c5a743deeb493d34cf3640701755f9f15e615994fad37b1778eadfdbb9a71050057075caa2b575ef29fa7ffcfdb43fdbc64a0b47fd4370ab28459c2479a05fa7f9c8947e6bb98c5b95a17c1fc22b2f0c2415a1b7b9687f74572655bf7894b82924262f552f09fb41493789798407e2b4d702266920579a2aff85ad5cb9f9ddbf70e703376b2
      else
        if q < 6 then
          0x287896a022e3dbdead65c7407f1d0bc04a5312f986d3a497673bc728291db93831d8901700081ea244f542ada0f9cd679313f95d2118a86e82f2f463993e9b6c7c827d405810c5a149c6fb03a2edb3ce591d962f2d7cfac3abca9498575432a8348b534e0bbccf6115f37b2b9fc89a6f4200979b8a9150a4067266577f497525b12d40aba39c24aeb180ec5c13d4a6451268bb3570a25e8da5aff1899dda2439498a021c37d5a673836948c502b733d3a22b215fa55425cd877b77aa39d460c176b2ae0171bb843c7ee505057703232973757a0e2592f7fd9ff80af29f36575d21185a1686e5d64e1fe0934d0a3efa4717028dc64a17db362ce2e4c20ecb9f219c8997c060de37969287faa6952b5bb3a9039c38548e4f2025bf7a2231744a53504fb005a47e84aa96db799b10d1a3e814474ae30f8efbff50b208974c2927ec1a168bf2624cfd6b1666fe496241eecc38ab67c9974b8520380621e578f5e43e008f37e46a0cbe493a46b7f0a318e568ad35538085d7aa7c59b31ae321b446752dbe320404b89b5a5c806b10a6617a1f6bb6c2e77d25762d67f139cba9b8827f346f6d640c8fa748a5c203ad0df0ade199022a463a61b7b135b3d67c7986633b192c8d151cc27ab28b31059156a993756191543c4131d7574ae8e874902be3904f40b301426dd94a16950d142aad3396a3416f865ddffbadade9d8222a080f1b
        else
          0x6c1c227a0a7912936827cb3d751726031b32c1534faacf393dd5d51789d9ac42194b40794237b469a0f04fbab137996d2f4497051b433a69a8cdbe181f24e5d8244a7c202e2826715768326ca30ed0930e1c3e7381e1ac385e7d59343b4f63637ae5f754827ac7b740dbdebf0822f21b3a059f685b6d30596b66d7ca17609fcf58963f0359b82271a5d4c2950950cb2d724ff698518c4ab8385991e332b2ca93ac6fc0c06b2892e1aab70a95a9aa2b071026412b3efe5abb748517c820a32ec446d629a67c9176231574d064381478f650249d8a54655907766f38251c13390803c66ab66540003079765dcfa814921e71706139371915992b41f78a7ee26f9221cafd71478c04034065966178703a6a5a92ee580abdea1b7dbfb58d172037f66c204c77a433e5b4397f69b579ecfc8291e0870eaec1843da02829fb07b0d627093c25b002192aab24782208343d68894aa5e36e724fd50a95c703fdb48ec15f6c469bfb089424d01a95657559f6357192388da28138ec2f28962571b0d1226b0379ff326024d1ee7470797a0823c2ff68f3770a9958ba6a28b56b8e64f04af96362d11b832899389782365c5f90fb7d1c66c86e85f626d75204e5740d38b116a469f215001c385e12e792462e416bee9566bb15a49316ed8cac64245ccec6b03379316c5637100a18a514ecb1aedc766277ff2e5aa55e2e69cb026d52aecdf1
  else
    if q < 10 then
      if q < 8 then
        0x2d6d9e6d1bf3430a902778b698688b879386bb346c7f2f034183cb8a2027e5d6730cdbc99bda78e4ac3871e4a4105d5e1fb97d6db06b1b862fea99465dbbaf2953b5137268a198763c8b98746e8e85aeae2f6bbf6f8d006145a396e44e811cf704e82eba8de0ac938de996293ae4aea55651c3f404b0d916a63e9b03aea1ac5e7d8a54f553c946832eb688b422cc9cb108203134543f5e0039613378a4a902aa18a5187c72930b400fc8af9fb4a4aa4e35fb5bf71bcabcb22165954d9249e2004abbfe0a51da187e09be9c8a3acb10830de85a592a639155ae58875e003f387e2ce9b60d178b48be6138c0229b272bf613c7274e258106f97ae3906b2d413e8d6e31336612b132e6534c986167f9eadba78c501b119674c349b85c0e874b97f22af0a477a7f245727c1322c2434dedac89ae0c9845a4766187d3544f1248d9d3918cbfa190e6a206ab6ddfb48f228acf8634e933833aec3c8ded039788f893dc18424f657316620c5dc2a2471eaf92ca6f4df6fb7bce08e1256525729d291ece56d91c90438c010339cd11f871bab12fa445d5a495b85e628e552814a8cb1100a0cd26fe5007d343a245736c832b7cf337528fe3aba3491d3b0dc79703c978053a41cba19103704f6f0720c389c6c2f4596fb9c83377939f72f53c947d0e93300e0aafaf8ba81e7d5d2d8635b41554f6744bc08c6a0746efa4c4cc1354ae7b8a
      else
        if q < 9 then
          0x717b5be6639eb2ae732f7df32e4b37526f68c1a02271f1aca235eab76c4033618f3c6e177b213b235001449c62fd19da0f19960f3fa9d10f874095903bd4f8e9b031b59772d56596721e83bcaf3d7cfa7a46332c97bba82123096c4d66ec5ee50a64762d2938957c5506c01ba8e7f8ac846af2f358d69ffc4d7935348035abb67320bd0311564de358332ed738bbc01d16232eb477a454544b416a0635e4e4c943fceab57f4e34cfad81b6961d4569df0d36293c1f2295b24d2b8283814a294247025ba31301bf42a75b17988cf938c3ac9c2101254020136f4bccc1329050879baede4b5c49958001f68ba5013741c33f30c89c1e914e08b45da18d16e6e01d35c57ac389f3c0cf1a8d31357f564b5f25e4e0763448711e54b0e4514e1e9f726622a07ba666995e026b194584f0ad9b4390ed43b31f68de554ac6149d16622da776b0b077fbf8afa76ecf24332bed6f63fca94b5f162f4570e460a4759b80fd612d5e8996552b9bb2a519e35d874c3623acb46f6f1a388879de9d3300c0b9d1570eb84a9b91e1b32abd3ee390a7de4e8c023d2c102c08a22173068e068124cc24780126254e9593ab575f1333a3de846f4a964eb3a7f5a7138a588274a9d3df6ba81cae94b7afb20ab1c6d3139c6fc61dbb9cee00ad54c3ac6f2e0d8f494397172db7fb0cb2d8643e18fe01a9637dce1dc2f8a2318d14eaabb62b9a46ffd027
        else
          0x61838992258dcd5a6fb7c4c3900648d296ad141049f103ae3d0eb3e07931de3f7b123cef0e40bf1c783d56484050ddb8a0389900323af0a4243c3b953eaf3e621e95ac502d8affd31160b25a42a5357b9047f6986b2d206439da51d4400e5729191ad06f2bdd7c7d75764d787d54e9d45dbdc99502000fd412dba47c435a77f39027fd1707a36a9a2dbc24855514f9a274fcbc1b4171e462160d8585b3e2145e098a28320b4706e0a90ddd53664d542402726fbe8858bb3aac75aa0535440b4470998d461b293f3c88a623e55b30abf543542a0b3edd552699b143b92966bdf99eba873b97299168909f50d7a90ae99f80f03de4afdb1ff42479f5a722ef060036180e654519e35aa5aa6ba42dcb89f7a35126fe5e2a33f9293938ae3ea0ef11875f0974743913be0d15557e9f48df3799d2bd9d0b1d2ca5815b1b8f840d6e59064a5a703663b4827159ad5f1fa4d03f07bfb373048e9aee117e7e324d14783f7242b0ec1fa187db1b8ee95347d6b0579e0d2f03759f6e13a1b93d9c1f1d77df2277697c42ffff845ffb3e788aa40a1768f17f9c72fcb3b6a0f9c8df1b302f046cd23b1d02202b90194cc54684c76ebf43b41b41975a6ea697a9f989947634f944c2a9c98d99c7d003512fc7341234c211f63b119243ec541278a5b373931e510c48e75932a7670284ca0e5e829764e5759559e25ae7ff719168c3d82fc1bbeb
    else
      if q < 12 then
        if q < 11 then
          0x91c989340a12e84746e6d7a42ab8c2106c1841476cd1cc5cad3c13f162a39f7556575790af394f40267a0d5319e790064d66a30b3fc7f2fe7df840a815a463cf108d1e867a3739a6131866c0542aa4cbaf5277f4a7d409bda4a2424d2f12d1915ad7322645a6be5284925deb3c253284521a3e0b5cb0a1602aa0096194e5b04a1c4c54b066ad98b2629f8bbe4a7450c1871afbe37ab52fe1a451be17a2f922dd8ce44db9ab7b42b96a0799047696d4e047f882764114d220326d256b6ce714be9d2d375f91f8ec6f4de83e43602033113d8f52ef2586f7780aba59ad3c235edc4925ac2321b288938a7413c18bf6452d26c1e2da2e3f3fb4599052b8a54f600e49c4e8c21d188a3d25292708b45ee01daae10a3b940f77135caed6fba6b7be3b50dfd5f1a74130ba4239893132a514432f95fbc76372bcf9212c3c8a761ae4e6023f60d359da55d85e6811d02190b0aea04642875025eea80181ac02a365ca9c5a74c17567054d86297cd4a093b021df6e4289a21739eb150dde52e28703a82e19e10c6a061c5e3f7f5e6c0c47240ec38f9d7d694e7bfc7b6cfb27520565226165f8de16774bae6763448dc86951e598aad1470c43704890b08912f234e8ce7547af58571b589c2f0ed8d05d26cb38763636c67453b58bb656e6082a61757d2fa743a385a9f631110e7ce75268b559f66b49b92731499a2c8c5294b80b787a0d
        else
          0x5bcd5acc9e0f58ce1a0295369f08fc3e896128a89fd3951f1e3f20cc952da168a0be0de79b3f54028006b841544309023f5a682896eaa3f2172686a407ca6fe612fb3de810f4b7393fbfe5951d84e4c61c8ac50fae24190160488a6b65f431ea709b9dae08693c17a7fd3fe0323253a5284214ff8aff704c0fe5f2471131277d222f524886c8a28a8420798f67b6456d9b03172090c339e35bdba42e8689836829fbedd121a122f69e72303840b22c4247fb6e8548c948382dc2a976695edf19608c7a172368d7d41dbaf96c9c6a0023a381975569f88cc366421a67230595575b3b6dbc087af3e088e852a75b1881466cb6d4dd0cd317a10eab844703d218371ed40e48079beabc1e5de6ea27e75438294de31f1e38bc0aa6e8802e7360102d6a460273218df5a54b8e954a3212bc2a7089dab47463c5ac5441dc687049995d9e0b5a0452e5cde362b1ec321e62c7c86a278dd74d781aa094542b7f3e0ddf1e60cf8e6b1aaea10956b90607add11c01901172854a278ecc26f0d0c918a0807c2c964c9d4b65846e9793a226a03a97a318bcfb480314a80e175679873c8653a9a63f912b3b750ab59ccf735c8a8d261e8a2c863e9cb150a18ca687502f2b5bf4729e481667e46fb5a14402083d690351245329361641d0a9ae1587665000ea06053a3e11488360e782eab88f844fdc0c21ea9d4008952af36a7b07721181d05c
      else
        if q < 13 then
          0x206accef770f487898f52a6e7325365f841d05387acbe4953d902fca71b4b56669ce5cb49ee118444d43295a0621c7f28ebfb40a6031fd86337855ab36c337a813c49a6d5772195d8093d7e5a83815733323238e93bf49334ec6b55040da7a7440507148278dfbe0722597313412a6da8f0e36021c91de5a5f40b1be142e9595485765dd792213bab437e3f306a0f4b6557ccd4115516d96684576f7219c9eeb6bba1fe2802bcc8b336cca2d3e8bd6aaa168ecc875ce6665155f9a21711fa83cab74ff0f7e864ecd7d6653ab435ad1a68430c3a189f900997807aea9b111fd430ab7cf336aac1db8a95c3a1510458a12296381f31f70807f088af567a3792ed724251723821ed96981bb3dfe857065f81ac893f4af1c990caacf4a713d0a5b022ccd4e5b487140e0272d1724539e1b861098691e66a9c6f36ec5486487d2bb075adb57c23a090aba5e8aa91d5152746224685183228cfc353802feddae3890798f72127e184b0d5ba6033d826b44f3d987225a5506ae0e728eddd2c44fa026681c5c25a26931e201260855bf286dd1f024b66c5675e4742d58f955ea93ae983e6cccd4822656049daa623e5971321c274a0b36407ee83870ab458f552a7bd27c767e93951af1e2936937901438250f60b3b1974185a9e379b4ee7a1e841f351550834c91ab6fb1dfaa06a2858ed994d3a2dfeaf3a24cc2bb3a7a484884496187
        else
          0x32cca81a59b07c1e761acb437851c0fd7aa4916814dda13481600e44482331a497616364461756cdb1935a451ed3e1a2129eec0d8b81bc0a25f745f948000eab3113f1e9666c2f894b8741e4429ed24ba50e78e51da02fa427e9917e02d441a0222036a7b2b12fb52c3447b39f9a6d690be0cb9220d0751c8edac1a958067ab095e6c5a2284181347dadca5748708936202e4cd859d753c909691e3e24db80cc685c20847e6c8bac947bdda92be001112536baa78dd20232694f631048b0ba649cd1d11d52446ad892b4caf083161d95a291a292667ddd240b24ec04aecd928002518afc03d516e52abd5bc56854a9dc4e455029a3f10be93b384edb8b894409aaf6fee860b55a3920d50ee096d46eb359bad012307e88ad1ab458a3


private def pval (n : ℕ) : ℕ :=
  (packed (n / 128) >>> (32 * (n % 128))) % (2 ^ 32)

private def stepAt (n d : ℕ) (s : ℤ) (f : ℕ → ℤ) : ℤ :=
  if 2 ≤ d ∧ d ≤ 2 * n ∧ d % 2 = 0 then s * f (n - d / 2) else 0

private def nstepF (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range 34).map fun i =>
    let j := i + 1
    let s := (-1 : ℤ) ^ (j + 1)
    stepAt n (j * (3 * j - 1)) s f +
      stepAt n (j * (3 * j + 1)) s f).sum

private def nstep (n : ℕ) : ℤ :=
  nstepF n (fun k => (pval k : ℤ))

private theorem list_range_map_sum (m : ℕ) (g : ℕ → ℤ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem sum_signedPentagonal_eq_nstepF {n : ℕ} (hn : n ≤ 1734) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range n, signedPentagonal (k + 1) * f (n - 1 - k)) = nstepF n f := by
  have h1 : (∑ k ∈ Finset.range n, signedPentagonal (k + 1) * f (n - 1 - k)) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range 34,
        ((if 2 * (k + 1) = (j + 1) * (3 * (j + 1) - 1) then (-1 : ℤ) ^ (j + 2) * f (n - 1 - k) else 0) +
         (if 2 * (k + 1) = (j + 1) * (3 * (j + 1) + 1) then (-1 : ℤ) ^ (j + 2) * f (n - 1 - k) else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    unfold signedPentagonal
    rw [Finset.sum_mul]
    let term : ℕ → ℤ := fun j =>
      ((if j ≠ 0 ∧ 2 * (k + 1) = j * (3 * j - 1) then (-1 : ℤ) ^ (j + 1) else 0) +
       (if j ≠ 0 ∧ 2 * (k + 1) = j * (3 * j + 1) then (-1 : ℤ) ^ (j + 1) else 0)) * f (n - 1 - k)
    have hzero_ge_35 : ∀ j, 35 ≤ j → term j = 0 := by
      intro j hj
      have h1' : ¬ (j ≠ 0 ∧ 2 * (k + 1) = j * (3 * j - 1)) := by
        rintro ⟨_, heq⟩
        have hmul : 35 * 104 ≤ j * (3 * j - 1) := Nat.mul_le_mul hj (by omega)
        omega
      have h2' : ¬ (j ≠ 0 ∧ 2 * (k + 1) = j * (3 * j + 1)) := by
        rintro ⟨_, heq⟩
        have hmul : 35 * 106 ≤ j * (3 * j + 1) := Nat.mul_le_mul hj (by omega)
        omega
      simp [term, h1', h2']
    have hzero_ge_k : ∀ j, k + 2 ≤ j → term j = 0 := by
      intro j hj
      have h1' : ¬ (j ≠ 0 ∧ 2 * (k + 1) = j * (3 * j - 1)) := by
        rintro ⟨hj0, heq⟩
        have h2 : 2 ≤ 3 * j - 1 := by omega
        have hmul : j * 2 ≤ j * (3 * j - 1) := Nat.mul_le_mul_left j h2
        omega
      have h2' : ¬ (j ≠ 0 ∧ 2 * (k + 1) = j * (3 * j + 1)) := by
        rintro ⟨hj0, heq⟩
        have h2 : 2 ≤ 3 * j + 1 := by omega
        have hmul : j * 2 ≤ j * (3 * j + 1) := Nat.mul_le_mul_left j h2
        omega
      simp [term, h1', h2']
    have hsplit : ∑ j ∈ Finset.range (k + 1 + 1), term j = ∑ j ∈ Finset.range 35, term j := by
      calc ∑ j ∈ Finset.range (k + 1 + 1), term j
          = ∑ j ∈ Finset.range (max (k + 2) 35), term j := by
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro j _ hnot
            exact hzero_ge_k j (by simp only [Finset.mem_range] at hnot; omega)
        _ = ∑ j ∈ Finset.range 35, term j := by
            symm
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro j _ hnot
            exact hzero_ge_35 j (by simp only [Finset.mem_range] at hnot; omega)
    change ∑ j ∈ Finset.range (k + 1 + 1), term j = _
    rw [hsplit, Finset.sum_range_succ']
    simp only [term, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.succ_ne_zero, not_false_eq_true, true_and, add_mul]
    congr 1 <;> split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  unfold nstepF
  rw [list_range_map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · unfold stepAt
    set d := (j + 1) * (3 * (j + 1) - 1)
    by_cases hd : 2 ≤ d ∧ d ≤ 2 * n ∧ d % 2 = 0
    · rw [if_pos hd]
      have hk_lt : d / 2 - 1 < n := by omega
      rw [Finset.sum_eq_single (d / 2 - 1)]
      · have heq : 2 * (d / 2 - 1 + 1) = d := by omega
        have hsub : n - 1 - (d / 2 - 1) = n - d / 2 := by omega
        rw [if_pos heq, hsub]
      · intro k _ hkne
        have : 2 * (k + 1) ≠ d := by omega
        rw [if_neg this]
      · intro habs; exact absurd (Finset.mem_range.mpr hk_lt) habs
    · rw [if_neg hd]
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have : 2 * (k + 1) ≠ d := by omega
      rw [if_neg this]
  · unfold stepAt
    set d := (j + 1) * (3 * (j + 1) + 1)
    by_cases hd : 2 ≤ d ∧ d ≤ 2 * n ∧ d % 2 = 0
    · rw [if_pos hd]
      have hk_lt : d / 2 - 1 < n := by omega
      rw [Finset.sum_eq_single (d / 2 - 1)]
      · have heq : 2 * (d / 2 - 1 + 1) = d := by omega
        have hsub : n - 1 - (d / 2 - 1) = n - d / 2 := by omega
        rw [if_pos heq, hsub]
      · intro k _ hkne
        have : 2 * (k + 1) ≠ d := by omega
        rw [if_neg this]
      · intro habs; exact absurd (Finset.mem_range.mpr hk_lt) habs
    · rw [if_neg hd]
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have : 2 * (k + 1) ≠ d := by omega
      rw [if_neg this]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock0 : ∀ i : Fin 64,
    pval (1 + i.val) < M_all ∧ ((pval (1 + i.val) : ℤ) - nstep (1 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock1 : ∀ i : Fin 64,
    pval (65 + i.val) < M_all ∧ ((pval (65 + i.val) : ℤ) - nstep (65 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock2 : ∀ i : Fin 64,
    pval (129 + i.val) < M_all ∧ ((pval (129 + i.val) : ℤ) - nstep (129 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock3 : ∀ i : Fin 64,
    pval (193 + i.val) < M_all ∧ ((pval (193 + i.val) : ℤ) - nstep (193 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock4 : ∀ i : Fin 64,
    pval (257 + i.val) < M_all ∧ ((pval (257 + i.val) : ℤ) - nstep (257 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock5 : ∀ i : Fin 64,
    pval (321 + i.val) < M_all ∧ ((pval (321 + i.val) : ℤ) - nstep (321 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock6 : ∀ i : Fin 64,
    pval (385 + i.val) < M_all ∧ ((pval (385 + i.val) : ℤ) - nstep (385 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock7 : ∀ i : Fin 64,
    pval (449 + i.val) < M_all ∧ ((pval (449 + i.val) : ℤ) - nstep (449 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock8 : ∀ i : Fin 64,
    pval (513 + i.val) < M_all ∧ ((pval (513 + i.val) : ℤ) - nstep (513 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock9 : ∀ i : Fin 64,
    pval (577 + i.val) < M_all ∧ ((pval (577 + i.val) : ℤ) - nstep (577 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock10 : ∀ i : Fin 64,
    pval (641 + i.val) < M_all ∧ ((pval (641 + i.val) : ℤ) - nstep (641 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock11 : ∀ i : Fin 64,
    pval (705 + i.val) < M_all ∧ ((pval (705 + i.val) : ℤ) - nstep (705 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock12 : ∀ i : Fin 64,
    pval (769 + i.val) < M_all ∧ ((pval (769 + i.val) : ℤ) - nstep (769 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock13 : ∀ i : Fin 64,
    pval (833 + i.val) < M_all ∧ ((pval (833 + i.val) : ℤ) - nstep (833 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock14 : ∀ i : Fin 64,
    pval (897 + i.val) < M_all ∧ ((pval (897 + i.val) : ℤ) - nstep (897 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock15 : ∀ i : Fin 64,
    pval (961 + i.val) < M_all ∧ ((pval (961 + i.val) : ℤ) - nstep (961 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock16 : ∀ i : Fin 64,
    pval (1025 + i.val) < M_all ∧ ((pval (1025 + i.val) : ℤ) - nstep (1025 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock17 : ∀ i : Fin 64,
    pval (1089 + i.val) < M_all ∧ ((pval (1089 + i.val) : ℤ) - nstep (1089 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock18 : ∀ i : Fin 64,
    pval (1153 + i.val) < M_all ∧ ((pval (1153 + i.val) : ℤ) - nstep (1153 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock19 : ∀ i : Fin 64,
    pval (1217 + i.val) < M_all ∧ ((pval (1217 + i.val) : ℤ) - nstep (1217 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock20 : ∀ i : Fin 64,
    pval (1281 + i.val) < M_all ∧ ((pval (1281 + i.val) : ℤ) - nstep (1281 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock21 : ∀ i : Fin 64,
    pval (1345 + i.val) < M_all ∧ ((pval (1345 + i.val) : ℤ) - nstep (1345 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock22 : ∀ i : Fin 64,
    pval (1409 + i.val) < M_all ∧ ((pval (1409 + i.val) : ℤ) - nstep (1409 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock23 : ∀ i : Fin 64,
    pval (1473 + i.val) < M_all ∧ ((pval (1473 + i.val) : ℤ) - nstep (1473 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock24 : ∀ i : Fin 64,
    pval (1537 + i.val) < M_all ∧ ((pval (1537 + i.val) : ℤ) - nstep (1537 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock25 : ∀ i : Fin 64,
    pval (1601 + i.val) < M_all ∧ ((pval (1601 + i.val) : ℤ) - nstep (1601 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock26 : ∀ i : Fin 64,
    pval (1665 + i.val) < M_all ∧ ((pval (1665 + i.val) : ℤ) - nstep (1665 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlock27 : ∀ i : Fin 6,
    pval (1729 + i.val) < M_all ∧ ((pval (1729 + i.val) : ℤ) - nstep (1729 + i.val)) % (M_all : ℤ) = 0 := by
  decide +kernel


private theorem checkedAll (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1734) :
    pval n < M_all ∧ ((pval n : ℤ) - nstep n) % (M_all : ℤ) = 0 :=
  if h0 : n ≤ 64 then by
    have h := checkedBlock0 ⟨n - 1, by omega⟩
    rwa [show 1 + (n - 1) = n by omega] at h
  else
  if h1 : n ≤ 128 then by
    have h := checkedBlock1 ⟨n - 65, by omega⟩
    rwa [show 65 + (n - 65) = n by omega] at h
  else
  if h2 : n ≤ 192 then by
    have h := checkedBlock2 ⟨n - 129, by omega⟩
    rwa [show 129 + (n - 129) = n by omega] at h
  else
  if h3 : n ≤ 256 then by
    have h := checkedBlock3 ⟨n - 193, by omega⟩
    rwa [show 193 + (n - 193) = n by omega] at h
  else
  if h4 : n ≤ 320 then by
    have h := checkedBlock4 ⟨n - 257, by omega⟩
    rwa [show 257 + (n - 257) = n by omega] at h
  else
  if h5 : n ≤ 384 then by
    have h := checkedBlock5 ⟨n - 321, by omega⟩
    rwa [show 321 + (n - 321) = n by omega] at h
  else
  if h6 : n ≤ 448 then by
    have h := checkedBlock6 ⟨n - 385, by omega⟩
    rwa [show 385 + (n - 385) = n by omega] at h
  else
  if h7 : n ≤ 512 then by
    have h := checkedBlock7 ⟨n - 449, by omega⟩
    rwa [show 449 + (n - 449) = n by omega] at h
  else
  if h8 : n ≤ 576 then by
    have h := checkedBlock8 ⟨n - 513, by omega⟩
    rwa [show 513 + (n - 513) = n by omega] at h
  else
  if h9 : n ≤ 640 then by
    have h := checkedBlock9 ⟨n - 577, by omega⟩
    rwa [show 577 + (n - 577) = n by omega] at h
  else
  if h10 : n ≤ 704 then by
    have h := checkedBlock10 ⟨n - 641, by omega⟩
    rwa [show 641 + (n - 641) = n by omega] at h
  else
  if h11 : n ≤ 768 then by
    have h := checkedBlock11 ⟨n - 705, by omega⟩
    rwa [show 705 + (n - 705) = n by omega] at h
  else
  if h12 : n ≤ 832 then by
    have h := checkedBlock12 ⟨n - 769, by omega⟩
    rwa [show 769 + (n - 769) = n by omega] at h
  else
  if h13 : n ≤ 896 then by
    have h := checkedBlock13 ⟨n - 833, by omega⟩
    rwa [show 833 + (n - 833) = n by omega] at h
  else
  if h14 : n ≤ 960 then by
    have h := checkedBlock14 ⟨n - 897, by omega⟩
    rwa [show 897 + (n - 897) = n by omega] at h
  else
  if h15 : n ≤ 1024 then by
    have h := checkedBlock15 ⟨n - 961, by omega⟩
    rwa [show 961 + (n - 961) = n by omega] at h
  else
  if h16 : n ≤ 1088 then by
    have h := checkedBlock16 ⟨n - 1025, by omega⟩
    rwa [show 1025 + (n - 1025) = n by omega] at h
  else
  if h17 : n ≤ 1152 then by
    have h := checkedBlock17 ⟨n - 1089, by omega⟩
    rwa [show 1089 + (n - 1089) = n by omega] at h
  else
  if h18 : n ≤ 1216 then by
    have h := checkedBlock18 ⟨n - 1153, by omega⟩
    rwa [show 1153 + (n - 1153) = n by omega] at h
  else
  if h19 : n ≤ 1280 then by
    have h := checkedBlock19 ⟨n - 1217, by omega⟩
    rwa [show 1217 + (n - 1217) = n by omega] at h
  else
  if h20 : n ≤ 1344 then by
    have h := checkedBlock20 ⟨n - 1281, by omega⟩
    rwa [show 1281 + (n - 1281) = n by omega] at h
  else
  if h21 : n ≤ 1408 then by
    have h := checkedBlock21 ⟨n - 1345, by omega⟩
    rwa [show 1345 + (n - 1345) = n by omega] at h
  else
  if h22 : n ≤ 1472 then by
    have h := checkedBlock22 ⟨n - 1409, by omega⟩
    rwa [show 1409 + (n - 1409) = n by omega] at h
  else
  if h23 : n ≤ 1536 then by
    have h := checkedBlock23 ⟨n - 1473, by omega⟩
    rwa [show 1473 + (n - 1473) = n by omega] at h
  else
  if h24 : n ≤ 1600 then by
    have h := checkedBlock24 ⟨n - 1537, by omega⟩
    rwa [show 1537 + (n - 1537) = n by omega] at h
  else
  if h25 : n ≤ 1664 then by
    have h := checkedBlock25 ⟨n - 1601, by omega⟩
    rwa [show 1601 + (n - 1601) = n by omega] at h
  else
  if h26 : n ≤ 1728 then by
    have h := checkedBlock26 ⟨n - 1665, by omega⟩
    rwa [show 1665 + (n - 1665) = n by omega] at h
  else
  if h27 : n ≤ 1734 then by
    have h := checkedBlock27 ⟨n - 1729, by omega⟩
    rwa [show 1729 + (n - 1729) = n by omega] at h
  else
    by omega

private theorem a_zero : a 0 = 1 := by
  unfold a
  have : Unique (Nat.Partition 0) :=
    { default := ⟨0, by simp, by simp⟩
      uniq := fun p => by
        ext1
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < x := p.parts_pos hx
        have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
        rw [p.parts_sum] at hle
        omega }
  exact Fintype.card_unique

private theorem pval_eq_mod : ∀ n ≤ 1734, a n % M_all = pval n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [a_zero]; decide +kernel
    · have h1 : 1 ≤ n := by omega
      have hrec := partition_pentagonal_recurrence h1
      rw [sum_signedPentagonal_eq_nstepF hn (fun k => (a k : ℤ))] at hrec
      have hstep_mod : ((a n : ℤ) - nstep n) % (M_all : ℤ) = 0 := by
        rw [hrec]
        unfold nstep nstepF
        have hcong : ∀ k < n, ((a k : ℤ) - (pval k : ℤ)) % (M_all : ℤ) = 0 := by
          intro k hk
          have hk_eq := ih k hk (by omega)
          have hmod : (a k : ℤ) % (M_all : ℤ) = (pval k : ℤ) % (M_all : ℤ) := by
            have : (a k % M_all : ℕ) = (pval k % M_all : ℕ) := by
              rw [hk_eq, Nat.mod_eq_of_lt]
              rcases eq_or_ne k 0 with rfl | hk0
              · decide +kernel
              · exact (checkedAll k (by omega) (by omega)).1
            exact_mod_cast this
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
        have hstepAt_cong : ∀ (d : ℕ) (s : ℤ),
            (stepAt n d s (fun k => (a k : ℤ)) - stepAt n d s (fun k => (pval k : ℤ))) % (M_all : ℤ) = 0 := by
          intro d s
          unfold stepAt
          split_ifs with hd
          · have hlt : n - d / 2 < n := by omega
            have hc := hcong (n - d / 2) hlt
            rw [← mul_sub]
            exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hc) s)
          · simp
        have hlist_sub : ∀ (L : List ℕ) (f g : ℕ → ℤ),
            (∀ x ∈ L, (f x - g x) % (M_all : ℤ) = 0) →
            ((L.map f).sum - (L.map g).sum) % (M_all : ℤ) = 0 := by
          intro L f g hL
          induction L with
          | nil => simp
          | cons x xs ihL =>
            simp only [List.map_cons, List.sum_cons]
            have hx := Int.dvd_of_emod_eq_zero (hL x (by simp))
            have hxs := Int.dvd_of_emod_eq_zero (ihL (fun y hy => hL y (by simp [hy])))
            have : (f x + (xs.map f).sum) - (g x + (xs.map g).sum) =
                (f x - g x) + ((xs.map f).sum - (xs.map g).sum) := by ring
            rw [this]
            exact Int.emod_eq_zero_of_dvd (dvd_add hx hxs)
        apply hlist_sub
        intro i _
        have hA := Int.dvd_of_emod_eq_zero (hstepAt_cong ((i + 1) * (3 * (i + 1) - 1)) ((-1 : ℤ) ^ (i + 1 + 1)))
        have hB := Int.dvd_of_emod_eq_zero (hstepAt_cong ((i + 1) * (3 * (i + 1) + 1)) ((-1 : ℤ) ^ (i + 1 + 1)))
        have : (stepAt n ((i + 1) * (3 * (i + 1) - 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (a k : ℤ)) +
                stepAt n ((i + 1) * (3 * (i + 1) + 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (a k : ℤ))) -
               (stepAt n ((i + 1) * (3 * (i + 1) - 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (pval k : ℤ)) +
                stepAt n ((i + 1) * (3 * (i + 1) + 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (pval k : ℤ))) =
               (stepAt n ((i + 1) * (3 * (i + 1) - 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (a k : ℤ)) -
                stepAt n ((i + 1) * (3 * (i + 1) - 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (pval k : ℤ))) +
               (stepAt n ((i + 1) * (3 * (i + 1) + 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (a k : ℤ)) -
                stepAt n ((i + 1) * (3 * (i + 1) + 1)) ((-1 : ℤ) ^ (i + 1 + 1)) (fun k => (pval k : ℤ))) := by ring
        rw [this]
        exact Int.emod_eq_zero_of_dvd (dvd_add hA hB)
      have hchk := checkedAll n h1 hn
      have hdiff : ((a n : ℤ) - (pval n : ℤ)) % (M_all : ℤ) = 0 := by
        have h1' := Int.dvd_of_emod_eq_zero hstep_mod
        have h2' := Int.dvd_of_emod_eq_zero hchk.2
        have : (a n : ℤ) - (pval n : ℤ) = ((a n : ℤ) - nstep n) - ((pval n : ℤ) - nstep n) := by ring
        rw [this]
        exact Int.emod_eq_zero_of_dvd (dvd_sub h1' h2')
      have hmodZ : (a n : ℤ) % (M_all : ℤ) = (pval n : ℤ) % (M_all : ℤ) := by
        have hd := Int.dvd_of_emod_eq_zero hdiff
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiff
      have hmodN : a n % M_all = pval n % M_all := by exact_mod_cast hmodZ
      rw [hmodN, Nat.mod_eq_of_lt hchk.1]

private def wit169 : Array ℕ := #[28, 0, 2, 3, 181, 4, 76, 5, 57, 229, 139, 6, 58, 84, 532, 7, 222, 258, 319, 71, 260, 61, 8, 132, 123, 67, 129, 30, 95, 256, 9, 254, 47, 150, 356, 52, 162, 128, 500, 62, 160, 283, 10, 53, 423, 172, 55, 18, 366, 176, 56, 767, 311, 174, 24, 43, 11, 112, 365, 549, 270, 130, 16, 36, 200, 294, 266, 225, 32, 141, 26, 45, 23, 168, 48, 146, 83, 12, 542, 368, 106, 81, 31, 314, 199, 64, 269, 121, 144, 39, 388, 94, 133, 349, 137, 179, 238, 87, 154, 25, 437, 13, 46, 236, 219, 68, 65, 152, 42, 183, 204, 135, 303, 558, 79, 239, 21, 197, 97, 74, 20, 340, 410, 88, 285, 60, 195, 402, 17, 196, 264, 49, 51, 82, 102, 14, 41, 27, 107, 44, 268, 224, 34, 358, 217, 169, 450, 185, 89, 377, 110, 125, 19, 122, 105, 521, 136, 22, 38, 54, 100, 78, 72, 683, 442, 124, 327, 343, 252]
set_option maxHeartbeats 4000000 in
private theorem wit169_ok : (List.range 169).all (fun r =>
    let n := wit169[r]!
    decide (n ≤ 1734 ∧ pval n % 169 = r)) = true := by
  decide +kernel
private def wit243 : Array ℕ := #[465, 0, 2, 3, 19, 4, 26, 5, 92, 361, 37, 6, 747, 137, 25, 7, 745, 285, 80, 564, 83, 548, 8, 49, 106, 55, 167, 266, 54, 201, 9, 59, 65, 496, 77, 338, 129, 752, 31, 779, 23, 84, 10, 662, 410, 681, 282, 269, 708, 64, 305, 180, 309, 375, 17, 155, 11, 728, 99, 194, 35, 128, 185, 21, 856, 156, 115, 95, 324, 147, 143, 58, 268, 28, 551, 402, 235, 12, 107, 98, 79, 39, 263, 376, 449, 454, 514, 32, 44, 187, 207, 666, 101, 57, 27, 47, 46, 161, 519, 415, 801, 13, 51, 217, 127, 97, 50, 90, 347, 840, 337, 353, 360, 431, 41, 117, 183, 24, 139, 476, 75, 140, 85, 565, 73, 136, 198, 72, 67, 193, 116, 230, 304, 89, 123, 14, 334, 595, 111, 487, 87, 20, 18, 229, 164, 182, 78, 104, 387, 121, 231, 158, 251, 657, 216, 108, 102, 179, 132, 40, 34, 371, 189, 517, 391, 208, 253, 205, 573, 414, 247, 392, 283, 76, 720, 148, 15, 68, 177, 159, 33, 377, 303, 178, 379, 1086, 552, 100, 105, 358, 274, 29, 813, 526, 474, 52, 45, 66, 434, 204, 42, 330, 157, 144, 875, 86, 621, 88, 315, 279, 223, 91, 94, 499, 81, 120, 977, 134, 74, 250, 293, 126, 70, 170, 255, 199, 150, 69, 289, 578, 479, 16, 306, 349, 162, 332, 114, 239, 36, 224, 125, 561, 56]
set_option maxHeartbeats 4000000 in
private theorem wit243_ok : (List.range 243).all (fun r =>
    let n := wit243[r]!
    decide (n ≤ 1734 ∧ pval n % 243 = r)) = true := by
  decide +kernel
private def wit256 : Array ℕ := #[96, 0, 2, 3, 265, 4, 400, 5, 322, 250, 57, 6, 258, 293, 288, 7, 449, 567, 556, 897, 124, 655, 8, 178, 21, 304, 1734, 346, 510, 43, 9, 118, 682, 157, 405, 35, 416, 152, 175, 24, 305, 17, 10, 192, 84, 301, 45, 92, 465, 269, 552, 99, 597, 385, 103, 134, 11, 36, 1234, 169, 569, 85, 64, 165, 66, 93, 391, 60, 78, 362, 659, 51, 292, 48, 79, 603, 59, 12, 241, 168, 122, 238, 47, 121, 409, 104, 46, 220, 180, 208, 527, 394, 74, 172, 267, 164, 179, 216, 110, 234, 533, 13, 637, 81, 255, 313, 160, 54, 191, 144, 410, 222, 106, 150, 523, 20, 344, 71, 315, 68, 98, 219, 414, 1079, 117, 369, 427, 664, 109, 18, 448, 76, 26, 37, 28, 14, 133, 67, 176, 212, 200, 287, 65, 72, 339, 155, 300, 389, 353, 89, 290, 201, 303, 145, 314, 95, 529, 32, 318, 33, 70, 239, 758, 188, 126, 617, 25, 44, 744, 132, 170, 367, 112, 240, 184, 223, 15, 658, 86, 166, 337, 354, 42, 146, 141, 547, 31, 312, 62, 193, 129, 218, 298, 261, 27, 202, 384, 285, 151, 390, 128, 683, 264, 53, 55, 105, 455, 837, 253, 39, 198, 724, 58, 29, 439, 77, 116, 73, 40, 63, 187, 225, 341, 1040, 561, 61, 588, 102, 30, 83, 101, 16, 494, 114, 19, 423, 310, 195, 780, 463, 136, 636, 158, 324, 113, 52, 224, 296, 75, 87, 207, 210, 80, 162, 256, 566]
set_option maxHeartbeats 4000000 in
private theorem wit256_ok : (List.range 256).all (fun r =>
    let n := wit256[r]!
    decide (n ≤ 1734 ∧ pval n % 256 = r)) = true := by
  decide +kernel
private def wit289 : Array ℕ := #[779, 0, 2, 3, 96, 4, 905, 5, 17, 92, 429, 6, 398, 528, 400, 7, 502, 211, 122, 538, 487, 91, 8, 350, 707, 80, 245, 157, 33, 57, 9, 370, 147, 639, 222, 44, 392, 576, 201, 339, 121, 74, 10, 72, 124, 572, 455, 1562, 280, 20, 185, 54, 1350, 76, 475, 1563, 11, 40, 151, 36, 199, 123, 88, 70, 108, 101, 739, 118, 1731, 93, 244, 198, 221, 46, 290, 315, 363, 12, 59, 333, 1338, 67, 549, 295, 304, 128, 478, 102, 71, 592, 445, 100, 85, 142, 171, 815, 18, 208, 63, 23, 154, 13, 434, 52, 203, 133, 951, 116, 176, 179, 460, 212, 120, 30, 360, 107, 64, 492, 298, 630, 27, 520, 45, 829, 26, 49, 130, 139, 132, 192, 24, 112, 182, 268, 168, 14, 94, 388, 248, 226, 187, 1268, 1000, 239, 35, 99, 109, 55, 117, 260, 507, 322, 397, 254, 129, 514, 421, 205, 216, 861, 314, 229, 210, 1220, 206, 238, 84, 194, 183, 532, 237, 419, 34, 750, 1200, 383, 15, 409, 110, 250, 699, 435, 53, 713, 95, 61, 172, 134, 175, 259, 170, 202, 50, 785, 553, 31, 97, 103, 153, 437, 414, 19, 470, 141, 701, 81, 255, 471, 535, 247, 189, 115, 98, 148, 21, 306, 174, 235, 643, 637, 143, 137, 73, 69, 25, 138, 233, 371, 162, 406, 29, 16, 715, 78, 58, 282, 220, 287, 150, 214, 459, 426, 251, 188, 450, 640, 273, 825, 1199, 66, 28, 37, 319, 146, 75, 978, 243, 32, 714, 43, 82, 106, 39, 644, 227, 56, 518, 193, 219, 77, 209, 565, 178, 218, 83, 217, 503, 114, 86, 361, 286, 136, 641, 428, 1689, 181, 213, 42, 90]
set_option maxHeartbeats 4000000 in
private theorem wit289_ok : (List.range 289).all (fun r =>
    let n := wit289[r]!
    decide (n ≤ 1734 ∧ pval n % 289 = r)) = true := by
  decide +kernel


private theorem exists_of_wit (m : ℕ) (wit : Array ℕ) (hdvd : m ∣ M_all)
    (hok : (List.range m).all (fun r =>
      let n := wit[r]!
      decide (n ≤ 1734 ∧ pval n % m = r)) = true) :
    ∀ r < m, ∃ n : ℕ, Fintype.card (Nat.Partition n) % m = r := by
  intro r hr
  have h := of_decide_eq_true (List.all_eq_true.mp hok r (List.mem_range.mpr hr))
  refine ⟨wit[r]!, ?_⟩
  change a wit[r]! % m = r
  rw [← Nat.mod_mod_of_dvd (a wit[r]!) hdvd, pval_eq_mod wit[r]! h.1, h.2]

end OMA.P_mo_327108_H2

theorem OMA.solution : OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro M hlo hhi hpp hnp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  have hp' : p.Prime := hp.nat_prime
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp at hnp
    exact hnp hp'
  have hp_le : p ≤ 17 := by
    by_contra hgt
    have : 18 ^ 2 ≤ p ^ k :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) hk2)
    omega
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    have hp2 := hp'.two_le
    interval_cases p <;> first | exact absurd hp' (by decide) | omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hk8 : k = 8 := by
      have h1 : k ≤ 8 := by
        by_contra hgt
        have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : 8 ≤ k := by
        by_contra hlt
        have : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    subst hk8
    exact OMA.P_mo_327108_H2.exists_of_wit 256 OMA.P_mo_327108_H2.wit256 (by decide) OMA.P_mo_327108_H2.wit256_ok
  · have hk5 : k = 5 := by
      have h1 : k ≤ 5 := by
        by_contra hgt
        have : 3 ^ 6 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : 5 ≤ k := by
        by_contra hlt
        have : 3 ^ k ≤ 3 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    subst hk5
    exact OMA.P_mo_327108_H2.exists_of_wit 243 OMA.P_mo_327108_H2.wit243 (by decide) OMA.P_mo_327108_H2.wit243_ok
  · exfalso
    have h1 : k ≤ 3 := by
      by_contra hgt
      have : 5 ^ 4 ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 5 ^ k ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) h1
    omega
  · exfalso
    have h1 : k ≤ 2 := by
      by_contra hgt
      have : 7 ^ 3 ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 7 ^ k ≤ 7 ^ 2 := Nat.pow_le_pow_right (by decide) h1
    omega
  · exfalso
    have h1 : k ≤ 2 := by
      by_contra hgt
      have : 11 ^ 3 ≤ 11 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 11 ^ k ≤ 11 ^ 2 := Nat.pow_le_pow_right (by decide) h1
    omega
  · have hk2' : k = 2 := by
      have h1 : k ≤ 2 := by
        by_contra hgt
        have : 13 ^ 3 ≤ 13 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    subst hk2'
    exact OMA.P_mo_327108_H2.exists_of_wit 169 OMA.P_mo_327108_H2.wit169 (by decide) OMA.P_mo_327108_H2.wit169_ok
  · have hk2' : k = 2 := by
      have h1 : k ≤ 2 := by
        by_contra hgt
        have : 17 ^ 3 ≤ 17 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    subst hk2'
    exact OMA.P_mo_327108_H2.exists_of_wit 289 OMA.P_mo_327108_H2.wit289 (by decide) OMA.P_mo_327108_H2.wit289_ok
