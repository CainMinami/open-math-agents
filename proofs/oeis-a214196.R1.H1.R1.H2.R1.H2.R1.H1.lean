import OMAReductions.R_oeis_a214196_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of OeisA238585.conjecture_5.R1.H1
-- by @fullstackzach: https://github.com/lefttosolve2/open-math-agents/commit/940cab695e4c6890e4c906b1f0d40ff82a142818

-- Step oeis-a214196.R1.H1.R1.H2.R1.H2.R1.H1
-- Adapted from the proof of oeis-a214196.R1.H1.R1.H2.R1.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/366903 (earlier primorial table and sweep)
-- Credit: @Falcury
-- Prime table method adapted from the proof of A238585, part (iii)
-- https://github.com/lefttosolve2/open-math-agents/pull/366628
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA238585.conjecture_5.R1.H1.lean (via LTS Wiki)

/-!
Prime separators for 809 ≤ n ≤ 1616.

The table T packs the first 1616 primes in 15-bit fields, and seven kernel scans verify it
independently of the witnesses. For each window of n's a prime q is given with
p_n ≤ q ≤ n² / (log2 n + 1) throughout the window, and a bitset sweep checks that the
primorial residues mod q are pairwise distinct up to the right end of the window; any
interval product congruent to 1 would give a collision after multiplying by the earlier
primorial, so no such interval exists. Method adapted from the proofs of this problem.
-/

namespace OMA.PrimorialWin

open OMA.S_oeis_a214196

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hs hdvd => ?_⟩
    rcases h d (by omega) with hl | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => or_iff_not_imp_left.mpr (fun hl hmod => ?_)⟩
    exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private def bigF : ℕ := 36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000

private theorem bigF_eq : bigF = Nat.factorial 181 := by decide +kernel

private def primeBool (r : ℕ) : Bool :=
  if r ≤ 181 then trialPrime r else decide (Nat.gcd r bigF = 1)

private theorem primeBool_iff {r : ℕ} (hr : r < 16384) : primeBool r = true ↔ r.Prime := by
  unfold primeBool
  split
  · exact trialPrime_iff r
  · rename_i hbig
    rw [decide_eq_true_eq]
    constructor
    · intro hg
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) hnp
      have hm : r.minFac ≤ 181 := by
        by_contra! hl
        rw [pow_two] at hsq
        have hle : 181 * 181 ≤ r.minFac * r.minFac :=
          Nat.mul_le_mul (by omega : 181 ≤ r.minFac) (by omega : 181 ≤ r.minFac)
        omega
      have hfac : r.minFac ∣ bigF := by
        rw [bigF_eq]
        exact Nat.dvd_factorial (Nat.minFac_pos r) hm
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd r) hfac
      rw [hg] at hdiv
      have := (Nat.minFac_prime (by omega : r ≠ 1)).two_le
      have hle := Nat.le_of_dvd one_pos hdiv
      omega
    · intro hp
      rw [bigF_eq]
      apply Nat.Coprime.gcd_eq_one
      rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
      omega

private def Tp : ℕ := 0x6ae2d5bdab2b5516a82d4eda99b52d6a3ad45da84b4ff69e2d385a69b4c96976d2bda52b49d692ed245a45b48168dad1a5a31b45768aad115a1bb41b6832d04da07b40167facfc59f5b3d36796cf059dcb3ad6746ce859c1b37f66f2cdcd9b5b36766becd6d9a3b341666accbd995b325660ecbe5979b2ed65d2cb45967b2cb6592cadd959b2ad654eca7d94cb28d64f6c9dd93ab26f64d6c98d92eb259646ac8a590eb217642ac8258ffb1f763dac76d8eab1c76386c6c58d4b19f6332c6458bfb17362dac59d8b0b15d6296c5158a1b139625ac49d890b1196212c40d87eb0fb61dec39586fb0d761a2c32d863b0bf6172c2a5851b0956122c21583eb07960e2c19d82db05960aac0ed81bb0296046c035800aff95feabfb57f3afdd5fb6bf457e7afc35f66bead7d2af835f02bdf57baaf6f5eaebd457a6af4b5e8abd05794af275e22bc2d784af055dd6bb9d769aecd5d86bb0575baeb15d4aba8d74eae975d26ba1573fae795cdeb96d72bae3f5c72b8dd719ae2d5c4ab87d70cae0d5c0eb80d700addf5ba6b71d6e2adb55b66b6a56d0ad9d5b12b5c56b2ad615a9ab5256a1ad3b5a3eb475683acff59deb3a5671ace159b6b33d665acb75966b2b564fac93590eb20563bac6958b2b15d620ac39586ab0bd611ac17581eb0255feabf957e6afad5f3abcd577aaea55d2aba35732ae5d5c6ab7b56deadb55b4ab55569ead2d59fab3d5666acc5593ab1355f6abc5575aae355baab35562aabb5572aa7554baa8b5512aa0d539aa6d54d6a99552faa55549ea8bd512aa1d5426a8054f9a9ed53d2a78d4eba9d55386a6fd4d5a9a75342a66d4c7a9875306a5d54b7a96952caa5754a3a93f5246a485488a9055206a3dd476a8df51b6a36546aa8c1517aa2ed44fa8975102a1d5433a86150baa16d428a849507ea0f5418a821503ea06d409a80d500ea00d3f7a7e34fa29f153e0a7b94f669ebd3d3a79d4f369e553bfa7774ee69db53b5a75f4eaa9d4d3a6a7374e6a9c6538ba6f54dde9b7536aa6cb4d929b0d359a6ad4d3e9a6d347a6834d0299ed337a6694cca9965329a64b4c7e98ed31aa6294c4e9855307a60b4c0a97e52fba5e14bb2973d2e6a5bd4b6296ad2cfa59d4b2e964d2c6a5814ae6953d2a5a5434a7a94c5293a5194a26941d280a4fb49ee93d526fa4dd49b2935d266a4cb498a92ed25aa4af4942926d242a47f48fa91e5235a46748be9135221a441487a90a520ca417481690151fca3f347de8f8d1eea3d547928f151dfa3b1475a8e9d1caa38f47068dad1b1a35946a68d451a2a33546668cbd194a32746168c25181a2f745da8b95170a2db457a8add151a29f453a8a45143a28544fe89d5139a26744c6893d125a239446288ad112a2214436883d104a20343f687d50f8a1e943ca87750eba1c7438286d50d9a1af4342865d0caa18542fa85cd0afa15b42b2853d0a4a141426a844d086a0ff41f683bd076a0e741c68315061a0b9416282ad050a08940fa81dd034a06540c6817d028a04d408e80cd016a029404e807500da0113ffe7fccff59fe73fc27f4cfdd9fb53f5e7e94fce9f993f2e7e44fc29f7b3eea7d9cfa89f4b3e927ce4f8d9f0f3e1a7c04f7e9ef73dde7b8cf6e9ecb3d8e7b14f609ebb3d5a7a84f4a9e8f3d1279c4f369e4f3c9a7924f1e9e2f3c567894f0b9e133c16781cf009df93bea7784eed9dd73b8a76dced99da73b4a767cecc9d953b12761cebe9d7b3aea75c4eb49d633aba754cea59d413a7e74e4e9a9d233a42746ce849cf939e67384e649cb7396a7294e519c99391a722ce409c7338aa713ce259c45387a70cce169c2b384e7064e099c0937ee6fbcdec9bd737a26f14ddf9ba7373a6e44dc19b7f36e66dacdb29b5936aa6d3cda39b4136766cdcd989b2f364a6c8cd829aff35f66bccd719ad735aa6b3cd649ab935626ab4d559aa735266a24d439a7d34f669acd349a51349a68fcd1a9a2f345a688cd109a1734226814d0199fd33da676cce799c7336a66c4cd599a933466664ccb9993330265e4cad995132926514c99993132366454c7e98f531d66394c6f98d931ae6344c6398c1317262ccc5698a7313a626cc47988530fe61f4c3b987130ce6154c269849308660ecc1b9835303a604cc0397ff2fea5fccbf497e12faa5f2cbe497bf2f725eccbd2979f2f365e54bc6977b2eee5d8cbae97412e665c9cb91970f2e125be4b7b96ed2dd65b94b7096db2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d907920e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e591cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c6118be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a6314c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c885310a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d86550ca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e84930916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7059e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139026e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002

private def T (i : ℕ) : ℕ := (Tp >>> (15 * i)) % 32768

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, e => decide (c = e)
  | f + 1, n, c, e =>
    if primeBool n then decide (T c = n) && scan f (n + 1) (c + 1) e
    else scan f (n + 1) c e

private def Pref (n : ℕ) : Prop := ∀ m < n, m.Prime → T (Nat.count Nat.Prime m) = m

private theorem scan_sound : ∀ (f n c e : ℕ), Pref n → Nat.count Nat.Prime n = c →
    n + f ≤ 16384 → scan f n c e = true → Pref (n + f) ∧ Nat.count Nat.Prime (n + f) = e
  | 0, n, c, e, hp, hc, _, h => by
    simp only [scan, decide_eq_true_eq] at h
    exact ⟨hp, by simpa using hc.trans h⟩
  | f + 1, n, c, e, hp, hc, hb, h => by
    have hn : n < 16384 := by omega
    unfold scan at h
    split at h
    · rename_i hpb
      have hpr := (primeBool_iff hn).mp hpb
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hc' : Nat.count Nat.Prime (n + 1) = c + 1 := by
        rw [Nat.count_succ, if_pos hpr, hc]
      have hp' : Pref (n + 1) := by
        intro m hm hmp
        by_cases hmn : m < n
        · exact hp m hmn hmp
        · have : m = n := by omega
          subst this
          rw [hc]; exact h.1
      have := scan_sound f (n + 1) (c + 1) e hp' hc' (by omega) h.2
      rw [show n + (f + 1) = n + 1 + f by omega]
      exact this
    · rename_i hpb
      have hnp : ¬ n.Prime := fun hpr => hpb ((primeBool_iff hn).mpr hpr)
      have hc' : Nat.count Nat.Prime (n + 1) = c := by
        rw [Nat.count_succ, if_neg hnp, hc, add_zero]
      have hp' : Pref (n + 1) := by
        intro m hm hmp
        by_cases hmn : m < n
        · exact hp m hmn hmp
        · have : m = n := by omega
          subst this
          exact absurd hmp hnp
      have := scan_sound f (n + 1) c e hp' hc' (by omega) h
      rw [show n + (f + 1) = n + 1 + f by omega]
      exact this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk0 : scan 2048 0 0 309 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk1 : scan 2048 2048 309 564 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk2 : scan 2048 4096 564 801 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk3 : scan 2048 6144 801 1028 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk4 : scan 2048 8192 1028 1254 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk5 : scan 2048 10240 1254 1469 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk6 : scan 1394 12288 1469 1616 = true := by decide +kernel

private theorem pref0 : Pref 0 := fun m hm => absurd hm (Nat.not_lt_zero m)

private theorem prefAll : Pref 13682 ∧ Nat.count Nat.Prime 13682 = 1616 := by
  have s0 : Pref 0 ∧ Nat.count Nat.Prime 0 = 0 := ⟨pref0, Nat.count_zero _⟩
  have s1 := scan_sound 2048 0 0 309 s0.1 s0.2 (by norm_num) blk0
  have s2 := scan_sound 2048 2048 309 564 s1.1 s1.2 (by norm_num) blk1
  have s3 := scan_sound 2048 4096 564 801 s2.1 s2.2 (by norm_num) blk2
  have s4 := scan_sound 2048 6144 801 1028 s3.1 s3.2 (by norm_num) blk3
  have s5 := scan_sound 2048 8192 1028 1254 s4.1 s4.2 (by norm_num) blk4
  have s6 := scan_sound 2048 10240 1254 1469 s5.1 s5.2 (by norm_num) blk5
  have s7 := scan_sound 1394 12288 1469 1616 s6.1 s6.2 (by norm_num) blk6
  exact s7

private theorem nth_eq {i : ℕ} (hi : i < 1616) : Nat.nth Nat.Prime i = T i := by
  have hcount : i < Nat.count Nat.Prime 13682 := by rw [prefAll.2]; omega
  have hlt := Nat.nth_lt_of_lt_count hcount
  have hpr := Nat.prime_nth_prime i
  have hc := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have := prefAll.1 _ hlt hpr
  rw [hc] at this
  exact this.symm

/-- Bit y records an earlier nonempty prefix with residue y. -/
private def sweep (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, i, x, seen =>
    let y := x * T i % q
    (!seen.testBit y) && sweep q f (i+1) y (seen ||| (1 <<< y))

private theorem sweep_sound (q : ℕ) : ∀ (f i x seen : ℕ),
    i + f ≤ 1616 → x = S_oeis_a214196.primorial i % q →
    (∀ k, 1 ≤ k → k ≤ i → seen.testBit (S_oeis_a214196.primorial k % q) = true) →
    sweep q f i x seen = true →
    ∀ j, i < j → j ≤ i + f → ∀ k, 1 ≤ k → k < j → S_oeis_a214196.primorial k % q ≠ S_oeis_a214196.primorial j % q
  | 0, i, _, _, _, _, _, _, j, hj, hj', _, _, _ => by omega
  | f + 1, i, x, seen, hb, hx, hs, h, j, hj, hj', k, hk, hkj => by
    have hy : x * T i % q = S_oeis_a214196.primorial (i+1) % q := by
      rw [hx, ← nth_eq (by omega : i < 1616), Nat.mod_mul_mod]
      unfold S_oeis_a214196.primorial
      rw [Finset.prod_range_succ]
    simp only [sweep, hy, Bool.and_eq_true] at h
    by_cases he : j = i + 1
    · subst j
      intro eq
      have hh := hs k hk (by omega)
      rw [eq] at hh
      have hf := h.1
      rw [hh] at hf
      contradiction
    · refine sweep_sound q f (i+1) _ _ (by omega) rfl ?_ h.2 j (by omega) (by omega) k hk hkj
      intro a ha hai
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hal : a ≤ i
      · simp [hs a ha hal]
      · have : a = i + 1 := by omega
        simp [this]

private def window (l r q : ℕ) : Bool :=
  trialPrime q &&
    ((List.range (r + 1 - l)).all fun d =>
      decide (T (l+d-1) ≤ q ∧ q ≤ (l+d)^2 / ((l+d).log2+1))) &&
    sweep q r 0 (1 % q) 0

private theorem cover {l r q n : ℕ} (h : window l r q = true) (hr : r ≤ 1616)
    (hl : l ≤ n) (hu : n ≤ r) :
    q.Prime ∧ Nat.nth Nat.Prime (n-1) ≤ q ∧ q ≤ n^2 / (n.log2+1) ∧
      PrimorialsDistinctMod n q := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hp, hw⟩, hs⟩ := h
  have hn := hw (n-l) (by omega)
  rw [Nat.add_sub_of_le hl, ← nth_eq (by omega : n-1 < 1616)] at hn
  refine ⟨(trialPrime_iff q).mp hp, hn.1, hn.2, ?_⟩
  intro i j hi hij hj
  exact sweep_sound q r 0 _ _ (by omega) (by simp [S_oeis_a214196.primorial]) (by intros; omega)
    hs j (by omega) (by omega) i hi hij

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w0 : window 809 838 61723 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1 : window 839 1167 70313 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2 : window 1168 1229 123973 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w3 : window 1230 1411 137359 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w4 : window 1412 1616 181243 = true := by decide +kernel

private theorem separated (n : ℕ) (hl : 809 ≤ n) (hu : n ≤ 1616) :
    ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime (n-1) ≤ q ∧ q ≤ n^2 / (n.log2+1) ∧
      PrimorialsDistinctMod n q := by
  by_cases h0 : n ≤ 838
  · exact ⟨61723, cover w0 (by decide) (by omega) h0⟩
  by_cases h1 : n ≤ 1167
  · exact ⟨70313, cover w1 (by decide) (by omega) h1⟩
  by_cases h2 : n ≤ 1229
  · exact ⟨123973, cover w2 (by decide) (by omega) h2⟩
  by_cases h3 : n ≤ 1411
  · exact ⟨137359, cover w3 (by decide) (by omega) h3⟩
  exact ⟨181243, cover w4 (by decide) (by omega) hu⟩

end OMA.PrimorialWin

theorem OMA.solution :
    OMA.R_oeis_a214196_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hr
  obtain ⟨q, hp, hlo, hhi, hd⟩ := OMA.PrimorialWin.separated n (by omega) (by omega)
  refine ⟨q, hp, hlo, hhi, ?_⟩
  intro i j hi hij hj hc
  have he := hc.mul_left (∏ k ∈ Finset.range i, Nat.nth Nat.Prime k)
  rw [Finset.prod_range_mul_prod_Ico _ hij.le, mul_one] at he
  exact hd i j hi hij hj he.symm
