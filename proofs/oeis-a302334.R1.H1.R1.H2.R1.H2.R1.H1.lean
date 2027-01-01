import OMAReductions.R_oeis_a302334_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Finite check for 603 <= n <= 1204. A packed table of the 2517 primes below 22528 is certified by a
scan that classifies every number, which pins down `Nat.nth Nat.Prime k`. The binomially weighted
sums are then evaluated exactly, in the style of the merged proof of the band 302 <= n <= 602
(credit there: @vavo, @wholien, @vubui). Each chunk is checked separately to bound memory. -/

namespace OMA.A302334Band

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

private def F : ℕ := 57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000000

set_option maxRecDepth 100000 in
private theorem F_eq : F = Nat.factorial 150 := by decide +kernel

private def primeBool (r : ℕ) : Bool :=
  if r ≤ 150 then trialPrime r else decide (Nat.gcd r F = 1)

private theorem primeBool_iff {r : ℕ} (hr : r < 22801) : primeBool r = true ↔ r.Prime := by
  unfold primeBool
  split
  · exact trialPrime_iff r
  · rename_i hbig
    rw [decide_eq_true_eq, F_eq]
    constructor
    · intro hg
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) hnp
      have hm : r.minFac ≤ 150 := by
        by_contra! hl
        have := Nat.mul_le_mul hl hl
        rw [pow_two] at hsq
        omega
      have hfac := Nat.dvd_factorial (Nat.minFac_pos r) hm
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd r) hfac
      rw [hg] at hdiv
      have := (Nat.minFac_prime (by omega : r ≠ 1)).two_le
      have := Nat.le_of_dvd one_pos hdiv
      omega
    · intro hp
      apply Nat.Coprime.gcd_eq_one
      rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
      omega

private def TL : List ℕ := [
  0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002,
  0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139,
  0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7,
  0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493,
  0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655,
  0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853,
  0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63,
  0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61,
  0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59,
  0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079,
  0x297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297,
  0x2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb,
  0x31d66394c6f98d931ae6344c6398c1317262ccc5698a7313a626cc47988530fe61f4c3b987130ce6154c269849308660ecc1b9835303a604cc0397ff2fea5fccbf497e12faa5f2cbe497bf2f725eccbd2979f2f365e54bc6977b2eee5d8cbae97412e665c9cb91970f2e125be4b7b96ed2dd65b94b7096db,
  0x36766cdcd989b2f364a6c8cd829aff35f66bccd719ad735aa6b3cd649ab935626ab4d559aa735266a24d439a7d34f669acd349a51349a68fcd1a9a2f345a688cd109a1734226814d0199fd33da676cce799c7336a66c4cd599a933466664ccb9993330265e4cad995132926514c99993132366454c7e98f5,
  0x3b12761cebe9d7b3aea75c4eb49d633aba754cea59d413a7e74e4e9a9d233a42746ce849cf939e67384e649cb7396a7294e519c99391a722ce409c7338aa713ce259c45387a70cce169c2b384e7064e099c0937ee6fbcdec9bd737a26f14ddf9ba7373a6e44dc19b7f36e66dacdb29b5936aa6d3cda39b41,
  0x3fc27f4cfdd9fb53f5e7e94fce9f993f2e7e44fc29f7b3eea7d9cfa89f4b3e927ce4f8d9f0f3e1a7c04f7e9ef73dde7b8cf6e9ecb3d8e7b14f609ebb3d5a7a84f4a9e8f3d1279c4f369e4f3c9a7924f1e9e2f3c567894f0b9e133c16781cf009df93bea7784eed9dd73b8a76dced99da73b4a767cecc9d95,
  0x4436883d104a20343f687d50f8a1e943ca87750eba1c7438286d50d9a1af4342865d0caa18542fa85cd0afa15b42b2853d0a4a141426a844d086a0ff41f683bd076a0e741c68315061a0b9416282ad050a08940fa81dd034a06540c6817d028a04d408e80cd016a029404e807500da0113ffe7fccff59fe7,
  0x48be9135221a441487a90a520ca417481690151fca3f347de8f8d1eea3d547928f151dfa3b1475a8e9d1caa38f47068dad1b1a35946a68d451a2a33546668cbd194a32746168c25181a2f745da8b95170a2db457a8add151a29f453a8a45143a28544fe89d5139a26744c6893d125a239446288ad112a221,
  0x4d0299ed337a6694cca9965329a64b4c7e98ed31aa6294c4e9855307a60b4c0a97e52fba5e14bb2973d2e6a5bd4b6296ad2cfa59d4b2e964d2c6a5814ae6953d2a5a5434a7a94c5293a5194a26941d280a4fb49ee93d526fa4dd49b2935d266a4cb498a92ed25aa4af4942926d242a47f48fa91e5235a467,
  0x51b6a36546aa8c1517aa2ed44fa8975102a1d5433a86150baa16d428a849507ea0f5418a821503ea06d409a80d500ea00d3f7a7e34fa29f153e0a7b94f669ebd3d3a79d4f369e553bfa7774ee69db53b5a75f4eaa9d4d3a6a7374e6a9c6538ba6f54dde9b7536aa6cb4d929b0d359a6ad4d3e9a6d347a683,
  0x569ead2d59fab3d5666acc5593ab1355f6abc5575aae355baab35562aabb5572aa7554baa8b5512aa0d539aa6d54d6a99552faa55549ea8bd512aa1d5426a8054f9a9ed53d2a78d4eba9d55386a6fd4d5a9a75342a66d4c7a9875306a5d54b7a96952caa5754a3a93f5246a485488a9055206a3dd476a8df,
  0x5ba6b71d6e2adb55b66b6a56d0ad9d5b12b5c56b2ad615a9ab5256a1ad3b5a3eb475683acff59deb3a5671ace159b6b33d665acb75966b2b564fac93590eb20563bac6958b2b15d620ac39586ab0bd611ac17581eb0255feabf957e6afad5f3abcd577aaea55d2aba35732ae5d5c6ab7b56deadb55b4ab55,
  0x6046c035800aff95feabfb57f3afdd5fb6bf457e7afc35f66bead7d2af835f02bdf57baaf6f5eaebd457a6af4b5e8abd05794af275e22bc2d784af055dd6bb9d769aecd5d86bb0575baeb15d4aba8d74eae975d26ba1573fae795cdeb96d72bae3f5c72b8dd719ae2d5c4ab87d70cae0d5c0eb80d700addf,
  0x64d6c98d92eb259646ac8a590eb217642ac8258ffb1f763dac76d8eab1c76386c6c58d4b19f6332c6458bfb17362dac59d8b0b15d6296c5158a1b139625ac49d890b1196212c40d87eb0fb61dec39586fb0d761a2c32d863b0bf6172c2a5851b0956122c21583eb07960e2c19d82db05960aac0ed81bb029,
  0x6976d2bda52b49d692ed245a45b48168dad1a5a31b45768aad115a1bb41b6832d04da07b40167facfc59f5b3d36796cf059dcb3ad6746ce859c1b37f66f2cdcd9b5b36766becd6d9a3b341666accbd995b325660ecbe5979b2ed65d2cb45967b2cb6592cadd959b2ad654eca7d94cb28d64f6c9dd93ab26f,
  0x6e7edc6db83b7036e02dbddb74b6e36da2db35b5db6b96d5edab5b47b68b6cdad9adb30b6596ca6d93db26b63b6c6ed8d5b18b6236c22d81db02b5ef6bced775aeab5c36b7ed6f5adbb5a16b36d665ac7b58d6b02d5f5abdb5776ae2d5bdab2b5516a82d4eda99b52d6a3ad45da84b4ff69e2d385a69b4c9,
  0x7342e66dccab9917316e60dcbeb97972d6e56dca6b941727ae4bdc94b9257246e475c80b8ff71c6e385c6eb8d771aae33dc64b8c5716ee29dc4cb88f70fae1c5c37b86570bee15dc29b84b708ee105c1ab8337042e02dc02b7f76fe6dfc5befb7d56f92deadbd4b7a36f1addfdbbab7616ebadd3dba4b745,
  0x77c6ef85debbbd17796ef0dddcbbb7775aee9ddd2bb9f7736ee25dc0bb7b76e2ed7ddacbb53768aece5d96bb237642ec6dd88bb0375faebcdd75bae575c2eb55d66bab77552ea95d43ba7974dae99dd31ba5b74a2e92dd18ba2b744ee87dd0aba137406e7edcf7b9eb73cae775ce6b9bf7376e6cdcd7b9a7,
  0x7c5ef8a5f11be1d7c22f83df04be057be6f73dee4bdc17b76f6d5ed7bdab7b3af65dec8bd857af6f5e5ebabd737adef50de9fbd377a66f4b5e90bd1f7a36f465e86bd0379eef3c5e6fbcdd79a2f31de5fbcb5794ef25de44bc8578e2f1ade32bc5b78a6f13de21bc357852f07de0bbc11781af005dffbbf5,
  0x81b702f605bc0b18153028e048c08780db019e030c05d808b010e01fc03180570096010c01b7ffaffc5ff5bfe97fbaff4dfe6bfbf7f5afe45fc5bf7d7ef2fd9dfb2bf5f7eb2fd05f9ebf3b7e6efc35f85beff7ddefb9df70bedb7daefb25f62bec37d7efaf5f5cbea17d0efa05f3bbe657cc6f95df20be33,
  0x869f0ce619bc333864f0c9618fc30f860f0bc6171c2dd85a70b2e162c2b5853b0a5e148c289850b0a0e13ec27384c3096e12ac253848708be114c223843f0866103c20583f307ce0f7c1e7839706fe0dec1b78357064e0bdc17782d705960acc13f827704d6099c121822b0446085c10981f303de075c0df,
  0x8b8f16ee2d7c5ad8b47163e2bfc57d8aef15862aac5538a931506298c52b8a271446282c4fb89f3136e26bc4c9897f12f6256c4ab894b1286247c48388df119622cc45388a3112e222c43f887710a6211c417881710261fcc3f187db0fae1f3c3e1879f0f1e1dec3b5875f0ea61d2c393871b0e2e1b4c357,
  0x900f20063fdc7ed8fc31f763e5c7c38f7f1ec63d2c7998f131e1e3c1c77d8ee31dbe3aec7518e9b1d2e39cc7358e5f1ca6391c7178e1f1c1637cc6e58dbf1b56369c6cf8d931b1e358c6a98d3b1a36345c6818cff19ee33cc65d8c8b190e31ec6398c67189e312c6138c13180e300c5f78beb17be2f1c5d9,
  0x95df2bb656dcad5958b2b0e558ca8f95132a1e540ca7d94d7297652bca45948328e6511ca1d941f280e4f3c9e593c3277e4e9c9b59357265e4b9c96d92d3258e4aac945927b24de495c91f92332436481c8f791df2396466c8b99143226e44bc87990db21ae42dc85990ab211e41ec831903b2066409c80b,
  0x9aa33506699cd2f9a53349e68dcd0f9a0b33f6679ccf199cf3386666cc999927323663fcc7998e7319e630cc5798ab312e619cc2d9843306e60acc0f981b301e600cbf797e32fa65f2cbe397bf2f765eccbcb977f2eee5dacbb3975b2e165bbcb6d96cb2d665a4cb4396772cc6592cb1f96272c36585cb07,
  0x9f533e967c8cf879f0b3e067bdcf759edb3d9e7b1cf499e7f3cb6792cf199e133c1e77dcee99daf3b46766cec19d6b3ace757cea19d373a56748ce8b9d0b39e6733ce5f9ca7393e71ece379c6b38ae70ece199c2f382e702cdfb9bf337b66f0cdd79b9f37266d9cdb19b3736566c6cd839b0335ae6b2cd59,
  0xa487489e90fd21ba4334856909d209a3ef47d68f1d1dfa3a7472e8e0d1b9a34f468e8d0d197a31f46268bcd171a293451e89ad125a247445e888d10da217441e87dd0efa1db438e86ad0c9a16f428684fd093a10741de838d053a08f411681fd035a053407680dd0039fff3ff67edcfd99f9f3eee7dbcfaf,
  0xa93b5246a47d471a8db51aea30d45fa8ab514ea24d441a87750dea1ad419a8275046a06d3ffa7f74fd69f9d3efa7d34f6e9dcd3aba73f4e669cad38fa70f4e0e9c0d363a6bb4d2e9a3d345a6834c8e98ed315a5ff4bae972d2dba5934b1e961d2bba5634aae952d29da52f4a4e940d273a4db4986925d245,
  0xae0f5c16b80d6ffade75b9eb6ad6b1ad5b5a6eb47d68dad135a0eb3ad671acd7597eb2ed64dac9758feb1cd633ac5f588eb0bd615ac1f582eafed5f3abdb579eaecd5c9ab6f56c6ad4d597ab0b55e6ab7d567aac7556eaa8d54faa7b54e6a95d527aa375436a83d4fda9ef53aea74d4dfa9a35316a59d4a9,
  0x57efafcb5f4ebe8d7c5af6b5ebebd4d7a1af135df6bbbd76daec35d7eba6d747ae475c7eb89d70b]

private def T (i : ℕ) : ℕ := ((TL.getD (i / 64) 0) >>> (15 * (i % 64))) % 32768

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, e => decide (c = e)
  | f + 1, n, c, e =>
    if primeBool n then decide (T c = n) && scan f (n + 1) (c + 1) e
    else scan f (n + 1) c e

private def Pref (n : ℕ) : Prop := ∀ m < n, m.Prime → T (Nat.count Nat.Prime m) = m

private theorem scan_sound : ∀ (f n c e : ℕ), Pref n → Nat.count Nat.Prime n = c →
    n + f ≤ 22801 → scan f n c e = true → Pref (n + f) ∧ Nat.count Nat.Prime (n + f) = e
  | 0, n, c, e, hp, hc, _, h => by
    simp only [scan, decide_eq_true_eq] at h
    exact ⟨hp, by simpa using hc.trans h⟩
  | f + 1, n, c, e, hp, hc, hb, h => by
    have hn : n < 22801 := by omega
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
private def blk0 : PLift (scan 1024 0 0 172 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk1 : PLift (scan 1024 1024 172 309 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk2 : PLift (scan 1024 2048 309 439 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk3 : PLift (scan 1024 3072 439 564 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk4 : PLift (scan 1024 4096 564 685 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk5 : PLift (scan 1024 5120 685 801 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk6 : PLift (scan 1024 6144 801 916 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk7 : PLift (scan 1024 7168 916 1028 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk8 : PLift (scan 1024 8192 1028 1142 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk9 : PLift (scan 1024 9216 1142 1254 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk10 : PLift (scan 1024 10240 1254 1362 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk11 : PLift (scan 1024 11264 1362 1469 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk12 : PLift (scan 1024 12288 1469 1580 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk13 : PLift (scan 1024 13312 1580 1681 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk14 : PLift (scan 1024 14336 1681 1794 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk15 : PLift (scan 1024 15360 1794 1900 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk16 : PLift (scan 1024 16384 1900 2002 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk17 : PLift (scan 1024 17408 2002 2110 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk18 : PLift (scan 1024 18432 2110 2205 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk19 : PLift (scan 1024 19456 2205 2312 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk20 : PLift (scan 1024 20480 2312 2413 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def blk21 : PLift (scan 1024 21504 2413 2517 = true) := ⟨by decide +kernel⟩

private theorem pref0 : Pref 0 := fun m hm => absurd hm (Nat.not_lt_zero m)

private theorem prefAll : Pref 22528 ∧ Nat.count Nat.Prime 22528 = 2517 := by
  have s0 : Pref 0 ∧ Nat.count Nat.Prime 0 = 0 := ⟨pref0, Nat.count_zero _⟩
  have s1 := scan_sound 1024 0 0 172 s0.1 s0.2 (by norm_num) blk0.down
  have s2 := scan_sound 1024 1024 172 309 s1.1 s1.2 (by norm_num) blk1.down
  have s3 := scan_sound 1024 2048 309 439 s2.1 s2.2 (by norm_num) blk2.down
  have s4 := scan_sound 1024 3072 439 564 s3.1 s3.2 (by norm_num) blk3.down
  have s5 := scan_sound 1024 4096 564 685 s4.1 s4.2 (by norm_num) blk4.down
  have s6 := scan_sound 1024 5120 685 801 s5.1 s5.2 (by norm_num) blk5.down
  have s7 := scan_sound 1024 6144 801 916 s6.1 s6.2 (by norm_num) blk6.down
  have s8 := scan_sound 1024 7168 916 1028 s7.1 s7.2 (by norm_num) blk7.down
  have s9 := scan_sound 1024 8192 1028 1142 s8.1 s8.2 (by norm_num) blk8.down
  have s10 := scan_sound 1024 9216 1142 1254 s9.1 s9.2 (by norm_num) blk9.down
  have s11 := scan_sound 1024 10240 1254 1362 s10.1 s10.2 (by norm_num) blk10.down
  have s12 := scan_sound 1024 11264 1362 1469 s11.1 s11.2 (by norm_num) blk11.down
  have s13 := scan_sound 1024 12288 1469 1580 s12.1 s12.2 (by norm_num) blk12.down
  have s14 := scan_sound 1024 13312 1580 1681 s13.1 s13.2 (by norm_num) blk13.down
  have s15 := scan_sound 1024 14336 1681 1794 s14.1 s14.2 (by norm_num) blk14.down
  have s16 := scan_sound 1024 15360 1794 1900 s15.1 s15.2 (by norm_num) blk15.down
  have s17 := scan_sound 1024 16384 1900 2002 s16.1 s16.2 (by norm_num) blk16.down
  have s18 := scan_sound 1024 17408 2002 2110 s17.1 s17.2 (by norm_num) blk17.down
  have s19 := scan_sound 1024 18432 2110 2205 s18.1 s18.2 (by norm_num) blk18.down
  have s20 := scan_sound 1024 19456 2205 2312 s19.1 s19.2 (by norm_num) blk19.down
  have s21 := scan_sound 1024 20480 2312 2413 s20.1 s20.2 (by norm_num) blk20.down
  have s22 := scan_sound 1024 21504 2413 2517 s21.1 s21.2 (by norm_num) blk21.down
  exact s22

private theorem nth_eq {i : ℕ} (hi : i < 2517) : Nat.nth Nat.Prime i = T i := by
  have hcount : i < Nat.count Nat.Prime 22528 := by rw [prefAll.2]; omega
  have hlt := Nat.nth_lt_of_lt_count hcount
  have hpr := Nat.prime_nth_prime i
  have hc := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have := prefAll.1 _ hlt hpr
  rw [hc] at this
  exact this.symm


/-- Sum of `C(m,k) * prime k` for `a ≤ k < a + 2^d`, by halving. -/
private def psum (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a ≤ m then m.factorial / (a.factorial * (m - a).factorial) * T a else 0
  | d + 1, a => psum m d a + psum m d (a + 2 ^ d)

private theorem psum_eq (m : ℕ) (hm : m < 2517) : ∀ d a : ℕ,
    psum m d a = ∑ k ∈ Finset.range (2 ^ d), m.choose (a + k) * Nat.nth Nat.Prime (a + k)
  | 0, a => by
    rw [psum, pow_zero, Finset.sum_range_one, add_zero]
    split
    · rename_i h
      rw [nth_eq (by omega), Nat.choose_eq_factorial_div_factorial h]
    · rename_i h
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | d + 1, a => by
    rw [psum, psum_eq m hm d a, psum_eq m hm d (a + 2 ^ d), pow_succ, mul_two,
      Finset.sum_range_add]
    simp only [add_assoc]

private theorem full_eq (m : ℕ) (hm : m < 2517) :
    psum m 12 0 = ∑ k ∈ Finset.range (m + 1), m.choose k * Nat.nth Nat.Prime k := by
  rw [psum_eq m hm 12 0]
  simp only [zero_add]
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    norm_num; omega
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

private def VL : List ℕ := [
  0x4971253492924248e5230489d21f485920d48151fc47cd1ea47891d947411c846fd1b646b51a54671193462918245e517045a115f455914d,
  0x4dc13674d7d3564d393454cf53344cb13234c6d3124c253014be12f04b9d2de4b592cd4b112bc4acd2aa4a892994a4128749fd27649b5264,
  0x521d47e51d546d519145b5149449510143750b94255071414502d4024fe53f14fa13df4f593ce4f153bd4ed13ab4e8d39a4e493894e05378,
  0x5671593562d58255e957255a55615561550551d53f54d952e549551d545150b540d4fa53c54e953814d753394c552f54b452ad4a25265490,
  0x5aa16a05a5d68f5a1967e59d566d599165c595164b590d63a58c962a5885619584560858015f857bd5e757795d657395c556f55b556b15a4,
  0x5f017b75eb97a55e757945e2d7825de57705da175f5d5974d5d1173c5ccd72a5c857185c417075bf96f65bb56e45b716d35b296c25ae56b1,
  0x63518cb630d8ba62c58a96281897623d88661f987561b5864616d853612984260e583160a181f605d80e60197fd5fd17eb5f8d7da5f457c9,
  0x67c99e967819d767399c566f19b366a99a1666198f661997d65d196b6589959654194764f993564b19236469911642590063dd8ee63958dd,
  0x6c31b036be9af16ba5ae06b5dace6b19abd6ad1aab6a8da9a6a45a886a01a7769b9a656975a54692da4268e5a3068a1a1f6859a0d68119fb,
  0x70c5c277079c14702dc026fe1bef6f95bdc6f4dbc96f01bb76eb9ba46e6db926e25b806dddb6e6d95b5c6d4db4a6d05b386cbdb266c75b14,
  0x7561d4f7519d3d74d1d2b748dd1a7445d0773f9cf573b1ce37369cd1731dcbe72d5cab7289c99723dc8671f1c7371a9c60715dc4d7111c3a,
  0x79c9e697981e577939e4578f1e3378a9e217861e10781ddfe77d5dec7791ddb7749dc97705db876bdda77679d957631d8475edd7275a5d61,
  0x7e71f927e25f807dd9f6d7d8df5a7d45f477cf9f347cadf227c61f0f7c19efc7bcdeea7b81ed77b39ec47aedeb27aa5ea07a59e8d7a11e7b,
  0x831e0bd82d20ab828a098823e08681f207381aa060815e04e811203b80ca028807e01680320037fe9ff07f9dfdd7f51fcb7f05fb87ebdfa5,
  0x87a21df875a1cd87121bc86ce1aa8686198863e18685f617485ae1628566150851e13e84d612c848e11a844210783fa0f583b20e283660d0,
  0x8c022f88bbe2e68b762d48b2e2c28aea2b18aa229f8a5a28e8a1627c89ce26b898a259894224888fe23688ba2258872213882e20287e61f0,
  0x907641590324038fea3f18fa23df8f5e3ce8f163bc8ece3aa8e863988e3e3868df63748db23638d6a3518d2233f8cda32d8c9231b8c4a309,
  0x94de52e949651c944e50b940a4f993c24e7937e4d693364c492f24b392aa4a19266490921e47e91d646d919245b914a44a910643890be426,
  0x98c6628987e616983660497ee5f297a65e0975e5ce97165bc96ce5aa9686598963e58695fa57595b2563956a5519522540]

private def val (n : ℕ) : ℕ := ((VL.getD ((n - 603) / 32) 0) >>> (14 * ((n - 603) % 32))) % 16384

private def checkRow (n : ℕ) : Bool :=
  decide (psum (2 * n - 2) 12 0 / 2 ^ (2 * n - 2) = val n)

private def checkRows (a : ℕ) : ℕ → Bool
  | 0 => true
  | l + 1 => checkRow (a + l) && checkRows a l

private theorem checkRows_sound : ∀ {a l n : ℕ}, checkRows a l = true → a ≤ n → n < a + l →
    checkRow n = true
  | _, 0, _, _, _, _ => by omega
  | a, l + 1, n, h, h1, h2 => by
    unfold checkRows at h
    rw [Bool.and_eq_true] at h
    by_cases e : n = a + l
    · exact e ▸ h.1
    · exact checkRows_sound h.2 h1 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows603 : PLift (checkRows 603 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows615 : PLift (checkRows 615 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows627 : PLift (checkRows 627 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows639 : PLift (checkRows 639 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows651 : PLift (checkRows 651 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows663 : PLift (checkRows 663 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows675 : PLift (checkRows 675 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows687 : PLift (checkRows 687 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows699 : PLift (checkRows 699 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows711 : PLift (checkRows 711 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows723 : PLift (checkRows 723 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows735 : PLift (checkRows 735 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows747 : PLift (checkRows 747 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows759 : PLift (checkRows 759 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows771 : PLift (checkRows 771 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows783 : PLift (checkRows 783 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows795 : PLift (checkRows 795 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows807 : PLift (checkRows 807 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows819 : PLift (checkRows 819 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows831 : PLift (checkRows 831 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows843 : PLift (checkRows 843 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows855 : PLift (checkRows 855 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows867 : PLift (checkRows 867 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows879 : PLift (checkRows 879 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows891 : PLift (checkRows 891 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows903 : PLift (checkRows 903 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows915 : PLift (checkRows 915 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows927 : PLift (checkRows 927 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows939 : PLift (checkRows 939 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows951 : PLift (checkRows 951 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows963 : PLift (checkRows 963 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows975 : PLift (checkRows 975 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows987 : PLift (checkRows 987 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows999 : PLift (checkRows 999 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1011 : PLift (checkRows 1011 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1023 : PLift (checkRows 1023 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1035 : PLift (checkRows 1035 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1047 : PLift (checkRows 1047 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1059 : PLift (checkRows 1059 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1071 : PLift (checkRows 1071 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1083 : PLift (checkRows 1083 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1095 : PLift (checkRows 1095 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1107 : PLift (checkRows 1107 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1119 : PLift (checkRows 1119 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1131 : PLift (checkRows 1131 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1143 : PLift (checkRows 1143 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1155 : PLift (checkRows 1155 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1167 : PLift (checkRows 1167 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1179 : PLift (checkRows 1179 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1191 : PLift (checkRows 1191 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rows1203 : PLift (checkRows 1203 4 = true) := ⟨by decide +kernel⟩

private theorem allRows {n : ℕ} (h1 : 603 ≤ n) (h2 : n ≤ 1206) : checkRow n = true := by
  by_cases c603 : n < 615
  · exact checkRows_sound rows603.down (by omega) (by omega)
  by_cases c615 : n < 627
  · exact checkRows_sound rows615.down (by omega) (by omega)
  by_cases c627 : n < 639
  · exact checkRows_sound rows627.down (by omega) (by omega)
  by_cases c639 : n < 651
  · exact checkRows_sound rows639.down (by omega) (by omega)
  by_cases c651 : n < 663
  · exact checkRows_sound rows651.down (by omega) (by omega)
  by_cases c663 : n < 675
  · exact checkRows_sound rows663.down (by omega) (by omega)
  by_cases c675 : n < 687
  · exact checkRows_sound rows675.down (by omega) (by omega)
  by_cases c687 : n < 699
  · exact checkRows_sound rows687.down (by omega) (by omega)
  by_cases c699 : n < 711
  · exact checkRows_sound rows699.down (by omega) (by omega)
  by_cases c711 : n < 723
  · exact checkRows_sound rows711.down (by omega) (by omega)
  by_cases c723 : n < 735
  · exact checkRows_sound rows723.down (by omega) (by omega)
  by_cases c735 : n < 747
  · exact checkRows_sound rows735.down (by omega) (by omega)
  by_cases c747 : n < 759
  · exact checkRows_sound rows747.down (by omega) (by omega)
  by_cases c759 : n < 771
  · exact checkRows_sound rows759.down (by omega) (by omega)
  by_cases c771 : n < 783
  · exact checkRows_sound rows771.down (by omega) (by omega)
  by_cases c783 : n < 795
  · exact checkRows_sound rows783.down (by omega) (by omega)
  by_cases c795 : n < 807
  · exact checkRows_sound rows795.down (by omega) (by omega)
  by_cases c807 : n < 819
  · exact checkRows_sound rows807.down (by omega) (by omega)
  by_cases c819 : n < 831
  · exact checkRows_sound rows819.down (by omega) (by omega)
  by_cases c831 : n < 843
  · exact checkRows_sound rows831.down (by omega) (by omega)
  by_cases c843 : n < 855
  · exact checkRows_sound rows843.down (by omega) (by omega)
  by_cases c855 : n < 867
  · exact checkRows_sound rows855.down (by omega) (by omega)
  by_cases c867 : n < 879
  · exact checkRows_sound rows867.down (by omega) (by omega)
  by_cases c879 : n < 891
  · exact checkRows_sound rows879.down (by omega) (by omega)
  by_cases c891 : n < 903
  · exact checkRows_sound rows891.down (by omega) (by omega)
  by_cases c903 : n < 915
  · exact checkRows_sound rows903.down (by omega) (by omega)
  by_cases c915 : n < 927
  · exact checkRows_sound rows915.down (by omega) (by omega)
  by_cases c927 : n < 939
  · exact checkRows_sound rows927.down (by omega) (by omega)
  by_cases c939 : n < 951
  · exact checkRows_sound rows939.down (by omega) (by omega)
  by_cases c951 : n < 963
  · exact checkRows_sound rows951.down (by omega) (by omega)
  by_cases c963 : n < 975
  · exact checkRows_sound rows963.down (by omega) (by omega)
  by_cases c975 : n < 987
  · exact checkRows_sound rows975.down (by omega) (by omega)
  by_cases c987 : n < 999
  · exact checkRows_sound rows987.down (by omega) (by omega)
  by_cases c999 : n < 1011
  · exact checkRows_sound rows999.down (by omega) (by omega)
  by_cases c1011 : n < 1023
  · exact checkRows_sound rows1011.down (by omega) (by omega)
  by_cases c1023 : n < 1035
  · exact checkRows_sound rows1023.down (by omega) (by omega)
  by_cases c1035 : n < 1047
  · exact checkRows_sound rows1035.down (by omega) (by omega)
  by_cases c1047 : n < 1059
  · exact checkRows_sound rows1047.down (by omega) (by omega)
  by_cases c1059 : n < 1071
  · exact checkRows_sound rows1059.down (by omega) (by omega)
  by_cases c1071 : n < 1083
  · exact checkRows_sound rows1071.down (by omega) (by omega)
  by_cases c1083 : n < 1095
  · exact checkRows_sound rows1083.down (by omega) (by omega)
  by_cases c1095 : n < 1107
  · exact checkRows_sound rows1095.down (by omega) (by omega)
  by_cases c1107 : n < 1119
  · exact checkRows_sound rows1107.down (by omega) (by omega)
  by_cases c1119 : n < 1131
  · exact checkRows_sound rows1119.down (by omega) (by omega)
  by_cases c1131 : n < 1143
  · exact checkRows_sound rows1131.down (by omega) (by omega)
  by_cases c1143 : n < 1155
  · exact checkRows_sound rows1143.down (by omega) (by omega)
  by_cases c1155 : n < 1167
  · exact checkRows_sound rows1155.down (by omega) (by omega)
  by_cases c1167 : n < 1179
  · exact checkRows_sound rows1167.down (by omega) (by omega)
  by_cases c1179 : n < 1191
  · exact checkRows_sound rows1179.down (by omega) (by omega)
  by_cases c1191 : n < 1203
  · exact checkRows_sound rows1191.down (by omega) (by omega)
  by_cases c1203 : n < 1207
  · exact checkRows_sound rows1203.down (by omega) (by omega)
  omega

private theorem row {n : ℕ} (h1 : 603 ≤ n) (h2 : n ≤ 1206) : OMA.S_oeis_a302334.a n = val n := by
  have h := of_decide_eq_true (allRows h1 h2)
  rw [full_eq _ (by omega)] at h
  exact h

private def diffs : PLift ((List.range' 603 602).all (fun n =>
    decide (2 * val (n + 1) ≤ val (n + 2) + val n + 2)) = true) := ⟨by decide +kernel⟩


end OMA.A302334Band

open OMA.A302334Band in
theorem OMA.solution : OMA.R_oeis_a302334_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  have h := List.all_eq_true.mp diffs.down n (by rw [List.mem_range'_1]; omega)
  simp only [decide_eq_true_eq] at h
  rw [row (n := n + 2) (by omega) (by omega), row (n := n + 1) (by omega) (by omega),
    row (n := n) (by omega) (by omega)]
  omega
