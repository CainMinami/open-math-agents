import OMAReductions.R_oeis_a321610_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a321610.R1.H2.R1.H2.R1.H2.R1.H1
-- H1 := for every m from 51 to 100, a permutation of Fin m
-- whose values (2*i+3)^2 + (2*i+3)*(2*j+2) + (2*j+2)^2 are prime.
-- One instance is m = 51.

namespace PrimeMatchings

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Bounded trial division, with a soundness proof via the least prime factor.
-- The trial division limit covers quadratic values up to 100000.
private def isPrimeTinyAux (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeTinyAux n (d + 1) rem'

private lemma isPrimeTinyAux_sound (n : ℕ) :
    ∀ d rem, isPrimeTinyAux n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1; omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeTinyAux_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private def isPrimeTiny (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 316

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 100000) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 316 := by
    by_contra hge
    have h318 : 318 ≤ n.minFac := by omega
    have hmul : 318 * 318 ≤ n.minFac * n.minFac := Nat.mul_le_mul h318 h318
    have : 318 * 318 ≤ n := le_trans hmul hm_sq
    omega
  exact isPrimeTinyAux_sound n 2 316 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

-- Row k stores the permutation of size 51+k in the first 51+k
-- positions of a 128-entry block, 7 bits each. Unused entries are 0.
private def forwardRow : ℕ → ℕ
  | 0 => 0xc390305c2001a5969132bc58f240989e525591f149958934395203a6d3883891286424c08528a162260311ae
  | 1 => 0x304131e5048222299971aa8b153a118a15e6592030992863c1d5a9464939036b4d01482c18e38a16226014fae
  | 2 => 0x4180c51b1c5c80034359a212bc59c2409a1e52559313e98c87301552056913961eb4a06424c0913aa162560211ae
  | 3 => 0x487003c41022a09023e299a318d4b152811a1d5e614b13c98986343952064913971ab4581427019b446562560155ae
  | 4 => 0x58e180c3932ea080822619a212a8c9c4009a145e551b13c9928d4214527646d61f2cd5486481009d5cb581a6c3d592
  | 5 => 0x8049142a3039030a4d9138296ab1ad84210c09a1e6ec55166099000341522764a16251ed45895e8c19d4464713665cfae
  | 6 => 0x6140048e180ce931ea0d82346103132bc4154e11a146e1d3293ce15a2544409764499a32cb528d482c8215cc16356c14f9c
  | 7 => 0x88345492338303a71ea4c825659a8a1aa9621002da1d5e607203ce14096c4db9764899a50c9888372c481b28b52046014fae
  | 8 => 0x438b5070b993e0c2131cbd0803429a9012a98950c45a1e6e942a974e100c4e8959b64916261ab4a0f72b891d2cccc026c211b0
  | 9 => 0x105113e5491a3c3039b1ea5282380daa21abd621105da276e6072e74e0c86464d52076a19b22c9858972c482428b4e816c155b0
  | 10 => 0x61614a94345909c4a3c51322d490844059a312a98a41c7da2774641a960e10003c7571776ad63236b411072dc3a61aa0c046c317bc
  | 11 => 0x89344cb0b146d9233c503901ce8c913e0de1718bd6211ea5a336e5402b7ae1286308972076913a638d420d72c492a10b4e856c09430
  | 12 => 0x838f6a15206227191a4a302133cf90981c0599624d98aa1081a2774281a25ce0c892ebdba6766d6233eb459072f4a9d1aa149460015bc
  | 13 => 0xc412340550b145992f3c3c39046f929522119a232d4ea10c7d8b96e4c29474fd00c30d172776916385a9868952f4e361ca1817780959b
  | 14 => 0x81408099281158616559b73e30e1336f90890a0de233ca96241c81a325260d1674fd2872e7572680a13b862d488f72f483b1ab58226c01792
  | 15 => 0xd2c0c3a51615e883e719231854e9076e8c913404f264ed98aa1eb1a17704cd945cfd58630bdba080919c15ad420972889211c29f29600943c
  | 16 => 0x1c29114080ae2811e865859e252a3d11376a4812380d02b4ea98a136dda1d7060d0e3d094092ebd22674c1b415af858d728c6321065fb56600fc0
  | 17 => 0x24000e320c1253415e8b5e71e232c30ea166d44983e116b250796241eeda176e4cd945d090154e9952974ae0c362e088672883b61a49fbe6020540
  | 18 => 0x104811138240ae4611e94686de192a3d1134d1061d340d9b84ea98a10cedba052612163d096072ebd5b074a20c35ad458d72948321c29fbe6c14fc0
  | 19 => 0x208266c016322c13d540628f50ade1a38314832f108270a296b74a796211cd60325e91314310a1953ad0fa074c20b862ec88972883b61a19fbe66491ae
  | 20 => 0x1c30e568411114300b06a11e8b5e550193c511108aa449d3e616b24e156241eeda3e8c95516270a21c46e091b74d99c362fcd0d72b8026100e0c06e5d43c
  | 21 => 0xb861158e8296322c133544d8087a6d91c6854e9f8aa021834910267825da11cd58be8c29794070a2223ce0397470d3c15b1d28f72400a91a19fc06c495b7
  | 22 => 0xc0cc820e74f410848440ae6a5a28b86ade193c6949090bc0123e619975015daa1eb1a3e8c4db1c12fe2254ee051b3ac104162b530d72883a1280e3c06e551c2
  | 23 => 0x10f003430858e8c1d3224a33541228b86acb873c55b9376a061168590257ad91c91ca64448d0932260e00ae3501fa164413c15ad578372c4fa4386df47241453c
  | 24 => 0x828c0c1c20956f4893140cbb66a0628888c0d8e2a69a1f4ce881d50916a34ef1dc91eb244a8d095295ce45a530fa1a064499c162e1b8d5e88e212c79fc73200a40
  | 25 => 0x1898f183490e58f429632454b9541228b50acb873c8da214910498629d9a286da04910824328cf179f60e00ae34f9ba67441ac15aee5039694a9d286dfc73808542
  | 26 => 0x5063c38c2238c977b1801c14255b6884e29444c090b2aa9a2746a021a9891aa578be5490ca6439750192030e01373a99fb3766d64362b608196b8fa11a79f472020b42
  | 27 => 0xa0c4898f341cf0e7d181112c31a39946628b506cb843ea5ba149104959a9d9a686d58c910826327461c2b5d080a554bdfb6768a44180b5e83968c81d38356476014a3c
  | 28 => 0x1940e5d18c5a35118953028e32254bd881270f5e54d8b3cd959f4ca08119ad0d2586a9dc90cb20398c4d931610812e4ee1fa074924418ad5b8196709213a29f476620b3c
  | 29 => 0x81c305064940f64452977530c0d14315bd94067145858f0e2ae4e9348a4c899ad10239ebd8c910d61278c71b385cfc5b767121a176c24418ab4d00968882a4c6df477808fc0
  | 30 => 0x20a3040a0c5d6155a353985730e930625a3d94127245e6d9072d10e103ce90919afcd229ed5dc91ca61338c65f313ee104b5541b8b80da4438a8ca0172947a65c4a0c77801430
  | 31 => 0x8508341940e49a9060459975d450881461bc5944e7207a59e0e38ece9b4cbd2899afd6a34ea98c91eb213298562473ce143a354218680e64418c9058096886296865f4f6c08fab
  | 32 => 0x460e0e3c31714696215a514095744c112c794b694667358655f046910e2766e95129b25e104abe85210edbb9704e1405cfd04c167630264c24418a98f8396c402444363cf7a1519b
  | 33 => 0x41c785083401a2a49aaa70b9988594489c3281a39944e724865a38b74ece9b47118279b25f173cf204b1cf58b2a46282920fd44c0689b8682da4268ab5289a6bc0a1282a14f8c3159f
  | 34 => 0xc3460e0a541af145dc2560c938f5744c1d4869bbd905a28b686e3948cfd11f54e99b69b39e10431254910ee01ea41e820270a1cb049968982e6a1962d5601a68c2295c49f4f984541c
  | 35 => 0x8404709050ea83341a69aa470dd9895918e9f5a51f45944ea9150569a384fd49b2f11d27993a0963cf28491cf6020a42a6ab31223d110bd70b76daa1062e528096881a14c6584f863190f
  | 36 => 0xc9870ca4f020adc43a1481c217cc9b0e5744c1c72320c89412a945e5a99a8ca8e9f231d2ac99399903311dc91f42127a4566b15cfe1cb16d120980f2a178ad5e81ac8c026446d6cf604940d
  | 37 => 0x14a1b04acb0e08f47ba0ed61a460de10859448a292260ae944ea8668569a39cb4e273d1d51a635d00a42d9dcb254241da4666c066e624c2ef8f8b64f2a108ae1783ac940a94c35fcf8c31418
  | 38 => 0x2080c99f0ca46150b3872f147a1ad6142100754508d622e0b69466a887a6de386910eae22fa2b29a9eb904aa9dc92882609a4629c7672144b349ac1780aea168ce5601ac883a46a49fcf6e3d19c
  | 39 => 0x18b0014d2a04ac09b08fc7ae0e76cb15b42288594530e6e260b9944ea868871e434b2d1272ed63369ad2b96607a04924a610ca4569c7752104c30bec146492a199ce1e8dac8c8217629f4f664541f
  | 40 => 0x10313180d19b28e87a90adc72f147a625a72a4807b4508d620a0c87c06708585acb884e4ea723562bb9b0de2266aa8572a660098c612475cfd05a2ed2c0b64a2a1f969a910ac703b06a496cf6c6a22b
  | 41 => 0x224199242cd1f2ed0b2c0ef47a01a76caaa72a108754538e923285288127065055f438cd94ae3756432b6fdaa34abeb572845885984d34d66e55cb30e2c028092a108ab609cb488021762984f787a3b7
  | 42 => 0x30e3031726791aa29012b008dc7291482c90af2a4807b45d8d7e0a85a9016588585a3b89ce55a123722a79b199a232d6ad2367e10998557d3749945b34d2c0b64daa1c62620adacb809d7c4924f863e23c
  | 43 => 0x851634193248cd2d371d8350ef47a02a9ec99af427887545c8e92260c8ba122863ead9289cd91102f7232cb6fde253caab553ab988c986224d84e21da489ac02772ea1680517b4a67002194294be6646937
  | 44 => 0x848c0e10b9626991b429259b814fca9a3c92ca1a72a7807b4590dae0e84cba1658850c1e2c8ca4e1b1d72427b70d6ab32bddd540d610ba47df4d8ae625a548ac06833aa106245bbaac9409dbc48c406c3e3ae
  | 45 => 0xa2c7832834e99247942d311e1b00ef50292c9ec90a77a78875459136e45f488806a863ee5e259c8d1042f722ac691ab3142aa8494ceeb897091b4d84fe65d34bec02832ea1cb63a540b4b801b6a28adf663292b
  | 46 => 0x11008e066434b932486834361e7290b0072f14821a58579b00594551d98620bd941228ba522e44bb81dcf471ea15aafd9905d364d72845b8cbeb65d860e0cda3c9a3097489396b6d4d39acc41a47ca29d9783d59f
  | 47 => 0x20d1614f036e24e96268e3d540227290f187b42a8662d974210e7d4551c92460d29006f06b0c2e4375815cf48d6a2c9afde0a4ed98d7245e014be6222e7ae12da348b08264a1990b6e4fc5ad2802676669d9ba3179b
  | 48 => 0xc50f1808e05643520b24e6f54360692c22dc7413c82c25b8b9b177b45e1f98263c59412588bec19c67f81a4f30bed279aa9f1033118d72a5249dc44e83885221db429b08674ada969cecd40a7583a9aaa16d9ba011a2
  | 49 => 0x22ca0d1e150837041304328ef574e0ad300ef50432a5ec31b8ed29859825169c32848884ea86bee59528d8dbcf36d6a1ab6d1e0a3cda0491c46624c40212e8afe3d13a8b08982a199c96f8fbaa75892a9ab54d9ba217ab
  | _ => 0

private def backwardRow : ℕ → ℕ
  | 0 => 0x750834c014853254f86226868e0210594388098f245d3af5ca8f07148d43048595824a6cc10623042d64884ac
  | 1 => 0x52750833e007052a98a062268c8b261101c025d1871e34f1b509522e60495905e213b214a96b12c6012212b0633
  | 2 => 0x215274e034c007052654f86226821202a059436803a460acc975c40f0d148c42d1ebd5334ac53823030b3464884ac
  | 3 => 0x1321524ce033e007050254eae2268212501c594566d00a105c31e209522332b57b064587a71aa9ab1686012212b0633
  | 4 => 0xc721524ce053e1c31102986ae2868c8b3aa0ba3206c42424112aa5e3cf2060015ad04d0c336a553ac6230b0a64884b6
  | 5 => 0x3e98721064cf1b160149150757122868815141d219028042b5a5c32f04719b408d56301e153b21aa8625628cb371289b18
  | 6 => 0x1a3e0c221224d4064c1c705325ce2e467468b2060429026d8805aad3aa283d2206048b095ed063314ddaa53ce012264b0ab6
  | 7 => 0x59a2a5d4a1224c5033e0032556997196038805684921c026d03310dd69e28a9b072cd46895e753b244a0c38623c10418b1ca3
  | 8 => 0x6c59a3e0d4a10c4d2805c287112a98e372e40f120259699668043628ada056a1d20d602512818bc79870a9382728ceb16411d2c
  | 9 => 0x266c59a3e0d4a122405004c70325025571240396882ea12146ecc2ab60d0c9e443db072cd5c095e753b21ae4623626013a54b023b
  | 10 => 0x267c59a140d721524129b02547112498e0640219a450ada99445cb341edcf0528d9cb860b578c648c38276c53ac12f1d043a35518
  | 11 => 0xda926b859a3e0c72140d45004c5432538211012240c92685921456cc28f6ced69750e4f32742563046bc62770dde07626020d5409e9d
  | 12 => 0xb8500267c59a2a99da152d52832c6c711029028640519b920716a21ebc43624d0cac2ea0484609db8c78ac3b21a78c237ae1d313af9502
  | 13 => 0x34b8503266d0103e2131652d5085685479102e458628396925ea121944cd28900ed39708d961c3cf15b0641c69870dc63d628ceaa7c09d3f
  | 14 => 0x1334b8529106c590680c7216a8078502543257298f922250ca450116a2669cb315e75e1e2e71b3b6000689188c3b26efd64030e15ba54f9e82
  | 15 => 0x8133415c805eb859f2a9872122d52832c6c7a232902014ea1e1268284146ea58b63aad69740fd91c3c25630461e03376186387a61d0d7c09541
  | 16 => 0x688000a39cb55e4c59f444422106212922cf07b750997194e51a1514c5229026d02b467431e2ed99bb60b202d64706091afcc0784e20ba54f9e82
  | 17 => 0x20688800a11cb5444c58e3e217215ea07836e6d4a52454a272e59e24682981956998b63aedfac40ccc1c3c186c247003b270056821231d2a7cf61c1
  | 18 => 0x2e20688800a11cb5444c5a8420c73752212942cf07992a98f924ebc51d76c5220026d63f6cada1e2e719b8610a009641c62d1a19f43308c13a5505ec4
  | 19 => 0x1cae32688a10a11e351c4c590502111606807923e014a56ced8b7587539e02292142a98bb384d1f9b5f00c1c86086ad708c3b27ca864412195c560f5d41
  | 20 => 0x7d79920682841c81c80444c5960649da122a07bc6e294a586757014e20f242ec613556cd6182835a2a0471b323656030471063e70fd6878d1533a0d05e89
  | 21 => 0x1c7d79924688040a81ba74b08596000d13378d50b93b187c302ec42e22a06aa2661229605d8b46cadfac290191c740a20a188c3c57c793382a1a0ad36f44c7
  | 22 => 0x2f0a7dc996e0080434821354b0c5960675da153187925cf07226c918a72e34c3f022841156cc99c28c9a2a50e81073cb1f3047106487054dc0131d3450d05ead
  | 23 => 0x1221087dca06e788162a153805f0859a629872b784c51b1a607c36ced12e22754084a70a2912ce0070c5dfc16aa993d600d612908e32d7005f44691413a1924cc7
  | 24 => 0x81221087dcb72a788000a5a1264ab8d0e1af1db1224c7b6166d4a28674e2b4ebcc2a502841460196096ac81977a1d981804a0ad46d064832fe2388d1e4c57d29d02
  | 25 => 0x1635221087dcae4e008250a5a11e1c4de1a2a988b1528159b3a607c36cedeb7545052f64a182238cc4030c5dfac6b004879315f12911234770056a3692a0ba1808ccb
  | 26 => 0x2b16952210909cbb200069e2a161a7267d01a30f14b128747b64c287117ac912e605942a5edc41c1218bc024b229b88059b874d638395183c868fdf02928e62d9664641
  | 27 => 0x15a116ed2110909cae4e6880f2b0c680267de1d625133d52812832c6c705385d93754a0c2f144982267144076d1dd1e6afd601932a009911033e71316a38d2c1341904ccd
  | 28 => 0xe55c2170d211087c7bb4e688212a15e004a4d0161ac872a0674e1b6e623a26299eae2ebd412931441460cc38a6aa5fc49405b4c3c2562d71023486819f02968e0ba9a6464e
  | 29 => 0x4ee55c216ed211087c7962a848003415e03270d91c307512a2f1d2924c6c7377a21749401e2af5028a2902d589e0c356c188d99b8612a30990d203e32fd6239d3664f9609d0c
  | 30 => 0x164ee55c230ed211087c7b220842935475e034ab859a2a4933d40d4e006e1e3c9865d1018a205381ca169936be0b16ca4f4494ce40d8019630128e34e2931f4d692e7ba7f40602
  | 31 => 0x211608e559f16ed211383de1d2a848135415bb5646091a7a0e4878a812c75d0d4a200984194ebd68e502a0b8026d8b3605c33e88d8f4c752a34846d27091afd640965284f9a0a88c
  | 32 => 0x9212508e559816ed5110a547b26e7481c34d41a944b901f42f1c335e4c5124c6e3c986b5ec56039388021e4191af8b310129d4198fdb463cb20289d403512f2e2239f341341852909
  | 33 => 0x167e11d08e559848ed5116a0c7ae6e149a534a512664cde472a4a4bd8a810ad15187430320e1958406b85e5843e009d8c06131f9e50da587752a09ba28e7026818644a45284f2f4c4cd
  | 34 => 0x11167e11d08a9583309523b6acdca632689a16415e2944b89497ab07375b187c7981ca8d86bc4018a5a43f14c539c60820006cf884194ea73436181288942951712ca233d4e7899a5c654
  | 35 => 0x1c916a7cc2508a8eab16ed21a3309e2e06cd4a164f512626b47478c4a4cc8a047852c55fc339398b7581c6c86828420809e0d2612831b5ea1b3e7545c10008e582287a2179f36854134ea8c
  | 36 => 0x2dc916a7e12208a8eab30ed23c5ccc7a63285e93351c6924b31fc99d147165318e036e6c2ac86ca9014021695141e44a61458c00cd13c120d8f38aa097a8471003e2f2ca4da94e7baad40609
  | 37 => 0x542dc916a7e12208cce9848edfa15c0c7999315e9c0a5a7124b30d0e8c9a537364d5c71af1943a4b4401601c54869013a92abd031a8b0f002f45b55748e0909b4030228a1f4496e2b4f194c4d7
  | 38 => 0x15522dc913a7e14609395a130ed21a383d6b29315e930ab9bb54b0c73406f03b336b1fc798c240d249a9195459388022a0a2a9298806c5dd1e2842823aa197a805360517d2d038134e7d7ad60644
  | 39 => 0x2495522dc913a7e146083d59864ed21a38b62b76885ea59c146b50e6de0e7eb172a064e4272d323c3a551101610599214c4419009a536a1548175ea0f14748c1099b00620b019f4496e2b4fb34e8d7
  | 40 => 0x61a95482d7118e3612508e55c91f1a2bc387d68154cdea134ee1a959499349c0c3964e4df88986c2b7009a812603a41daaa2099212988aa80911e2ed91d3b01978ca336057292d03813667daacf9d44
  | 41 => 0x562e49548957118ef213d08e4e1f3119fad02cc7bb691469354d67030f0cd1600c94d236b10854cc075033218b78275392502844ca80a50c5f56c17a745b233d5d1109b025beac1ad449ee103ab252d89
  | 42 => 0x2e30f24958e2d291389213d08cd59f731a2bb6aa968106846d27e1e180826d9349c49316524c7d03a286376352619586a885aaa184a4558410465d38eb0d8f53ae197c8053605a292d038b765d4fb8f84c4
  | 43 => 0x1dae56624958e9521116061468acce1f241dfbca4b5c9d326de8f5412729270e09a00ca80c06d50d11a8aa2c6c982b49459417acc444c6e9d18aa75641e5e4258eb15c1309b02d20b619f449ee2e3ab252e89
  | 44 => 0x1ddae56624957e2d2118e7e13d8a48e3c731a92d02ccd9954849849c761b54a30d501a0d154a3047b64c014b4505d937595854aaa5a4233d2c4316131385b3626d3ae1871004be05c413eeb8b651d5a7d784c4
  | 45 => 0x918c2e1e2e49542a5c918e061258acce19243523ca4a96bba26c98c34f6735450db1f7e743ab07054502c2aa2c009a655948da1e64c53cd6f5ac90105ec535f2c2db815df48ba3ad02bc190449ee2fb0b851d09
  | 46 => 0x323f199b51e6021c482d5ad0ade155614533f3aed2b65c55cb4931dece541de03624c61a4314754536c51b989cf430306806225a4085e4ab4a005e05da634cbeb241623b15d1280536d20712ca5fa5727ba137b044
  | 47 => 0xab23ee41b51e60237482ea2d0af214661455c98e29fbbab3861d6915ea1550cda90ecc71ab69974c224d2b6027242c63068124e20cafac5a5531b76cc0005c31e45625a0ae8df109b13002bea2d529ee2f61b851d09
  | 48 => 0x7cab26f541c730b424948283d4174611d603d5bf72ed09a7ad1e26326e60c66a61c11c4eb1c9d148b16b6d2b65d182d024a8406585a4590200bca812d05da6353af88411a23d5e7a8c136d5fb185f381252e3ac57a902
  | 49 => 0x647cac26f541c75744249a829cad16d0c3d60fc3a11f0523c32ccdbb98749a5343a7298c31b5b629972a22d645002703430020292a7662a0ac5aecd1a9cb905eb2bc495025e1742515abe8f03ec4a0a029ee2f58b94b19e
  | _ => 0

private def F (k i : ℕ) : ℕ :=
  (forwardRow k >>> (7 * i)) % 128

private def G (k i : ℕ) : ℕ :=
  (backwardRow k >>> (7 * i)) % 128

private def Q (i j : ℕ) := (2*i+3)^2 + (2*i+3)*(2*j+2) + (2*j+2)^2

private def test (k i : ℕ) : Bool :=
  let m := 51 + k
  let j := F k i
  let t := G k i
  decide (m ≤ i) ||
    (decide (j < m ∧ t < m ∧ G k j = i ∧ F k t = i ∧ Q i j ≤ 100000) &&
      isPrimeTiny (Q i j))

private def good (k : ℕ) : Bool :=
  decide (50 ≤ k) || checkTree (test k) 7 0

private theorem checked_0_0 : checkTree good 0 0 = true := by
  decide +kernel

private theorem checked_0_1 : checkTree good 0 1 = true := by
  decide +kernel

private theorem checked_0_2 : checkTree good 0 2 = true := by
  decide +kernel

private theorem checked_0_3 : checkTree good 0 3 = true := by
  decide +kernel

private theorem checked_0_4 : checkTree good 0 4 = true := by
  decide +kernel

private theorem checked_0_5 : checkTree good 0 5 = true := by
  decide +kernel

private theorem checked_0_6 : checkTree good 0 6 = true := by
  decide +kernel

private theorem checked_0_7 : checkTree good 0 7 = true := by
  decide +kernel

private theorem checked_0_8 : checkTree good 0 8 = true := by
  decide +kernel

private theorem checked_0_9 : checkTree good 0 9 = true := by
  decide +kernel

private theorem checked_0_10 : checkTree good 0 10 = true := by
  decide +kernel

private theorem checked_0_11 : checkTree good 0 11 = true := by
  decide +kernel

private theorem checked_0_12 : checkTree good 0 12 = true := by
  decide +kernel

private theorem checked_0_13 : checkTree good 0 13 = true := by
  decide +kernel

private theorem checked_0_14 : checkTree good 0 14 = true := by
  decide +kernel

private theorem checked_0_15 : checkTree good 0 15 = true := by
  decide +kernel

private theorem checked_0_16 : checkTree good 0 16 = true := by
  decide +kernel

private theorem checked_0_17 : checkTree good 0 17 = true := by
  decide +kernel

private theorem checked_0_18 : checkTree good 0 18 = true := by
  decide +kernel

private theorem checked_0_19 : checkTree good 0 19 = true := by
  decide +kernel

private theorem checked_0_20 : checkTree good 0 20 = true := by
  decide +kernel

private theorem checked_0_21 : checkTree good 0 21 = true := by
  decide +kernel

private theorem checked_0_22 : checkTree good 0 22 = true := by
  decide +kernel

private theorem checked_0_23 : checkTree good 0 23 = true := by
  decide +kernel

private theorem checked_0_24 : checkTree good 0 24 = true := by
  decide +kernel

private theorem checked_0_25 : checkTree good 0 25 = true := by
  decide +kernel

private theorem checked_0_26 : checkTree good 0 26 = true := by
  decide +kernel

private theorem checked_0_27 : checkTree good 0 27 = true := by
  decide +kernel

private theorem checked_0_28 : checkTree good 0 28 = true := by
  decide +kernel

private theorem checked_0_29 : checkTree good 0 29 = true := by
  decide +kernel

private theorem checked_0_30 : checkTree good 0 30 = true := by
  decide +kernel

private theorem checked_0_31 : checkTree good 0 31 = true := by
  decide +kernel

private theorem checked_0_32 : checkTree good 0 32 = true := by
  decide +kernel

private theorem checked_0_33 : checkTree good 0 33 = true := by
  decide +kernel

private theorem checked_0_34 : checkTree good 0 34 = true := by
  decide +kernel

private theorem checked_0_35 : checkTree good 0 35 = true := by
  decide +kernel

private theorem checked_0_36 : checkTree good 0 36 = true := by
  decide +kernel

private theorem checked_0_37 : checkTree good 0 37 = true := by
  decide +kernel

private theorem checked_0_38 : checkTree good 0 38 = true := by
  decide +kernel

private theorem checked_0_39 : checkTree good 0 39 = true := by
  decide +kernel

private theorem checked_0_40 : checkTree good 0 40 = true := by
  decide +kernel

private theorem checked_0_41 : checkTree good 0 41 = true := by
  decide +kernel

private theorem checked_0_42 : checkTree good 0 42 = true := by
  decide +kernel

private theorem checked_0_43 : checkTree good 0 43 = true := by
  decide +kernel

private theorem checked_0_44 : checkTree good 0 44 = true := by
  decide +kernel

private theorem checked_0_45 : checkTree good 0 45 = true := by
  decide +kernel

private theorem checked_0_46 : checkTree good 0 46 = true := by
  decide +kernel

private theorem checked_0_47 : checkTree good 0 47 = true := by
  decide +kernel

private theorem checked_0_48 : checkTree good 0 48 = true := by
  decide +kernel

private theorem checked_0_49 : checkTree good 0 49 = true := by
  decide +kernel

private theorem checked_0_50 : checkTree good 0 50 = true := by
  decide +kernel

private theorem checked_0_51 : checkTree good 0 51 = true := by
  decide +kernel

private theorem checked_0_52 : checkTree good 0 52 = true := by
  decide +kernel

private theorem checked_0_53 : checkTree good 0 53 = true := by
  decide +kernel

private theorem checked_0_54 : checkTree good 0 54 = true := by
  decide +kernel

private theorem checked_0_55 : checkTree good 0 55 = true := by
  decide +kernel

private theorem checked_0_56 : checkTree good 0 56 = true := by
  decide +kernel

private theorem checked_0_57 : checkTree good 0 57 = true := by
  decide +kernel

private theorem checked_0_58 : checkTree good 0 58 = true := by
  decide +kernel

private theorem checked_0_59 : checkTree good 0 59 = true := by
  decide +kernel

private theorem checked_0_60 : checkTree good 0 60 = true := by
  decide +kernel

private theorem checked_0_61 : checkTree good 0 61 = true := by
  decide +kernel

private theorem checked_0_62 : checkTree good 0 62 = true := by
  decide +kernel

private theorem checked_0_63 : checkTree good 0 63 = true := by
  decide +kernel

private theorem checked_1_0 : checkTree good 1 0 = true :=
  checkTree_merge good 0 0 checked_0_0 checked_0_1

private theorem checked_1_2 : checkTree good 1 2 = true :=
  checkTree_merge good 0 2 checked_0_2 checked_0_3

private theorem checked_1_4 : checkTree good 1 4 = true :=
  checkTree_merge good 0 4 checked_0_4 checked_0_5

private theorem checked_1_6 : checkTree good 1 6 = true :=
  checkTree_merge good 0 6 checked_0_6 checked_0_7

private theorem checked_1_8 : checkTree good 1 8 = true :=
  checkTree_merge good 0 8 checked_0_8 checked_0_9

private theorem checked_1_10 : checkTree good 1 10 = true :=
  checkTree_merge good 0 10 checked_0_10 checked_0_11

private theorem checked_1_12 : checkTree good 1 12 = true :=
  checkTree_merge good 0 12 checked_0_12 checked_0_13

private theorem checked_1_14 : checkTree good 1 14 = true :=
  checkTree_merge good 0 14 checked_0_14 checked_0_15

private theorem checked_1_16 : checkTree good 1 16 = true :=
  checkTree_merge good 0 16 checked_0_16 checked_0_17

private theorem checked_1_18 : checkTree good 1 18 = true :=
  checkTree_merge good 0 18 checked_0_18 checked_0_19

private theorem checked_1_20 : checkTree good 1 20 = true :=
  checkTree_merge good 0 20 checked_0_20 checked_0_21

private theorem checked_1_22 : checkTree good 1 22 = true :=
  checkTree_merge good 0 22 checked_0_22 checked_0_23

private theorem checked_1_24 : checkTree good 1 24 = true :=
  checkTree_merge good 0 24 checked_0_24 checked_0_25

private theorem checked_1_26 : checkTree good 1 26 = true :=
  checkTree_merge good 0 26 checked_0_26 checked_0_27

private theorem checked_1_28 : checkTree good 1 28 = true :=
  checkTree_merge good 0 28 checked_0_28 checked_0_29

private theorem checked_1_30 : checkTree good 1 30 = true :=
  checkTree_merge good 0 30 checked_0_30 checked_0_31

private theorem checked_1_32 : checkTree good 1 32 = true :=
  checkTree_merge good 0 32 checked_0_32 checked_0_33

private theorem checked_1_34 : checkTree good 1 34 = true :=
  checkTree_merge good 0 34 checked_0_34 checked_0_35

private theorem checked_1_36 : checkTree good 1 36 = true :=
  checkTree_merge good 0 36 checked_0_36 checked_0_37

private theorem checked_1_38 : checkTree good 1 38 = true :=
  checkTree_merge good 0 38 checked_0_38 checked_0_39

private theorem checked_1_40 : checkTree good 1 40 = true :=
  checkTree_merge good 0 40 checked_0_40 checked_0_41

private theorem checked_1_42 : checkTree good 1 42 = true :=
  checkTree_merge good 0 42 checked_0_42 checked_0_43

private theorem checked_1_44 : checkTree good 1 44 = true :=
  checkTree_merge good 0 44 checked_0_44 checked_0_45

private theorem checked_1_46 : checkTree good 1 46 = true :=
  checkTree_merge good 0 46 checked_0_46 checked_0_47

private theorem checked_1_48 : checkTree good 1 48 = true :=
  checkTree_merge good 0 48 checked_0_48 checked_0_49

private theorem checked_1_50 : checkTree good 1 50 = true :=
  checkTree_merge good 0 50 checked_0_50 checked_0_51

private theorem checked_1_52 : checkTree good 1 52 = true :=
  checkTree_merge good 0 52 checked_0_52 checked_0_53

private theorem checked_1_54 : checkTree good 1 54 = true :=
  checkTree_merge good 0 54 checked_0_54 checked_0_55

private theorem checked_1_56 : checkTree good 1 56 = true :=
  checkTree_merge good 0 56 checked_0_56 checked_0_57

private theorem checked_1_58 : checkTree good 1 58 = true :=
  checkTree_merge good 0 58 checked_0_58 checked_0_59

private theorem checked_1_60 : checkTree good 1 60 = true :=
  checkTree_merge good 0 60 checked_0_60 checked_0_61

private theorem checked_1_62 : checkTree good 1 62 = true :=
  checkTree_merge good 0 62 checked_0_62 checked_0_63

private theorem checked_2_0 : checkTree good 2 0 = true :=
  checkTree_merge good 1 0 checked_1_0 checked_1_2

private theorem checked_2_4 : checkTree good 2 4 = true :=
  checkTree_merge good 1 4 checked_1_4 checked_1_6

private theorem checked_2_8 : checkTree good 2 8 = true :=
  checkTree_merge good 1 8 checked_1_8 checked_1_10

private theorem checked_2_12 : checkTree good 2 12 = true :=
  checkTree_merge good 1 12 checked_1_12 checked_1_14

private theorem checked_2_16 : checkTree good 2 16 = true :=
  checkTree_merge good 1 16 checked_1_16 checked_1_18

private theorem checked_2_20 : checkTree good 2 20 = true :=
  checkTree_merge good 1 20 checked_1_20 checked_1_22

private theorem checked_2_24 : checkTree good 2 24 = true :=
  checkTree_merge good 1 24 checked_1_24 checked_1_26

private theorem checked_2_28 : checkTree good 2 28 = true :=
  checkTree_merge good 1 28 checked_1_28 checked_1_30

private theorem checked_2_32 : checkTree good 2 32 = true :=
  checkTree_merge good 1 32 checked_1_32 checked_1_34

private theorem checked_2_36 : checkTree good 2 36 = true :=
  checkTree_merge good 1 36 checked_1_36 checked_1_38

private theorem checked_2_40 : checkTree good 2 40 = true :=
  checkTree_merge good 1 40 checked_1_40 checked_1_42

private theorem checked_2_44 : checkTree good 2 44 = true :=
  checkTree_merge good 1 44 checked_1_44 checked_1_46

private theorem checked_2_48 : checkTree good 2 48 = true :=
  checkTree_merge good 1 48 checked_1_48 checked_1_50

private theorem checked_2_52 : checkTree good 2 52 = true :=
  checkTree_merge good 1 52 checked_1_52 checked_1_54

private theorem checked_2_56 : checkTree good 2 56 = true :=
  checkTree_merge good 1 56 checked_1_56 checked_1_58

private theorem checked_2_60 : checkTree good 2 60 = true :=
  checkTree_merge good 1 60 checked_1_60 checked_1_62

private theorem checked_3_0 : checkTree good 3 0 = true :=
  checkTree_merge good 2 0 checked_2_0 checked_2_4

private theorem checked_3_8 : checkTree good 3 8 = true :=
  checkTree_merge good 2 8 checked_2_8 checked_2_12

private theorem checked_3_16 : checkTree good 3 16 = true :=
  checkTree_merge good 2 16 checked_2_16 checked_2_20

private theorem checked_3_24 : checkTree good 3 24 = true :=
  checkTree_merge good 2 24 checked_2_24 checked_2_28

private theorem checked_3_32 : checkTree good 3 32 = true :=
  checkTree_merge good 2 32 checked_2_32 checked_2_36

private theorem checked_3_40 : checkTree good 3 40 = true :=
  checkTree_merge good 2 40 checked_2_40 checked_2_44

private theorem checked_3_48 : checkTree good 3 48 = true :=
  checkTree_merge good 2 48 checked_2_48 checked_2_52

private theorem checked_3_56 : checkTree good 3 56 = true :=
  checkTree_merge good 2 56 checked_2_56 checked_2_60

private theorem checked_4_0 : checkTree good 4 0 = true :=
  checkTree_merge good 3 0 checked_3_0 checked_3_8

private theorem checked_4_16 : checkTree good 4 16 = true :=
  checkTree_merge good 3 16 checked_3_16 checked_3_24

private theorem checked_4_32 : checkTree good 4 32 = true :=
  checkTree_merge good 3 32 checked_3_32 checked_3_40

private theorem checked_4_48 : checkTree good 4 48 = true :=
  checkTree_merge good 3 48 checked_3_48 checked_3_56

private theorem checked_5_0 : checkTree good 5 0 = true :=
  checkTree_merge good 4 0 checked_4_0 checked_4_16

private theorem checked_5_32 : checkTree good 5 32 = true :=
  checkTree_merge good 4 32 checked_4_32 checked_4_48

private theorem checked_6_0 : checkTree good 6 0 = true :=
  checkTree_merge good 5 0 checked_5_0 checked_5_32

private theorem spec (k i : ℕ) (hk : k < 50) (hi : i < 51 + k) :
    F k i < 51 + k ∧ G k i < 51 + k ∧ G k (F k i) = i ∧ F k (G k i) = i ∧
    Nat.Prime (Q i (F k i)) := by
  have ht := checkTree_sound good 6 0 checked_6_0 k (Nat.zero_le _) (by omega)
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at ht
  have hu := checkTree_sound (test k) 7 0 (ht.resolve_left (by omega)) i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨hf, hg, hgf, hfg, hq⟩, hp⟩ := hu.resolve_left (by omega)
  exact ⟨hf, hg, hgf, hfg, isPrimeTiny_sound hq hp⟩

private theorem interval (m : ℕ) (hl : 50 < m) (hu : m ≤ 100) :
    ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
      Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2) := by
  have h51 : 51 ≤ m := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h51
  have hk : k < 50 := by omega
  have h (i : Fin (51 + k)) := spec k i.val hk i.isLt
  let f : Fin (51 + k) → Fin (51 + k) := fun i => ⟨F k i.val, (h i).1⟩
  let g : Fin (51 + k) → Fin (51 + k) := fun i => ⟨G k i.val, (h i).2.1⟩
  have hgf : Function.LeftInverse g f := fun i => Fin.ext (h i).2.2.1
  have hfg : Function.RightInverse g f := fun i => Fin.ext (h i).2.2.2.1
  exact ⟨⟨f, g, hgf, hfg⟩, fun i => (h i).2.2.2.2⟩

end PrimeMatchings

theorem OMA.solution : OMA.R_oeis_a321610_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact PrimeMatchings.interval
