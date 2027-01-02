import OMAReductions.R_oeis_a251416_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex for the two-prefix mask verifier and uniform exit sets.
-- Credit: Sudharsan Rajendiran (statement), @qadmium (greedy and earlier_divisor).
-- Credit: Authors of the linked A251416 exit-set proof through 1200, @charlesbreeze (periodic masks).
-- Source: https://oeis.org/A251416
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89e6aac97957cacff6e3c4bd3f235ebc05547a6a/proofs/oeis-a251416.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/432497
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/432362
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f49e93eadbdb5985ff152ea29a27e680c7671f5/proofs/oeis-a253609.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean

/-!
Six primes can occur. Five sets work for all thresholds in this interval.
For the prime 2, we use two seven-element sets, one up to 2160 and
another above 2160. The absence of a multiple of 1193 in 2418 terms and
of 1367 in 2646 terms places the exits before the required first birth.

We extend the indexed replay for the sibling two-witness case. Each
step verifies the greedy rule via masks from A253609 and checks the
sentinels only as far as the respective prefix requires.
-/

open OMA.S_oeis_a251416 OMA.R_oeis_a251416_R1_H2_R1

namespace YellowstoneSetMask

private def periodic (p n : ℕ) : ℕ := (2^(p*n)-1)/(2^p-1)

private def marked (u x : ℕ) : ℕ :=
  u.primeFactorsList.foldr (fun p b => periodic p (x / p + 1) ||| b) 0

private lemma period_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (2^p - 1) * periodic p n = 2^(p*n) - 1 := by
  have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  induction n with
  | zero => simp [periodic]
  | succ n ih =>
    have aux : 2^(p*(n+1)) - 1 = (2^p - 1) * (2^p * periodic p n + 1) := by
      rw [Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, ih]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    unfold periodic at *
    rw [aux, Nat.mul_div_cancel_left _ (by omega)]

private lemma period_bit {p : ℕ} (hp : 0 < p) (n i : ℕ) (hi : i < p*n) :
    (periodic p n).testBit i = true ↔ p ∣ i := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
    have step : periodic p (n+1) = 2^p * periodic p n + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^p-1 by omega)
      rw [period_eq hp, Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, period_eq hp]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    rw [step, Nat.testBit_two_pow_mul_add _ h i]
    split
    next hl =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e ▸ dvd_zero _, fun hd => by
        by_contra hn
        exact (Nat.not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)⟩
    next hn =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-p) (by omega)]
      exact (Nat.dvd_sub_iff_left (show p ≤ i by omega) (dvd_refl p))

private lemma fold_bit (l : List ℕ) (pos : ∀ p ∈ l, 0 < p)
    (i x : ℕ) (hx : i < x) :
    (l.foldr (fun p b => periodic p (x/p+1) ||| b) 0).testBit i = true ↔
    ∃ p ∈ l, p ∣ i := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := pos p (by simp)
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true,
      period_bit hp _ _ (hx.trans (Nat.lt_mul_div_succ x hp)),
      ih (fun q h => pos q (by simp [h])), List.mem_cons]
    constructor
    · rintro (e|⟨q,h,d⟩)
      · exact ⟨p, Or.inl rfl, e⟩
      · exact ⟨q, Or.inr h, d⟩
    · rintro ⟨q,rfl|h,d⟩
      · exact Or.inl d
      · exact Or.inr ⟨q,h,d⟩

private lemma marked_bit {u i x : ℕ} (hu : 0 < u) (hi : i < x) :
    (marked u x).testBit i = true ↔ 1 < u.gcd i := by
  unfold marked
  rw [fold_bit _ (fun _ h => Nat.pos_of_mem_primeFactorsList h) _ _ hi]
  constructor
  · rintro ⟨q,h,d⟩
    have ⟨hq,hd⟩ := (Nat.mem_primeFactorsList hu.ne').mp h
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left i hu) (Nat.dvd_gcd hd d))
  · intro h
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show u.gcd i ≠ 1 by omega)
    exact ⟨q,(Nat.mem_primeFactorsList hu.ne').mpr ⟨hq, dvd_trans d (Nat.gcd_dvd_left u i)⟩,
      dvd_trans d (Nat.gcd_dvd_right u i)⟩

-- The shifted word stores 2646 candidate terms in little-endian 14-bit fields.
private def D (i : ℕ) : ℕ := (0x2648c372660cad2610c972658c552650c47264217125f84c7312c98e311498830cc986390c98c1304c232608c712600c6725f17b126284bd30a497a304c97831ac972301496c2f8c976309c974306c970302496a2fc496e3174968314c9645dd496612c4c932588c592580c1f2578bab2570b712568c3b2550bbf2558bfd2530be72560c3f254174d25384a92fac95230e494a307494881d4942128cbdf2518c0f24e0c012510c2b2500c3524f971124f049d2f6493a30849342f149302da49362fcc9322f5c92e2f2492c2eb492a2e0c9288014924124cbd32498c7b2480bed2488c432478bb12468b5f2470c032450c0d24496b7246048b2bf49162f9490e2f6c90c2ef49082f1c90a2f04904360c9101204bb32408bef2403a73241847f2dd48fe2e7c8fa2df48f431248ee2ffc8e82dac8fc2ed48f82ebc8f62e8c8f22e148f02dfc8ec2ea48ea2e548e62f448e42e948e22e3c8dc2d348de2de48d42dcc8e02e2c8da2e048d858348d611a4bbb2348bd52340ba12338b872328b532330b6d23215ef23104632d9c8c62e448c22ccc8c02b548be2d2c8bc2d648b857448b21174b6122e8b5522d8b4922d0b3d22c0af722b9e5322b04552cdc8aa2cac8a82c948a22f348982be48a62d8c8a4562c8a0113cb192278b4f2270b452268b3b225956d22504492e5c8922d0488e2aec8902c3488c333c8841114b312228b27220954f22204432b6c8862c4c8802c7487c54ec87610fcb0721f8b0121e8afb21e0aef21d0b5b21c8ba721c0b3521b0b0f21a8a5121b8ae921a0b1f2198b392190b172170ad32188af52180b0921794e1216042d2b8c85a2b748562d0c8502b1c8522c1484c2bac846530c840109cad72138c6f21504252adc84a2b448422b2c8482afc8442c8483e2c2c83c2b7c83a2b24838b4a4834106cac320d8aaf20b8aa520a0acd2088ab12071caf20584192ae48322acc8302ab482c2a9c8242a8482030b4826103ca792078a952068a9b2060a7d2050a91204142d1ff840929dc812305482a101ca2b2038a9d2028a5b2010a452030a712020a652018a592008a4d2000bf71ff03fd29ac7fa6f747f80feca471fd8a3b1fb8a351f90a2f1fd0a871fc8a731fc13c91fb03f5286c7ea29a47e84ed47e60fc4a8f1f88a6d1f80a071f689e51f78a291f70a891f48a151f60a4f1f50a331f40a251f18a091f58a411f313791f203e528747ca297c7c427a47c228fc7bc27147b625cc7c0285c7ba2e747b80f7ca011ef8a831ec8a271ed0a551ec13331ea83d7282c7ae27fc7a827cc7ac288c7a628dc7a44c547ce0f44a8d1e88a431e789af1e809f91e709cb1e6899d1e509411e60a0f1e312f71e483cb26e4796281479027ec78669c47800f1c9ed1e389e11e289db1e209cf1e109d51e089c31dd89bd1df89e71df09f11de89dd1de129d1dd03b926ec7722864770280c76e275c76c270476a2654768a2c47620ecc9b11d9899f1d909c91d809bf1d792611d703ad261c75a2604758264c75425b4756277c750274474a667c7440ea49751d489631d389571d309ab1d209a11d192251ce03a126d4742269c740262c73e25f473c2584736254c73a2664734273473226cc72c24c4726245c730252c72a2b1471c0e5c9371cb89451c4893f1ca098d1c909831c889791c811cb1c6838f244c71e25bc71846dc7140e2c9391c589511c189471c40a4b1c389911c30a0d1c209671c088f31c2892d1c109691c008d71bd88991bf89271be89111bf08fb1bc89211be091b1bd090d1bc18411ba8377243c6ee24246ec24cc6e844fc6e40dcc9031b98a531b8037124a46e2247c6dc44846de0db49151b689011b609651b488d11b188871b588fd1b508eb1b388e51b4097f1b3093b1b289191b088b31b208f71b108ed1b010db1ae835f237c6be234c6bc28446b80d6c8d91ad88c51ab10bd1ad035923346b223c46b05d4c6ae0d5495d1aa88a11aa08ff1a888ab1a988c71a908c11a688b51a808bb1a788b11a7093d1a608e71a5887d1a508cf1a4a40d1a40347238c68e232468a225468421ec67e211c68c22bc686228c68222a4688227468026dc67c0cf489319e902719e033b225c676222c67026946740cdc88f19b888119b167319c8335223466a21dc666212c66822e4660211466221fc664224465e21bc65a2354654218c658222464e3f5c6480cac879195897b197032920d4652218465021b464c219c64a2154646213c64421cc640219463620ec642215c63e21d463c3e446300c7484918e884318e083118d082b18c881f18b080918b884d18a882f18a0f5f18903132064626216c62022dc6181ffc62220b461e1fe461c1eac60e1e44604204c61a2094616206c61420446103c6460c0c1480d182880718207fd1818f0518003011fec6021f8c5fe1f745fc1f1c5f81ec45f61fcc5f43b745e80be47d717c87f517c080317b87e717b07af17894b317e82f51e045ea1f145e61ee45e41fa45e03aac6120bbc7a9177883d176881717707f117487a5172077f17607cb1750e8317582e71ecc5ce1eb45cc39bc5ca0b8c7a717187d1170880b1710797170081d16f876316f07df16e07b716c8e5117402dd1c945ba1e6c5b61e545b422145b00b5c7a116b879316b07d916a878716a07e5169873916806e3169078f16887991668e0b16502cf1e2459e1e0c59c1df45981dac5961d945921ddc5901e1458e1d6c58c4d8c5820b14771162877b162076715f07211618753161083716002bd1dbc57a1d0c5761cb45781d645741ccc56e1a6c56a1c345701cfc56c1cc45684b945640acc74d159875f158873d157871b15607a31548775153071915807471570741156880115c82ab1a445561cd45541cec5501cbc54e1fbc57e0a946cb15287151520707151126715182a11ca45421c3c5401bd453a1d745341ba452e1abc53c1c8c53e1c445381c2c5361bfc5301bb452c1efc5320a546ef14a8cdf14882931b9c5261b845241c5c5201c0451e1bac51c1b74510476c5280a346bf14686d514606c914506b714486cf14011b114282871aac50e1b6c50c1b44508323c5160a0c66b14186a91410c8513f82811a645021be44fc1b5c4fa1ad44f819c44f61a4c4f419f44f2199c4f06c744ec09dc6a513b86b3138069713a86c113a06a71398673138868d1360687139069f137868b1370c17136826b19ec4d619b44d4437c4ce09a4675134866f13406631330bf9132026519744ca195c4c4192c4c619144c01c744b4097c65112f865f12f064312e863512e061912d906f12c025918e44b21c144ac095c6bd12b868f12a8661129060512a063312986f312802511a044a218dc49e156449217b449c18fc49a19644982ddc4c2092c601125863b123064f12185e9125062d1240621123861b122861512206c31210241182c482189448017e447a178c47e183c47c17dc4781ac446008ec5fd11d85ef11a8f8f11d02391794472189c47018c446e187446c2bfc46808cc5df119860911905ff11885f51178ae1117022d176445a180c45818a4456177445014fc44a160c452171c454174c44e170444c16ec44819a4442088c5eb11185c311105b910d85af11005e110f85c510f0ecb10e021d169443a166c434175c43215ec42a16a443017c442e16f442c162442815bc42614ec4201484424168c422167441e165c41c173441859e441a082c5871058a2d1050209162c412168440215d441016dc40e15ac408151440c164440a161440615b43fe159c40415fc40037ac3fc07f44d90fe85610fc855b0fe05730fd05690fc09d30fd81f713b43ee15543ec15c43ea158c3e8151c3e436943de07cc54f0f9853d0f885370f805490f505330f6855f0f6054b0f489970f301eb14c43d614ac3d016d43dc079c4f90f3851f0f2854d0f004c30f2052d0f105230f0895b0f181df14743be16343ba154c3b616c43b414d43ae137c3bc14643b213d43b014343ac13bc3aa15e43b8074c4b70e984730e904fb0e8090b0ea01cf140439e326c3a207345070e684db0e604af0e584990e504f10e4050f0e28c7f0e101c91374392138c38e134438c132c388150c38007044d70e084e50df84bb0de84910df04c90de04e70dc88a70e701bb11b43761314374149438606dc4a50db84f70db047b0da84b90da04bf0d905130dc01b112d436212ac36021ac35a06bc49f0d784850d504d30d384870d204610d704ad0d604b30d584a70d4849b0d404a10d304970d0848d0cf08390cd81a5123c34a13a4344068c4570d184830d004890cf84770ce84710ce04950cd04390cc04670ca8b2f0d9819910c433211ac32e117c32c114c3201134328119432611e43241f5431e06444350c884470c707c10c6018d108c31a10ec3100fbc3161164314112c3122a8c30c06144330c284510c204370c184030c003b50bd039b0c1041d0c0847d0c3817f10342fe10bc2fc10f42fa10842f829742ee05ec4110bd84050bc84290bc041f0bb07490ba01750fe42ea0fcc2e611042e410ac2da0f4c2e210542e01cac2dc05bc3e70b7840b0b603dd0b403af0b584010b503f70b487030b281670f842ce0f6c2c60f542cc0fb42c80f8c2c41b942be05843cf0b083c30b004170af015d0f142ba1b1c2b8056c3ff0ad83c10ac83830ab03490ad03bd0ab83ab0aa03a50a7839f0ac03b10aa83bb0a9839d0a906950a801510e342a20e4c29c0e2429819dc29a052c3c90a583eb0a503850a483a70a403910a383e90a203bf0a0839509f03790a283870a303810a183750a103690a003b709f813d0d9427a0dec2780c8c27435cc27604e436b09c836109c061309a81370d5c26e0d8c26c0e6426804cc34f09983a3099037d097831f09602db0948331093030b098835d0980351097034b0968345095832d09503270940321093836f08f01250c3424a0ce42480d342460d9c2440c642400bfc2420ccc2381ef423a046c32f08d830708d032508b857d08881190c6c2320c3c2300c0c22c0cfc23e04542b908a834108a031708982fb08902ed0880769087010f0bf421e0ba4216150421004342e108682f708502eb08602e5084831508181070b7c20e0b4420a0b0c20c0c242080afc2040d4c1fe0b241f80a6c1f20b541ec14141e604042d908082cd08002c707f02f107d00fb0adc1f60b041f00aa41ee0a741ea0a441e80b4c1e403c42b5078868907800ef0a5c1de0b2c1dc0ac41ce098c1da09f41c209bc1d80a2c1d60aec1fa03a4211074826d074027f07302af06e00e50a8c1ca0ab41c811bc1d4038c22f0718285071027b070027106f045b06d80df099c1be09cc1b20a7c1b00a241a4091c1aa097419e0a641980934192089c1b409841ae096c1ac093c1a809e41ba034c2150698249068823d0680225067021f06682190658213065025506400c708fc18e0f6418c031420106281fb061024306200c108dc182094c18008a417614e418602fc1e105f827505f020f05e81ed05e023105b020505d021b05c81ff05c01f105b84f305a00b508ac16a085c1620dfc15c02cc1f505981e905901dd05801cb057820705500ad083415a080c1560794158076c1520d0c150029c1c505381bf05301e3052047505280a307bc1460764144070c13e065c14206b4140069c136075c13c0c4413802741a104e81d104d01bd04c02f304c809706e412e104c12c02541b304a819f04a01a9049818704901b504881690480143047818f04701d5046819d04503cd043808b0624116066c118022417304481810430195042818b0420163040828f03f008305dc106060c10405c410005f411001fc12103f816503e815703e01c703d817903c819303c015503a813f03d016b03b815f03b014d039815303a02350390071051c0e205640e004c40de08840d801b412f0368141037006b05140d604ac0d203f40d404a40d004d40c8019c11d033812703301f90318065044c0ca04ec0c204b40c0047c0ba0a9c0b401840c4048c0be045c0bc04140b8042c0b6016410302c811102c00f702b80a902a00dd02b00ff02980f502880d90270245025805302a80f902900f302800ed026804f034409e039c098036c09405b409001240cf02480d50230047038408e03ac08a035c0860334084053c07e010c088032408202f408002dc07c06ac07800f409f01e80b101b803b02ec07601e4072023c074030c07002e406c042406600d40ab01a8099018808d01a009301900cb0180149016802f029405e026c054024404e01f405c021c058020405200ac029015807b0140075013006f011802501a404a02bc0480284042021403c01dc0360134044018c040017403a007c01d00f805700e005100b804b00d007300c001700c804500a003900b005f00a801300fc02600c401e016c024010402200dc0180154012004402000cc01c00b401a008400d002c027005801b00500150028007004002300300190018005003800f002000900100030008001 >>> (14*i)) % 16384

private def check (k s : ℕ) : Bool :=
  let u := D (k+1)
  let v := D (k+2)
  let x := D (k+3)
  let bad := s ||| marked v x
  decide (0 < x ∧ (¬1367 ∣ x ∧ (k+3 < 2418 → ¬1193 ∣ x)) ∧ 1 < u.gcd x ∧ v.Coprime x) &&
    !(s.testBit x) && ((marked u x &&& (2^x-1)) ||| bad == bad)

private def replay : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, k, s => check k s && replay n (k+1) (s ||| 2^D (k+3))

-- No inverse table is trusted. The mask describes all and only the terms
-- already forced by the greedy rule.
private def Prefix (k s : ℕ) : Prop :=
  (∀ i < k+3, yellowstone (i+1) = D i ∧ ¬1367 ∣ yellowstone (i+1) ∧ (i < 2418 → ¬1193 ∣ yellowstone (i+1))) ∧
  ∀ z, s.testBit z = true ↔ ∃ i < k+3, yellowstone (i+1) = z

private lemma advance {k s : ℕ} (pre : Prefix k s) (ok : check k s = true) :
    Prefix (k+1) (s ||| 2^D (k+3)) := by
  let u := D (k+1)
  let v := D (k+2)
  let x := D (k+3)
  have ueq : yellowstone (k+2) = u := (pre.1 (k+1) (by omega)).1
  have veq : yellowstone (k+3) = v := (pre.1 (k+2) (by omega)).1
  have hu : 0 < u := by rw [← ueq]; exact positive (k+1)
  have hv : 0 < v := by rw [← veq]; exact positive (k+2)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at ok
  obtain ⟨⟨⟨hx, absent, common, cop⟩, fresh⟩, mask⟩ := ok
  have rule := greedy k
  have eqx : yellowstone (k+4) = x := by
    apply le_antisymm
    · apply rule.2
      refine ⟨hx, fun i hi e => ?_, by rw [ueq]; exact common, by rw [veq]; exact cop⟩
      have hit := (pre.2 x).mpr ⟨i, hi, e⟩
      exact Bool.noConfusion (fresh.symm.trans hit)
    · by_contra! smaller
      let z := yellowstone (k+4)
      have m1 : 1 < u.gcd z := by rw [← ueq]; exact rule.1.2.2.1
      have m2 : v.Coprime z := by rw [← veq]; exact rule.1.2.2.2
      have bit := congrArg (fun w : ℕ => w.testBit z) mask
      have one := (marked_bit hu smaller).mpr m1
      have no : ¬(marked v x).testBit z = true :=
        fun e => Nat.ne_of_gt ((marked_bit hv smaller).mp e) m2
      have no' : ¬s.testBit z = true := by
        intro h
        obtain ⟨i, hi, eq⟩ := (pre.2 z).mp h
        exact rule.1.2.1 i hi eq
      have bad : (s ||| marked v x).testBit z = false := by
        rw [Nat.testBit_or, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr no', Bool.eq_false_iff.mpr no⟩
      change ((marked u x &&& (2^x - 1)) ||| (s ||| marked v x)).testBit z =
        (s ||| marked v x).testBit z at bit
      have lt : z < x := smaller
      change (marked u x).testBit z = true at one
      rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, one, bad, decide_eq_true lt] at bit
      contradiction
  constructor
  · intro i hi
    by_cases e : i = k+3
    · subst i
      exact ⟨eqx, by rw [eqx]; exact absent⟩
    exact pre.1 i (by omega)
  · intro z
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, pre.2]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨k+3, by omega, eqx.trans e⟩
    · rintro ⟨i,hi,e⟩
      by_cases he : i = k+3
      · subst i
        exact Or.inr (eqx.symm.trans e)
      exact Or.inl ⟨i, by omega, e⟩

private lemma init : Prefix 0 14 := by
  have seed : D 0 = 1 ∧ D 1 = 2 ∧ D 2 = 3 := by decide +kernel
  constructor
  · intro i hi
    interval_cases i <;> simp [first_three.1, first_three.2.1, first_three.2.2, seed.1, seed.2.1, seed.2.2]
  · intro z
    rw [show (14:ℕ) = 2^1 ||| 2^2 ||| 2^3 by decide]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ((rfl|rfl)|rfl)
      · exact ⟨0, by decide, first_three.1⟩
      · exact ⟨1, by decide, first_three.2.1⟩
      · exact ⟨2, by decide, first_three.2.2⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [first_three.1, first_three.2.1, first_three.2.2]

private lemma sound {n k s : ℕ} (pre : Prefix k s) (ok : replay n k s = true) :
    ∀ i < k+n+3, yellowstone (i+1) = D i ∧ ¬1367 ∣ yellowstone (i+1) ∧ (i < 2418 → ¬1193 ∣ yellowstone (i+1)) := by
  induction n generalizing k s with
  | zero => exact pre.1
  | succ n ih =>
    rw [replay, Bool.and_eq_true] at ok
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (advance pre ok.1) ok.2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem replay_ok : replay 2643 0 14 = true := by decide +kernel

private theorem table (i : ℕ) (hi : i < 2646) :
    yellowstone (i+1) = D i ∧ ¬1367 ∣ yellowstone (i+1) ∧ (i < 2418 → ¬1193 ∣ yellowstone (i+1)) :=
  sound init replay_ok i hi

-- The two bounds differ only for r = 2. For the other primes one set works
-- throughout, even at the smaller prefix limit.
private def exits (early : Bool) : ℕ → Finset ℕ
  | 2 => if early then {2326, 2332, 2341, 2361, 2383, 2394, 2413}
         else {2582, 2589, 2595, 2603, 2609, 2632, 2642}
  | 3 => {2011, 2013, 2028, 2039, 2065}
  | 5 => {1956, 1965, 1967, 2005}
  | 7 => {1992, 1994, 1996}
  | 11 => {1992, 2044, 2048}
  | 13 => {1984, 1986}
  | _ => ∅

private def cap (early : Bool) := if early then 2418 else 2646
private def bound (early : Bool) := if early then 2160 else 2400

set_option maxRecDepth 6000 in
private theorem witnesses : ∀ early : Bool, ∀ r : Fin 14, r.val.Prime →
    let s := exits early r.val
    bound early ≤ r.val * (r.val+1)^s.card ∧
      (∀ i ∈ s, i+3 < cap early ∧ r.val ∣ D (i+1) ∧ bound early ≤ D (i+3)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.gcd (D (i+2)) (D (j+2)) ≤ r.val := by
  decide +kernel

end YellowstoneSetMask

open YellowstoneSetMask

theorem OMA.solution : OMA.R_oeis_a251416_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k lo hi hp _ born first r hr cube
  let early : Bool := decide (p ≤ 2160)
  have upper : p ≤ bound early := by simp only [bound, early, decide_eq_true_eq]; split <;> omega
  have cap_le : cap early ≤ 2646 := by unfold cap; split <;> decide
  have late : cap early < k+3 := by
    by_contra! small
    by_cases ep : p ≤ 2160
    · have ce : cap early = 2418 := by simp [cap, early, ep]
      obtain ⟨i,lt,h⟩ := earlier_divisor (by norm_num : Nat.Prime 1193) hp (by omega) first born
      exact (table i (by omega)).2.2 (by omega) h
    · obtain ⟨i,lt,h⟩ := earlier_divisor (by norm_num : Nat.Prime 1367) hp (by omega) first born
      exact (table i (by omega)).2.1 h
  have size : r < 14 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  let s := exits early r
  have ok : bound early ≤ r * (r+1)^s.card ∧
      (∀ i ∈ s, i+3 < cap early ∧ r ∣ D (i+1) ∧ bound early ≤ D (i+3)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.gcd (D (i+2)) (D (j+2)) ≤ r :=
    witnesses early ⟨r,size⟩ hr
  refine ⟨s, upper.trans ok.1, ?_, ?_⟩
  · intro i h
    obtain ⟨b, div, u⟩ := ok.2.1 i h
    refine ⟨by omega, ?_, ?_⟩
    · rw [(table (i+1) (by omega)).1]; exact div
    · rw [(table (i+3) (by omega)).1]; exact upper.trans u
  · intro i h j h' ne
    have b := (ok.2.1 i h).1
    have b' := (ok.2.1 j h').1
    rw [(table (i+2) (by omega)).1, (table (j+2) (by omega)).1]
    exact ok.2.2 i h j h' ne
