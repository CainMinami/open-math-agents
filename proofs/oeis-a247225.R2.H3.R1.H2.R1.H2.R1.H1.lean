import OMAReductions.R_oeis_a247225_R2_H3_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
/-! Compute the greedy prefix with certificates for minimality.
A geometric series in base 2^p marks multiples of p. Uniting these
masks for all prime factors marks exactly the noncoprime candidates.
Thus an entire interval can be checked in one bitwise comparison. -/
open OMA.S_oeis_a247225
namespace GreedyOrbit

private def series (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 2^p * series p k

private lemma formula (p k : ℕ) (hp : 0 < p) :
    (2^(p*k)-1)/(2^p-1) = series p k := by
  have h : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
  apply Nat.div_eq_of_eq_mul_left (by omega)
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [series, Nat.mul_succ, pow_add]
    have h' : 1 ≤ 2^(p*k) := Nat.one_le_pow _ _ (by decide)
    have hm : 1 ≤ 2^(p*k)*2^p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    zify [h.le,h',hm] at ih ⊢
    linear_combination (2:ℤ)^p * ih

private lemma bit (p k i : ℕ) (hp : 0 < p) (hi : i < p*k) :
    (series p k).testBit i = true ↔ p ∣ i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [series]
    have h : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
    by_cases b : i < p
    · have eq := Nat.testBit_mod_two_pow (1+2^p * series p k) p i
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, decide_eq_true b, Bool.true_and] at eq
      rw [← eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero p, fun d => by
        by_contra! e
        exact b.not_ge (Nat.le_of_dvd (by omega) d)⟩
    · rw [Nat.mul_succ] at hi
      have e := Nat.testBit_add (1+2^p * series p k) (i-p) p
      rw [Nat.sub_add_cancel (by omega), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h, zero_add] at e
      rw [e, ih _ (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl _)]

private def mask (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n =>
    if n = 1 then 0 else
    let p := n.minFac
    ((2^(p*(v/p+1))-1)/(2^p-1)) ||| mask v k (n/p)

private lemma mask_spec (v k n i : ℕ) (hi : i < v) (hn : 0 < n) (lt : n < 2^k) :
    (mask v k n).testBit i = true ↔ ¬ Nat.Coprime i n := by
  induction k generalizing n with
  | zero => simp at lt; omega
  | succ k ih =>
    rw [mask]
    split
    · subst n; simp
    · rename_i h
      let p := n.minFac
      have pr : p.Prime := Nat.minFac_prime h
      have d : p ∣ n := Nat.minFac_dvd n
      have b : n/p < 2^k := by
        rw [Nat.div_lt_iff_lt_mul pr.pos]
        rw [pow_succ] at lt
        exact lt.trans_le (Nat.mul_le_mul_left _ pr.two_le)
      have e : Nat.Coprime i n ↔ ¬p ∣ i ∧ Nat.Coprime i (n/p) := by
        rw [← pr.coprime_iff_not_dvd, Nat.coprime_comm (n := p),
          ← Nat.coprime_mul_iff_right, Nat.mul_div_cancel' d]
      rw [Nat.testBit_or, Bool.or_eq_true, formula _ _ pr.pos,
        bit _ _ _ pr.pos (hi.trans (Nat.lt_mul_div_succ _ pr.pos)),
        ih _ (Nat.div_pos (Nat.le_of_dvd hn d) pr.pos) b,e]
      tauto

private def value (i : ℕ) := (0x1370e2923944d63854e1b1320e0b36444c239bcd6312f02e337b44d222a4e5113409210b744cc39048971328d4b222c4c437c48af12e8d4539144b6329ce1112c0e81370c4a4359cda912a8df937dc49e37ace3912493e136d44740b5cd9f129888535cc4c621fcd5d130087334c44be2124de112e0879befc4b421842cf12c8d9d21b44ae373c86712b0da5213c4a8365c8551289363210c4a00b1495d1268dd9380c49836ecd371218d93345448c3584cd11200d5739a447a36c4d3311b82bd33d449c20dcc79125882530ec494207cbbf1240831350c48e20acd7f122885b0acc48836bc8191210ccd1f2c48231647f511f8c1f203447c2eac80711e0d7b34e446835b4d7511892ad34344560aaccbf11d8801349c4721fa4d1911c07ad33bc46c1fed28311a88130a94466377c7ef1180ca120f4464346cd6f1170d2535244500a84cd711787e333f445a1f74ccb11387d733a44581f442951150b711efc44c2bf48911148d07310c44a31f4bb11110c4f2d7c4383364d091068c97313443e32b4cd310c8cdf331442c0a4cca911207b931c44401ecccc111187c50a3444232bc7a710f0c051e6c43a2f8c79510d8b7d1e3c43431ac77110c0c291e2442e6f347a1109028731fc426328d1951080c850a0c4140a04c8f10a8783319c4281dacc53108877d09dc41e2fb47651070b411d344182aec7531058c551d7c410311ccdd1038c1d2ffc3fc3004b6b1020c2b2a34402305ca430fd9a9931243f009acc35103074130344121ddc2691018c3d1cec40a322c7351010c651c8c400306472f0ff8ba71c5c3fa2cd46f90fe0b0f1ca43f22fccc230f790c32f543c00994ba10fa8bf92e1c3e42f6cb530f6025f2fbc3f41c74bbd0fb870509643e8095c70b0fb0bb31bfc3e62f446f30f88c131b6c3e02e946ed0f70b8f1b3c3da65ec6e70f502511d643d62e54b4d0f18b772c2c3d24034b630f3024b2e7c3d01b84bd70f286c92eb43ce1af4b750f206c32d643c41adcb4b0f086b12cbc3be1a64fc70ed871109043bc26bcb450ee8b212c243b42bdcb3b0eb8f9d2f143a208ecb690e70b27289c3a82c74adf0e582392b243ac1aad8310ee069f08cc3b21a94aff0ec06932b843aa1a3422d0e98aeb1a1c3a42c146810e80ab719ec3982ce466f0e78b17198c39a2b4c6270e50a6d1b5438e281caf90e10ab130dc3902b34ad50e28aa52ccc37e29cca3f0de0aaf2714372088c9730e4866929a438c1974a910e18747087437a272c6570e20a55194438228dc64b0e00a1918fc37c2a1c6390dd8adb19143742a8cb810db0a792b1c36628cc9910d80e4d292c35a082ca2d0da862138fc37019d42090db8a51186c36828ac6090d909b918543622b0c5fd0d78a15180c35c293c5e50d60a1b18cc356280499d0d209b325043542a74a0f0d38a5b27c434229149dd0cf15df27ec33007f4a250d485f7370435017ac1f70d305f1274c34a177c9970d105d326fc346183c1f30cf89d7176433a270462d0cd0995279432a244493b0cd9519268431e07ac9830d005c126d432e16eca090c805a3354433817341e70cb097916d433225945a90ca08d116bc326221c9470c609e9277c30c239c98b0c9093d25f4312256c9610c181df24dc32216749290c7058b242c30e161491f0c685c7074c31624645790c508b315cc31021bc5670c2896d165c302218c9bb0bd0817228430023ec8ff0be93e5326c2ee073c1cd0c2056d240430415848ed0bf857f07242f8254c55b0bf08d715542f6226454f0bc8a0d14dc2f0259c5910bb08f31fc42e821147a50b8880b1dfc2d022e49130b708e322dc2d623147ff0af81c122c42ea150c8930b9853d229c2d815241bb0b9097f14c42da24c452b0b8091714642de23244fb0b5089522242ca21ec8750b10847233c2a0592c88d09d81b7212c2d2149529b0af050d06c42ce2f245130b181af14042cc21ac5070b2085713d42c221344ef0b00811147c2ba2e0c7330ac81a523542b820e488f0ab081b22042a620bc7d90a695471ef4294068c82d0ad84e91fe42b413747ab0ac04e31f7c2ae13447fd0aa84d706642a820ec4cb0a787e513142a41ce44bf0a886e3120c29c21f44b90a487a912cc2981fcc4ad0a5913b1ebc28e06447930a207d51d6c2821edc7e709f07c11e04270063473d0a284a7202429012847c70a1848f1ec4280126d0b70a10465061428c125479909f84891dec27a11c417f09e0a5d11f426c05ec47709d076711642721d2446b09b872b1e5c2521c8481d09a87851c942641dbc76309607011ba425e401c75d09301751e44262117d2a309a044705bc25a1c3444d099873f10d42601cc442909709d110ec24e059c42f0958703108c2541bbc41d09407a3114c24a1dd469109187191e1c2401a3c6cb08e866118dc22e1bac5ed08706bf15641fe19f471508d06a9269c2281b44161088815d1b9423c105c6c70920441056c244199c4110908743102c23e1c3c3ff08c06f50fcc2381a9c3ed08d86730ec4232447440508981510fe422c1a543e708a868b0f842241acc3d508806890f3c21e24343c9084814b0edc21a19dc3c3086066d1c6c21619646d708406c11ad420a1a6c67107e062917a4204177460b078056b197c1f2193c8ab07b061d04f41ce04e463108503ab184c20e0ef413708306af0e94208180439f07a866b0e6420614d439308085ef0dd41fa219438d07d01330e1c20017fc38107f05f50dec1f6170c36f07c05e10da41ee200c36307581250d741e816e45b707985a516341da161c563075011b166c1e40d4457d07883db04641de16c434b07705530d141cc137c33f076063b0ccc1d2178c35707405a1152c1c82f9c7690708115043c1ca15a432d07185d70c841c4181433906e857b157c1bc153462506904c316f41b614b456f06c052314ec1aa1504521067810d13b41c00c9c48506f831b10dc1b20c0cd5b06e0309041c1ae151c31506d07070bf41ac04042f706a05050bc41a2143c2d906985390b9419a139454506606dd13e418603ec48706484e7118417a12d43ef0630697134c18003c44c906802d3125c19c0b1c4ab06582eb03bc190160c2cd065053f0b0418e13642b506284b70aec18811cc2af061051d0a8c18214cc2df05f8a03127c16803a449105d048d190c16e11bc0e5058863511e415c038c45b05d82a9186417c0a5c0df05c840d0a741780fac28505b03850a44170114428b05a843309fc166100430f05803e31294150107c4f705585c511ec14a034c3c105782790e0c16409cc43d056826d112c154096c5710560267031c15213c425505384af093c14c11b42610520877119c12c031443905103d90ebc13e0eec3dd04e03c50cc4132273441504980c1115c140090c835050822b02fc1340e7423d0518353083413c10c423704d834908c413a0fdc22504b83e9087c130108424904a83cd100c12013cc3b504380b50e6c11a0e24367045036b0c641080dfc2ff03f00b30d341280864361049021312ec12208040ad047830b081c1180afc1fb044037d07d411c0c7c1ef04582db07a41120e9c1dd043042b074410a0e441b30418365078c1041cb43a303c00a70de41020d0c47503d8311028c0ea027432f04001d70bcc0fe06fc09703e841307140dc02541b903e02e906b40ee0b541a703c832506840f40d3c19b03b0323072c0e60c342b903482e109d40e417e434102d008b0bb40de0adc3bf036028f02240cc0e542ad03180830a640e8062427b038818315d40e0065407f036827105f40d60c1c17103502c905ac0d00a6c1650320211054c0ce08fc15f032823505340c4136c177030807108840c00c5c21702e82fb076c0ae162425d02a006d0a240be051c49902d815901ac0bc0b2c14102e02b104ec0b2098c13502a821504bc0b0078411d02b027d03fc0a60b441290280067063c0a4080c2270288253093409c09bc20f02282c307b4096019418702401f906d407e079416902102a7050c0780184121026812306a409e04441bd02601170f4c08c03e40590250245042c082014c105024819f03cc08e071c0ed0220179039c08608bc0d502001d9038407c070c16d01c821b062c06c07fc04f016804908a406e036c1f101e80c3011c070033c16301d80bd04c4074032418101a80ab075406402dc04301a029f053c05400f412701981ab04240600674145010803b04ac06202c40f701780a5037405c027c0a90160099064c056024c155014008d04fc0460204247014808700d404c044c17301380d1052404802ec15700f0205047c01e00bc10300d80eb04b4030033402b00a8029035c04a01ec073011007502e403801741970100069009403e03d406f00e80d9018c032007c05700d009b014402e024403300b001d012c026032c07d00900a1017c01803f40af004801701340280114085008802d004c02001040390070055009c00e00440210068077003c016016c01b005000d00fc00a023c0310030079008c006002c0070040037005400800640090010005000c002 >>> (14*i)) % 16384

-- Bit i marks odd composites i below the largest even witness.
private def composites := 0xa8a0a288aa8a8a28aa2a2a82aaaa8a28a8a28822aaa8a0aa0aa282a8288aa8a2a28a22aa8a288a8aa2a22aaaa208aaa208aaa2a820aa0aa8aa2aa88a88a2a228a2a2a8a8aa2a288aa828a20aa2aa08a2828a2a8a0a28aa28aaaa0aa8a22a22a2aa208a8a2282a82a8a88a8a228a2a2882a8a2aa8822aa8aa08a0a28a2a828822aa2aa082a828a228a0aa0a22aa88208a8a22822828a208a0a208200

private def covered (v a b : ℕ) := (a &&& b) % 2^v = a % 2^v
private instance (v a b : ℕ) : Decidable (covered v a b) := by
  unfold covered
  infer_instance

private lemma transfer {v a b i : ℕ} (h : covered v a b) (hi : i < v)
    (ha : a.testBit i = true) : b.testBit i = true := by
  have t := congrArg (fun x : ℕ => x.testBit i) h
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_and,ha] using t

private def insertBit (s v : ℕ) := s ||| (1 <<< v)
private def seen : ℕ → ℕ
  | 0 => 46
  | k+1 => insertBit (seen k) (value (k+3))

private def check (k s : ℕ) :=
  let a := value k
  let b := value (k+1)
  let c := value (k+2)
  let v := value (k+3)
  0 < a ∧ a < 2^14 ∧ 0 < b ∧ b < 2^14 ∧ 0 < c ∧ c < 2^14 ∧
  0 < v ∧ s.testBit v = false ∧ 1 < v.gcd a ∧ v.gcd (c*b) = 1 ∧
  covered v (mask v 14 a) (s ||| mask v 14 c ||| mask v 14 b) ∧
  (927 ≤ k → k % 3 = 0 → v % 2 = 0 ∧ v ≤ 1244 ∧ covered v composites s)

private instance (k s : ℕ) : Decidable (check k s) := by
  unfold check
  dsimp only
  infer_instance

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, k, s => decide (check k s) && scan t (k+1) (insertBit s (value (k+3)))

private def Part (start count : ℕ) :=
  ∀ k, start ≤ k → k < start+count → check k (seen k)

private lemma verify (s t : ℕ) (h : scan t s (seen s) = true) : Part s t := by
  induction t generalizing s with
  | zero => intro k lo hi; omega
  | succ t ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k lo hi
    rcases lo.eq_or_lt with rfl | lt
    · exact h.1
    · exact ih (s+1) h.2 k lt (by omega)

private lemma join {s : ℕ} (a b : ℕ) (l : Part s a) (r : Part (s+a) b) :
    Part s (a+b) := by
  intro i hi hk
  by_cases h : i < s+a
  · exact l i hi h
  · exact r i (by omega) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b0 : Part 0 92 := verify 0 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b1 : Part 92 92 := verify 92 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b2 : Part 184 92 := verify 184 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b3 : Part 276 92 := verify 276 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b4 : Part 368 92 := verify 368 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b5 : Part 460 92 := verify 460 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b6 : Part 552 92 := verify 552 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b7 : Part 644 92 := verify 644 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b8 : Part 736 92 := verify 736 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b9 : Part 828 92 := verify 828 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b10 : Part 920 92 := verify 920 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b11 : Part 1012 92 := verify 1012 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b12 : Part 1104 92 := verify 1104 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b13 : Part 1196 92 := verify 1196 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b14 : Part 1288 92 := verify 1288 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b15 : Part 1380 92 := verify 1380 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b16 : Part 1472 92 := verify 1472 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b17 : Part 1564 92 := verify 1564 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b18 : Part 1656 92 := verify 1656 92 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private lemma b19 : Part 1748 101 := verify 1748 101 (by decide +kernel)

private lemma full : Part 0 1849 :=
  (join 920 929 (join 460 460 (join 184 276 (join 92 92 b0
    b1)
    (join 92 184 b2
    (join 92 92 b3
    b4)))
    (join 184 276 (join 92 92 b5
    b6)
    (join 92 184 b7
    (join 92 92 b8
    b9))))
    (join 460 469 (join 184 276 (join 92 92 b10
    b11)
    (join 92 184 b12
    (join 92 92 b13
    b14)))
    (join 184 285 (join 92 92 b15
    b16)
    (join 92 193 b17
    (join 92 101 b18
    b19)))))

private def mark (i : ℕ) := i%2 = 1 → 1 < i → composites.testBit i = true ∨ (i ≤ 36 ∧ i.Prime) ∨ Nat.gcd i (Nat.factorial 36) = 1
private instance (i : ℕ) : Decidable (mark i) := by unfold mark; infer_instance

private def allMarks : ℕ → Bool
  | 0 => true
  | i+1 => decide (mark i) && allMarks i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma marked (i : ℕ) (hi : i < 1244) : mark i := by
  suffices ∀ n : ℕ, allMarks n = true → ∀ j < n, mark j from
    this 1244 (by decide +kernel) i hi
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allMarks, Bool.and_eq_true, decide_eq_true_eq]
    intro h j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact h.1
    · exact ih h.2 j lt

private def Match (k : ℕ) :=
  (terms k).getD 2 0 = value k ∧ (terms k).getD 1 0 = value (k+1) ∧
  (terms k).getD 0 0 = value (k+2) ∧
  ∀ i, (seen k).testBit i = true ↔ i ∈ terms k

private lemma agrees (k : ℕ) (hk : k ≤ 1849) : Match k := by
  induction k with
  | zero =>
    refine ⟨rfl,rfl,rfl,fun i => ?_⟩
    change (46 : ℕ).testBit i = true ↔ i ∈ [5,3,2,1]
    rw [show (46 : ℕ) = 2^5 ||| 2^3 ||| 2^2 ||| 2^1 by decide]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil]
    grind
  | succ k ih =>
    obtain ⟨ha,hb,hc,track⟩ := ih (by omega)
    obtain ⟨pa,la,pb,lb,pc,lc,pv,fresh,anchor,blockers,cover,_⟩ :=
      full k (Nat.zero_le _) hk
    have eq : next (terms k) = value (k+3) := by
      unfold next
      rw [ha,hb,hc]
      apply IsLeast.csInf_eq
      refine ⟨⟨pv,fun h => Bool.false_ne_true (fresh.symm.trans ((track _).mpr h)),
        anchor,blockers⟩, ?_⟩
      rintro m ⟨pos,unused,gcd,coprime⟩
      by_contra! less
      have bitA := (mask_spec _ 14 _ m less pa la).mpr (by
        rw [Nat.coprime_iff_gcd_eq_one]; omega)
      have bitB := transfer cover less bitA
      simp only [Nat.testBit_or, Bool.or_eq_true, track m,
        mask_spec _ 14 _ m less pc lc, mask_spec _ 14 _ m less pb lb] at bitB
      have pair := Nat.coprime_mul_iff_right.mp
        (show Nat.Coprime m (value (k+2) * value (k+1)) from coprime)
      tauto
    unfold Match
    rw [terms, eq]
    refine ⟨hb,hc,rfl,fun i => ?_⟩
    rw [seen, insertBit, Nat.shiftLeft_eq, one_mul]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, track i, List.mem_cons]
    grind

end GreedyOrbit

open GreedyOrbit

theorem OMA.solution : OMA.R_oeis_a247225_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro r lo hi l _ o odd gt composite missing
  let k := 3*r
  obtain ⟨_,hb,hc,track⟩ := agrees k (by unfold k; omega)
  obtain ⟨_,_,_,_,_,_,pos,fresh,_,cop,_,test⟩ :=
    full k (Nat.zero_le _) (by unfold k; omega)
  obtain ⟨even,limit,cover⟩ := test (by unfold k; omega) (by unfold k; omega)
  obtain ⟨t,ht⟩ := odd
  refine ⟨value (k+3),pos,even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero even),?_,
    fun h => Bool.false_ne_true (fresh.symm.trans ((track _).mpr h)), ?_⟩
  · by_contra! bad
    have less : o < value (k+3) := by omega
    have markedBit : composites.testBit o = true := by
      rcases marked o (by omega) (by omega) gt with bit | small | gcd
      · exact bit
      · exact (composite small.2).elim
      · have le := Nat.minFac_sq_le_self (by omega : 0 < o) composite
        have b : o.minFac ≤ 36 := by
          by_contra! h
          have := Nat.pow_le_pow_left h.le 2
          omega
        have pr := Nat.minFac_prime (by omega : o ≠ 1)
        have d := Nat.dvd_gcd (Nat.minFac_dvd o) (pr.dvd_factorial.mpr b)
        rw [gcd] at d
        exact (pr.ne_one (Nat.dvd_one.mp d)).elim
    exact missing ((track _).mp (transfer cover less markedBit))
  · change Nat.Coprime _ ((terms k).getD 0 0 * (terms k).getD 1 0)
    rw [hc,hb]
    exact cop

