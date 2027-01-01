import OMAReductions.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a266121.R1.H2.R1.H2.R1.H2.R1.H1
-- by @jdehorty: https://github.com/lefttosolve2/open-math-agents/pull/407583

/-!
# A266121, 633 ≤ m ≤ 1264

Among the first 1996 terms every number from 1 through 1265 occurs:
term 1996 is the first occurrence of 1069, which is the last value of
1..1265 to appear. So every m with 632 < m ≤ 1264 has a witness n ≤ 1996
with a n = m + 1.

Adapted from the proof of
oeis-a266121.R1.H2.R1.H2.R1.H2.R1.H1 (the preceding interval, 317 ≤ m ≤ 632);
the packing lemmas and the greedy minimality argument are that proof's, with
the tape lengthened to 1994 steps (a(2)..a(1995)) and the final check made
for the 1266 blocks 0..1265. Credit for that proof: sturdy4days and the
earlier receipt 141579 (proofs/oeis-a266121.R1.H2.R1.H2.R1.H1.lean).
The statement is by Sudharsan Rajendiran (OEIS A266121).

Here the tested word has exactly y blocks for a proposed next term y.
Two geometric identities generate the constants for each changing length.
A local product bound suffices to prevent carries. The last check records
that every value up to 1265 is present.
-/

namespace GreedyWindow
open OMA.S_oeis_a266121
open OMA.R_oeis_a266121_R1

private def base : ℕ := 2^24

private def ones (n : ℕ) := (2^(24*n) - 1) / (base-1)
private def ramp (n : ℕ) := (n * 2^(24*n) - base * ones n) / (base-1)
private def marks (n : ℕ) : ℕ := ones n * 2^23
private def conflicts (x n : ℕ) : ℕ :=
  let v := ones n + ramp n * x
  (v &&& (2*v)) + ones n * (2^23 - 1)

private def valid (s x y : ℕ) : Bool :=
  let z := 1 + y*x
  (Nat.ble 1 y && Nat.ble z (2^23-1) && !s.testBit (24*y+23) && Nat.beq (z &&& (2*z)) 0) &&
    Nat.beq ((s ||| conflicts x y) &&& marks y) (marks y)

private def verify : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, x, y =>
    let finalWord := s ||| 2^(24*y+23)
    valid s x y && Nat.beq (finalWord &&& marks 1266) (marks 1266)
  | k+1, s, x, w =>
    let y := w % 4096
    valid s x y && verify k (s ||| 2^(24*y+23)) y (w/4096)

private def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + f n * 2^(24*n)

private theorem words (n : ℕ) :
    pack (fun _ => 1) n * (base - 1) + 1 = 2^(24*n) ∧
    pack id n * (base - 1) + base * pack (fun _ => 1) n = n * 2^(24*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨h, g⟩ := ih
    rw [pack, pack, Nat.mul_succ 24, pow_add, show 2^24 = base by rfl, id_eq]
    constructor
    · rw [Nat.add_mul, Nat.add_right_comm _ _ 1, h, one_mul]
      unfold base
      norm_num
      ring
    · rw [Nat.add_mul, Nat.mul_add base, Nat.add_add_add_comm, g, one_mul]
      unfold base
      norm_num
      ring

private theorem ones_eq (n : ℕ) : ones n = pack (fun _ => 1) n := by
  rw [ones, ← (words n).1, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < base-1)]

private theorem ramp_eq (n : ℕ) : ramp n = pack id n := by
  rw [ramp, ones_eq, ← (words n).2, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < base-1)]

private theorem pack_mul (f : ℕ → ℕ) (c n : ℕ) :
    pack f n * c = pack (fun i => f i * c) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, Nat.add_mul, ih]
    ac_rfl

private theorem pack_add (f g : ℕ → ℕ) (n : ℕ) :
    pack f n + pack g n = pack (fun i => f i + g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, Nat.add_mul, ← ih]
    ac_rfl

private theorem pack_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^24) :
    pack f n < 2^(24*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    rw [pack]
    calc
      _ < 2^(24*n) + f n * 2^(24*n) := Nat.add_lt_add_right hn _
      _ = (f n + 1) * 2^(24*n) := by rw [Nat.succ_mul (f n), Nat.add_comm]
      _ ≤ 2^24 * 2^(24*n) := Nat.mul_le_mul_right _ (h n (by omega))
      _ = _ := by rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem block {b p : ℕ} (hb : b < 2^p) (a i : ℕ) :
    (b + a * 2^p).testBit i =
      if i < p then b.testBit i else a.testBit (i-p) := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]

private theorem pack_top {f : ℕ → ℕ} {n j : ℕ} (h : ∀ i < n, f i < 2^24) (hj : j < n) :
    (pack f n).testBit (24*j+23) = (f j).testBit 23 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i < n, f i < 2^24 := fun i hi => h i (by omega)
    rw [pack, block (pack_lt h')]
    split
    · exact ih h' (by omega)
    · rw [show j = n by omega, Nat.add_sub_cancel_left]

private theorem pack_and {f g : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i < n, f i < 2^24) (hg : ∀ i < n, g i < 2^24) :
    (pack f n &&& pack g n) = pack (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ : ∀ i < n, f i < 2^24 := fun i hi => hf i (by omega)
    have h₂ : ∀ i < n, g i < 2^24 := fun i hi => hg i (by omega)
    have h₃ : ∀ i < n, f i &&& g i < 2^24 := fun i hi => Nat.and_lt_two_pow _ (h₂ i hi)
    rw [pack, pack, pack]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, block (pack_lt h₁), block (pack_lt h₂), block (pack_lt h₃)]
    split
    · rw [← ih h₁ h₂, Nat.testBit_and]
    · rw [Nat.testBit_and]

private theorem mark_top {j n : ℕ} (hj : j < n) :
    (marks n).testBit (24*j+23) = true := by
  rw [marks, ones_eq, pack_mul, pack_top (by intro i _; decide) hj]
  rfl

private theorem clear {x j n : ℕ} (h : 1 + n*x ≤ 2^23-1) (hj : j < n)
    (hf : Fibbinary (1 + j*x)) : (conflicts x n).testBit (24*j+23) = false := by
  let f := fun i => 1 + i*x
  have low : ∀ i < n, f i < 2^23 := by
    intro i hi
    have := Nat.mul_le_mul_right x hi.le
    unfold f
    omega
  have h₁ : ∀ i < n, f i < 2^24 := fun i hi => by have := low i hi; omega
  have h₂ : ∀ i < n, f i * 2 < 2^24 := fun i hi => by have := low i hi; omega
  have h₃ : ∀ i < n, (f i &&& (f i * 2)) + 1 * (2^23-1) < 2^24 := by
    intro i hi
    have : (f i &&& (f i * 2)) < 2^23 := lt_of_le_of_lt Nat.and_le_left (low i hi)
    omega
  have e : ones n + ramp n * x = pack f n := by
    rw [ones_eq, ramp_eq, pack_mul, pack_add]
    rfl
  unfold conflicts
  dsimp only
  rw [e, Nat.mul_comm 2, pack_mul, pack_and h₁ h₂, ones_eq, pack_mul, pack_add, pack_top h₃ hj]
  rw [Nat.mul_comm _ 2, show (f j &&& (2 * f j)) = 0 from hf]
  rfl

private def Aligned (k s x : ℕ) : Prop :=
  (terms k).headD 0 = x ∧
  ∀ i, 0 < i → (s.testBit (24*i+23) = true ↔ i ∈ terms k)

private theorem advance {s k x y : ℕ} (ha : Aligned k s x)
    (h : valid s x y = true) : Aligned (k+1) (s ||| 2^(24*y+23)) y := by
  obtain ⟨hx, used⟩ := ha
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hy', bound⟩, free⟩, fib⟩, lower⟩ := h
  have eligible : 0 < y ∧ y ∉ terms k ∧ Fibbinary (1 + y * (terms k).headD 0) := by
    rw [hx]
    refine ⟨hy', ?_, fib⟩
    intro hm
    have := (used y hy').mpr hm
    rw [free] at this
    contradiction
  have eq : OMA.S_oeis_a266121.next (terms k) = y := by
    unfold OMA.S_oeis_a266121.next
    refine le_antisymm (Nat.sInf_le eligible) (le_csInf ⟨y,eligible⟩ ?_)
    rintro j ⟨hj, hu, hf⟩
    by_contra! hlt
    rw [hx] at hf
    apply hu
    apply (used j hj).mp
    have hit := congrArg (fun t : ℕ => t.testBit (24*j+23)) lower
    simpa only [Nat.testBit_and, Nat.testBit_or, mark_top hlt,
      clear bound hlt hf, Bool.or_false, Bool.and_true] using hit
  unfold Aligned
  rw [terms, eq]
  refine ⟨rfl, ?_⟩
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    used i hi, List.mem_cons, or_comm, show 24*y+23 = 24*i+23 ↔ i = y by omega]

private theorem initial : Aligned 0 (2^23 ||| 2^47) 1 := by
  refine ⟨rfl, ?_⟩
  intro i hi
  change ((2:ℕ)^23 ||| 2^47).testBit (24*i+23) = true ↔ i ∈ [1]
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, List.mem_singleton]
  omega

private theorem window {r k s x ylast : ℕ} (ha : Aligned k s x)
    (h : verify r s x ylast = true) :
    ∀ j, 1 ≤ j → j ≤ 1265 → j ∈ terms (k+r+1) := by
  induction r generalizing s k x ylast with
  | zero =>
    simp only [verify, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨last, all⟩ := h
    have done := advance ha last
    rw [Nat.add_zero]
    intro j hj hb
    have hit := congrArg (fun t : ℕ => t.testBit (24*j+23)) all
    apply (done.2 j hj).mp
    simpa only [Nat.testBit_and, mark_top (show j < 1266 by omega), Bool.and_true] using hit
  | succ r ih =>
    rw [verify, Bool.and_eq_true] at h
    rw [show k + (r+1) = k+1+r by omega]
    exact ih (advance ha h.1) h.2

private theorem seen {m k : ℕ} :
    m ∈ terms k ↔ ∃ n, 1 ≤ n ∧ n ≤ k+1 ∧ a n = m := by
  constructor
  · intro hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
    have hk : i < k+1 := by simpa only [List.length_reverse, terms_length] using hi
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [a_eq (N := k+1) (by omega) (by omega), terms, List.reverse_cons,
      Nat.add_sub_cancel, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    exact he
  · rintro ⟨n, hn, hn', rfl⟩
    have hi : n-1 < (terms k).reverse.length := by
      rw [List.length_reverse, terms_length]
      omega
    rw [a_eq hn hn', terms, List.reverse_cons, List.getD_append _ _ _ _ hi,
      List.getD_eq_getElem _ _ hi]
    exact List.mem_reverse.mp (List.getElem_mem hi)

private def tape : ℕ := 0x42d7ab85d7a886d79b8f37618b17848847ca8427c28407c48617a488278a88079190f72d90371b90c7868867968b67d68308577b18647c984980780987b78c9277079707069b0726a1c66e68e9dc67eaac7ff80180380581d7e85558008557f4a3a65253a72490272298a6ba9e867a54a7a08ba7924c2742a02682b245fa7209127125f25626b251a7f291a71a4ca7888957779477258fb7458d07548bd7535c17638c07588bc7768de73890771799c6ef5d17448f57279af69d4ef8877a790571d90075a8da74a50275259a72a48a8d47409646d19c46915817a98817898ab76c8b375c8b877e8d873f50174f8cd74d8ed7354859547c18417d393870f9ac69e60e6a64e68707a690e72e8fc72f4a17235a566da0066a50a69a58a77489977b89877389c78e9ae6ae9986c79a16c49d96f993771591470d49f7608d37419616e16215e16e7a7861f6f897b6e39606f69586de4f677c8d77478cc74e8e6736906718a2768768964b5c35ab73c96b70392b6fc93f6ed9436eb99d6af64f6bd63d53b7c0a5c64e5666665ce71c9936b1651688a2065957161169f4df6ff5dd7054a771991b70b93b6fd4957344cd6e49a06ad9a36c39cd68b4e941b8e57339856bb98c6ee5c66566b65fc55f60f60956462d5ef6c954f6d895f6dd4bd74897a6d26325da6f253266264a54270a4ba6e89756c59776df61d5486105a95db58d6836315d771191171f5f95b77708a676e58e74c8dc73e46e9806dc5536db9ad6ab60c5636ec6166be51e7169be69664656e5fe55e5f85786475456136cc6335e55756b74c76f049e70e95e6d65e661c56760556d5f556560d57b64d51565066166f4ff6ac4cf6b065b5ad5af5a768f50d6c855a6d463a5246485416935317105aa5e25725e86355286b55256a04da6b456a62853462a60260a5a25b25a46795476415875cc63668658660656c66053363852767854e63c52f69c5a36815136555376305466764fe6e050666c5166bc50f67063767151165351c65e5d66e69766c65ee57c5dc57761961755965f67c51768c66b50366351867b50942f50767750c65853e61e53c62b60356b61b5f35616235eb5d85ac5bb6495cf5915f156f5e764551b6b94c86e94a472159f5b859c5bc5965ec5be59e5b65a65b05d35985c75c559362554d60b54c62653662c53064c54b64352363b53962453d65d5b35a15b15d95795f45925c25ca5885d55835ed5686655046e55fd58f5c958b5e35705f057f5df63952b6695086e24b27c84223e45496275356944f14514335056685d25ba71449a9406fa4aa44a4d06aa4e23ca5a05ea57461554361855b6005575ff55d6f349b3b94714943fd5546205446145516085845d465a5146545106725226445826045523026a84fa43a46a3a25c85895cb58c5f65606b34d13df5805de5765e057e63e52e62e53862f52d63f5216a34ec41f51d67550b68d4e56974f56854f36b84d76a54fd6a45296345955bd5945c45905d05855cd59b5b95995bf59d5b55f75696a94d94274e16904f96804f24124f434a54068a4ea6845126924e434964052067d4fb4254233e346543d41347d4154344d23524e84594e736557d5e457a3aa4827284844b56d04b46ea4a23ea4283da4323e247239a5b45a83c24423d24523f44554374bf6c04c36c14e36954dd37f30170948f3c95975c05ae7669563fe5583bf49d3f545d3ab4893f95193fb48b78044f4a936f4ac47f73149947939b4733a146941940b4353d047a3944a83e546741743979943f4dc4633e14213e94af44d3cb4433c34413d34e041e4de3ce4c63764fc43e4165263e641c3e74453c74c535b4cb3dd4ab37d4a03954c436a50033a32433232255031134f32f34d4ed3434eb70c4963be4d83834b83f349370049745f3f744c3f65561fe4ae3fc4573b14613a84883c14483bd4533d54b73d943146f39d4803b245a3d44443c846242a41a40a40840241041140f4f833c51f65c50e42e4ce3c64464d635e30e6984db3534d53934913814c13614d436226a4403c54543d14773994743b54ad3a346b4c944940740947b3a546d3bb5732fd37530b30d3634bb73047647e4bc3d64303db4293e841d4243ed41440d4034054042823a44683a94643b44753974873899573ff4014813914a33eb41848638e49840e40640c4363e053f3193674cc35732533b32328d3ef43c3cf21f3d74703de42c4d336c4b338548d38d48338c48c3862464b037c52c3263382d739c4783a72814203f12513904923824903fa52a31a2f23922fa3722b235a3123423283413443152c52fb2bd3b345c3ae22e3f043b3cd44b3bc48e4663b64a644e3b849c3874b936b26d3503052a73cc4383ee4be39647c3b74603ac45e3f842b3d84563ec4263dc4473c045b3ad24346c3a62364c036e26e34c4ee34e32e55c2fe2de3b04583af4b137930936427237a2523844a53732a133f3212a330c34b4f033e3163062dc3072cf3512c135f2614503ba22a40024a3882d53473372e72f536d26b36028b3292ef2ed2c330335527d3482d22f42e82dd32b33d27f3704f73392a936925b22d2252232753c42aa3042c22ea2ca2e22c82e42f12b92f72bf31f29d38b26937425d3a023526335c2b33332db2d32d82d639e4b63662a633627e35828c32c2863462c62ee2be2f83772e92c72e52c43592b12f92b73002b633028e1ae2b82f331b2993342ad2ff2af2fc2bc31c2931f329b3132a53082a41fd2943352843712591bb2f037e25e38029e31e19e2ce2e62f62cc2e01be29631829c3172973272b531429a3202901fa2a831d29f30f2cd2df2e12c92eb32d28f19129138f24123f39f23720c20620e27837824f22f1fc2b01de2c02ec2cb2e32d12d92d02da2d438a25a3682652172671b828333128832a28a3402791bf1813542711b127334527435d2641e922b21b1f825c2271dc24e39823b1cc29818e1a627021e26c1df23925f10f27c1b625837b24d1cb29518d2a03102a230a2ba1922923f221a20a23a2141ed2681b92b41da2321f22241e823d1d32551f721c1ef23c23e1d822c1f62560fe2ae1863562661ac2bb17d17317b1cd24b1fb2891f92311d723820f21121327b1a52871971a72771d52531bd2501f421520d20320520428519d13f21d20b2191f121021227a1d22342451c724c2072092471e52331db2291eb2181ee2261ec2162761d62301e726f1e12211e313b1bc2ab1832ac1ff2012082022221ea2201e22421ca2541ba12a2281dd15d1851871af1611d42441c41252001411cf2491c12481c214a19a2801d111f1d92401c817a17419919b1531b32601b71371a915b1f011e1ce16e17e1b018f14f1891a11631751651a01691e42621b213a1a81621a21441b51771791c916b16c1961461c614e18c14b1931511881550fd1481d011d12f0fc1171f512b0fb15918b14c1981471c51271c01260e617616017815e0f615817f15719c1660ce17016716f17116417216816d19415a18a18218416a0c21521a41420d219014d1a31430cb1951451ad1341190f91310d91391ab1330e51231c312d1b41320da14010d10310511b1e01361160ec13e0dc0c61800b60f015f17c15c1e610e10610c0f71350f311313d0d31381071091200ed1280fa1500ca1aa09a10a11a0f21220ea0a21041110f11210e30b50e80ba0b20d01540c10df0991100f51141152570ff1011290eb11810b0f812e07e1560de12c0db1300d809e0d613c19f0a10e908f0e711c0ef0b10d10510d71490c90cf09f0dd09508d0830851081021120f408908709c0ee08e08608c0770b70b90b40cd0a50c70550c40aa07a0a80c50a70cc0ae0be0b80b30bd0bb0bc0af0bf0ad06b0a30650d50c30ab07b04d0e41240e10940e204a10008a0880820a00d409d08b0780b005e0e009307309107105307d0a40c80a906106f0ac07f08108404208009207404907904404504309b06d0630c006e09806c04f0700a606605606002e05c06706905905f05707c09603e05807604604e03c04704c03602603809703f04109003a04807205a06a06202a06803205206402903905b05d07504b03b02302504002205003503302b03d05403103701503402d02f01d02401202002101f02c01e01603001701901b01301c02700f01102801a00a01001400d00b01800e00600c007009008002004005003

private theorem replay : verify 1994 (2^23 ||| 2^47) 1 tape = true := by decide +kernel

theorem covered {m : ℕ} (lo : 1 ≤ m) (hi : m ≤ 1265) :
    ∃ n, 1 ≤ n ∧ n ≤ 1996 ∧ a n = m :=
  seen.mp (window initial replay m lo hi)

end GreedyWindow

theorem OMA.solution : OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m _ hm _
  obtain ⟨n, hn, _, he⟩ := GreedyWindow.covered (m := m+1) (by omega) (by omega)
  exact ⟨n, hn, he⟩
