import OMAReductions.R_oeis_a283225_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a283225.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

The kernel checks a packed table of the first 1202 primes: the gaps in the window are too small for the hypothesis.
-/

namespace P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1

/-- `f` holds on `lo, ..., lo + c - 1`; recursion on `c` keeps the arguments small for the kernel. -/
def up (f : ℕ → Bool) (lo c : ℕ) : Bool := Nat.rec true (fun i r => f (lo + i) && r) c

lemma up_sound {f : ℕ → Bool} {lo c : ℕ} (h : up f lo c = true) :
    ∀ n ∈ List.range' lo c, f n = true := by
  induction c with
  | zero => intro n hn; simp at hn
  | succ c ih =>
    intro n hn
    have h' : (f (lo + c) && up f lo c) = true := h
    rw [Bool.and_eq_true] at h'
    have hn' := List.mem_range'_1.1 hn
    rcases Nat.lt_or_ge n (lo + c) with h1 | h1
    · exact ih h'.2 n (List.mem_range'_1.2 ⟨hn'.1, h1⟩)
    · have : n = lo + c := by omega
      rw [this]; exact h'.1

/-- `99!` -/
def F0 : ℕ := 0x459b1a633c60ebe15888169ceadb3d92262c8ca2d30c976089773e059f023b0acf97bbc020beebd9077cad5a1178253ae8bdd5048a800000000000000000000000

set_option maxRecDepth 50000 in
lemma F0_eq : F0 = (99).factorial := by decide +kernel

/-- Primality below `10000`. -/
def isp (n : ℕ) : Bool := cond (Nat.ble n 99) (Nat.ble 2 n && Nat.beq n.minFac n) (Nat.beq (Nat.gcd F0 n) 1)

lemma isp_iff {n : ℕ} (hn : n < 10000) : isp n = true ↔ n.Prime := by
  rw [isp]
  rcases hb : Nat.ble n 99 with _ | _
  · rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at hb
    rw [cond_false, Nat.beq_eq, F0_eq]
    constructor
    · intro h
      by_contra hnp
      have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have h5 : n.minFac ≤ 99 := by
        by_contra h6
        have : 100 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        norm_num at this; omega
      have h7 := Nat.dvd_gcd (Nat.dvd_factorial (Nat.minFac_pos n) h5) (Nat.minFac_dvd n)
      rw [h] at h7
      have h9 := Nat.minFac_eq_one_iff.1 (Nat.dvd_one.1 h7)
      omega
    · intro h
      exact ((Nat.Prime.coprime_iff_not_dvd h).2 (fun hd => hb (h.dvd_factorial.1 hd))).symm
  · rw [cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.prime_def_minFac]

/-- The first 1202 primes, 16 bits each. -/
def Q : ℕ := 0x260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002

def pr (j : ℕ) : ℕ := Nat.land (Nat.shiftRight Q (16 * j)) 65535

def gap (a g : ℕ) : Bool := Nat.blt 0 g && Nat.blt (a + g) 10000 && isp (a + g) &&
  up (fun i => !(isp (a + 1 + i))) 0 (g - 1)

lemma count_skip (a : ℕ) : ∀ d : ℕ, (∀ r, a ≤ r → r < a + d → ¬ r.Prime) →
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun r h1 h2 => h r h1 (by omega)),
      if_neg (h (a + d) (by omega) (by omega)), Nat.add_zero]

lemma gap_sound {a b : ℕ} (h : gap a (b - a) = true) (ha : a.Prime) :
    b.Prime ∧ Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  simp only [gap, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : a + (b - a) = b := by omega
  rw [e] at h2 h3
  refine ⟨(isp_iff h2).1 h3, ?_⟩
  have := count_skip (a + 1) (b - (a + 1)) (fun r r1 r2 hr => by
    have h5 := up_sound h4 (r - (a + 1)) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    rw [show a + 1 + (r - (a + 1)) = r by omega, (isp_iff (by omega)).2 hr] at h5
    exact absurd h5 (by decide))
  rw [show a + 1 + (b - (a + 1)) = b by omega, Nat.count_succ, if_pos ha] at this
  exact this

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma gaps0 : up (fun j => gap (pr j) (pr (j + 1) - pr j)) 0 400 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma gaps1 : up (fun j => gap (pr j) (pr (j + 1) - pr j)) 400 400 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma gaps2 : up (fun j => gap (pr j) (pr (j + 1) - pr j)) 800 400 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma gaps3 : up (fun j => gap (pr j) (pr (j + 1) - pr j)) 1200 1 = true := by decide +kernel

lemma gaps (j : ℕ) (hj : j < 1201) : gap (pr j) (pr (j + 1) - pr j) = true := by
  by_cases h0 : j < 400
  · exact up_sound gaps0 j (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h1 : j < 800
  · exact up_sound gaps1 j (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h2 : j < 1200
  · exact up_sound gaps2 j (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  exact up_sound gaps3 j (List.mem_range'_1.2 ⟨by omega, by omega⟩)

lemma pr_zero : pr 0 = 2 := by decide +kernel

lemma pr_count : ∀ j : ℕ, j < 1202 → (pr j).Prime ∧ Nat.count Nat.Prime (pr j) = j := by
  intro j
  induction j with
  | zero => intro _; rw [pr_zero]; exact ⟨Nat.prime_two, by decide⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := gap_sound (gaps j (by omega)) h1
    exact ⟨h3, by rw [h4, h2]⟩

lemma nth_eq (j : ℕ) (hj : j < 1202) : Nat.nth Nat.Prime j = pr j := by
  obtain ⟨h1, h2⟩ := pr_count j hj
  have := Nat.nth_count h1
  rwa [h2] at this

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma all : up (fun j => Nat.ble (pr (j + 2)) (pr j + 50) && Nat.blt 2500 (pr j)) 600 600 = true := by decide +kernel

end P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a283225_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 h3 _
  exfalso
  have e1 : OMA.S_oeis_a283225.pr k = P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1.pr (k - 1) := P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1.nth_eq (k - 1) (by omega)
  have e2 : OMA.S_oeis_a283225.pr (k + 2) = P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1.pr (k - 1 + 2) := by
    have := P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1.nth_eq (k - 1 + 2) (by omega)
    rw [← this]; unfold OMA.S_oeis_a283225.pr; congr 1; omega
  have h := P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1.up_sound P_oeis_a283225_R1_H2_R1_H2_R1_H2_R1_H1.all (k - 1) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, ← e1, ← e2] at h
  have h4 : (OMA.S_oeis_a283225.pr (k + 2) - OMA.S_oeis_a283225.pr k) ^ 2 ≤ 50 ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  norm_num at h4
  omega
