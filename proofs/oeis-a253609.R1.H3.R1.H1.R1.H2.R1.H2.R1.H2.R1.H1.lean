import OMAReductions.R_oeis_a253609_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex for the packed replay and extension through 2400.
-- Credit: @charlesbreeze
-- Credit: @max-otc (formalization of the Yellowstone sequence and statement)
-- Credit: @walterreade (parent reduction)
-- Source: https://oeis.org/A253609
-- Source: https://oeis.org/A098550
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d617d2c153689cfc365721315b2988198a4cfbb3/statements/oeis-a253609.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae323ee1fdedfa778fa59ac69e7334a1f3bebb4e/reductions/oeis-a253609.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://lefttosolve.com/r/169140#reductions/oeis-a253609.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f49e93eadbdb5985ff152ea29a27e680c7671f5/proofs/oeis-a253609.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean

/-!
The first 5148 terms contain every integer in [1,2400]. Include two
lookahead terms so that each first occurrence can be checked with its exit.
The bit-mask minimality test and first-occurrence argument are adapted
from charlesbreeze's proof for 601 through 1200.

To keep the kernel checks separate, the new prefix is stored as six
packed blocks. Each boundary passes the preceding pair and the exact
membership mask. The joining lemma gives one verified replay from 1,2,3.
-/

open OMA.S_oeis_a253609

-- A geometric progression whose set bits are 0, p, ..., (n-1)p.
private def periodic (p n : ℕ) : ℕ := (2^(p*n)-1)/(2^p-1)

private def marked (u x : ℕ) : ℕ :=
  u.primeFactorsList.foldr (fun p b => periodic p (x / p + 1) ||| b) 0

-- The bits of s encode terms strictly before u. A smaller choice for x
-- must either be used already or have a common prime factor with v.
private def valid (u v s x : ℕ) : Bool :=
  let used := s ||| 2^u ||| 2^v
  let bad := used ||| marked v x
  let h := u.gcd x
  0 < u && 0 < v && !(used.testBit x) && 1 < h && v.gcd x == 1 &&
    ((marked u x &&& (2^x - 1)) ||| bad == bad) &&
    (u < 2402 || (h != u && (u / h ≤ 1200 || 2400 < u / h || s.testBit (u / h))))

private def replay : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, s => (s ||| 1) % 2^2401 == 2^2401 - 1
  | x :: xs, u, v, s => valid u v s x && replay xs v x (s ||| 2^u)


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

private lemma bit_append (s u : ℕ) (l : List ℕ)
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l) :
    ∀ z, (s ||| 2^u).testBit z = true ↔ z ∈ l ++ [u] := by
  intro z
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, correct, List.mem_append, List.mem_singleton, eq_comm (a := u)]

private lemma step_min {u v s x : ℕ} {l : List ℕ}
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l) (hl : 0 < l.length)
    (h : valid u v s x = true) : nextY (l ++ [u] ++ [v]) = x := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hu,hv⟩,fresh⟩,hx⟩,hc⟩,mask⟩,_⟩
  have good := bit_append _ v _ (bit_append _ u _ correct)
  let A := {m : ℕ | m ∉ l ++ [u] ++ [v] ∧ 1 < Nat.gcd m u ∧ Nat.gcd m v = 1}
  have here : x ∈ A := by
    refine ⟨fun hx' => ?_, (Nat.gcd_comm u x) ▸ hx, (Nat.gcd_comm v x) ▸ hc⟩
    have := (good x).mpr hx'
    simp [fresh] at this
  have least : sInf A = x := by
    apply le_antisymm (Nat.sInf_le here)
    by_contra! hlt
    obtain ⟨unused,divs,copr⟩ := Nat.sInf_mem (show A.Nonempty from ⟨x,here⟩)
    rw [Nat.gcd_comm] at divs copr
    have bit := congrArg (fun z : ℕ => z.testBit (sInf A)) mask
    have one := (marked_bit hu hlt).mpr divs
    have no : ¬(marked v x).testBit (sInf A) = true :=
      fun e => Nat.ne_of_gt ((marked_bit hv hlt).mp e) copr
    have no' : ¬(s ||| 2^u ||| 2^v).testBit (sInf A) = true := fun e => unused ((good _).mp e)
    have bad : (s ||| 2^u ||| 2^v ||| marked v x).testBit (sInf A) = false := by
      rw [Nat.testBit_or, Bool.or_eq_false_iff]
      exact ⟨Bool.eq_false_iff.mpr no', Bool.eq_false_iff.mpr no⟩
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, one, bad, decide_eq_true hlt] at bit
    contradiction
  have fst : (l ++ [u] ++ [v]).getD l.length 0 = u := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
        List.getElem?_append_right le_rfl]
    simp
  have snd : (l ++ [u] ++ [v]).getD (l.length+1) 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  unfold nextY
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
  rw [if_neg (by omega), show l.length + 1 + 1 - 2 = l.length by omega,
      show l.length + 1 + 1 - 1 = l.length + 1 by omega, fst, snd]
  exact least

private lemma at_step {u v s x p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lo : 1200 < p) (hi : p ≤ 2400) (hu : u = r * p) (hd : r ∣ x)
    (h : valid u v s x = true) : s.testBit p = true := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  have hlarge : 2402 ≤ u := by
    rw [hu]
    exact Nat.mul_le_mul hr.two_le lo
  have hh := h.2.resolve_left (by omega)
  have rr : r ∣ u := hu.symm ▸ dvd_mul_right r p
  have rh := Nat.dvd_gcd rr hd
  have dv : u.gcd x / r ∣ p := by
    apply Nat.dvd_of_mul_dvd_mul_left hr.pos
    rw [Nat.mul_div_cancel' rh, ← hu]
    exact Nat.gcd_dvd_left u x
  have eq : u.gcd x = r := by
    have hdiv := Nat.mul_div_cancel' rh
    rcases hp.eq_one_or_self_of_dvd _ dv with h1|h2
    · rw [h1, mul_one] at hdiv
      exact hdiv.symm
    · rw [h2, ← hu] at hdiv
      exact (hh.1 hdiv.symm).elim
  have : u / u.gcd x = p := by rw [eq, hu, Nat.mul_div_cancel_left _ hr.pos]
  rw [this] at hh
  exact hh.2.resolve_left (by omega)

-- A list of candidate terms packed in base 2^15, low digit first.
-- Only replayed values matter. No uniqueness of decoding is required.
private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, word => word % 32768 :: unpack k (word / 32768)

-- Passing a boundary requires both the last two terms and the full
-- membership mask. Reconstruct the latter without rechecking minimality.
private def carry : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, s => s
  | x :: xs, u, v, s => carry xs v x (s ||| 2^u)

private def runTo (a b : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], u, v, _ => u == a && v == b
  | x :: xs, u, v, s => valid u v s x && runTo a b xs v x (s ||| 2^u)

private lemma replay_join {xs : List ℕ} {u v s a b : ℕ}
    (left : runTo a b xs u v s = true) {ys : List ℕ}
    (right : replay ys a b (carry xs u v s) = true) :
    replay (xs ++ ys) u v s = true := by
  induction xs generalizing u v s with
  | nil =>
    simp only [runTo, Bool.and_eq_true, beq_iff_eq] at left
    rcases left with ⟨rfl, rfl⟩
    exact right
  | cons x xs ih =>
    rw [runTo, Bool.and_eq_true] at left
    rw [List.cons_append, replay, Bool.and_eq_true]
    exact ⟨left.1, ih left.2 right⟩

private def part0 : List ℕ := unpack 858 0xc68423063410ec18803ef062c116418a044b06242a8c186018508660c282288308086e0c182018300076a0bd01cd8304083a0c0823e830e02fe103417f042f05f810f417d042105f02974177017b08220bd820282f208520bc020f82ec0e920ba00ba83f905d40fcc173044105c810ac16d03d305c41054170072b05b805bc1f382de08160b601ee82d0075e0b5820082d407ee0b4838182ca02ce0f8416703db058c0f5416603ed05900f8c16206e5057c05841e782c207860b0020b82bc02ba0f1415d06c70570056c1ff82b607820ac81c182ac06920ad01de82ae07560aa01d2829e073e0ac01d882aa07760a981ce82a40d2a0a800a8838d05440e4c14e0389053019dc14d014b07920a581f58294070a0a481d3829007220a381f48288077e0a081ca827c06f20a281c3828c07020a181ba828406d20a001db827e027a0d9413d037b04f00c8c13a0d7304ec04e41b5827206c209c0309826a026e0d5c137036304d80e641340133069e09981d1826406fa097818f825805b60948198824c061609881ae826006a209701a5825a068a09581968254064e0940190824e06de08f0092830d04940ce4124034d048c0d9c122031904800bfc121033304701ef411d011b065e08d81838234064a08b82be822202320c6c119030f04600c0c116033f047c045415c822a068208a018b822605f6089017682200ed2087008782fd043c0ba410b054104200434170821a05ee0850175821805ca084818a8206020e0b7c10702d104140b0c106030904100afc102035303fc0b240fc029b03e40b540f6050503cc040416c8202059a080016381fc05e207d007d82b703ec0b040f802a903dc0a740f5029103d00b4c0f200f1056a078834481e001de0a5c0ef02cb03b80ac40e7026303b409f40e1026f03b00a2c0eb02bb03f403a410881d204da074013f81cc055e06e007282a303940ab40e4046f03a8038c11781c6050a071013d81c004e206f022d81b601be099c0df027303640a7c0d802890348091c0d5025d033c0a640cc024d0324089c0da0261035c096c0d6024f035009e40dd00d3042a069812481a2047a0680112819c043e066810c81960426065012a8190018e08fc0c703d903180314100818a03f606101218188018208dc0c10253030008a40bb0539030c02fc0f0817e04ea05f0107817a03da05e0118816c040a05d010d817203fe05c00f8816e09e605a005a822b02d4085c0b1037f02b802cc0fa816603d205900ee8160039605781038154015a08340ad020302ac07940ac01db02a40d0c0a800a7038a05380df814c03c6052023a814a014607bc0a301d90288070c09f0197028406b40a001a7026c075c09e0311027002740d0813a03a204d00de813005e604c804b81b9025c104c0960095036604a80cf8128035204980c38124036a04880b48120028604780c7811c03aa04680ce8114079a04380458189022c066c08c008902e604480c0810c032a04280c5810802c6040814780fc010605dc0830183020805c4080017d022001fc09080fe02ca03e80ab80f8038e03d80bc80f2032603c00aa80ea027e03d00b580ee02be03b00a680e602a603a011a80e400e2051c071015901c004c406f022101b001b409780da02820370035814501ac04ac06900fd01a804a406801350190019c08e80ce024e03300fc80c600ca044c065013b018404b4060011f01740a9c05a00610188048c05f01170178041405c010b016c016408180b2022202c007b80ae015202a006e80ac01fe029807a80a201b20270122809600a602a807c80a401e60280076809a009e034404f00e70130036c04a016d01200124067809201aa023002380e1011c03ac04500d7010c0334042014f00fc010c04400c9010402f404000b700f806ac03c003d013e01e8058806e007602ec03b007900e4023c03a00c300e002e4036010900cc00d4055806a0132018804680680126019006580600292016801780a500bc026c02a0091009c01f402e008700b00204029002b0052015803d805000ea01300378046004a01a402500af009002840210085007801dc01b004d0088018c020005d0074007c00e803e00ae00e0028802e009600d00398030002e00c80228028007200b002f802a002600fc0130031003c016c0120041004400dc00c0055002400440100033003800b400d0021001a002c01380160036005000a800a000e0040011800c00320018002800e001e00200048004
private def seen1 : ℕ := carry part0 2 3 2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private lemma pass0 : runTo 1059 397 part0 2 3 2 = true := by
  decide +kernel

private def part1 : List ℕ := unpack 858 0x424863a108618e04188634105618c840f862c101218b8426862a105e18a07af862406262064313085b0c4022dc30c07ff0c4420b430f07f90c381eac30707910c08204c30d08250c2c206c30a08110c203c643060305101a182840386080ffa1818782860006021fec30107e30bfc1f742fe07c70bf01ec42fb07f30be83b742f402f90fae17c83fa85f0100617b83f385ec0f5e1788a5985fa05ea1e042f507c50bcc1ee42f207e90bc03aac30902ef0f52177841e85da102e17703f885d20f4a17203bf85d80f96175074185d605ce1ecc2e707ad0b9839bc2e502e30f4e17183e885c2101617103cb85c0103a16f83b185bc0fbe16e03db85b21ca2174016e87250b741e6c2db07950b6822142d802d70f4216b83c985ac0fb216a83c385a80fca169839c85a00dc616903c785a20f3216687058594059e1e242cf07830b381df42cc076b0b2c1d942c907770b201e142c7075b0b184d8c2c102c50ee216283bd85880ece15f039085860ea6161041b8580057a1dbc2bd07430aec1cb42bc07590ae81ccc2b7069b0ad41c342b8073f0ad81cc42b412e50ac80acc3a685660ebe158839e855e0e3615603d185520eea153038c85600e8e15703a0855a100215c815586910aac1cd42aa073b0aa01cbc2a707ef0afc0a94365854a0e2a1520383854424ce151815087290a841c3c2a006f50a741d7429a06e90a5c1abc29e07230a7c1c4429c070b0a6c1bfc29806ed0a581efc29902950dde14a866f852205261b9c29306e10a481c5c29007010a3c1bac28e06dd0a20476c294028d0d7e146836a85180d92145035b85120d9e14008d8850a050e1aac28706db0a181b442840c8f0a2c0a0c33585060d52141064284fe05021a6428106f909f81b5c27d06b509f019c427b069309e819f4279066709e06c7427602770d4a13b835984e00d2e13a836084e80d4e139833984e20d1a136034384e40d3e137834584dc182e1368135867b09ac19b426a10df099c09a433a84d20cde134033184cc17f21320132865d0994195c262064b098c1914260071d0968097c32884be0cbe12f032184ba0c6a12e030c84b620de12c012c863909641c1425602570d7a12b834784aa0cc2129030284a80c66129837984a004a21a042510637093c156424905ed093818fc24d065909302ddc261024b0c02125831d848c0c9e12182f484940c5a1240310848e0c36122830a84880d861210120860b0904189424005f908f4178c23f060f08f817dc23c06b108c008ec2fe84760bde11a87c7847404721794239062708e018c4237061d08d82bfc23402330bbe119830484640bfe11882fa845e15c2117011685d908b4180c22c062908ac1774228053f0894160c22905c708a8174c22705c1089816ec22406690884088c2f584460b8611102dc84360b5e11002f0843e0b8a10f07658438043a169421d059b0868175c219057b085416a421805f1085c16f42160589085015bc213053b0840148421205a30844167420f05970838173420c16790834082c2c38416145a1050104858b082416842010575082016dc207056b08101514206059108141614203056d07fc159c202057f080037ac1fe01fd09b20fe82b083f20ab60fe02b983f40ad20fc04e983f603ee13b41f7055507d815c41f5056307d0151c1f20da507bc07cc2a783e60a7a0f8829b83e00a920f5029983da0abe0f602a583d2132e0f300f5853107ac14ac1e805b507b8079c27c83ce0a3e0f282a683c009860f2029683c40a460f084ad83c603be14741df058d0774154c1db05b1076814d41d704df077814641d904f5076014341d604ef075415e41dc01d3096e0e9823983a409f60e8048583a8039e14041cf0c9b07440734283839a09b60e60257839609320e5027883900a1e0e2863f8384039213741c904e3071c13441c604cb0710150c1c001c109ae0e08272837e09760de8248837c09920de02738372114e0e700dd846d06ec13141ba0525070c06dc252836e09ee0db023d836a09720da025f83640a260dc00d884b506c412ac1b0086b06b406bc24f835e090a0d50269834e090e0d20230835c095a0d602598356094e0d4824d835009420d3024b8342091a0cf041c8336034a123c1a504e90688068c22b834609060d00244833e08ee0ce82388338092a0cd021c833008ce0ca85978366033210c4199046b065c117c1960453064011341940465064c11e419207d5063c064421a8322088e0c703e08318
private def seen2 : ℕ := carry part1 1059 397 seen1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private lemma pass1 : runTo 1594 2121 part1 1059 397 seen1 = true := by
  decide +kernel

private def part2 : List ℕ := unpack 858 0x5df895617fa25305f38958187e2540ba6894e09522fac4a90c39129430744a420751284128c5ef8946181e24e060089441856250061a893e2e2224f024e8bd91274308449a0bc512602da449b0bf312642f5c4970bc912582eb44950b8312508014492049317a6249863d892017da2488621891e176224685af891c1806245060689122d6e24602458afd122c2f944870bdb12182ef44840bc712142f044820d83122012045d9890217de2401d39890608fe2dd447f0b9f11f42df447a0c4911dc2ffc4740b6b11f82ed447c0baf11ec2e8c4790b8511e02dfc4760ba911d42e544730bd111c82e944710b8f11b82d3446f0b7911a82dcc4700b8b11b42e0446c160d11ac11a45dd88d217aa23405d088ce170e23285a988cc16da2320af788c408c62d9c4630b9111842ccc4600ad5117c2d2c45e0b5911705744459045d16c222e85aa88b6169222d059e88b015ee22b8f2988ac08aa2cdc4550b2b11502c944510bcd11302be44530b631148562c450044f163222785a7889c168a226859d88962ada22502248b9711242d044470abb11202c344460ccf11081114598888a164e2208aa7888808862b6c4430b1311002c7443e153b10ec10fc583887e160221e857d887815de21d05ad8872174e21c059a886c161e21a8528886e15d221a058f88661672219058b885c15a6218857a886016122178a708858085a2b8c42d0add10ac2d0c4280ac710a42c144260aeb108c530c420042715ae21386378854084a2adc4250ad110842b2c4240abf10882c8441f0b0b10782b7c41d0ac91070b4a441a041b158620d8557882e154a20a0566882215622070e57881608322ae44190ab310602ab44160aa710482a844100c2d104c103c53c881e152a206854d881814fa20505488810285a1ff82048a771024305441504071456203854e880a14b62010522880c14e22020532880614b22008526880017ee1ff01fe8a6b0ff46f743fc03fb148e1fd851d87ee146a1f9051787f4150e1fc853987f027921fb01fa8a1b0fd429a43f413b50fcc0fc454787e214da1f8050387da13ca1f7851487dc15121f4850a87d8149e1f5051987d0144a1f1850487d614821f309bc87c807ca28743e50a5f0f8827a43e10a3f0f7827143db09730f80285c3dd0b9d0f700f7c50087be15061ec851387b414aa1ec099987aa07ae282c3d709ff0f5027cc3d60a230f4c28dc3d213150f9c0f4454687a214861e784d787a013f21e704e5879a133a1e504a08798141e1e3097b8792079626e43cb0a050f2027ec3c31a710f000f1c4f6878e13c21e284ed8788139e1e104ea878213861dd84de877e13ce1df04f8877a13ba1de094e8774077226ec3b90a190ee0280c3b709d70ed827043b509950ed0a2c43b103b313621d984cf876413921d804df875e24c21d701d689870eb426043ac09930ea825b43ab09df0ea027443a5199f0e880ea44ba875212c61d384ab874c13561d204d08746244a1ce01d089b50e84269c3a0098b0e7c25f439e09610e6c254c39d09990e68273439909b30e5824c439309170e60252c3950ac50e380e5c49b872e128a1c4849f8728131a1c904c1872212f21c808e5871a071e244c38f096f0e3046dc38a038b12721c584a88706128e1c40525870e13221c30506870812ce1c08479870a125a1c104b4870011ae1bd844c86fe124e1be848886fc11f61bc849086f812361bd048686f030821ba81bb890f0ddc242437609330dd044fc372037312061b9852986e006e224a4371091f0db8448436f036d122a1b6848086d812ca1b4846886c6110e1b5847e86d411d61b3847286d012fe1b3049d86ca12321b0845986c811ee1b1047686c021b61ae81af88df0d7c234c35e0a110d700d6c46c86b6118a1ab085e86b406b2233435908f10d605d4c357035512ba1aa845086a811fe1a8845586a6118e1a90460869a116a1a8045d869e11621a7049e869811ce1a5843e8694119e1a492068690068e238c34708c90d142254342087b0cfc211c34608af0d0c228c34108a90d10227434009b70cf80cf4449867a204e19e019d88970cec222c33809a50ce80cdc447866e110219b0b398672066a223433508770ccc212c33408b90cc02114331087f0cc8224432f086f0cb4235432a08630cb022243270fd70c900cac43c865612f6197019488350ca42184328086d0c98219c32508550c8c213c32208730c80219431b083b0c84215c31f08750c783e44318031d
private def seen3 : ℕ := carry part2 1594 2121 seen2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private lemma pass2 : runTo 2390 3007 part2 1594 2121 seen2 = true := by
  decide +kernel

private def part3 : List ℕ := unpack 858 0x640100518ec4adc63e063d1e7a31e87fc8c741fe631c07f68c6e208231887d48c6a1fea31987f58c681fc231907e68c603dd631f8317907f18bc40b462d0f8918b83f6c62c0fc518a90f64627062b1f8e31587ea8c521f9231407db8c4c1f863128f578c480c463ffc623101918843f9461e0fcb186c3e5c6220fb11880497461d061f1f5e30f87d28c321f3230e07d58c34554230c030b8fbd185c3de46160f35184c3c4c60e0ecf18543e6c6141e55184818447c98c221f0e3080f208c1e0c1a3f3c60d10eb18303fdc60b0f7118283f9c6080f8b18183ee46030f9d1800a8c460906071ee630387c08c0a1f1a30207bd8c041eea30087b18bfe1ede2ff07b48bf83bce2fe82fd8f6517ec406c5fa0fdd17e43d845f80f9f17d83bcc5f70f4917d43cec5f40f1f17c43bd45ee29a517ac17cc7ab8be61ea22f9079f8be01e722f787998bda1e4e2f607ae8bd41e022f307978bd21efa2f407aa8bc83b062f282f38f21179c3d2c5e30ed71784398c5e20f1117803e0c5df0f6d17703cac5de0f411774751c5d905db1e122ed877b8bb41e1e2ec079b8bac3a522e982ea8edf17543b345d40ec1174845cc5d705d11dc22e8877d8b983a162e802e78ebb173c3b645ce288d1734172c7788b961e462e50e768b8e0b923aa45c90ea317203b1c5c60ead1710397c5c20e4517143c545c30eff17043ba45c03f3516f816fc74e8b7e1d5e2de875e8b781d4e2dd873d8b741d222dc87728b6e1c822da07498b701dce2db07648b6a38fe2d902d98e8b16cc3c0c5b10e8916c0383c5af0d9916b83a145aa1107169416b475a8b5a38ae2d482d58e7f16ac3a5c5a80ebf1698710c5ac05a71c722d387698b481d4a2d1070d8b461cee2d007348b421d422ce8e0d8b340b3e39cc59f0e671678398459c0e551658432c59b05991c9a2cc872d8b301d1a2cb8df48b280b2a38fc59527051644164c7758b261d8a2c9074f8b1c1ca62c607168b201cf22c68de58b160b1e38f458f0f2d16283b8c5880e99161438145890e4f161c38dc5860e1f161038c45832687160816047248b021e3a2bf87598af81bbe2bc87328aec1c662b807238ada1c062c007128afa1c322bd87098af41c1a2bc08328afc0aee37845770e0715d438045740dfb15c837d45710def15bc37a456e0dd715a4374456c0de315ac38a456a0dd915a038545670df91598970c56405651b8a2b286f68ac61b222b086b18ac41b7e2b006ee8abe1b822af12c58ae60aba36bc55d0e2b1570384455b0dc3156836a45590df71560eaf455505571b722ab86d68aac1b422a806d98aa81b9e2a986d88aa4352a2a782a88d9b1544369c54e0d9d1534364c54c0dbb152435bc5460d49152c365454a0d7d152035dc5470d651514372c5440db5150c367c5420e2315043a045400d6714fc342453e0d9714f435b453c0d7b14ec34dc53a0d1514e433445370caf14e035645320d5314d835ac5350d7f14d035845330d5714c067ac531052f1b1229786ae8a5c1a6229686a38a581a9a2950ce68a560a52357c529241114a0149c69c8a4e1aea29286ad8a441a1a29306a08a481a7629186948a3c1a4629086978a3a1a4a28f868d8a38330e28b028d8d1d146c345c51a0d1114603d1450f05171a8628b86a88a28472628c828a8ccd1454341c5121955144c14446c78a2219ba28806938a1c1a3228691a68a140a1633fc50b0f1b148014246a58a121be228386a28a02194e284067c8a0c1a0a28286778a08462a27d82818cf3140c33b45020ce714003bf450c04ff19ae27f867e89fc31e227c027e8ce113f4336c4fc0cd513e833244f90cbd13dc34d44f60c7d13d4313c4f40cd913cc32fc4f20c8b13c431944ef0c1913c032c44ee0cc313b4d8644ec04eb198a275865489d219a6273062689d4195627386b889ca1a66271067a89ba18f2274065b89c819d2271866589b4198226b8c3289c009c230f44e10ca51378327c4df0c8d136c321c4dc0c81136031d44d90c991358328c4d418291344135462b89aa18d2269862889a41cda26802678c63133c866c4ce04cd1a1626686508992186e26606568984192e265862a8994188e26410b8897e098e312c4c70c45131030cc4c30e4313181304611898218e22600633897c2f62262825e8c2912f4304c4bc0c6b12e430144b60be312ec309c4ba0c1b12e030244b50bf112dc31744b40c5312c85dd44b304b11926258862c8960183e25785d5895c16e2256861d8954
private def seen4 : ℕ := carry part3 2390 3007 seen3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private lemma pass3 : runTo 4101 3200 part3 2390 3007 seen3 = true := by
  decide +kernel

private def part4 : List ℕ := unpack 858 0x7ce07cf28023e78bb38fa40f9a4f947cd13cf1f2c4e8c7cc13fb1f284fc47c813e71f089bb47c507c927823e489fa8f8e27d23e209f18f8c27de3e089f08f7e276e3dc9b2a8f780f864f4c7c313dd1f004f2c7be17311ef41eec9d48f76278a3dc09df8f7427a23db89c28f6c26263d689508f6627563d813448f540f6a4ecc7b513a71ed04e6c7b213951ec44e3c7af137d1eb84ddc7ac136b1eac4ee47a913751ea04f6c7a712f51e984eb47a5131b1e904a547a311891e884e847a0261b1e841e7c9bf8f3e6a963cf03ce938d1e744dbc79b135b1e704d9479a13591e644dcc798133f1e5c4bc479612a31e544c9479412eb1e4849dc793135f1e444dc479013551e38d36c78f078d267a3c692db8f180f164d1c78b13531e284cc478912cb1e204e5c78613211e0c48d478012d31e1c4d3478513411e104cec78213351e044ca477e13831dfc4f3477d12ef1ddc496c77c13391dec4cac77a344f1dc41de49918ef2262e3bc09888eec263a3ba89808ee84a7e3b703b9930b1dcc4c1477212ff1dbc591c770076d25523b689878ed626c23b409a58eca26123b1096e8ed825e63b509738ed225c23b3896d8ecc25923b209618ec62c463ae83b092ed1d844b8c76012d91d7c4c7c75b126d1d784b5c75c12ad1d684aec75924b31d581d5c9558eae2bfe3ac03aa93511d544bec753124f1d504a9475215f31d381d449588ea2254e3a812458e9a0e9e4a6474f12931d3049fc74624771d281d2c9468e96253e3a489488e9025063a399718e880e8a4a04745127b1d0c49d4742124d1ce049ac74112c71d004a6c73e12851cec485c73f126f1cf449a473c12631ce4569473a0737258a39b89818e6a249239609058e6c250e39a09328e6423fe39789218e6624ae39889288e60249639709228e5a247e39589198e54247239411e18e520e4e4b3c72713a51c984ba4723128b1c80473c725122d1c90489c72212151c84557471c071f243638f89088e3c251238e892a8e34247638b88f68e32240e38c09178e2823c638708de8e2c241238a8a9c8e360e26477471312211c48484c711123d1c2c472471012031c3c47c470d11e51c3047dc70a313f1c201c248ec8e1223a638388dc8e0a233e383095e8e06243238108ba8dfc238e38208fe8e0223e638011788dfe0dfa47ac6fd12011bf133246f906fb237637d88da8df4239a37c08f48dec45a6379837b91af1bdc46746f411971bd4477c6f222b51bc01bc48c88de2231637588bf8dde235237708ea8dda237e37609028dd4232a37488c38dd024b237388b28dca21a6372082e8dc022f237308e08dc444b6370836f920f1b7c47846de11b31b74455c6db11291b7046146da11ad1b6088f46d506d922da36c88b08dae22b636b08a18da828f2371836991231b4c47e46d2114d1b4443dc6cc104b1b40468c6ce22011b3c1b348978d9a233236588bb8d92222236508aa8d90223636388708d8c231e36190ec8d800d8a44f46c511311b10447c6c111191b0844dc6bf111d1af845ac6bc2f1d1af41aec8a48d7622f635d10ce8d680d72459c6b911931ae045f46b7113b1ad8443c6b511511acc43546b110971ab0444c6b2114f1ac045046af2ebb1ab81ab48958d5a22ba35588b88d542296354887f8d5021b235308928d485cea34f8351910d1a8c454c6a211351a70445c69911031a5884946a506a121da350887d8d40220234f09eb8d4e0d3a433c69d10e91a6c43d469a10e31a5c437469510d71a60434469410e51a4c431c69210ef1a4442ac69010cd1a3442dc68a10f91a1c416c68f10c51a3842fc68c10b91a2442b468b10a71a18430c6842da31a041a148508d0a213633e09c48d100d06423468310b31a0842a4680207b19f819fc8478cfe211233e884a8cf440ba33d833c910919e4415c67810b519d44264672106119dc41f4676108319d041dc673106319c0420466f106719b4400466e113319b0415466b0fc119a4427c6661043198c405466a107119a041ac667132f19c419947ef8cca208a33208458cc020ea32e88248cc420be33088268cbe208e32f081a8cb820b232c0fe38cb40cb640bc65b1053196440dc657100d1958b14c6540655205232a897c8c9e0ca6408c653103b1948413c651103119407e0464e064d202e326880e8c9820263258fb68c900c92404464912d51928191c8048c8e20da32307df8c881f0a32188198c78200e32107f88c721fc631b15e38c8a0c823ddc641100b
private def seen5 : ℕ := carry part4 4101 3200 seen4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private lemma pass4 : runTo 1999 3996 part4 4101 3200 seen4 = true := by
  decide +kernel

private def part5 : List ℕ := unpack 857 0x2edb264c257cbac92be300a4ae8bdb92b82f064ad8bb492b42e6a4ab8be892a882de4a884ac97d325645f3495817c725586ffc96809552e064aa8bd792a62f524a90bdd92a05d164a704a7979d253c6f9c973094d2f7a4a68ba392962cb64a40b8e92982f2e4a50ded928e12925e1c94917ad25145e0494617c32511035494209432f124a18bd3927e2f3249e0bbe92722ede4a08bc592802f2249f0bc2927a2eda49d8bad92702eaa49d0bbf926e5c1249b049a97b524d45f5c933177124c45cb4930170b24d05d3c92e1b8d24c824bcb9f925e2ed64968bab92585bae4950495974924ac5cf4929177324a05c5c92717452499000c92409252e8649296d7924212465cdc923172b247c5c7c922172524805cbc91e171b2470b644918091d2e3248e8b8992342e0248a0b7a92322e1a48b8b94922a2de248b0bb092262e764890b8a921e2d924888b7792202dc64870b83921a2e724850b2192182dce4858b6692122cfe4843aad920c120e5bcc9072d19246c2414b58920a2df64820bb292062d224808b1392002dfa47e8b3191f42d7647b8b4692042dd247f8b6e91fc2dae47e0d7591f611f258dc8f916d123e05b2c8f616df23d0b3248f108f52d8a47a8b5f91e62d724790d6691e011de5a948ef16c723b85aac8ed169d23a05a048ec16d523ac5b048ea2c8d239423a4b5991d22d4e4738b5091c62d364730b5691c82d46471163291be11c25a548e1168923806a5c8de08dd2d1e46e962391b811b659f48db1683236859848d915fb23605e4c8d7170523545eac8d31687234057a48d41677234859ac8d11665233c592c8ce169923345a148cc2bf72358232cafe91962bc64650b18918a2cbe4600b2c91922ce24640b3d918e2cba46315e79188118659048c31653230859248c13d3922ec22fcb1f917e2c5645f15d89170117a58d48bd162f22f058a48ba15eb22e456b48b7166722d4574c8b2158922d858748b4163b22cc58b48b1161f22bc5bfc8ac168b22a459448a615dd228c568c8b0161722b8681c8ab08ad2bb24568b0891542c0a4540af6914e33de452045295cb2294579c8a2164d2284577c8a05ed52274227cb05913e2bca44f0afc9138560e44d044d95e1226c576c89915c7225c580c89415a7224455e489815d52258573c89515c3224c56dc89215b1223c572489015af2238568488d1657222c58048881555223056ac88a158d2224564c8841585221c56f488615a92214aa3c88208832b0e4418acc91002b7e43f8ab991022b2a43e0ab090f22a8e43f0abd90f42aea43e8ab790f62b0243b8abb90f02b6643b0ace90e62ae24380a8c90da2ab643a8ab490e82aae4390ca990de10e25434871155121b8567c86c15f121ac53ec86a1457219c55348643adf218421a4a9f90d22a664340a9690cc2a424328a8d90c62ac64310aac90c053b642f042f9515217c548c85815072154ea2c852085d2a1e42e8a8190b829fa42d0a7b90ae321642b042c94ed21645514854299f216c214ca7990a62a6242794ca909810a253c485114e52140536484e14d32134531c84814bb212c542484a14ff2124547484714bf2108500c84614dd2114533c84439c7210c2104a6b90825276420041f94a920fc537c83e14c520f4544c83c15b920e852b483b154b20e453bc837149320d4519483814c120d968c4834083329ea4198a0b906429564188afa905e29a24170a1f905427624180a66905a2972416146690561052528c82914af2098a30c8280827293a4138a4b904871ea4128411949b208ca29482208212a4e4108a80903e29b640e8a479040296a40f0a1c9038277a40d8a3b9030292240d0a529032291240b9c49902c102a53ac81514c9204c529c810146320485214811182d2050203ca4a901e28a64070b10901a2aa64050a74900e282a4060a3f901629164048a33901028e64030a43900828fa400940c8ffc100a51848051455200c516c802144f1ff05124800146d1ff451ec7fb145f1fe851447f937c11fe01fdca258fee28d23fb0a0e8fea27ee3fa0a218fe628ba3f90a148fe229f23f80a418fdc2a6a3f489e38fde28823f60a118fcc4f423f183f6943d1fb45f047ff07eb28123f58a1b8fd428623f38a158fc8284a3f28a0f8fc42f463f403f094111f84509c7df14351f74502c7de14191f709d1c7e007db27fa3ed8a978fb429023eb8a238fa827323ec8a068fb028263eb0a038faa2ef23e803e9940f1f4c50147d1270b
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private lemma pass5 : replay part5 1999 3996 seen5 = true := by
  decide +kernel

private def table : List ℕ :=
  part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5)))))

private theorem replay_ok : replay table 2 3 2 = true := by
  exact replay_join pass0 (replay_join pass1 (replay_join pass2 (replay_join pass3 (replay_join pass4 (pass5)))))

private lemma step_append (j : ℕ) : yl (j+1) = yl j ++ [a (j+1)] := by
  simp [yl,a]

private lemma prefix_length (j : ℕ) : (yl j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [step_append, ih]

private lemma occurs (j p : ℕ) (h : p ∈ yl j) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ a i = p := by
  induction j with
  | zero => simp [yl] at h
  | succ j ih =>
    rw [step_append, List.mem_append, List.mem_singleton] at h
    rcases h with h|h
    · obtain ⟨i,h1,h2,e⟩ := ih h
      exact ⟨i,h1,by omega,e⟩
    · exact ⟨j+1,by omega,le_rfl,h.symm⟩

private lemma exclude {p n r : ℕ} (lo : 1200 < p) (hi : p ≤ 2400)
    (hp : p.Prime) (hr : r.Prime) (hm : a (n+4) = r*p) (hd : r ∣ a (n+6))
    (first : ∀ i, 1 ≤ i → i < n+4 → ¬ p ∣ a i)
    (xs : List ℕ) (j s : ℕ) (pos : 0 < j) (hj : j < n+4)
    (correct : ∀ z, s.testBit z = true ↔ z ∈ yl j)
    (steps : replay xs (a (j+1)) (a (j+2)) s = true) : False := by
  have missing : s.testBit p ≠ true := by
    intro e
    obtain ⟨i,h₁,h₂,eq⟩ := occurs j p ((correct p).mp e)
    exact first i h₁ (by omega) (eq ▸ dvd_refl _)
  induction xs generalizing j s with
  | nil =>
    simp only [replay, beq_iff_eq] at steps
    have hne : (1 : ℕ).testBit p = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => (by omega : p ≠ 0) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
    have bits (b i : ℕ) (h : i < b) (mask : ℕ) (e : mask % 2^b = 2^b - 1) :
        mask.testBit i = true := by
      have hb := congrArg (fun z : ℕ => z.testBit i) e
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true h] at hb
      exact hb
    have good := bits 2401 p (by omega) _ steps
    rw [Nat.testBit_or,hne] at good
    exact missing (by simpa using good)
  | cons x xs ih =>
    rw [replay, Bool.and_eq_true] at steps
    have hx : a (j+3) = x := by
      change nextY (yl (j+2)) = x
      rw [step_append (j+1),step_append j]
      exact step_min correct (by rw [prefix_length]; omega) steps.1
    by_cases h : j+1 = n+4
    · have h' : j+3 = n+6 := by omega
      exact missing (at_step hp hr lo hi (by rw [h,hm]) (by rw [← hx,h']; exact hd) steps.1)
    · have new : ∀ z, (s ||| 2^a (j+1)).testBit z = true ↔ z ∈ yl (j+1) := by
        rw [step_append j]
        exact bit_append _ _ _ correct
      apply ih (j+1) (s ||| 2^a (j+1)) (by omega) (by omega) new
      · rw [show j+1+2=j+3 by omega, hx]
        exact steps.2
      · intro e
        obtain ⟨i,h₁,h₂,eq⟩ := occurs _ _ ((new p).mp e)
        exact first i h₁ (by omega) (eq ▸ dvd_refl _)

theorem OMA.solution : OMA.R_oeis_a253609_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n lo hi hp _ _ first r hr _ hm hd
  have h2 : a 2 = 2 := by simp [a,yl,nextY]
  have h3 : a 3 = 3 := by simp [a,yl,nextY]
  refine (exclude lo hi hp hr hm hd first table 1 2 (by decide) (by omega) ?_ ?_).elim
  · intro z
    change ((2^1 : ℕ).testBit z = true ↔ z ∈ yl 1)
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    simp [yl,nextY,eq_comm]
  · rw [h2,h3]
    exact replay_ok
