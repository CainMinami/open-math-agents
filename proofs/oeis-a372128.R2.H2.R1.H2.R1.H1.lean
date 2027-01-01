import OMAReductions.R_oeis_a372128_R2_H2_R1_H2_R1

-- Credit: @sashaMSU
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R2

namespace GreedyPairs

-- Each field is a proposed left child. The right child is forced.
private def data : ℕ := 0x23d46a45b48534146945780825b46332345d2d85022ca46531348338446c31c48438880723e45a43f4643242f02e14552d446834246238247045c8063214824814592d231831445830b4563124532b84612c94541d24512d14802c63112d044f2b26003228052b44473204522b146044d44e2cc44b31050130e30a2c244c2a94504468041d844a2e04432c844934080315543d2964451c530d3078022aa4442ac8014372a629c43e3064422c541f30c43c2c444124f43b30943a3802c12a84353054482a54402b043930843830343643342f3024322a343426e43129550026d42e28b43026b42d30442b26742c2c042a25726a29a2a42a22742944291b82992654282982a128d4272934262a027129141e28942522f2632668001b242428e41b17829225e41d19641c1b14231ac41925a41a29028c26c42218e42128723b1c823a27841716a28a24b41827228826441619c41515a41415326927041318b26225342025c40f26841225941126141025840e25640b15628628526024e40a30140d16328425540c1a425224d40914e25423c40825130028340714728224c4061a824723624a1c22501c12382392371c423523423322e2491a12321c040513a24622d4040e324522b4031a224422a23119422c1984020ba1b01a023018619217122718724319122918a24818924217028119024116622516222816918c15922618822416540116822314d4002222401852210e421f18421e18321d16422013921b1812170e815214b21a13620f16121c13521918221312d21615820e14a16015421818015114915014613312b2150e221212e2800d221421120d0d813c14c20c12720b13820a0ca1321342092102081312070c512c12913014512a1262060b612811f2051441251242040b512311720311e1481161220d111a0d411d0b20e10d020205720114312111c1150b42000e00c60b01201191180c91141131411121420c80aa0a51110c410f10d1400a610e10c10b0c31100c110a0a31090ac10709c0c20a40a90a80a20a110806c10609d10505c0c009a10407809709910304d09607010202d0950941010340980930a009209106810008f08d06409006208b05908e00b08c06008705508a05a08905308805808604c03803108505408408308201608105208005105004b04a04904704504604304402a04803203002c04204102902704002602502802402302201c02101802000d01401300a012011010009008005004002

-- Cache parent entries as well, verifying each at its use site.
private def parents : ℕ := 0x4042e30e33cf24536b22b5ef4031a31a23dd24433e22a3752311951942fc22c1bc1986fe4022ba0ba1f01b01e01a02f62301c61861f21921f11713ef2271a71873db24319919137b22919a18a2d92481c91893de24217417039f28119319034f24116716633f2251721623fe22816b1691cc18c1d91592ee2261aa1882e52241e51655ff4011791682e72231cd14d55f40032f22235d24018d1853fb2211e40e42bf21f1a618437e21e18f18335f21d16c1643bb22013b1392db21b1c31813772171f80e81d31521cb14b3be21a13e1362af20f1e316137d21c13d1352fd2191ae1823f721312f12d29e2161dc1582ce20e1ca14a1ec1601f41542f92181a91801f91511e91491f31501e61461b31331ab12b3bd2151ea0e22ff21216e12e3ff2801d60d22dd21429d2113af20d1dd0d81fc13c15c14c2ef20c1e712729b20b1ba1383df20a1ce0ca1fa13217c1342df20929721029f2081b91313b72071c70c51ed12c16d1291f61301d714517a12a1761263bf2061b60b61ad12813f11f2f52051d51441f51251b412437f2041b50b51771231371172fb20319e11e1db1481971161ee1220f10d11da11a0d60d41fd11d0b30b20e90e10f80d036f2021570572cf2011cf1431ef12119d11c1751150f40b42fe2000f00e00e60c60f20b01eb12019b11915b1180d90c91de11419f11314f14111b1121fe1420cc0c80ea0aa0e50a51ff1110c70c415f10f15d10d1fb1400ae0a617e10e15e10c1bb10b0cb0c31731100d30c11be10a0ab0a317d1090fc0ac1f710709e09c0ce0c20ec0a40f90a90b80a80f30a20b10a11bd1080ed06c17f1060dd09d1af1050dc05c0e70c009b09a1df1040fa0780d709709f0991b71030cd04d0f60960720701bf1020ad02d0f50950d509417b1010740340fb0980db0930ee0a00da0920fd09106906816f1000cf08f0ef08d0650640fe0900660620eb08b05b0590de08e04f00b0be08c06a0600ff08705d0550bb08a07a05a0b90890730530bc08807c0580f708604e04c0790380710310bd08507d0540af0840a70830df0820560160b70810760520bf08007505107b05006b04b06e04a06d04906f04706704507e04606304305e04403e02a07f04803303203903003c02c07704206104103d02902f02705f04003602603f02503b02802e02402b02303a02201e01c03702101901803502001d00d01f01401b01300e00a01a01201701101501000f00900c008007005006004003002001

private def add (s v : ℕ) := s ||| (1 <<< v)

private def valid (s x v : ℕ) : Bool :=
  0 < v && !s.testBit v && !s.testBit (v ||| x) && (v ||| x) != v

-- Check candidates by decreasing recursion, avoiding dependent Fin terms.
private def earlier (s x : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (!valid s x j) && earlier s x j

private lemma minimal {s x v : ℕ} (h : earlier s x v = true) :
    ∀ i : Fin v, valid s x i.val = false := by
  induction v with
  | zero => exact fun i => Fin.elim0 i
  | succ j ih =>
    simp only [earlier, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro i
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with e | lt
    · rw [e]; exact h.1
    · exact ih h.2 ⟨i.val,lt⟩

private def verify (part : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, s => decide (∀ i : Fin 300, s.testBit (301 + i.val) = true)
  | t+1, k, l, s =>
    let v := (data >>> (12*k)) % 4096
    let x := (parents >>> (12*k)) % 4096
    (decide (k % 16 ≠ part) ||
      (decide (l.getD k 0 = x) && (valid s x v && earlier s x v))) &&
      verify part t (k+1) ((v ||| x) :: v :: l) (add (add s v) (v ||| x))

private def Tracks (s : ℕ) (l : List ℕ) := ∀ m : ℕ, s.testBit m = true ↔ m ∈ l

private lemma extend {s : ℕ} {l : List ℕ} (h : Tracks s l) (v : ℕ) :
    Tracks (add s v) (v :: l) := by
  intro m
  rw [add, Nat.shiftLeft_eq, one_mul]
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    h m, List.mem_cons]
  rw [or_comm, eq_comm (a := v)]

private lemma correct {s x v : ℕ} {l : List ℕ} (h : Tracks s l)
    (hv : valid s x v = true) (hn : ∀ i : Fin v, valid s x i.val = false) :
    pick l x = v := by
  have good (u : ℕ) : valid s x u = true ↔
      0 < u ∧ u ∉ l ∧ (u ||| x) ∉ l ∧ (u ||| x) ≠ u := by
    simp [valid, ← Bool.not_eq_true, h u, h (u ||| x), and_assoc]
  apply IsLeast.csInf_eq
  refine ⟨(good v).mp hv, ?_⟩
  intro u hu
  by_contra! hlt
  exact Bool.false_ne_true ((hn ⟨u,hlt⟩).symm.trans ((good u).mpr hu))

private lemma middle (k : ℕ) : (terms k).reverse.getD k 0 = (terms k).getD k 0 := by
  have h : k < (terms k).length := by rw [history_length]; omega
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
    List.getElem_reverse]
  congr 1
  rw [history_length]
  omega

private lemma sound (t k s : ℕ) (h : Tracks s (terms k))
    (ok : ∀ part : Fin 16, verify part.val t k (terms k) s = true) (m : ℕ) (lo : 300 < m) (hi : m ≤ 600) :
    ∃ i, a (i + 1) = m := by
  induction t generalizing k s with
  | zero =>
    simp only [verify, decide_eq_true_eq] at ok
    have hm := ok 0 ⟨m-301, by omega⟩
    rw [show 301 + (m-301) = m by omega] at hm
    obtain ⟨i,_,e⟩ := history_mem.mp ((h m).mp hm)
    exact ⟨i,e⟩
  | succ t ih =>
    have hk := (ok ⟨k % 16, Nat.mod_lt _ (by decide)⟩)
    simp only [verify, Bool.and_eq_true, ne_eq, not_true_eq_false, decide_false,
      Bool.false_or, decide_eq_true_eq] at hk
    have e := correct h hk.1.2.1 (minimal hk.1.2.2)
    apply ih (k+1) _
    · rw [terms, middle, hk.1.1, e]
      exact extend (extend h _) _
    · rw [terms, middle, hk.1.1, e]
      intro part
      have hp := ok part
      rw [verify, Bool.and_eq_true] at hp
      exact hp.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check0 : verify 0 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check1 : verify 1 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check2 : verify 2 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check3 : verify 3 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check4 : verify 4 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check5 : verify 5 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check6 : verify 6 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check7 : verify 7 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check8 : verify 8 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check9 : verify 9 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check10 : verify 10 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check11 : verify 11 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check12 : verify 12 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check13 : verify 13 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check14 : verify 14 598 0 [1] 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem check15 : verify 15 598 0 [1] 2 = true := by decide +kernel

private theorem done : ∀ part : Fin 16, verify part.val 598 0 [1] 2 = true := by
  intro i
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

end GreedyPairs
open GreedyPairs

theorem OMA.solution : OMA.R_oeis_a372128_R2_H2_R1_H2_R1.H1 := by
  intro m lo hi _
  apply sound 598 0 2 _ done m lo hi
  exact extend (s := 0) (l := []) (by intro i; simp) 1

