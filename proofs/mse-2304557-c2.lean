import OMAStatements.S_mse_2304557_c2
import Mathlib

namespace M2304557
open OMA.S_mse_2304557_c2 Polynomial

open Classical in
noncomputable def AQ (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if PerfectPower ((i.val + 1) + (j.val + 1)) then 1 else 0

lemma A_eq (n : ℕ) : A n = (AQ n).map (algebraMap ℚ ℝ) := by
  ext i j
  simp only [A, AQ, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma lin (a b : ℚ) (x : ℝ) (hx : Irrational x) (h : (a:ℝ) * x + b = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    apply hx
    refine ⟨-b / a, ?_⟩
    push_cast
    field_simp
    linarith
  subst ha
  refine ⟨rfl, ?_⟩
  have : (b:ℝ) = 0 := by simpa using h
  exact_mod_cast this

lemma transfer (q : ℚ[X]) (x y : ℝ) (hx : Irrational x) (hx2 : x ^ 2 = x + 1) (hy2 : y ^ 2 = y + 1)
    (h : (q.map (algebraMap ℚ ℝ)).IsRoot x) : (q.map (algebraMap ℚ ℝ)).IsRoot y := by
  have hm : (X ^ 2 - X - 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hr : (q %ₘ (X ^ 2 - X - 1)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt q hm (by intro h1; rw [h1] at hd; simp at hd)
    omega
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
  have hq := modByMonic_add_div q (X ^ 2 - X - 1 : ℚ[X])
  rw [hab] at hq
  have ev : ∀ z : ℝ, z ^ 2 = z + 1 → (q.map (algebraMap ℚ ℝ)).eval z = a * z + b := by
    intro z hz
    rw [← hq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, Polynomial.map_one, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_pow,
      eval_one]
    rw [show z ^ 2 - z - 1 = 0 by linarith]
    simp
  have h0 := lin a b x hx (by rw [← ev x hx2]; exact h)
  show eval y _ = 0
  rw [ev y hy2, h0.1, h0.2]
  simp

lemma part1 (n : ℕ) :
    (A n).charpoly.IsRoot Real.goldenRatio ↔ (A n).charpoly.IsRoot Real.goldenConj := by
  rw [A_eq, Matrix.charpoly_map]
  exact ⟨transfer _ _ _ Real.goldenRatio_irrational Real.goldenRatio_sq Real.goldenConj_sq,
    transfer _ _ _ Real.goldenConj_irrational Real.goldenConj_sq Real.goldenRatio_sq⟩

lemma part2 (n : ℕ) :
    (A n).charpoly.IsRoot Real.goldenRatio ↔ (A n ^ 2 - A n - 1).det = 0 := by
  have key : A n ^ 2 - A n - 1 = (Matrix.scalar (Fin n) Real.goldenRatio - A n) *
      (Matrix.scalar (Fin n) Real.goldenConj - A n) := by
    have h1 := Real.goldenRatio_add_goldenConj
    have h2 := Real.goldenRatio_mul_goldenConj
    have e1 : Matrix.scalar (Fin n) Real.goldenRatio = Real.goldenRatio • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.smul_one_eq_diagonal]; rfl
    have e2 : Matrix.scalar (Fin n) Real.goldenConj = Real.goldenConj • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.smul_one_eq_diagonal]; rfl
    rw [e1, e2, sub_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    rw [mul_comm Real.goldenConj, h2, show Real.goldenConj = 1 - Real.goldenRatio by linarith,
      sub_smul, sq]
    simp only [one_smul, neg_smul]
    abel
  rw [key, Matrix.det_mul, mul_eq_zero, ← Matrix.eval_charpoly, ← Matrix.eval_charpoly]
  constructor
  · exact fun h => Or.inl h
  · rintro (h | h)
    · exact h
    · exact (part1 n).2 h

/-- perfect powers between 2 and 40 -/
def pp (m : ℕ) : Bool := [4, 8, 9, 16, 25, 27, 32, 36].contains m

lemma pp_iff (m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 40) : PerfectPower m ↔ pp m = true := by
  constructor
  · rintro ⟨b, e, he, rfl⟩
    have hb : 2 ≤ b := by
      by_contra hb
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · rw [zero_pow (by omega)] at h2; omega
      · simp at h2
    have he6 : e < 6 := by
      by_contra h6
      have h3 : 2 ^ 6 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
      omega
    have hb7 : b < 7 := by
      by_contra h7
      have h3 : 7 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h4 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
      omega
    interval_cases b <;> interval_cases e <;> first | decide | (exfalso; revert h; norm_num)
  · intro hp
    have : m ∈ [4, 8, 9, 16, 25, 27, 32, 36] := by simpa [pp] using hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 2, by norm_num⟩
    · exact ⟨2, 3, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨4, 2, by norm_num⟩
    · exact ⟨5, 2, by norm_num⟩
    · exact ⟨3, 3, by norm_num⟩
    · exact ⟨2, 5, by norm_num⟩
    · exact ⟨6, 2, by norm_num⟩

def AZ (S : Type) [Zero S] [One S] (n : ℕ) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j => if pp (i.val + j.val + 2) then 1 else 0

lemma AZ_map {S T : Type} [Ring S] [Ring T] (f : S →+* T) (n : ℕ) : (AZ S n).map f = AZ T n := by
  ext i j
  simp only [AZ, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma A_AZ {n : ℕ} (hn : n ≤ 20) : A n = AZ ℝ n := by
  ext i j
  have := pp_iff ((i.val + 1) + (j.val + 1)) (by omega) (by omega)
  simp only [A, AZ, Matrix.of_apply]
  rw [show i.val + j.val + 2 = (i.val + 1) + (j.val + 1) by ring]
  by_cases h : pp ((i.val + 1) + (j.val + 1)) = true
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

lemma det_cast {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (n : ℕ) :
    (AZ T n ^ 2 - AZ T n - 1).det = f (AZ S n ^ 2 - AZ S n - 1).det := by
  rw [RingHom.map_det, map_sub, map_sub, map_pow, map_one]
  simp only [RingHom.mapMatrix_apply, AZ_map]

lemma red {n : ℕ} (hn : n ≤ 20) :
    (A n).charpoly.IsRoot Real.goldenRatio ↔ (AZ ℤ n ^ 2 - AZ ℤ n - 1).det = 0 := by
  rw [part2, A_AZ hn, det_cast (Int.castRingHom ℝ) n]
  simp

lemma sing {n : ℕ} (hn : n ≤ 20) (v : Fin n → ℤ) (hv : v ≠ 0)
    (h : (AZ ℤ n).mulVec ((AZ ℤ n).mulVec v) = (AZ ℤ n).mulVec v + v) :
    (A n).charpoly.IsRoot Real.goldenRatio := by
  rw [red hn]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, sq, ← Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  abel

def dig (n N : ℕ) : Matrix (Fin n) (Fin n) (ZMod 7) :=
  Matrix.of fun i j => ((N / 7 ^ (n * i.val + j.val) % 7 : ℕ) : ZMod 7)

lemma cert (n b c : ℕ) (h1 : AZ (ZMod 7) n * dig n b = dig n c)
    (h2 : n ≤ 20 ∧ AZ (ZMod 7) n * dig n c - dig n c - dig n b = 1) :
    ¬ (A n).charpoly.IsRoot Real.goldenRatio := by
  rw [red h2.1]
  intro h0
  have h3 := det_cast (Int.castRingHom (ZMod 7)) n
  rw [h0, map_zero] at h3
  have h4 : (AZ (ZMod 7) n ^ 2 - AZ (ZMod 7) n - 1) * dig n b = 1 := by
    rw [sub_mul, sub_mul, sq, mul_assoc, h1, one_mul, h2.2]
  have h5 := congrArg Matrix.det h4
  rw [Matrix.det_mul, h3, zero_mul, Matrix.det_one] at h5
  exact absurd h5 (by decide)

end M2304557

open M2304557 in
theorem OMA.solution : type_of% @OMA.S_mse_2304557_c2.main := by
  refine ⟨part1, part2, fun n hn => Iff.symm ?_⟩
  interval_cases n
  · exact iff_of_false (by decide) (cert 0 0 0 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 1 6 0 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 2 2064 2058 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 3 720594 34603218 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 4 28485403749600 28487064012000 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 5 27460171228967607402 222873065231201889028 (by decide +kernel) (by decide +kernel))
  · exact iff_of_true (by decide) (sing (n := 6) (by norm_num) ![0, -1, 0, 1, 0, 0] (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 7 9737708087798148743337859555089080938554 644236285798470077298521194365875535557 (by decide +kernel) (by decide +kernel))
  · exact iff_of_true (by decide) (sing (n := 8) (by norm_num) ![1, -1, 0, 1, -2, 1, 0, 0] (by decide +kernel) (by decide +kernel))
  · exact iff_of_true (by decide) (sing (n := 9) (by norm_num) ![1, -1, 0, 1, -2, 1, 0, 0, 0] (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 10 56607406872355643663119423891826025414712390964981379601400402496731138226812593430 47346327927717781911323854630101928753123124722183650381784057763158012169973971069 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 11 906320603999081453122695174200331928008335818243597436953304801663463798338707814513412592504689274819 165546374175103217794325699033383954020591654141116022761611948295647450492833293773700391087801418982 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 12 27654630666158372956463941544347463943042151197442245469015334749199922265858709008558610896357844479119897655722208549255 16024163913118133283679103626344529166709716611692752200461099175608062992462108058606929796929875169324858795139071097410 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 13 29074936828449505765668411293269903139908797010574328607600297081150847004393478125857825185265061867505826016874825621009225162705355232697614 21920870476438747662574002720571179109622164548935716323058178568532641188696116964284947135194997506202461776040986066035116768523142920857339 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 14 1969805932433996602116365524596234284112438190080560288482945497335478051430185477332578224243442946136963842907167822222790476297651645755366185748369329394365479758 4341165713632534832237490292575181723065583025011758399445698787851874167448111278804916940072936172464333140449654235316412364300460963098868072241109864143566276021 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 15 12763818640255922097322203098713518869442694151724039284402819888253215528609114051284342690427436562542493069207977175475018680309524446360761875016780491898633960208522519918052403044775626 9525057113257315928301551359972303885782726304229515418643691887975708711815888595478447996971752847466433540765536689238452916254123452226364212682376868899462976694762618581257257831965398 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 16 1935297383597629658801197347019683437364727961490581053813922762783541224943840898882399515284160208266205093962583828701456025873298494956834535348758608148296646763757607461138463275843510087598473459341285230183071 95935508730350107013551120003647795128179877189927926452616420905799301100708146469284665844696463223551748526494970223875913034188349550248314069053681636455355583665295035071662724773622046312244160707298350187280 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 17 15822321360691425078536539114201981244862166277600097916997474497735048466804650305566347055540171812476587886943671756558675313462432231655978280252175768619935654578313338996802117487483676992092548617474973506531126185180819910197426448232627 13341317501705559609206093064724099623056667771917129218342653880720031871147052491280444501652772308190015087565568791710634344839777543929554167436062326204281583272382707296557112003835366328834583505466666649641082073142160422647092662946404 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 18 2832545408590380321215336673112006109925760586086294472253110955737173471694131496274058787377514267391199686967899816017454289582939906668133954571476777027559270708228986789940783846517228704401438072743604084452768300704813432615982856165012145714330895588840376958105743 723895204770298751575876793513378800409811577875639605270451970284396436790608318294407023681573027518738341457808366004745210724190398361514433955733921334454855295162790725288754145825902147392519039378552876591324837915053160697269237091196448179789690721915106347355416 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 19 106177635762962459155254828674326414776994524599628496148790586392386829704932401326782760162507828027208580345839766169247013970064092086274129052043548404736494810480732567769051732957215257060298443902773363007180712820399810441964719416256544833090010976268628610604019008284517156643837573797004786726 19659644161726180910280980543695844585773987401123196651066199789102255898394813409591349517576111015761926192148278002605872678005579130901143722950342973159561283009269642179105289323312090610330860953897436642436283784113872594903665784890727931599864222537213979244549053554143085605885807502220416400 (by decide +kernel) (by decide +kernel))
  · exact iff_of_false (by decide) (cert 20 30320572030965441832958669078398217264816587361816680880259688254413354954925046171022519293998538519427852282358963191939683311120397727520941359367795237505392210818320827464200114486843638331922740789852817685814620564600476909149619950419803801993776866229635924203357228547596684636557736393836784776450222603506724964770763429368741 88584685313335914124268979161074587398359486102544352623365132704010526972459857429166105335922871468144051089251354919547310697995513090161925037639769382865845594360605947733163043655680629041747825354190467543127303005747106464626390169172674214646900598118498406100017579369009352934089187036565534898993940562953967507342668122687141 (by decide +kernel) (by decide +kernel))
