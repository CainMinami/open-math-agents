import OMAStatements.S_mse_69325_c2
import Mathlib

-- Credit: @pankajarm
-- Schedules: 1-rotational constructions over ZMod 32, 39, 51 (with one fixed point) for
-- v = 33, 40, 52; cyclic constructions over ZMod 14 and ZMod 17 (two fixed points) for the
-- nearly Kirkman systems on 30 and 36 points; the affine plane over ZMod 5 for v = 25.
-- They were found by a computer search and are checked here by kernel evaluation (decide).

namespace OMA.P_mse_69325_c2

open OMA.S_mse_69325_c2

lemma card_filter_fin {n : ℕ} (Q : Fin n → Bool) :
    (Finset.univ.filter fun i => Q i = true).card = (List.finRange n).countP Q := by
  rw [Fin.univ_def, Finset.card_def, Finset.filter_val]
  simp [List.countP_eq_length_filter]

lemma card_filter_range {v : ℕ} (P : ℕ → Bool) :
    (Finset.univ.filter fun p : Fin v => P p.val = true).card = (List.range v).countP P := by
  have := card_filter_fin (n := v) (fun i => P i.val)
  have hr : (List.finRange v).map Fin.val = List.range v :=
    List.ext_getElem (by simp) (by simp)
  rw [this, ← hr, List.countP_map]; rfl

lemma card_filter_list (T : List ℕ) (P : ℕ → Bool) :
    (Finset.univ.filter fun i : Fin T.length => P T[i] = true).card = T.countP P := by
  have := card_filter_fin (n := T.length) (fun i => P T[i])
  have hr : (List.finRange T.length).map (fun i => T[i]) = T :=
    List.ext_getElem (by simp) (by simp)
  rw [this]
  conv_rhs => rw [← hr]
  rw [List.countP_map]; rfl

/-- Checker: every day code gives groups of size `g`, and every pair of players shares a group\non at most one day. -/
def chk (v m g : ℕ) (T : List ℕ) : Bool :=
  T.all (fun N => (List.range m).all fun b =>
      (List.range v).countP (fun p => N / m ^ p % m == b) == g) &&
  (List.range v).all fun p => (List.range v).all fun q =>
    p == q || decide ((T.countP fun N => N / m ^ p % m == N / m ^ q % m) ≤ 1)

lemma chk_sound (v g : ℕ) (T : List ℕ) (hm : 0 < v / g) (h : chk v (v / g) g T = true) :
    T.length ∈ days v g := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i p => ⟨T[i] / (v / g) ^ p.val % (v / g), Nat.mod_lt _ hm⟩, ?_, ?_⟩
  · intro i b
    calc _ = (Finset.univ.filter fun p : Fin v =>
          ((fun p => T[i] / (v / g) ^ p % (v / g) == b.val) p.val) = true).card := by
            congr 1; ext p; simp [Fin.ext_iff]
      _ = _ := card_filter_range (v := v) (fun p => T[i] / (v / g) ^ p % (v / g) == b.val)
      _ = g := by
            have := h1 _ (List.getElem_mem i.isLt) b.val b.isLt
            simpa using this
  · intro p q hpq
    have hne : ¬ (p.val = q.val) := fun e => hpq (Fin.ext e)
    have h3 := h2 p.val p.isLt q.val q.isLt
    simp only [hne, false_or] at h3
    calc _ = (Finset.univ.filter fun i : Fin T.length =>
          ((fun N => N / (v / g) ^ p.val % (v / g) == N / (v / g) ^ q.val % (v / g)) T[i])
            = true).card := by
            congr 1; ext i; simp [Fin.ext_iff]
      _ = _ := card_filter_list T (fun N => N / (v / g) ^ p.val % (v / g) == N / (v / g) ^ q.val % (v / g))
      _ ≤ 1 := by simpa using h3

lemma upper (v g d : ℕ) (hv : 0 < v) (hd : d ∈ days v g) : d * (g - 1) ≤ v - 1 := by
  obtain ⟨f, h1, h2⟩ := hd
  let p0 : Fin v := ⟨0, hv⟩
  let S : Fin d → Finset (Fin v) := fun i => (Finset.univ.filter fun q => f i q = f i p0).erase p0
  have hS : ∀ i, (S i).card = g - 1 := by
    intro i; simp only [S]; rw [Finset.card_erase_of_mem (by simp), h1]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d))) S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
    have := h2 q p0 hqi.1
    have h2' : ({i, j} : Finset (Fin d)) ⊆ Finset.univ.filter fun k => f k q = f k p0 := by
      intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp [hqi.2, hqj.2]
    have := le_trans (Finset.card_le_card h2') this
    rw [Finset.card_pair hij] at this; omega
  have hsub : (Finset.univ.biUnion S) ⊆ Finset.univ.erase p0 := by
    intro q hq; simp only [Finset.mem_biUnion, S, Finset.mem_erase] at hq
    obtain ⟨i, _, hq, _⟩ := hq; simp [hq]
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at this
  simpa [hS, mul_comm] using this

/-- Day codes for 25 players in groups of 5: player `p` plays on that day in group `N / 5^p % 5`. -/
def T25_5 : List ℕ :=
  [279516019833377930,
   55907972643452930,
   70828374867652930,
   133341573771852930,
   205464118576052930,
   297999374387206250]

/-- Day codes for 30 players in groups of 3: player `p` plays on that day in group `N / 10^p % 10`. -/
def T30_3 : List ℕ :=
  [922106483979388450757661543210,
   221064839793894507576615432810,
   210648397938925075766154328410,
   106483979389220757661543284510,
   64839793892217576615432845010,
   648397938922105766154328450710,
   483979389221067661543284507510,
   839793892210646615432845075710,
   397938922106486154328450757610,
   979389221064831543284507576610,
   793892210648395432845075766110,
   938922106483974328450757661510,
   389221064839793284507576615410,
   892210648397932845075766154310]

/-- Day codes for 33 players in groups of 3: player `p` plays on that day in group `N / 11^p % 11`. -/
def T33_3 : List ℕ :=
  [897556061749163521176203991733925,
   1427605981099777590755782892233495,
   924022070350766499494305035099005,
   1718732075717410352254894369249375,
   2015031436609471590438916028063765,
   1051569057351634639371923766602215,
   1010371258191704605363085161574765,
   557195467432474231265860506272815,
   1906394792686705972833235060581125,
   1967943648736468131255048378503095,
   533603390748596588349379621434845,
   1646881949164051900751945327363455,
   1224680044522528623906476567318645,
   803214442536283149697550715245575,
   389848169758093504490596850861645,
   65574518268517978305334851058255]

/-- Day codes for 36 players in groups of 3: player `p` plays on that day in group `N / 12^p % 12`. -/
def T36_3 : List ℕ :=
  [432242171077708157791291507461127631916,
   225292928036854977104007937949039162172,
   577109511486984187506662337506647829196,
   546097262977983644203689281958634914204,
   173950280869977122331652619788119447372,
   669799620469541776258702825326426266076,
   240774820798491018784966521147460761324,
   54090349641524842296821028878137857948,
   649084195698298105644972350313916735020,
   700991598528658814565185132412555062796,
   615078557507895476865354209327891688444,
   292923940243827269529247439950877430588,
   679879782985559852186632052631006669228,
   361736770990707928961677250690556819036,
   88030001977944075891021164970512715276,
   347558148750237064671949673895337568700,
   626688410077385550754074548549319652428]

/-- Day codes for 40 players in groups of 4: player `p` plays on that day in group `N / 10^p % 10`. -/
def T40_4 : List ℕ :=
  [266827929563015571981845203449387376410,
   668279295630155719818452034493873764102,
   682792956301557198184520344938737641026,
   827929563015571981845203449387376410266,
   279295630155719818452034493873764102668,
   792956301557198184520344938737641026682,
   929563015571981845203449387376410266827,
   295630155719818452034493873764102668279,
   956301557198184520344938737641026682792,
   563015571981845203449387376410266827929,
   630155719818452034493873764102668279295,
   301557198184520344938737641026682792956,
   15571981845203449387376410266827929563]

/-- Day codes for 52 players in groups of 4: player `p` plays on that day in group `N / 13^p % 13`. -/
def T52_4 : List ℕ :=
  [593495075390168198251958278677940877596164712785201042096,
   595048091470669361630329663231923989504770809531833549652,
   615237300517184485549157662433704444316650067238056147880,
   230389028249015895071637292094913318757864921357515379608,
   405825407745745830242147357386124991399381993401961753960,
   97266381711774181769640766324128583286241945734026439592,
   617154972380199161583045602251734544607929798480909169460,
   255318762468206683512180509729304622544501427514604660148,
   82603962722360878546924826671274902512441077382687855744,
   426543525517826219687738386764636694548518509913507579436,
   366601912748819244562324148244780724225016660384122170780,
   234668936624593769354223407448590148132708112563546403488,
   461464216628258195915766856983923773272343479080365064400,
   173262907311569734104409901133575709521525763491834930076,
   310493825431810939090475634850673109440188437209550455280,
   152571791376350999642477093287128194043156707355548647224,
   41509318273967391085349132846855408221390707437828778204]

lemma greatest (v g n : ℕ) (T : List ℕ) (hv : 0 < v) (hm : 0 < v / g) (hT : T.length = n)
    (h : chk v (v / g) g T = true) (hb : ∀ d, d * (g - 1) ≤ v - 1 → d ≤ n) :
    IsGreatest (days v g) n :=
  ⟨hT ▸ chk_sound v g T hm h, fun d hd => hb d (upper v g d hv hd)⟩

set_option maxRecDepth 100000 in
theorem c30 : chk 30 (30 / 3) 3 T30_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c33 : chk 33 (33 / 3) 3 T33_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c36 : chk 36 (36 / 3) 3 T36_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c40 : chk 40 (40 / 4) 4 T40_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c52 : chk 52 (52 / 4) 4 T52_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c25 : chk 25 (25 / 5) 5 T25_5 = true := by decide +kernel

end OMA.P_mse_69325_c2

open OMA.P_mse_69325_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_69325_c2.main := by
  refine ⟨upper, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact greatest 30 3 14 T30_3 (by norm_num) (by norm_num) rfl c30 (fun d h => by omega)
  · exact greatest 33 3 16 T33_3 (by norm_num) (by norm_num) rfl c33 (fun d h => by omega)
  · exact greatest 36 3 17 T36_3 (by norm_num) (by norm_num) rfl c36 (fun d h => by omega)
  · exact greatest 40 4 13 T40_4 (by norm_num) (by norm_num) rfl c40 (fun d h => by omega)
  · exact greatest 52 4 17 T52_4 (by norm_num) (by norm_num) rfl c52 (fun d h => by omega)
  · exact greatest 25 5 6 T25_5 (by norm_num) (by norm_num) rfl c25 (fun d h => by omega)
