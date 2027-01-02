import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2
import Mathlib.Tactic.IntervalCases

-- Step WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2.H2: hypothesis H2 of reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2
-- Credit: @flash631

-- In a connected graph without four-cycles, suppose every induced path
-- has at most seven vertices. Take a nonempty connected induced subgraph A.
-- If every vertex in A has at least three independent neighbors in A,
-- its mean neighborhood independence within A is at most four.
--
-- Counting builds on @xor2k and @akhtyamovpavel,
-- the minimal subgraph idea of @mattdax, and @MrSeizy and @jagong-cmu
-- for the parent path lemmas. See also the public arguments on R3.H3,
-- notes 3468741 and 3469630, both written by @flash631.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/436713

open SimpleGraph Finset
namespace RadThree

section
variable {α : Type}

/-- Two different vertices have at most one common neighbor. -/
def Thin (G : SimpleGraph α) : Prop :=
  ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

def Miss (G : SimpleGraph α) (x y : α) : Prop := ¬ G.Adj x y ∧ x ≠ y

def Choice (G : SimpleGraph α) (A : Finset α) (v : α) (I : Finset α) : Prop :=
  I ⊆ A ∧ (∀ a ∈ I, G.Adj v a) ∧ G.IsIndepSet (I : Set α)

def AtLeast (G : SimpleGraph α) (A : Finset α) (v : α) (n : ℕ) : Prop :=
  ∃ I : Finset α, Choice G A v I ∧ n ≤ I.card

lemma Miss.symm {G : SimpleGraph α} {x y : α} (h : Miss G x y) : Miss G y x :=
  ⟨fun a => h.1 a.symm, h.2.symm⟩

end

section

variable {α : Type} [DecidableEq α]

lemma extend_choice (G : SimpleGraph α) (thin : Thin G) (A : Finset α) (v : α)
    (T : Finset α) (hT : Choice G A v T) (n : ℕ) (hn : AtLeast G A v n) :
    ∃ J : Finset α, Choice G A v J ∧ T ⊆ J ∧ n ≤ J.card := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ, hJn⟩ := hn
    exact ⟨J, hJ, Finset.empty_subset J, hJn⟩
  | @insert a T _ ih =>
    have hTsub : T ⊆ insert a T := fun _ hx => Finset.mem_insert.mpr (Or.inr hx)
    have haT : a ∈ insert a T := by simp
    have hva : G.Adj v a := hT.2.1 a haT
    have hT' : Choice G A v T :=
      ⟨fun _ hx => hT.1 (hTsub hx), fun x hx => hT.2.1 x (hTsub hx),
        by
          intro x hx y hy hxy
          exact hT.2.2 (hTsub hx) (hTsub hy) hxy⟩
    obtain ⟨J, hJ, hTJ, hJn⟩ := ih hT'
    by_cases haJ : a ∈ J
    · refine ⟨J, hJ, ?_, hJn⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact haJ
      · exact hTJ hb
    have htrim : ∃ K : Finset α, K ⊆ J ∧ T ⊆ K ∧
        (∀ b ∈ K, ¬ G.Adj a b) ∧ J.card ≤ K.card + 1 := by
      by_cases hex : ∃ b ∈ J, G.Adj a b
      · obtain ⟨b, hb, hab⟩ := hex
        refine ⟨J.erase b, Finset.erase_subset _ _, ?_, ?_, (Finset.card_erase_add_one hb).ge⟩
        · intro x hx
          refine Finset.mem_erase.mpr ⟨?_, hTJ hx⟩
          intro hxb
          subst x
          have habne : a ≠ b := G.ne_of_adj hab
          exact hT.2.2 haT (hTsub hx) habne hab
        · intro x hx hax
          obtain ⟨hxb, hxJ⟩ := Finset.mem_erase.mp hx
          exact hxb (thin (G.ne_of_adj hva) (hJ.2.1 x hxJ) hax (hJ.2.1 b hb) hab)
      · exact ⟨J, fun _ hx => hx, hTJ, fun b hb hab => hex ⟨b, hb, hab⟩, by omega⟩
    obtain ⟨K, hKJ, hTK, hKa, hJK⟩ := htrim
    have hana : a ∉ K := fun h => haJ (hKJ h)
    refine ⟨insert a K, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hT.1 haT
      · exact hJ.1 (hKJ hx)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hva
      · exact hJ.2.1 x (hKJ hx)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxK
      · rcases Finset.mem_insert.mp hy with rfl | hyK
        · exact (hxy rfl).elim
        · exact hKa y hyK
      · rcases Finset.mem_insert.mp hy with rfl | hyK
        · exact fun h => hKa x hxK h.symm
        · exact hJ.2.2 (hKJ hxK) (hKJ hyK) hxy
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · exact Finset.mem_insert.mpr (Or.inr (hTK hx))
    · rw [Finset.card_insert_of_notMem hana]
      exact hJn.trans hJK

end

section

variable {α : Type} [DecidableEq α]

lemma third (G : SimpleGraph α) (thin : Thin G) (A : Finset α) (v a b : α)
    (h : AtLeast G A v 3) (ha : a ∈ A) (hb : b ∈ A)
    (ea : G.Adj v a) (eb : G.Adj v b) (nab : ¬ G.Adj a b) :
    ∃ w ∈ A, G.Adj v w ∧ Miss G w a ∧ Miss G w b := by
  let T : Finset α := {a, b}
  have hmem (x : α) : x ∈ T ↔ x = a ∨ x = b := by simp [T]
  have hT : Choice G A v T := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases (hmem x).1 hx with rfl | rfl
      · exact ha
      · exact hb
    · intro x hx
      rcases (hmem x).1 hx with rfl | rfl
      · exact ea
      · exact eb
    · intro x hx y hy hxy
      rcases (hmem x).1 hx with rfl | rfl <;> rcases (hmem y).1 hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact nab
      · exact fun hadj => nab hadj.symm
      · exact (hxy rfl).elim
  obtain ⟨J, hJ, hTJ, hJn⟩ := extend_choice G thin A v T hT 3 h
  have hcardT : T.card ≤ 2 := by
    simpa [T] using Finset.card_insert_le a ({b} : Finset α)
  have hw : ∃ w ∈ J, w ∉ T := by
    by_contra he
    have hs : J ⊆ T := by
      intro x hx
      by_contra hxt
      exact he ⟨x, hx, hxt⟩
    have hle := Finset.card_le_card hs
    omega
  obtain ⟨w, hwJ, hwT⟩ := hw
  have haJ : a ∈ J := hTJ ((hmem a).2 (Or.inl rfl))
  have hbJ : b ∈ J := hTJ ((hmem b).2 (Or.inr rfl))
  have hwa : w ≠ a := fun e => hwT ((hmem w).2 (Or.inl e))
  have hwb : w ≠ b := fun e => hwT ((hmem w).2 (Or.inr e))
  exact ⟨w, hJ.1 hwJ, hJ.2.1 w hwJ, ⟨hJ.2.2 hwJ haJ hwa, hwa⟩,
    ⟨hJ.2.2 hwJ hbJ hwb, hwb⟩⟩

end

section

variable {α : Type} [DecidableEq α]

lemma exact_labels (G : SimpleGraph α) (thin : Thin G) (x : α) (v : ℕ → α) (m : ℕ)
    (I : Finset α) (bound : m ≤ I.card) (near : ∀ a ∈ I, G.Adj x a)
    (far : ∀ i, i < m → x ≠ v i)
    (cover : ∀ a ∈ I, ∃ i, i < m ∧ G.Adj a (v i)) :
    I.card = m ∧ ∃ a : ℕ → α, (∀ i, i < m → a i ∈ I) ∧
      (∀ i j, i < m → j < m → (G.Adj (a i) (v j) ↔ i = j)) ∧
      (∀ w ∈ I, ∃ i, i < m ∧ w = a i) := by
  classical
  let f : α → ℕ := fun w => if hw : w ∈ I then Classical.choose (cover w hw) else 0
  have hf (w : α) (hw : w ∈ I) : f w < m ∧ G.Adj w (v (f w)) := by
    simpa only [f, dif_pos hw] using Classical.choose_spec (cover w hw)
  have inj : Set.InjOn f (↑I : Set α) := by
    intro u hu w hw he
    have huI : u ∈ I := hu
    have hwI : w ∈ I := hw
    apply thin (far (f u) (hf u huI).1) (near u huI) (hf u huI).2.symm (near w hwI)
    rw [he]
    exact (hf w hwI).2.symm
  have sub : I.image f ⊆ range m := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hf w hw).1
  have hc : (I.image f).card = I.card := card_image_of_injOn inj
  have image_eq : I.image f = range m := by
    apply eq_of_subset_of_card_le sub
    simpa only [hc, card_range] using bound
  have card_eq : I.card = m := by
    rw [← hc, image_eq, card_range]
  have pre (i : ℕ) (hi : i < m) : ∃ w ∈ I, f w = i := by
    apply mem_image.mp
    rw [image_eq]
    exact mem_range.mpr hi
  let a : ℕ → α := fun i => if hi : i < m then Classical.choose (pre i hi) else x
  have ha (i : ℕ) (hi : i < m) : a i ∈ I ∧ f (a i) = i := by
    simpa only [a, dif_pos hi] using Classical.choose_spec (pre i hi)
  have adj (i : ℕ) (hi : i < m) : G.Adj (a i) (v i) := by
    have h := (hf _ (ha i hi).1).2
    rwa [(ha i hi).2] at h
  refine ⟨card_eq, a, fun i hi => (ha i hi).1, ?_, ?_⟩
  · intro i j hi hj
    constructor
    · intro hij
      have e : a i = a j :=
        thin (far j hj) (near _ (ha i hi).1) hij.symm (near _ (ha j hj).1) (adj j hj).symm
      exact (ha i hi).2.symm.trans ((congrArg f e).trans (ha j hj).2)
    · rintro rfl
      exact adj i hi
  · intro w hw
    have hi := (hf w hw).1
    exact ⟨f w, hi, inj (show w ∈ (↑I : Set α) from hw)
        (show a (f w) ∈ (↑I : Set α) from (ha (f w) hi).1) (ha (f w) hi).2.symm⟩

end

section

variable {α : Type} [DecidableEq α]

lemma forced_labels (G : SimpleGraph α) (thin : Thin G) (A : Finset α)
    (x y : α) (v : ℕ → α) (m : ℕ) (mp : 0 < m)
    (hx : AtLeast G A x m) (hy : y ∈ A) (xy : G.Adj x y) (yv : G.Adj y (v 0))
    (far : ∀ i, i < m → Miss G x (v i))
    (hit : ∀ w ∈ A, G.Adj x w → Miss G w y → ∃ i, i < m ∧ G.Adj w (v i)) :
    ∃ l : ℕ → α, l 0 = y ∧
      (∀ i, i < m → l i ∈ A ∧ G.Adj x (l i) ∧ G.Adj (l i) (v i)) ∧
      (∀ i j, i < m → j < m → i ≠ j → Miss G (l i) (l j) ∧ Miss G (l i) (v j)) := by
  have single : Choice G A x ({y} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact hy
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact xy
    · intro u hu w hw huw
      have h1 : u = y := Finset.mem_singleton.mp hu
      have h2 : w = y := Finset.mem_singleton.mp hw
      exact (huw (h1.trans h2.symm)).elim
  obtain ⟨J, hJ, yJ, bound⟩ := extend_choice G thin A x {y} single m hx
  have hyJ : y ∈ J := yJ (Finset.mem_singleton_self y)
  have cover (w : α) (hw : w ∈ J) : ∃ i, i < m ∧ G.Adj w (v i) := by
    by_cases eq : w = y
    · subst w
      exact ⟨0, mp, yv⟩
    · exact hit w (hJ.1 hw) (hJ.2.1 w hw) ⟨hJ.2.2 hw hyJ eq, eq⟩
  obtain ⟨_, l, hl, hadj, surj⟩ :=
    exact_labels G thin x v m J bound hJ.2.1 (fun i hi => (far i hi).2) cover
  have lzero : l 0 = y := by
    obtain ⟨i, hi, hyl⟩ := surj y hyJ
    have h : G.Adj (l i) (v 0) := by rwa [← hyl]
    have hz := (hadj i 0 hi mp).mp h
    subst i
    exact hyl.symm
  have diagonal (i : ℕ) (hi : i < m) : G.Adj (l i) (v i) :=
    (hadj i i hi hi).mpr rfl
  refine ⟨l, lzero, fun i hi => ⟨hJ.1 (hl i hi), hJ.2.1 _ (hl i hi), diagonal i hi⟩, ?_⟩
  intro i j hi hj hij
  have cross : ¬ G.Adj (l i) (v j) := fun edge => hij ((hadj i j hi hj).mp edge)
  have distinct : l i ≠ l j := by
    intro eq
    apply cross
    rw [eq]
    exact diagonal j hj
  refine ⟨⟨hJ.2.2 (hl i hi) (hl j hj) distinct, distinct⟩, cross, ?_⟩
  intro eq
  apply (far j hj).1
  rw [← eq]
  exact hJ.2.1 _ (hl i hi)

end

section

variable {α : Type} [DecidableEq α] [Fintype α]

lemma no_eight (G : SimpleGraph α) (hp : G.path ≤ 7)
    (a b c d e f g h : α)
    (eab : G.Adj a b) (ebc : G.Adj b c) (ecd : G.Adj c d)
    (ede : G.Adj d e) (eef : G.Adj e f) (efg : G.Adj f g)
    (egh : G.Adj g h) (mac : Miss G a c) (mad : Miss G a d)
    (mae : Miss G a e) (maf : Miss G a f) (mag : Miss G a g)
    (mah : Miss G a h) (mbd : Miss G b d) (mbe : Miss G b e)
    (mbf : Miss G b f) (mbg : Miss G b g) (mbh : Miss G b h)
    (mce : Miss G c e) (mcf : Miss G c f) (mcg : Miss G c g)
    (mch : Miss G c h) (mdf : Miss G d f) (mdg : Miss G d g)
    (mdh : Miss G d h) (meg : Miss G e g) (meh : Miss G e h)
    (mfh : Miss G f h) : False := by
  let v : ℕ → α := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else
    if i = 4 then e else if i = 5 then f else if i = 6 then g else h
  have near (i : ℕ) (hi : i + 1 < 8) : G.Adj (v i) (v (i+1)) := by
    have hib : i ≤ 6 := by omega
    interval_cases i <;> simp [v] <;> assumption
  have far (i j : ℕ) (hj : j < 8) (hij : i + 2 ≤ j) : Miss G (v i) (v j) := by
    have hib : i ≤ 5 := by omega
    interval_cases i <;> interval_cases j <;> first | omega | (simp [v]; assumption)
  exact (by decide : ¬ (8:ℕ) ≤ 7)
    (le_trans (OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.le_path_of_fun' G v 8 near far) hp)

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

-- The labels y,u,v,t,z on the five consecutive vertices a,b,c,d,e are independent.
-- A further neighbor w of a missing y and b forces an eight-vertex path.
lemma two_pivots (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    (x y a b c d e u v t z w : α)
    (eab : G.Adj a b) (eaw : G.Adj a w) (ebc : G.Adj b c)
    (ebu : G.Adj b u) (ecd : G.Adj c d) (ecv : G.Adj c v)
    (ede : G.Adj d e) (edt : G.Adj d t) (eez : G.Adj e z)
    (ext : G.Adj x t) (exu : G.Adj x u) (exv : G.Adj x v)
    (exy : G.Adj x y) (exz : G.Adj x z) (eya : G.Adj y a)
    (mac : Miss G a c) (mad : Miss G a d) (mae : Miss G a e)
    (mat : Miss G a t) (mau : Miss G a u) (mav : Miss G a v)
    (maz : Miss G a z) (mbd : Miss G b d) (mbe : Miss G b e)
    (mbt : Miss G b t) (mbv : Miss G b v) (mbw : Miss G b w)
    (mbz : Miss G b z) (mce : Miss G c e) (mct : Miss G c t)
    (mcu : Miss G c u) (mcz : Miss G c z) (mdu : Miss G d u)
    (mdv : Miss G d v) (met : Miss G e t) (meu : Miss G e u)
    (mev : Miss G e v) (mtz : Miss G t z) (m_ut : Miss G u t)
    (muv : Miss G u v) (muz : Miss G u z) (mvt : Miss G v t)
    (mvz : Miss G v z) (mxa : Miss G x a) (mxb : Miss G x b)
    (mxc : Miss G x c) (mxd : Miss G x d) (mxe : Miss G x e)
    (myb : Miss G y b) (myc : Miss G y c) (myd : Miss G y d)
    (mye : Miss G y e) (myu : Miss G y u) (myw : Miss G y w) : False := by
  have mxw : Miss G x w := by
    refine ⟨fun h => myw.2 (thin mxa.2 exy eya.symm h eaw), ?_⟩
    rintro rfl
    exact mxa.1 eaw.symm
  have mcw : Miss G c w := by
    refine ⟨fun h => mbw.2 (thin mac.2 eab ebc.symm eaw h), ?_⟩
    rintro rfl
    exact mac.1 eaw
  have ndw : d ≠ w := fun h => mad.1 (h.symm ▸ eaw)
  have new' : e ≠ w := fun h => mae.1 (h.symm ▸ eaw)
  have excl {p r s : α} (pw : p ≠ w) (pr : G.Adj p r) (rw : G.Adj r w)
      (ps : G.Adj p s) (rs : r ≠ s) (xs : G.Adj x s) : Miss G s w :=
    ⟨fun sw => rs (thin pw pr rw.symm ps sw.symm), fun h => mxw.1 (h ▸ xs)⟩
  have last (mvw : Miss G v w) (mzw : Miss G z w) : G.Adj e w := by
    by_contra n
    have mew : Miss G e w := ⟨n, new'⟩
    exact no_eight G hp w a b c v x z e
      eaw.symm eab ebc ecv exv.symm exz eez.symm
      mbw.symm mcw.symm mvw.symm mxw.symm mzw.symm mew.symm mac
      mav mxa.symm maz mae mbv mxb.symm mbz
      mbe mxc.symm mcz mce mvz mev.symm mxe
  by_cases edw : G.Adj d w
  · have mvw := excl mcw.2 ecd edw ecv mdv.2 exv
    have ndz : d ≠ z := fun h => mxd.1 (h.symm ▸ exz)
    have mzw := excl new' ede.symm edw eez ndz exz
    have eew := last mvw mzw
    have mtw := excl ndw ede eew edt met.2 ext
    exact no_eight G hp t x v c b a w e
      ext.symm exv ecv.symm ebc.symm eab.symm eaw eew.symm
      mvt.symm mct.symm mbt.symm mat.symm mtw met.symm mxc
      mxb mxa mxw mxe mbv.symm mav.symm mvw
      mev.symm mac.symm mcw mce mbw mbe mae
  have mdw : Miss G d w := ⟨edw, ndw⟩
  by_cases euw : G.Adj u w
  · have mvw := excl mxw.2 exu euw exv muv.2 exv
    have mzw := excl mxw.2 exu euw exz muz.2 exz
    have eew := last mvw mzw
    have mtw := excl ndw ede eew edt met.2 ext
    exact no_eight G hp v x t d e w a b
      exv.symm ext edt.symm ede eew eaw.symm eab
      mvt mdv.symm mev.symm mvw mav.symm mbv.symm mxd
      mxe mxw mxa mxb met.symm mtw mat.symm
      mbt.symm mdw mad.symm mbd.symm mae.symm mbe.symm mbw.symm
  have muw : Miss G u w := ⟨euw, fun h => mxw.1 (h ▸ exu)⟩
  have n : ¬ G.Adj e w := by
    intro eew
    exact no_eight G hp y x u b c d e w
      exy.symm exu ebu.symm ebc ecd ede eew
      myu myb myc myd mye myw mxb
      mxc mxd mxe mxw mcu.symm mdu.symm meu.symm
      muw mbd mbe mbw mce mcw mdw
  have mew : Miss G e w := ⟨n, new'⟩
  have mtw : Miss G t w := by
    refine ⟨?_, fun h => mxw.1 (h ▸ ext)⟩
    intro etw
    exact n (last (excl mxw.2 ext etw exv mvt.2.symm exv) (excl mxw.2 ext etw exz mtz.2 exz))
  exact no_eight G hp w a b u x t d e
    eaw.symm eab ebu exu.symm ext edt.symm ede
    mbw.symm muw.symm mxw.symm mtw.symm mdw.symm mew.symm mau
    mxa.symm mat mad mae mxb.symm mbt mbd
    mbe m_ut mdu.symm meu.symm mxd mxe met.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

lemma no_high_seven (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    (x y a b c d e : α) (hx : AtLeast G univ x 5) (ha : AtLeast G univ a 3)
    (exy : G.Adj x y) (eya : G.Adj y a) (eab : G.Adj a b)
    (ebc : G.Adj b c) (ecd : G.Adj c d) (ede : G.Adj d e)
    (mxa : Miss G x a) (mxb : Miss G x b) (mxc : Miss G x c)
    (mxd : Miss G x d) (mxe : Miss G x e) (myb : Miss G y b)
    (myc : Miss G y c) (myd : Miss G y d) (mye : Miss G y e)
    (mac : Miss G a c) (mad : Miss G a d) (mae : Miss G a e)
    (mbd : Miss G b d) (mbe : Miss G b e) (mce : Miss G c e) : False := by
  let f : ℕ → α := fun i => if i = 0 then a else if i = 1 then b else
    if i = 2 then c else if i = 3 then d else e
  have far (i : ℕ) (h : i < 5) : Miss G x (f i) := by
    interval_cases i <;> simp [f] <;> assumption
  have hit (s : α) (_ : s ∈ (univ : Finset α)) (xs : G.Adj x s) (sy : Miss G s y) :
      ∃ i, i < 5 ∧ G.Adj s (f i) := by
    by_contra n
    have miss (i : ℕ) (hi : i < 5) : Miss G s (f i) :=
      ⟨fun h => n ⟨i, hi, h⟩, fun h => (far i hi).1 (h ▸ xs)⟩
    exact no_eight G hp s x y a b c d e xs.symm exy eya eab ebc ecd ede
      sy (miss 0 (by decide)) (miss 1 (by decide)) (miss 2 (by decide))
      (miss 3 (by decide)) (miss 4 (by decide))
      mxa mxb mxc mxd mxe myb myc myd mye mac mad mae mbd mbe mce
  obtain ⟨l,eq,hl,sep⟩ := forced_labels G thin univ x y f 5 (by decide)
    hx (mem_univ y) exy eya far hit
  obtain ⟨w,_,eaw,mwy,mwb⟩ := third G thin univ a y b ha (mem_univ y) (mem_univ b)
    eya.symm eab myb.1
  have myu : Miss G y (l 1) := eq ▸ (sep 0 1 (by decide) (by decide) (by decide)).1
  exact two_pivots G thin hp x y a b c d e (l 1) (l 2) (l 3) (l 4) w
    eab eaw
    ebc (hl 1 (by decide)).2.2.symm
    ecd (hl 2 (by decide)).2.2.symm
    ede (hl 3 (by decide)).2.2.symm
    (hl 4 (by decide)).2.2.symm (hl 3 (by decide)).2.1
    (hl 1 (by decide)).2.1 (hl 2 (by decide)).2.1
    exy (hl 4 (by decide)).2.1
    eya mac
    mad mae
    (sep 3 0 (by decide) (by decide) (by decide)).2.symm (sep 1 0 (by decide) (by decide) (by decide)).2.symm
    (sep 2 0 (by decide) (by decide) (by decide)).2.symm (sep 4 0 (by decide) (by decide) (by decide)).2.symm
    mbd mbe
    (sep 3 1 (by decide) (by decide) (by decide)).2.symm (sep 2 1 (by decide) (by decide) (by decide)).2.symm
    mwb.symm (sep 4 1 (by decide) (by decide) (by decide)).2.symm
    mce (sep 3 2 (by decide) (by decide) (by decide)).2.symm
    (sep 1 2 (by decide) (by decide) (by decide)).2.symm (sep 4 2 (by decide) (by decide) (by decide)).2.symm
    (sep 1 3 (by decide) (by decide) (by decide)).2.symm (sep 2 3 (by decide) (by decide) (by decide)).2.symm
    (sep 3 4 (by decide) (by decide) (by decide)).2.symm (sep 1 4 (by decide) (by decide) (by decide)).2.symm
    (sep 2 4 (by decide) (by decide) (by decide)).2.symm (sep 3 4 (by decide) (by decide) (by decide)).1
    (sep 1 3 (by decide) (by decide) (by decide)).1 (sep 1 2 (by decide) (by decide) (by decide)).1
    (sep 1 4 (by decide) (by decide) (by decide)).1 (sep 2 3 (by decide) (by decide) (by decide)).1
    (sep 2 4 (by decide) (by decide) (by decide)).1 mxa
    mxb mxc
    mxd mxe
    myb myc
    myd mye
    myu mwy.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

structure Arm (G : SimpleGraph α) (x y a b c d : α) : Prop where
  exy : G.Adj x y
  eya : G.Adj y a
  eab : G.Adj a b
  ebc : G.Adj b c
  ecd : G.Adj c d
  mxa : Miss G x a
  mxb : Miss G x b
  mxc : Miss G x c
  mxd : Miss G x d
  myb : Miss G y b
  myc : Miss G y c
  myd : Miss G y d
  mac : Miss G a c
  mad : Miss G a d
  mbd : Miss G b d

structure Spare (G : SimpleGraph α) (x y a b c d z : α) : Prop where
  ezx : G.Adj z x
  mzy : Miss G z y
  mza : Miss G z a
  mzb : Miss G z b
  mzc : Miss G z c
  mzd : Miss G z d

-- Every choice other than x at a spare hits one of the last three places.
-- A high y reduces this to the last two.
lemma last_contacts (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    {x y a b c d z : α} (arm : Arm G x y a b c d) (spare : Spare G x y a b c d z)
    (hx : AtLeast G univ x 5)
    (hz : AtLeast G univ z 3) (w : α) (hw : AtLeast G univ w 3)
    (ezw : G.Adj z w) (mwx : Miss G w x) :
    (G.Adj w b ∧ ¬ AtLeast G univ y 5) ∨ (G.Adj w c ∨ G.Adj w d) := by
  obtain ⟨exy,eya,eab,ebc,ecd,mxa,mxb,mxc,mxd,myb,myc,myd,mac,mad,mbd⟩ := arm
  obtain ⟨ezx,mzy,mza,mzb,mzc,mzd⟩ := spare
  have mwy : Miss G w y := by
    refine ⟨fun e => mzy.2 (thin mwx.2 ezw.symm ezx.symm e exy), ?_⟩
    exact fun h => mzy.1 (h ▸ ezw)
  by_cases h : G.Adj w c ∨ G.Adj w d
  · exact Or.inr h
  have mwc : Miss G w c := ⟨fun e => h (Or.inl e), fun e => mzc.1 (e ▸ ezw)⟩
  have mwd : Miss G w d := ⟨fun e => h (Or.inr e), fun e => mzd.1 (e ▸ ezw)⟩
  have ewb : G.Adj w b := by
    by_contra n
    have mwb : Miss G w b := ⟨n,fun e => mzb.1 (e ▸ ezw)⟩
    by_cases ewa : G.Adj w a
    · exact no_high_seven G thin hp x z w a b c d hx hw
        ezx.symm ezw ewa eab ebc ecd
        mwx.symm mxa mxb mxc mxd mza
        mzb mzc mzd mwb mwc mwd
        mac mad mbd
    have mwa : Miss G w a := ⟨ewa,fun e => mza.1 (e ▸ ezw)⟩
    exact no_eight G hp w z x y a b c d
      ezw.symm ezx exy eya eab ebc
      ecd mwx mwy mwa mwb mwc
      mwd mzy mza mzb mzc mzd
      mxa mxb mxc mxd myb myc
      myd mac mad mbd
  refine Or.inl ⟨ewb, fun hy => ?_⟩
  exact no_high_seven G thin hp y x z w b c d hy hz
    exy.symm ezx.symm ezw ewb ebc ecd
    mzy.symm mwy.symm myb myc myd mwx.symm
    mxb mxc mxd mzb mzc mzd
    mwc mwd mbd

-- Two different independent choices cannot hit c and d separately.
lemma no_separate (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    {x y a b c d z : α} (arm : Arm G x y a b c d) (spare : Spare G x y a b c d z)
    (hx : AtLeast G univ x 5)
    {p q : α} (hp' : AtLeast G univ p 3) (ha : AtLeast G univ a 3)
    (ezp : G.Adj z p) (ezq : G.Adj z q) (mxp : Miss G x p)
    (mxq : Miss G x q) (mqp : Miss G q p)
    (epd : G.Adj p d) (eqc : G.Adj q c) : False := by
  obtain ⟨exy,eya,eab,ebc,ecd,mxa,mxb,mxc,mxd,myb,myc,myd,mac,mad,mbd⟩ := arm
  obtain ⟨ezx,mzy,mza,mzb,mzc,mzd⟩ := spare
  have mpc : Miss G p c :=
    ⟨fun e => mqp.2 (thin mzc.2 ezq eqc.symm ezp e.symm),fun e => mzc.1 (e ▸ ezp)⟩
  have mqd : Miss G q d :=
    ⟨fun e => mqp.2 (thin mzd.2 ezq e.symm ezp epd.symm),fun e => mzd.1 (e ▸ ezq)⟩
  have mpb : Miss G p b :=
    ⟨fun e => mpc.2 (thin mbd.2 e.symm epd.symm ebc ecd.symm),fun e => mzb.1 (e ▸ ezp)⟩
  have mqa : Miss G q a :=
    ⟨fun e => mzb.1 ((thin mac.2 e.symm eqc.symm eab ebc.symm) ▸ ezq),
      fun e => mza.1 (e ▸ ezq)⟩
  have mpy : Miss G p y :=
    ⟨fun e => mzy.2 (thin mxp.2 ezx.symm ezp.symm exy e),fun e => mzy.1 (e ▸ ezp)⟩
  have mqy : Miss G q y :=
    ⟨fun e => mzy.2 (thin mxq.2 ezx.symm ezq.symm exy e),fun e => mzy.1 (e ▸ ezq)⟩
  have epa : G.Adj p a := by
    by_contra n
    have mpa : Miss G p a := ⟨n,fun e => mza.1 (e ▸ ezp)⟩
    exact no_high_seven G thin hp x z p d c b a hx hp'
      ezx.symm ezp epd ecd.symm ebc.symm eab.symm
      mxp mxd mxc mxb mxa mzd
      mzc mzb mza mpc mpb mpa
      mbd.symm mad.symm mac.symm
  exact no_high_seven G thin hp x y a p d c q hx ha
    exy eya epa.symm epd ecd.symm eqc.symm
    mxa mxp mxd mxc mxq mpy.symm
    myd myc mqy.symm mad mac mqa.symm
    mpc mqp.symm mqd.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

lemma spare_bounds (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    {x y a b c d z : α} (arm : Arm G x y a b c d) (spare : Spare G x y a b c d z)
    (hx : AtLeast G univ x 5)
    {A : Finset α} (low : ∀ v ∈ A, AtLeast G univ v 3)
    (mx : x ∈ A) (ma : a ∈ A)
    (n : ℕ) (hn : 3 ≤ n) (hz : AtLeast G A z n) :
    n ≤ 3 ∧ ¬ AtLeast G univ y 5 := by
  classical
  have single : Choice G A z ({x} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact mx
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact spare.ezx
    · intro u hu w hw huw
      have eu : u = x := Finset.mem_singleton.mp hu
      have ew : w = x := Finset.mem_singleton.mp hw
      exact (huw (eu.trans ew.symm)).elim
  have hz3 : AtLeast G univ z 3 := by
    obtain ⟨I, hI, cardI⟩ := hz
    exact ⟨I, ⟨fun _ _ => Finset.mem_univ _, hI.2⟩, hn.trans cardI⟩
  obtain ⟨J, hJ, includeX, cardJ⟩ := extend_choice G thin A z {x} single n hz
  have hxJ : x ∈ J := includeX (Finset.mem_singleton_self x)
  let S := J.erase x
  have eraseCard : S.card + 1 = J.card := Finset.card_erase_add_one hxJ
  have inJ {p : α} (hpS : p ∈ S) : p ∈ J := (Finset.mem_erase.mp hpS).2
  have adjZ {p : α} (hpS : p ∈ S) : G.Adj z p := hJ.2.1 p (inJ hpS)
  have lowS {p : α} (hpS : p ∈ S) : AtLeast G univ p 3 := low p (hJ.1 (inJ hpS))
  have missX {p : α} (hpS : p ∈ S) : Miss G x p :=
    have ne : x ≠ p := (Finset.mem_erase.mp hpS).1.symm
    ⟨hJ.2.2 hxJ (inJ hpS) ne, ne⟩
  have contacts {p : α} (hpS : p ∈ S) :
      (G.Adj p b ∧ ¬ AtLeast G univ y 5) ∨ (G.Adj p c ∨ G.Adj p d) :=
    last_contacts G thin hp arm spare hx hz3 p (lowS hpS) (adjZ hpS) (missX hpS).symm
  have same {v p q : α} (hzv : z ≠ v) (hpS : p ∈ S) (hqS : q ∈ S)
      (epv : G.Adj p v) (eqv : G.Adj q v) : p = q :=
    thin hzv (adjZ hpS) epv.symm (adjZ hqS) eqv.symm
  have separate {p q : α} (hpS : p ∈ S) (hqS : q ∈ S)
      (epd : G.Adj p d) (eqc : G.Adj q c) : p = q := by
    by_contra ne
    have hqp : q ≠ p := fun e => ne e.symm
    exact no_separate G thin hp arm spare hx (lowS hpS) (low a ma)
      (adjZ hpS) (adjZ hqS) (missX hpS) (missX hqS)
      ⟨hJ.2.2 (inJ hqS) (inJ hpS) hqp, hqp⟩ epd eqc
  let B := S.filter (fun p => G.Adj p b)
  let C := S.filter (fun p => G.Adj p c ∨ G.Adj p d)
  have smallB : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hpB q hqB
    obtain ⟨hpS, epb⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hqS, eqb⟩ := Finset.mem_filter.mp hqB
    exact same spare.mzb.2 hpS hqS epb eqb
  have smallC : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hpC q hqC
    obtain ⟨hpS, ep⟩ := Finset.mem_filter.mp hpC
    obtain ⟨hqS, eq⟩ := Finset.mem_filter.mp hqC
    rcases ep with epc | epd
    · rcases eq with eqc | eqd
      · exact same spare.mzc.2 hpS hqS epc eqc
      · exact (separate hqS hpS eqd epc).symm
    · rcases eq with eqc | eqd
      · exact separate hpS hqS epd eqc
      · exact same spare.mzd.2 hpS hqS epd eqd
  have cover : S ⊆ B ∪ C := by
    intro p hpS
    rcases contacts hpS with ⟨epb, _⟩ | ep
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpS, epb⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpS, ep⟩))
  have total : S.card ≤ B.card + C.card :=
    (Finset.card_le_card cover).trans (Finset.card_union_le B C)
  refine ⟨by omega, ?_⟩
  intro highY
  have coverC : S ⊆ C := by
    intro p hpS
    rcases contacts hpS with ⟨_, notHighY⟩ | ep
    · exact (notHighY highY).elim
    · exact Finset.mem_filter.mpr ⟨hpS, ep⟩
  have totalC : S.card ≤ C.card := Finset.card_le_card coverC
  omega

end

section

variable {α : Type} [DecidableEq α]

lemma closed_split (G : SimpleGraph α) (U D : Finset α) (sub : D ⊆ U) :
    ∃ C : Finset α, D ⊆ C ∧ C ⊆ U ∧
      (∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C) ∧
      (∀ a ∈ U \ C, ∀ b ∈ U, G.Adj a b → b ∈ U \ C) ∧
      (∀ T : Finset α, T ⊆ C \ D → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ C \ D, G.Adj a b → b ∈ T) → ∃ a ∈ D, ∃ b ∈ T, G.Adj a b) := by
  classical
  let F : Finset (Finset α) := U.powerset.filter (fun C =>
    D ⊆ C ∧ ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
  have hU : U ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨Subset.rfl, sub, fun _ _ _ hb _ => hb⟩
  obtain ⟨C, hCF, hmin⟩ := Finset.exists_min_image F Finset.card ⟨U, hU⟩
  have hC : C ⊆ U ∧ D ⊆ C ∧ ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C := by
    simpa only [F, mem_filter, mem_powerset] using hCF
  refine ⟨C, hC.2.1, hC.1, hC.2.2, ?_, ?_⟩
  · intro a ha b hb hab
    refine mem_sdiff.mpr ⟨hb, ?_⟩
    intro hbC
    have haC := hC.2.2 b hbC a (mem_sdiff.mp ha).1 hab.symm
    exact (mem_sdiff.mp ha).2 haC
  · intro T hTC hT hclosed
    by_contra hcontact
    have hno : ∀ a ∈ D, ∀ b ∈ T, ¬ G.Adj a b := by
      simpa only [not_exists, not_and] using hcontact
    have hDC : D ⊆ C \ T := by
      intro a ha
      refine mem_sdiff.mpr ⟨hC.2.1 ha, ?_⟩
      intro haT
      exact (mem_sdiff.mp (hTC haT)).2 ha
    have hsmaller : C \ T ∈ F := by
      simp only [F, mem_filter, mem_powerset]
      refine ⟨fun a ha => hC.1 (mem_sdiff.mp ha).1, hDC, ?_⟩
      intro a ha b hb hab
      have haC := (mem_sdiff.mp ha).1
      have haT := (mem_sdiff.mp ha).2
      have hbC := hC.2.2 a haC b hb hab
      refine mem_sdiff.mpr ⟨hbC, ?_⟩
      intro hbT
      have haD : a ∉ D := by
        intro haD
        exact hno a haD b hbT hab
      have haT' := hclosed b hbT a (mem_sdiff.mpr ⟨haC, haD⟩) hab.symm
      exact haT haT'
    have hproper : C \ T ⊂ C := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨sdiff_subset, ?_⟩
      intro heq
      obtain ⟨a, haT⟩ := hT
      have haC := (mem_sdiff.mp (hTC haT)).1
      have : a ∈ C \ T := by
        rw [heq]
        exact haC
      exact (mem_sdiff.mp this).2 haT
    have := hmin (C \ T) hsmaller
    have := Finset.card_lt_card hproper
    omega

end

section

variable {α : Type} [DecidableEq α]

lemma finish_scores (w : α → ℕ) (x : α) (S U Z H : Finset α)
    (bad : 4 * (1 + S.card + U.card) < w x + (∑ v ∈ S, w v) + ∑ v ∈ U, w v)
    (zs : Z ⊆ S) (many : w x ≤ Z.card + 4) (low : ∀ z ∈ Z, w z ≤ 3)
    (high : ∀ v, v ∈ H ↔ v ∈ S ∧ 5 ≤ w v) (few : H.card ≤ 3)
    (bound : (∑ v ∈ U, w v) ≤ 4 * U.card)
    (loss : ∀ i ∈ H, (∑ v ∈ U, w v) + 3 * w i ≤ 4 * U.card + 3) :
    False := by
  classical
  let D := 4 * U.card - ∑ v ∈ U, w v
  have hD : D + (∑ v ∈ U, w v) = 4 * U.card := by
    dsimp [D]
    omega
  have hsH : H ⊆ S := by
    intro v hv
    exact ((high v).mp hv).1
  have hzfilter : S.filter (fun v => v ∈ Z) = Z := by
    ext v
    simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · intro hv
      exact ⟨zs hv, hv⟩
  have hhfilter : S.filter (fun v => v ∈ H) = H := by
    ext v
    simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · intro hv
      exact ⟨hsH hv, hv⟩
  have hpoint : ∀ v ∈ S, 3 * w v + (if v ∈ Z then 3 else 0) ≤
      12 + (if v ∈ H then D else 0) := by
    intro v hv
    by_cases hz : v ∈ Z
    · have hl := low v hz
      have hn : v ∉ H := by
        intro h
        have hh := ((high v).mp h).2
        omega
      simp only [hz, hn, if_true, if_false]
      omega
    · by_cases hh : v ∈ H
      · have hl := loss v hh
        simp only [hz, hh, if_true, if_false]
        omega
      · have hl : w v < 5 := by
          by_contra hn
          have : v ∈ H := (high v).mpr ⟨hv, by omega⟩
          exact hh this
        simp only [hz, hh, if_false]
        omega
  have hsum := Finset.sum_le_sum hpoint
  have hzsum : (∑ v ∈ S, (if v ∈ Z then 3 else 0)) = 3 * Z.card := by
    rw [← Finset.sum_filter]
    rw [hzfilter]
    simp [Nat.mul_comm]
  have hhsum : (∑ v ∈ S, (if v ∈ H then D else 0)) = H.card * D := by
    rw [← Finset.sum_filter]
    rw [hhfilter]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzsum, hhsum] at hsum
  simp [← Finset.mul_sum] at hsum
  have hfew : H.card * D ≤ 3 * D := Nat.mul_le_mul_right D few
  omega

end

section
variable {α : Type} [DecidableEq α]

structure Partition (G : SimpleGraph α) (A : Finset α) (x : α)
    (S U : Finset α) : Prop where
  root : x ∈ A
  near : ∀ v, v ∈ S ↔ v ∈ A ∧ G.Adj x v
  far : ∀ v, v ∈ U ↔ v ∈ A ∧ Miss G x v

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma Partition.parts (p : Partition G A x S U) (v : α) (m : v ∈ A) :
    v = x ∨ v ∈ S ∨ v ∈ U := by
  by_cases h : v = x
  · exact .inl h
  by_cases e : G.Adj x v
  · exact .inr (.inl ((p.near v).2 ⟨m,e⟩))
  exact .inr (.inr ((p.far v).2 ⟨m,e,Ne.symm h⟩))

lemma Partition.totals (p : Partition G A x S U) (w : α → ℕ) :
    A.card = 1 + S.card + U.card ∧ (∑ v ∈ A, w v) = w x + (∑ v ∈ S, w v) + ∑ v ∈ U, w v := by
  have sep : Disjoint S U := disjoint_left.mpr fun v vs vu =>
    ((p.far v).1 vu).2.1 ((p.near v).1 vs).2
  have no : x ∉ S ∪ U := by
    intro m
    rcases mem_union.mp m with m | m
    · exact ((p.near x).1 m).2.ne rfl
    · exact ((p.far x).1 m).2.2 rfl
  have cover : A = insert x (S ∪ U) := by
    ext v
    rw [mem_insert,mem_union]
    refine ⟨p.parts v, ?_⟩
    rintro (rfl|vs|vu)
    · exact p.root
    · exact ((p.near v).1 vs).1
    · exact ((p.far v).1 vu).1
  rw [cover,card_insert_of_notMem no,card_union_of_disjoint sep,
    sum_insert no,sum_union sep]
  omega

variable [Fintype α]

structure Setting (G : SimpleGraph α) (A : Finset α) (I : α → Finset α) : Prop where
  conn : G.Connected
  thin : Thin G
  path : G.path ≤ 7
  choices : (∀ v, ∀ u ∈ I v, G.Adj v u) ∧ ∀ v, G.IsIndepSet (I v : Set α)
  inside : ∀ v, I v ⊆ A
  floorI : ∀ v ∈ A, 3 ≤ (I v).card
  closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
    (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T

lemma Setting.global (t : Setting G A I) {v : α} {n : ℕ} (h : n ≤ (I v).card) :
    AtLeast G univ v n :=
  ⟨I v, ⟨subset_univ _,t.choices.1 v,t.choices.2 v⟩, h⟩

lemma Setting.low (t : Setting G A I) (v : α) (hv : v ∈ A) :
    AtLeast G univ v 3 := t.global (t.floorI v hv)

lemma Setting.local_choice (t : Setting G A I) (v : α) : AtLeast G A v (I v).card :=
  ⟨I v, ⟨t.inside v,t.choices.1 v,t.choices.2 v⟩, le_rfl⟩

end

section
variable {α : Type}

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma contact_card [DecidableRel G.Adj] (thin : Thin G) (T : Finset α)
    (near : ∀ u ∈ T, G.Adj x u) {v : α} (neq : x ≠ v) :
    (T.filter (fun u => G.Adj u v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu w hw
  obtain ⟨huT, euv⟩ := Finset.mem_filter.mp hu
  obtain ⟨hwT, ewv⟩ := Finset.mem_filter.mp hw
  exact thin neq (near u huT) euv.symm (near w hwT) ewv.symm

variable [DecidableEq α] [Fintype α]

lemma arm_spares (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {y a b c d : α} (ys : y ∈ S) (ma : a ∈ A) (arm : Arm G x y a b c d) :
    (I y).card ≤ 4 ∧ ∃ Z : Finset α, Z ⊆ S ∧ (I x).card ≤ Z.card + 4 ∧
      ∀ z ∈ Z, (I z).card ≤ 3 := by
  classical
  have yA := ((p.near y).mp ys).1
  have single : Choice G A x ({y} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact yA
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact arm.exy
    · intro u hu w hw ne
      exact (ne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim
  obtain ⟨J, hJ, subJ, cardJ⟩ :=
    extend_choice G t.thin A x {y} single (I x).card (t.local_choice x)
  have hyJ : y ∈ J := subJ (Finset.mem_singleton_self y)
  let F (v : α) := J.filter (fun u => G.Adj u v)
  let Z := J.filter (fun z => ¬ (G.Adj z a ∨ G.Adj z b ∨ G.Adj z c ∨ G.Adj z d))
  have cover : J ⊆ Z ∪ ((F a ∪ F b) ∪ (F c ∪ F d)) := by
    intro z hz
    simp only [Finset.mem_union, F, Z, Finset.mem_filter, hz, true_and]
    tauto
  have bound : (I x).card ≤ Z.card + 4 := by
    have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have outer := Finset.card_union_le (F a ∪ F b) (F c ∪ F d)
    have ab := Finset.card_union_le (F a) (F b)
    have cd := Finset.card_union_le (F c) (F d)
    have ca : (F a).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxa.2
    have cb : (F b).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxb.2
    have cc : (F c).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxc.2
    have cd' : (F d).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxd.2
    omega
  have spareBound (z : α) (hz : z ∈ Z) : (I z).card ≤ 3 ∧ ¬ AtLeast G univ y 5 := by
    obtain ⟨hzJ, no⟩ := Finset.mem_filter.mp hz
    have ez := hJ.2.1 z hzJ
    have different {v : α} (miss : Miss G x v) : z ≠ v :=
      fun eq => miss.1 (eq ▸ ez)
    have ney : z ≠ y := fun eq => no (Or.inl (eq.symm ▸ arm.eya))
    have sp : Spare G x y a b c d z :=
      ⟨ez.symm, ⟨hJ.2.2 hzJ hyJ ney, ney⟩,
        ⟨fun e => no (Or.inl e), different arm.mxa⟩,
        ⟨fun e => no (Or.inr (Or.inl e)), different arm.mxb⟩,
        ⟨fun e => no (Or.inr (Or.inr (Or.inl e))), different arm.mxc⟩,
        ⟨fun e => no (Or.inr (Or.inr (Or.inr e))), different arm.mxd⟩⟩
    exact spare_bounds G t.thin t.path arm sp (t.global hx) t.low p.root ma
      (I z).card (t.floorI z (hJ.1 hzJ)) (t.local_choice z)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  refine ⟨?_, Z, ?_, bound, fun w hw => (spareBound w hw).1⟩
  · by_contra h
    exact (spareBound z hz).2 (t.global (show 5 ≤ (I y).card by omega))
  · intro w hw
    have hwJ : w ∈ J := (Finset.mem_filter.mp hw).1
    exact (p.near w).mpr ⟨hJ.1 hwJ, hJ.2.1 w hwJ⟩

lemma few_high (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {y a b c d : α} (ys : y ∈ S) (ma : a ∈ A) (md : d ∈ A) (arm : Arm G x y a b c d)
    (H : Finset α) (high : ∀ v, v ∈ H ↔ v ∈ S ∧ 5 ≤ (I v).card) :
    H.card ≤ 3 := by
  classical
  have lowY := (arm_spares t p hx ys ma arm).1
  have contact (i : α) (hi : i ∈ H) : G.Adj i y ∨ G.Adj i b ∨ G.Adj i c := by
    obtain ⟨his, highI⟩ := (high i).mp hi
    obtain ⟨mi, exi⟩ := (p.near i).mp his
    by_contra no
    have niy : i ≠ y := by
      intro eq
      subst i
      omega
    have different {v : α} (miss : Miss G x v) : i ≠ v :=
      fun eq => miss.1 (eq ▸ exi)
    have mia : Miss G i a :=
      ⟨fun e => niy (t.thin arm.mxa.2 exi e.symm arm.exy arm.eya.symm), different arm.mxa⟩
    have mib : Miss G i b := ⟨fun e => no (Or.inr (Or.inl e)), different arm.mxb⟩
    have mic : Miss G i c := ⟨fun e => no (Or.inr (Or.inr e)), different arm.mxc⟩
    by_cases eid : G.Adj i d
    · have reversed : Arm G x i d c b a :=
        ⟨exi, eid, arm.ecd.symm, arm.ebc.symm, arm.eab.symm,
          arm.mxd, arm.mxc, arm.mxb, arm.mxa, mic, mib, mia,
          arm.mbd.symm, arm.mad.symm, arm.mac.symm⟩
      have lowI := (arm_spares t p hx his md reversed).1
      omega
    · have sp : Spare G x y a b c d i :=
        ⟨exi.symm, ⟨fun e => no (Or.inl e), niy⟩, mia, mib, mic, ⟨eid, different arm.mxd⟩⟩
      have lowI := (spare_bounds G t.thin t.path arm sp (t.global hx) t.low p.root ma
        (I i).card (t.floorI i mi) (t.local_choice i)).1
      omega
  let F (v : α) := H.filter (fun u => G.Adj u v)
  have cover : H ⊆ F y ∪ (F b ∪ F c) := by
    intro i hi
    simpa only [Finset.mem_union, F, Finset.mem_filter, hi, true_and] using contact i hi
  have nearH (i : α) (hi : i ∈ H) : G.Adj x i := ((p.near i).mp ((high i).mp hi).1).2
  have smallY : (F y).card ≤ 1 := contact_card t.thin H nearH arm.exy.ne
  have smallB : (F b).card ≤ 1 := contact_card t.thin H nearH arm.mxb.2
  have smallC : (F c).card ≤ 1 := contact_card t.thin H nearH arm.mxc.2
  have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have bc := Finset.card_union_le (F b) (F c)
  omega

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma outside (p : Partition G A x S U) (t : Setting G A I) {V : Finset α}
    (vu : V ⊆ U) (vc : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
    (∀ v ∈ V, I v ⊆ V ∪ S) ∧
    (∀ T : Finset α, T ⊆ V → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ V, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
  classical
  constructor
  · intro v hv a ha
    have va := t.choices.1 v a ha
    rcases p.parts a (t.inside v ha) with rfl | haS | haU
    · exact False.elim (((p.far v).1 (vu hv)).2.1 va.symm)
    · exact mem_union.mpr (Or.inr haS)
    · exact mem_union.mpr (Or.inl (vc v hv a haU va))
  · intro T hTV hn hc
    by_contra hno
    have hnone : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b := by
      simpa only [not_exists, not_and] using hno
    have hTA : T ⊆ A := fun v hv => ((p.far v).1 (vu (hTV hv))).1
    have hclose : ∀ a ∈ T, ∀ b ∈ A, G.Adj a b → b ∈ T := by
      intro a ha b hb hab
      rcases p.parts b hb with rfl | hbS | hbU
      · exact False.elim (((p.far a).1 (vu (hTV ha))).2.1 hab.symm)
      · exact False.elim (hnone b hbS a ha hab.symm)
      · exact hc a ha b (vc a (hTV ha) b hbU hab) hab
    have hxT := t.closed T hTA hn hclose p.root
    exact ((p.far x).1 (vu (hTV hxT))).2.2 rfl
lemma near_count (p : Partition G A x S U) (t : Setting G A I) [DecidableRel G.Adj] :
    (I x).card ≤ S.card ∧ (∑ v ∈ S, (I v).card) ≤ S.card + U.card ∧
    ∀ y ∈ S, (I y).card ≤ 1 + (U.filter (G.Adj y)).card := by
  classical
  have hxU : x ∉ U := fun hx => ((p.far x).1 hx).2.2 rfl
  have hxS : I x ⊆ S := by
    intro a ha
    exact (p.near a).2 ⟨t.inside x ha, t.choices.1 x a ha⟩
  have hone : ∀ y ∈ S, (I y ∩ (A \ U)).card ≤ 1 := by
    intro y hy
    apply localOne G I t.thin t.choices ((p.near y).1 hy).2
    intro a ha hya
    have haA := (mem_sdiff.mp ha).1
    have haU := (mem_sdiff.mp ha).2
    rcases p.parts a haA with rfl | haS | haU'
    · exact Or.inl rfl
    · exact Or.inr ((p.near a).1 haS).2
    · exact False.elim (haU haU')
  have hsplit : ∀ y, (I y).card ≤ (I y ∩ (A \ U)).card + (I y ∩ U).card := by
    intro y
    have hsub : I y ⊆ (I y ∩ (A \ U)) ∪ (I y ∩ U) := by
      intro a ha
      by_cases h : a ∈ U
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨ha, h⟩))
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha, mem_sdiff.mpr ⟨t.inside y ha, h⟩⟩))
    exact le_trans (card_le_card hsub) (card_union_le _ _)
  have hinter : ∀ y, (I y ∩ U).card ≤ (U.filter (G.Adj y)).card := by
    intro y
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_inter.mp ha).2, t.choices.1 y a (mem_inter.mp ha).1⟩
  have hin := incoming G I t.thin t.choices (fun y hy => ((p.near y).1 hy).2) hxU
  refine ⟨card_le_card hxS, ?_, ?_⟩
  · calc
      (∑ v ∈ S, (I v).card) ≤ ∑ v ∈ S, ((I v ∩ (A \ U)).card + (I v ∩ U).card) :=
        sum_le_sum (fun y _ => hsplit y)
      _ = (∑ v ∈ S, (I v ∩ (A \ U)).card) + ∑ v ∈ S, (I v ∩ U).card := sum_add_distrib
      _ ≤ S.card + U.card := by
        have hsum : (∑ v ∈ S, (I v ∩ (A \ U)).card) ≤ S.card := by
          calc
            _ ≤ ∑ _v ∈ S, 1 := sum_le_sum hone
            _ = _ := by simp
        exact Nat.add_le_add hsum hin
  · intro y hy
    exact le_trans (hsplit y) (Nat.add_le_add (hone y hy) (hinter y))

end

section
variable {α : Type}

open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

structure Route (G : SimpleGraph α) (x : α) (S U : Finset α) (f : ℕ → α) (n : ℕ) : Prop where
  edge : ∀ i, i + 1 < n → G.Adj (f i) (f (i+1))
  skip : ∀ i j, j < n → i + 2 ≤ j → Miss G (f i) (f j)
  src : f 0 = x
  first : f 1 ∈ S
  later : ∀ i, 2 ≤ i → i < n → f i ∈ U

variable {f : ℕ → α} {n : ℕ}


lemma Route.arm (r : Route G x S U f n) (h : 6 ≤ n) :
    Arm G x (f 1) (f 2) (f 3) (f 4) (f 5) := by
  rw [← r.src]
  exact ⟨(r.edge 0 (by omega)),
    (r.edge 1 (by omega)), (r.edge 2 (by omega)),
    (r.edge 3 (by omega)), (r.edge 4 (by omega)),
    (r.skip 0 2 (by omega) (by decide)), (r.skip 0 3 (by omega) (by decide)),
    (r.skip 0 4 (by omega) (by decide)), (r.skip 0 5 (by omega) (by decide)),
    (r.skip 1 3 (by omega) (by decide)), (r.skip 1 4 (by omega) (by decide)),
    (r.skip 1 5 (by omega) (by decide)), (r.skip 2 4 (by omega) (by decide)),
    (r.skip 2 5 (by omega) (by decide)), (r.skip 3 5 (by omega) (by decide))⟩

variable [DecidableEq α] [Fintype α]

lemma Route.six (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    (r : Route G x S U f n) : n ≤ 6 := by
  by_contra! h
  have ha := t.low (f 2) (((p.far _).1 (r.later 2 (by decide) (by omega))).1)
  have hx' : AtLeast G univ (f 0) 5 := by
    rw [r.src]
    exact t.global hx
  exact no_high_seven G t.thin t.path (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) hx' ha
    (r.edge 0 (by omega)) (r.edge 1 (by omega))
    (r.edge 2 (by omega)) (r.edge 3 (by omega))
    (r.edge 4 (by omega)) (r.edge 5 (by omega))
    (r.skip 0 2 (by omega) (by decide)) (r.skip 0 3 (by omega) (by decide))
    (r.skip 0 4 (by omega) (by decide)) (r.skip 0 5 (by omega) (by decide))
    (r.skip 0 6 (by omega) (by decide)) (r.skip 1 3 (by omega) (by decide))
    (r.skip 1 4 (by omega) (by decide)) (r.skip 1 5 (by omega) (by decide))
    (r.skip 1 6 (by omega) (by decide)) (r.skip 2 4 (by omega) (by decide))
    (r.skip 2 5 (by omega) (by decide)) (r.skip 2 6 (by omega) (by decide))
    (r.skip 3 5 (by omega) (by decide)) (r.skip 3 6 (by omega) (by decide))
    (r.skip 4 6 (by omega) (by decide))

lemma route_score (t : Setting G A I) [DecidableRel G.Adj] (x : α) (S U : Finset α)
    (hs : ∀ v ∈ S, G.Adj x v) (hu : ∀ v ∈ U, Miss G x v)
    (hr : ∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b)
    (k : ℕ) (h : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ k + 2) :
    (∑ v ∈ U, (I v ∩ (U ∪ S)).card) ≤ k * U.card := by
  have z := terminal_sum G I t.conn t.thin t.choices x S U (fun _ => k) 0 hs hu hr
    (fun f n hn hf h0 h1 hU => h f n hn ⟨hf.1,hf.2,h0,h1,hU⟩)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at z
  refine le_trans (sum_le_sum ?_) z
  intro v _
  exact Nat.le_add_right _ _

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma score_piece (t : Setting G A I) (p : Partition G A x S U) [DecidableRel G.Adj]
    {V : Finset α} (vu : V ⊆ U) (cl : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V)
    (k : ℕ) (hb : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ k+2) :
    (∑ v ∈ V, (I v).card) ≤ k * V.card := by
  obtain ⟨sub,reach⟩ := outside p t vu cl
  have sc := route_score t x S V (fun y m => ((p.near _).1 m).2)
    (fun u m => ((p.far _).1 (vu m)).2) reach k (by
      intro f n hn r
      exact hb f n hn ⟨r.edge,r.skip,r.src,r.first,fun i l h => vu (r.later i l h)⟩)
  refine le_trans (sum_le_sum ?_) sc
  intro v mv
  rw [inter_eq_left.mpr (sub v mv)]

lemma branch_count (t : Setting G A I) (p : Partition G A x S U)
    [DecidableRel G.Adj] {y : α} (ys : y ∈ S) {C D : Finset α} (cu : C ⊆ U)
    (cc : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
    (dc : D ⊆ C) (yd : ∀ v ∈ D, G.Adj y v) :
    (∑ v ∈ D, (I v).card) ≤ C.card ∧
    ∀ v ∈ C \ D, (I v).card ≤ (I v ∩ ((C \ D) ∪ D)).card + 1 := by
  have sub := (outside p t cu cc).1
  have xy := ((p.near y).1 ys).2
  have yu : y ∉ C := fun my => ((p.far _).1 (cu my)).2.1 xy
  have adj (u) (hu : u ∈ S) := ((p.near _).1 hu).2
  have uniq {v a : α} (mv : v ∈ D) (ma : a ∈ S) (va : G.Adj v a) : a = y :=
    t.thin ((p.far _).1 (cu (dc mv))).2.2 (adj a ma) va xy (yd v mv).symm
  constructor
  · have cross := incoming G I t.thin t.choices yd
      (show y ∉ C \ D from fun h => yu (mem_sdiff.mp h).1)
    have tot : (∑ v ∈ D, (I v).card) ≤ ∑ v ∈ D, (1 + (I v ∩ (C \ D)).card) := by
      apply sum_le_sum
      intro v mv
      have one := localOne G I t.thin t.choices (yd v mv) (T := D ∪ S) (by
        intro a ma e
        rcases mem_union.mp ma with m | m
        · exact Or.inr (yd a m)
        · exact Or.inl (uniq mv m e))
      have cover : I v ⊆ (D ∪ S) ∪ (C \ D) := by
        intro a ma
        rcases mem_union.mp (sub v (dc mv) ma) with aC | aS
        · by_cases m : a ∈ D
          · exact mem_union_left _ (mem_union_left _ m)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨aC,m⟩)
        · exact mem_union_left _ (mem_union_right _ aS)
      have z := splitWt I (D ∪ S) (C \ D) v
      rw [inter_eq_left.mpr cover] at z
      exact le_trans z (Nat.add_le_add_right one _)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at tot
    have m := card_sdiff_add_card_eq_card dc
    omega
  · intro v mv
    have uv := (mem_sdiff.mp mv).1
    have one : (I v ∩ S).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨ia,sa⟩ := mem_inter.mp ma
      obtain ⟨ib,sb⟩ := mem_inter.mp mb
      exact t.thin ((p.far _).1 (cu uv)).2.2 (adj a sa) (t.choices.1 v a ia)
        (adj b sb) (t.choices.1 v b ib)
    have z := splitWt I C S v
    rw [inter_eq_left.mpr (sub v uv)] at z
    rw [sdiff_union_of_subset dc]
    exact le_trans z (Nat.add_le_add_left one _)

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma first_low (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {f : ℕ → α} {n : ℕ} (r : Route G x S U f n) (h : 6 ≤ n) :
    (I (f 1)).card ≤ 4 :=
  (arm_spares t p hx r.first ((p.far _).mp (r.later 2 (by decide) (by omega))).1
    (r.arm h)).1

lemma second_budget (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {y : α} (ys : y ∈ S) (hy : 5 ≤ (I y).card)
    {C D : Finset α} (cu : C ⊆ U) (dc : D ⊆ C) (adj : ∀ v ∈ D, G.Adj y v)
    (f : ℕ → α) (n : ℕ) (hn : 3 ≤ n) (r : Route G y D (C \ D) f n) : n ≤ 2 + 2 := by
  have near : ∀ z ∈ ({y} : Finset α), G.Adj x z := by
    intro z mz
    rw [mem_singleton.mp mz]
    exact ((p.near y).1 ys).2
  have far : ∀ v ∈ C, ¬ G.Adj x v ∧ x ≠ v := fun v m => ((p.far v).1 (cu m)).2
  have drop := terminal_drop G (H := fun _ => 3) (m := 0) far near (mem_singleton_self y)
    dc adj (by
      intro q l _ path src fst rest
      have e := mem_singleton.mp fst
      have rt : Route G x S U q l := ⟨path.1,path.2,src,e.symm ▸ ys,
        fun i lo hi => cu (rest i lo hi)⟩
      have low : 6 ≤ l → (I y).card ≤ 4 := by
        intro long
        rw [← e]
        exact first_low t p hx rt long
      dsimp
      omega)
  have z := drop.2 f n hn ⟨r.edge,r.skip⟩ r.src r.first r.later
  dsimp at z
  omega

lemma high_loss (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    [DecidableRel G.Adj] (y : α) (ys : y ∈ S) (hy : 5 ≤ (I y).card) :
    (∑ v ∈ U, (I v).card) + 3 * (I y).card ≤ 4 * U.card + 3 := by
  let D := U.filter (G.Adj y)
  have du : D ⊆ U := filter_subset _ _
  have yd (v) (m : v ∈ D) := (mem_filter.mp m).2
  obtain ⟨C,dc,cu,cc,cl,reach⟩ := closed_split G U D du
  have rest := score_piece t p (V := U \ C) sdiff_subset cl 4
    (fun _ _ _ r => r.six t p hx)
  have detached (v : α) (mv : v ∈ C \ D) : Miss G y v := by
    obtain ⟨mc,nd⟩ := mem_sdiff.mp mv
    refine ⟨fun e => nd (mem_filter.mpr ⟨cu mc,e⟩), ?_⟩
    exact fun eq => ((p.far _).mp (cu mc)).2.1 (eq ▸ ((p.near y).mp ys).2)
  have budget := route_score t y D (C \ D) yd detached reach 2
    (second_budget t p hx ys hy cu dc yd)
  obtain ⟨first,loss⟩ := branch_count t p ys cu cc dc yd
  have bound := sum_le_sum loss
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bound
  have cardD := card_sdiff_add_card_eq_card dc
  have cardC := card_sdiff_add_card_eq_card cu
  have part := sum_sdiff dc (f := fun v => (I v).card)
  have total := sum_sdiff cu (f := fun v => (I v).card)
  have ysize : (I y).card ≤ 1 + D.card := (near_count p t).2.2 y ys
  omega

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma enough (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card) [DecidableRel G.Adj]
    (bad : 4 * A.card < ∑ v ∈ A, (I v).card) :
    ∃ f n, Route G x S U f n ∧ 6 ≤ n := by
  by_contra no
  have hb : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ 3 + 2 := by
    intro f n _ r
    by_contra! h
    exact no ⟨f,n,r,by omega⟩
  have su := score_piece t p (V := U) Subset.rfl (fun _ _ _ m _ => m) 3 hb
  obtain ⟨sx,ss,_⟩ := near_count p t
  obtain ⟨card,split⟩ := p.totals (fun v => (I v).card)
  omega

lemma mean_four (t : Setting G A I) :
    (∑ v ∈ A, (I v).card) ≤ 4 * A.card := by
  classical
  by_contra! bad
  obtain ⟨x,mx,hx⟩ : ∃ x ∈ A, 5 ≤ (I x).card := by
    by_contra! no
    have b : (∑ v ∈ A, (I v).card) ≤ ∑ _v ∈ A, 4 :=
      sum_le_sum fun v mv => Nat.le_of_lt_succ (no v mv)
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at b
    exact (not_le_of_gt bad) b
  let S := A.filter (G.Adj x)
  let U := A.filter (Miss G x)
  have p : Partition G A x S U := ⟨mx,fun _ => mem_filter,fun _ => mem_filter⟩
  obtain ⟨f,n,r,six⟩ := enough t p hx bad
  have a := ((p.far _).mp (r.later 2 (by decide) (by omega))).1
  have d := ((p.far _).mp (r.later 5 (by decide) (by omega))).1
  obtain ⟨_,Z,zs,many,low⟩ := arm_spares t p hx r.first a (r.arm six)
  let H := S.filter (fun v => 5 ≤ (I v).card)
  have high (v : α) : v ∈ H ↔ v ∈ S ∧ 5 ≤ (I v).card := mem_filter
  have few := few_high t p hx r.first a d (r.arm six) H high
  have su := score_piece t p (V := U) Subset.rfl (fun _ _ _ m _ => m) 4
    (fun _ _ _ rt => rt.six t p hx)
  obtain ⟨card,split⟩ := p.totals (fun v => (I v).card)
  rw [card,split] at bad
  exact finish_scores (fun v => (I v).card) x S U Z H bad zs many low high few su
    (fun i hi => high_loss t p hx i ((high i).mp hi).1 ((high i).mp hi).2)

end

end RadThree

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.H2 := by
  intro α _ _ _ G hc thin k A I hr hk hp _ _ hi inc _ _ floorI _ _ _ closed
  subst k
  exact RadThree.mean_four (G := G) (A := A) (I := I)
    ⟨hc, thin, by omega, hi, inc, fun v mv => by have := floorI v mv; omega, closed⟩
