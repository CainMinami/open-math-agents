import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1

/-!
# Securing the White upper bound with invaded eye regions

Source: https://tromp.github.io/go.html
-- Credit: @winsid96
-- Credit: @flash631 (statement) and @zxcipo753 (parent reduction)

A White wall may surround several multi-point regions, possibly
containing Black stones. A move cannot use up the last liberty of
the wall if another vital region is available. If the margin is bad,
fill an empty point in an invaded region. Clearing Black restores a
vacancy even on a last fill. White grows inside the wall, which
prevents any repetition under the stated history condition.

The hypotheses ask for local strategy certificates outside these
protected positions. The central and off-center openings remain open.
-/

namespace OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R2

open OMA.S_wp_what_is_the_perfect_value_of_komi
open scoped Classical

/-- Against the central opening, give local replies until protection is secured. -/
def H1 : Prop :=
  let safe := fun (b : Board) (l : List Board) => ∃ (S : Finset Point) (R : Finset (Finset Point)),
      177 ≤ (S ∪ R.biUnion id).card ∧
      (∀ U ∈ R, ∀ V ∈ R, ∀ x ∈ U, x ∈ V → U = V) ∧
      (∀ U ∈ R, ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S) ∧
      (∀ x ∈ R.biUnion id, ∃ y ∈ S, adjacent x y) ∧
      (∀ x ∈ S, ∀ d : Point, ∃ U ∈ R, d ∉ U ∧ ∀ e ∈ U, ∃ y,
        Relation.ReflTransGen (fun a z => adjacent a z ∧ z ∈ S) x y ∧ adjacent y e) ∧
      (∀ x ∈ S, b x = some .white) ∧
      (∀ U ∈ R, ∃ x ∈ U, b x = none) ∧
      ∀ w ∈ l, (∀ x ∈ S, w x = some .white) →
        ∀ x ∈ R.biUnion id, w x = some .white → b x = some .white
  ∀ q : Point, q = (9,9) → place empty .black q ≠ empty →
    let t := place empty .black q
    ∃ C : Board → List Board → Prop,
      let known := fun b l => safe b l ∨ C b l
      let play := fun (b : Board) (l : List Board) => ∃ r, b r = none ∧
        place b .white r ∉ l ∧ known (place b .white r) (place b .white r :: l)
      (known t [t,empty] ∨ play t [t,empty]) ∧
      ∀ b l, C b l →
        (margin b ≤ 7 ∨ play b l) ∧
        ∀ x, b x = none → place b .black x ∉ l →
          let v := place b .black x
          known v (v :: l) ∨ play v (v :: l)

/-- Against each off-center opening, give local replies until protection is secured. -/
def H2 : Prop :=
  let safe := fun (b : Board) (l : List Board) => ∃ (S : Finset Point) (R : Finset (Finset Point)),
      177 ≤ (S ∪ R.biUnion id).card ∧
      (∀ U ∈ R, ∀ V ∈ R, ∀ x ∈ U, x ∈ V → U = V) ∧
      (∀ U ∈ R, ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S) ∧
      (∀ x ∈ R.biUnion id, ∃ y ∈ S, adjacent x y) ∧
      (∀ x ∈ S, ∀ d : Point, ∃ U ∈ R, d ∉ U ∧ ∀ e ∈ U, ∃ y,
        Relation.ReflTransGen (fun a z => adjacent a z ∧ z ∈ S) x y ∧ adjacent y e) ∧
      (∀ x ∈ S, b x = some .white) ∧
      (∀ U ∈ R, ∃ x ∈ U, b x = none) ∧
      ∀ w ∈ l, (∀ x ∈ S, w x = some .white) →
        ∀ x ∈ R.biUnion id, w x = some .white → b x = some .white
  ∀ q : Point, q ≠ (9,9) → place empty .black q ≠ empty →
    let t := place empty .black q
    ∃ C : Board → List Board → Prop,
      let known := fun b l => safe b l ∨ C b l
      let play := fun (b : Board) (l : List Board) => ∃ r, b r = none ∧
        place b .white r ∉ l ∧ known (place b .white r) (place b .white r :: l)
      (known t [t,empty] ∨ play t [t,empty]) ∧
      ∀ b l, C b l →
        (margin b ≤ 7 ∨ play b l) ∧
        ∀ x, b x = none → place b .black x ∉ l →
          let v := place b .black x
          known v (v :: l) ∨ play v (v :: l)

-- Source: reductions/wp-what-is-the-perfect-value-of-komi.R2.lean
-- Credit: @MonMothma1ABY (closure and area bound)
lemma other_other (p : Side) : p.other.other = p := by cases p <;> rfl

lemma other_ne (p : Side) : p.other ≠ p := by cases p <;> decide

lemma nilMargin : margin empty = 0 := by
  have h (c : Side) : score empty c = 0 := by
    classical
    simp [score, reaches, empty]
  simp [margin, h]

lemma finiteBoard : Finite Board := by
  let : Fintype Side := ⟨{.black,.white}, by intro i; cases i <;> simp⟩
  infer_instance

lemma freshLt (l : List Board) (b : Board) (h : b ∉ l) :
    Nat.card Board - (b :: l).toFinset.card < Nat.card Board - l.toFinset.card := by
  classical
  let := finiteBoard
  let := Fintype.ofFinite Board
  have hc := Finset.card_le_univ (b :: l).toFinset
  rw [Nat.card_eq_fintype_card]
  simp only [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using h : b ∉ l.toFinset)] at hc ⊢
  omega

/-- A local invariant at the opponent's turn also gives the needed replies
at both kinds of own turn. Each recursive use consumes a new board. -/
lemma win_of_closed (p : Side) (G : Board → Prop) (I : Board → List Board → Prop)
    (stop : ∀ b l, I b l → G b ∨ ∃ q, b q = none ∧
      place b p q ∉ l ∧ I (place b p q) (place b p q :: l))
    (react : ∀ b l, I b l → ∀ q, b q = none → place b p.other q ∉ l →
      let t := place b p.other q
      I t (t :: l) ∨ ∃ r, t r = none ∧ place t p r ∉ t :: l ∧
        I (place t p r) (place t p r :: t :: l))
    (l : List Board) (b : Board) (h : I b l) :
    Forces p G ⟨b,p.other,l,0⟩ ∧ Forces p G ⟨b,p,l,0⟩ ∧ Forces p G ⟨b,p,l,1⟩ := by
  induction l using (measure fun u : List Board => Nat.card Board - u.toFinset.card).wf.induction
      generalizing b with
  | h l ih =>
    have reply (q : Point) (v : b q = none) (f : place b p.other q ∉ l) :
        Forces p G ⟨place b p.other q,p,place b p.other q :: l,0⟩ := by
      let t := place b p.other q
      have lt := freshLt _ _ f
      rcases react b l h q v f with ht | ⟨r, hr, hf, hi⟩
      · exact (ih (t :: l) lt t ht).2.1
      · have lt' := lt_trans (freshLt _ _ hf) lt
        exact .own rfl (.stone _ r (by simp) hr hf) (ih _ lt' _ hi).1
    have own : Forces p G ⟨b,p,l,0⟩ ∧ Forces p G ⟨b,p,l,1⟩ := by
      rcases stop b l h with g | ⟨q,v,f,w⟩
      · constructor
        · refine .own rfl (.pass _ (by simp)) (.opponent (other_ne p) (by simp) ?_)
          intro t e
          cases e with
          | pass => exact .terminal rfl g
          | stone q _ v f =>
            simpa only [other_other] using reply q v f
        · exact .own rfl (.pass _ (by simp)) (.terminal rfl g)
      · have tail := (ih _ (freshLt _ _ f) _ w).1
        exact ⟨.own rfl (.stone _ q (by simp) v f) tail,
               .own rfl (.stone _ q (by simp) v f) tail⟩
    refine ⟨.opponent (other_ne p) (by simp) ?_, own⟩
    intro t e
    cases e with
    | pass => simpa only [other_other] using own.2
    | stone q _ v f => simpa only [other_other] using reply q v f

lemma areaBudget (b : Board) : score b .black + score b .white ≤ 361 := by
  let zones (p : Side) := Finset.univ.filter fun x =>
    b x = some p ∨ (b x = none ∧ reaches b x (some p) ∧ ¬reaches b x (some p.other))
  have dis : Disjoint (zones .black) (zones .white) := by
    apply Finset.disjoint_left.mpr
    intro x hb hw
    simp only [zones, Side.other] at hb hw
    grind
  have bud := Finset.card_le_univ (zones .black ∪ zones .white)
  rw [Finset.card_union_of_disjoint dis] at bud
  change (zones .black).card + (zones .white).card ≤ 361
  simpa only [Point, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul] using bud

/-- An empty or Black path in this pocket cannot cross the White wall. -/
lemma trapped {b : Board} {S U : Finset Point}
    (wall : ∀ x ∈ S, b x = some .white)
    (rim : ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S)
    {x : Point} (hx : x ∈ U) (h : b x ≠ some .white)
    {t : Option Side} (ht : t ≠ some .white) (hn : ∀ y ∈ U, b y ≠ t) :
    ¬ reaches b x t := by
  rintro ⟨_,y,path,z,hz,hc⟩
  have hy : y ∈ U := by
    clear hz
    induction path with
    | refl => exact hx
    | tail _ step ih =>
      exact (rim _ ih _ step.1).resolve_right (fun a =>
        h (step.2.symm.trans (wall _ a)))
  rcases rim y hy z hz with hu | hs
  · exact hn z hu hc
  · exact ht (hc.symm.trans (wall _ hs))

lemma clear_empty {b : Board} {x : Point} (h : b x = none) (c : Side) :
    clear b c x = none := by simp [clear,h]

lemma clear_nonwhite {b : Board} {x : Point} (h : b x ≠ some .white) (c : Side) :
    clear b c x ≠ some .white := by
  unfold clear
  split <;> simp_all

/-- If any point is not White, clearing Black produces an empty point.
If there is no liberty to start with, every invader is removed. -/
lemma air {b : Board} {S U : Finset Point}
    (wall : ∀ x ∈ S, b x = some .white)
    (rim : ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S)
    (hn : ∃ x ∈ U, b x ≠ some .white) :
    ∃ y ∈ U, clear b .black y = none := by
  by_cases he : ∃ y ∈ U, b y = none
  · obtain ⟨y,hy,hempty⟩ := he
    exact ⟨y,hy,clear_empty hempty _⟩
  obtain ⟨x,hx,h⟩ := hn
  have hall : ∀ y ∈ U, b y ≠ none := fun y hy e => he ⟨y,hy,e⟩
  have ht := trapped wall rim hx h (by decide : (none : Option Side) ≠ some .white) hall
  have hb : b x = some .black := by
    have hh := hall x hx
    cases e : b x with
    | none => exact (hh e).elim
    | some c => cases c <;> simp_all
  exact ⟨x,hx,if_pos ⟨hb,ht⟩⟩

lemma liberty {b : Board} {S : Finset Point} (wall : ∀ x ∈ S, b x = some .white)
    {x : Point} (hx : b x = some .white)
    {y e : Point} (path : Relation.ReflTransGen
      (fun a z => adjacent a z ∧ z ∈ S) x y)
    (edge : adjacent y e) (he : b e = none) : reaches b x none := by
  refine ⟨by simp [hx],y,?_,e,edge,he⟩
  refine Relation.ReflTransGen.mono ?_ x y path
  exact fun _ z h => ⟨h.1,(wall z h.2).trans hx.symm⟩

/-- The two clearing operations preserve the walls and every interior
White stone. Each region retains a vacancy, even after its last
vacancy is filled, provided it was not filled entirely with White. -/
lemma preserve (S : Finset Point) (R : Finset (Finset Point))
    (rim : ∀ U ∈ R, ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S)
    (near : ∀ x ∈ R.biUnion id, ∃ y ∈ S, adjacent x y)
    (eyes : ∀ x ∈ S, ∀ d : Point, ∃ U ∈ R, d ∉ U ∧ ∀ e ∈ U, ∃ y,
      Relation.ReflTransGen (fun a z => adjacent a z ∧ z ∈ S) x y ∧ adjacent y e)
    (b : Board) (wall : ∀ x ∈ S, b x = some .white)
    (vac : ∀ U ∈ R, ∃ x ∈ U, b x = none)
    (c : Side) (d : Point) (free : b d = none)
    (space : ∀ U ∈ R, ∃ x ∈ U, Function.update b d (some c) x ≠ some .white) :
    (∀ x ∈ S ∪ R.biUnion id, Function.update b d (some c) x = some .white →
      place b c d x = some .white) ∧
    (∀ U ∈ R, ∃ x ∈ U, place b c d x = none) := by
  let a := Function.update b d (some c)
  have hw (x) (hx : x ∈ S) : a x = some .white := by
    have hn : x ≠ d := fun he => by subst x; simpa [free] using wall d hx
    simpa only [a, Function.update_of_ne hn] using wall x hx
  have safe (z : Board) (hz : ∀ x ∈ S, z x = some .white)
      (he : ∀ x, x ≠ d → b x = none → z x = none)
      (x) (hx : x ∈ S ∪ R.biUnion id) (h : z x = some .white) :
      clear z .white x = some .white := by
    obtain ⟨s,hs,hxs⟩ : ∃ s ∈ S, Relation.ReflTransGen
        (fun a z => adjacent a z ∧ z ∈ S) x s := by
      rcases Finset.mem_union.mp hx with h₁ | h₂
      · exact ⟨x,h₁,.refl⟩
      obtain ⟨s,hs,had⟩ := near x h₂
      exact ⟨s,hs,.single ⟨had,hs⟩⟩
    obtain ⟨U,hu,hd,links⟩ := eyes s hs d
    obtain ⟨e,hem,he'⟩ := vac U hu
    obtain ⟨y,hpath,had⟩ := links e hem
    have hn : e ≠ d := by rintro rfl; exact hd hem
    have hl := liberty hz h (hxs.trans hpath) had (he e hn he')
    simp [clear,hl,h]
  have hv (x) (hne : x ≠ d) (hx : b x = none) : a x = none := by simp [a,hne,hx]
  have inside (x) (hx : x ∈ S) : x ∈ S ∪ R.biUnion id := Finset.mem_union_left _ hx
  cases c with
  | black =>
    have kept := safe a hw hv
    constructor
    · intro x hx h
      change clear (clear a .white) .black x = some .white
      have k := kept x hx h
      exact (if_neg (by simp [k] : ¬ (clear a .white x = some .black ∧ ¬reaches (clear a .white) x none))).trans k
    · intro U hu
      obtain ⟨x,hx,h⟩ := space U hu
      exact air (fun y hy => kept y (inside y hy) (hw y hy))
        (rim U hu) ⟨x,hx,clear_nonwhite h _⟩
  | white =>
    have white (x) (h : a x = some .white) : clear a .black x = some .white := by
      simp [clear,h]
    have kept := safe (clear a .black) (fun x hx => white x (hw x hx))
      (fun x hn h => clear_empty (hv x hn h) _)
    constructor
    · exact fun x hx h => kept x hx (white x h)
    · intro U hu
      obtain ⟨x,hx,h⟩ := air hw (rim U hu) (space U hu)
      exact ⟨x,hx,clear_empty h _⟩

/-- When the pockets are clean they count in full.
Otherwise a cleanup move in an invaded pocket is fresh. -/
lemma recover :
    let safe := fun (b : Board) (l : List Board) => ∃ (S : Finset Point) (R : Finset (Finset Point)),
      177 ≤ (S ∪ R.biUnion id).card ∧
      (∀ U ∈ R, ∀ V ∈ R, ∀ x ∈ U, x ∈ V → U = V) ∧
      (∀ U ∈ R, ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S) ∧
      (∀ x ∈ R.biUnion id, ∃ y ∈ S, adjacent x y) ∧
      (∀ x ∈ S, ∀ d : Point, ∃ U ∈ R, d ∉ U ∧ ∀ e ∈ U, ∃ y,
        Relation.ReflTransGen (fun a z => adjacent a z ∧ z ∈ S) x y ∧ adjacent y e) ∧
      (∀ x ∈ S, b x = some .white) ∧
      (∀ U ∈ R, ∃ x ∈ U, b x = none) ∧
      ∀ w ∈ l, (∀ x ∈ S, w x = some .white) →
        ∀ x ∈ R.biUnion id, w x = some .white → b x = some .white
    ∀ b l, safe b l →
      (∀ q, b q = none → let t := place b .black q; safe t (t :: l)) ∧
      (margin b ≤ 7 ∨ ∃ q, b q = none ∧ place b .white q ∉ l ∧
        safe (place b .white q) (place b .white q :: l)) := by
  intro safe b l h
  obtain ⟨S,R,hsize,sep,rim,near,eyes,wall,vac,old⟩ := h
  have settled (c : Side) (d : Point) (free : b d = none)
      (space : ∀ U ∈ R, ∃ x ∈ U, Function.update b d (some c) x ≠ some .white) :
      let t := place b c d
      safe t (t :: l) ∧ (c = .white → d ∈ R.biUnion id → t ∉ l) := by
    let t := place b c d
    obtain ⟨keep,room⟩ := preserve S R rim near eyes b wall vac c d free space
    have mono (x) (hx : x ∈ S ∪ R.biUnion id) (hw : b x = some .white) :
        t x = some .white := by
      have hn : x ≠ d := by rintro rfl; simp [free] at hw
      exact keep x hx (by simpa only [Function.update_of_ne hn] using hw)
    have hw (x) (hx : x ∈ S) := mono x (Finset.mem_union_left _ hx) (wall x hx)
    constructor
    · refine ⟨S,R,hsize,sep,rim,near,eyes,hw,room,?_⟩
      intro w hm hs x hx hwhite
      rcases List.mem_cons.mp hm with he | hl
      · exact he ▸ hwhite
      exact mono x (Finset.mem_union_right _ hx) (old w hl hs x hx hwhite)
    · intro hc hd hl
      have hh := keep d (Finset.mem_union_right _ hd) (by simp [hc])
      have bad := old t hl hw d hd hh
      simp [free] at bad
  constructor
  · intro d free
    refine (settled .black d free ?_).1
    intro U hu
    obtain ⟨x,hx,hem⟩ := vac U hu
    refine ⟨x,hx,?_⟩
    by_cases he : x = d
    · subst x; simp
    · simp [he,hem]
  by_cases inv : ∃ U ∈ R, ∃ z ∈ U, b z = some .black
  · obtain ⟨U,hu,z,hz,hb⟩ := inv
    obtain ⟨d,hd,free⟩ := vac U hu
    have space : ∀ V ∈ R, ∃ x ∈ V,
        Function.update b d (some Side.white) x ≠ some .white := by
      intro V hv
      by_cases hdv : d ∈ V
      · have eq := sep U hu V hv d hd hdv
        subst V
        have hn : z ≠ d := by rintro rfl; simp [free] at hb
        exact ⟨z,hz,by simp [hn,hb]⟩
      obtain ⟨x,hx,hem⟩ := vac V hv
      have hn : x ≠ d := by rintro rfl; exact hdv hx
      exact ⟨x,hx,by simp [hn,hem]⟩
    have ok := settled .white d free space
    exact .inr ⟨d,free,ok.2 rfl (Finset.mem_biUnion.mpr ⟨U,hu,hd⟩),ok.1⟩
  left
  have count : (S ∪ R.biUnion id).card ≤ score b .white := by
    apply Finset.card_le_card
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hx with hs | he
    · exact .inl (wall x hs)
    by_cases hon : b x = some .white
    · exact .inl hon
    obtain ⟨y,hy,hxy⟩ := near x he
    obtain ⟨U,hu,hx⟩ := Finset.mem_biUnion.mp he
    have no (z) (hz : z ∈ U) : b z ≠ some .black := fun h => inv ⟨U,hu,z,hz,h⟩
    have empty_x : b x = none := by
      cases e : b x with
      | none => rfl
      | some p => cases p with
        | white => exact (hon e).elim
        | black => exact (no x hx e).elim
    exact .inr ⟨empty_x,⟨hon,x,.refl,y,hxy,wall y hy⟩,
      trapped wall (rim U hu) hx hon (by decide : some Side.black ≠ some Side.white) no⟩
  have bud := areaBudget b
  unfold margin
  omega

theorem main : H1 → H2 → OMA.R_wp_what_is_the_perfect_value_of_komi_R1.H2 := by
  intro center other
  refine Forces.opponent (by decide) (by decide) ?_
  intro s hs
  cases hs with
  | pass =>
    refine Forces.own (t := ⟨empty,.black,[empty],2⟩) rfl (.pass _ (by decide)) ?_
    refine Forces.terminal rfl ?_
    change margin empty ≤ 7
    rw [nilMargin]
    decide
  | stone q _ _ fresh =>
    let t := place empty .black q
    have hn : t ≠ empty := fun e => fresh (List.mem_singleton.mpr e)
    have reclaim := recover
    let safe := fun (b : Board) (l : List Board) => ∃ (S : Finset Point) (R : Finset (Finset Point)),
            177 ≤ (S ∪ R.biUnion id).card ∧
            (∀ U ∈ R, ∀ V ∈ R, ∀ x ∈ U, x ∈ V → U = V) ∧
            (∀ U ∈ R, ∀ x ∈ U, ∀ y, adjacent x y → y ∈ U ∨ y ∈ S) ∧
            (∀ x ∈ R.biUnion id, ∃ y ∈ S, adjacent x y) ∧
            (∀ x ∈ S, ∀ d : Point, ∃ U ∈ R, d ∉ U ∧ ∀ e ∈ U, ∃ y,
              Relation.ReflTransGen (fun a z => adjacent a z ∧ z ∈ S) x y ∧ adjacent y e) ∧
            (∀ x ∈ S, b x = some .white) ∧
            (∀ U ∈ R, ∃ x ∈ U, b x = none) ∧
            ∀ w ∈ l, (∀ x ∈ S, w x = some .white) →
              ∀ x ∈ R.biUnion id, w x = some .white → b x = some .white
    have start : let t := place empty .black q
          ∃ C : Board → List Board → Prop,
            let known := fun b l => safe b l ∨ C b l
            let play := fun (b : Board) (l : List Board) => ∃ r, b r = none ∧
              place b .white r ∉ l ∧ known (place b .white r) (place b .white r :: l)
            (known t [t,empty] ∨ play t [t,empty]) ∧
            ∀ b l, C b l →
              (margin b ≤ 7 ∨ play b l) ∧
              ∀ x, b x = none → place b .black x ∉ l →
                let v := place b .black x
                known v (v :: l) ∨ play v (v :: l) := by
      by_cases h : q = ((9,9) : Point)
      · exact center q h hn
      exact other q h hn
    obtain ⟨C,hC⟩ := start
    let I := fun b l => safe b l ∨ C b l
    let play := fun (b : Board) (l : List Board) => ∃ r, b r = none ∧
      place b .white r ∉ l ∧ I (place b .white r) (place b .white r :: l)
    have stop (b l) (h : I b l) : margin b ≤ 7 ∨ play b l := by
      rcases h with hs | hc
      · rcases (reclaim b l hs).2 with ok | ⟨r,hr,hf,he⟩
        · exact .inl ok
        exact .inr ⟨r,hr,hf,.inl he⟩
      exact (hC.2 b l hc).1
    have react (b l) (h : I b l) (x : Point) (v : b x = none) (f : place b .black x ∉ l) :
        let v := place b .black x
        I v (v :: l) ∨ play v (v :: l) := by
      rcases h with hs | hc
      · exact .inl (.inl ((reclaim b l hs).1 x v))
      exact (hC.2 b l hc).2 x v f
    have win := win_of_closed .white (fun b => margin b ≤ 7) I stop react
    change Forces .white (fun b => margin b ≤ 7) ⟨t,.white,[t,empty],0⟩
    rcases hC.1 with hi | ⟨r,hr,hf,h⟩
    · exact (win _ _ hi).2.1
    exact .own rfl (.stone _ r (by simp) hr hf) (win _ _ h).1

end OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R2
