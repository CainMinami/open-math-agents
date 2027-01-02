import OMAStatements.S_wp_what_is_the_perfect_value_of_komi

-- Reduction wp-what-is-the-perfect-value-of-komi.R2 of What is the perfect value of Komi?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Local certificates for the value of 19 by 19 Go

The first two stones both survive. With one Black stone every point
counts for Black. With a stone of each color the margin is zero, since
the grid stays connected after deletion of either point. This settles
the early pass branches and fixes the histories at the entry points below.

For one player a label C b D F requires only that the boards in D have
occurred and those in F are still available. The empty and current boards
are always known. After any placement the new board becomes known and
ceases to be available. A label can forget any of these facts. The same
label can therefore serve many histories, including different orders of play.

Check a label against one enemy placement at a time. The defender may
accept the new label or play a stone to another label. If the score is
unfavorable the defender must also be able to move after an enemy pass.
No ranking is requested from the certificates. We use the decreasing
number of unused boards to prove that local checks suffice.

The guard test settles all further play when the required area is
protected by groups with two separate enclosed liberties each. The
finish test also accepts positions where the defender can reach this
region in one reply. Neither kind of position needs a label.
-/

namespace OMA.R_wp_what_is_the_perfect_value_of_komi_R2

open OMA.S_wp_what_is_the_perfect_value_of_komi
open scoped Classical

/-- Choose one Black opening. Each White placement needs a Black reply
and local evidence for the resulting board. -/
def H1 : Prop :=
  ∃ x : Point, ∀ y : Point, y ≠ x →
  let a := Function.update empty x (some Side.black)
  let b := Function.update a y (some Side.white)
  let start := b
  let old : Set Board := {b,a,empty}
  let p := Side.black
  let guard := fun b : Board => ∃ S E : Finset Point,
      184 ≤ (S ∪ E).card ∧ (∀ x ∈ S, b x = some p) ∧ (∀ e ∈ E, b e = none) ∧
      (∀ e ∈ E, ∃ y, adjacent e y) ∧ (∀ e ∈ E, ∀ y, adjacent e y → y ∈ S) ∧
      ∀ x ∈ S, ∀ d : Point, ∃ y, Relation.ReflTransGen
        (fun a z => adjacent a z ∧ z ∈ S) x y ∧ ∃ e ∈ E, e ≠ d ∧ adjacent y e
  ∃ C : Board → Set Board → Set Board → Prop,
    let finish := fun (b : Board) (D F : Set Board) =>
      (7 ≤ margin b ∨ ∃ q, b q = none ∧ place b p q ∈ F ∧ guard (place b p q)) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ insert b (insert empty D) →
        guard t ∨ ∃ r, t r = none ∧ place t p r ∈ F \ {t} ∧ guard (place t p r)
    let covered := fun b (A N : Set Board) =>
      guard b ∨ ∃ D F, (C b D F ∨ finish b D F) ∧ D ⊆ A ∧ F ⊆ N
    let play := fun (b : Board) (A N : Set Board) =>
      ∃ q, b q = none ∧
        let t := place b p q
        t ∈ N ∧ covered t (insert t A) (N \ {t})
    play start old oldᶜ ∧
    ∀ b D F, C b D F →
      let A := insert b (insert empty D)
      (7 ≤ margin b ∨ play b A F) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ A → covered t (insert t A) (F \ {t}) ∨ play t (insert t A) (F \ {t})

/-- Against each boundary opening choose a White stone before seeing
Black's next placement. Check the remaining positions independently. -/
def H2 : Prop :=
  ∀ x : Point, (x.1 = 0 ∨ x.1 = 18 ∨ x.2 = 0 ∨ x.2 = 18) → ∃ y : Point, y ≠ x ∧
  let a := Function.update empty x (some Side.black)
  let b := Function.update a y (some Side.white)
  ∀ z, b z = none →
  let start := place b .black z
  start ∉ ({b,a,empty} : Set Board) →
  let old : Set Board := {start,b,a,empty}
  let p := Side.white
  let guard := fun b : Board => ∃ S E : Finset Point,
      177 ≤ (S ∪ E).card ∧ (∀ x ∈ S, b x = some p) ∧ (∀ e ∈ E, b e = none) ∧
      (∀ e ∈ E, ∃ y, adjacent e y) ∧ (∀ e ∈ E, ∀ y, adjacent e y → y ∈ S) ∧
      ∀ x ∈ S, ∀ d : Point, ∃ y, Relation.ReflTransGen
        (fun a z => adjacent a z ∧ z ∈ S) x y ∧ ∃ e ∈ E, e ≠ d ∧ adjacent y e
  ∃ C : Board → Set Board → Set Board → Prop,
    let finish := fun (b : Board) (D F : Set Board) =>
      (margin b ≤ 7 ∨ ∃ q, b q = none ∧ place b p q ∈ F ∧ guard (place b p q)) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ insert b (insert empty D) →
        guard t ∨ ∃ r, t r = none ∧ place t p r ∈ F \ {t} ∧ guard (place t p r)
    let covered := fun b (A N : Set Board) =>
      guard b ∨ ∃ D F, (C b D F ∨ finish b D F) ∧ D ⊆ A ∧ F ⊆ N
    let play := fun (b : Board) (A N : Set Board) =>
      ∃ q, b q = none ∧
        let t := place b p q
        t ∈ N ∧ covered t (insert t A) (N \ {t})
    (covered start old oldᶜ ∨ play start old oldᶜ) ∧
    ∀ b D F, C b D F →
      let A := insert b (insert empty D)
      (margin b ≤ 7 ∨ play b A F) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ A → covered t (insert t A) (F \ {t}) ∨ play t (insert t A) (F \ {t})

/-- Do the same for openings with four adjacent points. -/
def H3 : Prop :=
  ∀ x : Point, ¬(x.1 = 0 ∨ x.1 = 18 ∨ x.2 = 0 ∨ x.2 = 18) → ∃ y : Point, y ≠ x ∧
  let a := Function.update empty x (some Side.black)
  let b := Function.update a y (some Side.white)
  ∀ z, b z = none →
  let start := place b .black z
  start ∉ ({b,a,empty} : Set Board) →
  let old : Set Board := {start,b,a,empty}
  let p := Side.white
  let guard := fun b : Board => ∃ S E : Finset Point,
      177 ≤ (S ∪ E).card ∧ (∀ x ∈ S, b x = some p) ∧ (∀ e ∈ E, b e = none) ∧
      (∀ e ∈ E, ∃ y, adjacent e y) ∧ (∀ e ∈ E, ∀ y, adjacent e y → y ∈ S) ∧
      ∀ x ∈ S, ∀ d : Point, ∃ y, Relation.ReflTransGen
        (fun a z => adjacent a z ∧ z ∈ S) x y ∧ ∃ e ∈ E, e ≠ d ∧ adjacent y e
  ∃ C : Board → Set Board → Set Board → Prop,
    let finish := fun (b : Board) (D F : Set Board) =>
      (margin b ≤ 7 ∨ ∃ q, b q = none ∧ place b p q ∈ F ∧ guard (place b p q)) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ insert b (insert empty D) →
        guard t ∨ ∃ r, t r = none ∧ place t p r ∈ F \ {t} ∧ guard (place t p r)
    let covered := fun b (A N : Set Board) =>
      guard b ∨ ∃ D F, (C b D F ∨ finish b D F) ∧ D ⊆ A ∧ F ⊆ N
    let play := fun (b : Board) (A N : Set Board) =>
      ∃ q, b q = none ∧
        let t := place b p q
        t ∈ N ∧ covered t (insert t A) (N \ {t})
    (covered start old oldᶜ ∨ play start old oldᶜ) ∧
    ∀ b D F, C b D F →
      let A := insert b (insert empty D)
      (margin b ≤ 7 ∨ play b A F) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ A → covered t (insert t A) (F \ {t}) ∨ play t (insert t A) (F \ {t})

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
/-- If every neighbor is a stone of p, an empty eye or an invading
stone on the point has no path out to any other color. -/
lemma enclosed (b : Board) (p : Side) (e : Point) (h : b e ≠ some p)
    (hn : ∀ y, adjacent e y → b y = some p) (c : Option Side) (hc : c ≠ some p) :
    ¬ reaches b e c := by
  rintro ⟨_, q, path, last⟩
  have same (y : Point) (walk : Relation.ReflTransGen
      (fun x z => adjacent x z ∧ b z = b e) e y) : y = e := by
    induction walk with
    | refl => rfl
    | tail _ hy ih =>
      rw [ih] at hy
      exact (h (hy.2.symm.trans (hn _ hy.1))).elim
  rw [same q path] at last
  obtain ⟨r,hr,he⟩ := last
  exact hc (he.symm.trans (hn r hr))

lemma protect (p : Side) (S E : Finset Point) (b : Board)
    (hs : ∀ x ∈ S, b x = some p)
    (he : ∀ x ∈ E, b x = none)
    (rim : ∀ e ∈ E, ∀ y, adjacent e y → y ∈ S)
    (eyes : ∀ x ∈ S, ∀ d : Point, ∃ y, Relation.ReflTransGen
      (fun a z => adjacent a z ∧ z ∈ S) x y ∧ ∃ e ∈ E, e ≠ d ∧ adjacent y e)
    (q : Point) (v : b q = none) :
    (∀ x ∈ S, place b p.other q x = some p) ∧ (∀ x ∈ E, place b p.other q x = none) := by
  let a := Function.update b q (some p.other)
  have old (x) (hx : x ∈ S) : a x = some p := by
    have ne : x ≠ q := by rintro rfl; exact (by simpa [v] using hs x hx)
    simpa only [a, Function.update_of_ne ne] using hs x hx
  have kept (x) (hx : x ∈ S) : clear a p x = some p := by
    obtain ⟨y, hxy, e, hee, ne, hy⟩ := eyes x hx q
    have hl : reaches a x none := by
      refine ⟨by simp [old x hx], y, ?_, e, hy, ?_⟩
      · refine Relation.ReflTransGen.mono ?_ x y hxy
        exact fun _ z hz => ⟨hz.1, (old z hz.2).trans (old x hx).symm⟩
      · simpa only [a, Function.update_of_ne ne] using he e hee
    simp [clear, hl, old x hx]
  unfold place
  rw [other_other]
  change (∀ x ∈ S, clear (clear a p) p.other x = some p) ∧
    ∀ x ∈ E, clear (clear a p) p.other x = none
  constructor
  · intro x hx
    exact (if_neg (by simp [kept x hx, (other_ne p).symm] :
      ¬(clear a p x = some p.other ∧ ¬reaches (clear a p) x none))).trans (kept x hx)
  · intro e h
    have edge (y) (hy : adjacent e y) := kept y (rim e h y hy)
    by_cases eq : e = q
    · subst e
      have m : clear a p q = some p.other := by simp [clear, a, other_ne]
      have stop := enclosed _ p q (by simp [m, other_ne]) edge none (by simp)
      exact if_pos ⟨m,stop⟩
    · have m : clear a p e = none := by simp [clear, a, Function.update_of_ne eq, he e h]
      exact (if_neg (by simp [m] : ¬(clear a p e = some p.other ∧ ¬reaches (clear a p) e none))).trans m

lemma area (p : Side) (S E : Finset Point) (b : Board)
    (hs : ∀ x ∈ S, b x = some p)
    (he : ∀ x ∈ E, b x = none)
    (near : ∀ e ∈ E, ∃ y, adjacent e y)
    (rim : ∀ e ∈ E, ∀ y, adjacent e y → y ∈ S) :
    (S ∪ E).card ≤ score b p := by
  apply Finset.card_le_card
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases Finset.mem_union.mp hx with h | h
  · exact .inl (hs _ h)
  · obtain ⟨y,hy⟩ := near x h
    have edge (z) (hz : adjacent x z) := hs z (rim x h z hz)
    exact .inr ⟨he _ h, ⟨by simp [he _ h], x, .refl, y, hy, edge y hy⟩,
      enclosed b p x (by simp [he _ h]) edge _ (by simp [other_ne])⟩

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

lemma stable (p : Side) (n : ℕ) :
    let guard := fun b : Board => ∃ S E : Finset Point,
      n ≤ (S ∪ E).card ∧ (∀ x ∈ S, b x = some p) ∧ (∀ e ∈ E, b e = none) ∧
      (∀ e ∈ E, ∃ y, adjacent e y) ∧ (∀ e ∈ E, ∀ y, adjacent e y → y ∈ S) ∧
      ∀ x ∈ S, ∀ d : Point, ∃ y, Relation.ReflTransGen
        (fun a z => adjacent a z ∧ z ∈ S) x y ∧ ∃ e ∈ E, e ≠ d ∧ adjacent y e
    ∀ b, guard b → n ≤ score b p ∧ ∀ q, b q = none → guard (place b p.other q) := by
  intro guard b h
  obtain ⟨S,E,c,hs,he,near,rim,eyes⟩ := h
  refine ⟨c.trans (area p S E b hs he near rim), ?_⟩
  intro q v
  obtain ⟨s,e⟩ := protect p S E b hs he rim eyes q v
  exact ⟨S,E,c,s,e,near,rim,eyes⟩

/-- Interpret two sets of board constraints in the actual superko history.
A label requires the boards in D to be old and those in F to be fresh.
All other boards can be forgotten. A successful defense may discard constraints. -/
lemma of_labels (p : Side) (n : ℕ) (G : Board → Prop)
    (bound : ∀ b, n ≤ score b p → G b)
    (start : Board) (l : List Board) (old : Set Board)
    (hist : ∀ t, t ∈ old ↔ t ∈ l) (hs : start ∈ l) (he : empty ∈ l) :
    let guard := fun b : Board => ∃ S E : Finset Point,
      n ≤ (S ∪ E).card ∧ (∀ x ∈ S, b x = some p) ∧ (∀ e ∈ E, b e = none) ∧
      (∀ e ∈ E, ∃ y, adjacent e y) ∧ (∀ e ∈ E, ∀ y, adjacent e y → y ∈ S) ∧
      ∀ x ∈ S, ∀ d : Point, ∃ y, Relation.ReflTransGen
        (fun a z => adjacent a z ∧ z ∈ S) x y ∧ ∃ e ∈ E, e ≠ d ∧ adjacent y e
    (∃ C : Board → Set Board → Set Board → Prop,
    let finish := fun (b : Board) (D F : Set Board) =>
      (G b ∨ ∃ q, b q = none ∧ place b p q ∈ F ∧ guard (place b p q)) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ insert b (insert empty D) →
        guard t ∨ ∃ r, t r = none ∧ place t p r ∈ F \ {t} ∧ guard (place t p r)
    let covered := fun b (A N : Set Board) =>
      guard b ∨ ∃ D F, (C b D F ∨ finish b D F) ∧ D ⊆ A ∧ F ⊆ N
    let play := fun (b : Board) (A N : Set Board) =>
      ∃ q, b q = none ∧
        let t := place b p q
        t ∈ N ∧ covered t (insert t A) (N \ {t})
    (match p with
     | .black => play start old oldᶜ
     | .white => covered start old oldᶜ ∨ play start old oldᶜ) ∧
    ∀ b D F, C b D F →
      let A := insert b (insert empty D)
      (G b ∨ play b A F) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ A → covered t (insert t A) (F \ {t}) ∨ play t (insert t A) (F \ {t})) →
    Forces p G ⟨start,p,l,0⟩ := by
  intro guard
  have safe (b) (hg : guard b) : G b ∧ ∀ q, b q = none → guard (place b p.other q) := by
    obtain ⟨s,r⟩ := stable p n b hg
    exact ⟨bound b s, r⟩
  rintro ⟨C, h⟩
  let finish := fun (b : Board) (D F : Set Board) =>
      (G b ∨ ∃ q, b q = none ∧ place b p q ∈ F ∧ guard (place b p q)) ∧
      ∀ q, b q = none →
        let t := place b p.other q
        t ∉ insert b (insert empty D) →
        guard t ∨ ∃ r, t r = none ∧ place t p r ∈ F \ {t} ∧ guard (place t p r)
  let covered := fun b (A N : Set Board) =>
    guard b ∨ ∃ D F, (C b D F ∨ finish b D F) ∧ D ⊆ A ∧ F ⊆ N
  let play := fun (b : Board) (A N : Set Board) =>
    ∃ q, b q = none ∧
      let t := place b p q
      t ∈ N ∧ covered t (insert t A) (N \ {t})
  let I := fun (b : Board) (l : List Board) =>
    b ∈ l ∧ empty ∈ l ∧ covered b {t | t ∈ l} {t | t ∉ l}
  have check (b : Board) (D F : Set Board) (c : C b D F ∨ finish b D F) :
      let A := insert b (insert empty D)
      (G b ∨ play b A F) ∧ ∀ q, b q = none →
        let t := place b p.other q
        t ∉ A → covered t (insert t A) (F \ {t}) ∨ play t (insert t A) (F \ {t}) := by
    rcases c with label|last
    · exact h.2 b D F label
    · constructor
      · rcases last.1 with g|⟨q,v,f,w⟩
        · exact .inl g
        · exact .inr ⟨q,v,f,.inl w⟩
      · intro q v t fresh
        rcases last.2 q v fresh with g|⟨r,hv,hf,w⟩
        · exact .inl (.inl g)
        · exact .inr ⟨r,hv,hf,.inl w⟩
  have add (l : List Board) (A N : Set Board) (ha : ∀ t ∈ A, t ∈ l)
      (hn : ∀ t ∈ N, t ∉ l) (u : Board) :
      (∀ t ∈ insert u A, t ∈ u :: l) ∧
      (∀ t ∈ N \ {u}, t ∉ u :: l) := by
    constructor
    · intro t ht
      rcases ht with rfl|ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ha _ ht)
    · rintro t ⟨ht,ne⟩
      exact fun e => (List.mem_cons.mp e).elim ne (hn _ ht)
  have liftMark (l : List Board) (A N : Set Board) (ha : ∀ t ∈ A, t ∈ l)
      (hn : ∀ t ∈ N, t ∉ l) (b : Board) (hb : b ∈ l) (he : empty ∈ l)
      (w : covered b A N) : I b l := by
    refine ⟨hb,he,?_⟩
    rcases w with g | ⟨D,F,c,d,f⟩
    · exact .inl g
    · exact .inr ⟨D,F,c,fun t ht => ha t (d ht),fun t ht => hn t (f ht)⟩
  have liftPlay (l : List Board) (A N : Set Board) (ha : ∀ t ∈ A, t ∈ l)
      (hn : ∀ t ∈ N, t ∉ l) (b : Board) (he : empty ∈ l) (m : play b A N) :
      ∃ q, b q = none ∧ place b p q ∉ l ∧ I (place b p q) (place b p q :: l) := by
    obtain ⟨q,v,n,w⟩ := m
    have u := add l A N ha hn (place b p q)
    exact ⟨q,v,hn _ n,liftMark _ _ _ u.1 u.2 _ List.mem_cons_self (List.mem_cons_of_mem _ he) w⟩
  have inc (b : Board) (l : List Board) (D : Set Board) (hb : b ∈ l) (he : empty ∈ l)
      (d : D ⊆ {t | t ∈ l}) : ∀ t ∈ insert b (insert empty D), t ∈ l := by
    intro t ht
    rcases ht with rfl|rfl|ht
    · exact hb
    · exact he
    · exact d ht
  have won (l : List Board) (b : Board) (hi : I b l) :
      Forces p G ⟨b,p.other,l,0⟩ ∧ Forces p G ⟨b,p,l,0⟩ ∧ Forces p G ⟨b,p,l,1⟩ := by
    refine win_of_closed p G I ?_ ?_ l b hi
    · rintro b l ⟨hb,he,g|⟨D,F,c,d,f⟩⟩
      · exact .inl (safe _ g).1
      · exact (check b D F c).1.imp_right (liftPlay l _ F (inc b l D hb he d)
          (fun _ ht => f ht) b he)
    · rintro b l ⟨hb,he,g|⟨D,F,c,d,f⟩⟩ q v fresh
      · exact .inl ⟨List.mem_cons_self, List.mem_cons_of_mem _ he, .inl ((safe _ g).2 q v)⟩
      · let u := place b p.other q
        have a := inc b l D hb he d
        have n : ∀ t ∈ F, t ∉ l := fun _ ht => f ht
        have r := add l _ F a n u
        have e := List.mem_cons_of_mem u he
        rcases (check b D F c).2 q v (fun x => fresh (a _ x)) with w|m
        · exact .inl (liftMark _ _ _ r.1 r.2 u List.mem_cons_self e w)
        · exact .inr (liftPlay _ _ _ r.1 r.2 u e m)
  have a0 : ∀ t ∈ old, t ∈ l := fun t => (hist t).mp
  have n0 : ∀ t ∈ oldᶜ, t ∉ l := fun t h ht => h ((hist t).mpr ht)
  have step (m : play start old oldᶜ) : Forces p G ⟨start,p,l,0⟩ := by
    obtain ⟨q,v,f,i⟩ := liftPlay _ _ _ a0 n0 start he m
    exact .own rfl (.stone _ q (by simp) v f) (won _ _ i).1
  have seed : covered start old oldᶜ ∨ play start old oldᶜ := by
    cases p with
    | black => exact .inr h.1
    | white => exact h.1
  rcases seed with s|m
  · exact (won _ _ (liftMark _ _ _ a0 n0 start hs he s)).2.1
  · exact step m

/-- Walk along a grid line in either direction. -/
lemma along (R : Point → Point → Prop) (f : Fin 19 → Point)
    (walk : ∀ i j : Fin 19, i.val+1 = j.val ∨ j.val+1 = i.val → R (f i) (f j))
    (i j : Fin 19) : Relation.ReflTransGen R (f i) (f j) := by
  let d (k : Fin 19) := k.val - i.val + (i.val - k.val)
  induction j using (measure d).wf.induction with
  | h j ih =>
    by_cases eq : i = j
    · subst j; exact .refl
    by_cases lt : i.val < j.val
    · let k : Fin 19 := ⟨j.val - 1, by omega⟩
      have dec : d k < d j := by simp only [d,k]; omega
      exact .tail (ih k dec) (walk k j (by left; simp only [k]; omega))
    · let k : Fin 19 := ⟨j.val + 1, by omega⟩
      have dec : d k < d j := by simp only [d,k]; omega
      exact .tail (ih k dec) (walk k j (.inr rfl))

lemma different (i : Fin 19) : ∃ j : Fin 19, j ≠ i := by
  by_cases h : i = 0
  · subst i; exact ⟨1,by decide⟩
  · exact ⟨0,Ne.symm h⟩

/-- Even with any one point removed, a row and a column avoiding it
give a common crossing reachable from every remaining point. -/
lemma around (x y z : Point) (hx : x ≠ z) (hy : y ≠ z) :
    Relation.ReflTransGen (fun a b => adjacent a b ∧ b ≠ z) x y := by
  let R := fun a b => adjacent a b ∧ b ≠ z
  have row (i : Fin 19) (h : i ≠ z.1) (j k : Fin 19) :
      Relation.ReflTransGen R (i,j) (i,k) :=
    along R (fun m => (i,m)) (fun _ _ e => ⟨.inl ⟨rfl,e⟩, fun eq => h (congrArg Prod.fst eq)⟩) j k
  have col (i : Fin 19) (h : i ≠ z.2) (j k : Fin 19) :
      Relation.ReflTransGen R (j,i) (k,i) :=
    along R (fun m => (m,i)) (fun _ _ e => ⟨.inr ⟨rfl,e⟩, fun eq => h (congrArg Prod.snd eq)⟩) j k
  obtain ⟨i,hi⟩ := different z.1
  obtain ⟨j,hj⟩ := different z.2
  have both (u : Point) (ne : u ≠ z) :
      Relation.ReflTransGen R u (i,j) ∧ Relation.ReflTransGen R (i,j) u := by
    by_cases h : u.1 = z.1
    · have k : u.2 ≠ z.2 := fun g => ne (Prod.ext h g)
      exact ⟨(col _ k u.1 i).trans (row _ hi _ j), (row _ hi j u.2).trans (col _ k _ u.1)⟩
    · exact ⟨(row _ h u.2 j).trans (col _ hj _ i), (col _ hj i u.1).trans (row _ h _ u.2)⟩
  exact (both x hx).1.trans (both y hy).2

lemma isolatedReach (b : Board) (p : Side) (x y z : Point)
    (hx : b x = none) (ex : x ≠ z) (ey : y ≠ z) (hy : b y = some p)
    (others : ∀ u, u ≠ z → u ≠ y → b u = none) : reaches b x (some p) := by
  by_contra no
  have extend (u : Point) (path : Relation.ReflTransGen (fun a t => adjacent a t ∧ t ≠ z) x u) :
      Relation.ReflTransGen (fun a t => adjacent a t ∧ b t = b x) x u ∧ b u = none := by
    induction path with
    | refl => exact ⟨.refl,hx⟩
    | @tail u v _ e ih =>
      have ne : v ≠ y := by
        rintro rfl
        exact no ⟨by simp [hx], u, ih.1, v, e.1, hy⟩
      have hv := others v e.2 ne
      exact ⟨.tail ih.1 ⟨e.1,hv.trans hx.symm⟩,hv⟩
  have := (extend y (around _ _ z ex ey)).2
  simp [hy] at this

lemma oneMargin (b : Board) (x : Point) (h : b x = some .black)
    (single : ∀ u, u ≠ x → b u = none) : margin b = 361 := by
  have full : score b .black = 361 := by
    unfold score
    rw [Finset.filter_true_of_mem]
    · simp [Point]
    intro u _
    by_cases e : u = x
    · exact .inl (e.symm ▸ h)
    obtain ⟨i,hi⟩ := different u.1
    obtain ⟨j,hj⟩ := different x.2
    have a : u ≠ (i,j) := fun he => hi (congrArg Prod.fst he.symm)
    have d : x ≠ (i,j) := fun he => hj (congrArg Prod.snd he.symm)
    refine .inr ⟨single _ e, isolatedReach _ _ _ _ _ (single _ e) a d h
      (fun t _ ne => single t ne), ?_⟩
    rintro ⟨_,_,_,z,_,hz⟩
    by_cases eq : z = x
    · simp [eq,h,Side.other] at hz
    · simp [single z eq] at hz
  have := areaBudget b
  unfold margin
  omega

lemma twoScore (b : Board) (p : Side) (x y : Point)
    (h : b x = some p) (k : b y = some p.other)
    (rest : ∀ u, u ≠ x → u ≠ y → b u = none) : score b p = 1 := by
  have xy : x ≠ y := by
    rintro rfl
    exact other_ne p (Option.some.inj (k.symm.trans h))
  unfold score
  apply Finset.card_eq_one.mpr
  refine ⟨x,?_⟩
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_,a|⟨a,_,no⟩⟩
    · by_contra ne
      by_cases ey : u = y
      · exact (other_ne p) (Option.some.inj (k.symm.trans (ey ▸ a)))
      · simp [rest u ne ey] at a
    · by_contra ne
      exact no (isolatedReach b p.other u y x a ne xy.symm k rest)
  · rintro rfl
    exact ⟨Finset.mem_univ _,.inl h⟩

lemma twoMargin (b : Board) (x y : Point) (h : b x = some .black) (k : b y = some .white)
    (rest : ∀ u, u ≠ x → u ≠ y → b u = none) : margin b = 0 := by
  have hb := twoScore b .black x y h k rest
  have hw := twoScore b .white y x k h (fun t i j => rest t j i)
  simp [margin, hb, hw]

lemma neighbor (i : Fin 19) : ∃ j : Fin 19, i.val+1 = j.val ∨ j.val+1 = i.val := by
  by_cases z : i.val = 0
  · exact ⟨1,.inl (by simp [z])⟩
  · exact ⟨⟨i.val - 1, by omega⟩,.inr (by simp; omega)⟩

lemma smallClear (b : Board) (x y : Point) (p : Side)
    (rest : ∀ u, u ≠ x → u ≠ y → b u = none) : clear b p = b := by
  have live (u v : Point) (h : b u = some p)
      (other : ∀ z, z ≠ u → z ≠ v → b z = none) : reaches b u none := by
    obtain ⟨i,hi⟩ := neighbor u.1
    obtain ⟨j,hj⟩ := neighbor u.2
    have ne₁ : i ≠ u.1 := by omega
    have ne₂ : j ≠ u.2 := by omega
    refine ⟨by simp [h],u,.refl,?_⟩
    by_cases q : (i,u.2) = v
    · subst v
      exact ⟨(u.1,j), .inl ⟨rfl,hj⟩,
        other _ (fun e => ne₂ (congrArg Prod.snd e)) (fun e => ne₂ (congrArg Prod.snd e))⟩
    · exact ⟨(i,u.2), .inr ⟨rfl,hi⟩, other _ (fun e => ne₁ (congrArg Prod.fst e)) q⟩
  funext t
  apply if_neg
  rintro ⟨h,no⟩
  by_cases eq : t = x
  · subst t; exact no (live _ _ h rest)
  by_cases f : t = y
  · subst t; exact no (live _ x h (fun z a d => rest z d a))
  simp [rest _ eq f] at h

lemma firstStone (x : Point) :
    place empty .black x = Function.update empty x (some .black) := by
  have s (p : Side) : clear (Function.update empty x (some .black)) p =
      Function.update empty x (some .black) :=
    smallClear _ x x p fun u a _ => by simp [Function.update_of_ne a, empty]
  rw [place, s, s]

lemma secondStone (x y : Point) :
    place (Function.update empty x (some .black)) .white y =
      Function.update (Function.update empty x (some .black)) y (some .white) := by
  let b := Function.update (Function.update empty x (some .black)) y (some .white)
  have s (p : Side) : clear b p = b :=
    smallClear b x y p fun u a d => by simp [b, Function.update_of_ne a, Function.update_of_ne d, empty]
  change clear (clear b Side.white.other) Side.white = b
  rw [s, s]

lemma blackOpening (h : H1) :
    Forces .black (fun b => 7 ≤ margin b) initial := by
  obtain ⟨x, win⟩ := h
  let a := Function.update empty x (some Side.black)
  have single : ∀ u, u ≠ x → a u = none := fun u e => by
    simp [a,Function.update_of_ne e,empty]
  have ax : a x = some .black := by simp [a]
  have fresh : place empty .black x ∉ [empty] := by
    rw [firstStone, List.mem_singleton]
    intro eq
    have z : a x = none := congrFun eq x
    simp [ax] at z
  refine .own rfl (.stone initial x (by decide) rfl fresh) ?_
  change Forces .black _ ⟨place empty .black x,.white,[place empty .black x,empty],0⟩
  rw [firstStone]
  refine .opponent (by intro eq; contradiction) (by simp) ?_
  intro t e
  cases e with
  | pass =>
    refine .own rfl (.pass _ (by simp)) (.terminal rfl ?_)
    change 7 ≤ margin a
    rw [oneMargin a x ax single]
    decide
  | stone y _ v f =>
    have ne : y ≠ x := by
      intro eq
      change a y = none at v
      simp [eq,ax] at v
    change Forces .black _ ⟨place a .white y,.black,[place a .white y,a,empty],0⟩
    rw [show place a .white y = _ from secondStone x y]
    let b := Function.update a y (some Side.white)
    refine of_labels .black 184 (fun b => 7 ≤ margin b) ?_ b [b,a,empty]
      {b,a,empty} (by simp) (by simp) (by simp) (win y ne)
    intro u large
    have := areaBudget u
    unfold margin
    omega

lemma whiteOpening (outside : H2) (inside : H3) :
    Forces .white (fun b => margin b ≤ 7) initial := by
  refine .opponent (by decide) (by decide) ?_
  intro s e
  cases e with
  | pass =>
    refine .own rfl (.pass _ (by decide)) (.terminal rfl ?_)
    change margin empty ≤ 7
    rw [nilMargin]
    decide
  | stone x _ _ _ =>
    let a := Function.update empty x (some Side.black)
    change Forces .white _ ⟨place empty .black x,.white,[place empty .black x,empty],0⟩
    rw [firstStone]
    have answer (y : Point) (ne : y ≠ x)
        (h : let b := Function.update a y (some Side.white)
             ∀ z, b z = none → place b .black z ∉ [b,a,empty] →
             Forces .white (fun u => margin u ≤ 7)
               ⟨place b .black z,.white,[place b .black z,b,a,empty],0⟩) :
        Forces .white (fun b => margin b ≤ 7) ⟨a,.white,[a,empty],0⟩ := by
      let b := Function.update a y (some Side.white)
      have v : a y = none := by simp [a,Function.update_of_ne ne,empty]
      have byy : b y = some .white := by simp [b]
      have bx : b x = some .black := by simp [b,a,Function.update_of_ne ne.symm]
      have other (u : Point) (i : u ≠ x) (j : u ≠ y) : b u = none := by
        simp [b,a,Function.update_of_ne i,Function.update_of_ne j,empty]
      have eq : place a .white y = b := secondStone x y
      have fresh : place a .white y ∉ [a,empty] := by
        rw [eq, List.mem_cons, List.mem_singleton]
        rintro (k|k)
        · have := congrFun k y
          simp [byy,v] at this
        · have := congrFun k y
          simp [byy,empty] at this
      refine .own rfl (.stone _ y (by simp) v fresh) ?_
      change Forces .white _ ⟨place a .white y,.black,[place a .white y,a,empty],0⟩
      rw [eq]
      refine .opponent (by intro eq; contradiction) (by simp) ?_
      intro t st
      cases st with
      | pass =>
        refine .own rfl (.pass _ (by simp)) (.terminal rfl ?_)
        change margin b ≤ 7
        rw [twoMargin b x y bx byy other]
        decide
      | stone z _ vz fz => exact h z vz fz
    by_cases edge : x.1 = 0 ∨ x.1 = 18 ∨ x.2 = 0 ∨ x.2 = 18
    · obtain ⟨y,ne,res⟩ := outside x edge
      refine answer y ne ?_
      intro b z v f
      let u := place b .black z
      refine of_labels .white 177 (fun t => margin t ≤ 7) ?_ u [u,b,a,empty]
        {u,b,a,empty} (by simp) (by simp) (by simp) (res z v (by simpa using f))
      intro t large
      have := areaBudget t
      unfold margin
      omega
    · obtain ⟨y,ne,res⟩ := inside x edge
      refine answer y ne ?_
      intro b z v f
      let u := place b .black z
      refine of_labels .white 177 (fun t => margin t ≤ 7) ?_ u [u,b,a,empty]
        {u,b,a,empty} (by simp) (by simp) (by simp) (res z v (by simpa using f))
      intro t large
      have := areaBudget t
      unfold margin
      omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_what_is_the_perfect_value_of_komi.main :=
  fun h a b => ⟨blackOpening h, whiteOpening a b⟩

end OMA.R_wp_what_is_the_perfect_value_of_komi_R2
