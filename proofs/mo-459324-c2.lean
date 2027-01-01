import OMAStatements.S_mo_459324_c2

open CategoryTheory Filter OMA.S_mo_459324_c2

private theorem smaller {A B : Event} (h : Negligible B)
    (sub : ∀ n r, A n r → B n r) : Negligible A := by
  classical
  intro d c
  filter_upwards [h d c] with n hn
  filter_upwards [hn] with k hk
  have le : hits A n k ≤ hits B n k := by
    apply Finset.card_le_card
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub n _ (Finset.mem_filter.mp hb).2⟩
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right c le)) hk

private theorem combine {A B C : Event} (ha : Negligible A) (hb : Negligible B)
    (sub : ∀ n r, C n r → A n r ∨ B n r) : Negligible C := by
  classical
  intro d c
  filter_upwards [ha d (2*c), hb d (2*c)] with n hn hm
  filter_upwards [hn, hm] with k hk hl
  have le : hits C n k ≤ hits A n k + hits B n k := by
    unfold hits
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro b h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact sub n _ h
  have bound := Nat.mul_le_mul_right ((n+1)^d) (Nat.mul_le_mul_right c le)
  rw [add_mul, add_mul] at bound
  simp only [show ∀ a b : ℕ, a * (2*c) * b = 2 * (a*c*b) from fun a b => by ring] at hk hl
  omega

private theorem impossible {E : Event} (h : ∀ n r, ¬ E n r) : Negligible E := by
  intro d c
  exact Eventually.of_forall fun n => Eventually.of_forall fun k => by simp [hits, h]

private def relation (X : Space) : Setoid (Sample X) where
  r := Close
  iseqv := by
    constructor
    · intro x
      exact impossible (fun _ _ h => h rfl)
    · intro x y h
      exact smaller h (fun _ _ e => Ne.symm e)
    · intro x y z h g
      apply combine h g
      intro n r e
      by_cases a : x.val n r = y.val n r
      · exact Or.inr (fun b => e (a.trans b))
      · exact Or.inl a

private def ensembles : Model where
  obj X := Quotient (relation X)
  q X := Quotient.mk (relation X)
  onto _ := Quotient.mk_surjective
  eq_iff _ _ _ := ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩
  arrow f := TypeCat.ofHom (Quotient.map f.onSample (by
    intro x y h
    change Close x y at h
    change Close _ _
    exact smaller h (fun n r e a => e (congrArg (f.eval n) a))))
  action _ _ := rfl

/-- Keep y only on the event of equal destinations. The other branch
copies x, so destination equality becomes unconditional. -/
private def masked {X Y : Space} (f : Efficient X Y) (x y : Sample X) : Sample X where
  val n r := if f.eval n (x.val n r) = f.eval n (y.val n r) then y.val n r else x.val n r
  time := PPT.branch (f.onSample x).time (f.onSample y).time y.time x.time
  valid n r := by split <;> first | exact y.valid n r | exact x.valid n r

private theorem equalOut (D : Model) {X Y : Space} (f : Efficient X Y) (x y : Sample X) :
    D.arrow f (D.q X x) = D.arrow f (D.q X y) ↔
    Negligible (fun n r => f.eval n (x.val n r) ≠ f.eval n (y.val n r)) := by
  rw [D.action, D.action, D.eq_iff]
  rfl

private theorem criterion (D : Model) {X Y T : Space} (f : Efficient X Y)
    (g : D.obj X ⟶ D.obj T) (b : ℕ → Bits → Bits)
    (act : ∀ x y : Sample X, g (D.q X x) = g (D.q X y) ↔
      Negligible (fun n r => b n (x.val n r) ≠ b n (y.val n r))) :
    (∀ x y : Sample X, Negligible (fun n r =>
      f.eval n (x.val n r) = f.eval n (y.val n r) ∧ b n (x.val n r) ≠ b n (y.val n r))) ↔
    ∀ x y : D.obj X, D.arrow f x = D.arrow f y → g x = g y := by
  constructor
  · intro h u v
    obtain ⟨x, rfl⟩ := D.onto X u
    obtain ⟨y, rfl⟩ := D.onto X v
    rw [equalOut, act]
    intro e
    apply combine e (h x y)
    intro n r bad
    exact or_iff_not_imp_left.mpr fun a => ⟨not_not.mp a, bad⟩
  · intro h x y
    have e : D.arrow f (D.q X x) = D.arrow f (D.q X (masked f x y)) := by
      rw [equalOut]
      apply impossible
      intro n r
      simp only [masked, not_not]
      split
      · assumption
      · rfl
    apply smaller ((act x _).mp (h _ _ e))
    intro n r bad
    simp only [masked, if_pos bad.1]
    exact bad.2

private theorem pointwise {X Y T : Type} (f : X ⟶ Y) (g : X ⟶ T) :
    (∀ x y : X, f x = f y → g x = g y) ↔
    ∀ (Z : Type) (u v : Z ⟶ X), u ≫ f = v ≫ f → u ≫ g = v ≫ g := by
  constructor
  · intro h Z u v e
    apply ConcreteCategory.hom_ext
    intro z
    exact h (u z) (v z) (ConcreteCategory.congr_hom e z)
  · intro h x y e
    have a := h Unit (TypeCat.ofHom fun _ => x) (TypeCat.ofHom fun _ => y)
      (ConcreteCategory.hom_ext _ _ fun _ => e)
    exact ConcreteCategory.congr_hom a ()

theorem OMA.solution : type_of% @OMA.S_mo_459324_c2.main := by
  let D := ensembles
  refine ⟨D, ?_, ?_⟩
  · intro M C P s
    exact (criterion D s.dst (D.arrow s.msg) s.msg.eval (equalOut D s.msg)).trans
      (pointwise (D.arrow s.dst) (D.arrow s.msg))
  · intro X Y h
    rw [mono_iff_injective]
    have e := criterion D h (T := X) (𝟙 (D.obj X)) (fun _ x => x) (D.eq_iff X)
    exact e.trans ⟨fun a {_ _} => a _ _, fun a _ _ eq => a eq⟩
