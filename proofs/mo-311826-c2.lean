import OMAStatements.S_mo_311826_c2

open OMA.S_mo_311826_c2

private theorem descend {R G E X : Type} [CommRing R] [Group G] [Group E]
    (c : Cup R G) (d : Cup R E) (v : X → H R G 1) (w : X → H R E 1)
    (hv : Generates c v) (hw : Generates d w)
    (rel : ∀ n (a : Expr R X n), eval c v a = 0 ↔ eval d w a = 0)
    (n : ℕ) :
    ∃ F : H R G n ≃+ H R E n, ∀ a : Expr R X n, F (eval c v a) = eval d w a := by
  have eqv (a b : Expr R X n) :
      eval c v a = eval c v b ↔ eval d w a = eval d w b := by
    simpa only [eval, sub_eq_zero] using rel n (.sub a b)
  choose rep hr using hv n
  let T := fun x => eval d w (rep x)
  have ht (a : Expr R X n) : T (eval c v a) = eval d w a :=
    (eqv _ _).mp (hr _)
  have inj : Function.Injective T := by
    intro x y h
    exact (hr x).symm.trans (((eqv (rep x) (rep y)).mpr h).trans (hr y))
  have sur : Function.Surjective T := by
    intro y
    obtain ⟨a, rfl⟩ := hw n y
    exact ⟨_, ht a⟩
  have sub (x y : H R G n) : T (x - y) = T x - T y := by
    obtain ⟨a, rfl⟩ := hv n x
    obtain ⟨b, rfl⟩ := hv n y
    rw [ht a, ht b]
    simpa only [eval] using ht (.sub a b)
  refine ⟨{ toEquiv := Equiv.ofBijective T ⟨inj, sur⟩
            map_add' := ?_ }, ht⟩
  intro x y
  change T (x + y) = T x + T y
  apply sub_eq_iff_eq_add.mp
  rw [← sub, add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_311826_c2.main := by
  intro A B E R _ _ _ _ S central nonsplit c d f g compat gen
  let v := firstClass R (A × B)
  let w := firstClass R E ∘ g
  constructor
  · rintro ⟨F, h0, h1, hm⟩
    have transport (n) (a : Expr R (Z1 R (A × B)) n) :
        F n (eval c v a) = eval d w a := by
      induction a with
      | const r => simpa only [eval] using h0 r
      | gen x => simp only [eval, h1, v, w, Function.comp_apply, compat]
      | zero n => simp only [eval, map_zero]
      | sub a b ha hb => simp only [eval, map_sub, ha, hb]
      | cup a b ha hb => simp only [eval, hm, ha, hb]
    constructor
    · intro n y
      obtain ⟨x, rfl⟩ := (F n).surjective y
      obtain ⟨a, rfl⟩ := gen n x
      exact ⟨a, (transport n a).symm⟩
    · intro n a
      change eval c v a = 0 ↔ eval d w a = 0
      rw [← transport n a, map_eq_zero_iff _ (F n).injective]
  · rintro ⟨gen', rel⟩
    choose F hF using descend c d v w gen gen' rel
    refine ⟨F, ?_, ?_, ?_⟩
    · intro r
      simpa only [eval] using hF 0 (.const r)
    · intro x
      refine groupCohomology.H1_induction_on (A := coeff R (A × B)) x ?_
      intro z
      change F 1 (v z) = f (firstClass R (A × B) z)
      rw [compat]
      simpa only [eval, w, Function.comp_apply] using hF 1 (.gen z)
    · intro p q x y
      obtain ⟨a, rfl⟩ := gen p x
      obtain ⟨b, rfl⟩ := gen q y
      change F (p + q) (c.mul p q (eval c v a) (eval c v b)) = _
      have ha := hF p a
      have hb := hF q b
      dsimp only [v] at ha hb ⊢
      rw [ha, hb]
      simpa only [eval, v] using hF (p + q) (.cup a b)
