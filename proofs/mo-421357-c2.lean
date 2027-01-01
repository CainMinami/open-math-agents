import OMAStatements.S_mo_421357_c2

open OMA.S_mo_421357_c2
namespace Solution421357
variable {G M : Type} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
  [IsTopologicalGroup G] [IsTopologicalGroup M] {ρ : G →* MulAut M}
  {A B C : System2 ρ}

lemma forward (h : Change A B) : ExtIso A B := by
  obtain ⟨b, cb, ub, t, f⟩ := h
  let e : (M × G) ≃ₜ (M × G) :=
    { toFun := fun p => (p.1 * b p.2, p.2)
      invFun := fun p => (p.1 * (b p.2)⁻¹, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e, fun x => ?_, fun p => rfl, ?_⟩
  · change (x * b 1, (1 : G)) = _
    rw [ub, mul_one]
  rintro ⟨x,g⟩ ⟨y,k⟩
  refine Prod.ext ?_ rfl
  change x * A.a g y * A.f g k * b (g*k) =
    x * b g * B.a g (y * b k) * B.f g k
  rw [mul_assoc _ (A.f g k), f, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (A.a g y), t]
  simp only [mul_assoc]

lemma backward (h : ExtIso A B) : Change A B := by
  obtain ⟨e, u, p, m⟩ := h
  let b := fun g : G => (e (1,g)).1
  have v (g : G) : e (1,g) = (b g,g) := Prod.ext rfl (p _)
  have w (x : M) (g : G) : e (x,g) = (x * b g,g) := by
    have z := m (x,1) (1,g)
    rw [u, v g] at z
    simpa [prod2, A.left, B.left, B.unit] using z
  refine ⟨b, by unfold b; fun_prop, by unfold b; rw [u], ?_, ?_⟩
  · intro g x
    have z := m (1,g) (x,1)
    rw [v, u] at z
    simpa [prod2, A.right, B.right, w] using congrArg Prod.fst z
  · intro g k
    have z := m (1,g) (1,k)
    rw [v g, v k] at z
    simpa [prod2, w] using congrArg Prod.fst z

lemma chain (h : ExtIso A B) (k : ExtIso B C) : ExtIso A C := by
  obtain ⟨e,u,p,m⟩ := h
  obtain ⟨d,v,q,n⟩ := k
  exact ⟨e.trans d, fun x => (congrArg d (u x)).trans (v x),
    fun x => (q _).trans (p x), fun x y => (congrArg d (m x y)).trans (n _ _)⟩

lemma rev (h : ExtIso A B) : ExtIso B A := by
  obtain ⟨e,u,p,m⟩ := h
  refine ⟨e.symm, fun x => e.injective (by rw [e.apply_symm_apply, u]), ?_, ?_⟩
  · intro x
    simpa using (p (e.symm x)).symm
  · intro x y
    apply e.injective
    rw [e.apply_symm_apply, m, e.apply_symm_apply, e.apply_symm_apply]

lemma classify (A B : System2 ρ) : cls A = cls B ↔ ExtIso A B := by
  constructor
  · intro h
    let P : H2 ρ → Prop := Quot.lift (ExtIso A) (by
      intro X Y r
      exact propext ⟨fun k => chain k (forward r), fun k => chain k (rev (forward r))⟩)
    change P (cls B)
    rw [← h]
    change ExtIso A A
    exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · exact fun h => Quot.sound (backward h)

lemma splitClass (A : System2 ρ) (b : G → M) (cb : Continuous b)
    (hb : ∀ g h, b (g*h) = b g * A.a g (b h) * A.f g h) :
    Neutral (cls A) := by
  have ub : b 1 = 1 := by
    have z := hb 1 1
    simp [A.unit, A.left] at z
    exact z
  let d := fun g => MulAut.conj (b g) * A.a g
  have D (g : G) (x : M) : d g x = b g * A.a g x * (b g)⁻¹ := rfl
  have T (g : G) (x : M) : d g x * b g = b g * A.a g x := by rw [D]; group
  have L (g h : G) (x : M) : d g (d h x) = d (g*h) x := by
    suffices d g (d h x) * b (g*h) = d (g*h) x * b (g*h) from mul_right_cancel this
    rw [T (g*h), hb]
    calc
      _ = (d g (d h x) * b g) * A.a g (b h) * A.f g h := by simp only [mul_assoc]
      _ = b g * A.a g (d h x * b h) * A.f g h := by rw [T, map_mul, mul_assoc (b g)]
      _ = _ := by
        rw [T, map_mul]
        simp only [mul_assoc]
        rw [A.twist]
  let B : System2 ρ :=
    { a := d
      f := fun _ _ => 1
      ca := by
        simp only [D]
        exact ((cb.comp continuous_fst).mul A.ca).mul (cb.comp continuous_fst).inv
      cf := continuous_const
      band := by
        intro g
        obtain ⟨u,hu⟩ := A.band g
        exact ⟨b g * u, fun x => by rw [D, hu]; group⟩
      unit := by intro x; simp [D, ub, A.unit]
      left := fun _ => rfl
      right := fun _ => rfl
      twist := by intro g h x; simp [L]
      coc := by intros; simp }
  refine ⟨B, Quot.sound ?_, fun _ _ => rfl⟩
  change Change B A
  exact ⟨b, cb, ub, T, fun g h => (one_mul _).trans (hb g h)⟩

end Solution421357

open Solution421357

theorem OMA.solution : type_of% @OMA.S_mo_421357_c2.main := by
  intro G M _ _ _ _ _ _ ρ _ A
  refine ⟨?_, classify A, ?_⟩
  · rintro ⟨x,g⟩ ⟨y,h⟩ ⟨z,k⟩
    simp only [prod2, Prod.mk.injEq, map_mul, mul_assoc, A.coc]
    rw [← mul_assoc (A.a g (A.a h z)), A.twist]
    simp only [mul_assoc, and_self]
  constructor
  · rintro ⟨B, eq, hf⟩
    obtain ⟨e, _, p, m⟩ := (classify B A).mp eq
    refine ⟨fun g => e (1,g), by fun_prop, fun g => p _, ?_⟩
    intro g h
    rw [← m]
    simp [prod2, hf]
  · rintro ⟨s, cs, ps, ms⟩
    apply splitClass A (fun g => (s g).1) cs.fst
    intro g h
    rw [ms]
    simp only [prod2, ps]
