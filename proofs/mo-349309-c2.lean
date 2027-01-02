import OMAStatements.S_mo_349309_c2

open OMA.S_mo_349309_c2

private def flipZ : (A : Reg) → Basis A ≃ Basis A
  | .empty => Equiv.refl Unit
  | .bit => (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  | .tensor A B => Equiv.prodCongr (flipZ A) (flipZ B)

private def SymZ {A B : Reg} (M : MapZ A B) : Prop :=
  ∃ u : ℂ, ∀ y x, M (flipZ B y) (flipZ A x) = u * star (M y x)

private theorem wiring {A B : Reg} (f : Basis A → Basis B)
    (h : ∀ x, f (flipZ A x) = flipZ B (f x)) :
    SymZ (wire (A := A) (B := B) f) := by
  refine ⟨1, fun y x => ?_⟩
  classical
  unfold wire
  rw [h]
  simp [apply_ite star]

private theorem invariantZ {A B : Reg} {M : MapZ A B} (g : Generated M) :
    SymZ M := by
  induction g with
  | copy =>
    refine ⟨1, ?_⟩
    intro (y : Bool × Bool) (x : Bool)
    obtain ⟨a,b⟩ := y
    cases a <;> cases b <;> cases x <;> (first | change (1 : ℂ) = 1 * star (1 : ℂ); simp | change (0 : ℂ) = 1 * star (0 : ℂ); simp)
  | delete => exact ⟨1, by intros; simp [deleteZ]⟩
  | phase z hz =>
    refine ⟨z, ?_⟩
    intro (y : Bool) (x : Bool)
    change phaseZ z (!y) (!x) = z * star (phaseZ z y x)
    cases y <;> cases x <;> simp only [phaseZ, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false, Bool.true_eq_false, star_one, star_zero, mul_one, mul_zero, hz]
  | ident => exact wiring _ (fun _ => rfl)
  | swap => exact wiring _ (fun _ => rfl)
  | assoc => exact wiring _ (fun _ => rfl)
  | unitL => exact wiring _ (fun _ => rfl)
  | dagger _ ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨star u, fun y x => ?_⟩
    simp [Matrix.conjTranspose_apply, h, mul_comm]
  | scale c _ ih =>
    obtain ⟨u,h⟩ := ih
    by_cases hc : c = 0
    · exact ⟨0, by intros; simp [hc]⟩
    refine ⟨c * u / star c, fun y x => ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, h, star_mul]
    have hn : star c ≠ 0 := by simpa using hc
    field_simp
  | @comp A B C M N _ _ ih ik =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,k⟩ := ik
    refine ⟨u*v, fun y x => ?_⟩
    simp only [Matrix.mul_apply, star_sum, Finset.mul_sum]
    apply Fintype.sum_equiv (flipZ B).symm
    intro i
    generalize hi : (flipZ B).symm i = j
    have e := (flipZ B).symm_apply_eq.mp hi
    rw [e, h, k, star_mul]
    ring
  | @tensor A B C D M N _ _ ih ik =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,k⟩ := ik
    refine ⟨u*v, fun y x => ?_⟩
    change M (flipZ B y.1) (flipZ A x.1) * N (flipZ D y.2) (flipZ C x.2) =
      u*v * star (M y.1 x.1 * N y.2 x.2)
    rw [h,k,star_mul]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349309_c2.main) := by
  intro full
  let P : Matrix Bool Bool ℝ := fun y _ => if y then 0 else 1
  have g := full .bit .bit P (by intro y x; cases (y : Bool) <;> simp [P])
    (by intro x; change ∑ y : Bool, P y x = 1; simp [P])
  obtain ⟨u,h⟩ := invariantZ g
  have bad := h true true
  change Complex.ofReal 1 = u * star (Complex.ofReal 0) at bad
  simp at bad
