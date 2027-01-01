import OMAStatements.S_mo_132792_c2

open FirstOrder FirstOrder.Language OMA.S_mo_132792_c2

namespace OMA.S_mo_132792_c2
variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
  {X Y : Type} (φ : L.Formula (X ⊕ Y))

private theorem eq_code (a b : Y → M) :
    code φ a = code φ b ↔ fiber φ a = fiber φ b :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := sameFiber φ M) (a := a) (b := b) h⟩

private theorem mem_code (b : Y → M) (x : X → M) :
    incidence φ (code φ b) x ↔ x ∈ fiber φ b := by
  constructor
  · rintro ⟨a, e, hx⟩
    rwa [← (eq_code φ a b).mp e]
  · exact fun hx => ⟨b, rfl, hx⟩

private theorem transport (g : M ≃[L] M) (b : Y → M) (x : X → M) :
    (g ∘ x ∈ fiber φ (g ∘ b)) ↔ x ∈ fiber φ b := by
  change φ.Realize (Sum.elim (g ∘ x) (g ∘ b)) ↔ φ.Realize (Sum.elim x b)
  rw [← Sum.comp_elim]
  exact StrongHomClass.realize_formula g φ

private def liftMap (g : M ≃[L] M) : Imag φ M → Imag φ M :=
  Quotient.lift (fun b => code φ (g ∘ b)) (by
    intro a b hab
    change fiber φ a = fiber φ b at hab
    apply (eq_code φ _ _).mpr
    ext x
    have e : g ∘ (g.symm ∘ x) = x := by funext i; simp
    rw [← e, transport, transport, hab])

private def liftPerm (g : M ≃[L] M) : Equiv.Perm (Imag φ M) where
  toFun := liftMap φ g
  invFun := liftMap φ g.symm
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ b =>
      change code φ (g.symm ∘ (g ∘ b)) = code φ b
      congr 1
      funext i
      simp
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ b =>
      change code φ (g ∘ (g.symm ∘ b)) = code φ b
      congr 1
      funext i
      simp

local instance : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure

private theorem pair_mem (x : Unit → ℕ) :
    x ∈ pairSet ↔ x () = 0 ∨ x () = 1 := by
  unfold pairSet fiber pairFormula
  simp

private theorem no_tuple : ¬ ∃ (n : ℕ) (a : Fin n → ℕ), ∀ g : Equiv.Perm ℕ,
    (∀ i, g (a i) = a i) ↔ preserves pairSet g := by
  rintro ⟨n, a, ha⟩
  have h01 := (ha (Equiv.swap 0 1)).mpr (by
    intro x
    simp only [pair_mem, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> omega)
  have h23 (i : Fin n) : a i ≠ 2 := by
    have h := (ha (Equiv.swap 2 3)).mpr (by
      intro x
      let g := Equiv.swap (2 : ℕ) 3
      have h0 : g 0 = 0 := by simp [g, Equiv.swap_apply_def]
      have h1 : g 1 = 1 := by simp [g, Equiv.swap_apply_def]
      rw [pair_mem, pair_mem]
      change (g (x ()) = 0 ∨ g (x ()) = 1) ↔ _
      have fixed (k : ℕ) (hk : g k = k) : g (x ()) = k ↔ x () = k :=
        ⟨fun e => g.injective (e.trans hk.symm), fun e => (congrArg g e).trans hk⟩
      exact or_congr (fixed 0 h0) (fixed 1 h1)) i
    intro he
    simp [he] at h
  have h02 := (ha (Equiv.swap 0 2)).mp (by
    intro i
    have h0 : a i ≠ 0 := by
      intro he
      simpa [he] using h01 i
    exact Equiv.swap_apply_of_ne_of_ne h0 (h23 i))
  simpa [pair_mem] using h02 (fun _ => 0)

end OMA.S_mo_132792_c2

theorem OMA.solution : type_of% @OMA.S_mo_132792_c2.main := by
  refine ⟨?_, no_tuple⟩
  intro L M inst X Y fx fy φ
  constructor
  · intro b
    refine ⟨code φ b, mem_code φ b, ?_⟩
    intro z
    induction z using Quotient.inductionOn with
    | _ a =>
      intro h
      apply (eq_code φ a b).mpr
      exact Set.ext fun x => (mem_code φ a x).symm.trans (h x)
  · intro g
    refine ⟨liftPerm φ g, ⟨fun _ => rfl, ?_⟩, ?_⟩
    · intro b
      change code φ (g ∘ b) = code φ b ↔ _
      rw [eq_code]
      constructor
      · intro h x
        exact h ▸ transport φ g b x
      · intro h
        ext x
        have e : g ∘ (g.symm ∘ x) = x := by funext i; simp
        rw [← e, transport, h]
    · intro h hh
      apply Equiv.ext
      intro z
      induction z using Quotient.inductionOn with
      | _ b => exact hh.1 b
