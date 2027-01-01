import OMAStatements.S_mo_280908_c2

namespace OMA.S_mo_280908_c2
variable {n : ℕ} {p : Label n → Point}

private theorem normalize (hp : Distinct p) (σ : Equiv.Perm (Label n)) :
    ratios (frame (ratios p) ∘ σ.symm) = ratios (p ∘ σ.symm) := by
  let a := p none
  let b := p (some none)
  let c := p (some (some none))
  let X := fun x => bracket x b * bracket c a
  let Y := fun x => bracket x a * bracket c b
  have ca : bracket c a ≠ 0 := hp _ _ (by simp)
  have cb : bracket c b ≠ 0 := hp _ _ (by simp)
  have ab : bracket a b ≠ 0 := hp _ _ (by simp)
  have ba : bracket b a ≠ 0 := hp _ _ (by simp)
  let q := frame (ratios p)
  have liftPoint (i : Label n) : ∃ s : ℂ, s ≠ 0 ∧
      (q i).1 = s * X (p i) ∧ (q i).2 = s * Y (p i) := by
    rcases i with _ | (_ | (_ | i))
    · refine ⟨(X a)⁻¹, inv_ne_zero (mul_ne_zero ab ca), ?_, ?_⟩
      · exact (inv_mul_cancel₀ (mul_ne_zero ab ca)).symm
      · change (0 : ℂ) = _ * (bracket a a * _)
        simp [bracket, mul_comm]
    · refine ⟨(Y b)⁻¹, inv_ne_zero (mul_ne_zero ba cb), ?_, ?_⟩
      · change (0 : ℂ) = _ * (bracket b b * _)
        simp [bracket, mul_comm]
      · exact (inv_mul_cancel₀ (mul_ne_zero ba cb)).symm
    · refine ⟨(Y c)⁻¹, inv_ne_zero (mul_ne_zero ca cb), ?_, ?_⟩
      · change (1 : ℂ) = (Y c)⁻¹ * X c
        rw [show X c = Y c from mul_comm _ _]
        exact (inv_mul_cancel₀ (mul_ne_zero ca cb)).symm
      · exact (inv_mul_cancel₀ (mul_ne_zero ca cb)).symm
    · let j : Label n := some (some (some i))
      have hy : Y (p j) ≠ 0 := mul_ne_zero (hp j none (by simp [j])) cb
      refine ⟨(Y (p j))⁻¹, inv_ne_zero hy, ?_, (inv_mul_cancel₀ hy).symm⟩
      change X (p j) / Y (p j) = _ * _
      rw [div_eq_mul_inv, mul_comm]
  choose s hs hx hy using liftPoint
  let k := bracket b a * bracket c a * bracket c b
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero ba ca) cb
  have det (i j : Label n) :
      bracket (q i) (q j) = s i * s j * k * bracket (p i) (p j) := by
    unfold bracket
    rw [hx, hy, hx, hy]
    simp only [X, Y, k, bracket]
    ring
  have four (i j l m : Label n) :
      (bracket (q i) (q j) * bracket (q l) (q m)) /
        (bracket (q i) (q m) * bracket (q l) (q j)) =
      (bracket (p i) (p j) * bracket (p l) (p m)) /
        (bracket (p i) (p m) * bracket (p l) (p j)) := by
    rw [det, det, det, det]
    let t := s i * s j * s l * s m * k * k
    have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (hs i) (hs j)) (hs l)) (hs m)) hk) hk
    rw [← mul_div_mul_left (bracket (p i) (p j) * bracket (p l) (p m))
      (bracket (p i) (p m) * bracket (p l) (p j)) ht]
    unfold t
    congr 1 <;> ring
  funext i
  exact four (σ.symm (some (some (some i)))) (σ.symm (some none))
    (σ.symm (some (some none))) (σ.symm none)

private theorem relabel (hp : Distinct p) (σ : Equiv.Perm (Label n)) :
    Distinct (p ∘ σ.symm) :=
  fun _ _ h => hp _ _ (σ.symm.injective.ne h)

private noncomputable def act (σ : Equiv.Perm (Label n)) (z : Tuples n) : Tuples n :=
  ⟨ratios (frame z.val ∘ σ.symm), by
    obtain ⟨p, hp, he⟩ := z.property
    exact ⟨p ∘ σ.symm, relabel hp σ, by rw [← he, normalize hp]⟩⟩

private theorem evalAct (σ : Equiv.Perm (Label n)) (z : Tuples n)
    (hp : Distinct p) (he : ratios p = z.val) :
    (act σ z).val = ratios (p ∘ σ.symm) := by
  change ratios (frame z.val ∘ σ.symm) = _
  rw [← he, normalize hp]

private theorem unitAct (z : Tuples n) : act 1 z = z := by
  obtain ⟨p, hp, he⟩ := z.property
  exact Subtype.ext ((evalAct 1 z hp he).trans he)

private theorem compAct (σ τ : Equiv.Perm (Label n)) (z : Tuples n) :
    act (σ * τ) z = act σ (act τ z) := by
  obtain ⟨p, hp, he⟩ := z.property
  apply Subtype.ext
  rw [evalAct (σ * τ) z hp he, evalAct σ _ (relabel hp τ) (evalAct τ z hp he).symm]
  rfl

private noncomputable def permAct (σ : Equiv.Perm (Label n)) : Equiv.Perm (Tuples n) where
  toFun := act σ
  invFun := act σ⁻¹
  left_inv z := by rw [← compAct, inv_mul_cancel, unitAct]
  right_inv z := by rw [← compAct, mul_inv_cancel, unitAct]

end OMA.S_mo_280908_c2

open OMA.S_mo_280908_c2

theorem OMA.solution : type_of% @OMA.S_mo_280908_c2.main := by
  intro n _
  refine ⟨{ toFun := permAct
            map_one' := Equiv.ext unitAct
            map_mul' := fun σ τ => Equiv.ext (compAct σ τ) }, ?_⟩
  intro σ z
  exact ⟨rfl, fun _ hp he => evalAct σ z hp he⟩
