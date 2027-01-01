import OMAStatements.S_mo_135436_c2

open OMA.S_mo_135436_c2
namespace ConicExample
noncomputable section

open Poly
local instance (n : ℕ) : OfNat (Index 2) n := ⟨(OfNat.ofNat n : Fin 6)⟩

/-- On A ≠ 0 impose AD = B² and AE = BC. Normalizing A to 1 gives
(X + B Y + C Z)² + (F - C²) Z². -/
abbrev cv : Chart (Fin 6) :=
  ⟨var 0, 2, ![sub (mul (var 0) (var 3)) (mul (var 1) (var 1)),
    sub (mul (var 0) (var 4)) (mul (var 1) (var 2))]⟩

def V : Family 2 3 where
  cone := {x | x 0 ≠ 0 ∧ x 0 * x 3 = x 1 * x 1 ∧ x 0 * x 4 = x 1 * x 2}
  inhabited := ⟨![1,0,0,0,0,0], by simp⟩
  punctured := by simp
  scaling := by
    rintro x ⟨ha,hb,hc⟩ t ht
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    refine ⟨mul_ne_zero ht ha, ?_, ?_⟩
    · linear_combination t^2 * hb
    · linear_combination t^2 * hc
  chart := fun _ => cv
  regular := by
    intro x hx
    refine ⟨hx.1, rfl, ?_, ?_⟩
    · intro y hy
      change y 0 ≠ 0 at hy
      simp [cv, Poly.val, Fin.forall_fin_succ, hy, sub_eq_zero]
    · intro b
      refine ⟨![0,0,0,b 0 / x 0,b 1 / x 0,0], ?_⟩
      funext i
      change Fin 2 at i
      fin_cases i <;> simp [Poly.diff, Poly.val] <;> exact mul_div_cancel₀ _ hx.1

/-- The open part A ≠ 0 of the plane spanned by X², XY and Z². -/
abbrev cw : Chart (Fin 6) := ⟨var 0, 3, ![var 2, var 3, var 4]⟩

def W : Family 2 2 where
  cone := {x | x 0 ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0}
  inhabited := ⟨![1,0,0,0,0,0], by simp⟩
  punctured := by simp
  scaling := by
    rintro x ⟨ha,hb,hc,hd⟩ t ht
    simp [ha,hb,hc,hd,ht]
  chart := fun _ => cw
  regular := by
    intro x hx
    refine ⟨hx.1, rfl, ?_, ?_⟩
    · intro y hy
      change y 0 ≠ 0 at hy
      simp [cw, Poly.val, Fin.forall_fin_succ, hy]
    · intro b
      refine ⟨![0,0,b 0,b 1,b 2,0], ?_⟩
      funext i
      change Fin 3 at i
      fin_cases i <;> rfl

open MvPolynomial

theorem singlePoint : Hyp V W := by
  refine ⟨X (0,2), X_ne_zero _, ?_⟩
  intro p _ hp
  rw [eval_X] at hp
  change p 0 2 ≠ 0 at hp
  constructor
  · intro x _ _ b
    refine ⟨![0,0,0,0,0,b 0 / (p 0 2)^2], ?_, ?_⟩
    · change ∀ j : Fin 2, (cv.eqn j).diff x _ = 0
      intro j
      fin_cases j <;> simp [Poly.diff, Poly.val]
    · intro i
      fin_cases i
      simp [ev, hp]
  · intro x _ _ b
    refine ⟨![0,0,0,0,0,b 0 / (p 0 2)^2], ?_, ?_⟩
    · change ∀ j : Fin 3, (cw.eqn j).diff x _ = 0
      intro j
      fin_cases j <;> rfl
    · intro i
      fin_cases i
      simp [ev, hp]

def doubleLine (a b : ℂ) : Fin 6 → ℂ := ![1,a,b,a*a,a*b,b*b]

theorem incidence (a b : ℂ) (p : Point) (h : p 0 + a * p 1 + b * p 2 = 0) :
    ev 2 (doubleLine a b) p = 0 := by
  simp [ev, doubleLine]
  linear_combination (p 0 + a * p 1 + b * p 2) * h

/-- On the supporting line, all tangent conics restrict to multiples of Z². -/
theorem restriction (a b : ℂ) (u : Fin 6 → ℂ)
    (hu : ∀ j, (cv.eqn j).diff (doubleLine a b) u = 0)
    (p : Point) (h : p 0 + a * p 1 + b * p 2 = 0) :
    ev 2 u p = (u 5 - 2*b*u 2 + b^2*u 0) * p 2 ^ 2 := by
  have h₀ := hu 0
  have h₁ := hu 1
  simp [Poly.diff, Poly.val, doubleLine] at h₀ h₁
  have he : p 0 = -a * p 1 - b * p 2 := by linear_combination h
  simp only [ev, he]
  linear_combination p 1 ^ 2 * h₀ + 2 * p 1 * p 2 * h₁


theorem badPair (p : Fin 2 → Point) (hz : p 0 2 ≠ 0)
    (hd : p 0 1 * p 1 2 - p 1 1 * p 0 2 ≠ 0) : ¬ Transverse V p := by
  let a := (p 1 0 * p 0 2 - p 0 0 * p 1 2) / (p 0 1 * p 1 2 - p 1 1 * p 0 2)
  let b := (p 0 0 * p 1 1 - p 1 0 * p 0 1) / (p 0 1 * p 1 2 - p 1 1 * p 0 2)
  have hl : ∀ i, p i 0 + a * p i 1 + b * p i 2 = 0 := by
    intro i
    have ha := div_mul_cancel₀ (p 1 0 * p 0 2 - p 0 0 * p 1 2) hd
    have hb := div_mul_cancel₀ (p 0 0 * p 1 1 - p 1 0 * p 0 1) hd
    apply mul_right_cancel₀ hd
    dsimp only [a,b]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · linear_combination p 0 1 * ha + p 0 2 * hb
    · linear_combination p 1 1 * ha + p 1 2 * hb
  intro ht
  have hm : doubleLine a b ∈ V.cone := by
    change (1 : ℂ) ≠ 0 ∧ 1 * (a*a) = a*a ∧ 1 * (a*b) = a*b
    simp
  obtain ⟨u, hu, he⟩ := ht _ hm (fun i => incidence a b _ (hl i)) ![0,1]
  have h₀ := (restriction a b u hu _ (hl 0)).symm.trans (he 0)
  have h₁ := (restriction a b u hu _ (hl 1)).symm.trans (he 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  have hc := (mul_eq_zero.mp h₀).resolve_right (pow_ne_zero 2 hz)
  rw [hc, zero_mul] at h₁
  exact zero_ne_one h₁

/-- Every principal open proposed for transversality meets the open
where the two points determine a line with nonzero X coefficient. -/
theorem noGenericPair : ¬ Generic 2 (Transverse V) := by
  rintro ⟨F, hF, good⟩
  let D : MvPolynomial (Fin 2 × Fin 3) ℂ :=
    X (0,1) * X (1,2) - X (1,1) * X (0,2)
  have hD : D ≠ 0 := by
    intro h
    have he := congrArg (eval (fun ij : Fin 2 × Fin 3 =>
      if ij.1.val + 1 = ij.2.val then (1 : ℂ) else 0)) h
    norm_num [D] at he
  apply mul_ne_zero (mul_ne_zero hF (X_ne_zero (0,2))) hD
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra hn
  rw [map_mul, map_mul, eval_X] at hn
  have hf := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hz := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hd := right_ne_zero_of_mul hn
  simp only [D, map_sub, map_mul, eval_X] at hd
  let p : Fin 2 → Point := fun i j => x (i,j)
  apply badPair p hz hd
  refine good p ?_ hf
  intro i hi
  change p 0 1 * p 1 2 - p 1 1 * p 0 2 ≠ 0 at hd
  fin_cases i
  · exact hz (congrFun hi 2)
  · apply hd
    change p 1 = 0 at hi
    simp [hi]

end
end ConicExample

open ConicExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135436_c2.main) := by
  intro allParts
  exact noGenericPair (allParts.2.1 2 2 V W singlePoint)
