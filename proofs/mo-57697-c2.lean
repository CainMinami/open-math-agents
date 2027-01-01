import OMAStatements.S_mo_57697_c2

open PowerSeries OMA.S_mo_57697_c2

namespace LiftSeries

variable {R : Type} [Semiring R] {n : ℕ}

/-- The change from G to F at degree n is represented by the first jet J. -/
structure Change (n : ℕ) (F G J : PowerSeries R) : Prop where
  base : coeff 0 G = coeff 0 J
  lower : ∀ i < n, coeff i F = coeff i G
  top : coeff n F = coeff n G + coeff 1 J

variable {F G J U V W : PowerSeries R}

lemma Change.add (h : Change n F G J) (k : Change n U V W) :
    Change n (F + U) (G + V) (J + W) := by
  constructor
  · simp only [map_add, h.base, k.base]
  · intro i hi
    simp only [map_add, h.lower i hi, k.lower i hi]
  · simp only [map_add, h.top, k.top]
    ac_rfl

lemma Change.mul (hn : 0 < n) (h : Change n F G J) (k : Change n U V W) :
    Change n (F * U) (G * V) (J * W) := by
  constructor
  · have e := h.base
    have d := k.base
    simp only [coeff_zero_eq_constantCoeff] at e d ⊢
    rw [map_mul, map_mul, e, d]
  · intro i hi
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨p,q⟩ hp
    have hpq : p + q = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    dsimp
    rw [h.lower p (by omega), k.lower q (by omega)]
  · have first : coeff 1 (J * W) = coeff 1 J * coeff 0 W + coeff 0 J * coeff 1 W := by
      have e : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by rfl
      rw [coeff_mul, e, Finset.sum_insert (by simp), Finset.sum_singleton, add_comm]
    rw [coeff_mul, coeff_mul, first]
    let s := Finset.HasAntidiagonal.antidiagonal n
    calc
      _ = ∑ x ∈ s, (coeff x.1 G * coeff x.2 V +
          ((if (n,0) = x then coeff 1 J * coeff 0 W else 0) +
           (if (0,n) = x then coeff 0 J * coeff 1 W else 0))) := by
        apply Finset.sum_congr rfl
        rintro ⟨p,q⟩ hp
        have hpq : p + q = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases ep : p = n
        · subst p
          have eq : q = 0 := by omega
          subst q
          simp [hn.ne', Ne.symm hn.ne', h.top, k.lower 0 hn, k.base, add_mul]
        by_cases eq : q = n
        · subst q
          have ez : p = 0 := by omega
          subst p
          simp [hn.ne', Ne.symm hn.ne', k.top, h.lower 0 hn, h.base, mul_add]
        simp [Ne.symm ep, Ne.symm eq, h.lower p (by omega), k.lower q (by omega)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp [s, Finset.HasAntidiagonal.mem_antidiagonal]

lemma change_eval (hn : 0 < n) (h : Change n F G J) (H : Polynomial (PowerSeries R)) :
    Change n (H.eval F) (H.eval G) (H.eval₂ (C.comp constantCoeff) J) := by
  induction H using Polynomial.induction_on with
  | C x =>
    rw [Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval₂_C, RingHom.comp_apply]
    constructor
    · simp [coeff_zero_eq_constantCoeff]
    · exact fun _ _ => rfl
    · simp
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval₂_add]
    exact hp.add hq
  | monomial i x ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.eval_mul_X, Polynomial.eval_mul_X,
      Polynomial.eval₂_mul_X]
    exact ih.mul hn h

end LiftSeries

open LiftSeries

lemma LiftSeries.eval_zero {R : Type} [Semiring R] (H : Polynomial (PowerSeries R))
    (F : PowerSeries R) : constantCoeff (H.eval F) = H.eval₂ constantCoeff (constantCoeff F) := by
  induction H using Polynomial.induction_on with
  | C x => rw [Polynomial.eval_C, Polynomial.eval₂_C]
  | add p q hp hq => rw [Polynomial.eval_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial i x ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.eval_mul_X, map_mul, ih, Polynomial.eval₂_mul_X]

theorem OMA.solution : type_of% @OMA.S_mo_57697_c2.main := by
  intro R inst H a ha solve
  choose f hf using solve
  let step : (n : ℕ) → ((i : ℕ) → i < n → R) → R :=
    fun n prev => if n = 0 then a else
      f (coeff n (H.eval (mk fun i => if hi : i < n then prev i hi else 0)))
  let u : ℕ → R := fun n => Nat.strongRecOn (motive := fun _ => R) n step
  have recu (n : ℕ) : u n = step n (fun i _ => u i) := Nat.strongRecOn_eq step n
  have u0 : u 0 = a := by rw [recu]; simp [step]
  refine ⟨mk u, by rw [constantCoeff_mk, u0], ?_⟩
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    rw [coeff_zero_eq_constantCoeff, eval_zero, constantCoeff_mk, u0, ha]
  have pos := Nat.pos_of_ne_zero hn
  let G : PowerSeries R := mk fun i => if i < n then u i else 0
  have un : u n = f (coeff n (H.eval G)) := by
    exact (recu n).trans (by simp [step, hn, G])
  have h : Change n (mk u) G (C a + C (u n) * X) := by
    constructor
    · simp [G, coeff_zero_eq_constantCoeff, pos, u0]
    · intro i hi
      simp [G, hi]
    · rw [map_add, coeff_succ_mul_X]
      simp [G]
  rw [(change_eval pos h H).top, coeff_mk]
  change u n = coeff n (H.eval G) + coeff 1 (jet H a (u n))
  rw [un]
  exact hf _
