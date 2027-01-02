import OMAStatements.S_mo_52355_c2

open Polynomial OMA.S_mo_52355_c2

namespace Pos52355

private lemma emb_inj : Function.Injective embed :=
  (RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) (by
      intro a b h
      change (a : ℚ) = b at h
      exact_mod_cast h))

private lemma nz {p : ℤ[X]} (h : p ≠ 0) : embed p ≠ 0 :=
  fun e => h (emb_inj (e.trans (map_zero embed).symm))

private lemma g1 : good 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

private lemma ga {p q : ℤ[X]} (hp : good p) (hq : good q) : good (p + q) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hp i) (hq i)

private lemma gm {p q : ℤ[X]} (hp : good p) (hq : good q) : good (p * q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp _) (hq _)

private def cone : Subsemiring (RatFunc ℚ) where
  carrier := {f | positiveFraction f}
  zero_mem' := ⟨0, 1, by intro i; simp, g1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, g1, g1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,q,hp,hq,h, rfl⟩ ⟨r,s,hr,hs,k,rfl⟩
    refine ⟨p*s + r*q, q*s, ga (gm hp hs) (gm hr hq), gm hq hs, mul_ne_zero h k, ?_⟩
    rw [div_add_div _ _ (nz h) (nz k), map_add, map_mul, map_mul, map_mul, mul_comm (embed q) (embed r)]
  mul_mem' := by
    rintro _ _ ⟨p,q,hp,hq,h,rfl⟩ ⟨r,s,hr,hs,k,rfl⟩
    exact ⟨p*r, q*s, gm hp hr, gm hq hs, mul_ne_zero h k, by
      rw [div_mul_div_comm, map_mul, map_mul]⟩

private lemma least (T : Subsemiring (RatFunc ℚ)) (hT : ∀ f, reduced f → f ∈ T) :
    cone ≤ T := by
  rintro _ ⟨p,q,hp,hq,h,rfl⟩
  have a := hT (embed p) ⟨p,1,hp,g1,one_ne_zero,isRelPrime_one_right,by simp⟩
  have b := hT ((embed q)⁻¹) ⟨1,q,g1,hq,h,isRelPrime_one_left,by simp⟩
  rw [div_eq_mul_inv]
  exact T.mul_mem a b

private lemma poly_reduced {p : ℤ[X]} (h : reduced (embed p)) : good p := by
  obtain ⟨r,s,hr,hs,k,c,e⟩ := h
  have eq : p * s = r := emb_inj (by rw [map_mul, (eq_div_iff (nz k)).mp e])
  have unit := c.symm.isUnit_of_dvd (show s ∣ r from eq ▸ dvd_mul_left s p)
  obtain ⟨z,hz,rfl⟩ := Polynomial.isUnit_iff.mp unit
  rcases Int.isUnit_iff.mp hz with rfl | rfl
  · simp at eq
    exact eq.symm ▸ hr
  · have := hs 0
    norm_num at this

private lemma forced (T : Subsemiring (RatFunc ℚ)) (hT : ∀ f, reduced f → f ∈ T) :
    ∃ p : ℤ[X], embed p ∈ T ∧ ¬ good p ∧ ¬ reduced (embed p) := by
  have gx : good X := by
    intro i
    rw [coeff_X]
    split <;> simp
  have bad : ¬ good (X^2 - X + 1) := by
    intro h
    have := h 1
    norm_num [coeff_X_pow, coeff_one] at this
  refine ⟨_, least T hT ?_, bad, fun e => bad (poly_reduced e)⟩
  have k : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    simpa using congrArg (fun p : ℤ[X] => p.coeff 0) h
  refine ⟨X^3+1, X+1, ga (by simpa [pow_succ] using gm (gm gx gx) gx) g1,
    ga gx g1,k,?_⟩
  rw [eq_div_iff (nz k), ← map_mul]
  congr 1
  ring

private noncomputable abbrev liftQ := mapRingHom (Int.castRingHom ℚ)

private lemma evPos {p : ℤ[X]} (hp : good p) (k : p ≠ 0) {a : ℝ} (ha : 0 < a) :
    0 < aeval a (liftQ p) := by
  have h : liftQ p ≠ 0 := fun e => nz k (by
    change algebraMap ℚ[X] (RatFunc ℚ) (liftQ p) = 0
    rw [e, map_zero])
  have hc (i : ℕ) : 0 ≤ (liftQ p).coeff i := by
    change 0 ≤ (p.map (Int.castRingHom ℚ)).coeff i
    rw [coeff_map]
    change 0 ≤ (p.coeff i : ℚ)
    exact_mod_cast hp i
  rw [aeval_eq_sum_range]
  apply Finset.sum_pos'
  · exact fun i _ => smul_nonneg (hc i) (pow_nonneg ha.le _)
  · refine ⟨_, Finset.mem_range.mpr (Nat.lt_succ_self (liftQ p).natDegree), ?_⟩
    exact smul_pos (lt_of_le_of_ne (hc _) (leadingCoeff_ne_zero.mpr h).symm) (pow_pos ha _)

private lemma compare (f : RatFunc ℚ) (hf : positiveFraction f) : pointwise f := by
  obtain ⟨p,q,hp,hq,k,rfl⟩ := hf
  intro u v hv e a ha hvan
  have nv : algebraMap ℚ[X] (RatFunc ℚ) v ≠ 0 :=
    fun h => hv (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))
  have cross : liftQ p * v = u * liftQ q := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (nz k) nv).mp e
  have closed : IsClosed {x : ℝ | 0 ≤ aeval x u * aeval x v} :=
    isClosed_le continuous_const (u.continuous_aeval.mul v.continuous_aeval)
  have sub : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | 0 ≤ aeval x u * aeval x v} := by
    intro x hx
    change 0 < x at hx
    change 0 ≤ aeval x u * aeval x v
    have ep : 0 ≤ aeval x (liftQ p) := by
      by_cases h : p = 0
      · simp [h]
      exact (evPos hp h hx).le
    have eq := congrArg (aeval x) cross
    rw [map_mul,map_mul] at eq
    apply nonneg_of_mul_nonneg_left _ (evPos hq k hx)
    calc
      0 ≤ aeval x (liftQ p) * (aeval x v)^2 := mul_nonneg ep (sq_nonneg _)
      _ = aeval x u * aeval x v * aeval x (liftQ q) := by
        rw [sq, ← mul_assoc, eq]
        ring
  have h : 0 ≤ aeval a u * aeval a v :=
    closure_minimal sub closed (by rw [closure_Ioi]; exact ha : a ∈ closure (Set.Ioi (0 : ℝ)))
  rw [← mul_div_mul_right _ _ hvan]
  exact div_nonneg h (mul_self_nonneg _)

private lemma inverse (f : RatFunc ℚ) (hf : positiveFraction f) :
    positiveFraction f⁻¹ := by
  obtain ⟨p,q,hp,hq,_,rfl⟩ := hf
  by_cases h : p = 0
  · rw [h, map_zero, zero_div, inv_zero]
    exact cone.zero_mem
  exact ⟨q,p,hq,hp,h,by rw [inv_div]⟩

private lemma pointed (f : RatFunc ℚ) (hf : positiveFraction f)
    (hn : positiveFraction (-f)) : f = 0 := by
  by_contra h
  have hm : -f * f⁻¹ ∈ cone := cone.mul_mem hn (inverse f hf)
  rw [neg_mul, mul_inv_cancel₀ h] at hm
  have abs := compare _ hm (-1) 1 one_ne_zero (by simp) 1 zero_le_one (by simp)
  norm_num at abs

private lemma strict : ∃ f, pointwise f ∧ ¬ positiveFraction f := by
  let w : ℤ[X] := (X - 1)^2
  have ew (x : ℝ) : aeval x (liftQ w) = (x - 1)^2 := by
    simp [w, liftQ]
  refine ⟨embed w, ?_, ?_⟩
  · intro u v hv e a _ hvan
    have nv : algebraMap ℚ[X] (RatFunc ℚ) v ≠ 0 :=
      fun h => hv (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))
    have eq : liftQ w * v = u := by
      apply RatFunc.algebraMap_injective ℚ
      rw [map_mul]
      exact (eq_div_iff nv).mp e
    rw [← eq, map_mul, mul_div_cancel_right₀ _ hvan, ew]
    exact sq_nonneg _
  · rintro ⟨p,q,hp,hq,k,e⟩
    have eq : w * q = p := emb_inj (by rw [map_mul, (eq_div_iff (nz k)).mp e])
    have hw : w ≠ 0 := by
      intro h
      have := ew 0
      norm_num [h] at this
    have ne : p ≠ 0 := eq ▸ mul_ne_zero hw k
    have h := evPos hp ne (show (0 : ℝ) < 1 by norm_num)
    rw [← eq, map_mul, map_mul, ew] at h
    norm_num at h

end Pos52355

open Pos52355 in
theorem OMA.solution : type_of% @OMA.S_mo_52355_c2.main := by
  refine ⟨⟨cone, fun _ => Iff.rfl, ?_, least⟩, forced, inverse, pointed, compare, strict⟩
  rintro f ⟨p,q,hp,hq,k,_,e⟩
  exact ⟨p,q,hp,hq,k,e⟩
