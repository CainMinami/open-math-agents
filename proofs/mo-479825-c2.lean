import OMAStatements.S_mo_479825_c2

open OMA.S_mo_479825_c2 MvPolynomial
namespace HL
noncomputable section
variable {n : ℕ} {K : Type} [Field K]
abbrev P (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K

def collapse (p : Fin n × Fin n) : P n K →+* P n K :=
  (Polynomial.evalRingHom (X p.2)).comp (liftVar p.1)

lemma collapse_X (p : Fin n × Fin n) (k : Fin n) :
    collapse p (X k : P n K) = X (if k = p.1 then p.2 else k) := by
  by_cases h : k = p.1 <;> simp [collapse, liftVar, h]

lemma restore (i : Fin n) (f : P n K) :
    Polynomial.eval (X i) (liftVar i f) = f := by
  have h : (Polynomial.evalRingHom (X i)).comp (liftVar i) = RingHom.id (P n K) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [liftVar]
    · intro k
      by_cases hk : k = i <;> simp [liftVar, hk]
  exact DFunLike.congr_fun h f

lemma factor (p : Fin n × Fin n) (f : P n K) (h : collapse p f = 0) :
    (X p.1 - X p.2) * divide p f = f := by
  have e := Polynomial.mul_divByMonic_eq_iff_isRoot (p := liftVar p.1 f) (a := X p.2) |>.mpr h
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, restore, divide] using congrArg (Polynomial.eval (X p.1)) e

lemma vanish {R : Type} [CommRing R] (t : R) (x : Fin n → R) (w : Fin n → R → R)
    {i j : Fin n} (h : i ≠ j) (e : x i = x j) : alt t x w = 0 := by
  have hs (k : Fin n) : x (Equiv.swap i j k) = x k := by
    by_cases hi : k = i
    · simp [hi, e]
    by_cases hj : k = j
    · simp [hj, e]
    simp [Equiv.swap_apply_def, hi, hj]
  unfold alt
  apply Finset.sum_involution (fun σ _ => Equiv.swap i j * σ)
  · intro σ _
    simp [Equiv.Perm.mul_apply, hs, map_mul, Equiv.Perm.sign_swap h]
  · intro σ _ _ he
    have he' : Equiv.swap i j = 1 := mul_right_cancel (he.trans (one_mul σ).symm)
    exact h (by simpa using (DFunLike.congr_fun he' i).symm)
  · intros
    exact Finset.mem_univ _
  · intros
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

lemma on_diag (t : K) (l : Fin n → ℤ) (p : Fin n × Fin n) (hp : p.1 < p.2) :
    collapse p (numerator t l) = 0 := by
  unfold numerator alt
  simp only [map_sum, map_mul, map_prod, map_pow, map_sub, map_intCast]
  exact vanish (collapse p (C t)) (fun i => collapse p (X i))
    (fun i y => y ^ (l i + shift l).toNat) hp.ne (by simp [collapse_X, hp.ne'])

lemma survives (p q : Fin n × Fin n) (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hne : p ≠ q) : collapse q (X p.1 - X p.2 : P n K) ≠ 0 := by
  rw [map_sub, collapse_X, collapse_X, sub_ne_zero]
  apply MvPolynomial.X_injective.ne
  have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  split_ifs <;> omega

lemma cancelAll (ps : List (Fin n × Fin n)) (hd : ps.Nodup)
    (ho : ∀ p ∈ ps, p.1 < p.2) (f : P n K) (hz : ∀ p ∈ ps, collapse p f = 0) :
    (∏ p ∈ ps.toFinset, (X p.1 - X p.2)) *
      ps.foldl (fun g p => divide p g) f = f := by
  induction ps generalizing f with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have hf := factor p f (hz p (by simp))
    have hq : ∀ q ∈ ps, q.1 < q.2 := fun q h => ho q (List.mem_cons_of_mem _ h)
    have hz' : ∀ q ∈ ps, collapse q (divide p f) = 0 := by
      intro q h
      have he := hz q (List.mem_cons_of_mem _ h)
      rw [← hf, map_mul] at he
      exact (mul_eq_zero.mp he).resolve_left
        (survives p q (ho p (by simp)) (hq q h) (by rintro rfl; contradiction))
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hn), List.foldl_cons,
      mul_assoc, ih hd hq _ hz', hf]

end
end HL

open HL

theorem OMA.solution : type_of% @OMA.S_mo_479825_c2.main := by
  intro K inst n t l
  have poly : delta X * compute t l = numerator t l := by
    have ho : ∀ p ∈ (pairs n).toList, p.1 < p.2 := by
      simp [pairs]
    simpa only [Finset.toList_toFinset, delta, compute] using
      cancelAll (pairs n).toList (Finset.nodup_toList _) ho (numerator t l)
        (fun p h => on_diag t l p (ho p h))
  refine ⟨poly, ?_⟩
  intro x hx hi _hv
  have hd : delta x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      sub_ne_zero.mpr (hi.ne (Finset.mem_filter.mp hp).2.ne)
  have hm : (∏ i, x i) ^ shift l ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
  have he : delta x * eval x (compute t l) =
      alt t x (fun i y => y ^ l i) * (∏ i, x i) ^ shift l := by
    have hp := congrArg (eval x) poly
    simp only [delta, numerator, alt, map_mul, map_prod, map_sub, eval_X,
      map_sum, map_intCast, eval_C, map_pow] at hp
    unfold delta alt
    rw [hp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    have hw (i : Fin n) : x (σ i) ^ (l i + shift l).toNat =
        x (σ i) ^ l i * x (σ i) ^ shift l := by
      have hs : (-l i).toNat ≤ shift l :=
        Finset.le_sup (f := fun j => (-l j).toNat) (Finset.mem_univ i)
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (hx _), zpow_natCast]
    simp_rw [hw]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Equiv.prod_comp σ x]
    ring
  apply congrArg (fun y : K => y / v t l)
  exact (div_eq_div_iff hm hd).mpr ((mul_comm _ _).trans he)
