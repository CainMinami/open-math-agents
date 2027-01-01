import OMAStatements.S_mo_506274_c2

open Filter Polynomial

namespace OMA.S_mo_506274_c2

/- 按包含关系排列 L 的有限子集。在函数芽空间中，常值函数给出一个
线性嵌入。它的任一线性左逆都在最终恒定的函数上返回该恒定值。 -/
private theorem linearLimit (L V : Type) [Field L] [AddCommGroup V] [Module L V] :
    ∃ m : (Finset L → V) →ₗ[L] V,
      ∀ (u : Finset L → V) (v : V), (∀ᶠ s in atTop, u s = v) → m u = v := by
  classical
  let G := Germ (atTop : Filter (Finset L)) V
  let c : V →ₗ[L] G :=
    { toFun := Germ.const
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : (Finset L → V) →ₗ[L] G :=
    { toFun := Germ.ofFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Function.Injective c := fun _ _ e => Germ.const_inj.mp e
  obtain ⟨r, hr⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hc)
  refine ⟨r.comp q, fun u v h => ?_⟩
  have he : q u = c v := Germ.coe_eq.mpr h
  rw [LinearMap.comp_apply, he]
  exact LinearMap.congr_fun hr v

/- 对每个有限集，只要求提升在它生成的中间域上保持运算。 -/
private theorem finiteLift {K L B : Type} [Field K] [PerfectField K] [Field L]
    [Algebra K L] [CommRing B] [Algebra K B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (g : L →ₐ[K] B ⧸ I) (s : Finset L) :
    ∃ f : L → B, (∀ x, Ideal.Quotient.mk I (f x) = g x) ∧
      (∀ a : K, f (algebraMap K L a) = algebraMap K B a) ∧
      ∀ x ∈ s, ∀ y ∈ s, f (x + y) = f x + f y ∧ f (x * y) = f x * f y := by
  classical
  let E := IntermediateField.adjoin K (s : Set L)
  have : Algebra.EssFiniteType K E :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset s)
  let l := Algebra.FormallySmooth.lift I ⟨2, hI⟩ (g.comp E.val)
  choose u hu using (fun x : L => Ideal.Quotient.mk_surjective (g x))
  let f (x : L) := if hx : x ∈ E then l ⟨x, hx⟩ else u x
  have hf (x : E) : f x = l x := dif_pos x.property
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ E
    · rw [show f x = l ⟨x, hx⟩ from hf ⟨x, hx⟩]
      exact Algebra.FormallySmooth.mk_lift I ⟨2, hI⟩ (g.comp E.val) ⟨x, hx⟩
    · exact (congrArg (Ideal.Quotient.mk I) (dif_neg hx)).trans (hu x)
  · intro a
    exact (hf (algebraMap K E a)).trans (l.commutes a)
  · intro x hx y hy
    let a : E := ⟨x, IntermediateField.subset_adjoin K _ hx⟩
    let b : E := ⟨y, IntermediateField.subset_adjoin K _ hy⟩
    change f ↑(a + b) = f ↑a + f ↑b ∧ f ↑(a * b) = f ↑a * f ↑b
    rw [hf, hf, hf, hf, map_add, map_mul]
    exact ⟨rfl, rfl⟩

/- 平方零理想 I 上的乘法修正项是线性的。取一个固定的集合论提升 u，
将有限集上的提升与 u 的差投影回 I，就能同时满足所有加法和乘法等式。 -/
private theorem smoothField (K L : Type) [Field K] [PerfectField K] [Field L]
    [Algebra K L] : Algebra.FormallySmooth K L := by
  classical
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI g
  have hz (a b : I) : (a : B) * b = 0 := by
    rw [← Ideal.mem_bot, ← hI, pow_two]
    exact Ideal.mul_mem_mul a.property b.property
  have ht : Module.IsTorsionBySet B I (I : Set B) := by
    intro x a
    exact Subtype.ext (hz a x)
  let : Module (B ⧸ I) I := ht.module
  let : Module L I := Module.compHom I g.toRingHom
  choose f hf hc hops using finiteLift I hI g
  let u := f ∅
  have hs (x : L) (a : I) : ((x • a : I) : B) = u x * a := by
    change ((g x • a : I) : B) = _
    rw [← hf ∅ x]
    rfl
  let d (x : L) (s : Finset L) : I :=
    ⟨f s x - u x, Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, hf, show Ideal.Quotient.mk I (u x) = g x from hf ∅ x, sub_self])⟩
  obtain ⟨m, hm⟩ := linearLimit L I
  have proj (w : Finset L → I) (b : B) (h : ∀ᶠ s in atTop, (w s : B) = b) :
      (m w : B) = b := by
    obtain ⟨s, hs⟩ := h.exists
    exact (congrArg Subtype.val (hm w (w s)
      (h.mono fun _ he => Subtype.ext (he.trans hs.symm)))).trans hs
  let v (x : L) : B := u x + m (d x)
  have comm (a : K) : v (algebraMap K L a) = algebraMap K B a := by
    have h := proj (d (algebraMap K L a)) 0 (Eventually.of_forall fun s => by
      change f s _ - f ∅ _ = 0
      rw [hc, hc, sub_self])
    unfold v
    rw [h, add_zero]
    exact hc ∅ a
  have ops (x y : L) : ∀ᶠ s in atTop,
      f s (x + y) = f s x + f s y ∧ f s (x * y) = f s x * f s y := by
    filter_upwards [eventually_ge_atTop ({x, y} : Finset L)] with s h
    exact hops s x (h (by simp)) y (h (by simp))
  have add (x y : L) : v (x + y) = v x + v y := by
    have h := proj (d (x + y) - d x - d y) (u x + u y - u (x + y)) <| by
      filter_upwards [ops x y] with s h
      change f s (x + y) - u (x + y) - (f s x - u x) - (f s y - u y) = _
      rw [h.1]
      ring
    rw [map_sub, map_sub, Submodule.coe_sub, Submodule.coe_sub] at h
    unfold v
    linear_combination h
  have mul (x y : L) : v (x * y) = v x * v y := by
    have h := proj (d (x * y) - x • d y - y • d x) (u x * u y - u (x * y)) <| by
      filter_upwards [ops x y] with s h
      change (d (x * y) s : B) - ↑(x • d y s) - ↑(y • d x s) = _
      rw [hs, hs]
      have h0 := hz (d x s) (d y s)
      change (f s x - u x) * (f s y - u y) = 0 at h0
      change f s (x * y) - u (x * y) - u x * (f s y - u y) - u y * (f s x - u x) = _
      rw [h.2]
      linear_combination h0
    rw [map_sub, map_sub, map_smul, map_smul, Submodule.coe_sub, Submodule.coe_sub, hs, hs] at h
    unfold v
    linear_combination h - hz (m (d x)) (m (d y))
  refine ⟨{ toFun := v
            map_zero' := by simpa using comm 0
            map_one' := by simpa using comm 1
            map_add' := add
            map_mul' := mul
            commutes' := comm }, ?_⟩
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.mk I (u x + ↑(m (d x))) = g x
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (m (d x)).property, add_zero]
  exact hf ∅ x

private theorem sectionOverPerfect {R F K : Type} [CommRing R] [Field F]
    [Field K] [PerfectField K] (i : K →+* R) (p : R →+* F)
    (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p)) :
    ∃ j : F →+* R, ∀ a, p (j a) = a := by
  let : Algebra K R := i.toAlgebra
  let : Algebra K F := (p.comp i).toAlgebra
  let q : R →ₐ[K] F := { p with commutes' := fun _ => rfl }
  have := smoothField K F
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K F) q hp hn).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K F) q hp hn⟩

/- 只要求截面保持素域。尤其在不可分情形，无需它保持原来的 k。 -/
private theorem residueSection {R F k : Type} [CommRing R] [Field F] [Field k]
    (i : k →+* R) (p : R →+* F) (hp : Function.Surjective p)
    (hn : IsNilpotent (RingHom.ker p)) :
    ∃ j : F →+* R, ∀ a, p (j a) = a := by
  obtain ⟨c, hc⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k c with h | rfl
  · have : Fact c.Prime := ⟨h⟩
    exact sectionOverPerfect (i.comp (ZMod.castHom (dvd_refl c) k)) p hp hn
  · have := CharP.charP_to_charZero k
    exact sectionOverPerfect (i.comp (Rat.castHom k)) p hp hn

private theorem evalSurjective {R F : Type} [CommRing R] [Field F]
    (p : R →+* F) (j : F →+* R) (hj : ∀ a, p (j a) = a)
    (t : R) (ht : RingHom.ker p = Ideal.span {t}) (hn : IsNilpotent t) :
    Function.Surjective (eval₂RingHom j t) := by
  let e := eval₂RingHom j t
  have expand (m : ℕ) (r : R) : ∃ a : F[X], ∃ b : R, r = e a + t ^ m * b := by
    induction m generalizing r with
    | zero => exact ⟨0, r, by simp⟩
    | succ m ih =>
      have h : r - j (p r) ∈ RingHom.ker p := by
        rw [RingHom.mem_ker, map_sub, hj, sub_self]
      rw [ht, Ideal.mem_span_singleton] at h
      obtain ⟨s, hs⟩ := h
      obtain ⟨a, b, hb⟩ := ih s
      refine ⟨C (p r) + X * a, b, ?_⟩
      rw [map_add, map_mul, show e (C (p r)) = j (p r) from eval₂_C _ _,
        show e X = t from eval₂_X _ _, pow_succ]
      rw [hb] at hs
      linear_combination hs
  obtain ⟨n, hn⟩ := hn
  intro r
  obtain ⟨a, b, h⟩ := expand n r
  rw [hn, zero_mul, add_zero] at h
  exact ⟨a, h.symm⟩

/- 求值核包含 X^n，主理想生成元必与某个 X^m 相伴。
由 t 的精确幂零指数判定 m = n。 -/
private theorem evalKernel {R F : Type} [CommRing R] [Field F]
    (j : F →+* R) (t : R) (n : ℕ) (hn : ∀ m : ℕ, t ^ m = 0 ↔ n ≤ m) :
    RingHom.ker (eval₂RingHom j t) = Ideal.span {(X : F[X]) ^ n} := by
  let e := eval₂RingHom j t
  let I := RingHom.ker e
  let a := Submodule.IsPrincipal.generator I
  have ha : Ideal.span {a} = I := Submodule.IsPrincipal.span_singleton_generator I
  have h (m : ℕ) : a ∣ X ^ m ↔ n ≤ m := by
    rw [← Ideal.mem_span_singleton, ha]
    change X ^ m ∈ RingHom.ker e ↔ _
    rw [RingHom.mem_ker, map_pow, show e X = t from eval₂_X _ _, hn]
  obtain ⟨m, hmn, hm⟩ := (dvd_prime_pow prime_X n).mp ((h n).mpr le_rfl)
  have hnm := (h m).mp hm.dvd
  rw [le_antisymm hmn hnm] at hm
  exact ha.symm.trans (Ideal.span_singleton_eq_span_singleton.mpr hm)

private theorem truncatedModel {R F k : Type} [CommRing R] [Field F] [Field k]
    (i : k →+* R) (p : R →+* F) (hp : Function.Surjective p)
    (t : R) (ht : RingHom.ker p = Ideal.span {t})
    (n : ℕ) (hn : ∀ m : ℕ, t ^ m = 0 ↔ n ≤ m) :
    Nonempty ((F[X] ⧸ Ideal.span {(X : F[X]) ^ n}) ≃+* R) := by
  have htn := (hn n).mpr le_rfl
  have hnil : IsNilpotent (RingHom.ker p) := by
    refine ⟨n, ?_⟩
    rw [ht, Ideal.span_singleton_pow, htn, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  obtain ⟨j, hj⟩ := residueSection i p hp hnil
  exact ⟨(Ideal.quotEquivOfEq (evalKernel j t n hn).symm).trans
    (RingHom.quotientKerEquivOfSurjective (evalSurjective p j hj t ht ⟨n, htn⟩))⟩

private theorem powerModel {k F : Type} [Field k] [Field F] {P : k[X]}
    (hP : Irreducible P) (n : ℕ) (hn : 1 < n)
    (e : (k[X] ⧸ Ideal.span {P}) ≃+* F) :
    Nonempty ((F[X] ⧸ Ideal.span {(X : F[X]) ^ n}) ≃+*
      (k[X] ⧸ Ideal.span {P ^ n})) := by
  let q := Ideal.Quotient.mk (Ideal.span {P ^ n})
  have hle : Ideal.span {P ^ n} ≤ Ideal.span {P} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self P (by omega))
  let p := e.toRingHom.comp (Ideal.Quotient.factor hle)
  have hp : Function.Surjective p :=
    e.surjective.comp (Ideal.Quotient.factor_surjective hle)
  apply truncatedModel (q.comp C) p hp (q P) _ n
  · intro m
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd, pow_dvd_pow_iff hP.ne_zero hP.not_isUnit]
  · have he (a : k[X]) : p (q a) = 0 ↔ P ∣ a := by
      change e (Ideal.Quotient.mk _ a) = 0 ↔ P ∣ a
      rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_dvd]
    apply le_antisymm
    · intro r hr
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact Ideal.mem_span_singleton.mpr (map_dvd q ((he a).mp (RingHom.mem_ker.mp hr)))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (RingHom.mem_ker.mpr ((he P).mpr dvd_rfl)))

end OMA.S_mo_506274_c2

open OMA.S_mo_506274_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_506274_c2.main := by
  rintro k _ P₁ P₂ n h₁ h₂ hn ⟨e⟩
  have : (Ideal.span {P₂}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h₂
  let : Field (k[X] ⧸ Ideal.span {P₂}) := Ideal.Quotient.field _
  obtain ⟨e₁⟩ := powerModel h₁ n hn e
  obtain ⟨e₂⟩ := powerModel h₂ n hn (RingEquiv.refl _)
  exact ⟨e₁.symm.trans e₂⟩
