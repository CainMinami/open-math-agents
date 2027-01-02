import OMAStatements.S_arxiv_2008_10597_c2
import Mathlib

/-!
Proof of arxiv-2008.10597-c2. The result is the completeness theorem of D. Chernyak, S. Leurent and D. Volin,
https://arxiv.org/abs/2004.02865 (twisted, purely bosonic case), which the source https://arxiv.org/abs/2008.10597 cites.

The argument used here. Give the spectral parameter and the Bethe roots degree one. The top part of the twisted
Wronskian of the `q_a` is then the nonzero constant `det (x_a^(N-1-b))` times the product of the `q_a`, because the
shifts only produce terms of lower degree. Write `R` for the ring of the coefficients of the `q_a`, `T` for the
polynomial ring in the roots of the `q_a`, and `S` for the polynomial ring in the coefficients of the right side.
Over the symmetric functions of all `L` roots, `T` is free on `L!` monomials (proved by division and the linear
independence of characters); since the actual map from `S` to `T` differs from the one given by the symmetric functions
only in lower degree, `T` is also free on the same monomials over `S` (theorem `deform`). In the same way `T` is free
over `R` of rank `∏ (M a)!`. Specialising `S` to the given inhomogeneities, `∏ (M a)! * dim QAlgebra = L!`, and the
subspace of weight `M` has the multinomial coefficient as its dimension.
-/

open Polynomial

namespace C2
section defo
variable {K : Type*} [Field K]

def Good {A : Type*} [CommRing A] (n : ℕ) (P : A[X]) (p : A) : Prop := P.natDegree ≤ n ∧ P.coeff n = p

theorem Good.mul {A : Type*} [CommRing A] {m n : ℕ} {P Q : A[X]} {p q : A} (h : Good m P p) (h' : Good n Q q) :
    Good (m + n) (P * Q) (p * q) :=
  ⟨natDegree_mul_le_of_le h.1 h'.1, by rw [coeff_mul_add_eq_of_natDegree_le h.1 h'.1, h.2, h'.2]⟩

theorem Good.add {A : Type*} [CommRing A] {n : ℕ} {P Q : A[X]} {p q : A} (h : Good n P p) (h' : Good n Q q) :
    Good n (P + Q) (p + q) :=
  ⟨natDegree_add_le_of_degree_le h.1 h'.1, by rw [coeff_add, h.2, h'.2]⟩

theorem Good.zero {A : Type*} [CommRing A] (n : ℕ) : Good n (0 : A[X]) 0 := ⟨by simp, by simp⟩

theorem Good.one {A : Type*} [CommRing A] : Good 0 (1 : A[X]) 1 := ⟨by simp, by simp⟩

theorem Good.sum {A : Type*} [CommRing A] {n : ℕ} {β : Type*} (s : Finset β) {P : β → A[X]} {p : β → A}
    (h : ∀ i ∈ s, Good n (P i) (p i)) : Good n (∑ i ∈ s, P i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Good.prod {A : Type*} [CommRing A] {β : Type*} (s : Finset β) {n : β → ℕ} {P : β → A[X]} {p : β → A}
    (h : ∀ i ∈ s, Good (n i) (P i) (p i)) : Good (∑ i ∈ s, n i) (∏ i ∈ s, P i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem Good.of_lt {A : Type*} [CommRing A] {m n : ℕ} {P : A[X]} (h : P.natDegree ≤ m) (hmn : m < n) :
    Good n P 0 := ⟨h.trans hmn.le, coeff_eq_zero_of_natDegree_lt (h.trans_lt hmn)⟩

noncomputable def scale {ι : Type*} (w : ι → ℕ) : MvPolynomial ι K →ₐ[K] (MvPolynomial ι K)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) * X ^ w i)

theorem scale_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    scale (K := K) w (MvPolynomial.X i) = C (MvPolynomial.X i) * X ^ w i := by simp [scale]

theorem scale_C {ι : Type*} (w : ι → ℕ) (a : K) :
    scale (K := K) w (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  simp only [scale, MvPolynomial.aeval_C]; rfl

theorem scale_eval {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι K) : (scale w p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scale_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, scale_X]

theorem scale_inj {ι : Type*} (w : ι → ℕ) {p : MvPolynomial ι K} (h : scale w p = 0) : p = 0 := by
  rw [← scale_eval w p, h]; simp

theorem scale_coeff_mul_X {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι K) (i : ι) (m : ℕ) :
    (scale w (p * MvPolynomial.X i)).coeff m =
      if w i ≤ m then (scale w p).coeff (m - w i) * MvPolynomial.X i else 0 := by
  rw [map_mul, scale_X, ← mul_assoc, coeff_mul_X_pow']
  simp

theorem scale_coeff_C {ι : Type*} (w : ι → ℕ) (a : K) (m : ℕ) :
    (scale (K := K) w (MvPolynomial.C a)).coeff m = if m = 0 then MvPolynomial.C a else 0 := by
  rw [scale_C, coeff_C]

theorem scale_homog {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι K) (m : ℕ) :
    scale w ((scale w p).coeff m) = C ((scale w p).coeff m) * X ^ m := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [scale_coeff_C]
    split_ifs with h
    · subst h; simp [scale_C]
    · simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i hp =>
    rw [scale_coeff_mul_X]
    split_ifs with h
    · rw [map_mul, hp, scale_X, C_mul]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.add_sub_cancel, pow_add]
      ring
    · simp

variable {κ ι : Type*} (w : κ → ℕ) (u : ι → ℕ) (φ₀ φ₁ : MvPolynomial κ K →ₐ[K] MvPolynomial ι K)

theorem good_comp (h1 : ∀ j, Good (w j) (scale u (φ₁ (MvPolynomial.X j))) (φ₀ (MvPolynomial.X j)))
    (s : MvPolynomial κ K) (m : ℕ) :
    Good m (scale u (φ₁ ((scale w s).coeff m))) (φ₀ ((scale w s).coeff m)) := by
  induction s using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [scale_coeff_C]
    split_ifs with h
    · subst h
      have e1 : φ₁ (MvPolynomial.C a) = MvPolynomial.C a := φ₁.commutes a
      have e0 : φ₀ (MvPolynomial.C a) = MvPolynomial.C a := φ₀.commutes a
      rw [e1, e0, scale_C]
      exact ⟨by simp, by simp⟩
    · simpa using Good.zero m
  | add p q hp hq => simpa using (hp m).add (hq m)
  | mul_X p i hp =>
    rw [scale_coeff_mul_X]
    split_ifs with h
    · have := (hp (m - w i)).mul (h1 i)
      rw [Nat.sub_add_cancel h] at this
      simpa using this
    · simpa using Good.zero m

theorem good_all (h1 : ∀ j, Good (w j) (scale u (φ₁ (MvPolynomial.X j))) (φ₀ (MvPolynomial.X j)))
    (s : MvPolynomial κ K) (n : ℕ) (hn : (scale w s).natDegree ≤ n) :
    Good n (scale u (φ₁ s)) (φ₀ ((scale w s).coeff n)) := by
  have e : s = ∑ m ∈ Finset.range (n + 1), (scale w s).coeff m := by
    conv_lhs => rw [← scale_eval w s, eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
    simp
  have e2 : scale u (φ₁ s) = ∑ m ∈ Finset.range (n + 1), scale u (φ₁ ((scale w s).coeff m)) := by
    conv_lhs => rw [e]
    simp
  have e3 : φ₀ ((scale w s).coeff n) =
      ∑ m ∈ Finset.range (n + 1), if m = n then φ₀ ((scale w s).coeff n) else 0 := by simp
  rw [e2, e3]
  refine Good.sum _ fun m hm => ?_
  have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
  split_ifs with h
  · subst h; exact good_comp w u φ₀ φ₁ h1 s m
  · exact Good.of_lt (good_comp w u φ₀ φ₁ h1 s m).1 (by omega)

theorem scale_hom (h0 : ∀ j, scale u (φ₀ (MvPolynomial.X j)) = C (φ₀ (MvPolynomial.X j)) * X ^ w j)
    (s : MvPolynomial κ K) (m : ℕ) : (scale u (φ₀ s)).coeff m = φ₀ ((scale w s).coeff m) := by
  induction s using MvPolynomial.induction_on generalizing m with
  | C a =>
    have e0 : φ₀ (MvPolynomial.C a) = MvPolynomial.C a := φ₀.commutes a
    rw [e0, scale_coeff_C, scale_coeff_C]
    split_ifs
    · exact e0.symm
    · simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [scale_coeff_mul_X, map_mul, map_mul, h0, ← mul_assoc, coeff_mul_X_pow']
    split_ifs with h
    · simp [hp]
    · simp

theorem deform {B : Type*} [Fintype B]
    (h0 : ∀ j, scale u (φ₀ (MvPolynomial.X j)) = C (φ₀ (MvPolynomial.X j)) * X ^ w j)
    (h1 : ∀ j, Good (w j) (scale u (φ₁ (MvPolynomial.X j))) (φ₀ (MvPolynomial.X j)))
    (b : B → MvPolynomial ι K) (d : B → ℕ) (hb : ∀ i, scale u (b i) = C (b i) * X ^ d i)
    (hbij : Function.Bijective (fun s : B → MvPolynomial κ K => ∑ i, φ₀ (s i) * b i)) :
    Function.Bijective (fun s : B → MvPolynomial κ K => ∑ i, φ₁ (s i) * b i) := by
  have hbG : ∀ i, Good (d i) (scale u (b i)) (b i) := fun i => by
    rw [hb]; exact ⟨natDegree_C_mul_X_pow_le _ _, by simp⟩
  -- the top part
  have key : ∀ (n : ℕ) (s : B → MvPolynomial κ K), (∀ i m, n < m + d i → (scale w (s i)).coeff m = 0) →
      Good n (scale u (∑ i, φ₁ (s i) * b i))
        (∑ i, φ₀ (if d i ≤ n then (scale w (s i)).coeff (n - d i) else 0) * b i) := by
    intro n s hs
    rw [map_sum]
    refine Good.sum _ fun i _ => ?_
    split_ifs with h
    · have g := (good_all w u φ₀ φ₁ h1 (s i) (n - d i)
        (natDegree_le_iff_coeff_eq_zero.2 fun m hm => hs i m (by omega))).mul (hbG i)
      rw [Nat.sub_add_cancel h] at g
      simpa using g
    · have : s i = 0 := scale_inj w (Polynomial.ext fun m => by rw [hs i m (by omega)]; simp)
      simpa [this] using Good.zero n
  constructor
  · suffices hker : ∀ s : B → MvPolynomial κ K, ∑ i, φ₁ (s i) * b i = 0 → s = 0 by
      intro s t hst
      have hst' : ∑ i, φ₁ (s i) * b i = ∑ i, φ₁ (t i) * b i := hst
      refine sub_eq_zero.1 (hker (s - t) ?_)
      simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hst', sub_self]
    intro s hs
    have main : ∀ n : ℕ, (∀ i m, n ≤ m + d i → (scale w (s i)).coeff m = 0) → s = 0 := by
      intro n
      induction n with
      | zero =>
        intro h
        funext i
        exact scale_inj w (Polynomial.ext fun m => by rw [h i m (by omega)]; simp)
      | succ n ih =>
        intro h
        refine ih fun i m hm => ?_
        rcases Nat.lt_or_ge n (m + d i) with h' | h'
        · exact h i m h'
        have g := key n s (fun i m hm => h i m hm)
        rw [hs, map_zero] at g
        have g2 := g.2
        rw [coeff_zero] at g2
        have z := @hbij.1 (fun i => if d i ≤ n then (scale w (s i)).coeff (n - d i) else 0) 0
          (by simpa using g2.symm)
        have z' := congrFun z i
        have e : m = n - d i := by omega
        have e' : d i ≤ n := by omega
        simpa [e', ← e] using z'
    refine main ((∑ i, ((scale w (s i)).natDegree + d i)) + 1) fun i m hm => ?_
    apply coeff_eq_zero_of_natDegree_lt
    have := Finset.single_le_sum (f := fun i => (scale w (s i)).natDegree + d i) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  · have main : ∀ (n : ℕ) (t : MvPolynomial ι K), (∀ m, n ≤ m → (scale u t).coeff m = 0) →
        ∃ s : B → MvPolynomial κ K, ∑ i, φ₁ (s i) * b i = t := by
      intro n
      induction n with
      | zero =>
        intro t h
        refine ⟨0, ?_⟩
        rw [scale_inj u (Polynomial.ext fun m => by rw [h m (by omega)]; simp : scale u t = 0)]
        simp
      | succ n ih =>
        intro t h
        obtain ⟨s, hs⟩ := hbij.2 ((scale u t).coeff n)
        replace hs : ∑ i, φ₀ (s i) * b i = (scale u t).coeff n := hs
        set s' : B → MvPolynomial κ K := fun i => if d i ≤ n then (scale w (s i)).coeff (n - d i) else 0 with hs'
        have top : ∑ i, φ₀ (s' i) * b i = (scale u t).coeff n := by
          have h2 : (scale u ((scale u t).coeff n)).coeff n = (scale u t).coeff n := by
            rw [scale_homog]; simp
          rw [← h2, ← hs, map_sum, finsetSum_coeff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, hb, ← mul_assoc, coeff_mul_X_pow', hs']
          simp only
          split_ifs with h3
          · rw [coeff_mul_C, scale_hom w u φ₀ h0]
          · simp
        have hom' : ∀ i m, (scale w (s' i)).coeff m = if m + d i = n then s' i else 0 := by
          intro i m
          simp only [hs']
          by_cases h3 : d i ≤ n
          · simp only [h3, if_true]
            rw [scale_homog, coeff_C_mul_X_pow]
            congr 1
            apply propext; omega
          · simp [h3]
        have g := key n s' (fun i m hm => by rw [hom']; simp; omega)
        have g' : (∑ i, φ₀ (if d i ≤ n then (scale w (s' i)).coeff (n - d i) else 0) * b i) =
            (scale u t).coeff n := by
          rw [← top]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          split_ifs with h3
          · rw [hom', if_pos (by omega)]
          · simp [hs', h3]
        rw [g'] at g
        obtain ⟨s2, hs2⟩ := ih (t - ∑ i, φ₁ (s' i) * b i) (by
          intro m hm
          rw [map_sub, coeff_sub]
          rcases Nat.eq_or_lt_of_le hm with h4 | h4
          · subst h4; rw [g.2, sub_self]
          · rw [h m h4, coeff_eq_zero_of_natDegree_lt (g.1.trans_lt h4), sub_zero])
        refine ⟨s2 + s', ?_⟩
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hs2]
        ring
    intro t
    exact main ((scale u t).natDegree + 1) t fun m hm => coeff_eq_zero_of_natDegree_lt (by omega)
end defo

section bigDelta
variable {K : Type*} [Field K] {ι : Type*}

noncomputable def Del : (MvPolynomial ι K)[X] →+* ((MvPolynomial ι K)[X])[X] :=
  eval₂RingHom (S := ((MvPolynomial ι K)[X])[X])
    ((mapRingHom (C : MvPolynomial ι K →+* (MvPolynomial ι K)[X])).comp
      (scale (K := K) (fun _ : ι => 1)).toRingHom) (C X * X)

theorem Del_X : Del (K := K) (ι := ι) X = C X * X := by simp [Del]

theorem Del_C (a : MvPolynomial ι K) : Del (C a) = (scale (fun _ => 1) a).map C := by simp [Del]

theorem Del_coeff (P : (MvPolynomial ι K)[X]) (m j : ℕ) :
    ((Del P).coeff (m + j)).coeff j = (scale (fun _ => 1) (P.coeff j)).coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    have hpow : ((C X * X : ((MvPolynomial ι K)[X])[X])) ^ i = C (X ^ i) * X ^ i := by
      rw [C_pow]; exact mul_pow (M := ((MvPolynomial ι K)[X])[X]) (C X) X i
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Del_X, Del_C, hpow, ← mul_assoc,
      coeff_mul_X_pow']
    by_cases h : j = i
    · subst h
      rw [if_pos (by omega), Nat.add_sub_cancel, coeff_mul_C, coeff_map]
      simp
    · have h2 : (C a * X ^ i : (MvPolynomial ι K)[X]).coeff j = 0 := by
        rw [coeff_C_mul_X_pow, if_neg h]
      rw [h2]
      split_ifs
      · rw [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, if_neg h]; simp
      · simp
end bigDelta
end C2



namespace C2
section artin

theorem span_box {α : Type*} [Fintype α] [DecidableEq α] (M : α → ℕ) {R T : Type*} [CommRing R] [CommRing T]
    [Nontrivial T] [Algebra R T] (z : (Σ a, Fin (M a)) → T) (p : α → R[X])
    (hp : ∀ a, (p a).map (algebraMap R T) = ∏ j, (X - C (z ⟨a, j⟩))) (s : Finset (Σ a, Fin (M a))) :
    (∀ v ∈ s, ∀ j : Fin (M v.1), v.2 < j → (⟨v.1, j⟩ : Σ a, Fin (M a)) ∈ s) →
    ∀ t ∈ Algebra.adjoin R (z '' s), t ∈ Submodule.span R
      {m : T | ∃ β : (Σ a, Fin (M a)) → ℕ, (∀ v, β v ≤ v.2) ∧ (∀ v ∉ s, β v = 0) ∧ m = ∏ v, z v ^ β v} := by
  induction s using Finset.induction_on_min_value (fun v : Σ a, Fin (M a) => (v.2 : ℕ)) with
  | empty =>
    intro _ t ht
    simp only [Finset.coe_empty, Set.image_empty, Algebra.adjoin_empty] at ht
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ht
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, by simp, by simp⟩)
  | insert v s hv hmin ih =>
    intro hup t ht
    have hs : ∀ v ∈ s, ∀ j : Fin (M v.1), v.2 < j → (⟨v.1, j⟩ : Σ a, Fin (M a)) ∈ s := by
      intro u hu j hj
      rcases Finset.mem_insert.1 (hup u (Finset.mem_insert_of_mem hu) j hj) with h | h
      · exfalso
        have h1 := hmin u hu
        rw [← h] at h1
        exact absurd (Fin.lt_def.1 hj) (by simpa using h1)
      · exact h
    have hvs : ∀ j : Fin (M v.1), v.2 < j → (⟨v.1, j⟩ : Σ a, Fin (M a)) ∈ s := by
      intro j hj
      rcases Finset.mem_insert.1 (hup v (Finset.mem_insert_self _ _) j hj) with h | h
      · exfalso
        have : j = v.2 := by
          have := congrArg (fun u : Σ a, Fin (M a) => (u.2 : ℕ)) h
          exact Fin.ext (by simpa using this)
        exact absurd hj (by rw [this]; exact lt_irrefl _)
      · exact h
    specialize ih hs
    set U := Algebra.adjoin R (z '' (s : Set (Σ a, Fin (M a)))) with hU
    have hinj : Function.Injective (algebraMap U T) := Subtype.val_injective
    let zU : Fin (M v.1) → U := fun j =>
      if h : (⟨v.1, j⟩ : Σ a, Fin (M a)) ∈ s then ⟨z ⟨v.1, j⟩, Algebra.subset_adjoin ⟨_, h, rfl⟩⟩ else 0
    have hzU : ∀ j, v.2 < j → algebraMap U T (zU j) = z ⟨v.1, j⟩ := by
      intro j hj
      simp only [zU, dif_pos (hvs j hj)]
      rfl
    let D : U[X] := ∏ j ∈ Finset.univ.filter (fun j => v.2 < j), (X - C (zU j))
    have hD : D.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hDm : D.map (algebraMap U T) =
        ∏ j ∈ Finset.univ.filter (fun j => v.2 < j), (X - C (z ⟨v.1, j⟩)) := by
      simp only [D, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hzU j (by simpa using hj)]
    let g : U[X] := (p v.1).map (algebraMap R U) /ₘ D
    have hgm : g.map (algebraMap U T) =
        ∏ j ∈ Finset.univ.filter (fun j => ¬ v.2 < j), (X - C (z ⟨v.1, j⟩)) := by
      have h1 : ((p v.1).map (algebraMap R U)).map (algebraMap U T) =
          (∏ j ∈ Finset.univ.filter (fun j => v.2 < j), (X - C (z ⟨v.1, j⟩))) *
          ∏ j ∈ Finset.univ.filter (fun j => ¬ v.2 < j), (X - C (z ⟨v.1, j⟩)) := by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hp, Finset.prod_filter_mul_prod_filter_not]
      simp only [g]
      rw [map_divByMonic _ hD, h1, hDm]
      exact mul_divByMonic_cancel_left _ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    have hgmon : g.Monic := by
      apply monic_of_injective hinj
      rw [hgm]
      exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hgdeg : g.natDegree = v.2 + 1 := by
      rw [← natDegree_map_eq_of_injective hinj, hgm, natDegree_finsetProd_X_sub_C_eq_card]
      have : (Finset.univ.filter (fun j => ¬ v.2 < j)) = Finset.Iic v.2 := by ext j; simp
      rw [this, Fin.card_Iic]
    have hroot : aeval (z v) g = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hgm, eval_prod]
      exact Finset.prod_eq_zero (i := v.2) (by simp) (by simp)
    -- the element
    have ht' : ∃ f : U[X], aeval (z v) f = t := by
      have h2 : t ∈ Algebra.adjoin R (insert (z v) ((Algebra.adjoin R (z '' (s : Set (Σ a, Fin (M a)))) : Set T))) := by
        refine Algebra.adjoin_mono ?_ ht
        rw [Finset.coe_insert, Set.image_insert_eq]
        exact Set.insert_subset_insert Algebra.subset_adjoin
      refine Algebra.adjoin_induction (p := fun t _ => ∃ f : U[X], aeval (z v) f = t) ?_ ?_ ?_ ?_ h2
      · intro x hx
        rcases hx with rfl | hx
        · exact ⟨X, by simp⟩
        · exact ⟨C ⟨x, hx⟩, by rw [aeval_C]; rfl⟩
      · intro r
        exact ⟨C (algebraMap R U r), by rw [aeval_C, ← IsScalarTower.algebraMap_apply]⟩
      · rintro x y _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f + f', by simp⟩
      · rintro x y _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f * f', by simp⟩
    obtain ⟨f, rfl⟩ := ht'
    have e1 : aeval (z v) f = aeval (z v) (f %ₘ g) := by
      conv_lhs => rw [← modByMonic_add_div f g]
      simp [hroot]
    have hdeg : (f %ₘ g).natDegree < v.2 + 1 := by
      rw [← hgdeg]
      refine natDegree_modByMonic_lt _ hgmon ?_
      intro h
      rw [h] at hgdeg
      simp at hgdeg
    rw [e1, aeval_eq_sum_range' hdeg]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ v.2 := by simpa [Nat.lt_succ_iff] using hi
    have hc := ih _ ((f %ₘ g).coeff i).2
    rw [Algebra.smul_def]
    change ((f %ₘ g).coeff i : T) * z v ^ i ∈ _
    refine Submodule.span_induction (p := fun x _ => x * z v ^ i ∈ _) ?_ ?_ ?_ ?_ hc
    · rintro x ⟨β, h1, h2, rfl⟩
      refine Submodule.subset_span ⟨Function.update β v i, ?_, ?_, ?_⟩
      · intro u
        by_cases hu : u = v
        · subst hu; simpa using hi'
        · simpa [Function.update_of_ne hu] using h1 u
      · intro u hu
        simp only [Finset.mem_insert, not_or] at hu
        rw [Function.update_of_ne hu.1]
        exact h2 u hu.2
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.mul_prod_erase _ (fun u => z u ^ Function.update β v i u) (Finset.mem_univ v)]
        rw [h2 v hv]
        simp only [pow_zero, one_mul, Function.update_self]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem card_box {α : Type*} [Fintype α] [DecidableEq α] (M : α → ℕ) :
    Fintype.card (∀ v : Σ a, Fin (M a), Fin ((v.2 : ℕ) + 1)) = ∏ a, (M a).factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_eq_prod_range (fun j => j + 1), Finset.prod_range_add_one_eq_factorial]

theorem card_grp {α : Type*} [Fintype α] [DecidableEq α] (M : α → ℕ) :
    Fintype.card (∀ a, Equiv.Perm (Fin (M a))) = ∏ a, (M a).factorial := by
  rw [Fintype.card_pi]
  simp [Fintype.card_perm]

variable {K : Type} [Field K]

theorem artin {α : Type} [Fintype α] [DecidableEq α] (M : α → ℕ) {ι : Type} [Fintype ι]
    (e : (Σ a, Fin (M a)) ≃ ι)
    (ψ : MvPolynomial (Σ a, Fin (M a)) K →ₐ[K] MvPolynomial ι K)
    (hψ : ∀ a (j : Fin (M a)), ψ (MvPolynomial.X ⟨a, j⟩) =
      (∏ i : Fin (M a), (X - C (MvPolynomial.X (R := K) (e ⟨a, i⟩)))).coeff j) :
    Function.Bijective (fun s : (∀ v : Σ a, Fin (M a), Fin ((v.2 : ℕ) + 1)) → MvPolynomial (Σ a, Fin (M a)) K =>
      ∑ β, ψ (s β) * ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ)) := by
  classical
  let _ : Algebra (MvPolynomial (Σ a, Fin (M a)) K) (MvPolynomial ι K) := ψ.toRingHom.toAlgebra
  have hal : ∀ r, algebraMap (MvPolynomial (Σ a, Fin (M a)) K) (MvPolynomial ι K) r = ψ r := fun r => rfl
  let p : α → (MvPolynomial (Σ a, Fin (M a)) K)[X] := fun a =>
    X ^ M a + ∑ j : Fin (M a), C (MvPolynomial.X ⟨a, j⟩) * X ^ (j : ℕ)
  have hp : ∀ a, (p a).map (algebraMap _ (MvPolynomial ι K)) =
      ∏ j, (X - C (MvPolynomial.X (R := K) (e ⟨a, j⟩))) := by
    intro a
    have hm : (∏ j : Fin (M a), (X - C (MvPolynomial.X (R := K) (e ⟨a, j⟩)))).Monic :=
      monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    rw [hm.as_sum, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin, Finset.sum_range]
    simp only [p, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C, hal, hψ]
  have span : ∀ t : MvPolynomial ι K, ∃ s : (∀ v : Σ a, Fin (M a), Fin ((v.2 : ℕ) + 1)) → MvPolynomial (Σ a, Fin (M a)) K,
      ∑ β, ψ (s β) * ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ) = t := by
    intro t
    have h1 : t ∈ Algebra.adjoin (MvPolynomial (Σ a, Fin (M a)) K)
        ((fun v => MvPolynomial.X (R := K) (e v)) '' ((Finset.univ : Finset (Σ a, Fin (M a))) : Set _)) := by
      induction t using MvPolynomial.induction_on with
      | C a =>
        have : MvPolynomial.C a = algebraMap (MvPolynomial (Σ a, Fin (M a)) K) (MvPolynomial ι K) (MvPolynomial.C a) :=
          (ψ.commutes a).symm
        rw [this]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => exact Subalgebra.add_mem _ hp hq
      | mul_X p i hp =>
        refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨e.symm i, by simp, by simp⟩)
    have h2 := span_box M (fun v => MvPolynomial.X (R := K) (e v)) p hp Finset.univ (by simp) t h1
    have h3 : t ∈ Submodule.span (MvPolynomial (Σ a, Fin (M a)) K)
        (Set.range fun β : (∀ v : Σ a, Fin (M a), Fin ((v.2 : ℕ) + 1)) =>
          ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ)) := by
      refine Submodule.span_mono ?_ h2
      rintro m ⟨β, hβ, -, rfl⟩
      exact ⟨fun v => ⟨β v, Nat.lt_succ_of_le (hβ v)⟩, rfl⟩
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h3
    exact ⟨s, by rw [← hs]; simp only [Algebra.smul_def, hal]⟩
  refine ⟨?_, span⟩
  -- injectivity of ψ
  have hψinj : Function.Injective ψ := by
    have hfin : Module.Finite (MvPolynomial (Σ a, Fin (M a)) K) (MvPolynomial ι K) := by
      refine ⟨⟨Finset.univ.image fun β : (∀ v : Σ a, Fin (M a), Fin ((v.2 : ℕ) + 1)) =>
          ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ), ?_⟩⟩
      rw [eq_top_iff]
      intro t _
      obtain ⟨s, rfl⟩ := span t
      refine Submodule.sum_mem _ fun β _ => ?_
      rw [← hal, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    let x : (Σ a, Fin (M a)) → MvPolynomial ι K := fun v => ψ (MvPolynomial.X v)
    have hx : MvPolynomial.aeval x = ψ := by ext v; simp [x]
    have hrange : ∀ r, ψ r ∈ Algebra.adjoin K (Set.range x) := by
      intro r
      rw [Algebra.adjoin_range_eq_range_aeval, hx]
      exact ⟨r, rfl⟩
    have hint : Algebra.IsIntegral (Algebra.adjoin K (Set.range x)) (MvPolynomial ι K) := by
      constructor
      intro t
      obtain ⟨q, hq, hq2⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Σ a, Fin (M a)) K) t
      let f : MvPolynomial (Σ a, Fin (M a)) K →+* Algebra.adjoin K (Set.range x) :=
        (ψ.codRestrict _ hrange).toRingHom
      refine ⟨q.map f, hq.map f, ?_⟩
      rw [eval₂_map]
      exact hq2
    have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) (MvPolynomial ι K) := inferInstance
    have tb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K x (by
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
      exact (Cardinal.mk_congr e).le)
    have := tb.1
    rw [AlgebraicIndependent, hx] at this
    exact this
  -- Dedekind
  let G := ∀ a, Equiv.Perm (Fin (M a))
  let B := ∀ v : Σ a, Fin (M a), Fin ((v.2 : ℕ) + 1)
  have hcard : Fintype.card B = Fintype.card G := by rw [card_box, card_grp]
  let eq : B ≃ G := Fintype.equivOfCardEq hcard
  let ev : G → (MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := fun g =>
    MvPolynomial.rename (fun i => e (Equiv.sigmaCongrRight g (e.symm i)))
  have evX : ∀ g a j, ev g (MvPolynomial.X (e ⟨a, j⟩)) = MvPolynomial.X (e ⟨a, g a j⟩) := by
    intro g a j
    simp only [ev, MvPolynomial.rename_X]
    rw [Equiv.symm_apply_apply]
    rfl
  have evψ : ∀ g r, ev g (ψ r) = ψ r := by
    intro g r
    have : (ev g).comp ψ = ψ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨a, j⟩
      rw [AlgHom.comp_apply, hψ]
      have h1 : ∀ P : (MvPolynomial ι K)[X], ev g (P.coeff j) = (P.map (ev g).toRingHom).coeff j := by
        intro P; simp
      rw [h1, Polynomial.map_prod]
      congr 1
      rw [← Equiv.prod_comp (g a) (fun i => X - C (MvPolynomial.X (R := K) (e ⟨a, i⟩)))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.map_sub, map_X, map_C]
      congr 2
      exact evX g a i
    exact DFunLike.congr_fun this r
  have evinj : Function.Injective fun g : G => (ev g : MvPolynomial ι K →* MvPolynomial ι K) := by
    intro g g' h
    funext a
    ext j
    have h1 := DFunLike.congr_fun h (MvPolynomial.X (e ⟨a, j⟩))
    have h2 : ev g (MvPolynomial.X (e ⟨a, j⟩)) = ev g' (MvPolynomial.X (e ⟨a, j⟩)) := h1
    rw [evX, evX] at h2
    have h3 := e.injective (MvPolynomial.X_injective h2)
    simpa [Fin.ext_iff] using h3
  have hli := (linearIndependent_monoidHom (MvPolynomial ι K) (MvPolynomial ι K)).comp _ evinj
  rw [Fintype.linearIndependent_iff] at hli
  let E : Matrix B B (MvPolynomial ι K) := Matrix.of fun β' β =>
    ev (eq β') (∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ))
  have hE : E.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hw2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hw
    have := hli (fun g => w (eq.symm g)) (by
      funext t
      obtain ⟨s, rfl⟩ := span t
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, Pi.zero_apply]
      have h4 : ∀ g : G, ((ev g : MvPolynomial ι K →* MvPolynomial ι K)
          (∑ β, ψ (s β) * ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ))) =
          ∑ β, ψ (s β) * ev g (∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ)) := by
        intro g
        change ev g _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => by rw [map_mul, evψ]
      simp only [h4, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun β _ => ?_
      have h5 := congrFun hw2 β
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Matrix.of_apply] at h5
      rw [← Equiv.sum_comp eq]
      simp only [Equiv.symm_apply_apply]
      calc _ = ψ (s β) * ∑ x, w x * ev (eq x) (∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [h5, mul_zero])
    funext β
    simpa using this (eq β)
  have hker : ∀ s : B → MvPolynomial (Σ a, Fin (M a)) K,
      ∑ β, ψ (s β) * ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ) = 0 → s = 0 := by
    intro s hs
    by_contra hne
    apply hE
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨fun β => ψ (s β), ?_, ?_⟩
    · intro h
      apply hne
      funext β
      exact hψinj (by simpa using congrFun h β)
    · funext β'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, E, Matrix.of_apply]
      have := congrArg (ev (eq β')) hs
      rw [map_sum, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun β _ => by rw [map_mul, evψ, mul_comm]
  intro s t hst
  have hst' : ∑ β, ψ (s β) * ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ) =
      ∑ β, ψ (t β) * ∏ v, MvPolynomial.X (R := K) (e v) ^ (β v : ℕ) := hst
  refine sub_eq_zero.1 (hker (s - t) ?_)
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hst', sub_self]
end artin
end C2


namespace C2
open OMA.S_arxiv_2008_10597_c2
section quot

theorem quot_count {K R T : Type} [Field K] [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    {B : Type} [Fintype B] (f : R →ₐ[K] T) (b : B → T)
    (hb : Function.Bijective (fun s : B → R => ∑ i, f (s i) * b i)) (I : Ideal R) :
    Module.finrank K (T ⧸ I.map f.toRingHom) = Fintype.card B * Module.finrank K (R ⧸ I) := by
  classical
  let Φ₀ : (B → R) →ₗ[K] T :=
    { toFun := fun s => ∑ i, f (s i) * b i
      map_add' := fun s t => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c s => by simp [Finset.smul_sum] }
  let Φ : (B → R) ≃ₗ[K] T := LinearEquiv.ofBijective Φ₀ hb
  have hΦ : ∀ s, Φ s = ∑ i, f (s i) * b i := fun s => rfl
  let p : Submodule K (B → R) := Submodule.pi Set.univ (fun _ => I.restrictScalars K)
  have hp : p.map (Φ : (B → R) →ₗ[K] T) = (I.map f.toRingHom).restrictScalars K := by
    apply le_antisymm
    · rintro _ ⟨s, hs, rfl⟩
      change Φ s ∈ I.map f.toRingHom
      rw [hΦ]
      refine Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f.toRingHom ?_)
      exact hs i (Set.mem_univ _)
    · intro t ht
      have key : ∀ c : T, c * t ∈ p.map (Φ : (B → R) →ₗ[K] T) := by
        refine Submodule.span_induction (p := fun x _ => ∀ c : T, c * x ∈ p.map (Φ : (B → R) →ₗ[K] T)) ?_ ?_ ?_ ?_ ht
        · rintro _ ⟨a, ha, rfl⟩ c
          obtain ⟨r, rfl⟩ := Φ.surjective c
          refine ⟨fun i => a * r i, fun i _ => I.mul_mem_right _ ha, ?_⟩
          change Φ _ = Φ r * f a
          rw [hΦ, hΦ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]; ring
        · intro c; rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy c
          rw [mul_add]; exact Submodule.add_mem _ (hx c) (hy c)
        · intro c' x _ hx c
          rw [smul_eq_mul, ← mul_assoc]; exact hx _
      simpa using key 1
  have e1 : ((B → R) ⧸ p) ≃ₗ[K] (T ⧸ (I.map f.toRingHom).restrictScalars K) := Submodule.Quotient.equiv _ _ Φ hp
  have e2 : ((B → R) ⧸ p) ≃ₗ[K] (B → (R ⧸ I.restrictScalars K)) := Submodule.quotientPi _
  have e3 : (T ⧸ (I.map f.toRingHom).restrictScalars K) ≃ₗ[K] (T ⧸ I.map f.toRingHom) :=
    Submodule.Quotient.restrictScalarsEquiv K _
  have e4 : (R ⧸ I.restrictScalars K) ≃ₗ[K] (R ⧸ I) := Submodule.Quotient.restrictScalarsEquiv K _
  rw [← e3.finrank_eq, ← e1.finrank_eq, e2.finrank_eq, ← e4.finrank_eq]
  rw [Module.finrank, rank_fun, Cardinal.toNat_mul, Cardinal.toNat_natCast, Module.finrank]

theorem quot_point {κ : Type} (c : κ → ℂ) :
    Module.finrank ℂ (MvPolynomial κ ℂ ⧸ Ideal.span (Set.range fun v => (MvPolynomial.X v - MvPolynomial.C (c v) : MvPolynomial κ ℂ))) = 1 := by
  set J := Ideal.span (Set.range fun v => (MvPolynomial.X v - MvPolynomial.C (c v) : MvPolynomial κ ℂ)) with hJ
  have h : ∀ a ∈ J, MvPolynomial.aeval (R := ℂ) c a = 0 := by
    intro a ha
    have : J ≤ RingHom.ker (MvPolynomial.aeval (R := ℂ) c) := by
      rw [hJ, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      simp [RingHom.mem_ker]
    exact this ha
  let e : (MvPolynomial κ ℂ ⧸ J) ≃ₐ[ℂ] ℂ := AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ J (MvPolynomial.aeval c) h)
    (Algebra.ofId ℂ _) (by ext) (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro v
      have h1 : Ideal.Quotient.mk J (MvPolynomial.X v) = Ideal.Quotient.mk J (MvPolynomial.C (c v)) :=
        Ideal.Quotient.eq.2 (Ideal.subset_span ⟨v, rfl⟩)
      have h2 : (Ideal.Quotient.liftₐ J (MvPolynomial.aeval c) h) (Ideal.Quotient.mk J (MvPolynomial.X v)) = c v := by
        rw [Ideal.Quotient.liftₐ_apply]; simp
      change (Algebra.ofId ℂ _) ((Ideal.Quotient.liftₐ J (MvPolynomial.aeval c) h) (Ideal.Quotient.mk J (MvPolynomial.X v))) = Ideal.Quotient.mk J (MvPolynomial.X v)
      rw [h2, h1]
      rfl)
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
end quot

section det

theorem Good.const {A : Type*} [CommRing A] (a : A) : Good 0 (C a) a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem Del_det {K : Type*} [Field K] {ι : Type*} {n : ℕ} (E : Matrix (Fin n) (Fin n) (MvPolynomial ι K)[X]) :
    Del E.det = Matrix.det (Matrix.of fun a b => Del (E a b)) := by
  rw [Matrix.det_apply', Matrix.det_apply', map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_prod, map_intCast]
  rfl

theorem Good.neg {A : Type*} [CommRing A] {n : ℕ} {P : A[X]} {p : A} (h : Good n P p) : Good n (-P) (-p) :=
  ⟨by rw [natDegree_neg]; exact h.1, by rw [coeff_neg, h.2]⟩

theorem Good.det {A : Type*} [CommRing A] {n : ℕ} (E : Matrix (Fin n) (Fin n) A[X]) (e : Matrix (Fin n) (Fin n) A)
    (m : Fin n → ℕ) (h : ∀ a b, Good (m a) (E a b) (e a b)) : Good (∑ a, m a) E.det e.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Good.sum _ fun σ _ => ?_
  have h1 : Good (∑ a, m a) (∏ i, E (σ i) i) (∏ i, e (σ i) i) := by
    have := Good.prod Finset.univ (fun i _ => h (σ i) i)
    rwa [Equiv.sum_comp σ m] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · rw [h2]; simpa using h1
  · rw [h2]; simpa using h1.neg

theorem charNorm_ne {N : ℕ} (x : Fin N → ℂ) (hx : Function.Injective x) : characterNorm x ≠ 0 := by
  have h : (Matrix.of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ))) =
      (Matrix.vandermonde x).submatrix id (Fin.revPerm : Equiv.Perm (Fin N)) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, id, Fin.revPerm_apply, Fin.val_rev]
    congr 1; omega
  rw [characterNorm, h, Matrix.det_permute']
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.2 hx)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))) with h2 | h2 <;> rw [h2] <;> simp
end det

section coefs
variable {K : Type*} [Field K] {ι : Type*}

theorem good_coeff {L : ℕ} (P P0 : (MvPolynomial ι K)[X]) (h : Good L (Del P) P0) (j : ℕ) (hj : j ≤ L) :
    Good (L - j) (scale (fun _ => 1) (P.coeff j)) (P0.coeff j) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [← Del_coeff, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (by omega))]
    simp
  · rw [← Del_coeff, Nat.sub_add_cancel hj, h.2]

theorem hom_coeff {L : ℕ} (P0 : (MvPolynomial ι K)[X]) (h : Del P0 = C P0 * X ^ L) (j : ℕ) (hj : j ≤ L) :
    scale (fun _ => 1) (P0.coeff j) = C (P0.coeff j) * X ^ (L - j) := by
  ext1 m
  rw [← Del_coeff, h, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases h1 : m = L - j
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]; simp
end coefs

theorem monic_part {N : ℕ} (M : Fin N → ℕ) (a : Fin N) : (baxterQ M a).Monic ∧ (baxterQ M a).natDegree = M a := by
  have hd : (∑ j : Fin (M a), C (MvPolynomial.X (R := ℂ) (⟨a, j⟩ : CoeffIndex M)) * X ^ (j : ℕ)).degree < (M a : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast j.2)
  exact ⟨monic_X_pow_add hd, natDegree_eq_of_degree_eq_some (by
    unfold baxterQ
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hd), degree_X_pow])⟩

theorem count {N L : ℕ} (x : Fin N → ℂ) (hx : Function.Injective x) (ħ : ℂ) (θ : Fin L → ℂ) (M : Fin N → ℕ)
    (hM : ∑ a, M a = L) :
    (∏ a, (M a).factorial) * Module.finrank ℂ (QAlgebra x ħ θ M) = L.factorial := by
  classical
  let κ := Σ _ : Unit, Fin L
  have hcard : Fintype.card κ = Fintype.card (CoeffIndex M) := by simp [κ, hM]
  let e0 : κ ≃ CoeffIndex M := Fintype.equivOfCardEq hcard
  let qz : Fin N → (MvPolynomial (CoeffIndex M) ℂ)[X] := fun a => ∏ i : Fin (M a), (X - C (MvPolynomial.X ⟨a, i⟩))
  let ψ : CoeffRing M →ₐ[ℂ] MvPolynomial (CoeffIndex M) ℂ := MvPolynomial.aeval fun v => (qz v.1).coeff v.2
  let P0 : (MvPolynomial (CoeffIndex M) ℂ)[X] := ∏ v : CoeffIndex M, (X - C (MvPolynomial.X v))
  have hP0 : P0 = ∏ a, qz a := by simp only [P0, qz]; rw [Fintype.prod_sigma]
  let φ₀ : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial (CoeffIndex M) ℂ := MvPolynomial.aeval fun v => P0.coeff v.2
  have hψq : ∀ a, (baxterQ M a).map ψ.toRingHom = qz a := by
    intro a
    have hm : (qz a).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hd : (qz a).natDegree = M a := by
      simp only [qz]; rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    conv_rhs => rw [hm.as_sum, hd, Finset.sum_range]
    simp [baxterQ, ψ, Polynomial.map_sum]
  have art1 := artin (K := ℂ) M (Equiv.refl _) ψ (by intro a j; simp [ψ, qz])
  have art0 := artin (K := ℂ) (fun _ : Unit => L) e0 φ₀ (by
    rintro ⟨⟩ j
    simp only [φ₀, MvPolynomial.aeval_X]
    congr 1
    simp only [P0]
    rw [← Equiv.prod_comp e0, Fintype.prod_sigma]
    simp)
  set V := characterNorm x with hV
  have hVne : V ≠ 0 := charNorm_ne x hx
  set W := extendedQ x ħ (baxterQ M) (id : Fin N → Fin N) with hW
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] CoeffRing M := MvPolynomial.aeval fun v => MvPolynomial.C V⁻¹ * W.coeff v.2
  -- leading coefficient of the Wronskian
  have hWlead : Good L W (MvPolynomial.C V) := by
    rw [hW, extendedQ, ← hM]
    have h1 : (MvPolynomial.C V : CoeffRing M) =
        Matrix.det (Matrix.of fun a b : Fin N => (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ))) : CoeffRing M)) := by
      rw [hV, characterNorm, RingHom.map_det]; rfl
    rw [h1]
    refine Good.det _ _ M fun a b => ?_
    simp only [Matrix.of_apply, id]
    obtain ⟨hm, hd⟩ := monic_part M a
    have h2 : Good (M a) ((baxterQ M a).comp (X + C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2)))) 1 := by
      have hm' := hm.comp_X_add_C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2))
      have hd' : ((baxterQ M a).comp (X + C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2)))).natDegree = M a := by
        rw [natDegree_comp, natDegree_X_add_C, mul_one, hd]
      refine ⟨hd'.le, ?_⟩
      have := hm'.coeff_natDegree
      rwa [hd'] at this
    have h3 := (Good.const (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ))) : CoeffRing M)).mul h2
    simpa using h3
  -- top part of the Wronskian in the roots
  have hWtop : Good L (Del (W.map ψ.toRingHom)) (C (MvPolynomial.C V) * P0) := by
    have hψC : ∀ c : ℂ, ψ.toRingHom (MvPolynomial.C c) = MvPolynomial.C c := fun c => ψ.commutes c
    have h1 : Del (W.map ψ.toRingHom) = Matrix.det (Matrix.of fun a b : Fin N =>
        Del (C (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ)))) *
          (qz a).comp (X + C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2))))) := by
      rw [hW, extendedQ, ← coe_mapRingHom, RingHom.map_det, Del_det]
      congr 1
      ext1 a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, id, coe_mapRingHom,
        Polynomial.map_mul, map_C, Polynomial.map_comp, Polynomial.map_add, map_X, hψC, hψq]
    have h2 : C (MvPolynomial.C V) * P0 = Matrix.det (Matrix.of fun a b : Fin N =>
        qz a * (C (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ)))) : (MvPolynomial (CoeffIndex M) ℂ)[X])) := by
      have h3 := Matrix.det_mul_column qz (Matrix.of fun a b : Fin N =>
        (C (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ)))) : (MvPolynomial (CoeffIndex M) ℂ)[X]))
      have h4 : (C (MvPolynomial.C V) : (MvPolynomial (CoeffIndex M) ℂ)[X]) = Matrix.det (Matrix.of fun a b : Fin N =>
        (C (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ)))) : (MvPolynomial (CoeffIndex M) ℂ)[X])) := by
        rw [hV, characterNorm, RingHom.map_det, RingHom.map_det]; rfl
      rw [hP0, h4, mul_comm, ← h3]
      rfl
    rw [h1, h2, ← hM]
    refine Good.det _ _ M fun a b => ?_
    simp only [Matrix.of_apply]
    rw [map_mul, mul_comm (qz a)]
    have h5 : Good 0 (Del (C (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ)))) : (MvPolynomial (CoeffIndex M) ℂ)[X]))
        (C (MvPolynomial.C (x a ^ (N - 1 - (b : ℕ))))) := by
      rw [Del_C, scale_C, map_C]; exact Good.const _
    have h6 : Good (M a) (Del ((qz a).comp (X + C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2))))) (qz a) := by
      simp only [qz, Polynomial.prod_comp, map_prod]
      have h7 := Good.prod (A := (MvPolynomial (CoeffIndex M) ℂ)[X]) (Finset.univ : Finset (Fin (M a))) (n := fun _ => 1)
        (P := fun i => Del ((X - C (MvPolynomial.X (⟨a, i⟩ : CoeffIndex M)) : (MvPolynomial (CoeffIndex M) ℂ)[X]).comp (X + C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2)))))
        (p := fun i => X - C (MvPolynomial.X (⟨a, i⟩ : CoeffIndex M))) (by
          intro i _
          have h8 : Del ((X - C (MvPolynomial.X (⟨a, i⟩ : CoeffIndex M)) : (MvPolynomial (CoeffIndex M) ℂ)[X]).comp (X + C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2)))) =
              C (X - C (MvPolynomial.X (⟨a, i⟩ : CoeffIndex M))) * X + C (C (MvPolynomial.C (((N : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2))) := by
            simp only [sub_comp, X_comp, C_comp, map_sub, map_add, Del_X, Del_C, scale_C, scale_X, map_C,
              Polynomial.map_mul, map_X, pow_one]
            ring
          rw [h8]
          exact ⟨natDegree_linear_le, by simp [coeff_C]⟩)
      simpa using h7
    simpa using h5.mul h6
  have hW' : Good L (Del ((C (MvPolynomial.C V⁻¹) * W).map ψ.toRingHom)) P0 := by
    have hψC : ∀ c : ℂ, ψ.toRingHom (MvPolynomial.C c) = MvPolynomial.C c := fun c => ψ.commutes c
    rw [Polynomial.map_mul, map_mul, map_C, hψC, Del_C, scale_C, map_C]
    have h5 : Good 0 (C (C (MvPolynomial.C V⁻¹)) : ((MvPolynomial (CoeffIndex M) ℂ)[X])[X]) (C (MvPolynomial.C V⁻¹)) :=
      Good.const _
    have h6 := h5.mul hWtop
    rw [zero_add, ← mul_assoc, ← C_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hVne] at h6
    simpa using h6
  have hDelP0 : Del P0 = C P0 * X ^ L := by
    simp only [P0, map_prod]
    have : ∀ v : CoeffIndex M, Del (X - C (MvPolynomial.X v) : (MvPolynomial (CoeffIndex M) ℂ)[X]) =
        C (X - C (MvPolynomial.X v)) * X := by
      intro v
      simp only [map_sub, Del_X, Del_C, scale_X, Polynomial.map_mul, map_C, map_X, pow_one]
      ring
    simp only [this]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hcard]
    simp [κ]
  have hφ₁ : ∀ v : κ, (ψ.comp φ) (MvPolynomial.X v) = ((C (MvPolynomial.C V⁻¹) * W).map ψ.toRingHom).coeff v.2 := by
    intro v
    rw [AlgHom.comp_apply, coeff_map, coeff_C_mul]
    simp only [φ, MvPolynomial.aeval_X]
    rfl
  have hφ₀ : ∀ v : κ, φ₀ (MvPolynomial.X v) = P0.coeff v.2 := fun v => by simp [φ₀]
  have def1 := deform (K := ℂ) (fun v : κ => L - (v.2 : ℕ)) (fun _ : CoeffIndex M => 1) φ₀ (ψ.comp φ)
    (fun v => by rw [hφ₀]; exact hom_coeff P0 hDelP0 _ v.2.2.le)
    (fun v => by rw [hφ₀, hφ₁]; exact good_coeff _ P0 hW' _ v.2.2.le)
    (fun β : (∀ v : κ, Fin ((v.2 : ℕ) + 1)) => ∏ v, MvPolynomial.X (R := ℂ) (e0 v) ^ (β v : ℕ))
    (fun β => ∑ v, (β v : ℕ))
    (fun β => by
      rw [map_prod, map_prod]
      simp only [map_pow, scale_X, pow_one, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
    art0
  -- the ideals
  let c : κ → ℂ := fun v => (∏ l : Fin L, (X - C (θ l))).coeff v.2
  let J : Ideal (MvPolynomial κ ℂ) := Ideal.span (Set.range fun v => (MvPolynomial.X v - MvPolynomial.C (c v) : MvPolynomial κ ℂ))
  let I : Ideal (CoeffRing M) := Ideal.span (Set.range fun n : ℕ => (quantisation x ħ θ M).coeff n)
  have hprod : (∏ l : Fin L, (X - C (MvPolynomial.C (θ l))) : (CoeffRing M)[X]) =
      (∏ l : Fin L, (X - C (θ l))).map (MvPolynomial.C : ℂ →+* CoeffRing M) := by
    rw [Polynomial.map_prod]; simp
  have hcoef : ∀ n, (quantisation x ħ θ M).coeff n =
      W.coeff n - MvPolynomial.C V * MvPolynomial.C ((∏ l : Fin L, (X - C (θ l))).coeff n) := by
    intro n
    rw [quantisation, hprod, coeff_sub, coeff_C_mul, coeff_map]
  have hθm : (∏ l : Fin L, (X - C (θ l))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hθd : (∏ l : Fin L, (X - C (θ l))).natDegree = L := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hφX : ∀ v : κ, φ (MvPolynomial.X v - MvPolynomial.C (c v)) =
      MvPolynomial.C V⁻¹ * (quantisation x ħ θ M).coeff v.2 := by
    intro v
    have : φ (MvPolynomial.C (c v)) = MvPolynomial.C (c v) := φ.commutes _
    rw [map_sub, this, hcoef, mul_sub, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hVne]
    simp [φ, c]
  have hI : J.map φ.toRingHom = I := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      change φ _ ∈ I
      rw [hφX]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨n, rfl⟩
      change (quantisation x ħ θ M).coeff n ∈ J.map φ.toRingHom
      rcases Nat.lt_trichotomy n L with h | h | h
      · have h1 : (quantisation x ħ θ M).coeff n = MvPolynomial.C V * φ (MvPolynomial.X (⟨(), ⟨n, h⟩⟩ : κ) - MvPolynomial.C (c ⟨(), ⟨n, h⟩⟩)) := by
          rw [hφX, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hVne]; simp
        rw [h1]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ.toRingHom (Ideal.subset_span ⟨_, rfl⟩))
      · subst h
        have h2 := hθm.coeff_natDegree
        rw [hθd] at h2
        rw [hcoef, hWlead.2, h2]
        simp
      · rw [hcoef, coeff_eq_zero_of_natDegree_lt (hWlead.1.trans_lt h), coeff_eq_zero_of_natDegree_lt (by rw [hθd]; exact h)]
        simp
  have q1 := quot_count (K := ℂ) ψ _ art1 I
  have q2 := quot_count (K := ℂ) (ψ.comp φ) _ def1 J
  have hmap : J.map (ψ.comp φ).toRingHom = I.map ψ.toRingHom := by
    rw [← hI, Ideal.map_map]; rfl
  rw [hmap, quot_point, mul_one, card_box] at q2
  rw [card_box] at q1
  rw [← q1, q2]
  simp
end C2

namespace C2
section weight

theorem count_words {N L : ℕ} (M : Fin N → ℕ) (hM : ∑ a, M a = L) :
    (∏ a, (M a).factorial) * (Finset.univ.filter fun s : Fin L → Fin N =>
      ∀ a, (Finset.univ.filter fun l => s l = a).card = M a).card = L.factorial := by
  classical
  have h1 : (∑ a : Fin N, (MvPolynomial.X a : MvPolynomial (Fin N) ℚ)) ^ L =
      ∑ s : Fin L → Fin N, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a => (Finset.univ.filter fun l => s l = a).card) 1 := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp only [map_one, one_mul, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← Finset.prod_fiberwise (s := Finset.univ) (g := s)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_congr rfl (fun l hl => by rw [(Finset.mem_filter.1 hl).2]), Finset.prod_const]
  have h2 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin N))
    (fun a => (MvPolynomial.X a : MvPolynomial (Fin N) ℚ)) L
  rw [h1] at h2
  have h3 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm M)) h2
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at h3
  have h4 : ∀ k : Fin N → ℕ, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm M)
      ((Nat.multinomial Finset.univ k : MvPolynomial (Fin N) ℚ) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ k i) =
      if k = M then (Nat.multinomial Finset.univ M : ℚ) else 0 := by
    intro k
    have : ∏ i, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ k i =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      simp
    rw [this, ← map_natCast (MvPolynomial.C : ℚ →+* _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases h : k = M
    · simp [h]
    · simp [h]
  simp only [h4] at h3
  rw [Finset.sum_ite_eq' , if_pos (by simp [Finset.mem_piAntidiag, hM])] at h3
  simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq] at h3
  rw [Finset.sum_boole] at h3
  have h5 := Nat.multinomial_spec (Finset.univ : Finset (Fin N)) M
  rw [hM] at h5
  rw [← h5]
  congr 1
  have h6 := Nat.cast_injective (R := ℚ) h3
  rw [← h6]
  congr 1
  ext s
  simp [funext_iff]

open OMA.S_arxiv_2008_10597_c2

theorem finrank_weight {N L : ℕ} (M : Fin N → ℕ) :
    Module.finrank ℂ (weightSpace L M) = (Finset.univ.filter fun s : Fin L → Fin N =>
      ∀ a, (Finset.univ.filter fun l => s l = a).card = M a).card := by
  classical
  let b : Module.Basis (Fin L → Fin N) ℂ (HilbertSpace N L) :=
    Basis.piTensorProduct (fun _ : Fin L => Pi.basisFun ℂ (Fin N))
  have hb : ∀ s, b s = PiTensorProduct.tprod ℂ (fun l => Pi.single (s l) (1 : ℂ)) := by
    intro s
    simp only [b, Basis.piTensorProduct_apply]
    congr 1
    funext l
    simp
  have hc : ∀ a s, cartan N L a (b s) = ((Finset.univ.filter fun l => s l = a).card : ℂ) • b s := by
    intro a s
    rw [cartan, LinearMap.sum_apply]
    have h1 : ∀ l : Fin L, PiTensorProduct.map (fun k : Fin L =>
        if k = l then (LinearMap.single ℂ (fun _ : Fin N => ℂ) a) ∘ₗ (LinearMap.proj a) else LinearMap.id) (b s) =
        if s l = a then b s else 0 := by
      intro l
      rw [hb, PiTensorProduct.map_tprod]
      split_ifs with h
      · congr 1
        funext k
        by_cases hk : k = l
        · subst hk; simp [h]
        · simp [hk]
      · apply MultilinearMap.map_coord_zero _ l
        simp only [if_true, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Pi.single_eq_of_ne (Ne.symm h)]
        simp
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hr : ∀ a v s, b.repr (cartan N L a v) s = ((Finset.univ.filter fun l => s l = a).card : ℂ) * b.repr v s := by
    intro a v s
    have : (Finsupp.lapply s ∘ₗ b.repr.toLinearMap ∘ₗ cartan N L a) =
        ((Finset.univ.filter fun l => s l = a).card : ℂ) • (Finsupp.lapply s ∘ₗ b.repr.toLinearMap) := by
      refine b.ext fun t => ?_
      simp only [LinearMap.comp_apply, hc, map_smul, LinearMap.smul_apply, LinearEquiv.coe_coe,
        Module.Basis.repr_self, Finsupp.lapply_apply, smul_eq_mul]
      by_cases h : t = s
      · subst h; rfl
      · simp [h]
    have h2 := LinearMap.congr_fun this v
    simpa using h2
  set F := Finset.univ.filter fun s : Fin L → Fin N =>
      ∀ a, (Finset.univ.filter fun l => s l = a).card = M a with hF
  have hw : weightSpace L M = Submodule.span ℂ (Set.range fun s : F => b s) := by
    apply le_antisymm
    · intro v hv
      rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun s _ => ?_
      by_cases hs : s ∈ F
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
      · have : ∃ a, (Finset.univ.filter fun l => s l = a).card ≠ M a := by
          by_contra h
          push Not at h
          exact hs (by simpa [hF] using h)
        obtain ⟨a, ha⟩ := this
        have h1 := (Submodule.mem_iInf _).1 hv a
        rw [Module.End.mem_eigenspace_iff] at h1
        have h2 := hr a v s
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
        have h3 : ((M a : ℂ) - ((Finset.univ.filter fun l => s l = a).card : ℂ)) * b.repr v s = 0 := by
          rw [sub_mul, h2, sub_self]
        have h4 : b.repr v s = 0 := by
          rcases mul_eq_zero.1 h3 with h | h
          · exact absurd (by exact_mod_cast (sub_eq_zero.1 h).symm) ha
          · exact h
        rw [h4, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      have hs' : ∀ a, (Finset.univ.filter fun l => s l = a).card = M a := by simpa [hF] using hs
      refine (Submodule.mem_iInf _).2 fun a => ?_
      rw [Module.End.mem_eigenspace_iff]
      simp only [hc, hs']
  rw [hw]
  have := finrank_span_eq_card (b.linearIndependent.comp (Subtype.val : F → _) Subtype.val_injective)
  rw [Fintype.card_coe] at this
  exact this
end weight
end C2


theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10597_c2.main := by
  intro N L x hx ħ θ M hM
  have c1 := C2.count x hx ħ θ M hM
  have c2 := C2.count_words M hM
  have c3 := C2.finrank_weight (L := L) M
  have hpos : 0 < ∏ a, (M a).factorial := Finset.prod_pos fun a _ => Nat.factorial_pos _
  have h : Module.finrank ℂ (OMA.S_arxiv_2008_10597_c2.QAlgebra x ħ θ M) =
      Module.finrank ℂ (OMA.S_arxiv_2008_10597_c2.weightSpace L M) := by
    rw [c3]
    exact Nat.eq_of_mul_eq_mul_left hpos (c1.trans c2.symm)
  refine ⟨Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h0 => ?_), h⟩
  rw [h0, mul_zero] at c1
  exact (Nat.factorial_pos L).ne c1
