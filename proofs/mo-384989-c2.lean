import OMAStatements.S_mo_384989_c2

open Module OMA.S_mo_384989_c2
namespace CubicDescent

variable {k₀ k A : Type} [Field k₀] [Field k] [Algebra k₀ k]
  [DivisionRing A] [Algebra k A] [StarRing A]

private lemma findElement [CharZero A] [Algebra.IsCentral k A]
    (hd : finrank k A = 9) (τ : k ≃ₐ[k₀] k) (ht : τ ≠ AlgEquiv.refl)
    (hs : ∀ t, star (algebraMap k A t) = algebraMap k A (τ t)) :
    ∃ u : A, star u = u ∧ u ∉ Subalgebra.center k A := by
  by_contra! hall
  obtain ⟨t, ht⟩ : ∃ t, τ t ≠ t := by
    by_contra! h
    exact ht (AlgEquiv.ext h)
  let r := algebraMap k A t
  let s := r - star r
  have sn : s ≠ 0 := by
    unfold s r
    rw [hs]
    exact sub_ne_zero.mpr (fun e => ht ((algebraMap k A).injective e.symm))
  have sc (z : A) : s * z = z * s := by
    unfold s r
    rw [hs, sub_mul, mul_sub, Algebra.commutes, Algebra.commutes (τ t)]
  have hc : Subalgebra.center k A = ⊤ := by
    apply top_unique
    intro x _
    apply Subalgebra.mem_center_iff.mpr
    intro y
    have e := Subalgebra.mem_center_iff.mp (hall (x + star x) (by simp [add_comm])) y
    have f := Subalgebra.mem_center_iff.mp (hall (s * (x - star x)) (by
      have ss : star s = -s := by simp [s]
      rw [star_mul, star_sub, star_star, ss, mul_neg, ← neg_mul, neg_sub, sc])) y
    have g : y * (x - star x) = (x - star x) * y := by
      apply mul_left_cancel₀ sn
      simpa only [← mul_assoc, sc y] using f
    apply mul_left_cancel₀ (show (2 : A) ≠ 0 by norm_num)
    rw [two_mul, two_mul]
    calc
      _ = y * (x + star x) + y * (x - star x) := by noncomm_ring
      _ = _ := by rw [e, g]; noncomm_ring
  have h := Subalgebra.finrank_eq_one_iff.mpr
    (hc.symm.trans (Algebra.IsCentral.center_eq_bot k A))
  have he : finrank k (⊤ : Subalgebra k A) = finrank k A :=
    Subalgebra.topEquiv.toLinearEquiv.finrank_eq
  omega

omit [StarRing A] in
private lemma rankThree [FiniteDimensional k A] (hd : finrank k A = 9)
    (D : Subalgebra k A) (hb : D ≠ ⊥) (ht : D ≠ ⊤) : finrank k D = 3 := by
  let := divisionRingOfFiniteDimensional k D
  have dv : finrank k D ∣ 9 := hd ▸ Module.finrank_dvd_finrank_right k D A
  have h₁ : finrank k D ≠ 1 := mt Subalgebra.finrank_eq_one_iff.mp hb
  have h₉ : finrank k D ≠ 9 := by
    intro he
    have eq : D.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (he.trans hd.symm)
    exact ht (top_unique fun x _ => show x ∈ D.toSubmodule from eq.symm ▸ Submodule.mem_top)
  have h : ∀ n : ℕ, n ∣ 9 → n ≠ 1 → n ≠ 9 → n = 3 := by
    intro n hn
    have := Nat.le_of_dvd (by decide : 0 < 9) hn
    interval_cases n <;> norm_num at *
  exact h _ dv h₁ h₉

omit [StarRing A] in
private lemma centralRank [FiniteDimensional k A] (hd : finrank k A = 9)
    (u : A) (hu : u ∉ Subalgebra.center k A) :
    finrank k (Subalgebra.centralizer k {u}) = 3 ∧
    Subalgebra.centralizer k {u} = Algebra.adjoin k {u} ∧
    (minpoly k u).natDegree = 3 := by
  let D := Subalgebra.centralizer k ({u} : Set A)
  let B := Algebra.adjoin k ({u} : Set A)
  have hD : D ≠ ⊤ := fun h => hu ((Subalgebra.centralizer_eq_top_iff_subset k).mp h rfl)
  have hB : B ≠ ⊥ := by
    intro h
    have hm : u ∈ B := Algebra.self_mem_adjoin_singleton k u
    rw [h] at hm
    exact hu (bot_le (a := Subalgebra.center k A) hm)
  have le : B ≤ D := Algebra.adjoin_le fun y hy => by
    obtain rfl : y = u := hy
    exact (Subalgebra.mem_centralizer_iff k).mpr (by simp)
  have d := rankThree hd D (fun e => hB (eq_bot_iff.mpr (le.trans_eq e))) hD
  have b := rankThree hd B hB (fun e => hD (top_unique (e ▸ le)))
  have eq : D.toSubmodule = B.toSubmodule :=
    (Submodule.eq_of_le_of_finrank_eq (show B.toSubmodule ≤ D.toSubmodule from le)
      (b.trans d.symm)).symm
  refine ⟨d, SetLike.ext fun x => show x ∈ D.toSubmodule ↔ x ∈ B.toSubmodule by rw [eq], ?_⟩
  have span : Submodule.span k (Set.range fun i : Fin (minpoly k u).natDegree =>
      u ^ (i : ℕ)) = B.toSubmodule := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact B.pow_mem (Algebra.self_mem_adjoin_singleton k u) _
    · intro x hx
      obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval k u hx
      exact (Algebra.IsIntegral.isIntegral (R := k) u).mem_span_pow ⟨p, hp.symm⟩
  have h := finrank_span_eq_card (linearIndependent_pow (K := k) u)
  rw [span, Fintype.card_fin] at h
  exact h.symm.trans b

-- 对三次关系取差商。左、右乘 u 的差在这个算子上消失。
private structure Transfer (k A : Type) [Field k] [DivisionRing A] [Algebra k A] [StarRing A] where
  E : Subalgebra k A
  rank : finrank k E = 3
  comm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x
  stable : ∀ x ∈ E, star x ∈ E
  inv : ∀ x ∈ E, x⁻¹ ∈ E
  P : A →ₗ[k] A
  nz : P 1 ≠ 0
  mem : ∀ z, P z ∈ E
  symm : ∀ z, P (star z) = star (P z)
  bil : ∀ a ∈ E, ∀ b ∈ E, ∀ z, P (a * z * b) = a * P z * b
  u : A
  a : A
  b : A
  su : star u = u
  ca : ∀ z, a * z = z * a
  cb : ∀ z, b * z = z * b
  formula : ∀ z, P z = (u*u - a*u - b)*z + (u-a)*z*u + z*(u*u)

private lemma cubic [CharZero k] [FiniteDimensional k A] (τ : k ≃ₐ[k₀] k)
    (hs : ∀ t, star (algebraMap k A t) = algebraMap k A (τ t))
    (u : A) (hu : star u = u) (hd : (minpoly k u).natDegree = 3) :
    ∃ a b c : A, (∀ z, a*z = z*a) ∧ (∀ z, b*z = z*b) ∧ (∀ z, c*z = z*c) ∧
      star a = a ∧ star b = b ∧ u*u*u = c + b*u + a*(u*u) ∧
      u*u - a*u - b + (u-a)*u + u*u ≠ 0 := by
  have li := linearIndependent_pow (K := k) u
  rw [hd] at li
  have hm := (Algebra.IsIntegral.isIntegral (R := k) u).mem_span_pow
    (y := u^3) ⟨Polynomial.X^3, by simp⟩
  rw [hd] at hm
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hm
  let φ := algebraMap k A
  have eq : u*u*u = φ (f 0) + φ (f 1)*u + φ (f 2)*(u*u) := by
    simpa [Fin.sum_univ_three, Algebra.smul_def, pow_succ, φ] using hf.symm
  have t := congrArg star eq
  simp only [star_mul, star_add, hu, φ, hs] at t
  rw [← Algebra.commutes, ← Algebra.commutes (τ (f 2)), ← mul_assoc u] at t
  have tf : ∀ i, τ (f i) = f i := by
    apply Fintype.linearIndependent_iffₛ.mp li (fun i => τ (f i)) f
    simpa [Fin.sum_univ_three, Algebra.smul_def, pow_succ, φ] using t.symm.trans eq
  refine ⟨φ (f 2), φ (f 1), φ (f 0), fun z => Algebra.commutes _ z,
    fun z => Algebra.commutes _ z, fun z => Algebra.commutes _ z,
    by rw [show φ = _ from rfl, hs, tf], by rw [show φ = _ from rfl, hs, tf], eq, ?_⟩
  intro he
  have hh : ∑ i : Fin 3, (![ -f 1, -(f 2 + f 2), 3 ] : Fin 3 → k) i • u ^ (i : ℕ) = 0 := by
    simp [Fin.sum_univ_three, Algebra.smul_def, pow_two]
    rw [show algebraMap k A (3 : k) = 3 by
      rw [show (3 : k) = 1+1+1 by norm_num, map_add, map_add, map_one]; norm_num]
    unfold φ at he
    convert he using 1
    noncomm_ring
  have := Fintype.linearIndependent_iff.mp li _ hh 2
  change (3 : k) = 0 at this
  norm_num at this

private lemma build [CharZero k] [FiniteDimensional k A] (hd : finrank k A = 9)
    (τ : k ≃ₐ[k₀] k) (hs : ∀ t, star (algebraMap k A t) = algebraMap k A (τ t))
    (u : A) (hu : star u = u) (hn : u ∉ Subalgebra.center k A) :
    Nonempty (Transfer k A) := by
  obtain ⟨hr, he, hm⟩ := centralRank hd u hn
  obtain ⟨a,b,c,ca,cb,cc,sa,sb,eq,nz⟩ := cubic τ hs u hu hm
  let E := Subalgebra.centralizer k ({u} : Set A)
  have mem (x : A) : x ∈ E ↔ u*x = x*u := by
    rw [Subalgebra.mem_centralizer_iff]
    simp
  have comm (x) (hx : x ∈ E) (y) (hy : y ∈ E) : x*y = y*x := by
    have hy' : y ∈ Algebra.adjoin k {u} := he ▸ hy
    exact (Subalgebra.mem_centralizer_iff k).mp
      (Algebra.adjoin_le_centralizer_centralizer k {u} hy') x hx
  let v := u*u - a*u - b
  let P : A →ₗ[k] A :=
    { toFun := fun z => v*z + (u-a)*z*u + z*(u*u)
      map_add' := by intros; noncomm_ring
      map_smul' := by intros; simp [smul_add] }
  have sv : star v = v := by simp only [v, star_sub, star_mul, hu, sa, sb, ca u]
  have uv : u*v = c := by
    unfold v
    rw [mul_sub, mul_sub, ← mul_assoc, eq, ← mul_assoc u a, ← ca u, ← cb u]
    noncomm_ring
  have vu : v*u = c := by unfold v; rw [sub_mul, sub_mul, eq]; noncomm_ring
  refine ⟨⟨E,hr,comm,?_,?_,P,?_,?_,?_,?_,u,a,b,hu,ca,cb,fun _ => rfl⟩⟩
  · intro x hx
    exact (mem _).mpr (by simpa [hu] using congrArg star ((mem x).mp hx).symm)
  · intro x hx
    exact (mem _).mpr (Commute.inv_right₀ ((mem x).mp hx))
  · simpa [P,v] using nz
  · intro z
    apply (mem _).mpr
    change u*(v*z + (u-a)*z*u + z*(u*u)) = (v*z + (u-a)*z*u + z*(u*u))*u
    rw [mul_add, mul_add, ← mul_assoc u v, uv, add_mul, add_mul, mul_assoc z (u*u),
      eq, cc z, ← mul_assoc u _ u, ← mul_assoc u (u-a), mul_sub, ← ca u]
    unfold v
    simp only [sub_mul, ca z, cb z, mul_assoc]
    noncomm_ring
  · intro z
    change v*star z + (u-a)*star z*u + star z*(u*u) = star (v*z + (u-a)*z*u + z*(u*u))
    simp only [star_add, star_mul, star_sub, hu, sa, sv]
    unfold v
    simp only [sub_mul, mul_sub, ← mul_assoc]
    rw [ca (star z), cb (star z), ca u, mul_assoc u a, ca (star z)]
    noncomm_ring
  · intro x hx y hy z
    have eu := (mem x).mp hx
    have ey := (mem y).mp hy
    have ev := comm v ((mem v).mpr (uv.trans vu.symm)) x hx
    have ew : (u-a)*x = x*(u-a) := by rw [sub_mul, mul_sub, eu, ca]
    change v*(x*z*y) + (u-a)*(x*z*y)*u + x*z*y*(u*u) =
      x*(v*z + (u-a)*z*u + z*(u*u))*y
    simp only [mul_add, add_mul, ← mul_assoc, ev, ew]
    simp only [mul_assoc, ← ey]

private lemma smallKernel {F V W : Type} [DivisionRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (f : V →ₗ[F] W)
    (h : finrank F W < finrank F V) : ∃ x, f x = 0 ∧ x ≠ 0 := by
  by_contra! hh
  exact h.not_ge (LinearMap.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero f).mpr hh))

namespace Transfer
variable (T : Transfer k A) {h : A}

private def B (h x y : A) := T.P (x*h*star y)

private lemma flip (hh : star h = h) (x y : A) : T.B h y x = star (T.B h x y) := by
  simp only [B, ← T.symm, star_mul, star_star, hh, mul_assoc]

private lemma left (h x y r : A) (hr : r ∈ T.E) :
    T.B h (r*x) y = r * T.B h x y := by
  simpa [B, mul_assoc] using T.bil r hr 1 T.E.one_mem (x*h*star y)

private lemma erase (h x z : A) (hx : x = 0 ∨ T.B h x x ≠ 0) :
    ∃ r ∈ T.E, T.B h z x = r * T.B h x x := by
  rcases hx with rfl|hx
  · exact ⟨0, T.E.zero_mem, by simp [B]⟩
  exact ⟨_, T.E.mul_mem (T.mem (z*h*star x)) (T.inv _ (T.mem (x*h*star x))),
    (inv_mul_cancel_right₀ hx _).symm⟩

private lemma nextVec [CharZero A] (hd : finrank k A = 9) (hh : star h = h) (hn : h ≠ 0)
    (x y : A) (hx : x = 0 ∨ T.B h x x ≠ 0) (hy : y = 0 ∨ T.B h y y ≠ 0)
    (hxy : T.B h x y = 0) :
    ∃ w, T.B h w x = 0 ∧ T.B h w y = 0 ∧ T.B h w w ≠ 0 := by
  have : FiniteDimensional k A := Module.finite_of_finrank_pos (by omega)
  let f : A →ₗ[k] T.E × T.E :=
    { toFun := fun w => (⟨T.B h w x, T.mem _⟩, ⟨T.B h w y, T.mem _⟩)
      map_add' := by intros; ext <;> simp [B, add_mul]
      map_smul' := by intros; ext <;> simp [B] }
  obtain ⟨w, hw, wn⟩ := smallKernel f (by rw [finrank_prod, T.rank, hd]; decide)
  have wx : T.B h w x = 0 := congrArg (fun z : T.E × T.E => (z.1 : A)) hw
  have wy : T.B h w y = 0 := congrArg (fun z : T.E × T.E => (z.2 : A)) hw
  by_cases ww : T.B h w w = 0
  · let z := (h * star w)⁻¹
    have zw : T.B h z w = T.P 1 := by
      rw [B, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hn (star_ne_zero.mpr wn))]
    obtain ⟨r, hr, er⟩ := T.erase h x z hx
    obtain ⟨s, hs, es⟩ := T.erase h y z hy
    let v := z - r*x - s*y
    have ev (t : A) : T.B h v t = T.B h z t - r*T.B h x t - s*T.B h y t := by
      rw [← T.left _ _ _ _ hr, ← T.left _ _ _ _ hs]
      simp only [v, B, sub_mul, map_sub]
    have vx : T.B h v x = 0 := by rw [ev, er, T.flip hh x y, hxy]; simp
    have vy : T.B h v y = 0 := by rw [ev, es, hxy]; simp
    have vw : T.B h v w = T.P 1 := by
      rw [ev, T.flip hh w x, T.flip hh w y, wx, wy, zw]; simp
    by_cases vv : T.B h v v = 0
    · have add (t : A) : T.B h (v+w) t = T.B h v t + T.B h w t := by
        simp only [B, add_mul, map_add]
      refine ⟨v+w, by rw [add, vx, wx, add_zero], by rw [add, vy, wy, add_zero], ?_⟩
      rw [add, T.flip hh (v+w) v, T.flip hh (v+w) w, add, add, vv, ww,
        T.flip hh v w, vw, zero_add, add_zero, star_star, ← T.symm, star_one, ← two_mul]
      exact mul_ne_zero (by norm_num) T.nz
    · exact ⟨v, vx, vy, vv⟩
  · exact ⟨w, wx, wy, ww⟩

private lemma diagonalize [CharZero A] (hd : finrank k A = 9) (hh : star h = h) (hn : h ≠ 0) :
    ∃ d, Diagonal T.E T.P h d := by
  obtain ⟨x, _, _, xx⟩ := T.nextVec hd hh hn 0 0 (.inl rfl) (.inl rfl) (by simp [B])
  obtain ⟨y, yx, _, yy⟩ := T.nextVec hd hh hn x 0 (.inr xx) (.inl rfl) (by simp [B])
  obtain ⟨z, zy, zx, zz⟩ := T.nextVec hd hh hn y x (.inr yy) (.inr xx) yx
  have xy : T.B h x y = 0 := by rw [T.flip hh y x, yx, star_zero]
  have xz : T.B h x z = 0 := by rw [T.flip hh z x, zx, star_zero]
  have yz : T.B h y z = 0 := by rw [T.flip hh z y, zy, star_zero]
  let X : Fin 3 → A := ![x,y,z]
  refine ⟨fun i => T.B h (X i) (X i), fun i =>
    ⟨T.mem _, (T.flip hh _ _).symm, ?_⟩, X, ?_⟩
  · fin_cases i
    · exact xx
    · exact yy
    · exact zz
  · intro i j
    change T.B h (X i) (X j) = _
    fin_cases i <;> fin_cases j <;> simp [X, xy, xz, yz, yx, zx, zy]

variable {x y d e : Fin 3 → A} {h' : A}

private lemma coordinates (hd : finrank k A = 9)
    (dn : ∀ i, d i ≠ 0)
    (hx : ∀ i j, T.P (x i * h * star (x j)) = if i = j then d i else 0)
    (z : A) : ∃ r : Fin 3 → A, (∀ i, r i ∈ T.E) ∧ (∑ i, r i * x i) = z := by
  have : FiniteDimensional k A := Module.finite_of_finrank_pos (by omega)
  let f : (Fin 3 → T.E) →ₗ[k] A :=
    { toFun := fun r => ∑ i, (r i : A) * x i
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro r hr
    funext j
    apply Subtype.ext
    change (r j : A) = 0
    have key : (∑ i, (r i : A) * T.P (x i * h * star (x j))) = 0 := by
      calc
        _ = T.P (f r * h * star (x j)) := by
          change _ = T.P ((∑ i, (r i : A) * x i) * h * star (x j))
          rw [Finset.sum_mul, Finset.sum_mul, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          exact (T.left h (x i) (x j) _ (r i).property).symm
        _ = 0 := by simp [hr]
    simpa [hx, mul_ite, dn] using key
  have dim : finrank k (Fin 3 → T.E) = finrank k A := by
    rw [finrank_pi_fintype, hd]
    simp [T.rank]
  obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨fun i => r i, fun i => (r i).property, hr⟩

private lemma changeGram (hy : ∀ i j, T.P (y i * h' * star (y j)) =
      if i = j then e i else 0)
    (r s : Fin 3 → A) (hr : ∀ i, r i ∈ T.E) (hs : ∀ i, s i ∈ T.E) :
    T.P ((∑ i, r i*y i) * h' * star (∑ j, s j*y j)) =
      ∑ i, r i * e i * star (s i) := by
  rw [Finset.sum_mul, Finset.sum_mul, map_sum, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, map_sum]
  have term (j : Fin 3) :
      T.P (r i*y i*h'*star (s j*y j)) =
      r i * (if i = j then e i else 0) * star (s j) := by
    rw [← hy, ← T.bil _ (hr i) _ (T.stable _ (hs j))]
    simp only [star_mul, mul_assoc]
  simp only [term]
  simp [mul_ite, ite_mul]

private lemma forward (hd : finrank k A = 9)
    (en : ∀ i, e i ≠ 0)
    (hx : ∀ i j, T.P (x i * h * star (x j)) = if i = j then d i else 0)
    (hy : ∀ i j, T.P (y i * h' * star (y j)) = if i = j then e i else 0)
    (g : A) (hg : g*h'*star g = h) : Matches T.E d e := by
  choose m hm eq using fun i => T.coordinates hd en hy (x i * g)
  refine ⟨m, hm, fun i j => ?_⟩
  rw [← T.changeGram hy _ _ (hm i) (hm j), eq, eq, ← hx, ← hg]
  simp only [star_mul, mul_assoc]


-- 在除环上取左线性组合。右乘 u 改变的是系数，不能与向量交换。
private def C (r x : Fin 3 → A) : A := ∑ i, r i * x i
private def shift (u : A) (r : Fin 3 → A) : Fin 3 → A := fun i => r i * u

omit [StarRing A] in
private lemma relation (x y : Fin 3 → A) :
    ∃ r : Fin 3 → A, C r x = 0 ∧ C r y = 0 ∧ r ≠ 0 := by
  let f : (Fin 3 → A) →ₗ[A] A × A :=
    { toFun := fun r => (C r x, C r y)
      map_add' := by intros; simp [C, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [C, Finset.mul_sum, mul_assoc] }
  obtain ⟨r, hr, rn⟩ := smallKernel f (by simp [finrank_prod])
  exact ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr, rn⟩

-- 展开差商后，只出现系数的零次、一次、二次移动。
private lemma contract (r x : Fin 3 → A) (z : A) (rx : C r x = 0) :
    (∑ i, r i * T.P (x i * z)) =
      (C (shift T.u (shift T.u r)) x - T.a*C (shift T.u r) x)*z +
      C (shift T.u r) x*z*T.u := by
  have term (i : Fin 3) : r i * T.P (x i*z) =
      (r i*T.u*T.u*x i - T.a*(r i*T.u*x i) - T.b*(r i*x i))*z +
      (r i*T.u*x i - T.a*(r i*x i))*z*T.u + r i*x i*z*(T.u*T.u) := by
    rw [T.formula, T.ca (r i * T.u * x i), T.cb (r i * x i), T.ca (r i*x i)]
    simp only [mul_add, sub_mul, mul_sub, ← mul_assoc]
    rw [← T.ca (r i), ← T.cb (r i), ← T.ca (r i*T.u*x i), ← T.ca (r i*x i), ← T.cb (r i*x i)]
    noncomm_ring
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  unfold C at rx
  rw [rx]
  simp [C, shift]

private lemma compress (r x : Fin 3 → A) (h : A) (rx : C r x = 0) :
    (∑ j, (∑ i, r i * T.P (x i * h * star (x j))) * star (r j)) =
      C (shift T.u r) x * h * star (C (shift T.u r) x) := by
  let q := C (shift T.u r) x
  let w := C (shift T.u (shift T.u r)) x - T.a*q
  have t (j : Fin 3) : (∑ i, r i * T.P (x i * h * star (x j))) * star (r j) =
      w * h * star (r j*x j) + q * h * star (r j*T.u*x j) := by
    simp_rw [mul_assoc (x _) h, T.contract r x _ rx]
    simp only [w,q,star_mul,T.su,add_mul,mul_assoc]
  simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum, ← star_sum]
  unfold C at rx
  rw [rx, star_zero, mul_zero, zero_add]
  rfl


private lemma recover (hn : h ≠ 0) (p q : A) (hp : p ≠ 0)
    (he : p*h*star p = q*h'*star q) : ∃ g : Aˣ, (g : A)*h'*star (g : A) = h := by
  have hq : q ≠ 0 := by
    intro hq
    exact mul_ne_zero (mul_ne_zero hp hn) (star_ne_zero.mpr hp) (by rw [he, hq]; simp)
  refine ⟨Units.mk0 (p⁻¹*q) (mul_ne_zero (inv_ne_zero hp) hq), ?_⟩
  change p⁻¹*q*h'*star (p⁻¹*q) = h
  rw [star_mul, star_inv₀, mul_assoc p⁻¹ q, ← mul_assoc, mul_assoc p⁻¹, ← he,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp, one_mul, mul_assoc, mul_inv_cancel₀
    (star_ne_zero.mpr hp), mul_one]

-- 同时消去两个零次组合，便从共同的 Gram 矩阵得到原除代数中的合同。
-- 若两个一次组合也为零，将系数右乘 u 再做一次。二次组合不可能也消失。
private lemma descend (hn : h ≠ 0) (hn' : h' ≠ 0) (dn : ∀ i, d i ≠ 0)
    (hx : ∀ i j, T.P (x i * h * star (x j)) = if i = j then d i else 0)
    (hy : ∀ i j, T.P (y i * h' * star (y j)) = if i = j then d i else 0) :
    ∃ g : Aˣ, (g : A)*h'*star (g : A) = h := by
  obtain ⟨r, rx, ry, rn⟩ := relation x y
  have step (s : Fin 3 → A) (sx : C s x = 0) (sy : C s y = 0) :
      C (shift T.u s) x * h * star (C (shift T.u s) x) =
      C (shift T.u s) y * h' * star (C (shift T.u s) y) := by
    rw [← T.compress s x h sx, ← T.compress s y h' sy]
    simp only [hx, hy]
  have eq := step r rx ry
  by_cases px : C (shift T.u r) x = 0
  · have py : C (shift T.u r) y = 0 := by
      by_contra ne
      exact mul_ne_zero (mul_ne_zero ne hn') (star_ne_zero.mpr ne)
        (by rw [← eq, px]; simp)
    have nx : C (shift T.u (shift T.u r)) x ≠ 0 := by
      intro zero
      apply rn
      funext j
      have hv := T.contract r x (h*star (x j)) rx
      simp only [← mul_assoc (x _) h, hx, px, zero] at hv
      simpa [mul_ite, dn] using hv
    exact recover hn _ _ nx (step _ px py)
  · exact recover hn _ _ px eq

private lemma classify (hd : finrank k A = 9) (hn : h ≠ 0) (hn' : h' ≠ 0)
    (hdx : Diagonal T.E T.P h d) (hey : Diagonal T.E T.P h' e) :
    (∃ g : Aˣ, (g : A)*h'*star (g : A) = h) ↔ Matches T.E d e := by
  obtain ⟨dd, x, hx⟩ := hdx
  obtain ⟨ee, y, hy⟩ := hey
  constructor
  · rintro ⟨g,hg⟩
    exact T.forward hd (fun i => (ee i).2.2) hx hy g hg
  · rintro ⟨m, hm, me⟩
    apply T.descend (y := fun i => ∑ j, m i j*y j) hn hn' (fun i => (dd i).2.2) hx
    intro i j
    rw [T.changeGram hy _ _ (hm i) (hm j), me]

private lemma scale (hd : Diagonal T.E T.P h d) (r : Fin 3 → A)
    (hr : ∀ i, r i ∈ T.E ∧ r i ≠ 0) :
    Diagonal T.E T.P h (fun i => r i * d i * star (r i)) := by
  obtain ⟨dd, x, hx⟩ := hd
  refine ⟨fun i => ⟨T.E.mul_mem (T.E.mul_mem (hr i).1 (dd i).1)
    (T.stable _ (hr i).1), ?_, mul_ne_zero (mul_ne_zero (hr i).2 (dd i).2.2)
    (star_ne_zero.mpr (hr i).2)⟩, fun i => r i*x i, ?_⟩
  · simp [(dd i).2.1, mul_assoc]
  · intro i j
    have t := T.bil _ (hr i).1 _ (T.stable _ (hr j).1) (x i*h*star (x j))
    rw [hx] at t
    by_cases hij : i = j
    · subst j
      simpa [mul_assoc] using t
    · simpa [hij, mul_assoc] using t

-- 取 t 不被对合固定，则 E = L ⊕ tL。由此确定参数所用的固定域次数。
private lemma fixedField [Algebra k₀ A] [IsScalarTower k₀ k A]
    (hd : finrank k A = 9) (hk : finrank k₀ k = 2) (τ : k ≃ₐ[k₀] k) (ht : τ ≠ AlgEquiv.refl)
    (hs : ∀ r, star (algebraMap k A r) = algebraMap k A (τ r)) :
    ∃ L : Subalgebra k₀ A, finrank k₀ L = 3 ∧
      ∀ x, x ∈ L ↔ x ∈ T.E ∧ star x = x := by
  let L : Subalgebra k₀ A :=
    { carrier := {x | x ∈ T.E ∧ star x = x}
      add_mem' := fun hx hy => ⟨T.E.add_mem hx.1 hy.1, by rw [star_add, hx.2, hy.2]⟩
      mul_mem' := fun hx hy => ⟨T.E.mul_mem hx.1 hy.1, by
        rw [star_mul, hx.2, hy.2, T.comm _ hy.1 _ hx.1]⟩
      zero_mem' := ⟨T.E.zero_mem, star_zero _⟩
      one_mem' := ⟨T.E.one_mem, star_one _⟩
      algebraMap_mem' := fun r => by
        rw [IsScalarTower.algebraMap_apply k₀ k A]
        exact ⟨T.E.algebraMap_mem _, by rw [hs, τ.commutes]⟩ }
  obtain ⟨a, ha⟩ : ∃ a, τ a ≠ a := by
    by_contra! h
    exact ht (AlgEquiv.ext h)
  let t := algebraMap k A a
  have tm : t ∈ T.E := T.E.algebraMap_mem _
  have tn : t - star t ≠ 0 := by
    unfold t
    rw [hs]
    exact sub_ne_zero.mpr (fun e => ha ((algebraMap k A).injective e.symm))
  let f : L × L →ₗ[k₀] T.E :=
    { toFun := fun p => ⟨(p.1 : A) + t*(p.2 : A), T.E.add_mem p.1.property.1
        (T.E.mul_mem tm p.2.property.1)⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add]; abel
      map_smul' := by intros; apply Subtype.ext; simp [smul_add] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ eq
    have hxy : (x : A) + t*(y : A) = 0 := congrArg Subtype.val eq
    have st := congrArg star hxy
    rw [star_add, star_mul, x.property.2, y.property.2, star_zero,
      T.comm _ y.property.1 _ (T.stable t tm)] at st
    have yz : (y : A) = 0 := by
      apply mul_left_cancel₀ tn
      rw [sub_mul, mul_zero]
      exact sub_eq_zero.mpr (add_left_cancel (hxy.trans st.symm))
    exact Prod.ext (Subtype.ext (by simpa [yz] using hxy)) (Subtype.ext yz)
  have surj : Function.Surjective f := by
    intro z
    let s := t - star t
    let y := s⁻¹ * ((z : A) - star (z : A))
    have sm : s ∈ T.E := T.E.sub_mem tm (T.stable _ tm)
    have ym : y ∈ T.E := T.E.mul_mem (T.inv _ sm)
      (T.E.sub_mem z.property (T.stable _ z.property))
    have sy : s*y = (z : A) - star (z : A) := mul_inv_cancel_left₀ tn _
    have ys : star y = y := by
      apply mul_left_cancel₀ tn
      change s * star y = s * y
      have e := congrArg star sy
      rw [star_mul, show star s = -s by simp [s], mul_neg, star_sub, star_star,
        T.comm _ (T.stable _ ym) _ sm] at e
      rw [sy]
      exact neg_injective (by rw [e, neg_sub])
    have xs : star ((z : A) - t*y) = (z : A) - t*y := by
      rw [star_sub, star_mul, ys, T.comm _ ym _ (T.stable _ tm)]
      unfold s at sy
      rw [sub_mul] at sy
      have hz := sub_eq_iff_eq_add.mp sy.symm
      calc
        _ = (t*y - star t*y + star (z : A)) - t*y := by abel
        _ = _ := by rw [← hz]
    refine ⟨(⟨_, T.E.sub_mem z.property (T.E.mul_mem tm ym), xs⟩, ⟨y,ym,ys⟩), ?_⟩
    exact Subtype.ext (sub_add_cancel _ _)
  refine ⟨L, ?_, fun _ => Iff.rfl⟩
  have dim := (LinearEquiv.ofBijective f ⟨inj,surj⟩).finrank_eq
  have hl := Module.finrank_mul_finrank k₀ k A
  rw [hk, hd] at hl
  have : FiniteDimensional k₀ A := Module.finite_of_finrank_pos (by omega)
  rw [finrank_prod] at dim
  have h := Module.finrank_mul_finrank k₀ k T.E
  rw [hk, T.rank] at h
  omega

end Transfer
end CubicDescent

open CubicDescent

theorem OMA.solution : type_of% @OMA.S_mo_384989_c2.main := by
  intro k₀ k _ _ _ _ hk τ ht A _ _ _ _ _ _ hd hs
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap k₀ k).injective
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  have : FiniteDimensional k A := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu, hn⟩ := findElement hd τ ht hs
  obtain ⟨T⟩ := build hd τ hs u hu hn
  obtain ⟨L,hl,el⟩ := T.fixedField hd hk τ ht hs
  refine ⟨T.E,L,T.P,T.rank,T.comm,T.stable,T.inv,hl,el,T.nz,T.mem,T.symm,T.bil,?_,
    fun _ hh hne => T.diagonalize hd hh hne,
    fun _ _ => T.scale,
    fun _ _ _ _ hh hh' _ _ => T.classify hd hh hh'⟩
  intro h
  constructor
  · rintro ⟨g,hg⟩
    simpa [g.ne_zero, star_ne_zero.mpr g.ne_zero] using hg
  · rintro rfl
    exact ⟨1, by simp⟩
