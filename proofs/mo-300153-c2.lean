import OMAStatements.S_mo_300153_c2
import Mathlib

namespace P300153
open OMA.S_mo_300153_c2 Polynomial

section
variable {R M M' N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module R N] {s : R ≃+* R} {T : M →+ M} {T' : M' →+ M'}

/-- The trace `m + T m`. -/
def t (hT : ∀ m, T (T m) = m) (m : M) : Inv T :=
  ⟨m + T m, by change T (m + T m) = m + T m; rw [map_add, hT, add_comm]⟩

lemma dec (hT : ∀ m, T (T m) = m) (hs : ∀ (r : R) m, T (r • m) = s r • T m) (a : R) (m : M) :
    (a - s a) • m = (t hT (a • m) : M) - s a • (t hT m : M) := by
  simp only [t, hs]; module

lemma ext_inv (hT : ∀ m, T (T m) = m) (hs : ∀ (r : R) m, T (r • m) = s r • T m)
    (ha : ∃ a, IsUnit (a - s a)) {F G : M →ₗ[R] N} (h : ∀ x : Inv T, F x = G x) : F = G := by
  obtain ⟨a, ha⟩ := ha
  ext m
  apply ha.smul_left_cancel.1
  rw [← map_smul, ← map_smul, dec hT hs, map_sub, map_sub, map_smul, map_smul, h, h]

lemma exists_ext (hss : ∀ r, s (s r) = r) (hT : ∀ m, T (T m) = m)
    (hs : ∀ (r : R) m, T (r • m) = s r • T m)
    (ha : ∃ a, IsUnit (a - s a)) (f : Inv T ≃+ Inv T') (hf : InvLinear s f) :
    ∃ F : M →ₗ[R] M', ∀ x : Inv T, F x = f x := by
  obtain ⟨a, u, hu⟩ := ha
  have hsa : s (a + s a) = a + s a := by rw [map_add, hss, add_comm]
  have hsm : s (a * s a) = a * s a := by rw [map_mul, hss, mul_comm]
  have tadd : ∀ m m', t hT (m + m') = t hT m + t hT m' := by
    intro m m'; apply Subtype.ext; simp only [t, AddSubgroup.coe_add, map_add]; abel
  have tsm : ∀ c, s c = c → ∀ m, (f (t hT (c • m)) : M') = c • (f (t hT m) : M') := by
    intro c hc m
    apply hf c hc
    simp only [t, hs, hc, smul_add]
  let G : M → M' := fun m => (f (t hT (a • m)) : M') - s a • (f (t hT m) : M')
  have Gadd : ∀ m m', G (m + m') = G m + G m' := by
    intro m m'
    simp only [G, smul_add, tadd, map_add, AddSubgroup.coe_add]; abel
  have Gc : ∀ c, s c = c → ∀ m, G (c • m) = c • G m := by
    intro c hc m
    simp only [G]
    rw [smul_comm a c, tsm c hc, tsm c hc, smul_sub, smul_comm (s a) c]
  have Ga : ∀ m, G (a • m) = a • G m := by
    intro m
    have h1 : t hT (a • a • m) = t hT ((a + s a) • (a • m)) - t hT ((a * s a) • m) := by
      apply Subtype.ext
      simp only [t, hs, hsa, hsm, AddSubgroup.coe_sub, map_add, hss, map_mul]
      module
    simp only [G]
    rw [h1, map_sub, AddSubgroup.coe_sub, tsm _ hsa, tsm _ hsm]
    module
  have Gsm : ∀ (r : R) m, G (r • m) = r • G m := by
    intro r m
    have hq1 : (↑u⁻¹ : R) * (a - s a) = 1 := by rw [← hu]; simp
    have hui : s ↑u⁻¹ = -↑u⁻¹ := by
      have h2 := congrArg s hq1
      rw [map_mul, map_sub, hss, map_one] at h2
      linear_combination (-(s ↑u⁻¹)) * hq1 - (↑u⁻¹ : R) * h2
    set q := (r - s r) * ↑u⁻¹ with hq
    have sq : s q = q := by rw [hq, map_mul, map_sub, hss, hui]; ring
    have hr : r = (r - q * a) + q * a := by ring
    have sp : s (r - q * a) = r - q * a := by
      rw [map_sub, map_mul, sq, hq]
      linear_combination (r - s r) * hq1
    have key : G ((r - q * a + q * a) • m) = (r - q * a + q * a) • G m := by
      rw [add_smul, Gadd, Gc _ sp, mul_smul q a m, Gc _ sq, Ga, add_smul, mul_smul q a (G m)]
    rwa [← hr] at key
  refine ⟨{ toFun := fun m => (↑u⁻¹ : R) • G m
            map_add' := fun m m' => by simp only [Gadd, smul_add]
            map_smul' := fun r m => by simp only [Gsm, RingHom.id_apply]; rw [smul_comm] }, ?_⟩
  intro x
  have hx : T x = x := x.2
  have e1 : (f (t hT (a • (x : M))) : M') = (a + s a) • (f x : M') := by
    apply hf _ hsa
    simp only [t, hs, hx]; module
  have e2 : t hT (x : M) = x + x := by apply Subtype.ext; simp only [t, hx, AddSubgroup.coe_add]
  change (↑u⁻¹ : R) • G x = _
  have : G x = (↑u : R) • (f x : M') := by
    simp only [G]
    rw [e1, e2, map_add, AddSubgroup.coe_add, hu]; module
  rw [this, smul_smul]; simp

end

end P300153

open P300153 OMA.S_mo_300153_c2 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_300153_c2.main := by
  constructor
  · intro R M M' _ _ _ _ _ s T T' hss hT hT' hs hs' ha f hf
    obtain ⟨F, hF⟩ := exists_ext hss hT hs ha f hf
    have hg : InvLinear s f.symm := by
      intro c hc x y hxy
      obtain ⟨x, rfl⟩ := f.surjective x
      obtain ⟨y, rfl⟩ := f.surjective y
      have hmem : T (c • (x : M)) = c • (x : M) := by
        rw [hs, hc, show T (x : M) = x from x.2]
      have h1 := hf c hc x ⟨c • (x : M), hmem⟩ rfl
      have h2 : y = ⟨c • (x : M), hmem⟩ := f.injective (Subtype.ext (hxy.trans h1.symm))
      rw [f.symm_apply_apply, f.symm_apply_apply, h2]
    obtain ⟨G, hG⟩ := exists_ext hss hT' hs' ha f.symm hg
    have h1 : F ∘ₗ G = LinearMap.id := ext_inv hT' hs' ha fun x => by simp [hG, hF]
    have h2 : G ∘ₗ F = LinearMap.id := ext_inv hT hs ha fun x => by simp [hG, hF]
    refine ⟨LinearEquiv.ofLinear F G h1 h2, hF, ?_, ?_⟩
    · let F' : M →ₗ[R] M' :=
        { toFun := fun m => T' (F (T m))
          map_add' := fun m m' => by simp
          map_smul' := fun r m => by simp [hs, hs', hss] }
      have h3 : F' = F := ext_inv hT hs ha fun x => by
        change T' (F (T x)) = F x
        rw [show T (x : M) = x from x.2, hF]
        exact (f x).2
      intro m
      have h4 := congrArg (fun L : M →ₗ[R] M' => T' (L m)) h3
      change T' (T' (F (T m))) = T' (F m) at h4
      rw [hT'] at h4
      exact h4
    · intro K hK
      apply LinearEquiv.toLinearMap_injective
      exact ext_inv hT hs ha fun x => (hK x).trans (hF x).symm
  · intro T
    have sX : sgn X = -X := by simp [sgn, algEquivAevalNegX]
    have hT : ∀ p, T p = sgn p := fun p => rfl
    have ev : ∀ p : ℂ[X], (sgn p).eval 0 = p.eval 0 := by
      intro p
      have : sgn p = p.comp (-X) := by simp [sgn, algEquivAevalNegX, comp_eq_aeval]
      rw [this, eval_comp]; simp
    have mem : ∀ x : Inv T, X * (x : ℂ[X]) ∈ Inv (-T) := by
      intro x
      have hx : sgn (x : ℂ[X]) = x := x.2
      change -(sgn (X * (x : ℂ[X]))) = _
      rw [map_mul, sX, hx]; ring
    let f0 : Inv T →+ Inv (-T) :=
      { toFun := fun x => ⟨X * (x : ℂ[X]), mem x⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun x y => by apply Subtype.ext; simp [mul_add] }
    have bij : Function.Bijective f0 := by
      constructor
      · intro x y h
        have h' : X * (x : ℂ[X]) = X * (y : ℂ[X]) := congrArg (fun z : Inv (-T) => (z : ℂ[X])) h
        exact Subtype.ext (mul_left_cancel₀ X_ne_zero h')
      · rintro ⟨y, hy⟩
        have hy' : -sgn y = y := hy
        have h0 : y.eval 0 = 0 := by
          have := congrArg (eval 0) hy'
          rw [eval_neg, ev] at this
          linear_combination (-1 / 2 : ℂ) * this
        have hd : X ∣ y := X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
        obtain ⟨z, rfl⟩ := hd
        refine ⟨⟨z, ?_⟩, rfl⟩
        rw [map_mul, sX] at hy'
        exact mul_left_cancel₀ X_ne_zero (by rw [← hy']; simp [hT])
    refine ⟨AddEquiv.ofBijective f0 bij, ?_, ?_⟩
    · intro c _ x y hxy
      change X * (y : ℂ[X]) = c • (X * (x : ℂ[X]))
      rw [hxy]; simp only [smul_eq_mul]; ring
    · rintro ⟨F, hF⟩
      have h1 : F 1 = X := by
        have := hF ⟨1, by change sgn 1 = 1; simp⟩
        rw [this]; change X * (1 : ℂ[X]) = X; simp
      obtain ⟨g, hg⟩ := F.surjective 1
      have : g * X = 1 := by rw [← h1, ← smul_eq_mul, ← map_smul]; simpa using hg
      have h2 := congrArg (eval 0) this
      simp at h2
