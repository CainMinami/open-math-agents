import OMAStatements.S_mo_232090_c2
open OMA.S_mo_232090_c2
open Complex
namespace VolumeProof
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* V ≃ₗ[ℂ] V}

lemma act (a b g : G) : conj (a*b) g = conj a (conj b g) := by
  simp [conj, mul_assoc]

lemma fixed {a g : G} (ha : Commute a g) : conj a g = g := by
  unfold conj
  rw [ha.eq, mul_inv_cancel_right]

lemma restrictTo (h g k : G) (hk : conj h g = k) :
    ∃ T : moving ρ g ≃ₗ[ℂ] moving ρ k, ∀ x, (T x : V) = ρ h x := by
  suffices E : (moving ρ g).map (ρ h).toLinearMap = moving ρ k from
    ⟨(ρ h).ofSubmodules _ _ E, fun _ => rfl⟩
  unfold moving
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro a
  ext y
  obtain ⟨x, rfl⟩ := (ρ h).surjective y
  have eq : ρ k (ρ h x) = ρ h (ρ g x) := by
    have t : k * h = h * g := by rw [← hk, conj, inv_mul_cancel_right]
    simpa using congrArg (fun b => ρ b x) t
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, e⟩
    have : z = x := (ρ h).injective e
    subst z
    rw [Module.End.mem_eigenspace_iff] at hz ⊢
    change ρ g x = _ at hz
    change ρ k (ρ h x) = _
    rw [eq, hz, map_smul]
  · intro hy
    refine ⟨x, ?_, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    change ρ k (ρ h x) = _ at hy
    apply (ρ h).injective
    rw [map_smul, ← hy, eq]
    rfl

lemma ratio {n : ℕ} (B : Module.Basis (Fin n) ℂ V)
    (u v : V [⋀^Fin n]→ₗ[ℂ] ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ r : ℂˣ, ∀ x, u x = (r : ℂ) * v x := by
  have a := (AlternatingMap.map_basis_ne_zero_iff B u).mpr hu
  have b := (AlternatingMap.map_basis_ne_zero_iff B v).mpr hv
  refine ⟨Units.mk0 (u B / v B) (div_ne_zero a b), fun x => ?_⟩
  change u x = u B / v B * v x
  have f (w : V [⋀^Fin n]→ₗ[ℂ] ℂ) : w x = w B * B.det x :=
    congrArg (fun p : V [⋀^Fin n]→ₗ[ℂ] ℂ => p x) (w.eq_smul_basis_det B)
  rw [f u, f v, ← mul_assoc, div_mul_cancel₀ _ b]

variable [FiniteDimensional ℂ V] {ω : Volumes ρ} {L : G → G → ℂˣ}

lemma build (hw : Nonvanishing ρ ω) : ∃ L, Transport ρ ω L := by
  have step (h g : G) : ∃ r : ℂˣ,
      ∀ (T : moving ρ g ≃ₗ[ℂ] moving ρ (conj h g)), (∀ x, (T x : V) = ρ h x) →
      ∀ n e f x, ω g n e x = (r : ℂ) * ω (conj h g) n f (T ∘ x) := by
    obtain ⟨T,hT⟩ := restrictTo (ρ := ρ) h g _ rfl
    let B := Module.finBasis ℂ (moving ρ g)
    let v := ω (conj h g) _ T.finrank_eq.symm
    have vn : v.compLinearMap T.toLinearMap ≠ 0 := by
      apply (AlternatingMap.map_basis_ne_zero_iff B _).mp
      exact (AlternatingMap.map_basis_ne_zero_iff (B.map T) v).mpr (hw _ _ _)
    obtain ⟨r,hr⟩ := ratio B (ω g _ rfl) _ (hw _ _ _) vn
    refine ⟨r, ?_⟩
    intro S hS n e f x
    have : S = T := by
      apply LinearEquiv.ext
      intro y
      exact Subtype.ext ((hS y).trans (hT y).symm)
    subst S n
    exact hr x
  choose L hL using step
  refine ⟨L, ?_⟩
  intro h g k hk
  subst k
  exact hL h g

lemma coc (hw : Nonvanishing ρ ω) (ht : Transport ρ ω L) (a b g : G) :
    L (a*b) g = L b g * L a (conj b g) := by
  obtain ⟨T,hT⟩ := restrictTo (ρ := ρ) b g _ rfl
  obtain ⟨S,hS⟩ := restrictTo (ρ := ρ) a (conj b g) _ rfl
  let B := Module.finBasis ℂ (moving ρ g)
  have he : ∀ x, ((T.trans S) x : V) = ρ (a*b) x := by
    intro x
    rw [LinearEquiv.trans_apply, hS, hT, map_mul]
    rfl
  have f := (T.trans S).finrank_eq.symm
  have p := ht (a*b) g _ (act a b g) _ he _ rfl f B
  have q := ht b g _ rfl T hT _ rfl T.finrank_eq.symm B
  have r := ht a _ _ rfl S hS _ T.finrank_eq.symm f (T ∘ B)
  rw [r, ← mul_assoc] at q
  apply Units.ext
  exact mul_right_cancel₀ ((AlternatingMap.map_basis_ne_zero_iff (B.map (T.trans S))
    (ω _ _ f)).mpr (hw _ _ _)) (p.symm.trans q)


lemma period_inj {m n : ℤ} (h : (m : ℂ) * period = n * period) : m = n := by
  have hp : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  exact_mod_cast mul_right_cancel₀ hp h

lemma liftClass (hc : ∀ a b g, L (a*b) g = L b g * L a (conj b g)) :
    ∃ C, IntegralClass L C := by
  let z := fun a g => Complex.log (L a g : ℂ)
  have hz (a g : G) : exp (z a g) = L a g := exp_log (L a g).ne_zero
  have step (a b g : G) : ∃ m : ℤ,
      z b g + z a (conj b g) - z (a*b) g = m * period := by
    apply exp_eq_one_iff.mp
    rw [exp_sub, exp_add, hz, hz, hz, hc, Units.val_mul,
      div_self (mul_ne_zero (L b g).ne_zero (L a (conj b g)).ne_zero)]
  choose C hC using step
  refine ⟨C, ?_, z, hz, hC⟩
  intro a b c g
  apply period_inj
  push_cast
  rw [sub_mul, add_mul, sub_mul, ← hC, ← hC, ← hC, ← hC, act, mul_assoc]
  ring

lemma chern {C : G → G → G → ℤ} (hw : Nonvanishing ρ ω) (ht : Transport ρ ω L)
    (hc : IntegralClass L C) (g : G) : DetChern ρ g (fun a b => -C a b g) := by
  obtain ⟨_,z,hz,hd⟩ := hc
  refine ⟨fun h => -z h g, ?_, ?_⟩
  · intro h hh
    obtain ⟨T,hT⟩ := restrictTo (ρ := ρ) h g g (fixed hh)
    refine ⟨T,hT,?_⟩
    let B := Module.finBasis ℂ (moving ρ g)
    let w := ω g _ rfl
    have p : w B = (L h g : ℂ) * w (T ∘ B) := ht h g g (fixed hh) T hT _ rfl rfl B
    have q : w (T ∘ B) = w B * B.det (T.toLinearMap ∘ B) :=
      congrArg (fun u : moving ρ g [⋀^Fin (Module.finrank ℂ (moving ρ g))]→ₗ[ℂ] ℂ =>
        u (T ∘ B)) (w.eq_smul_basis_det B)
    rw [q, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at p
    rw [exp_neg, hz, LinearEquiv.coe_det]
    apply inv_eq_of_mul_eq_one_right
    apply mul_left_cancel₀ ((AlternatingMap.map_basis_ne_zero_iff B w).mpr (hw _ _ _))
    rw [mul_one, mul_left_comm]
    exact p.symm
  · intro a b _ hb
    have t := hd a b g
    rw [fixed hb] at t
    rw [Int.cast_neg, neg_mul, ← t]
    ring


lemma independent {C D : G → G → G → ℤ} {η : Volumes ρ} {M : G → G → ℂˣ}
    (hw : Nonvanishing ρ ω) (ht : Transport ρ ω L) (hc : IntegralClass L C)
    (hv : Nonvanishing ρ η) (hs : Transport ρ η M) (hd : IntegralClass M D) :
    SameClass C D := by
  have step (g : G) : ∃ r : ℂˣ, ∀ n e x, η g n e x = (r : ℂ) * ω g n e x := by
    obtain ⟨r,hr⟩ := ratio (Module.finBasis ℂ (moving ρ g)) (η g _ rfl)
      (ω g _ rfl) (hv _ _ _) (hw _ _ _)
    refine ⟨r, ?_⟩
    intro n e
    subst n
    exact hr
  choose r hr using step
  have changeForm (h g : G) :
      (M h g : ℂ) * r (conj h g) = (r g : ℂ) * L h g := by
    obtain ⟨T,hT⟩ := restrictTo (ρ := ρ) h g _ rfl
    let B := Module.finBasis ℂ (moving ρ g)
    have p := hs h g _ rfl T hT _ rfl T.finrank_eq.symm B
    rw [hr, hr, ht h g _ rfl T hT _ rfl T.finrank_eq.symm B,
      ← mul_assoc, ← mul_assoc] at p
    exact mul_right_cancel₀ ((AlternatingMap.map_basis_ne_zero_iff (B.map T)
      (ω _ _ T.finrank_eq.symm)).mpr (hw _ _ _)) p.symm
  obtain ⟨_,z,hz,dz⟩ := hc
  obtain ⟨_,w,hw',dw⟩ := hd
  let t := fun g => Complex.log (r g : ℂ)
  have et (g : G) : exp (t g) = r g := exp_log (r g).ne_zero
  have jump (h g : G) : ∃ n : ℤ,
      w h g + t (conj h g) - (t g + z h g) = n * period := by
    apply exp_eq_one_iff.mp
    rw [exp_sub, exp_add, exp_add, hw', hz, et, et, changeForm,
      div_self (mul_ne_zero (r g).ne_zero (L h g).ne_zero)]
  choose u hu using jump
  refine ⟨u, ?_⟩
  intro a b g
  apply period_inj
  push_cast
  rw [sub_mul, sub_mul, add_mul, ← dw, ← dz, ← hu, ← hu, ← hu, act]
  ring


lemma trivialize [Finite G] {C : G → G → G → ℤ} (hw : Nonvanishing ρ ω)
    (ht : Transport ρ ω L) (hc : IntegralClass L C) (ho : SameClass C 0) :
    ∃ η : Volumes ρ, Nonvanishing ρ η ∧ Transport ρ η 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨_,z,hz,dz⟩ := hc
  obtain ⟨u,hu⟩ := ho
  let q := fun h g => z h g + u h g * period
  have hq (h g : G) : exp (q h g) = L h g := by
    unfold q
    rw [exp_add, hz, period, exp_int_mul_two_pi_mul_I, mul_one]
  have dq (a b g : G) : q (a*b) g = q b g + q a (conj b g) := by
    have p := hu a b g
    change 0 - C a b g = _ at p
    have e : (0 : ℂ) - C a b g = (u b g : ℂ) + u a (conj b g) - u (a*b) g := by
      exact_mod_cast p
    unfold q
    linear_combination -dz a b g + period * e
  let t := fun g => (∑ a : G, q a g) / (Fintype.card G : ℂ)
  have avg (b g : G) : t g = q b g + t (conj b g) := by
    have s := Equiv.sum_comp (Equiv.mulRight b) (fun a => q a g)
    change (∑ a : G, q (a*b) g) = ∑ a : G, q a g at s
    simp_rw [dq] at s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
    have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold t
    rw [← s, add_div, mul_div_cancel_left₀ _ hn]
  refine ⟨fun g n e => exp (-t g) • ω g n e, ?_, ?_⟩
  · intro g n e
    exact smul_ne_zero (exp_ne_zero _) (hw g n e)
  · intro h g k hk T hT n e f x
    change exp (-t g) * ω g n e x = (1 : ℂ) * (exp (-t k) * ω k n f (T ∘ x))
    rw [ht h g k hk T hT n e f x, one_mul, ← mul_assoc, ← hq, ← exp_add,
      avg h g, hk, show -(q h g + t k) + q h g = -t k by ring]


end VolumeProof
open VolumeProof

theorem OMA.solution : type_of% @OMA.S_mo_232090_c2.main := by
  intro G V _ _ _ _ _ ρ ω hw
  obtain ⟨L,ht⟩ := build hw
  have hL := coc hw ht
  obtain ⟨C,hc⟩ := liftClass hL
  refine ⟨L,C,ht,hL,hc,chern hw ht hc,?_,trivialize hw ht hc,?_⟩
  · intro η M D hv hs hd
    exact independent hw ht hc hv hs hd
  · rintro ⟨η,hv,hs⟩
    apply independent hw ht hc hv hs
    refine ⟨by intros; simp, fun _ _ => 0, ?_, ?_⟩ <;> intros <;> simp

