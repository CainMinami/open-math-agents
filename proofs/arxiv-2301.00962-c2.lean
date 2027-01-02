import OMAStatements.S_arxiv_2301_00962_c2
import Mathlib

/-!
Proof of arxiv-2301.00962-c2. Source of the argument: Francis Bischoff, The derived moduli stack of
logarithmic flat connections, https://arxiv.org/abs/2301.00962, section 5 (the Manin triple `L`, its
extension by `ℂ[ε]` and the coisotropic reduction), whose lemmas are stated there without proof.
-/

namespace OMA962
open OMA.S_arxiv_2301_00962_c2

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- `f ^ c * X`. -/
noncomputable def sg (c : ℤ) : g →ₗ[ℂ] Loop g := (toFun (g := g)).symm.toLinearMap ∘ₗ Finsupp.lsingle c

lemma coef_sg (c d : ℤ) (X : g) : coef d (sg c X) = if c = d then X else 0 := by
  simp [coef, sg, Finsupp.single_apply]

lemma loop_ext {z z' : Loop g} (h : ∀ c, coef c z = coef c z') : z = z' := by
  apply (toFun (g := g)).injective
  ext c
  exact h c

lemma loop_sum (z : Loop g) : z = ∑ c ∈ (toFun z).support, sg c (coef c z) := by
  apply (toFun (g := g)).injective
  rw [map_sum]
  simp only [sg, coef, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Finsupp.lsingle_apply, Finsupp.lapply_apply]
  exact (Finsupp.sum_single (toFun z)).symm

lemma lie_sg (c d : ℤ) (X Y : g) : ⁅sg c X, sg d Y⁆ = sg (c + d) ⁅X, Y⁆ := by
  have h : ∀ (c : ℤ) (X : g), sg c X = ((AddMonoidAlgebra.single c 1 ⊗ₜ[ℂ] X : LieAlgebra.loopAlgebra ℂ ℤ g) : Loop g) := by
    intro c X
    exact LieAlgebra.LoopAlgebra.toFinsupp_symm_single ℂ ℤ g c X
  rw [h, h, h]
  have := LieAlgebra.ExtendScalars.bracket_tmul ℂ (AddMonoidAlgebra ℂ ℤ) g g (AddMonoidAlgebra.single c 1) (AddMonoidAlgebra.single d 1) X Y
  refine this.trans ?_
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

lemma coef_trunc (s : Set ℤ) (c : ℤ) (z : Loop g) [Decidable (c ∈ s)] :
    coef c (trunc s z) = if c ∈ s then coef c z else 0 := by
  classical
  simp [coef, trunc, Finsupp.restrictDom_apply, Finsupp.filter_apply]

/-- Elements supported in `s`. -/
noncomputable def sup (s : Set ℤ) : Submodule ℂ (Loop g) where
  carrier := {z | ∀ c ∉ s, coef c z = 0}
  add_mem' := by
    intro a b ha hb c hc
    rw [map_add, ha c hc, hb c hc, add_zero]
  zero_mem' := by intro c _; simp
  smul_mem' := by
    intro r a ha c hc
    rw [map_smul, ha c hc, smul_zero]

lemma mem_sup {s : Set ℤ} {z : Loop g} : z ∈ sup s ↔ ∀ c ∉ s, coef c z = 0 := Iff.rfl

lemma mem_wt {S : g} {p q : ℕ} {t : ℂ} {s : Set ℤ} {z : Loop g} :
    z ∈ wt S p q t s ↔ (∀ c ∈ s, coef c z ∈ eig S (t - c * p * q)) ∧ ∀ c ∉ s, coef c z = 0 := by
  classical
  simp only [wt, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h
    refine ⟨fun c hc => by simpa [hc] using h c, fun c hc => by simpa [hc] using h c⟩
  · rintro ⟨h1, h2⟩ c
    by_cases hc : c ∈ s
    · simpa [hc] using h1 c hc
    · simpa [hc] using h2 c hc

lemma wt_le_sup {S : g} {p q : ℕ} {t : ℂ} {s : Set ℤ} {z : Loop g} (h : z ∈ wt S p q t s) :
    z ∈ sup s := (mem_wt.1 h).2

lemma wt_mono {S : g} {p q : ℕ} {t : ℂ} {s s' : Set ℤ} (hs : s ⊆ s') {z : Loop g}
    (h : z ∈ wt S p q t s) : z ∈ wt S p q t s' := by
  rw [mem_wt] at h ⊢
  refine ⟨fun c _ => ?_, fun c hc => h.2 c (fun h' => hc (hs h'))⟩
  by_cases hc : c ∈ s
  · exact h.1 c hc
  · rw [h.2 c hc]; exact Submodule.zero_mem _

lemma sg_mem_wt {S : g} {p q : ℕ} {t : ℂ} {s : Set ℤ} {c : ℤ} {X : g} (hc : c ∈ s)
    (hX : X ∈ eig S (t - c * p * q)) : sg c X ∈ wt S p q t s := by
  rw [mem_wt]
  refine ⟨fun d _ => ?_, fun d hd => ?_⟩
  · rw [coef_sg]
    split_ifs with h
    · exact h ▸ hX
    · exact Submodule.zero_mem _
  · rw [coef_sg, if_neg]
    rintro rfl; exact hd hc

lemma trunc_mem_wt {S : g} {p q : ℕ} {t : ℂ} {s s' s'' : Set ℤ} (hs : s ∩ s' ⊆ s'') {z : Loop g}
    (h : z ∈ wt S p q t s) : trunc s' z ∈ wt S p q t s'' := by
  classical
  rw [mem_wt] at h ⊢
  refine ⟨fun c _ => ?_, fun c hc => ?_⟩
  · rw [coef_trunc]
    split_ifs
    · by_cases hc : c ∈ s
      · exact h.1 c hc
      · rw [h.2 c hc]; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · rw [coef_trunc]
    split_ifs with h'
    · exact h.2 c (fun h'' => hc (hs ⟨h'', h'⟩))
    · rfl

lemma trunc_eq_zero {s s' : Set ℤ} (hs : Disjoint s s') {z : Loop g} (h : z ∈ sup s) :
    trunc s' z = 0 := by
  classical
  apply loop_ext
  intro c
  rw [coef_trunc, map_zero]
  split_ifs with h'
  · exact h c (fun h'' => Set.disjoint_left.1 hs h'' h')
  · rfl

lemma trunc_eq_self {s : Set ℤ} {z : Loop g} (h : z ∈ sup s) : trunc s z = z := by
  classical
  apply loop_ext
  intro c
  rw [coef_trunc]
  split_ifs with h'
  · rfl
  · exact (h c h').symm

lemma sub_trunc_mem {s s' s'' : Set ℤ} (hs : ∀ c ∈ s, c ∉ s' → c ∈ s'') {z : Loop g} (h : z ∈ sup s) :
    z - trunc s' z ∈ sup s'' := by
  classical
  intro c hc
  rw [map_sub, coef_trunc]
  split_ifs with h'
  · simp
  · rw [sub_zero]
    exact h c (fun h'' => hc (hs c h'' h'))

lemma lie_mem_eig {S X Y : g} {a b : ℂ} (hX : X ∈ eig S a) (hY : Y ∈ eig S b) :
    ⁅X, Y⁆ ∈ eig S (a + b) := by
  simp only [eig, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at *
  rw [leibniz_lie, hX, hY, smul_lie, lie_smul, add_smul]

lemma lie_double (z z' : Loop g) : ⁅z, z'⁆ = ∑ c ∈ (toFun z).support, ∑ d ∈ (toFun z').support,
    sg (c + d) ⁅coef c z, coef d z'⁆ := by
  conv_lhs => rw [loop_sum z, loop_sum z']
  rw [sum_lie]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lie_sum]
  exact Finset.sum_congr rfl fun d _ => lie_sg _ _ _ _

lemma lie_mem_wt {S : g} {p q : ℕ} {t t' : ℂ} {s s' s'' : Set ℤ}
    (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'') {z z' : Loop g}
    (h : z ∈ wt S p q t s) (h' : z' ∈ wt S p q t' s') : ⁅z, z'⁆ ∈ wt S p q (t + t') s'' := by
  rw [lie_double]
  rw [mem_wt] at h h'
  refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun d _ => ?_
  by_cases hc : c ∈ s
  · by_cases hd : d ∈ s'
    · apply sg_mem_wt (hs c hc d hd)
      have := lie_mem_eig (h.1 c hc) (h'.1 d hd)
      have e : t + t' - ((c + d : ℤ) : ℂ) * p * q = (t - c * p * q) + (t' - d * p * q) := by
        push_cast; ring
      rw [e]; exact this
    · rw [h'.2 d hd, lie_zero, map_zero]; exact Submodule.zero_mem _
  · rw [h.2 c hc, zero_lie, map_zero]; exact Submodule.zero_mem _

lemma lie_mem_sup {s s' s'' : Set ℤ}
    (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'') {z z' : Loop g}
    (h : z ∈ sup s) (h' : z' ∈ sup s') : ⁅z, z'⁆ ∈ sup s'' := by
  rw [lie_double]
  rw [mem_sup] at h h'
  refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun d _ => ?_
  by_cases hc : c ∈ s
  · by_cases hd : d ∈ s'
    · intro e he
      rw [coef_sg, if_neg]
      rintro rfl; exact he (hs c hc d hd)
    · rw [h' d hd, lie_zero, map_zero]; exact Submodule.zero_mem _
  · rw [h c hc, zero_lie, map_zero]; exact Submodule.zero_mem _

/-! pairing -/

variable (k : LinearMap.BilinForm ℂ g)

lemma kap_sg_left (c : ℤ) (X : g) (z : Loop g) : kap k (sg c X) z = k X (coef (-c) z) := by
  simp [kap, sg]

lemma kap_sg_sg (c d : ℤ) (X Y : g) : kap k (sg c X) (sg d Y) = if c + d = 0 then k X Y else 0 := by
  rw [kap_sg_left, coef_sg]
  by_cases h : c + d = 0
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, map_zero]

lemma kap_sg_right (d : ℤ) (Y : g) (z : Loop g) : kap k z (sg d Y) = k (coef (-d) z) Y := by
  conv_lhs => rw [loop_sum z]
  simp only [map_sum, LinearMap.sum_apply, kap_sg_sg]
  by_cases h : -d ∈ (toFun z).support
  · rw [Finset.sum_eq_single_of_mem (-d) h]
    · simp
    · intro b _ hb
      rw [if_neg (by omega)]
  · have h0 : coef (-d) z = 0 := by simpa [coef] using h
    rw [h0, map_zero, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hbd
    apply h
    have : b = -d := by omega
    exact this ▸ hb

lemma kap_symm (hk : k.IsSymm) (z z' : Loop g) : kap k z z' = kap k z' z := by
  rw [loop_sum z]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [kap_sg_left, kap_sg_right]
  exact hk.eq _ _

lemma kap_inv (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆) (x y z : Loop g) :
    kap k ⁅x, y⁆ z = kap k x ⁅y, z⁆ := by
  have e : ∀ u v : Loop g, ⁅u, v⁆ = LieModule.toEnd ℂ (Loop g) (Loop g) u v := fun _ _ => rfl
  rw [loop_sum x, loop_sum y, loop_sum z]
  simp only [e, map_sum, LinearMap.sum_apply]
  simp only [← e, lie_sg, kap_sg_sg, hk, add_assoc]

lemma kap_eq_zero {s s' : Set ℤ} (hs : ∀ c ∈ s, -c ∉ s') {z z' : Loop g}
    (h : z ∈ sup s) (h' : z' ∈ sup s') : kap k z z' = 0 := by
  rw [loop_sum z]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [kap_sg_left]
  by_cases hc : c ∈ s
  · rw [h' _ (hs c hc), map_zero]
  · rw [h c hc, map_zero, LinearMap.zero_apply]

lemma eig_nondeg [Module.Finite ℂ g] (hnd : k.Nondegenerate)
    (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆) {S : g}
    (hS : (LieAlgebra.ad ℂ g S).IsSemisimple) {a : ℂ} {X : g} (hX : X ∈ eig S a)
    (h : ∀ Y ∈ eig S (-a), k X Y = 0) : X = 0 := by
  apply hnd.1
  intro Y
  have hY : Y ∈ ⨆ b : ℂ, Module.End.eigenspace (LieAlgebra.ad ℂ g S) b := by
    have h1 := Module.End.iSup_maxGenEigenspace_eq_top (LieAlgebra.ad ℂ g S)
    have h2 := hS.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace
    simp only [h2] at h1
    rw [h1]; trivial
  refine Submodule.iSup_induction _ (motive := fun Y => k X Y = 0) hY ?_ (map_zero _) ?_
  · intro b Y hY
    by_cases hb : b = -a
    · exact h Y (hb ▸ hY)
    · have h1 : k ⁅S, X⁆ Y = - k X ⁅S, Y⁆ := by
        rw [← lie_skew, map_neg, LinearMap.neg_apply, hk]
      simp only [eig, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hX hY
      rw [hX, hY, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
      have h2 : (a + b) * k X Y = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (by linear_combination h3) hb
      · exact h3
  · intro Y Z hY hZ
    rw [map_add, hY, hZ, add_zero]

/-- non-degeneracy on weight pieces -/
lemma wt_nondeg [Module.Finite ℂ g] (hnd : k.Nondegenerate)
    (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆) {S : g}
    (hS : (LieAlgebra.ad ℂ g S).IsSemisimple) {p q : ℕ} {t t' : ℂ} (ht : t' = -t) {s s' s0 : Set ℤ}
    (hs : ∀ c ∈ s, c ∉ s0 → -c ∈ s')
    {z : Loop g} (hz : z ∈ wt S p q t s)
    (h : ∀ z' ∈ wt S p q t' s', kap k z z' = 0) : z ∈ wt S p q t s0 := by
  rw [mem_wt] at hz
  have key : ∀ c ∉ s0, coef c z = 0 := by
    intro c hc0
    by_cases hc : c ∈ s
    · apply eig_nondeg k hnd hk hS (hz.1 c hc)
      intro Y hY
      have := h (sg (-c) Y) (sg_mem_wt (hs c hc hc0) (by
        convert hY using 2; rw [ht]; push_cast; ring))
      rwa [kap_sg_right, neg_neg] at this
    · exact hz.2 c hc
  rw [mem_wt]
  refine ⟨fun c _ => ?_, key⟩
  by_cases hc : c ∈ s
  · exact hz.1 c hc
  · rw [hz.2 c hc]; exact Submodule.zero_mem _

end OMA962
namespace OMA962
open OMA.S_arxiv_2301_00962_c2

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}

/-- The action of `Loop g` on `CLoop g p q`. -/
noncomputable def act : Loop g →ₗ[ℂ] CLoop g p q →ₗ[ℂ] CLoop g p q :=
  LinearMap.mk₂ ℂ (fun b v m => ⁅b, v m⁆)
    (fun a b v => by ext1 m; simp) (fun r b v => by ext1 m; simp)
    (fun b v w => by ext1 m; simp) (fun r b v => by ext1 m; simp)

@[simp] lemma act_apply (b : Loop g) (v : CLoop g p q) (m : Mon p q) : act b v m = ⁅b, v m⁆ := rfl

/-- truncation on `CLoop` -/
noncomputable def trC (s : Set ℤ) : CLoop g p q →ₗ[ℂ] CLoop g p q := (trunc s).compLeft (Mon p q)

@[simp] lemma trC_apply (s : Set ℤ) (v : CLoop g p q) (m : Mon p q) : trC s v m = trunc s (v m) := rfl

/-- `om` as a bilinear map -/
noncomputable def omL : CLoop g p q →ₗ[ℂ] CLoop g p q →ₗ[ℂ] Loop g :=
  LinearMap.mk₂ ℂ om
    (fun a b v => by simp [om, Finset.sum_add_distrib])
    (fun r b v => by simp [om, Finset.smul_sum, smul_comm r])
    (fun b v w => by simp [om, Finset.sum_add_distrib])
    (fun r b v => by simp [om, Finset.smul_sum, smul_comm r])

lemma omL_apply (u v : CLoop g p q) : omL u v = om u v := rfl

/-- `Om` as a bilinear map -/
noncomputable def OmL (k : LinearMap.BilinForm ℂ g) : CLoop g p q →ₗ[ℂ] CLoop g p q →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (Om k)
    (fun a b v => by simp [Om, Finset.sum_add_distrib, mul_add])
    (fun r b v => by simp [Om, Finset.mul_sum, mul_left_comm r])
    (fun b v w => by simp [Om, Finset.sum_add_distrib, mul_add])
    (fun r b v => by simp [Om, Finset.mul_sum, mul_left_comm r])

lemma OmL_apply (k : LinearMap.BilinForm ℂ g) (u v : CLoop g p q) : OmL k u v = Om k u v := rfl

lemma dual_dual (m : Mon p q) : dual (dual m) = m := by
  simp [dual]

lemma cast_rev {n : ℕ} (a : Fin (n - 1)) : ((a.rev : ℕ) : ℂ) = n - 2 - (a : ℕ) := by
  have h := a.isLt
  have h1 : (a.rev : ℕ) + 2 + (a : ℕ) = n := by rw [Fin.val_rev]; omega
  have h2 : ((a.rev : ℕ) : ℂ) + 2 + (a : ℕ) = n := by exact_mod_cast h1
  linear_combination h2

lemma interCoef_dual (m : Mon p q) : interCoef (dual m) = - interCoef m := by
  simp only [interCoef, dual, w0, cast_rev]
  rw [← div_neg]
  congr 1
  ring

lemma interCoef_ne (hcop : p.Coprime q) (m : Mon p q) : interCoef m ≠ 0 := by
  unfold interCoef w0
  apply one_div_ne_zero
  intro h
  have ha := m.1.isLt
  have hb := m.2.isLt
  have h1 : (((m.1 : ℕ) + 1) * q + ((m.2 : ℕ) + 1) * p : ℂ) = p * q := by linear_combination h
  have h2 : ((m.1 : ℕ) + 1) * q + ((m.2 : ℕ) + 1) * p = p * q := by exact_mod_cast h1
  have h3 : p ∣ ((m.1 : ℕ) + 1) * q := by
    have : p ∣ ((m.1 : ℕ) + 1) * q + ((m.2 : ℕ) + 1) * p := h2 ▸ Dvd.intro _ rfl
    exact (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 this
  have h4 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h3)
  omega

/-- the dual map as an equivalence -/
def dualEquiv (p q : ℕ) : Mon p q ≃ Mon p q := ⟨dual, dual, dual_dual, dual_dual⟩

lemma om_symm (u v : CLoop g p q) : omL u v = omL v u := by
  rw [omL_apply, omL_apply, om, om, ← Equiv.sum_comp (dualEquiv p q)]
  refine Finset.sum_congr rfl fun m _ => ?_
  show interCoef (dual m) • ⁅u (dual m), v (dual (dual m))⁆ = _
  rw [interCoef_dual, dual_dual, neg_smul, ← smul_neg, lie_skew]

lemma Om_skew (k : LinearMap.BilinForm ℂ g) (hk : k.IsSymm) (u v : CLoop g p q) :
    OmL k u v = - OmL k v u := by
  rw [OmL_apply, OmL_apply, Om, Om, ← Equiv.sum_comp (dualEquiv p q), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  show interCoef (dual m) * kap k (u (dual m)) (v (dual (dual m))) = _
  rw [interCoef_dual, dual_dual, kap_symm k hk]
  ring

lemma lie_om (b : Loop g) (u v : CLoop g p q) :
    ⁅b, omL u v⁆ = omL (act b u) v + omL u (act b v) := by
  simp only [omL_apply, om, act_apply, lie_sum, lie_smul, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [leibniz_lie]

lemma act_lie (a b : Loop g) (v : CLoop g p q) : act ⁅a, b⁆ v = act a (act b v) - act b (act a v) := by
  ext1 m
  simp [lie_lie]

lemma Om_act_left (k : LinearMap.BilinForm ℂ g) (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    (b : Loop g) (u v : CLoop g p q) : OmL k (act b u) v = kap k b (omL u v) := by
  simp only [OmL_apply, omL_apply, Om, om, act_apply, map_sum, map_smul, smul_eq_mul, kap_inv k hk]

lemma Om_act_right (k : LinearMap.BilinForm ℂ g) (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    (b : Loop g) (u v : CLoop g p q) : OmL k u (act b v) = - kap k (omL u v) b := by
  simp only [OmL_apply, omL_apply, Om, om, act_apply, map_sum, map_smul, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.smul_apply, kap_inv k hk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← lie_skew, map_neg]; ring

/-! supports -/

/-- componentwise support -/
def supC (s : Set ℤ) (v : CLoop g p q) : Prop := ∀ m, v m ∈ sup s

lemma mem_wtC {S : g} {s : Set ℤ} {v : CLoop g p q} :
    v ∈ wtC S p q s ↔ ∀ m : Mon p q, v m ∈ wt S p q (w0 p q - (m.1 : ℕ) * q - (m.2 : ℕ) * p) s := by
  simp [wtC, Submodule.mem_pi]

lemma wtC_sup {S : g} {s : Set ℤ} {v : CLoop g p q} (h : v ∈ wtC S p q s) : supC s v :=
  fun m => wt_le_sup (mem_wtC.1 h m)

lemma om_mem_wt {S : g} {s s' s'' : Set ℤ} (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'')
    {u v : CLoop g p q} (hu : u ∈ wtC S p q s) (hv : v ∈ wtC S p q s') :
    omL u v ∈ wt S p q 0 s'' := by
  rw [mem_wtC] at hu hv
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
  have := lie_mem_wt hs (hu m) (hv (dual m))
  convert this using 2
  simp only [dual, w0, cast_rev]
  ring

lemma om_mem_sup {s s' s'' : Set ℤ} (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'')
    {u v : CLoop g p q} (hu : supC s u) (hv : supC s' v) : omL u v ∈ sup s'' :=
  Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (lie_mem_sup hs (hu m) (hv (dual m)))

lemma act_mem_wtC {S : g} {s s' s'' : Set ℤ} (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'')
    {b : Loop g} {v : CLoop g p q} (hb : b ∈ wt S p q 0 s) (hv : v ∈ wtC S p q s') :
    act b v ∈ wtC S p q s'' := by
  rw [mem_wtC] at hv ⊢
  intro m
  have := lie_mem_wt hs hb (hv m)
  rwa [zero_add] at this

lemma lie_mem_wt0 {S : g} {s s' s'' : Set ℤ} (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'')
    {b c : Loop g} (hb : b ∈ wt S p q 0 s) (hc : c ∈ wt S p q 0 s') :
    ⁅b, c⁆ ∈ wt S p q 0 s'' := by
  have := lie_mem_wt hs hb hc
  rwa [zero_add] at this

lemma trC_mem_wtC {S : g} {s s' s'' : Set ℤ} (hs : s ∩ s' ⊆ s'') {v : CLoop g p q}
    (h : v ∈ wtC S p q s) : trC s' v ∈ wtC S p q s'' := by
  rw [mem_wtC] at h ⊢
  exact fun m => trunc_mem_wt hs (h m)

lemma wtC_mono {S : g} {s s' : Set ℤ} (hs : s ⊆ s') {v : CLoop g p q}
    (h : v ∈ wtC S p q s) : v ∈ wtC S p q s' := by
  rw [mem_wtC] at h ⊢
  exact fun m => wt_mono hs (h m)

/-! truncation identities; `tm = trunc (Iic 0)`, `t0 = trunc {0}` -/

lemma trunc_lie_Iic {b : Loop g} (hb : b ∈ sup (Set.Ici 0)) (z : Loop g) :
    trunc (Set.Iic 0) ⁅b, trunc (Set.Iic 0) z⁆ = trunc (Set.Iic 0) ⁅b, z⁆ := by
  have h1 : z - trunc (Set.Iic 0) z ∈ sup (Set.Ioi 0) :=
    sub_trunc_mem (s := Set.univ) (by intro c _ h; simpa using h) (fun c hc => absurd trivial hc)
  have h2 := lie_mem_sup (s'' := Set.Ioi 0) (by
    intro c hc d hd; simp only [Set.mem_Ici, Set.mem_Ioi] at *; omega) hb h1
  have h3 := trunc_eq_zero (s' := Set.Iic 0) (by
    rw [Set.disjoint_left]; intro c; simp) h2
  rw [lie_sub, map_sub, sub_eq_zero] at h3
  exact h3.symm

lemma trunc_lie_zero {b : Loop g} (hb : b ∈ sup (Set.Ici 0)) {z : Loop g} (hz : z ∈ sup (Set.Ici 0)) :
    trunc {0} ⁅b, trunc {0} z⁆ = trunc {0} ⁅b, z⁆ := by
  have h1 : z - trunc {0} z ∈ sup (Set.Ioi 0) :=
    sub_trunc_mem (by
      intro c hc h; simp only [Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff] at *; omega) hz
  have h2 := lie_mem_sup (s'' := Set.Ioi 0) (by
    intro c hc d hd; simp only [Set.mem_Ici, Set.mem_Ioi] at *; omega) hb h1
  have h3 := trunc_eq_zero (s' := {0}) (by
    rw [Set.disjoint_left]; intro c; simp; omega) h2
  rw [lie_sub, map_sub, sub_eq_zero] at h3
  exact h3.symm

lemma trC_act {b : Loop g} (hb : b ∈ sup (Set.Ici 0)) {v : CLoop g p q} (hv : supC (Set.Ici 0) v) :
    trC {0} (act b (trC {0} v)) = trC {0} (act b v) := by
  ext1 m
  simp only [trC_apply, act_apply]
  exact trunc_lie_zero hb (hv m)

lemma trunc_om_trC_right {u v : CLoop g p q} (hu : supC (Set.Ici 0) u) (hv : supC (Set.Ici 0) v) :
    trunc (Set.Iic 0) (omL u (trC {0} v)) = trunc (Set.Iic 0) (omL u v) := by
  have h1 : supC (Set.Ioi 0) (v - trC {0} v) := fun m =>
    sub_trunc_mem (by
      intro c hc h; simp only [Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff] at *; omega) (hv m)
  have h2 := om_mem_sup (s'' := Set.Ioi 0) (by
    intro c hc d hd; simp only [Set.mem_Ici, Set.mem_Ioi] at *; omega) hu h1
  have h3 := trunc_eq_zero (s' := Set.Iic 0) (by
    rw [Set.disjoint_left]; intro c; simp) h2
  rw [map_sub, map_sub, sub_eq_zero] at h3
  exact h3.symm

lemma trunc_om_trC_left {u v : CLoop g p q} (hu : supC (Set.Ici 0) u) (hv : supC (Set.Ici 0) v) :
    trunc (Set.Iic 0) (omL (trC {0} u) v) = trunc (Set.Iic 0) (omL u v) := by
  rw [om_symm, trunc_om_trC_right hv hu, om_symm]

lemma supC_mono {s s' : Set ℤ} (hs : s ⊆ s') {v : CLoop g p q} (h : supC s v) : supC s' v :=
  fun m c hc => h m c (fun h' => hc (hs h'))

lemma supC_act {s s' s'' : Set ℤ} (hs : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'') {b : Loop g}
    {v : CLoop g p q} (hb : b ∈ sup s) (hv : supC s' v) : supC s'' (act b v) :=
  fun m => lie_mem_sup hs hb (hv m)

lemma kap_trunc_left (k : LinearMap.BilinForm ℂ g) {s s' : Set ℤ} (hs : ∀ c, c ∉ s → -c ∉ s')
    (z : Loop g) {b : Loop g} (hb : b ∈ sup s') : kap k (trunc s z) b = kap k z b := by
  have h1 : z - trunc s z ∈ sup sᶜ :=
    sub_trunc_mem (s := Set.univ) (by intro c _ h; simpa using h) (fun c hc => absurd trivial hc)
  have h2 := kap_eq_zero k (fun c hc => hs c hc) h1 hb
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
  exact h2.symm

lemma kap_trunc_right (k : LinearMap.BilinForm ℂ g) {s s' : Set ℤ} (hs : ∀ c ∈ s', -c ∈ s)
    (z : Loop g) {b : Loop g} (hb : b ∈ sup s') : kap k b (trunc s z) = kap k b z := by
  have h1 : z - trunc s z ∈ sup sᶜ :=
    sub_trunc_mem (s := Set.univ) (by intro c _ h; simpa using h) (fun c hc => absurd trivial hc)
  have h2 := kap_eq_zero k (fun c hc => by simpa using hs c hc) hb h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

lemma Om_trC_left (k : LinearMap.BilinForm ℂ g) (u : CLoop g p q) {v : CLoop g p q}
    (hv : supC {0} v) : OmL k (trC {0} u) v = OmL k u v := by
  simp only [OmL_apply, Om]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [trC_apply, kap_trunc_left k (by intro c hc; simpa using hc) _ (hv (dual m))]

lemma Om_trC_right (k : LinearMap.BilinForm ℂ g) {u : CLoop g p q} (v : CLoop g p q)
    (hu : supC {0} u) : OmL k u (trC {0} v) = OmL k u v := by
  simp only [OmL_apply, Om]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [trC_apply, kap_trunc_right k (by intro c hc; simpa using hc) _ (hu m)]

/-! the bracket of `L` -/

lemma brL_eq (x y : Amb g p q) : brL x y = (⁅x.1, y.1⁆, act x.1 y.2.1 - act y.1 x.2.1,
    trC {0} (act x.1 y.2.2.1 - act y.1 x.2.2.1),
    trunc (Set.Iic 0) (⁅x.1, y.2.2.2⁆ - ⁅y.1, x.2.2.2⁆ + omL x.2.1 y.2.1 - omL x.2.2.1 y.2.2.1)) := rfl

/-- `brL` as a bilinear map -/
noncomputable def brLl : Amb g p q →ₗ[ℂ] Amb g p q →ₗ[ℂ] Amb g p q :=
  LinearMap.mk₂ ℂ brL
    (fun a b v => by
      simp only [brL_eq, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, add_lie, lie_add,
        map_sub, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨trivial, ?_, ?_, ?_⟩ <;> abel)
    (fun r b v => by
      simp only [brL_eq, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_lie,
        lie_smul, map_sub, map_add, Prod.smul_mk, smul_sub, smul_add])
    (fun b v w => by
      simp only [brL_eq, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, add_lie, lie_add,
        map_sub, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨trivial, ?_, ?_, ?_⟩ <;> abel)
    (fun r b v => by
      simp only [brL_eq, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_lie,
        lie_smul, map_sub, map_add, Prod.smul_mk, smul_sub, smul_add])

lemma brLl_apply (x y : Amb g p q) : brLl x y = brL x y := rfl

section pure
variable (b b' u u' : Loop g) (v v' h h' : CLoop g p q)

lemma br00 : brLl (b, 0, 0, 0) (b', (0 : CLoop g p q), (0 : CLoop g p q), 0) = (⁅b, b'⁆, 0, 0, 0) := by
  simp [brLl_apply, brL_eq]
lemma br01 : brLl (b, 0, 0, 0) (0, v, h, 0) = (0, act b v, trC {0} (act b h), 0) := by
  simp [brLl_apply, brL_eq]
lemma br10 : brLl (0, v, h, 0) (b, 0, 0, 0) = (0, -act b v, -trC {0} (act b h), 0) := by
  simp [brLl_apply, brL_eq]
lemma br02 : brLl (b, (0 : CLoop g p q), (0 : CLoop g p q), 0) (0, 0, 0, u) =
    (0, 0, 0, trunc (Set.Iic 0) ⁅b, u⁆) := by
  simp [brLl_apply, brL_eq]
lemma br20 : brLl (0, (0 : CLoop g p q), (0 : CLoop g p q), u) (b, 0, 0, 0) =
    (0, 0, 0, -trunc (Set.Iic 0) ⁅b, u⁆) := by
  simp [brLl_apply, brL_eq, -lie_skew]
lemma br11 : brLl (0, v, h, 0) (0, v', h', 0) =
    (0, 0, 0, trunc (Set.Iic 0) (omL v v') - trunc (Set.Iic 0) (omL h h')) := by
  simp [brLl_apply, brL_eq]
lemma br12 : brLl (0, v, h, 0) (0, 0, 0, u) = 0 := by
  simp [brLl_apply, brL_eq]
lemma br21 : brLl (0, 0, 0, u) (0, v, h, 0) = 0 := by
  simp [brLl_apply, brL_eq]
lemma br22 : brLl (0, (0 : CLoop g p q), (0 : CLoop g p q), u) (0, 0, 0, u') = 0 := by
  simp [brLl_apply, brL_eq]
end pure

/-- the relevant support conditions of `L` -/
structure InL (x : Amb g p q) : Prop where
  b : x.1 ∈ sup (Set.Ici 0)
  h : supC {0} x.2.2.1
  u : x.2.2.2 ∈ sup (Set.Iic 0)

lemma deg_cases {i : ℤ} {x : Amb g p q} (hx : x ∈ degL g p q i) :
    (i = 0 ∧ ∃ b, x = (b, 0, 0, 0)) ∨ (i = 1 ∧ ∃ v h, x = (0, v, h, 0)) ∨
      (i = 2 ∧ ∃ u, x = (0, 0, 0, u)) ∨ x = 0 := by
  obtain ⟨b, v, h, u⟩ := x
  simp only [degL, Submodule.mem_prod] at hx
  by_cases h0 : i = 0
  · subst h0
    left
    simpa using hx
  by_cases h1 : i = 1
  · subst h1
    right; left
    simpa using hx
  by_cases h2 : i = 2
  · subst h2
    right; right; left
    simpa [and_assoc] using hx
  · right; right; right
    simpa [h0, h1, h2] using hx

lemma skewL {i j : ℤ} {x y : Amb g p q} (hx : x ∈ degL g p q i) (hy : y ∈ degL g p q j) :
    brLl x y = -((-1 : ℂ) ^ (i * j) • brLl y x) := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, b', rfl⟩ | ⟨rfl, v', h', rfl⟩ | ⟨rfl, u', rfl⟩ | rfl <;>
  simp [br00, br01, br10, br02, br20, br11, br12, br21, br22]
  rw [om_symm v, om_symm h]

set_option maxHeartbeats 4000000 in
lemma jacobiL {i j l : ℤ} {x y z : Amb g p q} (hx : x ∈ degL g p q i) (hy : y ∈ degL g p q j)
    (hz : z ∈ degL g p q l) (hx' : InL x) (hy' : InL y) (hz' : InL z) :
    brLl x (brLl y z) = brLl (brLl x y) z + (-1 : ℂ) ^ (i * j) • brLl y (brLl x z) := by
  have hadd : ∀ c ∈ Set.Ici (0 : ℤ), ∀ d ∈ Set.Ici (0 : ℤ), c + d ∈ Set.Ici (0 : ℤ) := by
    intro c hc d hd; simp only [Set.mem_Ici] at *; omega
  have h0 : ({0} : Set ℤ) ⊆ Set.Ici 0 := by simp
  have T1 : ∀ b b' : Loop g, ∀ h : CLoop g p q, b ∈ sup (Set.Ici 0) → b' ∈ sup (Set.Ici 0) →
      supC {0} h → trC {0} (act b (trC {0} (act b' h))) = trC {0} (act b (act b' h)) :=
    fun b b' h hb hb' hh => trC_act hb (supC_act hadd hb' (supC_mono h0 hh))
  have T2 : ∀ b : Loop g, ∀ h h' : CLoop g p q, b ∈ sup (Set.Ici 0) → supC {0} h → supC {0} h' →
      trunc (Set.Iic 0) (omL h (trC {0} (act b h'))) = trunc (Set.Iic 0) (omL h (act b h')) :=
    fun b h h' hb hh hh' => trunc_om_trC_right (supC_mono h0 hh) (supC_act hadd hb (supC_mono h0 hh'))
  have T3 : ∀ b : Loop g, ∀ h h' : CLoop g p q, b ∈ sup (Set.Ici 0) → supC {0} h → supC {0} h' →
      trunc (Set.Iic 0) (omL (trC {0} (act b h')) h) = trunc (Set.Iic 0) (omL (act b h') h) :=
    fun b h h' hb hh hh' => trunc_om_trC_left (supC_act hadd hb (supC_mono h0 hh')) (supC_mono h0 hh)
  have T4 : ∀ b z : Loop g, b ∈ sup (Set.Ici 0) →
      trunc (Set.Iic 0) ⁅b, trunc (Set.Iic 0) z⁆ = trunc (Set.Iic 0) ⁅b, z⁆ :=
    fun b z hb => trunc_lie_Iic hb z
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, b', rfl⟩ | ⟨rfl, v', h', rfl⟩ | ⟨rfl, u', rfl⟩ | rfl <;>
  rcases deg_cases hz with ⟨rfl, b'', rfl⟩ | ⟨rfl, v'', h'', rfl⟩ | ⟨rfl, u'', rfl⟩ | rfl <;>
  (try simp only [br00, br01, br10, br02, br20, br11, br12, br21, br22, map_zero,
      LinearMap.zero_apply, smul_zero, add_zero]) <;> (
  have a1 := hx'.b
  have a2 := hy'.b
  have a3 := hz'.b
  have a4 := hx'.h
  have a5 := hy'.h
  have a6 := hz'.h
  simp only at a1 a2 a3 a4 a5 a6
  try simp only [map_neg, map_sub, map_add, LinearMap.neg_apply, lie_neg, lie_sub, T4, T1, T2, T3, a1, a2, a3, a4, a5, a6,
    lie_om, act_lie, om_symm (act _ _) _]
  try simp only [lie_lie, Prod.mk_add_mk, Prod.neg_mk, neg_zero, Prod.smul_mk, Prod.mk.injEq, map_sub, map_add, mul_zero, zero_mul, zpow_zero, mul_one,
    zpow_one, one_smul, neg_smul, zero_add, add_zero, smul_zero, map_zero, true_and, and_true]
  try trivial
  try (refine ⟨?_, ?_⟩ <;> abel)
  try abel)

end OMA962
namespace OMA962
open OMA.S_arxiv_2301_00962_c2

/-! ### the abstract reduction lemma -/

section Reduction
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

lemma reduction (n : ℤ) (deg : ℤ → Submodule ℂ W) (pr : ℤ → W →ₗ[ℂ] W) (F : Finset ℤ)
    (brW : W →ₗ[ℂ] W →ₗ[ℂ] W) (BW : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (M N P Q : Submodule ℂ W)
    (pr_mem : ∀ i x, pr i x ∈ deg i) (pr_self : ∀ i, ∀ x ∈ deg i, pr i x = x)
    (pr_ne : ∀ i j, j ≠ i → ∀ x ∈ deg j, pr i x = 0) (pr_sum : ∀ x, x = ∑ i ∈ F, pr i x)
    (hMpr : ∀ i, ∀ x ∈ M, pr i x ∈ M) (hNpr : ∀ i, ∀ x ∈ N, pr i x ∈ N)
    (hPpr : ∀ i, ∀ x ∈ P, pr i x ∈ P) (hQpr : ∀ i, ∀ x ∈ Q, pr i x ∈ Q)
    (hPM : P ≤ M) (hQM : Q ≤ M) (hsup : ∀ x ∈ M, ∃ a ∈ P, ∃ b ∈ Q, x = a + b) (hNQ : N ≤ Q)
    (hPQ : ∀ x ∈ P, x ∈ Q → x = 0)
    (hMbr : ∀ x ∈ M, ∀ y ∈ M, brW x y ∈ M)
    (hNl : ∀ x ∈ N, ∀ y ∈ M, brW x y ∈ N) (hNr : ∀ x ∈ M, ∀ y ∈ N, brW x y ∈ N)
    (hPbr : ∀ x ∈ P, ∀ y ∈ P, brW x y ∈ P) (hQbr : ∀ x ∈ Q, ∀ y ∈ Q, brW x y ∈ Q)
    (degbr : ∀ i j, ∀ x ∈ deg i, ∀ y ∈ deg j, brW x y ∈ deg (i + j))
    (skew : ∀ i j, ∀ x ∈ deg i, ∀ y ∈ deg j, brW x y = -((-1 : ℂ) ^ (i * j) • brW y x))
    (jac : ∀ i j l : ℤ, ∀ x ∈ deg i, ∀ y ∈ deg j, ∀ z ∈ deg l, x ∈ M → y ∈ M → z ∈ M →
      brW x (brW y z) = brW (brW x y) z + (-1 : ℂ) ^ (i * j) • brW y (brW x z))
    (pdeg : ∀ i j : ℤ, i + j ≠ n → ∀ x ∈ deg i, ∀ y ∈ deg j, BW x y = 0)
    (psymm : ∀ i j : ℤ, ∀ x ∈ deg i, ∀ y ∈ deg j, BW x y = (-1 : ℂ) ^ (i * j) * BW y x)
    (pinv : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, BW (brW x y) z = BW x (brW y z))
    (pnd : ∀ x ∈ M, (∀ y ∈ M, BW x y = 0) → x ∈ N)
    (pNl : ∀ x ∈ N, ∀ y ∈ M, BW x y = 0) (pNr : ∀ x ∈ M, ∀ y ∈ N, BW x y = 0)
    (isoP : ∀ x ∈ P, ∀ y ∈ P, BW x y = 0) (isoQ : ∀ x ∈ Q, ∀ y ∈ Q, BW x y = 0) :
    ∃ (br : (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M))
      (B : (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] ℂ),
      (∀ x y : M, br ((N.submoduleOf M).mkQ x) ((N.submoduleOf M).mkQ y) =
        (N.submoduleOf M).mkQ ⟨brW x y, hMbr _ x.2 _ y.2⟩) ∧
      (∀ x y : M, B ((N.submoduleOf M).mkQ x) ((N.submoduleOf M).mkQ y) = BW x y) ∧
      IsShiftedManinTriple n (fun i => ((deg i).submoduleOf M).map (N.submoduleOf M).mkQ) br B
        ((P.submoduleOf M).map (N.submoduleOf M).mkQ)
        ((Q.submoduleOf M).map (N.submoduleOf M).mkQ) := by
  set mk := (N.submoduleOf M).mkQ with hmk
  have mk_surj : Function.Surjective mk := Submodule.mkQ_surjective _
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective mk (LinearMap.range_eq_top.2 mk_surj)
  have hs' : ∀ d, mk (s d) = d := fun d => LinearMap.congr_fun hs d
  have mk_eq : ∀ x y : M, mk x = mk y ↔ (x : W) - y ∈ N := by
    intro x y
    rw [hmk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    rfl
  have hsN : ∀ x : M, (s (mk x) : W) - x ∈ N := fun x => (mk_eq _ _).1 (hs' _)
  let br : (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M) :=
    LinearMap.mk₂ ℂ (fun d e => mk ⟨brW (s d) (s e), hMbr _ (s d).2 _ (s e).2⟩)
      (fun a b c => by rw [← map_add]; congr 1; ext; simp)
      (fun r b c => by rw [← map_smul]; congr 1; ext; simp)
      (fun a b c => by rw [← map_add]; congr 1; ext; simp)
      (fun r b c => by rw [← map_smul]; congr 1; ext; simp)
  let B : (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun d e => BW (s d) (s e))
      (fun a b c => by simp) (fun r b c => by simp) (fun a b c => by simp) (fun r b c => by simp)
  have hbr : ∀ x y : M, br (mk x) (mk y) = mk ⟨brW x y, hMbr _ x.2 _ y.2⟩ := by
    intro x y
    show mk _ = mk _
    rw [mk_eq]
    show brW (s (mk x)) (s (mk y)) - brW x y ∈ N
    have : brW (s (mk x)) (s (mk y)) - brW x y =
        brW (s (mk x) - x) (s (mk y)) + brW x (s (mk y) - y) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    rw [this]
    exact N.add_mem (hNl _ (hsN x) _ (s (mk y)).2) (hNr _ x.2 _ (hsN y))
  have hB : ∀ x y : M, B (mk x) (mk y) = BW x y := by
    intro x y
    show BW (s (mk x)) (s (mk y)) = BW x y
    have h1 := pNl _ (hsN x) _ (s (mk y)).2
    have h2 := pNr _ x.2 _ (hsN y)
    simp only [map_sub, LinearMap.sub_apply] at h1 h2
    linear_combination h1 + h2
  have mem_im : ∀ (X : Submodule ℂ W) (d), d ∈ (X.submoduleOf M).map mk ↔ ∃ x : M, (x : W) ∈ X ∧ mk x = d := by
    intro X d; rfl
  have homog : ∀ X : Submodule ℂ W, X ≤ M → (∀ i, ∀ x ∈ X, pr i x ∈ X) →
      (X.submoduleOf M).map mk =
        ⨆ i, (X.submoduleOf M).map mk ⊓ ((deg i).submoduleOf M).map mk := by
    intro X hXM hX
    apply le_antisymm
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := (mem_im _ _).1 hd
      have hx2 : x = ∑ i ∈ F, (⟨pr i x, hXM (hX i _ hx)⟩ : M) := by
        ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact pr_sum x
      rw [hx2, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      refine Submodule.mem_iSup_of_mem i ⟨?_, ?_⟩
      · exact (mem_im _ _).2 ⟨_, hX i _ hx, rfl⟩
      · exact (mem_im _ _).2 ⟨_, pr_mem i _, rfl⟩
    · exact iSup_le fun i => inf_le_left
  let e : ℤ → (↥M ⧸ N.submoduleOf M) →ₗ[ℂ] (↥M ⧸ N.submoduleOf M) := fun i =>
    mk ∘ₗ ((pr i).restrict (hMpr i)) ∘ₗ s
  have he : ∀ i (x : M), e i (mk x) = mk ⟨pr i x, hMpr i _ x.2⟩ := by
    intro i x
    show mk _ = mk _
    rw [mk_eq]
    show pr i (s (mk x)) - pr i x ∈ N
    rw [← map_sub]
    exact hNpr i _ (hsN x)
  have hP0 : ∀ x ∈ P, (∀ y ∈ M, BW x y = 0) → x = 0 := fun x hx h =>
    hPQ x hx (hNQ (pnd x (hPM hx) h))
  refine ⟨br, B, hbr, hB, ?_⟩
  constructor
  · constructor
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · intro i
        rw [Submodule.disjoint_def]
        intro d hd hd'
        have h1 : e i d = d := by
          obtain ⟨x, hx, rfl⟩ := (mem_im _ _).1 hd
          rw [he]; congr 1; ext; exact pr_self i _ hx
        have h2 : (⨆ j, ⨆ (_ : j ≠ i), ((deg j).submoduleOf M).map mk) ≤ LinearMap.ker (e i) := by
          refine iSup_le fun j => iSup_le fun hj => ?_
          intro d hd
          obtain ⟨x, hx, rfl⟩ := (mem_im _ _).1 hd
          rw [LinearMap.mem_ker, he]
          have : (⟨pr i x, hMpr i _ x.2⟩ : M) = 0 := by ext; exact pr_ne i j hj _ hx
          rw [this, map_zero]
        rw [← h1]; exact h2 hd'
      · rw [eq_top_iff]
        have h := homog M le_rfl hMpr
        intro d _
        have hd : d ∈ (M.submoduleOf M).map mk := by
          obtain ⟨x, rfl⟩ := mk_surj d
          exact (mem_im _ _).2 ⟨x, x.2, rfl⟩
        rw [h] at hd
        exact (show (⨆ i, (M.submoduleOf M).map mk ⊓ ((deg i).submoduleOf M).map mk) ≤ _ from
          iSup_mono fun i => inf_le_right) hd
    · intro i j x hx y hy
      obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
      obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
      rw [hbr]
      exact (mem_im _ _).2 ⟨_, degbr i j _ hx _ hy, rfl⟩
    · intro i j x hx y hy
      obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
      obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
      rw [hbr, hbr, ← map_smul, ← map_neg]
      congr 1; ext; exact skew i j _ hx _ hy
    · intro i j l x hx y hy z hz
      obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
      obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
      obtain ⟨z, hz', rfl⟩ := (mem_im _ _).1 hz; replace hz := hz'
      rw [hbr, hbr, hbr, hbr, hbr, hbr, ← map_smul, ← map_add]
      congr 1; ext; exact jac i j l _ hx _ hy _ hz x.2 y.2 z.2
  · intro i j hij x hx y hy
    obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
    obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
    rw [hB]; exact pdeg i j hij _ hx _ hy
  · intro i j x hx y hy
    obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
    obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
    rw [hB, hB]; exact psymm i j _ hx _ hy
  · intro x y z
    obtain ⟨x, rfl⟩ := mk_surj x
    obtain ⟨y, rfl⟩ := mk_surj y
    obtain ⟨z, rfl⟩ := mk_surj z
    rw [hbr, hbr, hB, hB]; exact pinv _ x.2 _ y.2 _ z.2
  · intro x h
    obtain ⟨x, rfl⟩ := mk_surj x
    have : (x : W) ∈ N := pnd _ x.2 fun y hy => by
      have := h (mk ⟨y, hy⟩)
      rwa [hB] at this
    rw [← map_zero mk, mk_eq]; simpa using this
  · refine ⟨homog P hPM hPpr, ?_⟩
    intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
    obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
    rw [hbr]; exact (mem_im _ _).2 ⟨_, hPbr _ hx _ hy, rfl⟩
  · refine ⟨homog Q hQM hQpr, ?_⟩
    intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
    obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
    rw [hbr]; exact (mem_im _ _).2 ⟨_, hQbr _ hx _ hy, rfl⟩
  · intro x
    constructor
    · intro hx y hy
      obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
      obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
      rw [hB]; exact isoP _ hx _ hy
    · intro h
      obtain ⟨x, rfl⟩ := mk_surj x
      obtain ⟨a, ha, b, hb, hab⟩ := hsup _ x.2
      have hbN : b ∈ N := by
        apply pnd b (hQM hb)
        intro y hy
        obtain ⟨c, hc, d, hd, rfl⟩ := hsup y hy
        have h1 := h (mk ⟨c, hPM hc⟩) ((mem_im _ _).2 ⟨_, hc, rfl⟩)
        rw [hB, hab, map_add, LinearMap.add_apply, isoP a ha c hc, zero_add] at h1
        rw [map_add, h1, isoQ b hb d hd, add_zero]
      refine (mem_im _ _).2 ⟨⟨a, hPM ha⟩, ha, ?_⟩
      rw [mk_eq, hab]
      simpa using hbN
  · intro x
    constructor
    · intro hx y hy
      obtain ⟨x, hx', rfl⟩ := (mem_im _ _).1 hx; replace hx := hx'
      obtain ⟨y, hy', rfl⟩ := (mem_im _ _).1 hy; replace hy := hy'
      rw [hB]; exact isoQ _ hx _ hy
    · intro h
      obtain ⟨x, rfl⟩ := mk_surj x
      obtain ⟨a, ha, b, hb, hab⟩ := hsup _ x.2
      have ha0 : a = 0 := by
        apply hP0 a ha
        intro y hy
        obtain ⟨c, hc, d, hd, rfl⟩ := hsup y hy
        have h1 := h (mk ⟨d, hQM hd⟩) ((mem_im _ _).2 ⟨_, hd, rfl⟩)
        rw [hB, hab, map_add, LinearMap.add_apply, isoQ b hb d hd, add_zero] at h1
        rw [map_add, h1, isoP a ha c hc, add_zero]
      refine (mem_im _ _).2 ⟨x, ?_, rfl⟩
      rw [hab, ha0, zero_add]; exact hb
  · constructor
    · rw [Submodule.disjoint_def]
      intro d hd hd'
      obtain ⟨x, hx, rfl⟩ := (mem_im _ _).1 hd
      obtain ⟨y, hy, hxy⟩ := (mem_im _ _).1 hd'
      have h1 := hNQ ((mk_eq _ _).1 hxy)
      have h2 : (x : W) ∈ Q := by
        have := Q.sub_mem hy h1
        simpa using this
      have h3 : x = 0 := by ext; exact hPQ _ hx h2
      rw [h3, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro d _
      obtain ⟨x, rfl⟩ := mk_surj d
      obtain ⟨a, ha, b, hb, hab⟩ := hsup _ x.2
      have : x = ⟨a, hPM ha⟩ + ⟨b, hQM hb⟩ := by ext; exact hab
      rw [this, map_add]
      exact Submodule.add_mem_sup ((mem_im _ _).2 ⟨_, ha, rfl⟩) ((mem_im _ _).2 ⟨_, hb, rfl⟩)

end Reduction
end OMA962
namespace OMA962
open OMA.S_arxiv_2301_00962_c2

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {p q : ℕ} (k : LinearMap.BilinForm ℂ g)

/-- `pairL` as a bilinear map -/
noncomputable def pairLl : Amb g p q →ₗ[ℂ] Amb g p q →ₗ[ℂ] ℂ :=
  (kap k).compl₁₂ (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
  + (kap k).compl₁₂ (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) (LinearMap.fst ℂ _ _)
  + (OmL k).compl₁₂ (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
  - (OmL k).compl₁₂ (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
      (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

lemma pairLl_apply (x y : Amb g p q) : pairLl k x y = pairL k x y := rfl

lemma pairLl_eq (x y : Amb g p q) : pairLl k x y =
    kap k x.1 y.2.2.2 + kap k x.2.2.2 y.1 + OmL k x.2.1 y.2.1 - OmL k x.2.2.1 y.2.2.1 := rfl

lemma invL (hs : k.IsSymm) (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    {x y z : Amb g p q} (hx : InL x) (hz : InL z) :
    pairLl k (brLl x y) z = pairLl k x (brLl y z) := by
  obtain ⟨xb, xv, xh, xu⟩ := x
  obtain ⟨yb, yv, yh, yu⟩ := y
  obtain ⟨zb, zv, zh, zu⟩ := z
  have a1 := hx.b
  have a2 := hx.h
  have a3 := hz.b
  have a4 := hz.h
  simp only [brLl_apply, brL_eq, pairLl_eq] at *
  rw [kap_trunc_left k (s' := Set.Ici 0) (by intro c hc; simp only [Set.mem_Iic, Set.mem_Ici] at *; omega) _ a3,
    Om_trC_left k _ a4,
    kap_trunc_right k (s' := Set.Ici 0) (by intro c hc; simp only [Set.mem_Iic, Set.mem_Ici] at *; omega) _ a1,
    Om_trC_right k _ a2]
  simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.add_apply, Om_act_left k hk,
    Om_act_right k hk, kap_inv k hk]
  have h1 : kap k xb ⁅yu, zb⁆ = - kap k xb ⁅zb, yu⁆ := by rw [← lie_skew, map_neg]
  have h2 : kap k yb ⁅xu, zb⁆ = - kap k xu ⁅yb, zb⁆ := by
    rw [← kap_inv k hk, ← kap_inv k hk, ← lie_skew, map_neg, LinearMap.neg_apply]
  have h3 := kap_symm k hs yb (omL xv zv)
  have h4 := kap_symm k hs yb (omL xh zh)
  linear_combination h1 - h2 - h3 + h4

lemma symmL (hs : k.IsSymm) {i j : ℤ} {x y : Amb g p q} (hx : x ∈ degL g p q i)
    (hy : y ∈ degL g p q j) : pairLl k x y = (-1 : ℂ) ^ (i * j) * pairLl k y x := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, b', rfl⟩ | ⟨rfl, v', h', rfl⟩ | ⟨rfl, u', rfl⟩ | rfl <;>
  simp [pairLl_eq] <;>
  first
  | exact kap_symm k hs _ _
  | (rw [Om_skew k hs v, Om_skew k hs h]; ring)

lemma pdegL {i j : ℤ} (hij : i + j ≠ 2) {x y : Amb g p q} (hx : x ∈ degL g p q i)
    (hy : y ∈ degL g p q j) : pairLl k x y = 0 := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, b', rfl⟩ | ⟨rfl, v', h', rfl⟩ | ⟨rfl, u', rfl⟩ | rfl <;>
  first
  | (simp [pairLl_eq]; done)
  | exact absurd (by norm_num) hij

/-- parity as a linear map -/
noncomputable def parl : Amb g p q →ₗ[ℂ] Amb g p q where
  toFun := par
  map_add' x y := by simp [par, neg_add, add_comm]
  map_smul' r x := by simp [par]

lemma parl_eq (x : Amb g p q) : parl x = (x.1, -x.2.1, -x.2.2.1, x.2.2.2) := rfl

lemma parl_deg {i : ℤ} {x : Amb g p q} (hx : x ∈ degL g p q i) : parl x = (-1 : ℂ) ^ i • x := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  simp [parl_eq]

lemma parl_br (x y : Amb g p q) : brLl (parl x) (parl y) = parl (brLl x y) := by
  simp only [brLl_apply, brL_eq, parl_eq, map_neg, LinearMap.neg_apply, neg_neg, Prod.mk.injEq,
    true_and, and_true, map_sub]
  constructor <;> abel

lemma parl_mem {i : ℤ} {x : Amb g p q} (hx : x ∈ degL g p q i) : parl x ∈ degL g p q i := by
  rw [parl_deg hx]; exact Submodule.smul_mem _ _ hx

lemma parl_InL {x : Amb g p q} (hx : InL x) : InL (parl x) :=
  ⟨hx.b, fun m => Submodule.neg_mem _ (hx.h m), hx.u⟩

lemma degbrL {i j : ℤ} {x y : Amb g p q} (hx : x ∈ degL g p q i)
    (hy : y ∈ degL g p q j) : brLl x y ∈ degL g p q (i + j) := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, b', rfl⟩ | ⟨rfl, v', h', rfl⟩ | ⟨rfl, u', rfl⟩ | rfl <;>
  simp [br00, br01, br10, br02, br20, br11, br12, br21, br22, degL]

/-! ### `ℂ[ε] ⊗ L` -/

/-- the bracket of `ℂ[ε] ⊗ L` as a bilinear map -/
noncomputable def brEl : Amb g p q × Amb g p q →ₗ[ℂ] Amb g p q × Amb g p q →ₗ[ℂ] Amb g p q × Amb g p q :=
  LinearMap.mk₂ ℂ (fun x y => (brLl x.1 y.1, brLl x.2 y.1 + brLl (parl x.1) y.2))
    (fun a b c => Prod.ext (by simp) (by simp; abel))
    (fun r b c => Prod.ext (by simp) (by simp))
    (fun a b c => Prod.ext (by simp) (by simp; abel))
    (fun r b c => Prod.ext (by simp) (by simp))

lemma brEl_apply (x y : Amb g p q × Amb g p q) : brEl x y = brE x y := rfl

lemma brEl_eq (x y : Amb g p q × Amb g p q) :
    brEl x y = (brLl x.1 y.1, brLl x.2 y.1 + brLl (parl x.1) y.2) := rfl

/-- the pairing of `ℂ[ε] ⊗ L` as a bilinear map -/
noncomputable def pairEl : Amb g p q × Amb g p q →ₗ[ℂ] Amb g p q × Amb g p q →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => pairLl k x.2 y.1 + pairLl k (parl x.1) y.2)
    (fun a b c => by simp; abel)
    (fun r b c => by simp [mul_add])
    (fun a b c => by simp; abel)
    (fun r b c => by simp [mul_add])

lemma pairEl_apply (x y : Amb g p q × Amb g p q) : pairEl k x y = pairE k x y := rfl

lemma pairEl_eq (x y : Amb g p q × Amb g p q) :
    pairEl k x y = pairLl k x.2 y.1 + pairLl k (parl x.1) y.2 := rfl

lemma sgn_sq (i : ℤ) : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
  rw [← mul_zpow]; norm_num

lemma sgn_sub_left (i j : ℤ) : (-1 : ℂ) ^ ((i - 1) * j) = (-1 : ℂ) ^ (i * j) * (-1 : ℂ) ^ j := by
  have : (-1 : ℂ) ≠ 0 := by norm_num
  rw [sub_mul, one_mul, zpow_sub₀ this, div_eq_mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_left (sgn_sq j)

lemma sgn_sub_right (i j : ℤ) : (-1 : ℂ) ^ (i * (j - 1)) = (-1 : ℂ) ^ (i * j) * (-1 : ℂ) ^ i := by
  rw [mul_comm i (j - 1), sgn_sub_left, mul_comm j i]

lemma sgn_add (i j : ℤ) : (-1 : ℂ) ^ (i + j) = (-1 : ℂ) ^ i * (-1 : ℂ) ^ j :=
  zpow_add₀ (by norm_num) _ _

lemma mem_degE {i : ℤ} {x : Amb g p q × Amb g p q} :
    x ∈ degE g p q i ↔ x.1 ∈ degL g p q i ∧ x.2 ∈ degL g p q (i - 1) := Iff.rfl

lemma skewE {i j : ℤ} {x y : Amb g p q × Amb g p q} (hx : x ∈ degE g p q i)
    (hy : y ∈ degE g p q j) : brEl x y = -((-1 : ℂ) ^ (i * j) • brEl y x) := by
  rw [mem_degE] at hx hy
  rw [brEl_eq, brEl_eq, parl_deg hx.1, parl_deg hy.1]
  refine Prod.ext (skewL hx.1 hy.1) ?_
  show brLl x.2 y.1 + brLl ((-1 : ℂ) ^ i • x.1) y.2 =
    -((-1 : ℂ) ^ (i * j) • (brLl y.2 x.1 + brLl ((-1 : ℂ) ^ j • y.1) x.2))
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, skewL hx.2 hy.1,
    skewL hx.1 hy.2, sgn_sub_left, sgn_sub_right]
  linear_combination (norm := module) (-(sgn_sq i)) • ((-1 : ℂ) ^ (i * j) • brLl y.2 x.1)

lemma jacobiE {i j l : ℤ} {x y z : Amb g p q × Amb g p q} (hx : x ∈ degE g p q i)
    (hy : y ∈ degE g p q j) (hz : z ∈ degE g p q l) (hx1 : InL x.1) (hx2 : InL x.2)
    (hy1 : InL y.1) (hy2 : InL y.2) (hz1 : InL z.1) (hz2 : InL z.2) :
    brEl x (brEl y z) = brEl (brEl x y) z + (-1 : ℂ) ^ (i * j) • brEl y (brEl x z) := by
  rw [mem_degE] at hx hy hz
  simp only [brEl_eq]
  rw [parl_deg (degbrL hx.1 hy.1), parl_deg hx.1, parl_deg hy.1]
  refine Prod.ext (jacobiL hx.1 hy.1 hz.1 hx1 hy1 hz1) ?_
  have J1 := jacobiL hx.2 hy.1 hz.1 hx2 hy1 hz1
  have J2 := jacobiL hx.1 hy.2 hz.1 hx1 hy2 hz1
  have J3 := jacobiL hx.1 hy.1 hz.2 hx1 hy1 hz2
  rw [sgn_sub_left] at J1
  rw [sgn_sub_right] at J2
  simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, sgn_add]
  linear_combination (norm := module) J1 + (-1 : ℂ) ^ i • J2 + ((-1 : ℂ) ^ i * (-1 : ℂ) ^ j) • J3 +
    (sgn_sq i) • ((-1 : ℂ) ^ (i * j) • brLl y.2 (brLl x.1 z.1))

lemma degbrE {i j : ℤ} {x y : Amb g p q × Amb g p q} (hx : x ∈ degE g p q i)
    (hy : y ∈ degE g p q j) : brEl x y ∈ degE g p q (i + j) := by
  rw [mem_degE] at *
  refine ⟨degbrL hx.1 hy.1, Submodule.add_mem _ ?_ ?_⟩
  · have := degbrL hx.2 hy.1
    rwa [show i - 1 + j = i + j - 1 by ring] at this
  · have := degbrL (parl_mem hx.1) hy.2
    rwa [show i + (j - 1) = i + j - 1 by ring] at this

lemma pdegE {i j : ℤ} (hij : i + j ≠ 3) {x y : Amb g p q × Amb g p q} (hx : x ∈ degE g p q i)
    (hy : y ∈ degE g p q j) : pairEl k x y = 0 := by
  rw [mem_degE] at *
  rw [pairEl_eq, pdegL k (by omega) hx.2 hy.1, pdegL k (by omega) (parl_mem hx.1) hy.2, add_zero]

lemma symmE (hs : k.IsSymm) {i j : ℤ} {x y : Amb g p q × Amb g p q} (hx : x ∈ degE g p q i)
    (hy : y ∈ degE g p q j) : pairEl k x y = (-1 : ℂ) ^ (i * j) * pairEl k y x := by
  rw [mem_degE] at *
  rw [pairEl_eq, pairEl_eq, parl_deg hx.1, parl_deg hy.1, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, symmL k hs hx.2 hy.1, symmL k hs hx.1 hy.2, sgn_sub_left, sgn_sub_right,
    smul_eq_mul, smul_eq_mul]
  linear_combination ((-1 : ℂ) ^ (i * j) * pairLl k y.2 x.1) * sgn_sq i

lemma invE (hs : k.IsSymm) (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    {x y z : Amb g p q × Amb g p q} (hx1 : InL x.1) (hx2 : InL x.2) (hz1 : InL z.1) (hz2 : InL z.2) :
    pairEl k (brEl x y) z = pairEl k x (brEl y z) := by
  simp only [brEl_eq, pairEl_eq, map_add, LinearMap.add_apply, ← parl_br]
  rw [invL k hs hk hx2 hz1, invL k hs hk (parl_InL hx1) hz1, invL k hs hk (parl_InL hx1) hz2]
  ring

/-! ### degree projections -/

/-- projection of `Amb` to degree `i` -/
noncomputable def prL (i : ℤ) : Amb g p q →ₗ[ℂ] Amb g p q :=
  (if i = 0 then LinearMap.id else 0 : Loop g →ₗ[ℂ] Loop g).prodMap
    ((if i = 1 then LinearMap.id else 0 : CLoop g p q →ₗ[ℂ] CLoop g p q).prodMap
      ((if i = 1 then LinearMap.id else 0 : CLoop g p q →ₗ[ℂ] CLoop g p q).prodMap
        (if i = 2 then LinearMap.id else 0 : Loop g →ₗ[ℂ] Loop g)))

lemma prL_cases (i : ℤ) (x : Amb g p q) :
    (i = 0 ∧ prL i x = (x.1, 0, 0, 0)) ∨ (i = 1 ∧ prL i x = (0, x.2.1, x.2.2.1, 0)) ∨
    (i = 2 ∧ prL i x = (0, 0, 0, x.2.2.2)) ∨ prL i x = 0 := by
  by_cases h0 : i = 0
  · subst h0; left; simp [prL]; rfl
  by_cases h1 : i = 1
  · subst h1; right; left; simp [prL]
  by_cases h2 : i = 2
  · subst h2; right; right; left; simp [prL]
  · right; right; right; simp [prL, h0, h1, h2]

lemma prL_mem (i : ℤ) (x : Amb g p q) : prL i x ∈ degL g p q i := by
  rcases prL_cases i x with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;> rw [h] <;> simp [degL]

lemma prL_self {i : ℤ} {x : Amb g p q} (hx : x ∈ degL g p q i) : prL i x = x := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  simp [prL] <;> rfl

lemma prL_ne {i j : ℤ} (hij : j ≠ i) {x : Amb g p q} (hx : x ∈ degL g p q j) : prL i x = 0 := by
  rcases deg_cases hx with ⟨rfl, b, rfl⟩ | ⟨rfl, v, h, rfl⟩ | ⟨rfl, u, rfl⟩ | rfl <;>
  simp [prL, hij.symm]

/-- projection of `ℂ[ε] ⊗ Amb` to degree `i` -/
noncomputable def prE (i : ℤ) : Amb g p q × Amb g p q →ₗ[ℂ] Amb g p q × Amb g p q :=
  (prL i).prodMap (prL (i - 1))

lemma prE_eq (i : ℤ) (x : Amb g p q × Amb g p q) : prE i x = (prL i x.1, prL (i - 1) x.2) := rfl

lemma prE_sum (x : Amb g p q × Amb g p q) :
    x = ∑ i ∈ ({0, 1, 2, 3} : Finset ℤ), prE i x := by
  obtain ⟨⟨b, v, h, u⟩, ⟨b', v', h', u'⟩⟩ := x
  simp [prE, prL]

end OMA962
namespace OMA962
open OMA.S_arxiv_2301_00962_c2

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {p q : ℕ} {S : g}

/-- membership in the part of `L` with `b` supported in `s` -/
structure ML (S : g) (p q : ℕ) (s : Set ℤ) (x : Amb g p q) : Prop where
  b : x.1 ∈ wt S p q 0 s
  v : x.2.1 ∈ wtC S p q Set.univ
  h : x.2.2.1 ∈ wtC S p q {0}
  u : x.2.2.2 ∈ wt S p q 0 (Set.Iic 0)

/-- membership in the image of `embPos` -/
structure PL (S : g) (p q : ℕ) (s : Set ℤ) (x : Amb g p q) : Prop where
  b : x.1 ∈ wt S p q 0 s
  v : x.2.1 ∈ wtC S p q (Set.Ici 0)
  h : x.2.2.1 = trC {0} x.2.1
  u : x.2.2.2 = 0

/-- membership in the image of `embNeg` -/
structure QL (S : g) (p q : ℕ) (x : Amb g p q) : Prop where
  b : x.1 = 0
  v : x.2.1 ∈ wtC S p q (Set.Iic 0)
  h : x.2.2.1 = - trC {0} x.2.1
  u : x.2.2.2 ∈ wt S p q 0 (Set.Iic 0)

lemma embPos_eq (x : Loop g × CLoop g p q) : embPos g p q x = (x.1, x.2, trC {0} x.2, 0) := rfl
lemma embNeg_eq (x : CLoop g p q × Loop g) : embNeg g p q x = (0, x.1, -trC {0} x.1, x.2) := rfl

lemma mem_posE {x : Amb g p q × Amb g p q} :
    x ∈ posE S p q ↔ PL S p q (Set.Ici 0) x.1 ∧ PL S p q (Set.Ioi 0) x.2 := by
  constructor
  · rintro ⟨⟨⟨b, v⟩, ⟨b', v'⟩⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    exact ⟨⟨h1, h2, rfl, rfl⟩, ⟨h3, h4, rfl, rfl⟩⟩
  · obtain ⟨⟨b, v, h, u⟩, ⟨b', v', h', u'⟩⟩ := x
    rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    subst h3 h4 h7 h8
    exact ⟨⟨⟨b, v⟩, ⟨b', v'⟩⟩, ⟨⟨h1, h2⟩, ⟨h5, h6⟩⟩, rfl⟩

lemma mem_negL {x : Amb g p q} :
    x ∈ ((wtC S p q (Set.Iic 0)).prod (wt S p q 0 (Set.Iic 0))).map (embNeg g p q) ↔ QL S p q x := by
  constructor
  · rintro ⟨⟨v, u⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨rfl, h1, rfl, h2⟩
  · obtain ⟨b, v, h, u⟩ := x
    rintro ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1 h3
    exact ⟨⟨v, u⟩, ⟨h2, h4⟩, rfl⟩

lemma mem_negE {x : Amb g p q × Amb g p q} :
    x ∈ negE S p q ↔ QL S p q x.1 ∧ QL S p q x.2 := by
  rw [← mem_negL, ← mem_negL]; rfl

lemma trC_trC (v : CLoop g p q) : trC {0} (trC {0} v) = trC {0} v := by
  classical
  ext1 m
  apply loop_ext; intro c
  simp only [trC_apply, coef_trunc]
  split_ifs <;> rfl

lemma trC_self {v : CLoop g p q} (h : supC {0} v) : trC {0} v = v := by
  ext1 m; exact trunc_eq_self (h m)

lemma trC_split (v : CLoop g p q) : v = trC (Set.Ioi 0) v + trC {0} v + trC (Set.Iio 0) v := by
  classical
  ext1 m
  apply loop_ext; intro c
  simp only [Pi.add_apply, trC_apply, map_add, coef_trunc, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Iio]
  rcases lt_trichotomy c 0 with h | h | h
  · simp [h, h.ne, h.le.not_gt]
  · simp [h]
  · simp [h, h.ne', h.le.not_gt]

lemma trC_trC_zero {s : Set ℤ} (hs : (0 : ℤ) ∉ s) (v : CLoop g p q) : trC {0} (trC s v) = 0 := by
  classical
  ext1 m
  apply loop_ext; intro c
  simp only [trC_apply, coef_trunc, Set.mem_singleton_iff, Pi.zero_apply, map_zero]
  split_ifs with h1 h2
  · exact absurd (h1 ▸ h2) hs
  · rfl
  · rfl

lemma ML_split {s : Set ℤ} {x : Amb g p q} (hx : ML S p q s x) :
    ∃ a b, PL S p q s a ∧ QL S p q b ∧ x = a + b := by
  obtain ⟨b, v, h, u⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only at h1 h2 h3 h4
  have e1 : trC {0} h = h := trC_self (wtC_sup h3)
  have t0 : trC {0} v ∈ wtC S p q {0} := trC_mem_wtC (by simp) h2
  refine ⟨(b, trC (Set.Ioi 0) v + (1 / 2 : ℂ) • (trC {0} v + h), (1 / 2 : ℂ) • (trC {0} v + h), 0),
    (0, trC (Set.Iio 0) v + (1 / 2 : ℂ) • (trC {0} v - h), -((1 / 2 : ℂ) • (trC {0} v - h)), u),
    ⟨h1, ?_, ?_, rfl⟩, ⟨rfl, ?_, ?_, h4⟩, ?_⟩
  · refine Submodule.add_mem _ (trC_mem_wtC ?_ h2) (Submodule.smul_mem _ _
      (wtC_mono (by simp) (Submodule.add_mem _ t0 h3)))
    intro c hc; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici] at *; omega
  · simp only [map_add, map_smul, trC_trC, trC_trC_zero (s := Set.Ioi 0) (by simp), e1, zero_add]
  · refine Submodule.add_mem _ (trC_mem_wtC ?_ h2) (Submodule.smul_mem _ _
      (wtC_mono (by simp) (Submodule.sub_mem _ t0 h3)))
    intro c hc; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic] at *; omega
  · simp only [map_add, map_sub, map_smul, trC_trC, trC_trC_zero (s := Set.Iio 0) (by simp), e1, zero_add]
  · simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, true_and, and_true]
    constructor
    · conv_lhs => rw [trC_split v]
      module
    · module

lemma PL.toML {s : Set ℤ} {x : Amb g p q} (hx : PL S p q s x) : ML S p q s x :=
  ⟨hx.b, wtC_mono (Set.subset_univ _) hx.v, by
    rw [hx.h]; exact trC_mem_wtC (by simp) hx.v, by rw [hx.u]; exact Submodule.zero_mem _⟩

lemma QL.toML {s : Set ℤ} {x : Amb g p q} (hx : QL S p q x) : ML S p q s x :=
  ⟨by rw [hx.b]; exact Submodule.zero_mem _, wtC_mono (Set.subset_univ _) hx.v, by
    rw [hx.h]; exact Submodule.neg_mem _ (trC_mem_wtC (by simp) hx.v), hx.u⟩

lemma ML.add {s : Set ℤ} {x y : Amb g p q} (hx : ML S p q s x) (hy : ML S p q s y) :
    ML S p q s (x + y) :=
  ⟨Submodule.add_mem _ hx.b hy.b, Submodule.add_mem _ hx.v hy.v, Submodule.add_mem _ hx.h hy.h,
    Submodule.add_mem _ hx.u hy.u⟩

lemma ML.zero {s : Set ℤ} : ML S p q s (0 : Amb g p q) :=
  ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩

lemma ML.par {s : Set ℤ} {x : Amb g p q} (hx : ML S p q s x) : ML S p q s (parl x) :=
  ⟨hx.b, Submodule.neg_mem _ hx.v, Submodule.neg_mem _ hx.h, hx.u⟩

lemma ML.mono {s s' : Set ℤ} (hs : s ⊆ s') {x : Amb g p q} (hx : ML S p q s x) : ML S p q s' x :=
  ⟨wt_mono hs hx.b, hx.v, hx.h, hx.u⟩

lemma ML.inL {s : Set ℤ} (hs : s ⊆ Set.Ici 0) {x : Amb g p q} (hx : ML S p q s x) : InL x :=
  ⟨wt_le_sup (wt_mono hs hx.b), wtC_sup hx.h, wt_le_sup hx.u⟩

lemma Ioi_sub : (Set.Ioi 0 : Set ℤ) ⊆ Set.Ici 0 := Set.Ioi_subset_Ici_self

lemma mem_coiso {x : Amb g p q × Amb g p q} :
    x ∈ coiso S p q ↔ ML S p q (Set.Ici 0) x.1 ∧ ML S p q (Set.Ioi 0) x.2 := by
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [mem_posE] at ha
    rw [mem_negE] at hb
    exact ⟨ha.1.toML.add hb.1.toML, ha.2.toML.add hb.2.toML⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, ha, hb, hab⟩ := ML_split h1
    obtain ⟨a', b', ha', hb', hab'⟩ := ML_split h2
    refine Submodule.mem_sup.2 ⟨(a, a'), mem_posE.2 ⟨ha, ha'⟩, (b, b'), mem_negE.2 ⟨hb, hb'⟩, ?_⟩
    exact Prod.ext hab.symm hab'.symm

lemma mem_ideal0 {x : Amb g p q × Amb g p q} :
    x ∈ ideal0 S p q ↔ ∃ u ∈ wt S p q 0 {0}, x = ((0, 0, 0, u), 0) := by
  constructor
  · obtain ⟨⟨b, v, h, u⟩, y⟩ := x
    rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    replace h1 : b = 0 := h1
    replace h2 : v = 0 := h2
    replace h3 : h = 0 := h3
    replace h5 : y = 0 := h5
    exact ⟨u, h4, by rw [h1, h2, h3, h5]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨rfl, rfl, rfl, hu⟩, rfl⟩

lemma mem_algL {x : Amb g p q} : x ∈ algL S p q ↔ ML S p q (Set.Ici 0) x :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

lemma ML_br {s s' s'' : Set ℤ} (h1 : s ⊆ Set.Ici 0) (h2 : s' ⊆ Set.Ici 0)
    (h3 : ∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'') {x y : Amb g p q} (hx : ML S p q s x)
    (hy : ML S p q s' y) : ML S p q s'' (brLl x y) := by
  have hx0 := hx.mono h1
  have hy0 := hy.mono h2
  have a1 : ∀ s : Set ℤ, ∀ c ∈ s, ∀ d ∈ (Set.univ : Set ℤ), c + d ∈ (Set.univ : Set ℤ) := by
    intros; trivial
  refine ⟨lie_mem_wt0 h3 hx.b hy.b, ?_, ?_, ?_⟩
  · exact Submodule.sub_mem _ (act_mem_wtC (a1 _) hx.b hy.v) (act_mem_wtC (a1 _) hy.b hx.v)
  · exact trC_mem_wtC (s := Set.univ) (by simp) (Submodule.sub_mem _
      (act_mem_wtC (s' := Set.univ) (a1 _) hx.b (wtC_mono (Set.subset_univ _) hy.h))
      (act_mem_wtC (s' := Set.univ) (a1 _) hy.b (wtC_mono (Set.subset_univ _) hx.h)))
  · refine trunc_mem_wt (s := Set.univ) (by simp) ?_
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_
    · exact lie_mem_wt0 (s' := Set.univ) (a1 _) hx.b (wt_mono (Set.subset_univ _) hy.u)
    · exact lie_mem_wt0 (s' := Set.univ) (a1 _) hy.b (wt_mono (Set.subset_univ _) hx.u)
    · exact om_mem_wt (s' := Set.univ) (a1 _) hx.v hy.v
    · exact om_mem_wt (s' := Set.univ) (a1 _) hx.h (wtC_mono (Set.subset_univ _) hy.h)

lemma coiso_br {x y : Amb g p q × Amb g p q} (hx : x ∈ coiso S p q) (hy : y ∈ coiso S p q) :
    brEl x y ∈ coiso S p q := by
  rw [mem_coiso] at *
  refine ⟨ML_br le_rfl le_rfl ?_ hx.1 hy.1, ML.add (ML_br Ioi_sub le_rfl ?_ hx.2 hy.1)
    (ML_br le_rfl Ioi_sub ?_ hx.1.par hy.2)⟩ <;>
  · intro c hc d hd; simp only [Set.mem_Ici, Set.mem_Ioi] at *; omega

lemma br_u_left {y : Amb g p q} (u : Loop g) : brLl (0, 0, 0, u) y =
    (0, 0, 0, - trunc (Set.Iic 0) ⁅y.1, u⁆) := by
  simp [brLl_apply, brL_eq, -lie_skew]

lemma br_u_right {y : Amb g p q} (u : Loop g) : brLl y (0, 0, 0, u) =
    (0, 0, 0, trunc (Set.Iic 0) ⁅y.1, u⁆) := by
  simp [brLl_apply, brL_eq, -lie_skew]

lemma parl_u (u : Loop g) : parl (0, 0, 0, u) = ((0, 0, 0, u) : Amb g p q) := by
  simp [parl_eq]

lemma tr_g0 {b u : Loop g} (hb : b ∈ wt S p q 0 (Set.Ici 0)) (hu : u ∈ wt S p q 0 {0}) :
    trunc (Set.Iic 0) ⁅b, u⁆ ∈ wt S p q 0 {0} := by
  refine trunc_mem_wt (s := Set.Ici 0) ?_ (lie_mem_wt0 ?_ hb hu)
  · intro c hc; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_singleton_iff] at *; omega
  · intro c hc d hd; simp only [Set.mem_Ici, Set.mem_singleton_iff] at *; omega

lemma tr_g0' {b u : Loop g} (hb : b ∈ wt S p q 0 (Set.Ioi 0)) (hu : u ∈ wt S p q 0 {0}) :
    trunc (Set.Iic 0) ⁅b, u⁆ = 0 := by
  refine trunc_eq_zero (s := Set.Ioi 0) ?_ (wt_le_sup (lie_mem_wt0 ?_ hb hu))
  · rw [Set.disjoint_left]; intro c; simp
  · intro c hc d hd; simp only [Set.mem_Ioi, Set.mem_singleton_iff] at *; omega

lemma ideal_br_left {x y : Amb g p q × Amb g p q} (hx : x ∈ ideal0 S p q) (hy : y ∈ coiso S p q) :
    brEl x y ∈ ideal0 S p q := by
  obtain ⟨u, hu, rfl⟩ := mem_ideal0.1 hx
  rw [mem_coiso] at hy
  refine mem_ideal0.2 ⟨- trunc (Set.Iic 0) ⁅y.1.1, u⁆, Submodule.neg_mem _ (tr_g0 hy.1.b hu), ?_⟩
  rw [brEl_eq]
  simp only [parl_u, br_u_left, map_zero, LinearMap.zero_apply, zero_add, tr_g0' hy.2.b hu, neg_zero]
  rfl

lemma ideal_br_right {x y : Amb g p q × Amb g p q} (hx : x ∈ ideal0 S p q) (hy : y ∈ coiso S p q) :
    brEl y x ∈ ideal0 S p q := by
  obtain ⟨u, hu, rfl⟩ := mem_ideal0.1 hx
  rw [mem_coiso] at hy
  refine mem_ideal0.2 ⟨trunc (Set.Iic 0) ⁅y.1.1, u⁆, tr_g0 hy.1.b hu, ?_⟩
  rw [brEl_eq]
  simp only [br_u_right, map_zero, add_zero, tr_g0' hy.2.b hu]
  rfl

variable (k : LinearMap.BilinForm ℂ g)

lemma pair_u_right (x : Amb g p q) (u : Loop g) : pairLl k x (0, 0, 0, u) = kap k x.1 u := by
  simp [pairLl_eq]

lemma pair_u_left (x : Amb g p q) (u : Loop g) : pairLl k (0, 0, 0, u) x = kap k u x.1 := by
  simp [pairLl_eq]

lemma ideal_pair_left {x y : Amb g p q × Amb g p q} (hx : x ∈ ideal0 S p q) (hy : y ∈ coiso S p q) :
    pairEl k x y = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_ideal0.1 hx
  rw [mem_coiso] at hy
  rw [pairEl_eq]
  simp only [parl_u, pair_u_left, map_zero, LinearMap.zero_apply, zero_add]
  refine kap_eq_zero k ?_ (wt_le_sup hu) (wt_le_sup hy.2.b)
  intro c hc; simp only [Set.mem_Ioi, Set.mem_singleton_iff] at *; omega

lemma ideal_pair_right {x y : Amb g p q × Amb g p q} (hx : x ∈ ideal0 S p q) (hy : y ∈ coiso S p q) :
    pairEl k y x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_ideal0.1 hx
  rw [mem_coiso] at hy
  rw [pairEl_eq]
  simp only [pair_u_right, map_zero, add_zero]
  refine kap_eq_zero k ?_ (wt_le_sup hy.2.b) (wt_le_sup hu)
  intro c hc; simp only [Set.mem_Ioi, Set.mem_singleton_iff] at *; omega

lemma single_mem_wtC {s : Set ℤ} {m : Mon p q} {z : Loop g}
    (hz : z ∈ wt S p q (w0 p q - (m.1 : ℕ) * q - (m.2 : ℕ) * p) s) :
    (Pi.single m z : CLoop g p q) ∈ wtC S p q s := by
  rw [mem_wtC]
  intro m'
  by_cases h : m' = m
  · subst h; simpa using hz
  · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _

lemma Om_single (v : CLoop g p q) (m : Mon p q) (z : Loop g) :
    OmL k v (Pi.single (dual m) z) = interCoef m * kap k (v m) z := by
  rw [OmL_apply, Om, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm
    have : dual m' ≠ dual m := fun h => hm (by rw [← dual_dual m', h, dual_dual])
    rw [Pi.single_eq_of_ne this, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wtC_nondeg [Module.Finite ℂ g] (hnd : k.Nondegenerate)
    (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    (hS : (LieAlgebra.ad ℂ g S).IsSemisimple) (hcop : p.Coprime q) {s : Set ℤ}
    (hs : ∀ c ∈ s, -c ∈ s) {v : CLoop g p q} (hv : v ∈ wtC S p q s)
    (h : ∀ w ∈ wtC S p q s, OmL k v w = 0) : v = 0 := by
  rw [mem_wtC] at hv
  ext1 m
  have := wt_nondeg (t' := w0 p q - ((dual m).1 : ℕ) * q - ((dual m).2 : ℕ) * p) (s' := s) (s0 := ∅)
    k hnd hk hS (by simp only [dual, w0, cast_rev]; ring) (fun c hc _ => hs c hc) (hv m) (by
      intro z hz
      have h1 := h _ (single_mem_wtC hz)
      rw [Om_single] at h1
      exact (mul_eq_zero.1 h1).resolve_left (interCoef_ne hcop m))
  apply loop_ext
  intro c
  rw [(mem_wt.1 this).2 c (by simp)]; simp

lemma ML_nondeg [Module.Finite ℂ g] (hnd : k.Nondegenerate)
    (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    (hS : (LieAlgebra.ad ℂ g S).IsSemisimple) (hcop : p.Coprime q) {s s0 : Set ℤ}
    (hs : ∀ c ∈ Set.Iic (0 : ℤ), c ∉ s0 → -c ∈ s)
    {x : Amb g p q} (hx : ML S p q (Set.Ici 0) x) (h : ∀ y, ML S p q s y → pairLl k x y = 0) :
    ∃ u ∈ wt S p q 0 s0, x = (0, 0, 0, u) := by
  have z0 : ∀ (t : ℂ) (s : Set ℤ), (0 : Loop g) ∈ wt S p q t s := fun _ _ => Submodule.zero_mem _
  have zC : ∀ (s : Set ℤ), (0 : CLoop g p q) ∈ wtC S p q s := fun _ => Submodule.zero_mem _
  obtain ⟨b, v, w, u⟩ := x
  have hb : b = 0 := by
    have := wt_nondeg (t' := 0) (s' := Set.Iic 0) (s0 := ∅) k hnd hk hS (by simp)
      (by intro c hc _; simp only [Set.mem_Ici, Set.mem_Iic] at *; omega) hx.b (by
        intro z hz
        have := h (0, 0, 0, z) ⟨z0 _ _, zC _, zC _, hz⟩
        rwa [pair_u_right] at this)
    apply loop_ext
    intro c
    rw [(mem_wt.1 this).2 c (by simp)]; simp
  have hv : v = 0 := wtC_nondeg k hnd hk hS hcop (by intros; trivial) hx.v (by
    intro z hz
    have := h (0, z, 0, 0) ⟨z0 _ _, hz, zC _, z0 _ _⟩
    simpa [pairLl_eq] using this)
  have hw : w = 0 := wtC_nondeg k hnd hk hS hcop (by intro c hc; simpa using hc) hx.h (by
    intro z hz
    have := h (0, 0, z, 0) ⟨z0 _ _, zC _, hz, z0 _ _⟩
    simpa [pairLl_eq] using this)
  have hu : u ∈ wt S p q 0 s0 :=
    wt_nondeg (t' := 0) (s' := s) k hnd hk hS (by simp) hs hx.u (by
      intro z hz
      have := h (z, 0, 0, 0) ⟨hz, zC _, zC _, z0 _ _⟩
      simpa [pairLl_eq] using this)
  exact ⟨u, hu, by rw [hb, hv, hw]⟩

lemma E_nondeg [Module.Finite ℂ g] (hnd : k.Nondegenerate)
    (hk : ∀ X Y Z : g, k ⁅X, Y⁆ Z = k X ⁅Y, Z⁆)
    (hS : (LieAlgebra.ad ℂ g S).IsSemisimple) (hcop : p.Coprime q) {x : Amb g p q × Amb g p q}
    (h1 : ML S p q (Set.Ici 0) x.1) (h2 : ML S p q (Set.Ici 0) x.2)
    (h : ∀ y ∈ coiso S p q, pairEl k x y = 0) : x ∈ ideal0 S p q := by
  obtain ⟨u, hu, hx⟩ := ML_nondeg (s := Set.Ioi 0) (s0 := {0}) k hnd hk hS hcop
    (by intro c hc hc'; simp only [Set.mem_Iic, Set.mem_Ioi, Set.mem_singleton_iff] at *; omega) h1.par
    (by
      intro y hy
      have := h (0, y) (mem_coiso.2 ⟨ML.zero, hy⟩)
      rw [pairEl_eq] at this
      simpa using this)
  obtain ⟨u', hu', hx'⟩ := ML_nondeg (s := Set.Ici 0) (s0 := ∅) k hnd hk hS hcop
    (by intro c hc hc'; simp only [Set.mem_Iic, Set.mem_Ici] at *; omega) h2
    (by
      intro y hy
      have := h (y, 0) (mem_coiso.2 ⟨hy, ML.zero⟩)
      rw [pairEl_eq] at this
      simpa using this)
  have h0 : u' = 0 := by
    apply loop_ext
    intro c
    rw [(mem_wt.1 hu').2 c (by simp)]; simp
  refine mem_ideal0.2 ⟨u, hu, Prod.ext ?_ ?_⟩
  · have h3 : parl (parl x.1) = x.1 := by simp [parl_eq]
    rw [← h3, hx, parl_u]
  · rw [hx', h0]; rfl

end OMA962
namespace OMA962
open OMA.S_arxiv_2301_00962_c2

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {p q : ℕ} {S : g}

lemma wt_fg [Module.Finite ℂ g] (hp : 0 < p) (hq : 0 < q) (t : ℂ) (s : Set ℤ) :
    (wt S p q t s).FG := by
  rw [← Module.Finite.iff_fg]
  let L : Loop g →ₗ[ℂ] g := (Finsupp.lsum ℂ fun _ : ℤ => LinearMap.id) ∘ₗ (toFun (g := g)).toLinearMap
  have hL : ∀ z : Loop g, L z = ∑ c ∈ (toFun z).support, coef c z := fun _ => rfl
  have hinj : Function.Injective fun c : ℤ => t - (c : ℂ) * p * q := by
    intro c d h
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have h1 : ((c : ℂ) - d) * (p * q) = 0 := by linear_combination -h
    have h2 := (mul_eq_zero.1 h1).resolve_right (mul_ne_zero hp' hq')
    exact_mod_cast sub_eq_zero.1 h2
  have hind : iSupIndep fun c : ℤ => eig S (t - (c : ℂ) * p * q) :=
    (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad ℂ g S)).comp hinj
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind
  refine Module.Finite.of_injective (L ∘ₗ (wt S p q t s).subtype) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨z, hz⟩ h
  have h0 : ∑ c ∈ (toFun z).support, coef c z = 0 := h
  have hm : ∀ c : ℤ, coef c z ∈ eig S (t - (c : ℂ) * p * q) := by
    intro c
    by_cases hc : c ∈ s
    · exact (mem_wt.1 hz).1 c hc
    · rw [(mem_wt.1 hz).2 c hc]; exact Submodule.zero_mem _
  ext1
  apply loop_ext
  intro c
  by_cases hc : c ∈ (toFun z).support
  · have := hind (toFun z).support (fun c => coef c z) (fun c _ => hm c) h0 c hc
    rw [this]; simp
  · have : coef c z = 0 := by simpa [coef] using hc
    rw [this]; simp

lemma wtC_fg [Module.Finite ℂ g] (hp : 0 < p) (hq : 0 < q) (s : Set ℤ) :
    (wtC S p q s).FG := Submodule.fg_pi fun _ => wt_fg hp hq _ _

lemma red_finite [Module.Finite ℂ g] (hp : 0 < p) (hq : 0 < q) : Module.Finite ℂ (Red S p q) := by
  have h1 : (algL S p q).FG := (wt_fg hp hq _ _).prod ((wtC_fg hp hq _).prod ((wtC_fg hp hq _).prod (wt_fg hp hq _ _)))
  have h2 : ((algL S p q).prod (algL S p q)).FG := h1.prod h1
  have h3 := Module.Finite.iff_fg.2 h2
  have h4 : coiso S p q ≤ (algL S p q).prod (algL S p q) := by
    intro x hx
    rw [mem_coiso] at hx
    exact ⟨mem_algL.2 hx.1, mem_algL.2 (hx.2.mono Ioi_sub)⟩
  have h5 := Submodule.finiteDimensional_of_le h4
  exact Module.Finite.quotient ℂ _

end OMA962
namespace OMA962
open OMA.S_arxiv_2301_00962_c2

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {p q : ℕ} {S : g}

lemma embPos_br {a b : Loop g × CLoop g p q} (ha1 : a.1 ∈ sup (Set.Ici 0)) (ha2 : supC (Set.Ici 0) a.2)
    (hb1 : b.1 ∈ sup (Set.Ici 0)) (hb2 : supC (Set.Ici 0) b.2) :
    brLl (embPos g p q a) (embPos g p q b) = embPos g p q (brH a b) := by
  have h0 : ({0} : Set ℤ) ⊆ Set.Ici 0 := by simp
  have hs : supC {0} (trC {0} a.2) := fun m => by
    have := sub_trunc_mem (s := Set.univ) (s' := {0}ᶜ) (s'' := {0}) (z := a.2 m)
      (by intro c _ h; simpa using h) (fun c hc => absurd trivial hc)
    classical
    intro c hc
    rw [trC_apply, coef_trunc, if_neg hc]
  have e1 : brH a b = (⁅a.1, b.1⁆, act a.1 b.2 - act b.1 a.2) := rfl
  rw [e1, embPos_eq, embPos_eq, embPos_eq, brLl_apply, brL_eq]
  simp only [lie_zero, sub_self, zero_add, map_sub, trC_act ha1 hb2, trC_act hb1 ha2, Prod.mk.injEq,
    true_and]
  rw [trunc_om_trC_right (supC_mono h0 hs) hb2, trunc_om_trC_left ha2 hb2, sub_self]

lemma parl_embPos (a : Loop g × CLoop g p q) : parl (embPos g p q a) = embPos g p q (a.1, -a.2) := by
  rw [embPos_eq, embPos_eq, parl_eq]; simp

/-- the embedding of the tangent complex -/
noncomputable def emb : (Loop g × CLoop g p q) × (Loop g × CLoop g p q) →ₗ[ℂ] Amb g p q × Amb g p q :=
  (embPos g p q).prodMap (embPos g p q)

lemma emb_eq (x : (Loop g × CLoop g p q) × (Loop g × CLoop g p q)) :
    emb x = (embPos g p q x.1, embPos g p q x.2) := rfl

lemma mem_posE' {x : Amb g p q × Amb g p q} :
    x ∈ posE S p q ↔ ∃ t ∈ tangent S p q, emb t = x := Iff.rfl

lemma emb_br {x y : (Loop g × CLoop g p q) × (Loop g × CLoop g p q)}
    (hx : x ∈ tangent S p q) (hy : y ∈ tangent S p q) :
    brEl (emb x) (emb y) = emb (brT x y) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hx
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hy
  have a1' := wt_le_sup a1
  have a2' := wtC_sup a2
  have a3' := wt_le_sup (wt_mono Ioi_sub a3)
  have a4' := wtC_sup a4
  have b1' := wt_le_sup b1
  have b2' := wtC_sup b2
  have b3' := wt_le_sup (wt_mono Ioi_sub b3)
  have b4' := wtC_sup b4
  have h1 := embPos_br a1' a2' b1' b2'
  have h2 : brLl (embPos g p q x.2) (embPos g p q y.1) + brLl (parl (embPos g p q x.1)) (embPos g p q y.2) =
    embPos g p q (brH x.2 y.1 + brH (x.1.1, -x.1.2) y.2) := by
   rw [parl_embPos, embPos_br a3' a4' b1' b2', map_add,
    embPos_br (a := (x.1.1, -x.1.2)) a1' (fun m => Submodule.neg_mem _ (a2' m)) b3' b4']
  have e : brT x y = (brH x.1 y.1, brH x.2 y.1 + brH (x.1.1, -x.1.2) y.2) := rfl
  rw [emb_eq, emb_eq, emb_eq, brEl_eq, e]
  rw [h1, h2]

lemma tangent_br {x y : (Loop g × CLoop g p q) × (Loop g × CLoop g p q)}
    (hx : x ∈ tangent S p q) (hy : y ∈ tangent S p q) : brT x y ∈ tangent S p q := by
  have key : ∀ {s s' s'' : Set ℤ} {a b : Loop g × CLoop g p q}, s ⊆ Set.Ici 0 → s' ⊆ Set.Ici 0 →
      (∀ c ∈ s, ∀ d ∈ s', c + d ∈ s'') →
      a.1 ∈ wt S p q 0 s → a.2 ∈ wtC S p q (Set.Ici 0) → b.1 ∈ wt S p q 0 s' →
      b.2 ∈ wtC S p q (Set.Ici 0) →
      brH a b ∈ (wt S p q 0 s'').prod (wtC S p q (Set.Ici 0)) := by
    intro s s' s'' a b h1 h2 h3 a1 a2 b1 b2
    have hadd : ∀ c ∈ Set.Ici (0 : ℤ), ∀ d ∈ Set.Ici (0 : ℤ), c + d ∈ Set.Ici (0 : ℤ) := by
      intro c hc d hd; simp only [Set.mem_Ici] at *; omega
    exact ⟨lie_mem_wt0 h3 a1 b1, Submodule.sub_mem _ (act_mem_wtC hadd (wt_mono h1 a1) b2)
      (act_mem_wtC hadd (wt_mono h2 b1) a2)⟩
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hx
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hy
  refine ⟨key le_rfl le_rfl ?_ a1 a2 b1 b2, Submodule.add_mem _
    (key Ioi_sub le_rfl ?_ a3 a4 b1 b2)
    (key (a := (x.1.1, -x.1.2)) le_rfl Ioi_sub ?_ a1 (Submodule.neg_mem _ a2) b3 b4)⟩ <;>
  · intro c hc d hd; simp only [Set.mem_Ici, Set.mem_Ioi] at *; omega

lemma posE_br {x y : Amb g p q × Amb g p q} (hx : x ∈ posE S p q) (hy : y ∈ posE S p q) :
    brEl x y ∈ posE S p q := by
  obtain ⟨a, ha, rfl⟩ := mem_posE'.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_posE'.1 hy
  rw [emb_br ha hb]
  exact mem_posE'.2 ⟨brT a b, tangent_br ha hb, rfl⟩

lemma QL_br {x y : Amb g p q} (hx : QL S p q x) (hy : QL S p q y) : QL S p q (brLl x y) := by
  obtain ⟨b, v, h, u⟩ := x
  obtain ⟨b', v', h', u'⟩ := y
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨h1', h2', h3', h4'⟩ := hy
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  subst h1 h3 h1' h3'
  have a1 : ∀ s : Set ℤ, ∀ c ∈ s, ∀ d ∈ (Set.univ : Set ℤ), c + d ∈ (Set.univ : Set ℤ) := by
    intros; trivial
  have e : brLl (0, v, -trC {0} v, u) (0, v', -trC {0} v', u') =
      (0, 0, 0, trunc (Set.Iic 0) (omL v v' - omL (trC {0} v) (trC {0} v'))) := by
    simp [brLl_apply, brL_eq]
  rw [e]
  refine ⟨rfl, Submodule.zero_mem _, by simp, ?_⟩
  refine trunc_mem_wt (s := Set.univ) (by simp) (Submodule.sub_mem _ ?_ ?_)
  · exact om_mem_wt (a1 _) h2 (wtC_mono (Set.subset_univ _) h2')
  · exact om_mem_wt (a1 _) (trC_mem_wtC (s'' := Set.univ) (by simp) h2)
      (trC_mem_wtC (s'' := Set.univ) (by simp) h2')

lemma QL.par {x : Amb g p q} (hx : QL S p q x) : QL S p q (parl x) :=
  ⟨hx.b, Submodule.neg_mem _ hx.v, by rw [parl_eq]; simp [hx.h], hx.u⟩

lemma PL.par {s : Set ℤ} {x : Amb g p q} (hx : PL S p q s x) : PL S p q s (parl x) :=
  ⟨hx.b, Submodule.neg_mem _ hx.v, by rw [parl_eq]; simp [hx.h], hx.u⟩

lemma QL.add {x y : Amb g p q} (hx : QL S p q x) (hy : QL S p q y) : QL S p q (x + y) := by
  rw [← mem_negL] at *; exact Submodule.add_mem _ hx hy

lemma negE_br {x y : Amb g p q × Amb g p q} (hx : x ∈ negE S p q) (hy : y ∈ negE S p q) :
    brEl x y ∈ negE S p q := by
  rw [mem_negE] at *
  exact ⟨QL_br hx.1 hy.1, (QL_br hx.2 hy.1).add (QL_br hx.1.par hy.2)⟩

variable (k : LinearMap.BilinForm ℂ g)

lemma kap_t0 {s : Set ℤ} (hs : ∀ c ∈ s, c ≠ 0 → -c ∉ s) {z z' : Loop g} (hz : z ∈ sup s)
    (hz' : z' ∈ sup s) : kap k (trunc {0} z) (trunc {0} z') = kap k z z' := by
  classical
  have h1 : trunc {0} z ∈ sup {0} := by
    intro c hc; rw [coef_trunc, if_neg hc]
  rw [kap_trunc_right k (by intro c hc; simpa using hc) _ h1]
  have h2 : z - trunc {0} z ∈ sup (s \ {0}) := sub_trunc_mem (s'' := s \ {0}) (fun c hc h => ⟨hc, h⟩) hz
  have h3 := kap_eq_zero k (fun c hc => hs c hc.1 hc.2) h2 hz'
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
  exact h3.symm

lemma Om_t0 {s : Set ℤ} (hs : ∀ c ∈ s, c ≠ 0 → -c ∉ s) {v v' : CLoop g p q} (hv : supC s v)
    (hv' : supC s v') : OmL k (trC {0} v) (trC {0} v') = OmL k v v' := by
  rw [OmL_apply, OmL_apply, Om, Om]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [trC_apply, trC_apply, kap_t0 k hs (hv m) (hv' _)]

lemma isoPL {s s' : Set ℤ} {x y : Amb g p q} (hx : PL S p q s x) (hy : PL S p q s' y) :
    pairLl k x y = 0 := by
  rw [pairLl_eq, hx.u, hy.u, hx.h, hy.h, Om_t0 k (s := Set.Ici 0) _ (wtC_sup hx.v) (wtC_sup hy.v)]
  · simp
  · intro c hc h; simp only [Set.mem_Ici] at *; omega

lemma isoQL {x y : Amb g p q} (hx : QL S p q x) (hy : QL S p q y) :
    pairLl k x y = 0 := by
  rw [pairLl_eq, hx.b, hy.b, hx.h, hy.h, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
    Om_t0 k (s := Set.Iic 0) _ (wtC_sup hx.v) (wtC_sup hy.v)]
  · simp
  · intro c hc h; simp only [Set.mem_Iic] at *; omega

lemma isoP {x y : Amb g p q × Amb g p q} (hx : x ∈ posE S p q) (hy : y ∈ posE S p q) :
    pairEl k x y = 0 := by
  rw [mem_posE] at *
  rw [pairEl_eq, isoPL k hx.2 hy.1, isoPL k hx.1.par hy.2, add_zero]

lemma isoQ {x y : Amb g p q × Amb g p q} (hx : x ∈ negE S p q) (hy : y ∈ negE S p q) :
    pairEl k x y = 0 := by
  rw [mem_negE] at *
  rw [pairEl_eq, isoQL k hx.2 hy.1, isoQL k hx.1.par hy.2, add_zero]

/-! stability under the degree projections -/

lemma PL.zero {s : Set ℤ} : PL S p q s (0 : Amb g p q) :=
  ⟨Submodule.zero_mem _, Submodule.zero_mem _, by simp, rfl⟩

lemma QL.zero : QL S p q (0 : Amb g p q) :=
  ⟨rfl, Submodule.zero_mem _, by simp, Submodule.zero_mem _⟩

lemma PL.pr {s : Set ℤ} {x : Amb g p q} (hx : PL S p q s x) (i : ℤ) : PL S p q s (prL i x) := by
  rcases prL_cases i x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h]
  · exact ⟨hx.b, Submodule.zero_mem _, by simp, rfl⟩
  · exact ⟨Submodule.zero_mem _, hx.v, hx.h, rfl⟩
  · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _, by simp, hx.u⟩
  · exact PL.zero

lemma QL.pr {x : Amb g p q} (hx : QL S p q x) (i : ℤ) : QL S p q (prL i x) := by
  rcases prL_cases i x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h]
  · exact ⟨hx.b, Submodule.zero_mem _, by simp, Submodule.zero_mem _⟩
  · exact ⟨rfl, hx.v, hx.h, Submodule.zero_mem _⟩
  · exact ⟨rfl, Submodule.zero_mem _, by simp, hx.u⟩
  · exact QL.zero

lemma ML.pr {s : Set ℤ} {x : Amb g p q} (hx : ML S p q s x) (i : ℤ) : ML S p q s (prL i x) := by
  have z0 : ∀ (t : ℂ) (s : Set ℤ), (0 : Loop g) ∈ wt S p q t s := fun _ _ => Submodule.zero_mem _
  have zC : ∀ (s : Set ℤ), (0 : CLoop g p q) ∈ wtC S p q s := fun _ => Submodule.zero_mem _
  rcases prL_cases i x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h]
  · exact ⟨hx.b, zC _, zC _, z0 _ _⟩
  · exact ⟨z0 _ _, hx.v, hx.h, z0 _ _⟩
  · exact ⟨z0 _ _, zC _, zC _, hx.u⟩
  · exact ML.zero

lemma ideal_pr {x : Amb g p q × Amb g p q} (hx : x ∈ ideal0 S p q) (i : ℤ) :
    prE i x ∈ ideal0 S p q := by
  obtain ⟨u, hu, rfl⟩ := mem_ideal0.1 hx
  rw [prE_eq]
  rcases prL_cases i ((0, 0, 0, u) : Amb g p q) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h
  · rw [h, map_zero]; exact mem_ideal0.2 ⟨0, Submodule.zero_mem _, rfl⟩
  · rw [h, map_zero]; exact mem_ideal0.2 ⟨0, Submodule.zero_mem _, rfl⟩
  · rw [h, map_zero]; exact mem_ideal0.2 ⟨u, hu, rfl⟩
  · rw [h, map_zero]; exact mem_ideal0.2 ⟨0, Submodule.zero_mem _, rfl⟩

lemma PQ_zero {s : Set ℤ} {x : Amb g p q} (hx : PL S p q s x) (hy : QL S p q x) : x = 0 := by
  have h1 : trC {0} x.2.1 = 0 := by
    have h2 := hx.h.symm.trans hy.h
    have h3 : (2 : ℂ) • trC {0} x.2.1 = 0 := by
      rw [two_smul]; nth_rw 1 [h2]; simp
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  have h2 : supC {0} x.2.1 := fun m c hc => by
    by_cases h : 0 ≤ c
    · refine wtC_sup hy.v m c ?_
      intro h'; apply hc; simp only [Set.mem_Iic, Set.mem_singleton_iff] at *; omega
    · exact wtC_sup hx.v m c h
  have h3 : x.2.1 = 0 := by rw [← trC_self h2, h1]
  refine Prod.ext hy.b (Prod.ext h3 (Prod.ext ?_ hx.u))
  show x.2.2.1 = 0
  rw [hx.h, h1]

lemma ideal_le_neg {x : Amb g p q × Amb g p q} (hx : x ∈ ideal0 S p q) : x ∈ negE S p q := by
  obtain ⟨u, hu, rfl⟩ := mem_ideal0.1 hx
  exact mem_negE.2 ⟨⟨rfl, Submodule.zero_mem _, by simp, wt_mono (by simp) hu⟩, QL.zero⟩

lemma emb_deg {i : ℤ} {x : (Loop g × CLoop g p q) × (Loop g × CLoop g p q)}
    (hx : x ∈ degT g p q i) : emb x ∈ degE g p q i := by
  obtain ⟨⟨b, v⟩, ⟨b', v'⟩⟩ := x
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
  simp only [SetLike.mem_coe] at h1 h2 h3 h4
  have e2 : ∀ (c : Prop) [Decidable c] (w : CLoop g p q),
      w ∈ (if c then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)) →
      trC {0} w ∈ (if c then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)) := by
    intro c _ w hw
    split_ifs at hw ⊢
    · trivial
    · rw [Submodule.mem_bot] at *; rw [hw, map_zero]
  have i1 : (i - 1 = 0) = (i = 1) := by simp [sub_eq_zero]
  have i2 : (i - 1 = 1) = (i = 2) := by
    apply propext; constructor <;> intro h <;> omega
  refine ⟨⟨h1, h2, e2 _ _ h2, Submodule.zero_mem _⟩, ?_⟩
  refine ⟨?_, ?_, ?_, Submodule.zero_mem _⟩
  · have : b' ∈ (if i - 1 = 0 then ⊤ else ⊥ : Submodule ℂ (Loop g)) := by simpa only [i1] using h3
    exact this
  · have : v' ∈ (if i - 1 = 1 then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)) := by
      simpa only [i2] using h4
    exact this
  · have : trC {0} v' ∈ (if i - 1 = 1 then ⊤ else ⊥ : Submodule ℂ (CLoop g p q)) := by
      simpa only [i2] using e2 _ _ h4
    exact this

lemma prE_mem (i : ℤ) (x : Amb g p q × Amb g p q) : prE i x ∈ degE g p q i :=
  mem_degE.2 ⟨prL_mem i x.1, prL_mem (i - 1) x.2⟩

lemma prE_self (i : ℤ) (x : Amb g p q × Amb g p q) (hx : x ∈ degE g p q i) : prE i x = x := by
  rw [mem_degE] at hx
  rw [prE_eq, prL_self hx.1, prL_self hx.2]

lemma prE_ne (i j : ℤ) (hij : j ≠ i) (x : Amb g p q × Amb g p q) (hx : x ∈ degE g p q j) :
    prE i x = 0 := by
  rw [mem_degE] at hx
  rw [prE_eq, prL_ne hij hx.1, prL_ne (by omega) hx.2]; rfl

end OMA962

set_option maxRecDepth 8000 in
open OMA.S_arxiv_2301_00962_c2 OMA962 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00962_c2.main := by
  intro g _ _ _ k hsymm hnd hinv S hS p q hp hpq hcop
  have hI : (Set.Ici 0 : Set ℤ) ⊆ Set.Ici 0 := le_rfl
  refine ⟨?_, red_finite hp (by omega), ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [SetLike.mem_coe, mem_algL] at h1 h2
    exact ⟨fun h => E_nondeg k hnd hinv hS hcop h1 h2 h, fun h y hy => ideal_pair_left k h hy⟩
  have hPM : posE S p q ≤ coiso S p q := le_sup_left
  have hQM : negE S p q ≤ coiso S p q := le_sup_right
  have hPQ : ∀ x ∈ posE S p q, x ∈ negE S p q → x = 0 := by
    intro x hx hy
    rw [mem_posE] at hx
    rw [mem_negE] at hy
    exact Prod.ext (PQ_zero hx.1 hy.1) (PQ_zero hx.2 hy.2)
  have inl : ∀ x ∈ coiso S p q, InL x.1 ∧ InL x.2 := by
    intro x hx
    rw [mem_coiso] at hx
    exact ⟨hx.1.inL hI, hx.2.inL Ioi_sub⟩
  obtain ⟨br, B, hbr, hB, hM⟩ := reduction 3 (degE g p q) prE {0, 1, 2, 3} brEl (pairEl k)
    (coiso S p q) (ideal0 S p q) (posE S p q) (negE S p q)
    prE_mem prE_self prE_ne
    prE_sum
    (fun i x hx => by rw [mem_coiso] at *; exact ⟨hx.1.pr i, hx.2.pr _⟩)
    (fun i x hx => ideal_pr hx i)
    (fun i x hx => by rw [mem_posE] at *; exact ⟨hx.1.pr i, hx.2.pr _⟩)
    (fun i x hx => by rw [mem_negE] at *; exact ⟨hx.1.pr i, hx.2.pr _⟩)
    hPM hQM
    (fun x hx => by
      obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.1 hx
      exact ⟨a, ha, b, hb, h.symm⟩)
    (fun x hx => ideal_le_neg hx) hPQ
    (fun x hx y hy => coiso_br hx hy)
    (fun x hx y hy => ideal_br_left hx hy)
    (fun x hx y hy => ideal_br_right hy hx)
    (fun x hx y hy => posE_br hx hy) (fun x hx y hy => negE_br hx hy)
    (fun i j x hx y hy => degbrE hx hy)
    (fun i j x hx y hy => skewE hx hy)
    (fun i j l x hx y hy z hz hx' hy' hz' => jacobiE hx hy hz (inl x hx').1 (inl x hx').2
      (inl y hy').1 (inl y hy').2 (inl z hz').1 (inl z hz').2)
    (fun i j hij x hx y hy => pdegE k hij hx hy)
    (fun i j x hx y hy => symmE k hsymm hx hy)
    (fun x hx y hy z hz => invE k hsymm hinv (inl x hx).1 (inl x hx).2 (inl z hz).1 (inl z hz).2)
    (fun x hx h => by
      have hx' := mem_coiso.1 hx
      exact E_nondeg k hnd hinv hS hcop hx'.1 (hx'.2.mono Ioi_sub) h)
    (fun x hx y hy => ideal_pair_left k hx hy)
    (fun x hx y hy => ideal_pair_right k hy hx)
    (fun x hx y hy => isoP k hx hy) (fun x hx y hy => isoQ k hx hy)
  have hemb : ∀ x ∈ tangent S p q, emb x ∈ posE S p q := fun x hx => ⟨x, hx, rfl⟩
  let φ : ↥(tangent S p q) →ₗ[ℂ] Red S p q :=
    cls S p q ∘ₗ (emb.restrict (fun x hx => hPM (hemb x hx)))
  have hφ : ∀ x : ↥(tangent S p q), φ x = cls S p q ⟨emb x.1, hPM (hemb _ x.2)⟩ := fun _ => rfl
  refine ⟨br, B, φ, fun x y => ⟨coiso_br x.2 y.2, hbr x y⟩, hB, hM, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hφ] at hx
    have h1 : emb x.1 ∈ ideal0 S p q := (Submodule.Quotient.mk_eq_zero ((ideal0 S p q).submoduleOf (coiso S p q))).1 hx
    have h2 := hPQ _ (hemb _ x.2) (ideal_le_neg h1)
    ext1
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact congrArg (fun z => z.1.1) h2
    · exact congrArg (fun z => z.1.2.1) h2
    · exact congrArg (fun z => z.2.1) h2
    · exact congrArg (fun z => z.2.2.1) h2
  · ext d
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hemb _ x.2, rfl⟩
    · rintro ⟨⟨_, _⟩, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  · intro x
    exact ⟨hPM (hemb _ x.2), rfl⟩
  · intro i x hx
    exact ⟨⟨emb x.1, hPM (hemb _ x.2)⟩, emb_deg hx, rfl⟩
  · intro x y
    refine ⟨tangent_br x.2 y.2, ?_⟩
    have h1 := hbr ⟨emb x.1, hPM (hemb _ x.2)⟩ ⟨emb y.1, hPM (hemb _ y.2)⟩
    have h2 : (⟨brEl (emb x.1) (emb y.1), coiso_br (hPM (hemb _ x.2)) (hPM (hemb _ y.2))⟩ :
        ↥(coiso S p q)) = ⟨emb (brT x.1 y.1), hPM (hemb _ (tangent_br x.2 y.2))⟩ :=
      Subtype.ext (emb_br x.2 y.2)
    exact (h1.trans (congrArg (cls S p q) h2)).symm
