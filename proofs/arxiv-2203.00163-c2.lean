import OMAStatements.S_arxiv_2203_00163_c2
import Mathlib

namespace Coorb
open Real Filter Topology Set OMA.S_arxiv_2203_00163_c2

noncomputable def Phi (s q : ℝ) : ℝ :=
  q / 2 + if s = 2 then -(Real.log q) / 2 else q ^ (1 - s / 2) / (s - 2)

lemma Phi_deriv {s q : ℝ} (hq : 0 < q) :
    HasDerivAt (Phi s) ((1 - q ^ (-(s / 2))) / 2) q := by
  unfold Phi
  by_cases h : s = 2
  · subst h
    simp only [if_true]
    have h1 := ((hasDerivAt_id q).div_const 2).add ((Real.hasDerivAt_log hq.ne').neg.div_const 2)
    refine h1.congr_deriv ?_
    have : -((2:ℝ) / 2) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]; ring
  · simp only [h, if_false]
    have h2 : s - 2 ≠ 0 := sub_ne_zero.mpr h
    have h1 := ((hasDerivAt_id q).div_const 2).add
      ((Real.hasDerivAt_rpow_const (p := 1 - s / 2) (Or.inl hq.ne')).div_const (s - 2))
    refine h1.congr_deriv ?_
    have : 1 - s / 2 - 1 = -(s / 2) := by ring
    rw [this]; field_simp; ring

lemma Phi_nonneg {s q : ℝ} (hs : 2 ≤ s) (hq : 0 < q) : 0 ≤ Phi s q := by
  unfold Phi
  split_ifs with h
  · have := Real.log_le_sub_one_of_pos hq; linarith
  · have : 0 < s - 2 := by rcases lt_or_eq_of_le hs with h' | h'; linarith; exact absurd h'.symm h
    positivity

lemma Phi_tendsto {s : ℝ} (hs : 2 ≤ s) : Tendsto (Phi s) (𝓝[>] 0) atTop := by
  unfold Phi
  have h0 : Tendsto (fun q : ℝ => q / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => q / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
    simpa using this.mono_left nhdsWithin_le_nhds
  refine h0.add_atTop ?_
  by_cases h : s = 2
  · simp only [h, if_true]
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const (by norm_num)
  · have : 0 < s - 2 := by rcases lt_or_eq_of_le hs with h' | h'; linarith; exact absurd h'.symm h
    simp only [h, if_false]
    exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).atTop_div_const this

noncomputable def qq (t : ℝ) : ℝ := 2 - 2 * Real.cos t

lemma qq_pos {d : ℝ} (h0 : 0 < d) (h1 : d < 2 * π) : 0 < qq d := by
  unfold qq
  have : Real.cos d ≠ 1 := by
    intro h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).1 h
    linarith
  have := lt_of_le_of_ne (Real.cos_le_one d) this
  linarith

lemma qq_neg (d : ℝ) : qq (-d) = qq d := by simp [qq]

lemma inter_neg (s t : ℝ) : interaction s (-t) = -interaction s t := by
  simp [interaction]

lemma Phi_qq_deriv {s t : ℝ} (ht : 0 < qq t) :
    HasDerivAt (fun x => Phi s (qq x)) (-interaction s t) t := by
  have h1 : HasDerivAt qq (2 * Real.sin t) t := by
    unfold qq
    refine (((Real.hasDerivAt_cos t).const_mul 2).const_sub 2).congr_deriv (by ring)
  refine ((Phi_deriv ht).comp t h1).congr_deriv ?_
  unfold interaction
  have : Real.sqrt (2 - 2 * Real.cos t) ^ s = qq t ^ (s / 2) := by
    change Real.sqrt (qq t) ^ s = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
  rw [this, Real.rpow_neg ht.le]; ring

def KK (N : ℕ) (δ : ℝ) : Set (Fin N → ℝ) :=
  {θ | (∀ i, θ i.rev = -θ i) ∧ ∀ i j, i < j → δ ≤ θ j - θ i ∧ θ j - θ i ≤ 2 * π - δ}

noncomputable def EE {N : ℕ} (s : ℝ) (μ θ : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else μ i * μ j * Phi s (qq (θ i - θ j))

lemma KK_qq {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {θ : Fin N → ℝ} (h : θ ∈ KK N δ) {i j : Fin N}
    (hij : i ≠ j) : 0 < qq (θ i - θ j) := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · have := h.2 i j h'
    rw [← qq_neg]; apply qq_pos <;> linarith
  · have := h.2 j i h'
    apply qq_pos <;> linarith

lemma rev_ne {N : ℕ} (hN : Even N) (i : Fin N) : i.rev ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  obtain ⟨k, hk⟩ := hN
  have := i.2
  omega

lemma KK_bound {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {θ : Fin N → ℝ} (hN : Even N) (h : θ ∈ KK N δ)
    (i : Fin N) : |θ i| < π := by
  rw [abs_lt]
  rcases lt_or_gt_of_ne (rev_ne hN i) with h' | h'
  · have := h.2 _ _ h'; rw [h.1] at this; constructor <;> linarith
  · have := h.2 _ _ h'; rw [h.1] at this; constructor <;> linarith

lemma KK_compact {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hN : Even N) : IsCompact (KK N δ) := by
  have hc : IsClosed (KK N δ) := by
    have : KK N δ = (⋂ i, {θ : Fin N → ℝ | θ i.rev = -θ i}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {θ : Fin N → ℝ | δ ≤ θ j - θ i ∧ θ j - θ i ≤ 2 * π - δ} := by
      ext θ; simp [KK]
    rw [this]
    refine (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        IsClosed.and (isClosed_le continuous_const (by fun_prop))
          (isClosed_le (by fun_prop) continuous_const))
  refine (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (a := -π) (b := π))).of_isClosed_subset hc ?_
  intro θ hθ i _
  have := abs_lt.1 (KK_bound hδ hN hθ i)
  exact ⟨this.1.le, this.2.le⟩

lemma EE_cont {N : ℕ} {δ s : ℝ} (hδ : 0 < δ) (μ : Fin N → ℝ) : ContinuousOn (EE s μ) (KK N δ) := by
  unfold EE
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [hij, if_true]; exact continuousOn_const
  · simp only [hij, if_false]
    refine continuousOn_const.mul ?_
    intro θ hθ
    have h1 := (Phi_qq_deriv (s := s) (KK_qq hδ hθ hij)).continuousAt
    exact (ContinuousAt.comp (f := fun θ : Fin N → ℝ => θ i - θ j)
      (g := fun x => Phi s (qq x)) h1 (by fun_prop)).continuousWithinAt

lemma EE_ge {N : ℕ} {δ s : ℝ} (hδ : 0 < δ) (hs : 2 ≤ s) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i)
    {θ : Fin N → ℝ} (hθ : θ ∈ KK N δ) {i j : Fin N} (hij : i ≠ j) :
    μ i * μ j * Phi s (qq (θ i - θ j)) ≤ EE s μ θ := by
  have hn : ∀ i j, 0 ≤ if i = j then 0 else μ i * μ j * Phi s (qq (θ i - θ j)) := by
    intro i j
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (mul_pos (hμ i) (hμ j)).le (Phi_nonneg hs (KK_qq hδ hθ h))
  have h1 := Finset.single_le_sum (f := fun j => if i = j then 0 else μ i * μ j * Phi s (qq (θ i - θ j)))
    (fun j _ => hn i j) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum
    (f := fun i => ∑ j, if i = j then 0 else μ i * μ j * Phi s (qq (θ i - θ j)))
    (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i)
  simp only [hij, if_false] at h1
  exact h1.trans h2

lemma force_rev {N : ℕ} {s : ℝ} {μ θ : Fin N → ℝ} (h1 : ∀ i, θ i.rev = -θ i)
    (h2 : ∀ i, μ i.rev = μ i) (i : Fin N) :
    ∑ j, interaction s (θ i.rev - θ j) * μ j = -∑ j, interaction s (θ i - θ j) * μ j := by
  rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, h1, h1, h2, ← neg_mul, ← inter_neg]
  congr 2; ring

theorem exists_eq (N : ℕ) (hN4 : 4 ≤ N) (hN : Even N) (s : ℝ) (hs : 2 ≤ s) (μ : Fin N → ℝ)
    (hμ : ∀ i, 0 < μ i) (hμr : ∀ i, μ i.rev = μ i) :
    ∃ θ : Fin N → ℝ, ∃ δ > 0, θ ∈ KK N δ ∧ IsRelativeEquilibrium s θ μ := by
  have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set θ0 : Fin N → ℝ := fun i => (2 * (i:ℝ) + 1 - N) * (π / N) with hθ0
  have hgap : ∀ i j : Fin N, i < j → 2 * π / N ≤ θ0 j - θ0 i ∧ θ0 j - θ0 i ≤ 2 * π - 2 * π / N := by
    intro i j hij
    have e : θ0 j - θ0 i = ((j:ℝ) - i) * (2 * π / N) := by simp only [hθ0]; ring
    have h1 : (1:ℝ) ≤ (j:ℝ) - i := by
      have : (i:ℕ) + 1 ≤ j := hij
      have : ((i:ℕ):ℝ) + 1 ≤ ((j:ℕ):ℝ) := by exact_mod_cast this
      linarith
    have h2 : (j:ℝ) - i ≤ N - 1 := by
      have : (j:ℕ) + 1 ≤ N := j.2
      have : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast this
      have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
      linarith
    have hp : 0 < 2 * π / N := by positivity
    have e2 : 2 * π - 2 * π / N = (N - 1) * (2 * π / N) := by field_simp
    rw [e, e2]
    constructor <;> nlinarith
  have hrev0 : ∀ i, θ0 i.rev = -θ0 i := by
    intro i
    simp only [hθ0, Fin.val_rev]
    have : (i:ℕ) + 1 ≤ N := i.2
    push_cast [Nat.cast_sub this]; ring
  -- choose δ
  have hqt : Tendsto qq (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous qq := by unfold qq; fun_prop
      have h := this.tendsto 0
      simp only [qq, Real.cos_zero] at h
      norm_num at h
      exact (h.mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 2 * π by positivity)] with x hx
      exact qq_pos hx.1 hx.2
  have hΦt := (Phi_tendsto hs).comp hqt
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j : Fin N, EE s μ θ0 < μ i * μ j * Phi s (qq δ) := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (hΦt.const_mul_atTop (mul_pos (hμ i) (hμ j))).eventually_gt_atTop _
  obtain ⟨δ, hδE, hδ0, hδ1⟩ := (hall.and (Ioo_mem_nhdsGT
    (show (0:ℝ) < 2 * π / N by positivity))).exists
  have hmem0 : θ0 ∈ KK N δ := ⟨hrev0, fun i j hij => by
    have := hgap i j hij; constructor <;> linarith⟩
  obtain ⟨θ, hθ, hmin⟩ := (KK_compact hδ0 hN).exists_isMinOn ⟨θ0, hmem0⟩ (EE_cont hδ0 (s := s) μ)
  have hstrict : ∀ i j : Fin N, i < j → δ < θ j - θ i ∧ θ j - θ i < 2 * π - δ := by
    intro i j hij
    have h1 := hθ.2 i j hij
    have h2 := EE_ge hδ0 hs hμ hθ hij.ne'
    have h3 : EE s μ θ ≤ EE s μ θ0 := hmin hmem0
    have h4 := hδE j i
    constructor
    · refine lt_of_le_of_ne h1.1 fun h => ?_
      rw [← h] at h2; linarith
    · refine lt_of_le_of_ne h1.2 fun h => ?_
      have : qq (θ j - θ i) = qq δ := by rw [h]; simp [qq]
      rw [this] at h2; linarith
  refine ⟨θ, δ, hδ0, hθ, fun a => ?_⟩
  set v : Fin N → ℝ := Pi.single a 1 - Pi.single a.rev 1 with hv
  have hvr : ∀ i, v i.rev = -v i := by
    intro i
    simp only [hv, Pi.sub_apply, Pi.single_apply]
    have e1 : (i.rev = a) ↔ (i = a.rev) := by rw [Fin.rev_eq_iff]
    have e2 : (i.rev = a.rev) ↔ (i = a) := Fin.rev_inj
    simp only [e1, e2]; ring
  have hloc : ∀ᶠ h in 𝓝 (0:ℝ), (fun i => θ i + h * v i) ∈ KK N δ := by
    have h1 : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i j : Fin N, i < j →
        δ < (θ j + h * v j) - (θ i + h * v i) ∧ (θ j + h * v j) - (θ i + h * v i) < 2 * π - δ := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      by_cases hij : i < j
      · have hc : Continuous fun h : ℝ => (θ j + h * v j) - (θ i + h * v i) := by fun_prop
        have h0 := hstrict i j hij
        have := hc.continuousAt (x := 0) |>.preimage_mem_nhds
          (Ioo_mem_nhds (by simpa using h0.1) (by simpa using h0.2))
        filter_upwards [this] with h hh _ using hh
      · exact Eventually.of_forall fun _ h => absurd h hij
    filter_upwards [h1] with h hh
    refine ⟨fun i => ?_, fun i j hij => ⟨(hh i j hij).1.le, (hh i j hij).2.le⟩⟩
    simp only [hvr, hθ.1]; ring
  have hlm : IsLocalMin (fun h : ℝ => EE s μ (fun i => θ i + h * v i)) 0 := by
    filter_upwards [hloc] with h hh
    have := hmin hh
    simpa using this
  have hder : HasDerivAt (fun h : ℝ => EE s μ (fun i => θ i + h * v i))
      (∑ i, ∑ j, μ i * μ j * (-interaction s (θ i - θ j) * (v i - v j))) 0 := by
    unfold EE
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hasDerivAt_const]
    · simp only [hij, if_false]
      refine HasDerivAt.const_mul _ ?_
      have hl : HasDerivAt (fun h : ℝ => (θ i + h * v i) - (θ j + h * v j)) (v i - v j) 0 := by
        have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (θ i)
        have h2 := ((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (θ j)
        simpa using h1.fun_sub h2
      have hp := Phi_qq_deriv (s := s) (KK_qq hδ0 hθ hij)
      have hp' : HasDerivAt (fun x => Phi s (qq x)) (-interaction s (θ i - θ j))
          ((θ i + 0 * v i) - (θ j + 0 * v j)) := by simpa using hp
      exact hp'.comp (0:ℝ) hl
  have hz := hlm.hasDerivAt_eq_zero hder
  set F : Fin N → ℝ := fun i => ∑ j, interaction s (θ i - θ j) * μ j with hF
  have hsum : ∑ i, ∑ j, μ i * μ j * (-interaction s (θ i - θ j) * (v i - v j))
      = -2 * ∑ i, v i * (μ i * F i) := by
    have e1 : ∑ i, ∑ j, μ i * μ j * (-interaction s (θ i - θ j) * (v i - v j))
        = ∑ i, ∑ j, -(v i * (μ i * (interaction s (θ i - θ j) * μ j)))
          + ∑ i, ∑ j, μ i * μ j * interaction s (θ i - θ j) * v j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, μ i * μ j * interaction s (θ i - θ j) * v j
        = ∑ i, ∑ j, -(v i * (μ i * (interaction s (θ i - θ j) * μ j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_sub (θ i) (θ j), inter_neg]; ring
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hFr : F a.rev = -F a := force_rev hθ.1 hμr a
  have hvs : ∑ i, v i * (μ i * F i) = μ a * F a - μ a.rev * F a.rev := by
    simp [hv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  rw [hsum, hvs, hFr, hμr] at hz
  have : μ a * F a = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (hμ a).ne'

/-- antisymmetric kernel vector -/
theorem exists_anti (N : ℕ) (hN4 : 4 ≤ N) (hN : Even N) (s : ℝ) (θ μ : Fin N → ℝ)
    (hθ : ∀ i, θ i.rev = -θ i) (hμ : ∀ i, 0 < μ i) (hμr : ∀ i, μ i.rev = μ i)
    (he : IsRelativeEquilibrium s θ μ) :
    ∃ a : Fin N → ℝ, a ≠ 0 ∧ (∀ i, a i.rev = -a i) ∧ IsRelativeEquilibrium s θ a := by
  by_contra hcon
  push Not at hcon
  let AS : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {a | ∀ i, a i.rev = -a i}
      add_mem' := fun {a b} ha hb i => by simp [ha i, hb i]; ring
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by simp [ha i] }
  let ε : Fin N → ℝ := fun i => if i < i.rev then 1 else -1
  have hε : ∀ i, ε i.rev = -ε i := by
    intro i
    simp only [ε, Fin.rev_rev]
    rcases lt_or_gt_of_ne (rev_ne hN i) with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]; try norm_num
    · rw [if_pos h, if_neg (not_lt.2 h.le)]; try norm_num
  have hε0 : ∀ i, ε i ≠ 0 := by intro i; simp only [ε]; split_ifs <;> norm_num
  have hanti : ∀ a ∈ AS, ∀ i, ∑ j, interaction s (θ i.rev - θ j) * a j
      = ∑ j, interaction s (θ i - θ j) * a j := by
    intro a ha i
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.revPerm_apply, hθ, hθ, ha j, mul_neg, ← neg_mul, ← inter_neg]
    congr 2; ring
  let T : AS →ₗ[ℝ] AS :=
    { toFun := fun a => ⟨fun i => ε i * ∑ j, interaction s (θ i - θ j) * a.1 j, fun i => by
        simp only [hanti a.1 a.2 i, hε]; ring⟩
      map_add' := fun a b => by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext i; simp [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra h0
    refine hcon a.1 (fun h => h0 (Subtype.ext h)) a.2 fun i => ?_
    have := congrFun (congrArg Subtype.val ha) i
    exact (mul_eq_zero.1 this).resolve_left (hε0 i)
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj)
    ⟨fun i => ε i * μ i, fun i => by simp only [hμr, hε]; ring⟩
  have hA : ∀ i, ∑ j, interaction s (θ i - θ j) * a.1 j = μ i := by
    intro i
    have := congrFun (congrArg Subtype.val ha) i
    exact mul_left_cancel₀ (hε0 i) this
  have h1 : ∑ i, μ i * μ i = 0 := by
    calc ∑ i, μ i * μ i = ∑ i, μ i * ∑ j, interaction s (θ i - θ j) * a.1 j := by simp only [hA]
      _ = ∑ i, ∑ j, μ i * (interaction s (θ i - θ j) * a.1 j) := by simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, μ i * (interaction s (θ i - θ j) * a.1 j) := Finset.sum_comm
      _ = ∑ j, -(a.1 j * ∑ i, interaction s (θ j - θ i) * μ i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← neg_sub (θ i) (θ j), inter_neg]; ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [he j]; simp
  have : 0 < ∑ i, μ i * μ i :=
    Finset.sum_pos (fun i _ => mul_pos (hμ i) (hμ i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  linarith

noncomputable def mu0 (N : ℕ) (i : Fin N) : ℝ := ((min i.val i.rev.val + 1 : ℕ) : ℝ)

lemma int_zero {k : ℤ} {x : ℝ} (h : x = k * (2 * π)) (hx : |x| < 2 * π) : k = 0 := by
  have hp : 0 < 2 * π := by positivity
  rw [h, abs_mul, abs_of_pos hp] at hx
  have : |(k:ℝ)| < 1 := by nlinarith
  have : |k| < 1 := by exact_mod_cast this
  exact Int.abs_lt_one_iff.1 this

end Coorb

open Coorb OMA.S_arxiv_2203_00163_c2 Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_00163_c2.main := by
  intro N hN4 hN s hs
  have hμ1 : ∀ i, 1 ≤ mu0 N i := by
    intro i; unfold mu0; exact_mod_cast Nat.le_add_left 1 _
  have hμ : ∀ i, 0 < mu0 N i := fun i => lt_of_lt_of_le one_pos (hμ1 i)
  have hμr : ∀ i, mu0 N i.rev = mu0 N i := by
    intro i; unfold mu0; rw [Fin.rev_rev, min_comm]
  obtain ⟨θ, δ, hδ, hK, he⟩ := exists_eq N hN4 hN s hs (mu0 N) hμ hμr
  obtain ⟨a, ha0, har, hae⟩ := exists_anti N hN4 hN s θ (mu0 N) hK.1 hμ hμr he
  have hmono : StrictMono θ := fun i j hij => by have := (hK.2 i j hij).1; linarith
  have hb := KK_bound hδ hN hK
  set M : ℝ := ∑ i, |a i| with hM
  have hMi : ∀ i, |a i| ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  set e : ℝ := 1 / (2 * M + 2) with hee
  have he0 : 0 < e := by positivity
  have hea : ∀ i, |e * a i| < 1 / 2 := by
    intro i
    rw [abs_mul, abs_of_pos he0, hee, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [hMi i]
  refine ⟨θ, fun i => mu0 N i + e * a i, hmono, fun i => abs_lt.1 (hb i), hK.1, ?_, ?_, ?_⟩
  · intro i
    have := abs_lt.1 (hea i); have := hμ1 i; linarith
  · intro i
    have h1 := he i; have h2 := hae i
    calc ∑ j, interaction s (θ i - θ j) * (mu0 N j + e * a j)
        = ∑ j, interaction s (θ i - θ j) * mu0 N j + e * ∑ j, interaction s (θ i - θ j) * a j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h1, h2]; ring
  · intro σ hσ hm
    have key : ∀ i, σ i = i ∨ σ i = i.rev := by
      intro i
      have h1 := hm i
      have h2 := abs_lt.1 (hea i); have h3 := abs_lt.1 (hea (σ i))
      simp only [mu0] at h1
      have h4 : min (σ i).val (σ i).rev.val = min i.val i.rev.val := by
        have l1 : ((min (σ i).val (σ i).rev.val + 1 : ℕ) : ℝ) < ((min i.val i.rev.val + 1 : ℕ) : ℝ) + 1 := by
          linarith
        have l2 : ((min i.val i.rev.val + 1 : ℕ) : ℝ) < ((min (σ i).val (σ i).rev.val + 1 : ℕ) : ℝ) + 1 := by
          linarith
        have l1' : min (σ i).val (σ i).rev.val + 1 < (min i.val i.rev.val + 1) + 1 := by exact_mod_cast l1
        have l2' : min i.val i.rev.val + 1 < (min (σ i).val (σ i).rev.val + 1) + 1 := by exact_mod_cast l2
        omega
      simp only [Fin.ext_iff, Fin.val_rev] at h4 ⊢
      have := i.2; have := (σ i).2
      omega
    obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
      by_contra h; push Not at h; exact ha0 (funext h)
    have hfix : σ i0 = i0 := by
      rcases key i0 with h | h
      · exact h
      · exfalso
        have h1 := hm i0
        simp only [h, hμr, har] at h1
        have : e * a i0 = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact he0.ne' h'
        · exact hi0 h'
    obtain ⟨c, hc | hc⟩ := hσ
    · -- rotation
      obtain ⟨k0, hk0⟩ := hc i0
      rw [hfix] at hk0
      ext1 i
      obtain ⟨k, hk⟩ := hc i
      have h1 := abs_lt.1 (hb i); have h2 := abs_lt.1 (hb (σ i))
      have h3 : θ (σ i) - θ i = ((k - k0 : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
      have h4 := int_zero h3 (by rw [abs_lt]; constructor <;> linarith)
      rw [h4] at h3
      have : θ (σ i) = θ i := by simp at h3; linarith
      exact hmono.injective this
    · -- reflection through i0
      exfalso
      obtain ⟨k0, hk0⟩ := hc i0
      rw [hfix] at hk0
      have hno : ∀ i, i ≠ i0 → i ≠ i0.rev → False := by
        intro i hi hir
        have hi' : ∀ j, j ≠ i0 → σ j = j → |θ j - θ i0| = π := by
          intro j hj hjs
          obtain ⟨k, hk⟩ := hc j
          rw [hjs] at hk
          have h1 := abs_lt.1 (hb j); have h2 := abs_lt.1 (hb i0)
          have h3 : 2 * (θ j - θ i0) = ((k - k0 : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
          have h5 : θ j - θ i0 = ((k - k0 : ℤ) : ℝ) * π := by linarith
          have h6 : |((k - k0 : ℤ) : ℝ)| < 2 := by
            have : |θ j - θ i0| < 2 * π := by rw [abs_lt]; constructor <;> linarith
            rw [h5, abs_mul, abs_of_pos pi_pos] at this
            exact lt_of_mul_lt_mul_right this pi_pos.le
          have h7 : |k - k0| < 2 := by exact_mod_cast h6
          have h8 : k - k0 ≠ 0 := by
            intro h; rw [h] at h5
            simp at h5
            exact hj (hmono.injective (by linarith))
          have h9 : |k - k0| = 1 := by
            have := abs_pos.2 h8; omega
          rw [h5, abs_mul, abs_of_pos pi_pos]
          have : |((k - k0 : ℤ) : ℝ)| = 1 := by rw [← Int.cast_abs, h9]; simp
          rw [this, one_mul]
        have hrevfix : σ i0.rev = i0.rev := by
          rcases key i0.rev with h | h
          · exact h
          · rw [Fin.rev_rev] at h
            exact absurd (σ.injective (h.trans hfix.symm)) (rev_ne hN i0)
        have hr := hi' _ (rev_ne hN i0) hrevfix
        rw [hK.1] at hr
        rcases key i with h | h
        · have h2 := hi' i hi h
          have b1 := abs_lt.1 (hb i); have b2 := abs_lt.1 (hb i0)
          have hne : θ i ≠ θ i0.rev := fun h => hir (hmono.injective h)
          rw [hK.1] at hne
          rcases abs_cases (-θ i0 - θ i0) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases abs_cases (θ i - θ i0) with ⟨e2, _⟩ | ⟨e2, _⟩
          · exact hne (by linarith)
          · linarith
          · linarith
          · exact hne (by linarith)
        · -- -θ i = c - θ i + ..
          obtain ⟨k, hk⟩ := hc i
          rw [h, hK.1] at hk
          have h3 : 2 * θ i0 = ((k0 - k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
          have h4 : θ i0 = ((k0 - k : ℤ) : ℝ) * π := by linarith
          have h6 : |((k0 - k : ℤ) : ℝ)| < 1 := by
            have := hb i0
            rw [h4, abs_mul, abs_of_pos pi_pos] at this
            nlinarith [pi_pos]
          have h7 : |k0 - k| < 1 := by exact_mod_cast h6
          rw [Int.abs_lt_one_iff.1 h7] at h4
          simp at h4
          exact rev_ne hN i0 (hmono.injective (by rw [hK.1, h4]; simp))
      -- there is a third index
      obtain ⟨i, hi⟩ : ∃ i : Fin N, i ∉ ({i0, i0.rev} : Finset (Fin N)) := by
        by_contra h; push Not at h
        have h1 : (Finset.univ : Finset (Fin N)) ⊆ {i0, i0.rev} := fun i _ => h i
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_le_two (a := i0) (b := i0.rev)
        simp at h2
        omega
      simp at hi
      exact hno i hi.1 hi.2
