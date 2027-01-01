import OMAStatements.S_mo_254572_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_254572_c2
open scoped Topology

lemma iter_line {n m : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ (m+1 : ℕ) f) (a v : Space n) :
    ∀ k ≤ m+1, ∀ t : ℝ, iteratedDeriv k (fun s : ℝ => f (a + s • v)) t =
      iteratedFDeriv ℝ k f (a + t • v) (fun _ => v) := by
  intro k
  induction k with
  | zero => intro _ t; simp
  | succ k ih =>
    intro hk t
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv k (fun s : ℝ => f (a + s • v)) =
        fun s : ℝ => iteratedFDeriv ℝ k f (a + s • v) (fun _ => v) :=
      funext (ih (by omega))
    rw [h1]
    apply ContDiffAt.deriv_fderiv_add_smul
    exact (hf.of_le (by exact_mod_cast hk)).contDiffAt

lemma taylor_bound {n m : ℕ} {D : Set (Space n)} (hD : Convex ℝ D) {f : Space n → ℝ}
    (hf : ContDiff ℝ (m+1 : ℕ) f) {M : ℝ}
    (hM : ∀ x ∈ D, ‖iteratedFDeriv ℝ (m+1) f x‖ ≤ M) {a x : Space n} (ha : a ∈ D) (hx : x ∈ D) :
    |f x - jet m f a x| ≤ M / (m+1).factorial * ‖x - a‖ ^ (m+1) := by
  have hg : ContDiff ℝ (m+1 : ℕ) (fun s : ℝ => f (a + s • (x - a))) := by
    apply hf.comp
    fun_prop
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m)
    (f := fun s : ℝ => f (a + s • (x - a))) (x₀ := 0) (x := 1) (by norm_num)
    (by exact_mod_cast hg.contDiffOn)
  have hj : taylorWithinEval (fun s : ℝ => f (a + s • (x - a))) m (Set.uIcc 0 1) 0 1
      = jet m f a x := by
    rw [taylor_within_apply, jet]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hg.of_le (by exact_mod_cast hk')).contDiffAt) (by simp), iter_line hf _ _ k hk']
    simp
  rw [hj, iter_line hf _ _ (m+1) le_rfl] at h
  have h2 : f x - jet m f a x = iteratedFDeriv ℝ (m+1) f (a + t • (x - a)) (fun _ => x - a)
      / (m+1).factorial := by
    simpa using h
  have ht' : 0 < t ∧ t < 1 := by simpa [Set.uIoo] using ht
  have hmem : a + t • (x - a) ∈ D := hD.add_smul_sub_mem ha hx ⟨ht'.1.le, ht'.2.le⟩
  have h3 := (iteratedFDeriv ℝ (m+1) f (a + t • (x - a))).le_opNorm (fun _ => x - a)
  rw [h2, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  gcongr
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at h3
  exact h3.trans (by gcongr; exact hM _ hmem)

lemma sum_weight {n q : ℕ} (m : ℕ) (s : Nodes n q) (x : Space n) :
    ∑ i, weight m s i x = 1 := by
  have h : ∑ i, basis s i x ^ (m+1) = 1 - defect m s x := by simp [defect]
  simp only [weight, Finset.sum_add_distrib, ← Finset.sum_mul, h]
  have := mul_neg_geom_sum (defect m s x) (m+1)
  simp [this]

lemma err_eq {n q : ℕ} (m : ℕ) (s : Nodes n q) (f : Space n → ℝ) (c : ℝ) (x : Space n) :
    hermite m s f x - c = ∑ i, weight m s i x * (jet m f (s i) x - c) := by
  simp only [hermite, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight, one_mul]

lemma diff_basis {n q : ℕ} (s : Nodes n q) (i : Fin (q+1)) : Differentiable ℝ (basis s i) := by
  have h : ContDiff ℝ 1 (basis s i) := by
    unfold basis
    apply contDiff_prod
    intro j _
    apply ContDiff.div_const
    apply ContDiff.norm_sq ℝ
    fun_prop
  exact h.differentiable (by simp)

lemma basis_self {n q : ℕ} (s : Nodes n q) (hs : Function.Injective s) (i : Fin (q+1)) :
    basis s i (s i) = 1 := by
  unfold basis
  apply Finset.prod_eq_one
  intro j hj
  have : s i - s j ≠ 0 := sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj) (hs h).symm)
  exact div_self (by positivity)

lemma basis_ne {n q : ℕ} (s : Nodes n q) {i j : Fin (q+1)} (h : j ≠ i) :
    basis s j (s i) = 0 := by
  unfold basis
  apply Finset.prod_eq_zero (i := i) (by simp [h.symm])
  simp

lemma defect_self {n q : ℕ} (m : ℕ) (s : Nodes n q) (hs : Function.Injective s) (i : Fin (q+1)) :
    defect m s (s i) = 0 := by
  unfold defect
  rw [Finset.sum_eq_single i]
  · simp [basis_self s hs]
  · intro j _ hj; simp [basis_ne s hj]
  · simp

lemma diff_defect {n q : ℕ} (m : ℕ) (s : Nodes n q) : Differentiable ℝ (defect m s) := by
  have := diff_basis s
  unfold defect
  fun_prop

lemma bigO_zero {n : ℕ} {g : Space n → ℝ} (hg : Differentiable ℝ g) {a : Space n} (h : g a = 0) :
    g =O[𝓝 a] (fun x => ‖x - a‖) := by
  have := (hg a).isBigO_sub
  simpa [h] using this.norm_right

lemma weight_bigO {n q : ℕ} (m : ℕ) (s : Nodes n q) (hs : Function.Injective s)
    {i j : Fin (q+1)} (h : j ≠ i) :
    (weight m s j) =O[𝓝 (s i)] (fun x => ‖x - s i‖ ^ (m+1)) := by
  have hb := (bigO_zero (diff_basis s j) (basis_ne s h)).pow (m+1)
  have hd := (bigO_zero (diff_defect m s) (defect_self m s hs i)).pow (m+1)
  have hc : Continuous (fun x => ∑ k ∈ Finset.range (m+1), defect m s x ^ k) := by
    have := (diff_defect m s).continuous
    fun_prop
  have h1 := hb.mul ((hc.tendsto (s i)).isBigO_one ℝ)
  simp only [mul_one] at h1
  unfold weight
  apply h1.add
  split_ifs
  · exact hd
  · exact Asymptotics.isBigO_zero _ _

lemma cont_jet {n : ℕ} (m : ℕ) (f : Space n → ℝ) (a : Space n) : Continuous (jet m f a) := by
  unfold jet
  apply continuous_finset_sum
  intro k _
  apply continuous_const.mul
  exact (iteratedFDeriv ℝ k f a).cont.comp (by fun_prop)

lemma hermite_bigO {n q : ℕ} (m : ℕ) (s : Nodes n q) (hs : Function.Injective s)
    (f : Space n → ℝ) (i : Fin (q+1)) :
    (fun x => hermite m s f x - jet m f (s i) x)
          =O[𝓝 (s i)] (fun x => ‖x - s i‖ ^ (m+1)) := by
  simp only [err_eq]
  apply Asymptotics.IsBigO.fun_sum
  intro j _
  by_cases h : j = i
  · subst h; simpa using Asymptotics.isBigO_zero _ _
  · have h1 := (weight_bigO m s hs h).mul
      ((((cont_jet m f (s j)).sub (cont_jet m f (s i))).tendsto (s i)).isBigO_one ℝ)
    simpa using h1

lemma cont_cost {n q : ℕ} (m : ℕ) (A : Set (Nodes n q)) (hA : ∀ s ∈ A, Function.Injective s) :
    Continuous (fun p : A × Space n => cost m p.1.1 p.2) := by
  have hp : ∀ j, Continuous (fun p : A × Space n => p.1.1 j) := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have hb : ∀ i, Continuous (fun p : A × Space n => basis p.1.1 i p.2) := by
    intro i
    unfold basis
    apply continuous_finset_prod
    intro j hj
    apply Continuous.div ((continuous_snd.sub (hp j)).norm.pow 2) (((hp i).sub (hp j)).norm.pow 2)
    intro p
    have : p.1.1 i - p.1.1 j ≠ 0 :=
      sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj) (hA _ p.1.2 h).symm)
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 this)
  have hd : Continuous (fun p : A × Space n => defect m p.1.1 p.2) := by
    unfold defect
    exact continuous_const.sub (continuous_finset_sum _ fun i _ => (hb i).pow _)
  have hw : ∀ i, Continuous (fun p : A × Space n => weight m p.1.1 i p.2) := by
    intro i
    unfold weight
    apply Continuous.add
    · exact ((hb i).pow _).mul (continuous_finset_sum _ fun k _ => hd.pow k)
    · split_ifs
      · exact hd.pow _
      · exact continuous_const
  unfold cost
  exact continuous_finset_sum _ fun i _ =>
    (hw i).abs.mul ((continuous_snd.sub (hp i)).norm.pow _)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_254572_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_254572_c2.main := by
  intro n q m D A hDc hDn hDv hAc hAn hA
  have hc := cont_cost m A (fun s hs => (hA s hs).1)
  have hS := hDc.continuous_sSup (f := fun (s : A) x => cost m s.1 x) hc
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  haveI : Nonempty A := hAn.to_subtype
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := A)) hS.continuousOn
  have hcs : ∀ t : A, ContinuousOn (fun x => cost m t.1 x) D := fun t =>
    (hc.comp (Continuous.prodMk_right t)).continuousOn
  have hR : ∀ x ∈ D, cost m s.1 x ≤ sSup ((fun x => cost m s.1 x) '' D) := fun x hx =>
    le_csSup (hDc.bddAbove_image (hcs s)) (Set.mem_image_of_mem _ hx)
  refine ⟨s.1, s.2, sSup ((fun x => cost m s.1 x) '' D), hR, ?_, ?_⟩
  · intro t ht
    obtain ⟨y, hy, h⟩ := hDc.exists_sSup_image_eq hDn (hcs ⟨t, ht⟩)
    refine ⟨y, hy, ?_⟩
    have := hs (Set.mem_univ (⟨t, ht⟩ : A))
    simp only [Set.mem_setOf_eq] at this
    exact this.trans h.le
  · intro f M hM0 hf hM
    refine ⟨fun i => hermite_bigO m s.1 (hA _ s.2).1 f i, fun x hx => ?_⟩
    rw [abs_sub_comm, err_eq]
    calc |∑ i, weight m s.1 i x * (jet m f (s.1 i) x - f x)|
        ≤ ∑ i, |weight m s.1 i x * (jet m f (s.1 i) x - f x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |weight m s.1 i x| * (M / (m+1).factorial * ‖x - s.1 i‖ ^ (m+1)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_sub_comm (jet m f (s.1 i) x)]
          gcongr
          exact taylor_bound hDv hf hM ((hA _ s.2).2 i) hx
      _ = M / (m+1).factorial * cost m s.1 x := by
          rw [cost, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ _ := by
          gcongr
          exact hR x hx
