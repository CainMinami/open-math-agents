import OMAStatements.S_mo_296246
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A sequential cancellation criterion for Thompson V (MO 296246)

The open input only concerns disjoint finite blocks. The proof below
turns this into *exact* interpolation for every finite family of tests.
There is no uniform bound on the norms of the interpolating multipliers.
-/

namespace OMA.R_mo_296246_R1

open OMA.S_mo_296246 Finset Filter
open scoped Classical Topology

/-- Cancellation on pairwise disjoint blocks.
The Cauchy condition is uniform over the entire Schur unit ball. -/
def H1 : Prop :=
  ∀ (s : ℕ → Finset ↥thompsonV) (w : ℕ → ↥thompsonV → ℂ),
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ φ : ↥thompsonV → ℂ, SchurNormLE φ 1 →
        ‖(∑ g ∈ s m, w m g * φ g) - ∑ g ∈ s n, w n g * φ g‖ < ε) →
    (∀ m n, m < n → Disjoint (s m) (s n)) →
    Tendsto (fun n => ∑ g ∈ s n, w n g) atTop (𝓝 0)

/-- The finite corner test for point masses, allowing repeated labels. -/
def H2 : Prop :=
  ∀ t : ↥thompsonV, SchurNormLE (fun g => if g = t then (1 : ℂ) else 0) 1


theorem point_mass : H2 := by
  intro t
  refine ⟨zero_le_one, ?_⟩
  intro n g A r _ hA x
  let q := fun i => t⁻¹ * g i
  let S := univ.image g ∪ univ.image q
  let z := fun l j => if g j = l then x j else 0
  let y := fun l i => ∑ j, A i j * z l j
  have hy (i : Fin n) :
      (∑ j, (if g i * (g j)⁻¹ = t then (1 : ℂ) else 0) * A i j * x j) =
        y (q i) i := by
    apply sum_congr rfl
    intro j _
    have he : g i * (g j)⁻¹ = t ↔ g j = q i := by
      rw [mul_inv_eq_iff_eq_mul, show q i = t⁻¹ * g i from rfl, eq_inv_mul_iff_mul_eq, eq_comm]
    simp [z, he]
  have hin : ∑ l ∈ S, squaredNorm (z l) = squaredNorm x := by
    unfold squaredNorm
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have hj : g j ∈ S := mem_union_left _ (mem_image_of_mem g (mem_univ j))
    rw [sum_eq_single_of_mem (g j) hj]
    · simp [z]
    · intro l _ hl
      simp [z, Ne.symm hl]
  simp_rw [hy, one_mul]
  calc
    _ ≤ ∑ i, ∑ l ∈ S, ‖y l i‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      exact single_le_sum (f := fun l => ‖y l i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (mem_union_right _ (mem_image_of_mem q (mem_univ i)))
    _ = ∑ l ∈ S, squaredNorm (y l) := sum_comm
    _ ≤ ∑ l ∈ S, r ^ 2 * squaredNorm (z l) := sum_le_sum fun l _ => hA (z l)
    _ = _ := by rw [← mul_sum, hin]


lemma unit_eval (φ : ↥thompsonV → ℂ) (hφ : SchurNormLE φ 1) (t : ↥thompsonV) :
    ‖φ t‖ ≤ 1 := by
  let g : Fin 2 → ↥thompsonV := ![t,1]
  let A : Fin 2 → Fin 2 → ℂ := ![![0,1],![0,0]]
  have hA : MatrixNormLE A 1 := by
    intro x
    simp [squaredNorm, Fin.sum_univ_two, A]
  have h := hφ.2 2 g A 1 zero_le_one hA ![0,1]
  simp [squaredNorm, Fin.sum_univ_two, A, g] at h
  nlinarith [norm_nonneg (φ t)]

/-- An annihilator can be approximated off any prescribed finite set.
Use smaller error before deleting the forbidden coefficients. -/
lemma avoid (hd : H2) (L : (↥thompsonV → ℂ) →ₗ[ℂ] ℂ) (hl : IsPredual L)
    (hz : ∀ t, L (fun g => if g = t then 1 else 0) = 0)
    (F : Finset ↥thompsonV) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ↥thompsonV) (w : ↥thompsonV → ℂ), Disjoint s F ∧
      ∀ φ, SchurNormLE φ 1 → ‖L φ - ∑ g ∈ s, w g * φ g‖ ≤ ε := by
  let d := ε / (F.card + 1 : ℝ)
  have hd0 : 0 < d := by unfold d; positivity
  obtain ⟨s,w,hw⟩ := hl d hd0
  refine ⟨s \ F,w,sdiff_disjoint,?_⟩
  intro φ hφ
  have small (g) (hg : g ∈ s) : ‖w g‖ ≤ d := by
    simpa [hz g,mul_ite,sum_ite_eq',hg] using hw _ (hd g)
  have rem : ‖∑ g ∈ s ∩ F, w g * φ g‖ ≤ F.card * d := by
    calc
      _ ≤ ∑ g ∈ s ∩ F, ‖w g * φ g‖ := norm_sum_le _ _
      _ ≤ ∑ _g ∈ s ∩ F, d := by
        apply sum_le_sum
        intro g hg
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (unit_eval φ hφ g)).trans
          (small g (mem_inter.mp hg).1)
      _ = ((s ∩ F).card : ℝ) * d := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) hd0.le
  have split := sum_sdiff (f := fun g => w g * φ g) (show s ∩ F ⊆ s from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  rw [show L φ - ∑ g ∈ s \ F, w g * φ g =
      (L φ - ∑ g ∈ s, w g * φ g) + ∑ g ∈ s ∩ F, w g * φ g by
        rw [← split]; abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hw _ hφ) rem).trans
  rw [← one_add_mul, add_comm (1:ℝ)]
  exact le_of_eq (mul_div_cancel₀ _ (by positivity : (F.card : ℝ)+1 ≠ 0))


theorem annihilation (h : H1) (hd : H2) (L : (↥thompsonV → ℂ) →ₗ[ℂ] ℂ)
    (hl : IsPredual L)
    (hz : ∀ t, L (fun g => if g = t then 1 else 0) = 0) :
    L (fun _ => 1) = 0 := by
  let e (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b a hb using fun (n : ℕ) F => avoid hd L hl hz F (e n) (by unfold e; positivity)
  let F : ℕ → Finset ↥thompsonV := Nat.rec ∅ (fun n t => t ∪ b n t)
  let s (n : ℕ) := b n (F n)
  let w (n : ℕ) := a n (F n)
  have hw (n) := (hb n (F n)).2
  have mono : Monotone F := monotone_nat_of_le_succ (fun n => show F n ⊆ F n ∪ s n from subset_union_left)
  have hu : SchurNormLE (fun _ : ↥thompsonV => (1 : ℂ)) 1 := by
    exact ⟨zero_le_one, fun _ _ _ _ _ hA => by simpa using hA⟩
  have hlim : Tendsto (fun n => ∑ g ∈ s n, w n g) atTop (𝓝 (L (fun _ => 1))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ he
    intro n
    rw [norm_sub_rev]
    simpa using hw n _ hu
  apply tendsto_nhds_unique hlim
  apply h s w
  · intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))
    refine ⟨N, ?_⟩
    intro m hm n hn φ hφ
    refine (norm_sub_le_norm_sub_add_norm_sub _ (L φ) _).trans_lt ?_
    rw [norm_sub_rev _ (L φ)]
    exact (add_le_add (hw m _ hφ) (hw n _ hφ)).trans_lt
      (by linarith [hN m hm, hN n hn])
  · intro m n hmn
    have hs : s m ⊆ F (m+1) := show s m ⊆ F m ∪ s m from subset_union_right
    exact (hb n (F n)).1.symm.mono_left (hs.trans (mono hmn))


variable {G : Type} [Group G]

lemma mult_scale (φ : G → ℂ) (c : ℝ) (hc : SchurNormLE φ c) (a : ℂ) :
    SchurNormLE (a • φ) (‖a‖ * c) := by
  refine ⟨mul_nonneg (norm_nonneg _) hc.1, ?_⟩
  intro n g A r hr hA x
  have h := hc.2 n g A r hr hA x
  unfold squaredNorm at *
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,norm_mul,mul_pow]
  simp only [mul_assoc] at h
  simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg ‖a‖)

lemma mult_sum (φ ψ : G → ℂ) (c d : ℝ) (hc : SchurNormLE φ c) (hd : SchurNormLE ψ d) :
    SchurNormLE (φ + ψ) (2 * (c + d)) := by
  refine ⟨mul_nonneg (by norm_num) (add_nonneg hc.1 hd.1), ?_⟩
  intro n g A r hr hA x
  let y (f : G → ℂ) (i : Fin n) := ∑ j, f (g i * (g j)⁻¹) * A i j * x j
  have hy (f : G → ℂ) (b : ℝ) (hb : SchurNormLE f b) :
      squaredNorm (y f) ≤ (b * r)^2 * squaredNorm x := hb.2 n g A r hr hA x
  have hxy : squaredNorm (y (φ + ψ)) ≤ 2 * squaredNorm (y φ) + 2 * squaredNorm (y ψ) := by
    unfold squaredNorm
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have he : y (φ + ψ) i = y φ i + y ψ i := by simp [y, add_mul, sum_add_distrib]
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith [sq_nonneg (‖y φ i‖ - ‖y ψ i‖)]
  apply hxy.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (hy φ c hc) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hy ψ d hd) (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [← mul_assoc, ← mul_assoc (2:ℝ) ((d*r)^2), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hh := mul_nonneg (mul_nonneg hc.1 hd.1) (sq_nonneg r)
  nlinarith [sq_nonneg (c*r), sq_nonneg (d*r)]


lemma pre_sum (L T : (G → ℂ) →ₗ[ℂ] ℂ) (hL : IsPredual L) (hT : IsPredual T) :
    IsPredual (L + T) := by
  intro ε hε
  obtain ⟨s,w,hw⟩ := hL (ε/2) (by positivity)
  obtain ⟨t,v,hv⟩ := hT (ε/2) (by positivity)
  refine ⟨s ∪ t, fun g => (if g ∈ s then w g else 0) + (if g ∈ t then v g else 0), ?_⟩
  intro φ hφ
  have cut (u : Finset G) (a : G → ℂ) (hu : u ⊆ s ∪ t) :
      ∑ g ∈ s ∪ t, (if g ∈ u then a g else 0) * φ g = ∑ g ∈ u, a g * φ g := by
    simp only [ite_mul,zero_mul,← sum_filter]
    rw [show (s ∪ t).filter (· ∈ u) = u by ext g; simp; exact fun h => mem_union.mp (hu h)]
  simp only [LinearMap.add_apply,add_mul,sum_add_distrib,cut s w subset_union_left,
    cut t v subset_union_right,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (hw _ hφ) (hv _ hφ)).trans (by linarith))

lemma pre_scale (L : (G → ℂ) →ₗ[ℂ] ℂ) (hL : IsPredual L) (a : ℂ) :
    IsPredual (a • L) := by
  intro ε hε
  obtain ⟨s,w,hw⟩ := hL (ε / (‖a‖+1)) (by positivity)
  refine ⟨s, fun g => a * w g, ?_⟩
  intro φ hφ
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,← mul_sub,norm_mul]
  have h := (le_div_iff₀ (by positivity : 0 < ‖a‖+1)).mp (hw _ hφ)
  nlinarith [norm_nonneg (L φ - ∑ g ∈ s, w g * φ g)]


lemma pre_comp {n : ℕ} (test : Fin n → ((G → ℂ) →ₗ[ℂ] ℂ))
    (ht : ∀ i, IsPredual (test i)) (f : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    IsPredual (f.comp (LinearMap.pi test)) := by
  let e (i j : Fin n) : ℂ := if i = j then 1 else 0
  have h : f.comp (LinearMap.pi test) = ∑ i, f (e i) • test i := by
    ext φ
    have he : LinearMap.pi test φ = ∑ i, test i φ • e i := by
      ext j
      simp [Finset.sum_apply, e, smul_eq_mul, mul_ite]
    rw [LinearMap.comp_apply, he, map_sum, LinearMap.sum_apply]
    apply sum_congr rfl
    intro i _
    simp [mul_comm]
  rw [h]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    intro ε hε
    exact ⟨∅, 0, fun _ _ => by simpa using hε.le⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact pre_sum _ _ (pre_scale _ (ht i) _) ih

/-- Separation in a finite test space gives exact simultaneous interpolation. -/
theorem interpolation (h : H1) (hd : H2) (n : ℕ)
    (test : Fin n → ((↥thompsonV → ℂ) →ₗ[ℂ] ℂ)) (ht : ∀ i, IsPredual (test i)) :
    ∃ φ : ↥thompsonV → ℂ, {g | φ g ≠ 0}.Finite ∧ (∃ c : ℝ, SchurNormLE φ c) ∧
      ∀ i, test i φ = test i (fun _ => 1) := by
  let T := LinearMap.pi test
  let δ := fun t (g : ↥thompsonV) => if g = t then (1 : ℂ) else 0
  let S := Set.range (fun t => T (δ t))
  let P := Submodule.span ℂ S
  have hmem : T (fun _ => 1) ∈ P := by
    by_contra hno
    obtain ⟨f,hf,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
    apply hf
    apply annihilation h hd (f.comp T) (pre_comp test ht f)
    intro t
    have hm : T (δ t) ∈ P := Submodule.subset_span (show T (δ t) ∈ S from ⟨t,rfl⟩)
    have hz : f (T (δ t)) ∈ Submodule.map f P := ⟨_,hm,rfl⟩
    rw [hker, Submodule.mem_bot] at hz
    exact hz
  have lift (b : Fin n → ℂ) (hb : b ∈ Submodule.span ℂ S) :
      ∃ φ : ↥thompsonV → ℂ, {g | φ g ≠ 0}.Finite ∧
        (∃ c : ℝ, SchurNormLE φ c) ∧ T φ = b := by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,rfl⟩ := hx
      refine ⟨δ t, (Set.finite_singleton t).subset ?_, ⟨1, hd t⟩, rfl⟩
      intro g hg
      by_contra hn
      exact hg (if_neg hn)
    | zero =>
      refine ⟨0, by simp, ⟨1, zero_le_one, ?_⟩, map_zero T⟩
      intro k g A r _ _ x
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, one_mul]
      have hx : 0 ≤ squaredNorm x := sum_nonneg fun _ _ => sq_nonneg _
      simp [squaredNorm]
      exact mul_nonneg (sq_nonneg _) hx
    | add x y _ _ hx hy =>
      obtain ⟨φ,hφ,⟨c,hc⟩,rfl⟩ := hx
      obtain ⟨ψ,hψ,⟨d,he⟩,rfl⟩ := hy
      refine ⟨φ+ψ,(hφ.union hψ).subset ?_,⟨_,mult_sum φ ψ c d hc he⟩,map_add T φ ψ⟩
      intro g
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union]
      contrapose!
      rintro ⟨h₁,h₂⟩
      simp [h₁,h₂]
    | smul a x _ hx =>
      obtain ⟨φ,hφ,⟨c,hc⟩,rfl⟩ := hx
      refine ⟨a • φ,hφ.subset ?_,⟨_,mult_scale φ c hc a⟩,map_smul T a φ⟩
      intro g hg
      exact fun hz => hg (by simp [hz])
  obtain ⟨φ,hφ,hb,he⟩ := lift _ hmem
  exact ⟨φ,hφ,hb,fun i => congrFun he i⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_296246.main := by
  intro h hd n test ht ε hε
  obtain ⟨φ,hφ,hb,he⟩ := interpolation h hd n test ht
  exact ⟨φ,hφ,hb,fun i => by simpa [he i] using hε⟩

end OMA.R_mo_296246_R1

