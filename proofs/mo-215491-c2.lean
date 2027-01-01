import OMAStatements.S_mo_215491_c2

/-!
Generalize the quadratic example in James Martin's comment on MO 215491.
For t ≥ 1, the symmetric curve x² + y² + t(x+y) = 1+t becomes
(2+t)G = tx + x² + G² with G = 1-y. The two leaves and the ordered
fork encode these three summands after division by 2+t. Truncating
the trees by height bounds their total weight even at x = 1.
-/

open Filter Finset
open OMA.S_mo_215491_c2

namespace Extra

inductive Tree where
  | lin
  | quad
  | fork (l r : Tree)
  deriving DecidableEq

open Extra.Tree

def deg : Tree → ℕ
  | lin => 1
  | quad => 2
  | fork l r => deg l + deg r

lemma deg_pos (a : Tree) : 0 < deg a := by
  induction a <;> simp [deg]
  omega

noncomputable def wt (t : ℝ) : Tree → ℝ
  | lin => t / (2 + t)
  | quad => 1 / (2 + t)
  | fork l r => wt t l * wt t r / (2 + t)

noncomputable def term (t x : ℝ) (a : Tree) := wt t a * x ^ deg a

lemma wt_nn {t : ℝ} (ht : 1 ≤ t) (a : Tree) : 0 ≤ wt t a := by
  have : 0 < t := by linarith
  induction a <;> simp only [wt] <;> positivity

def joinPair (p : Tree × Tree) := fork p.1 p.2

def stage : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => insert lin (insert quad (((stage n) ×ˢ (stage n)).image joinPair))

lemma stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    apply insert_subset_insert
    apply insert_subset_insert
    exact image_mono joinPair (product_subset_product ih ih)

lemma covers (a : Tree) : ∃ n, a ∈ stage n := by
  induction a with
  | lin => exact ⟨1, by simp [stage]⟩
  | quad => exact ⟨1, by simp [stage]⟩
  | fork l r hl hr =>
    obtain ⟨i, hi⟩ := hl
    obtain ⟨j, hj⟩ := hr
    refine ⟨max i j + 1, ?_⟩
    rw [stage]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(l,r),
      (mem_product.mpr ⟨stage_mono (le_max_left i j) hi, stage_mono (le_max_right i j) hj⟩), rfl⟩))

lemma stages : Tendsto stage atTop atTop := by
  apply tendsto_atTop.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => empty_subset _
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := covers a
    filter_upwards [eventually_ge_atTop i, ih] with n hn hs
    exact insert_subset (stage_mono hn hi) hs

noncomputable def part (t x : ℝ) (n : ℕ) := ∑ a ∈ stage n, term t x a

lemma step (t x : ℝ) (n : ℕ) :
    part t x (n+1) = (t*x + x^2 + (part t x n)^2) / (2+t) := by
  have inj : Function.Injective joinPair := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [joinPair] at h
    simp [h]
  unfold part
  rw [stage, sum_insert (by simp [joinPair]), sum_insert (by simp [joinPair]),
    sum_image inj.injOn, sum_product]
  have h (a b : Tree) : term t x (joinPair (a,b)) =
      term t x a * term t x b / (2+t) := by
    simp only [joinPair, term, wt, deg, pow_add]
    ring
  simp only [h, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [term, wt, deg]
  ring

noncomputable def G (t x : ℝ) := ∑' a, term t x a
noncomputable def A (t x : ℝ) := 1 - G t x

variable {t x : ℝ}

lemma series (ht : 1 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (term t x) (G t x) ∧ G t x ∈ Set.Icc (0 : ℝ) 1 ∧
    (2+t)*G t x = t*x + x^2 + (G t x)^2 := by
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ term t x := fun a => mul_nonneg (wt_nn ht a) (pow_nonneg hx.1 _)
  have bound (n : ℕ) : part t x n ≤ 1 := by
    induction n with
    | zero => simp [part, stage]
    | succ n ih =>
      have hp : 0 ≤ part t x n := sum_nonneg fun a _ => hn a
      rw [step, div_le_iff₀ (by positivity : 0 < 2+t)]
      nlinarith [hx.1, hx.2, mul_le_mul_of_nonneg_left hx.2 ht'.le]
  have hs : Summable (term t x) := by
    apply summable_of_sum_le (c := 1) hn
    intro s
    obtain ⟨n, hn'⟩ := (tendsto_atTop.1 stages s).exists
    exact (sum_le_sum_of_subset_of_nonneg hn' (fun a _ _ => hn a)).trans (bound n)
  have lim : Tendsto (part t x) atTop (nhds (G t x)) := hs.hasSum.comp stages
  refine ⟨hs.hasSum, ⟨tsum_nonneg hn, le_of_tendsto lim (Eventually.of_forall bound)⟩, ?_⟩
  have l := lim.comp (tendsto_add_atTop_nat 1)
  have l' : Tendsto (fun n => part t x (n+1)) atTop
      (nhds ((t*x + x^2 + G t x ^ 2)/(2+t))) := by
    simp only [step]
    exact (tendsto_const_nhds.add (lim.pow 2)).div_const _
  rw [mul_comm]
  exact (eq_div_iff (by positivity : (2+t) ≠ 0)).mp (tendsto_nhds_unique l l')

noncomputable def mass (t : ℝ) (k : ℕ) :=
  ∑' a : ↥(deg ⁻¹' {k}), wt t a.val

lemma expansion (ht : 1 ≤ t) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ (∀ k ≥ 1, a k ≤ 0) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, HasSum (fun k => a k * x ^ k) (A t x) := by
  refine ⟨fun k => (if k = 0 then 1 else 0) - mass t k, ?_, ?_, ?_⟩
  · have h : mass t 0 = 0 := by
      have : IsEmpty ↥(deg ⁻¹' {0}) := ⟨fun a => (deg_pos a.val).ne' a.property⟩
      simp [mass]
    simp [h]
  · intro k hk
    simp only [if_neg (by omega : k ≠ 0), sub_nonpos]
    exact tsum_nonneg fun a => wt_nn ht _
  · intro x hx
    have h : HasSum (fun k => mass t k * x ^ k) (G t x) := by
      apply ((series ht hx).1.tsum_fiberwise deg).congr_fun
      intro k
      unfold mass
      rw [← tsum_mul_right]
      apply tsum_congr
      intro a
      have e : deg a.val = k := a.property
      simp only [term, e]
    apply ((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).sub h).congr_fun
    intro k
    by_cases hk : k = 0 <;> simp [hk]

lemma maps (ht : 1 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    A t x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := (series ht hx).2.1
  unfold A
  constructor <;> linarith

lemma curve (ht : 1 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x^2 + (A t x)^2 + t*(x + A t x) = 1+t := by
  unfold A
  linarith [(series ht hx).2.2]

lemma invol (ht : 1 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    A t (A t x) = x := by
  have hy := maps ht hx
  have hz := maps ht hy
  have h : (A t (A t x) - x) * (A t (A t x) + x + t) = 0 := by
    linarith [curve ht hx, curve ht hy]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith [hz.1, hx.1]))

lemma mid (ht : 1 ≤ t) : 1/2 < A t (1/2) ∧ A t (1/2) < 3/4 := by
  have hx : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have h := curve ht hx
  have hp := (maps ht hx).1
  constructor
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ t by linarith)]
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ t by linarith)]

lemma geo (ht : 1 ≤ t) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, A t x ≠ (1-x)/(1-(1-p)*x) := by
  by_contra! he
  have eqn (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      (1-p)*(u + A t u + 1+t) = 2 := by
    have hi := Set.Ioo_subset_Icc_self hu
    have hd : 0 < 1-(1-p)*u := by nlinarith [hu.1, hu.2, hp.1]
    have e := (eq_div_iff hd.ne').mp (he u hi)
    have hpos : 0 < u * A t u := by
      rw [he u hi]
      exact mul_pos hu.1 (div_pos (sub_pos.mpr hu.2) hd)
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -(u + A t u + 1+t) * e + curve ht hi
  have h1 : (1/2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h2 : (1/8 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h := mul_left_cancel₀ (sub_pos.mpr hp.2).ne' ((eqn _ h1).trans (eqn _ h2).symm)
  have h' : 1/2 + A t (1/2) = 1/8 + A t (1/8) := by linarith
  have e1 := curve ht (Set.Ioo_subset_Icc_self h1)
  have e2 := curve ht (Set.Ioo_subset_Icc_self h2)
  rw [h'] at e1
  nlinarith [(mid ht).1, congrArg (fun z : ℝ => z^2) h']

lemma root_ge {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) {n : ℕ} (hn : 0 < n) :
    u ≤ u ^ (1/(n : ℝ)) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa using Real.rpow_le_rpow_of_exponent_ge hu hu'
    (show 1/(n : ℝ) ≤ 1 from (div_le_iff₀ (by positivity)).mpr (by linarith))

lemma further (ht : 1 ≤ t) : Further (A t) := by
  refine ⟨fun _ hx => maps ht hx, fun _ hx => invol ht hx, expansion ht, geo ht, ?_, ?_⟩
  · intro n hn
    refine ⟨1/2, by constructor <;> norm_num, ?_⟩
    obtain h | h := eq_or_lt_of_le (show 1 ≤ n from hn)
    · subst n
      norm_num
      linarith [(mid ht).1]
    have h₁ := root_ge (u := 1-1/2) (by norm_num) (by norm_num) hn
    have h₂ : (1-1/2 : ℝ) ^ (1/(n : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    have h₃ := pow_le_pow_of_le_one (sub_nonneg.mpr h₂) (by linarith) (show 2 ≤ n from h)
    apply ne_of_lt
    nlinarith [(mid ht).2]
  · intro n hn
    refine ⟨1/2, by constructor <;> norm_num, ?_⟩
    obtain h | h := eq_or_lt_of_le (show 1 ≤ n from hn)
    · subst n
      norm_num
      linarith [(mid ht).1]
    have h₁ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) (show 2 ≤ n from h)
    have h₂ := root_ge (u := 1-(1/2)^n) (by linarith)
      (by have : (0 : ℝ) ≤ (1/2)^n := by positivity
          linarith) hn
    exact ne_of_lt (by linarith [(mid ht).2])

end Extra

open Extra in
theorem OMA.solution : type_of% @OMA.S_mo_215491_c2.main := by
  refine ⟨A, fun _ ht => further ht, ?_⟩
  intro s t hs ht hst
  have hx : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  refine ⟨1/2, hx, ?_⟩
  intro he
  have e := curve hs hx
  rw [he] at e
  have h : (s-t)*(A t (1/2)-1/2) = 0 := by linarith [curve ht hx]
  exact (mul_ne_zero (sub_ne_zero.mpr hst) (sub_pos.mpr (mid ht).1).ne') h
