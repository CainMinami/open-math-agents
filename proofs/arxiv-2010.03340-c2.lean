import OMAStatements.S_arxiv_2010_03340_c2
import Mathlib


namespace BrwTight

open MeasureTheory OMA.S_arxiv_2010_03340_c2

/-- expectation of `f` under `p` -/
noncomputable def E {α : Type} [MeasurableSpace α] (p : PMF α) (f : α → ℝ) : ℝ := ∫ a, f a ∂p.toMeasure

section gen
variable {α γ : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]

lemma integ (p : PMF α) (hp : p.support.Finite) (f : α → ℝ) : Integrable f p.toMeasure := by
  rw [← PMF.restrict_toMeasure_support p]
  have : IntegrableOn f (hp.toFinset : Set α) p.toMeasure := by
    have hU : (hp.toFinset : Set α) = ⋃ i ∈ hp.toFinset, {i} := by ext; simp
    rw [hU, integrableOn_finset_iUnion]
    intro x _
    exact integrableOn_singleton (by simp)
  simpa [IntegrableOn] using this

lemma E_sum (p : PMF α) (S : Finset α) (hS : p.support ⊆ S) (f : α → ℝ) :
    E p f = ∑ a ∈ S, (p a).toReal * f a := by
  unfold E
  rw [PMF.integral_eq_tsum p f (integ p (S.finite_toSet.subset hS) f)]
  rw [tsum_eq_sum (s := S)]
  · simp
  · intro b hb
    have : p b = 0 := by
      by_contra h
      exact hb (hS ((PMF.mem_support_iff _ _).2 h))
    simp [this]

lemma bind_fin (p : PMF α) (q : α → PMF γ) (hp : p.support.Finite)
    (hq : ∀ a, (q a).support.Finite) : (p.bind q).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion fun a _ => hq a

lemma E_bind (p : PMF α) (q : α → PMF γ) (hp : p.support.Finite)
    (hq : ∀ a, (q a).support.Finite) (f : γ → ℝ) :
    E (p.bind q) f = E p (fun a => E (q a) f) := by
  classical
  let S := hp.toFinset
  let T := S.biUnion fun a => (hq a).toFinset
  have hS : p.support ⊆ S := by simp [S]
  have hT : (p.bind q).support ⊆ T := by
    rw [PMF.support_bind]; intro b; simp [T, S]
  rw [E_sum _ T hT, E_sum _ S hS]
  have h1 : ∀ b, ((p.bind q) b).toReal = ∑ a ∈ S, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_eq_sum (s := S), ENNReal.toReal_sum]
    · simp
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · intro a ha
      have : p a = 0 := by
        by_contra h
        exact ha (hS ((PMF.mem_support_iff _ _).2 h))
      simp [this]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [E_sum (q a) T, Finset.mul_sum]
  · simp [mul_assoc]
  · intro b hb
    simp only [T, Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨a, ha, by simpa using hb⟩

lemma E_mono (p : PMF α) (hp : p.support.Finite) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    E p f ≤ E p g := integral_mono (integ p hp f) (integ p hp g) h

lemma E_const (p : PMF α) (c : ℝ) : E p (fun _ => c) = c := by simp [E]

lemma E_add (p : PMF α) (hp : p.support.Finite) (f g : α → ℝ) :
    E p (fun a => f a + g a) = E p f + E p g := integral_add (integ p hp f) (integ p hp g)

lemma E_sub (p : PMF α) (hp : p.support.Finite) (f g : α → ℝ) :
    E p (fun a => f a - g a) = E p f - E p g := integral_sub (integ p hp f) (integ p hp g)

lemma E_mul (p : PMF α) (c : ℝ) (f : α → ℝ) :
    E p (fun a => c * f a) = c * E p f := integral_const_mul c f

lemma E_abs (p : PMF α) (f : α → ℝ) : |E p f| ≤ E p (fun a => |f a|) :=
  abs_integral_le_integral_abs

lemma E_pure (a : α) (f : α → ℝ) : E (PMF.pure a) f = f a := by
  rw [E_sum (PMF.pure a) {a} (by simp)]
  simp

end gen

lemma step_fin (x : ℤ) : (step x).support.Finite := by
  unfold step
  rw [PMF.support_map]
  exact Set.toFinite _

lemma E_step (x : ℤ) (f : ℤ → ℝ) : E (step x) f = (f (x + 1) + f (x - 1)) / 2 := by
  unfold step
  rw [← PMF.bind_pure_comp, E_bind _ _ (Set.toFinite _) (by intro a; simp)]
  rw [E_sum _ Finset.univ (fun b _ => Finset.mem_coe.2 (Finset.mem_univ b))]
  simp [E_pure]
  ring

variable (ξ : ℤ → unitInterval)

/-- one particle steps, then runs for time `n` -/
noncomputable def G (n : ℕ) (x : ℤ) : PMF ℤ := (step x).bind fun y => maxLaw ξ n y

lemma law_fin : ∀ n x, (maxLaw ξ n x).support.Finite := by
  intro n
  induction n with
  | zero => intro x; simp [maxLaw]
  | succ n ih =>
    intro x
    unfold maxLaw
    refine bind_fin _ _ (Set.toFinite _) ?_
    intro s
    split_ifs
    · exact bind_fin _ _ (step_fin x) fun y => bind_fin _ _ (step_fin x) fun z =>
        bind_fin _ _ (ih y) fun k => bind_fin _ _ (ih z) fun l => by simp
    · exact bind_fin _ _ (step_fin x) ih

lemma G_fin (n : ℕ) (x : ℤ) : (G ξ n x).support.Finite := bind_fin _ _ (step_fin x) (law_fin ξ n)

lemma E_G (n : ℕ) (x : ℤ) (f : ℤ → ℝ) :
    E (G ξ n x) f = (E (maxLaw ξ n (x+1)) f + E (maxLaw ξ n (x-1)) f) / 2 := by
  unfold G
  rw [E_bind _ _ (step_fin x) (law_fin ξ n), E_step]

lemma E_succ (n : ℕ) (x : ℤ) (f : ℤ → ℝ) :
    E (maxLaw ξ (n+1) x) f =
      (ξ x : ℝ) * E (G ξ n x) (fun k => E (G ξ n x) (fun l => f (max k l)))
        + (1 - (ξ x : ℝ)) * E (G ξ n x) f := by
  have h1 : ∀ y z, E ((maxLaw ξ n y).bind fun k => (maxLaw ξ n z).bind fun l => PMF.pure (max k l)) f
      = E (maxLaw ξ n y) (fun k => E (maxLaw ξ n z) (fun l => f (max k l))) := by
    intro y z
    rw [E_bind _ _ (law_fin ξ n y) (fun k => bind_fin _ _ (law_fin ξ n z) (by intro; simp))]
    congr 1; funext k
    rw [E_bind _ _ (law_fin ξ n z) (by intro; simp)]
    simp [E_pure]
  have f1 : ∀ y z, ((maxLaw ξ n y).bind fun k => (maxLaw ξ n z).bind fun l =>
      PMF.pure (max k l)).support.Finite := fun y z =>
    bind_fin _ _ (law_fin ξ n y) fun k => bind_fin _ _ (law_fin ξ n z) fun l => by simp
  rw [maxLaw, E_bind _ _ (Set.toFinite _)]
  · rw [E_sum _ Finset.univ (fun b _ => Finset.mem_coe.2 (Finset.mem_univ b))]
    have hb : ((1 - unitInterval.toNNReal (ξ x) : NNReal) : ℝ) = 1 - (ξ x : ℝ) := by
      rw [NNReal.coe_sub (ξ x).2.2]; rfl
    simp only [Fintype.sum_bool, if_true, PMF.bernoulli_apply, cond_true, cond_false]
    rw [E_bind _ _ (step_fin x) (fun y => bind_fin _ _ (step_fin x) (f1 y))]
    have h2 : ∀ y, E ((step x).bind fun z => (maxLaw ξ n y).bind fun k => (maxLaw ξ n z).bind fun l =>
        PMF.pure (max k l)) f = E (maxLaw ξ n y) (fun k => E (G ξ n x) (fun l => f (max k l))) := by
      intro y
      rw [E_bind _ _ (step_fin x) (f1 y), E_step, h1, h1, ← E_add _ (law_fin ξ n y), div_eq_inv_mul,
        ← E_mul]
      congr 1; funext k
      rw [E_G]; ring
    have h3 : E (step x) (fun y => E ((step x).bind fun z => (maxLaw ξ n y).bind fun k =>
        (maxLaw ξ n z).bind fun l => PMF.pure (max k l)) f)
        = E (G ξ n x) (fun k => E (G ξ n x) (fun l => f (max k l))) := by
      rw [E_step, h2, h2, E_G ξ n x]
    rw [h3]
    change _ + _ * E (G ξ n x) f = _
    congr 1
    · congr 1
  · intro s
    split_ifs
    · exact bind_fin _ _ (step_fin x) fun y => bind_fin _ _ (step_fin x) (f1 y)
    · exact G_fin ξ n x

/-- mean -/
noncomputable def e (n : ℕ) (x : ℤ) : ℝ := E (maxLaw ξ n x) (fun k => (k : ℝ))

lemma dom : ∀ n x (f : ℤ → ℝ), Monotone f →
    E (maxLaw ξ (n+1) x) f ≤ E (maxLaw ξ n x) (fun k => f (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro x f hf
    have hb0 := (ξ x).2.1
    have hb1 := (ξ x).2.2
    rw [E_succ]
    have hG : ∀ g : ℤ → ℝ, E (G ξ 0 x) g = (g (x+1) + g (x-1)) / 2 := by
      intro g; rw [E_G]; simp [maxLaw, E_pure]
    simp only [hG, maxLaw, E_pure]
    have a1 : f (x-1) ≤ f (x+1) := hf (by omega)
    have a2 : max (x+1) (x-1) = x+1 := by omega
    have a3 : max (x-1) (x+1) = x+1 := by omega
    simp only [a2, a3, max_self]
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 a1)]
  | succ n ih =>
    intro x f hf
    have hb0 := (ξ x).2.1
    have hb1 := (ξ x).2.2
    rw [E_succ ξ (n+1) x f, E_succ ξ n x]
    have hG : ∀ g : ℤ → ℝ, Monotone g → E (G ξ (n+1) x) g ≤ E (G ξ n x) (fun k => g (k+1)) := by
      intro g hg
      rw [E_G, E_G]
      linarith [ih (x+1) g hg, ih (x-1) g hg]
    have h2 : E (G ξ (n+1) x) (fun k => E (G ξ (n+1) x) (fun l => f (max k l))) ≤
        E (G ξ n x) (fun k => E (G ξ n x) (fun l => f (max k l + 1))) := by
      refine (hG _ ?_).trans ?_
      · intro k k' hk
        exact E_mono _ (G_fin ξ _ _) fun l => hf (max_le_max_right l hk)
      · refine E_mono _ (G_fin ξ _ _) fun k => ?_
        refine (hG (fun l => f (max (k+1) l)) fun l l' hl => hf (max_le_max_left _ hl)).trans ?_
        refine E_mono _ (G_fin ξ _ _) fun l => ?_
        rw [max_add_add_right]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hb0)
      (mul_le_mul_of_nonneg_left (hG f hf) (sub_nonneg.2 hb1))

lemma e_succ_le (n : ℕ) (x : ℤ) : e ξ (n+1) x ≤ e ξ n x + 1 := by
  refine (dom ξ n x (fun k => (k:ℝ)) (fun a b h => Int.cast_le.2 h)).trans ?_
  have := E_add (maxLaw ξ n x) (law_fin ξ n x) (fun k => (k:ℝ)) (fun _ => 1)
  rw [E_const] at this
  unfold e
  rw [← this]
  simp

lemma G_mean (n : ℕ) (x : ℤ) : E (G ξ n x) (fun k => (k:ℝ)) = (e ξ n (x+1) + e ξ n (x-1)) / 2 := E_G ξ n x _

/-- lower bound through one of the children -/
lemma pair_ge (n : ℕ) (x : ℤ) :
    (3 * e ξ n (x+1) + e ξ n (x-1)) / 4 ≤
      E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) ∧
    (3 * e ξ n (x-1) + e ξ n (x+1)) / 4 ≤
      E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) := by
  have hl : ∀ y z, e ξ n y ≤ E (maxLaw ξ n y) (fun k => E (maxLaw ξ n z) (fun l => ((max k l : ℤ) : ℝ))) := by
    intro y z
    refine E_mono _ (law_fin ξ n y) fun k => ?_
    rw [← E_const (maxLaw ξ n z) (k:ℝ)]
    exact E_mono _ (law_fin ξ n z) fun l => by exact_mod_cast le_max_left k l
  have hr : ∀ y z, e ξ n z ≤ E (maxLaw ξ n y) (fun k => E (maxLaw ξ n z) (fun l => ((max k l : ℤ) : ℝ))) := by
    intro y z
    rw [← E_const (maxLaw ξ n y) (e ξ n z)]
    refine E_mono _ (law_fin ξ n y) fun k => ?_
    exact E_mono _ (law_fin ξ n z) fun l => by exact_mod_cast le_max_right k l
  have key : E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) =
      (E (maxLaw ξ n (x+1)) (fun k => E (maxLaw ξ n (x+1)) (fun l => ((max k l : ℤ) : ℝ)))
      + E (maxLaw ξ n (x+1)) (fun k => E (maxLaw ξ n (x-1)) (fun l => ((max k l : ℤ) : ℝ)))
      + E (maxLaw ξ n (x-1)) (fun k => E (maxLaw ξ n (x+1)) (fun l => ((max k l : ℤ) : ℝ)))
      + E (maxLaw ξ n (x-1)) (fun k => E (maxLaw ξ n (x-1)) (fun l => ((max k l : ℤ) : ℝ)))) / 4 := by
    have h : ∀ y, E (maxLaw ξ n y) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) =
      (E (maxLaw ξ n y) (fun k => E (maxLaw ξ n (x+1)) (fun l => ((max k l : ℤ) : ℝ)))
      + E (maxLaw ξ n y) (fun k => E (maxLaw ξ n (x-1)) (fun l => ((max k l : ℤ) : ℝ)))) / 2 := by
      intro y
      rw [← E_add _ (law_fin ξ n y), div_eq_inv_mul, ← E_mul]
      congr 1; funext k
      rw [E_G]; ring
    rw [E_G, h, h]; ring
  rw [key]
  constructor
  · linarith [hl (x+1) (x+1), hl (x+1) (x-1), hr (x-1) (x+1), hl (x-1) (x-1)]
  · linarith [hl (x+1) (x+1), hr (x+1) (x-1), hl (x-1) (x+1), hl (x-1) (x-1)]

variable {β : ℝ}

lemma grad (hβ : 0 < β) (hξ : ∀ y, β ≤ ξ y) : ∀ n x, |e ξ n (x+1) - e ξ n x| ≤ 2 / β := by
  have hβ1 : β ≤ 1 := (hξ 0).trans (ξ 0).2.2
  have h2 : 1 + (1 - β/2) * (2/β) = 2/β := by field_simp; ring
  have hpos : 0 < 2/β := by positivity
  intro n
  induction n with
  | zero =>
    intro x
    have : 1 ≤ 2/β := by rw [le_div_iff₀ hβ]; linarith
    simpa [e, maxLaw, E_pure] using this
  | succ n ih =>
    intro x
    -- each site compared with its neighbours one generation earlier
    have low : ∀ y, e ξ n (y+1) - (1 - β/2) * (2/β) ≤ e ξ (n+1) y ∧
        e ξ n (y-1) - (1 - β/2) * (2/β) ≤ e ξ (n+1) y := by
      intro y
      have hb0 := (ξ y).2.1
      have hb1 := (ξ y).2.2
      have hb := hξ y
      obtain ⟨p1, p2⟩ := pair_ge ξ n y
      have hs : e ξ (n+1) y = (ξ y : ℝ) * E (G ξ n y) (fun k => E (G ξ n y) (fun l => ((max k l : ℤ) : ℝ)))
        + (1 - (ξ y : ℝ)) * E (G ξ n y) (fun k => (k:ℝ)) := E_succ ξ n y _
      rw [G_mean] at hs
      have q1 := mul_le_mul_of_nonneg_left p1 hb0
      have q2 := mul_le_mul_of_nonneg_left p2 hb0
      have d1 := abs_le.1 (ih y)
      have d2 := abs_le.1 (ih (y-1))
      rw [sub_add_cancel] at d2
      set c := 2/β
      have hc : 0 ≤ (ξ y - β) * c := mul_nonneg (by linarith) hpos.le
      have r1 : 0 ≤ (1 - (ξ y:ℝ)/2) * (2*c - (e ξ n (y+1) - e ξ n (y-1))) :=
        mul_nonneg (by linarith) (by linarith)
      have r2 : 0 ≤ (1 - (ξ y:ℝ)/2) * (2*c + (e ξ n (y+1) - e ξ n (y-1))) :=
        mul_nonneg (by linarith) (by linarith)
      constructor <;> nlinarith
    have u1 := e_succ_le ξ n (x+1)
    have u2 := e_succ_le ξ n x
    have l1 := (low x).1
    have l2 := (low (x+1)).2
    rw [add_sub_cancel_right] at l2
    rw [abs_le]
    constructor <;> linarith

lemma spread (hβ : 0 < β) (hξ : ∀ y, β ≤ ξ y) (n : ℕ) (x : ℤ) :
    E (G ξ n x) (fun k => E (G ξ n x) (fun l => |(k:ℝ) - l|)) ≤ 2 * (1 + 2/β) / β := by
  set g := E (G ξ n x) (fun k => (k:ℝ)) with hg
  set D := E (G ξ n x) (fun k => E (G ξ n x) (fun l => |(k:ℝ) - l|)) with hD
  have hF := G_fin ξ n x
  have hD0 : 0 ≤ D := by
    rw [← E_const (G ξ n x) 0]
    refine E_mono _ hF fun k => ?_
    rw [← E_const (G ξ n x) 0]
    exact E_mono _ hF fun l => abs_nonneg _
  have hmax : E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) = g + D / 2 := by
    have h1 : ∀ k : ℤ, E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ)) =
        (1/2) * ((k:ℝ) + g + E (G ξ n x) (fun l => |(k:ℝ) - l|)) := by
      intro k
      rw [hg, ← E_const (G ξ n x) (k:ℝ), ← E_add _ hF, E_const, ← E_add _ hF, ← E_mul]
      congr 1; funext l
      push_cast
      rcases le_total (k:ℝ) (l:ℝ) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
    simp_rw [h1]
    rw [E_mul, E_add _ hF, E_add _ hF, E_const, ← hg, ← hD]; ring
  have hs : e ξ (n+1) x = (ξ x : ℝ) * E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ)))
        + (1 - (ξ x : ℝ)) * E (G ξ n x) (fun k => (k:ℝ)) := E_succ ξ n x _
  rw [hmax, ← hg] at hs
  have hgm : g = (e ξ n (x+1) + e ξ n (x-1)) / 2 := G_mean ξ n x
  have d1 := abs_le.1 (grad ξ hβ hξ n x)
  have d2 := abs_le.1 (grad ξ hβ hξ n (x-1))
  rw [sub_add_cancel] at d2
  have u := e_succ_le ξ n x
  have hb := mul_le_mul_of_nonneg_right (hξ x) hD0
  rw [le_div_iff₀ hβ]
  nlinarith

lemma dev (hβ : 0 < β) (hξ : ∀ y, β ≤ ξ y) (n : ℕ) (x : ℤ) :
    E (maxLaw ξ n x) (fun k => |(k:ℝ) - e ξ n x|) ≤ 8 * (1 + 2/β) / β := by
  cases n with
  | zero =>
    simp only [e, maxLaw, E_pure, sub_self, abs_zero]; positivity
  | succ n =>
    have hF := G_fin ξ n x
    have hL := law_fin ξ (n+1) x
    have hsp := spread ξ hβ hξ n x
    set D := E (G ξ n x) (fun k => E (G ξ n x) (fun l => |(k:ℝ) - l|)) with hD
    set g := E (G ξ n x) (fun k => (k:ℝ)) with hg
    have hb0 := (ξ x).2.1
    have hb1 := (ξ x).2.2
    have a1 : E (G ξ n x) (fun k => |(k:ℝ) - g|) ≤ D := by
      refine E_mono _ hF fun k => ?_
      have : (k:ℝ) - g = E (G ξ n x) (fun l => (k:ℝ) - l) := by
        rw [E_sub _ hF, E_const]
      rw [this]
      exact E_abs _ _
    have a0 : 0 ≤ E (G ξ n x) (fun k => |(k:ℝ) - g|) := by
      rw [← E_const (G ξ n x) 0]
      exact E_mono _ hF fun l => abs_nonneg _
    have a2 : E (G ξ n x) (fun k => E (G ξ n x) (fun l => |((max k l : ℤ):ℝ) - g|)) ≤ 2 * D := by
      have : ∀ k : ℤ, E (G ξ n x) (fun l => |((max k l : ℤ):ℝ) - g|) ≤
          |(k:ℝ) - g| + E (G ξ n x) (fun k => |(k:ℝ) - g|) := by
        intro k
        have hc := E_add (G ξ n x) hF (fun _ => |(k:ℝ) - g|) (fun l => |(l:ℝ) - g|)
        rw [E_const] at hc
        rw [← hc]
        refine E_mono _ hF fun l => ?_
        rcases max_choice k l with h | h <;> rw [h]
        · linarith [abs_nonneg ((l:ℝ) - g)]
        · linarith [abs_nonneg ((k:ℝ) - g)]
      refine (E_mono _ hF this).trans ?_
      rw [E_add _ hF, E_const]
      linarith
    have a3 : E (maxLaw ξ (n+1) x) (fun k => |(k:ℝ) - g|) ≤ 2 * D := by
      rw [E_succ]
      nlinarith
    have a4 : |g - e ξ (n+1) x| ≤ 2 * D := by
      have : g - e ξ (n+1) x = E (maxLaw ξ (n+1) x) (fun l => g - l) := by
        rw [E_sub _ hL, E_const]; rfl
      rw [this]
      refine (E_abs _ _).trans ?_
      simpa only [abs_sub_comm] using a3
    have a5 : E (maxLaw ξ (n+1) x) (fun k => |(k:ℝ) - e ξ (n+1) x|) ≤ 2 * D + 2 * D := by
      have : ∀ k : ℤ, |(k:ℝ) - e ξ (n+1) x| ≤ |(k:ℝ) - g| + |g - e ξ (n+1) x| := fun k =>
        abs_sub_le _ _ _
      refine (E_mono _ hL this).trans ?_
      rw [E_add _ hL, E_const]
      linarith
    calc _ ≤ _ := a5
      _ ≤ 4 * (2 * (1 + 2/β) / β) := by linarith
      _ = _ := by ring

lemma tail (μ : Measure ℤ) [IsProbabilityMeasure μ] (d : ℤ → ℝ) (h0 : ∀ k, 0 ≤ d k) (hi : Integrable d μ)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hd : ∫ k, d k ∂μ ≤ C) :
    μ {k : ℤ | C/ε < d k} ≤ ENNReal.ofReal ε := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := d) (Filter.Eventually.of_forall h0) hi (C/ε)
  have hp : 0 < C/ε := by positivity
  have h1 : μ.real {k : ℤ | C/ε ≤ d k} ≤ ε := by
    have : C/ε * μ.real {k : ℤ | C/ε ≤ d k} ≤ C/ε * ε := by
      rw [div_mul_cancel₀ _ hε.ne']
      exact hm.trans hd
    exact le_of_mul_le_mul_left this hp
  have h2 : μ {k : ℤ | C/ε < d k} ≤ μ {k : ℤ | C/ε ≤ d k} :=
    measure_mono fun k (hk : C/ε < d k) => le_of_lt hk
  refine h2.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {k : ℤ | C/ε ≤ d k})]
  exact ENNReal.ofReal_le_ofReal h1

end BrwTight

open MeasureTheory BrwTight OMA.S_arxiv_2010_03340_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340_c2.main := by
  intro β hβ
  have hC : 0 < 8 * (1 + 2/β) / β := by positivity
  refine ⟨⟨8 * (1 + 2/β) / β, fun ξ hξ n x => ⟨integ _ (law_fin ξ n x) _, dev ξ hβ hξ n x⟩⟩, ?_⟩
  intro ε hε
  set C := 8 * (1 + 2/β) / β with hCdef
  have key : ∀ ξ : ℤ → unitInterval, (∀ y, β ≤ ξ y) → ∀ (n : ℕ) (x : ℤ),
      (maxLaw ξ n x).toMeasure {k : ℤ | C/ε < |(k : ℝ) - meanMax ξ n x|} ≤ ENNReal.ofReal ε := by
    intro ξ hξ n x
    exact tail _ _ (fun k => abs_nonneg _) (integ _ (law_fin ξ n x) _) hC hε (dev ξ hβ hξ n x)
  refine ⟨C/ε, key, ?_⟩
  intro Ω _ P _ ξ _ hξ n x
  calc _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hξ] with ω hω using key (ξ ω) hω n x
    _ = _ := by simp
