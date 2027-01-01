import OMAStatements.S_mo_218860_c2

open OMA.S_mo_218860_c2

private theorem midpoint_identity {m : ℕ} (A : Matrix (Fin m) (Fin 5) ℝ)
    (x y : ℝ × ℝ) :
    A.mulVec (quadratic x) - A.mulVec (quadratic y) =
    (x.1-y.1) • A.mulVec ![1,0,2*((x.1+y.1)/2),(x.2+y.2)/2,0] +
    (x.2-y.2) • A.mulVec ![0,1,0,(x.1+y.1)/2,2*((x.2+y.2)/2)] := by
  rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1
  funext i
  fin_cases i <;> simp [quadratic] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_218860_c2.main := by
  constructor
  · intro m A
    constructor
    · intro hinj u v a b h
      have e := midpoint_identity A (u+a/2,v+b/2) (u-a/2,v-b/2)
      dsimp only at e
      rw [show u+a/2-(u-a/2) = a by ring, show v+b/2-(v-b/2) = b by ring,
          show (u+a/2+(u-a/2))/2 = u by ring, show (v+b/2+(v-b/2))/2 = v by ring, h] at e
      have he := hinj (sub_eq_zero.mp e)
      change (u+a/2,v+b/2) = (u-a/2,v-b/2) at he
      simp only [Prod.mk.injEq] at he
      constructor <;> linarith
    · intro h x y e
      have he := sub_eq_zero.mpr e
      change A.mulVec (quadratic x) - A.mulVec (quadratic y) = 0 at he
      rw [midpoint_identity] at he
      obtain ⟨ha,hb⟩ := h _ _ _ _ he
      exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
  · intro d m p A
    constructor
    · intro hi K hK f ε hε
      apply ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints _ f hK hε
      intro x y hxy
      have hn : A.mulVec (veronese x) ≠ A.mulVec (veronese y) := fun e => hxy (hi e)
      obtain ⟨i,hi'⟩ := Function.ne_iff.mp hn
      exact ⟨_, ⟨row A i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩, hi'⟩
    · intro h x y he
      have same : ∀ g ∈ Algebra.adjoin ℝ (Set.range (row A)), g x = g y := by
        intro g hg
        induction hg using Algebra.adjoin_induction with
        | mem g hg =>
          obtain ⟨i,rfl⟩ := hg
          exact congrFun he i
        | algebraMap r => rfl
        | add a b _ _ ha hb => simp only [ContinuousMap.add_apply, ha, hb]
        | mul a b _ _ ha hb => simp only [ContinuousMap.mul_apply, ha, hb]
      funext j
      by_contra hne
      have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨g,hg,hg'⟩ := h {x,y} ((Set.finite_singleton y).insert x).isCompact
        ⟨fun z => z j, continuous_apply j⟩ (|x j - y j| / 2) (by positivity)
      have hx := hg' x (by simp)
      have hy := hg' y (by simp)
      simp only [ContinuousMap.coe_mk, Real.norm_eq_abs, abs_lt, same g hg] at hx hy
      rcases le_total (x j) (y j) with hl|hl
      · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hx hy
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hx hy
        linarith
