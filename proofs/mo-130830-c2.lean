import OMAStatements.S_mo_130830_c2

/-!
取三个生成元的自由群，赋予离散拓扑。它可数，因此是第二可数的零维 Lie 群。
在两个二维复空间的直和上，让前两个生成元只在第一块上作行列式为 1 的变换，
第三个生成元交换两块。张量平方中的两条外平方线分成平凡线与符号线。
对称平方合成一个六维分量，两个交叉块给出两个四维分量。
这两个四维分量也可用交换生成元的迹区分，其值分别为 2 和 -2。
-/

open OMA.S_mo_130830_c2
open scoped Manifold ContDiff
noncomputable section

namespace FiveBlocks

abbrev F := FreeGroup (Fin 3)

abbrev RepN (n : ℕ) := Representation ℂ F (V n)
abbrev AutN (n : ℕ) := V n ≃ₗ[ℂ] V n

def forget (n : ℕ) : AutN n →* Module.End ℂ (V n) where
  toFun e := e.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def mkRep {n : ℕ} (u j s : AutN n) : RepN n :=
  (forget n).comp (FreeGroup.lift ![u,j,s])

lemma onGen {n : ℕ} (u j s : AutN n) (i : Fin 3) (x : V n) :
    mkRep u j s (FreeGroup.of i) x = (![u,j,s] i) x := by
  simp only [mkRep, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  rfl

abbrev E₀ := Fin 0 → ℝ

/- 剪切、四分之一转和交换两块给出自由群的表示。
   A 记录两个行列式线的差，B 是两块的对称平方之和，
   C、D 是两个交叉块的对称、反对称组合。 -/

def uR : AutN 4 where
  toFun x := ![x 0 + x 1, x 1, x 2, x 3]
  invFun x := ![x 0 - x 1, x 1, x 2, x 3]
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' a x := by funext i; fin_cases i <;> simp; ring
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def jR : AutN 4 where
  toFun x := ![x 1, -x 0, x 2, x 3]
  invFun x := ![-x 1, x 0, x 2, x 3]
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def sR : AutN 4 where
  toFun x := ![x 2, x 3, x 0, x 1]
  invFun x := ![x 2, x 3, x 0, x 1]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def sA : AutN 1 where
  toFun x := ![-x 0]
  invFun x := ![-x 0]
  map_add' x y := by funext i; fin_cases i; simp; ring
  map_smul' a x := by funext i; fin_cases i; simp
  left_inv x := by funext i; fin_cases i; simp
  right_inv x := by funext i; fin_cases i; simp

def uB : AutN 6 where
  toFun x := ![x 0 + 2 * x 1 + x 2, x 1 + x 2, x 2, x 3, x 4, x 5]
  invFun x := ![x 0 - 2 * x 1 + x 2, x 1 - x 2, x 2, x 3, x 4, x 5]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring
  left_inv x := by funext i; fin_cases i <;> simp; ring
  right_inv x := by funext i; fin_cases i <;> simp; ring

def jB : AutN 6 where
  toFun x := ![x 2, -x 1, x 0, x 3, x 4, x 5]
  invFun x := ![x 2, -x 1, x 0, x 3, x 4, x 5]
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def sB : AutN 6 where
  toFun x := ![x 3, x 4, x 5, x 0, x 1, x 2]
  invFun x := ![x 3, x 4, x 5, x 0, x 1, x 2]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def uX : AutN 4 where
  toFun x := ![x 0 + x 2, x 1 + x 3, x 2, x 3]
  invFun x := ![x 0 - x 2, x 1 - x 3, x 2, x 3]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def jX : AutN 4 where
  toFun x := ![x 2, x 3, -x 0, -x 1]
  invFun x := ![-x 2, -x 3, x 0, x 1]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def sC : AutN 4 where
  toFun x := ![x 0, x 2, x 1, x 3]
  invFun x := ![x 0, x 2, x 1, x 3]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def sD : AutN 4 where
  toFun x := ![-x 0, -x 2, -x 1, -x 3]
  invFun x := ![-x 0, -x 2, -x 1, -x 3]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def R : RepN 4 := mkRep uR jR sR
def A : RepN 1 := mkRep 1 1 sA
def B : RepN 6 := mkRep uB jB sB
def C : RepN 4 := mkRep uX jX sC
def D : RepN 4 := mkRep uX jX sD

abbrev Blocks := ℂ × V 1 × V 6 × V 4 × V 4
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def splitMap (m : Mat) : Blocks :=
  (m 0 1 - m 1 0 + (m 2 3 - m 3 2),
   ![m 0 1 - m 1 0 - (m 2 3 - m 3 2)],
   ![2 * m 0 0, m 0 1 + m 1 0, 2 * m 1 1, 2 * m 2 2, m 2 3 + m 3 2, 2 * m 3 3],
   ![m 0 2 + m 2 0, m 0 3 + m 3 0, m 1 2 + m 2 1, m 1 3 + m 3 1],
   ![m 0 2 - m 2 0, m 0 3 - m 3 0, m 1 2 - m 2 1, m 1 3 - m 3 1])

def joinMap (z : Blocks) : Mat :=
  let (t, a, b, c, d) := z
  !![b 0 / 2, (2 * b 1 + t + a 0) / 4, (c 0 + d 0) / 2, (c 1 + d 1) / 2;
     (2 * b 1 - t - a 0) / 4, b 2 / 2, (c 2 + d 2) / 2, (c 3 + d 3) / 2;
     (c 0 - d 0) / 2, (c 2 - d 2) / 2, b 3 / 2, (2 * b 4 + t - a 0) / 4;
     (c 1 - d 1) / 2, (c 3 - d 3) / 2, (2 * b 4 - t + a 0) / 4, b 5 / 2]

set_option maxHeartbeats 1200000 in
def T : Mat ≃ₗ[ℂ] Blocks where
  toFun := splitMap
  invFun := joinMap
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp [splitMap]; ring
    all_goals funext i; fin_cases i <;> simp [splitMap] <;> ring
  map_smul' a x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp [splitMap]; ring
    all_goals funext i; fin_cases i <;> simp [splitMap] <;> ring
  left_inv m := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [joinMap, splitMap] <;> ring
  right_inv z := by
    obtain ⟨t,a,b,c,d⟩ := z
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp [joinMap, splitMap]; ring
    all_goals funext i; fin_cases i <;> simp [joinMap, splitMap] <;> ring

def act (g : F) (z : Blocks) : Blocks :=
  (z.1, A g z.2.1, B g z.2.2.1, C g z.2.2.2.1, D g z.2.2.2.2)

lemma act_one (z : Blocks) : act 1 z = z := by simp [act]
lemma act_mul (g h : F) (z : Blocks) : act (g * h) z = act g (act h z) := by
  simp [act]

def compatible (g : F) : Prop :=
  ∀ x y, T (Matrix.vecMulVec (R g x) (R g y)) = act g (T (Matrix.vecMulVec x y))

set_option maxHeartbeats 1500000 in
lemma gen_compatible (i : Fin 3) : compatible (FreeGroup.of i) := by
  intro x y
  simp only [act, R, A, B, C, D, onGen]
  fin_cases i
  all_goals
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp [T, splitMap, Matrix.vecMulVec, uR, jR, sR]; ring
    all_goals
      funext k
      fin_cases k <;>
        simp [T, splitMap, Matrix.vecMulVec, uR, jR, sR, sA, uB, jB, sB, uX, jX, sC, sD] <;> ring

lemma decomposition : Splits R A B C D := by
  refine ⟨T, ?_⟩
  change ∀ g, compatible g
  intro g
  induction g using FreeGroup.induction_on with
  | C1 => intro x y; simp [act_one]
  | of i => exact gen_compatible i
  | mul g h hg hh =>
    unfold compatible at hg hh
    intro x y
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, hh, act_mul]
  | inv_of i hi =>
    intro x y
    let g : F := FreeGroup.of i
    have h := hi (R g⁻¹ x) (R g⁻¹ y)
    change T (Matrix.vecMulVec (R g (R g⁻¹ x)) (R g (R g⁻¹ y))) = act g _ at h
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    change T (Matrix.vecMulVec (R g⁻¹ x) (R g⁻¹ y)) = act g⁻¹ (T (Matrix.vecMulVec x y))
    change T (Matrix.vecMulVec x y) = act g _ at h
    rw [h, ← act_mul, inv_mul_cancel, act_one]

/- 不变子空间的判据。先从一个坐标向量生成全空间。
   若该向量不在子空间内，则用剪切减去恒等来提取坐标，证明它们全为零。 -/

def Stable {n : ℕ} (W : Submodule ℂ (V n)) (f : AutN n) : Prop :=
  ∀ x ∈ W, f x ∈ W

lemma by_generators [TopologicalSpace F] [DiscreteTopology F]
    {n : ℕ} (u j s : AutN n) (hn : 0 < n)
    (h : ∀ W : Submodule ℂ (V n), Stable W u → Stable W j → Stable W s →
      W = ⊥ ∨ W = ⊤) : Irrep (mkRep u j s) := by
  refine ⟨hn, fun _ => continuous_of_discreteTopology, ?_⟩
  intro W hw
  apply h W
  · intro x hx
    simpa only [onGen, Matrix.cons_val_zero] using hw (FreeGroup.of 0) x hx
  · intro x hx
    have t := hw (FreeGroup.of 1) x hx
    rw [onGen] at t
    exact t
  · intro x hx
    have t := hw (FreeGroup.of 2) x hx
    rw [onGen] at t
    exact t

lemma missing {n : ℕ} {W : Submodule ℂ (V n)} {v : V n}
    (hv : v ∉ W) {c : ℂ} (h : c • v ∈ W) : c = 0 := by
  by_contra hc
  exact hv ((W.smul_mem_iff hc).mp h)

lemma full4 (W : Submodule ℂ (V 4))
    (h₀ : ![1,0,0,0] ∈ W) (h₁ : ![0,1,0,0] ∈ W)
    (h₂ : ![0,0,1,0] ∈ W) (h₃ : ![0,0,0,1] ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  have e : x = x 0 • ![1,0,0,0] + x 1 • ![0,1,0,0] +
      x 2 • ![0,0,1,0] + x 3 • ![0,0,0,1] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h₀) (W.smul_mem _ h₁))
    (W.smul_mem _ h₂)) (W.smul_mem _ h₃)

lemma irredR [TopologicalSpace F] [DiscreteTopology F] : Irrep R := by
  apply by_generators uR jR sR (by decide)
  intro W hu hj hs
  by_cases he : ![1,0,0,0] ∈ W
  · right
    have h₁ : ![0,1,0,0] ∈ W := by
      simpa [jR] using W.neg_mem (hj _ he)
    apply full4 W he h₁
    · simpa [sR] using hs _ he
    · simpa [sR] using hs _ h₁
  left
  have zero₁ : ∀ x ∈ W, x 1 = 0 := by
    intro x hx
    apply missing he
    have e : x 1 • ![1,0,0,0] = uR x - x := by
      funext i
      fin_cases i <;> simp [uR]
    rw [e]
    exact W.sub_mem (hu _ hx) hx
  have zero₀ : ∀ x ∈ W, x 0 = 0 := by
    intro x hx
    simpa [jR] using zero₁ _ (hj _ hx)
  apply bot_unique
  intro x hx
  change x = 0
  funext i
  fin_cases i
  · exact zero₀ x hx
  · exact zero₁ x hx
  · exact zero₀ _ (hs _ hx)
  · exact zero₁ _ (hs _ hx)

lemma cross_simple (W : Submodule ℂ (V 4))
    (hu : Stable W uX) (hj : Stable W jX) (hs : Stable W sC) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases he : ![1,0,0,0] ∈ W
  · right
    have h₂ : ![0,0,1,0] ∈ W := by
      simpa [jX] using W.neg_mem (hj _ he)
    have h₁ : ![0,1,0,0] ∈ W := by
      simpa [sC] using hs _ h₂
    have h₃ : ![0,0,0,1] ∈ W := by
      simpa [jX] using W.neg_mem (hj _ h₁)
    exact full4 W he h₁ h₂ h₃
  left
  have zero₃ : ∀ x ∈ W, x 3 = 0 := by
    intro x hx
    apply missing he
    let y := sC (uX x - x)
    have hy : y ∈ W := hs _ (W.sub_mem (hu _ hx) hx)
    have e : x 3 • ![1,0,0,0] = uX y - y := by
      funext i
      fin_cases i <;> simp [y, sC, uX]
    rw [e]
    exact W.sub_mem (hu _ hy) hy
  have zero₁ : ∀ x ∈ W, x 1 = 0 := by
    intro x hx
    simpa [jX] using zero₃ _ (hj _ hx)
  have zero₂ : ∀ x ∈ W, x 2 = 0 := fun _ hx => zero₁ _ (hs _ hx)
  apply bot_unique
  intro x hx
  change x = 0
  funext i
  fin_cases i
  · simpa [jX] using zero₂ _ (hj _ hx)
  · exact zero₁ x hx
  · exact zero₂ x hx
  · exact zero₃ x hx

lemma full6 (W : Submodule ℂ (V 6))
    (h₀ : ![1,0,0,0,0,0] ∈ W) (h₁ : ![0,1,0,0,0,0] ∈ W)
    (h₂ : ![0,0,1,0,0,0] ∈ W) (h₃ : ![0,0,0,1,0,0] ∈ W)
    (h₄ : ![0,0,0,0,1,0] ∈ W) (h₅ : ![0,0,0,0,0,1] ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  have e : x = x 0 • ![1,0,0,0,0,0] + x 1 • ![0,1,0,0,0,0] +
      x 2 • ![0,0,1,0,0,0] + x 3 • ![0,0,0,1,0,0] +
      x 4 • ![0,0,0,0,1,0] + x 5 • ![0,0,0,0,0,1] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
    (W.smul_mem _ h₀) (W.smul_mem _ h₁)) (W.smul_mem _ h₂)) (W.smul_mem _ h₃))
    (W.smul_mem _ h₄)) (W.smul_mem _ h₅)

lemma irredB [TopologicalSpace F] [DiscreteTopology F] : Irrep B := by
  apply by_generators uB jB sB (by decide)
  intro W hu hj hs
  by_cases he : ![1,0,0,0,0,0] ∈ W
  · right
    have h₂ : ![0,0,1,0,0,0] ∈ W := by
      simpa [jB] using hj _ he
    have h₁ : ![0,1,0,0,0,0] ∈ W := by
      have e : (![0,1,0,0,0,0] : V 6) =
          uB ![0,0,1,0,0,0] - ![0,0,1,0,0,0] - ![1,0,0,0,0,0] := by
        funext i
        fin_cases i <;> simp [uB]
      rw [e]
      exact W.sub_mem (W.sub_mem (hu _ h₂) h₂) he
    apply full6 W he h₁ h₂
    · simpa [sB] using hs _ he
    · simpa [sB] using hs _ h₁
    · simpa [sB] using hs _ h₂
  left
  have zero₂ : ∀ x ∈ W, x 2 = 0 := by
    intro x hx
    let y := uB x - x
    have hy : y ∈ W := W.sub_mem (hu _ hx) hx
    have e : (2 * x 2) • ![1,0,0,0,0,0] = uB y - y := by
      funext i
      have t₁ : Matrix.vecHead (Matrix.vecTail x) = x 1 := rfl
      have t₂ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail x)) = x 2 := rfl
      fin_cases i <;> simp [y, uB, t₁, t₂]
    have hm : (2 * x 2) • ![1,0,0,0,0,0] ∈ W := e.symm ▸ W.sub_mem (hu _ hy) hy
    exact (mul_eq_zero.mp (missing he hm)).resolve_left (by norm_num)
  have zero₀ : ∀ x ∈ W, x 0 = 0 := fun _ hx => zero₂ _ (hj _ hx)
  have zero₁ : ∀ x ∈ W, x 1 = 0 := by
    intro x hx
    have h : x 0 + 2 * x 1 + x 2 = 0 := zero₀ _ (hu _ hx)
    rw [zero₀ _ hx, zero₂ _ hx, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  apply bot_unique
  intro x hx
  change x = 0
  funext i
  fin_cases i
  · exact zero₀ x hx
  · exact zero₁ x hx
  · exact zero₂ x hx
  · exact zero₀ _ (hs _ hx)
  · exact zero₁ _ (hs _ hx)
  · exact zero₂ _ (hs _ hx)

section Summands

variable [TopologicalSpace F] [DiscreteTopology F]

lemma summandA : NontrivialIrrep A := by
  constructor
  · apply by_generators 1 1 sA (by decide)
    intro W _ _ _
    by_cases he : ![1] ∈ W
    · right
      apply top_unique
      intro x _
      have e : x = x 0 • ![1] := by funext i; fin_cases i; simp
      rw [e]
      exact W.smul_mem _ he
    left
    apply bot_unique
    intro x hx
    have e : x 0 • ![1] = x := by funext i; fin_cases i; simp
    have h : x 0 = 0 := missing he (by rw [e]; exact hx)
    change x = 0
    funext i
    fin_cases i
    exact h
  · refine ⟨FreeGroup.of 2, ![1], ?_⟩
    rw [A, onGen]
    intro h
    have t : (-1 : ℂ) = 1 := congrFun h 0
    norm_num at t

lemma summandB : NontrivialIrrep B := by
  refine ⟨irredB, FreeGroup.of 2, ![1,0,0,0,0,0], ?_⟩
  rw [B, onGen]
  intro h
  exact zero_ne_one (α := ℂ) (congrFun h 0)

lemma summandC : NontrivialIrrep C := by
  refine ⟨by_generators uX jX sC (by decide) cross_simple,
    FreeGroup.of 0, ![0,0,1,0], ?_⟩
  rw [C, onGen]
  intro h
  have t : (0 : ℂ) + 1 = 0 := congrFun h 0
  norm_num at t

lemma summandD : NontrivialIrrep D := by
  constructor
  · apply by_generators uX jX sD (by decide)
    intro W hu hj hs
    apply cross_simple W hu hj
    intro x hx
    simpa [sD, sC] using W.neg_mem (hs _ hx)
  · refine ⟨FreeGroup.of 0, ![0,0,1,0], ?_⟩
    rw [D, onGen]
    intro h
    have t : (0 : ℂ) + 1 = 0 := congrFun h 0
    norm_num at t

end Summands

end FiveBlocks

open FiveBlocks

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130830_c2.main) := by
  intro claim
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  let : ChartedSpace E₀ F := ChartedSpace.ofDiscreteTopology
  let : LieGroup 𝓘(ℝ, E₀) ∞ F :=
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  obtain ⟨k, hk⟩ := claim E₀ F 4 1 6 4 4 R A B C D
    irredR summandA summandB summandC summandD decomposition
  norm_num at hk
  rcases le_or_gt k 83 with h | h
  · have hi := Nat.pow_le_pow_left h 2
    omega
  · have lo := Nat.pow_le_pow_left (show 84 ≤ k by omega) 2
    omega

end
