-- corrects: mo-387504
import Mathlib

/-!
# 单结点曲线上半稳定丛的非半稳定限制

https://mathoverflow.net/questions/387504 的最后两问，统一对每个秩 r ≥ 2 构造例子。

固定复射影平面中的两条直线 XY = 0，以交点为各分支的原点。
以下直接使用仿射覆盖的坐标环和模给出曲线、向量丛与子层的下降数据。
U 是去掉两个无穷远点的图，其环为 ℂ[x,y]/(xy)，即在原点常数项
相同的多项式对。V 是去掉结点的图，其环为两个 ℂ[t⁻¹] 的直积。
二者都嵌入交集的环 R，限制即包含映射。两分支的参数分别记为 t。
-/
namespace OMA.S_mo_387504_c2
noncomputable section
open LaurentPolynomial

abbrev L := LaurentPolynomial ℂ
abbrev R := L × L
abbrev Sections (r : ℕ) := Fin r → R

def regular (atNode : Bool) (f : L) : Prop :=
  ∀ n : ℤ, (if atNode then n < 0 else 0 < n) → f.coeff n = 0

/-- 两个仿射图的坐标环，均用它们到交集的限制表示。 -/
def chart (b : Bool) : Subalgebra ℂ R where
  carrier := {f | regular b f.1 ∧ regular b f.2 ∧ (b = true → f.1.coeff 0 = f.2.coeff 0)}
  zero_mem' := by simp [regular]
  one_mem' := by
    have h : regular b 1 := by
      intro n hn
      have hne : (0 : ℤ) ≠ n := by split at hn <;> omega
      rw [← T_zero, T_apply, if_neg hne]
    exact ⟨h, h, fun _ => rfl⟩
  add_mem' := by
    rintro a c ⟨ha, ha', ea⟩ ⟨hc, hc', ec⟩
    exact ⟨fun n hn => by simp [ha n hn, hc n hn],
      fun n hn => by simp [ha' n hn, hc' n hn],
      fun hb => by simp [ea hb, ec hb]⟩
  mul_mem' := by
    have mul : ∀ f g : L, regular b f → regular b g →
        regular b (f*g) ∧ (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
      intro f g hf hg
      have formula (n : ℤ) (hn : if b then n ≤ 0 else 0 ≤ n) :
          (f*g).coeff n = f.coeff 0 * g.coeff n := by
        rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single 0]
        · simp
        · intro i hi hne
          have hi' := Finsupp.mem_support_iff.mp hi
          have h := mt (hf i) hi'
          rw [hg (-i + n) (by cases b <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega),
            mul_zero]
        · intro h
          simp [Finsupp.notMem_support_iff.mp h]
      refine ⟨fun n hn => ?_, formula 0 (by simp)⟩
      rw [formula n (by cases b <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega),
        hg n hn, mul_zero]
    rintro a c ⟨ha, ha', ea⟩ ⟨hc, hc', ec⟩
    obtain ⟨p, ep⟩ := mul _ _ ha hc
    obtain ⟨q, eq⟩ := mul _ _ ha' hc'
    exact ⟨p, q, fun hb => ep.trans (by rw [ea hb, ec hb, ← eq]; rfl)⟩
  algebraMap_mem' := by
    intro z
    have h : regular b (algebraMap ℂ L z) := by
      intro n hn
      have hne : n ≠ 0 := by split at hn <;> omega
      simp [LaurentPolynomial.algebraMap_apply, hne]
    exact ⟨h, h, fun _ => rfl⟩

/-- 在 U 的标架中表示交集上的截面。g 将其变换到所选图的标架。 -/
def localSections {r : ℕ} (b : Bool) (g : Matrix (Fin r) (Fin r) R) : Submodule ℂ (Sections r) where
  carrier := {s | ∀ i, g.mulVec s i ∈ chart b}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro s t hs ht i
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact (chart b).add_mem (hs i) (ht i)
  smul_mem' := by
    intro a s hs i
    rw [Matrix.mulVec_smul, Pi.smul_apply]
    exact (chart b).toSubmodule.smul_mem a (hs i)

/-- 两张仿射图上的自由模沿交集上的同构粘合。过渡矩阵从 V 标架到 U 标架。 -/
structure Bundle (r : ℕ) where
  transition : (Matrix (Fin r) (Fin r) R)ˣ

variable {r : ℕ}

def Bundle.onU (_E : Bundle r) := localSections (r := r) true 1
def Bundle.onV (E : Bundle r) := localSections false E.transition.inv

/-- U 与 V 上的子模在交集上局部化成同一子模。两个图都是 Noetherian，
故这些恰是丛的凝聚子层。允许只支撑在一个分支上的子层。 -/
structure Subsheaf (E : Bundle r) where
  u : Submodule ℂ (Sections r)
  v : Submodule ℂ (Sections r)
  inU : u ≤ E.onU
  inV : v ≤ E.onV
  modU : ∀ a ∈ chart true, ∀ s ∈ u, a • s ∈ u
  modV : ∀ a ∈ chart false, ∀ s ∈ v, a • s ∈ v
  glue : Submodule.span R (u : Set (Sections r)) = Submodule.span R (v : Set (Sections r))

/-- 仿射覆盖的 Čech 上同调。W 为交集上的截面模，H⁰ 为交，H¹ 为余核。 -/
def euler (u v W : Submodule ℂ (Sections r)) : ℤ :=
  (Module.finrank ℂ ↥(u ⊓ v) : ℤ) -
    Module.finrank ℂ (↥W ⧸ (u ⊔ v).comap W.subtype)

def Bundle.chi (E : Bundle r) := euler E.onU E.onV ⊤

def Subsheaf.overlap {E : Bundle r} (F : Subsheaf E) :=
  (Submodule.span R (F.u : Set (Sections r))).restrictScalars ℂ

def Subsheaf.chi {E : Bundle r} (F : Subsheaf E) := euler F.u F.v F.overlap

/-- 投影到一条分支后在其函数域上取秩。 -/
def branchRank (p : R → L) (W : Submodule ℂ (Sections r)) : ℕ :=
  let K := FractionRing L
  Module.finrank K (Submodule.span K ((fun s : Sections r =>
    fun i => algebraMap L K (p (s i))) '' (W : Set (Sections r))))

def Bundle.semistable (E : Bundle r) (w : ℚ) : Prop :=
  0 < w ∧ w < 1 ∧ ∀ F : Subsheaf E,
    (r : ℚ) * F.chi ≤ (E.chi : ℚ) *
      (w * branchRank Prod.fst F.overlap + (1-w) * branchRank Prod.snd F.overlap)

/-- 限制到第一条直线，即过渡矩阵逐项投影到 R 的第一个因子。 -/
def Bundle.first (E : Bundle r) : Matrix (Fin r) (Fin r) L :=
  E.transition.val.map Prod.fst

/-- 仿射图上有左逆的正则矩阵，表示局部直和因子的嵌入。 -/
def directInclusion {k : ℕ} (b : Bool) (A : Matrix (Fin r) (Fin k) L) : Prop :=
  (∀ i j, regular b (A i j)) ∧
  ∃ B : Matrix (Fin k) (Fin r) L, (∀ i j, regular b (B i j)) ∧ B * A = 1

/-- 射影直线上的子丛。g 是子丛从 V 到 U 的过渡矩阵，行列式给出次数，
A 和 B 是两个图上的嵌入。仿射直线上有限生成投射模自由，故可取全图标架。 -/
def hasSubbundle (G : Matrix (Fin r) (Fin r) L) (k : ℕ) (e : ℤ) : Prop :=
  ∃ (g : Matrix (Fin k) (Fin k) L) (c : ℂ) (A B : Matrix (Fin r) (Fin k) L),
    c ≠ 0 ∧ g.det = C c * T e ∧ directInclusion true A ∧ directInclusion false B ∧
    A * g = G * B

/-- 过渡矩阵的行列式是 Laurent 单位 c t^d，d 为丛的次数。 -/
def lineSemistable (G : Matrix (Fin r) (Fin r) L) : Prop :=
  ∀ (d : ℤ) (c : ℂ), c ≠ 0 → G.det = C c * T d →
    ∀ (k : ℕ) (e : ℤ), 0 < k → k < r → hasSubbundle G k e →
      (r : ℤ) * e ≤ (k : ℤ) * d

/-- 同一族例子对所有有理极化都有效。秩二时 wχ 为整数。 -/
theorem main : ∀ r : ℕ, 2 ≤ r → ∃ E : Bundle r,
    E.chi = 0 ∧ (∀ w : ℚ, 0 < w → w < 1 → E.semistable w) ∧
    ¬ lineSemistable E.first := by sorry

end
end OMA.S_mo_387504_c2
