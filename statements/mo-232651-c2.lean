-- corrects: mo-232651
import Mathlib

/-!
# Maurer–Cartan 扭曲保持滤过拟同构
MathOverflow 232651，Dolgushev, arXiv:math/0504420, §2.4, Condition 1 与 Proposition 1.

对任意完备滤过 DGLA 证明，因而也适用于原题中满足这些条件的 CDGA 扩张后的
多向量场与多微分算子。取特征零情形的底域 ℚ（可限制标量）。
采用悬移对称约定 Vⁱ = Lⁱ⁺¹，q(x,y) = (-1)ⁱ [x,y]。于是 MC 元的悬移次数为零。
-/

namespace OMA.S_mo_232651_c2

noncomputable section
open Finset Filter

def sign (i : ℤ) : ℚ := (-1 : ℚ) ^ i

/-- 总空间为滤过完备化。各齐次分量闭，每个商 V/Fᵖ 是其像的内直和，允许无界分次。 -/
structure DGLA (V : Type) [AddCommGroup V] [Module ℚ V] where
  gr : ℤ → Submodule ℚ V
  fil : ℕ → Submodule ℚ V
  full : fil 0 = ⊤
  down : Antitone fil
  gradedQuot : ∀ p, DirectSum.IsInternal (fun i => (gr i).map (fil p).mkQ)
  sep : ∀ z, (∀ p, z ∈ fil p) → z = 0
  complete : ∀ u : ℕ → V, (∀ n, u (n+1) - u n ∈ fil n) →
    ∃ z, ∀ n, z - u n ∈ fil n
  closed : ∀ i z, (∀ p, ∃ x ∈ gr i, z - x ∈ fil p) → z ∈ gr i
  d : V →ₗ[ℚ] V
  q : V →ₗ[ℚ] V →ₗ[ℚ] V
  df : ∀ {p x}, x ∈ fil p → d x ∈ fil p
  qf : ∀ {p r x y}, x ∈ fil p → y ∈ fil r → q x y ∈ fil (p+r)
  dg : ∀ {i x}, x ∈ gr i → d x ∈ gr (i+1)
  qg : ∀ {i j x y}, x ∈ gr i → y ∈ gr j → q x y ∈ gr (i+j+1)
  dd : ∀ x, d (d x) = 0
  symm : ∀ {i j x y}, x ∈ gr i → y ∈ gr j → q x y = sign (i*j) • q y x
  deriv : ∀ {i j x y}, x ∈ gr i → y ∈ gr j →
    d (q x y) + q (d x) y + sign i • q x (d y) = 0
  jac : ∀ {i j k x y z}, x ∈ gr i → y ∈ gr j → z ∈ gr k →
    q x (q y z) + sign (i+j+i*j) • q y (q x z) + sign i • q (q x y) z = 0

variable {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

def MC (G : DGLA A) (w : A) : Prop :=
  w ∈ G.gr 0 ∧ w ∈ G.fil 1 ∧ G.d w + (1/2 : ℚ) • G.q w w = 0

def twist (G : DGLA A) (w : A) := G.d + G.q w

def Sums (G : DGLA A) (s : ℕ → A) (z : A) : Prop :=
  ∀ p, ∀ᶠ n in atTop, z - ∑ j ∈ range n, s j ∈ G.fil p

def depth (G : DGLA A) : List A → ℕ → Prop
  | [], p => p = 0
  | x :: xs, p => ∃ i j, p = i+j ∧ x ∈ G.fil i ∧ depth G xs j

abbrev Args (V : Type) := List (ℤ × V)

def wt (xs : Args A) : ℤ := (xs.map Prod.fst).sum

def vals (xs : Args A) : List A := xs.map Prod.snd

def homogeneous (G : DGLA A) (xs : Args A) : Prop := ∀ x ∈ xs, x.2 ∈ G.gr x.1

/-- 非空列表给出每一阶的对称多线性分量，空列表存放常数项。 -/
structure Taylor (G : DGLA A) (H : DGLA B) (f : List A → B) : Prop where
  add : ∀ l r x y, f (l ++ (x+y) :: r) = f (l ++ x :: r) + f (l ++ y :: r)
  smul : ∀ l r (c : ℚ) x, f (l ++ (c • x) :: r) = c • f (l ++ x :: r)
  swap : ∀ l r {i j x y}, x ∈ G.gr i → y ∈ G.gr j →
    f (l ++ x :: y :: r) = sign (i*j) • f (l ++ y :: x :: r)
  graded : ∀ xs, homogeneous G xs → f (vals xs) ∈ H.gr (wt xs)
  filt : ∀ {xs p}, depth G xs p → f xs ∈ H.fil p

abbrev Split (V : Type) := ℚ × Args V × Args V

/-- 带 Koszul 符号的所有二分。重复的自变量仍按位置区分。 -/
def splits : Args A → List (Split A)
  | [] => [(1, [], [])]
  | x :: xs =>
    (splits xs).map (fun s => (s.1, x :: s.2.1, s.2.2)) ++
    (splits xs).map (fun s => (s.1 * sign (x.1 * wt s.2.1), s.2.1, x :: s.2.2))

def proper (xs : Args A) :=
  (splits xs).filter (fun s => !s.2.1.isEmpty && !s.2.2.isEmpty)

def src (G : DGLA A) (d : A →ₗ[ℚ] A) : Args A → A
  | [x] => d x.2
  | [x,y] => G.q x.2 y.2
  | _ => 0

/-- 所有正元数的 L∞ 态射恒等式，即 Q'F = FQ 在余生成元上的投影。 -/
def Intertwines (G : DGLA A) (H : DGLA B) (d : A →ₗ[ℚ] A) (e : B →ₗ[ℚ] B)
    (f : List A → B) : Prop :=
  ∀ xs : Args A, xs ≠ [] → homogeneous G xs →
    e (f (vals xs)) + (1/2 : ℚ) • ((proper xs).map (fun s =>
      s.1 • H.q (f (vals s.2.1)) (f (vals s.2.2)))).sum =
    ((splits xs).map (fun s => s.1 • f (src G d s.2.1 :: vals s.2.2))).sum

def coeff (f : List A → B) (a : A) (xs : List A) (j : ℕ) : B :=
  (j.factorial : ℚ)⁻¹ • f (List.replicate j a ++ xs)

/-- 锥的第 i 次是 Aⁱ ⊕ Bⁱ⁻¹，整体平移不影响正合性。 -/
def layer (G : DGLA A) (H : DGLA B) (i : ℤ) (p : ℕ) : Submodule ℚ (A × B) :=
  (G.gr i ⊓ G.fil p).prod (H.gr (i-1) ⊓ H.fil p)

def cone (d : A →ₗ[ℚ] A) (e : B →ₗ[ℚ] B) (f : List A → B) (z : A × B) :=
  (d z.1, f [z.1] - e z.2)

/-- 各 Fᵖ 上的拟同构，以线性分量的映射锥正合表示。p = 0 包含整个复形。 -/
def FilteredQI (G : DGLA A) (H : DGLA B) (d : A →ₗ[ℚ] A) (e : B →ₗ[ℚ] B)
    (f : List A → B) : Prop :=
  ∀ i p z, z ∈ layer G H i p → cone d e f z = 0 →
    ∃ u ∈ layer G H (i-1) p, cone d e f u = z

/-- 空列表的和为像 MC 元，其余列表给出扭曲态射的所有 Taylor 分量。 -/
theorem main : ∀ (A B : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (G : DGLA A) (H : DGLA B) (f : List A → B),
    f [] = 0 → Taylor G H f → Intertwines G H G.d H.d f →
    FilteredQI G H G.d H.d f → ∀ w, MC G w →
    ∃ t : List A → B, (∀ xs, Sums H (coeff f w xs) (t xs)) ∧
      MC H (t []) ∧ Taylor G H t ∧
      Intertwines G H (twist G w) (twist H (t [])) t ∧
      FilteredQI G H (twist G w) (twist H (t [])) t := by sorry

end
end OMA.S_mo_232651_c2


