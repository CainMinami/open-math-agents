-- corrects: mo-147288
import Mathlib

/-!
Andrei MF, Computing a 2D Fourier transform on a disk (CC BY-SA 3.0)
https://mathoverflow.net/questions/147288

对原帖算法问题给出一种可验证的解法。采用二维正号 type-2 NUFFT，
在过采样频率网格上用局部 Taylor 展开。参考低秩 NUFFT 思路
https://arxiv.org/abs/1701.04492 。不主张该算法在所有精度下最优。

输入 k 以周为单位，极坐标下为 (r cos φ, r sin φ)。内部使用角频率。
平移后的正方网格可以零填充，非零样本节点在包围圆盘的方形 [-1,1]² 内。
每个目标选相邻 FFT 格点，角频率余量逐坐标至多 1。增大零填充可
缩小频率间距。各目标可任意散布，也可落在同一个格点附近。

运算模型为按层制表并共享中间数组。第二分量计复数加权累加项，
每个四点蝶形输出计四项，每份调制输入和每个插值项各计一项。
网格、旋转因子、单项式与插值系数可在所有函数间共用，预计算另计。
输入调制、各层蝶形及最终插值均允许局部误差，按参与项的模之和
度量，避免以接近零的输出作分母。系数视为精确给定。精确运算取
fl = id、op 和 mix 均为普通点积、δ = 0。
-/

open MeasureTheory Set
open scoped Real
noncomputable section
namespace OMA.S_mo_147288_c2

abbrev Pt := ℝ × ℝ
abbrev Digit := Fin 2 × Fin 2
abbrev Grid (n : ℕ) := Fin n → Digit
abbrev Mode (p : ℕ) := Fin p × Fin p
abbrev DotRule (ι : Type) := (ι → ℂ) → (ι → ℂ) → ℂ
abbrev Butterfly := DotRule Digit

def turn (t : ℝ) := Complex.exp (Complex.I * (t : ℂ))
def wave (w x : Pt) := turn (w.1 * x.1 + w.2 * x.2)
def angular (k : Pt) : Pt := (2 * π * k.1, 2 * π * k.2)
def disk : Measure Pt := volume.restrict {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1}
def field (f : Pt → ℂ) (k : Pt) := ∫ x, f x * wave (angular k) x ∂disk

def src (a : Digit → Fin 2) : (n : ℕ) → Grid n → ℕ
  | 0, _ => 0
  | n+1, i => (a (i 0)).val * 2^n + src a n (Fin.tail i)

def dst (a : Digit → Fin 2) : (n : ℕ) → Grid n → ℕ
  | 0, _ => 0
  | n+1, i => (a (i 0)).val + 2 * dst a n (Fin.tail i)

def tw {n : ℕ} (b : Digit) (i : Grid (n+1)) :=
  turn (2 * π * (b.1.val * (src Prod.fst (n+1) i : ℝ) +
    b.2.val * (src Prod.snd (n+1) i : ℝ)) / 2^(n+1))

def fft (op : Butterfly) : (n : ℕ) → (Grid n → ℂ) → (Grid n → ℂ) × ℕ
  | 0, v => (v, 0)
  | n+1, v =>
    let sub := fun b : Digit => fft op n (fun i =>
      op (fun s => v (Fin.cons s i)) (fun s => tw b (Fin.cons s i)))
    (fun j => (sub (j 0)).1 (Fin.tail j),
     ∑ b : Digit, ((sub b).2 + Fintype.card (Grid n) * Fintype.card Digit))

structure Mesh where
  h : ℝ
  origin : Pt
  anchor : Pt

def node (g : Mesh) {n : ℕ} (i : Grid n) : Pt :=
  (g.origin.1 + g.h * src Prod.fst n i, g.origin.2 + g.h * src Prod.snd n i)

def binFreq (g : Mesh) {n : ℕ} (j : Grid n) : Pt :=
  (2 * π * dst Prod.fst n j / (g.h * 2^n), 2 * π * dst Prod.snd n j / (g.h * 2^n))

def offset (g : Mesh) {n : ℕ} (j : Grid n) (k : Pt) : Pt :=
  angular k - (g.anchor + binFreq g j)

def mono {p : ℕ} (q : Mode p) (x : Pt) : ℂ :=
  (x.1 : ℂ)^q.1.val * (x.2 : ℂ)^q.2.val

def coeff (d : ℝ) (a : ℕ) : ℂ := (Complex.I * (d : ℂ))^a / a.factorial
def weight {p : ℕ} (d : Pt) (q : Mode p) := coeff d.1 q.1.val * coeff d.2 q.2.val

def load (g : Mesh) {n p : ℕ} (v : Grid n → ℂ) (q : Mode p) (i : Grid n) :=
  v i * wave g.anchor (node g i) * mono q (node g i)

def factor (g : Mesh) {n p : ℕ} (j : Grid n) (k : Pt) (q : Mode p) :=
  wave (binFreq g j) g.origin * weight (offset g j k) q

def transform (op : Butterfly) (g : Mesh) (p : ℕ) (fl : ℂ → ℂ)
    (mix : DotRule (Mode p)) {n m : ℕ}
    (v : Grid n → ℂ) (k : Fin m → Pt) (j : Fin m → Grid n) : (Fin m → ℂ) × ℕ :=
  let table := fun q : Mode p => fft op n (fl ∘ load g v q)
  (fun t => mix (fun q => (table q).1 (j t)) (factor g (j t) (k t)),
   ∑ q : Mode p, ((table q).2 + Fintype.card (Grid n) + m))

def batch (op : Butterfly) (g : Mesh) (p : ℕ) (fl : ℂ → ℂ)
    (mix : DotRule (Mode p)) {n m b : ℕ}
    (v : Fin b → Grid n → ℂ) (k : Fin m → Pt) (j : Fin m → Grid n) :
    (Fin b → Fin m → ℂ) × ℕ :=
  let out := fun l => transform op g p fl mix (v l) k j
  (fun l => (out l).1, ∑ l, (out l).2)

def mass {n : ℕ} (μ : Grid n → Measure Pt) (s : Grid n → ℂ) (i : Grid n) : ℂ :=
  ((μ i).real univ : ℂ) * s i

def tailBound (p : ℕ) : ℝ := (p.succ : ℝ) * ((p.factorial : ℝ) * p)⁻¹
def kernelError (p : ℕ) := tailBound p * (2 + tailBound p)

def budget {n : ℕ} (μ : Grid n → Measure Pt) (s : Grid n → ℂ)
    (r e : Grid n → ℝ) (k : Pt) (p : ℕ) :=
  ∑ i, (e i + ‖s i‖ * ((|(angular k).1| + |(angular k).2|) * r i + kernelError p)) *
    (μ i).real univ

theorem main : ∀ {n m b p : ℕ} (g : Mesh) (op : Butterfly) (δ : ℝ)
    (fl : ℂ → ℂ) (mix : DotRule (Mode p))
    (f : Fin b → Pt → ℂ) (s : Fin b → Grid n → ℂ)
    (k : Fin m → Pt) (j : Fin m → Grid n)
    (μ : Grid n → Measure Pt) [∀ i, IsFiniteMeasure (μ i)]
    (r : Grid n → ℝ) (e : Fin b → Grid n → ℝ)
    (hh : 0 < g.h) (hp : 0 < p) (hδ : 0 ≤ δ)
    (hfl : ∀ x, ‖fl x - x‖ ≤ δ * ‖x‖)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) →
      ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (hmix : ∀ u z : Mode p → ℂ,
      ‖mix u z - ∑ q, u q * z q‖ ≤ δ * ∑ q, ‖u q‖ * ‖z q‖)
    (hcover : disk = ∑ i, μ i)
    (hint : ∀ l t i, Integrable (fun x => f l x * wave (angular (k t)) x) (μ i))
    (hdata : ∀ l i, ∀ᵐ x ∂μ i, ‖x - node g i‖ ≤ r i ∧ ‖f l x - s l i‖ ≤ e l i)
    (hs : ∀ l i, s l i ≠ 0 → ‖node g i‖ ≤ 1)
    (hj : ∀ t, ‖offset g (j t) (k t)‖ ≤ 1),
    let ans := batch op g p fl mix (fun l => mass μ (s l)) k j
    ans.2 = b * p^2 * ((4*n + 1) * 4^n + m) ∧
    ∀ l t, ‖field (f l) (k t) - ans.1 l t‖ ≤ budget μ (s l) r (e l) (k t) p +
      ((1 + δ)^(n+2) - 1) * (Real.exp 1)^2 * ∑ i, ‖mass μ (s l) i‖ := by sorry

end OMA.S_mo_147288_c2
