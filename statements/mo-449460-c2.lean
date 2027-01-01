-- corrects: mo-449460
import Mathlib

/-!
# MathOverflow 449460 的 Poisson 路径积分
https://mathoverflow.net/questions/449460/functional-integral-formulas-for-the-wave-equation-and-other-hyperbolic-pdes

在时间窗 [0,T] 内，路径由跳数 n 和带标记的跳时序列编码。前 n 个坐标
(s,z) 是递减的剩余时间和独立均匀标记，其余坐标补零。对应的计数函数在
经过时间 r 时统计满足 t-s ≤ r 的跳点。每个有序单纯形上的密度是 exp(-t)。
使用剩余时间可直接沿路径向初始面递推。

自由波满足 (∂t+c∂x)(∂t-c∂x)u = 0。sample 沿特征线累加每个跳点的
初始数据 g-c f'，由 Poisson 求和公式得到解，允许任意初速度。
Kac 的单位速率换向过程给出阻尼系数为 2 的电报方程。对称化使初速度为零。
对带势波动方程，采用 Dalang–Mueller–Tribe 公式 (3.1) 的一维情形
https://arxiv.org/abs/0710.2861 。每次飞行速度为 c(2z-1)，每个权因子是飞行
时长乘以落点的势。w 为自由项，取 wave 后得到 u_tt = c²u_xx + V u 的温和解。
-/

namespace OMA.S_mo_449460_c2
open MeasureTheory Set
noncomputable section

abbrev Stream := ℕ → ℝ × ℝ
abbrev Path := ℕ × Stream
abbrev State := ℝ × ℝ
def unitMark : Measure ℝ := volume.restrict (Ioc 0 1)
def clock (t : ℝ) : Measure ℝ := volume.restrict (Ioc 0 t)
def push (q : ℝ × ℝ) (p : Stream) : Stream
  | 0 => q
  | n + 1 => p n
def shift (p : Stream) : Stream := fun i => p (i+1)
def cube (T : ℝ) : ℕ → Measure Stream
  | 0 => Measure.dirac (fun _ => (0,0))
  | n+1 => (((clock T).prod unitMark).prod (cube T n)).map (fun a => push a.1 a.2)
def ordered : ℕ → ℝ → Stream → Prop
  | 0, _, _ => True
  | n+1, t, p => (p 0).1 ∈ Ioc 0 t ∧ ordered n (p 0).1 (shift p)
def simplex (T t : ℝ) (n : ℕ) : Measure Stream :=
  (cube T n).restrict {p | ordered n t p}
def history (T t : ℝ) : Measure Path :=
  Measure.sum fun n => (simplex T t n).map (fun p => (n,p))
def poisson (T t : ℝ) : Measure Path :=
  ENNReal.ofReal (Real.exp (-t)) • history T t


abbrev Curve := C(ℝ, ℝ)
noncomputable instance : MeasurableSpace Curve := borel Curve
instance : BorelSpace Curve := ⟨rfl⟩

/- 初始速度为 +1。首段在时间 t-s 结束，随后以相反方向续接余下的折线。 -/
def trajectory : ℕ → ℝ → Stream → Curve
  | 0, _, _ => ContinuousMap.id ℝ
  | n+1, t, p =>
    let a : Curve := (ContinuousMap.id ℝ - ContinuousMap.const ℝ (t - (p 0).1)) ⊔ 0
    ContinuousMap.id ℝ - a - (trajectory n (p 0).1 (shift p)).comp a

def flightLaw (T t : ℝ) : Measure Curve :=
  (poisson T t).map (fun p => trajectory p.1 t p.2)

/- 给定恰有一次跳跃，剩余时间 s 在 (0,t] 上均匀分布。标记不影响换向。 -/
def turn (t s : ℝ) : Curve := trajectory 1 t (push (s,0) (fun _ => (0,0)))

def turnLaw (t : ℝ) : Measure Curve :=
  ENNReal.ofReal t⁻¹ • (clock t).map (turn t)

def terminal (c : ℝ) (f g : ℝ → ℝ) (t x : ℝ) (γ : Curve) : ℝ :=
  f (x+c*γ t) + c*γ t * deriv f (x+c*γ t) + t * g (x+c*γ t)

structure Flight where
  start : (ℝ × State) → ℝ
  move : ((ℝ × State) × (ℝ × ℝ)) → State
  weight : ((ℝ × State) × (ℝ × ℝ)) → ℝ

def payoff (L : Flight) : ℕ → (ℝ × State) → Stream → ℝ
  | 0, a, _ => L.start a
  | n+1, a, p => L.weight (a, p 0) *
      payoff L n ((p 0).1, L.move (a, p 0)) (shift p)

def value (T : ℝ) (L : Flight) (t : ℝ) (y : State) : ℝ :=
  Real.exp t * ∫ p, payoff L p.1 (t,y) p.2 ∂poisson T t

def tally (φ : ℝ → ℝ) : ℕ → Stream → ℝ
  | 0, _ => 0
  | n+1, p => φ (p 0).1 + tally φ n (shift p)

def orientation (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

def signal (c : ℝ) (f g : ℝ → ℝ) (t x s : ℝ) : ℝ :=
  let y := x + c * (t - 2 * orientation t * s)
  orientation t * (g y - c * deriv f y)

def sample (c : ℝ) (f g : ℝ → ℝ) (t x : ℝ) (p : Path) : ℝ :=
  f (x+c*t) + tally (signal c f g t x) p.1 p.2

def wave (c : ℝ) (f g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ p, sample c f g t x p ∂poisson |t| |t|

def kacFlight (f : ℝ → ℝ) : Flight where
  start a := f (a.2.1 + a.2.2 * a.1)
  move b := (b.1.2.1 + b.1.2.2 * (b.1.1 - b.2.1), -b.1.2.2)
  weight _ := 1

def kac (T : ℝ) (f : ℝ → ℝ) (t x v : ℝ) : ℝ :=
  ∫ p, payoff (kacFlight f) p.1 (t,x,v) p.2 ∂poisson T t

def telegraphWave (T c : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (kac T f t x c + kac T f t x (-c)) / 2

def landing (c t x : ℝ) (q : ℝ × ℝ) := x + c * (t - q.1) * (2 * q.2 - 1)

def dmtFlight (c : ℝ) (w V : ℝ × ℝ → ℝ) : Flight where
  start a := w (a.1, a.2.1)
  move b := (landing c b.1.1 b.1.2.1 b.2, 0)
  weight b := (b.1.1 - b.2.1) * V (b.2.1, landing c b.1.1 b.1.2.1 b.2)

def dmt (T c : ℝ) (w V : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  value T (dmtFlight c w V) t (x,0)

def Mild (T c : ℝ) (w V : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ C) ∧
  ∀ t ∈ Icc 0 T, ∀ x,
    Integrable (fun q : ℝ × ℝ => ((t-q.1) * V (q.1, landing c t x q)) *
      u q.1 (landing c t x q)) ((clock t).prod unitMark) ∧
    u t x = w (t,x) + ∫ q, ((t-q.1) * V (q.1, landing c t x q)) *
      u q.1 (landing c t x q) ∂(clock t).prod unitMark

theorem main :
    (∀ T t : ℝ, t ∈ Icc 0 T → IsProbabilityMeasure (poisson T t) ∧
      ∀ n : ℕ, (poisson T t).real {p | p.1 = n} =
        Real.exp (-t) * (t ^ n / n.factorial)) ∧
    (∀ (c : ℝ) (f g : ℝ → ℝ), 0 < c → ContDiff ℝ 2 f → ContDiff ℝ 1 g →
      (∀ t x, Integrable (sample c f g t x) (poisson |t| |t|)) ∧
      ContDiff ℝ 2 (Function.uncurry (wave c f g)) ∧
      (∀ x, wave c f g 0 x = f x ∧ HasDerivAt (fun s => wave c f g s x) (g x) 0) ∧
      (∀ t x, deriv (deriv (fun r => wave c f g r x)) t =
        c^2 * deriv (deriv (wave c f g t)) x) ∧
      (∀ T M : ℝ, (∀ x, ‖f x‖ ≤ M) → (∀ x, ‖g x‖ ≤ M) →
        ∀ t ∈ Icc 0 T, ∀ x, ‖wave c f g t x‖ ≤ M + T*M)) ∧
    (∀ t : ℝ, 0 < t → IsProbabilityMeasure (turnLaw t) ∧
      (∀ y : ℝ, turnLaw t {γ | γ t = y} = 0) ∧
      ∀ (c : ℝ) (f g : ℝ → ℝ), 0 < c → ContDiff ℝ 2 f → ContDiff ℝ 1 g →
        ∀ x, Integrable (terminal c f g t x) (turnLaw t) ∧
          wave c f g t x = ∫ γ, terminal c f g t x γ ∂turnLaw t) ∧
    (∀ T t : ℝ, t ∈ Icc 0 T → IsProbabilityMeasure (flightLaw T t) ∧
      ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ M) → ∀ x v,
        Integrable (fun γ : Curve => f (x + v * γ t)) (flightLaw T t) ∧
        kac T f t x v = ∫ γ, f (x + v * γ t) ∂flightLaw T t) ∧
    (∀ (T M : ℝ) (f : ℝ → ℝ), Measurable f → (∀ x, ‖f x‖ ≤ M) →
      ∀ t ∈ Icc 0 T, ∀ x v,
        Integrable (fun p : Path => payoff (kacFlight f) p.1 (t,x,v) p.2) (poisson T t) ∧
        Real.exp t * kac T f t x v = f (x + v*t) +
          ∫ s, Real.exp s * kac T f s (x + v*(t-s)) (-v) ∂clock t) ∧
    (∀ (T c M : ℝ) (f : ℝ → ℝ), 0 < T → 0 < c → ContDiff ℝ 2 f →
      (∀ x, ‖f x‖ ≤ M) → (∀ x, ‖deriv f x‖ ≤ M) → (∀ x, ‖deriv (deriv f) x‖ ≤ M) →
      (∀ x, telegraphWave T c f 0 x = f x ∧
        HasDerivWithinAt (fun t => telegraphWave T c f t x) 0 (Ici 0) 0) ∧
      ∀ t ∈ Ioo 0 T, ∀ x,
        DifferentiableAt ℝ (deriv (fun s => telegraphWave T c f s x)) t ∧
        DifferentiableAt ℝ (deriv (telegraphWave T c f t)) x ∧
        deriv (deriv (fun s => telegraphWave T c f s x)) t +
          2 * deriv (fun s => telegraphWave T c f s x) t =
          c^2 * deriv (deriv (telegraphWave T c f t)) x) ∧
    (∀ (T c M K : ℝ) (w V : ℝ × ℝ → ℝ), 0 ≤ T → 0 < c → Measurable w → Measurable V →
      (∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖w q‖ ≤ M) →
      (∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖V q‖ ≤ K) →
      (∀ t ∈ Icc 0 T, ∀ x, Integrable
        (fun p : Path => payoff (dmtFlight c w V) p.1 (t,x,0) p.2) (poisson T t)) ∧
      Mild T c w V (dmt T c w V) ∧
      ∀ u, Mild T c w V u → ∀ t ∈ Icc 0 T, ∀ x, u t x = dmt T c w V t x) := by sorry

end
end OMA.S_mo_449460_c2
