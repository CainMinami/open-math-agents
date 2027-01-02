-- corrects: arxiv-2312.08842
import Mathlib

/-!
Q-functions for lambda opers (D. Masoero, E. Mukhin, A. Raimondo), https://arxiv.org/abs/2312.08842
Credit: @Harry-Jing

What the source asks. Its main conjecture is that the Q-functions (central connection coefficients) of the
Schroedinger operators L^G built from solutions of the affine sl2 Gaudin Bethe Ansatz equations,
L^G = d^2/dx^2 - ( l(l+1)/x^2 + sum_i [ 2/(x-s_i)^2 + (k+s_i/(s_i-1))/(x(x-s_i)) ] + lambda^2 x^k (x-1) ), i = 1..d0,
coincide, up to a constant factor, with the Q-functions of the Bazhanov-Lukyanov-Zamolodchikov monster potential opers
L^BLZ = d^2/dz^2 - ( L(L+1)/z^2 + 1/z + sum_i [ 2/(z-z_i)^2 + (K-2)/(z(z-z_i)) ] - M z^(K-2) ), i = 1..d,
where d = d0 - r^2 and the parameters are matched by K = (k+2)/(k+3), L + 1/2 = (l - (k+2) r + 1/2)/(k+3).

What this edition states. It is a PARTIAL ANSWER: the case d0 = d = 0 (ground state, r = 0) of that conjecture, for
both functions Q_+ and Q_-, every real k > -2 and every complex l with Re l > -1/2. This is the case that the source
itself singles out and settles (end of its section on the QQ-system for BLZ opers, recalled at the start of its
comparison section); the result and the argument, a lambda-dependent change of variable, are those of Masoero, Mukhin
and Raimondo. In the source's words: Qbar_pm(M) = (1/(k+3))^(pm(2L+1)) Q_pm((k+3)^(2/(k+3)) M).
NOT covered: the conjecture for d0 > 0 (opers with apparent singularities), which is open, and the sectors r different
from 0. The existence of the Sibuya and Frobenius solutions (propositions of the source) is not reproved either: the
theorem says that at each point a Q-function has at most one value, and that q is the value of Qbar_pm at M exactly when
(k+3)^(pm(2L+1)) q is the value of Q_pm at (k+3)^(2/(k+3)) M.
The earlier statement was an auxiliary sum identity for Bethe roots and did not mention opers or Q-functions.

Conventions. A point of the universal cover of the punctured plane is given by its logarithm: x = exp u, z = exp w,
lambda = exp nu, and d/dx = exp(-u) d/du. All definitions are given for arbitrary lists of apparent singularities; the
theorem takes the empty lists (indexed by Fin 0). The sign pm is a number sigma = 1 or -1. As in the source Q_pm(N) is
computed at lambda = N^((k+3)/2). The Sibuya solution is normalised on the central ray
arg lambda + ((k+3)/2) arg x = 0 of its Stokes sector (for BLZ: z to +infinity), which already determines it.
The Frobenius solutions are defined, as in the source, by the recursion for the coefficients of
x^(1/2 pm (l+1/2)) sum_j g_j(lambda^2 x^(k+2)) x^j. For Q_- the source's genericity condition on 2l+1 is assumed.
Two points where the source's text is loose. (1) Q_pm and Qbar_pm are normalised here by the constants
(1/2) exp(-i pi/4) (l+1/2)^(-1/2) and (1/2) exp(-i pi/4) (L+1/2)^(-1/2), for which both QQ-systems have right hand side 1
and the displayed relation holds. The source prints the 1/2 for Qbar_pm and, through the connection coefficients, in its
introduction for Q_pm, but its later Wronskian formula for Q_pm omits it. (2) The source calls the exponent of the BLZ Sibuya solution a certain polynomial expression; here it is
written out, and when (k+3)/2 is an integer (where a logarithm appears) the constant of integration is chosen so that the
logarithm is that of z M^(-(k+3)).
-/

namespace OMA.S_arxiv_2312_08842_c2

open Complex Filter Topology

/-- The derivative `d/dx` of a function on the universal cover of the punctured plane, written in the logarithmic
coordinate `u`, `x = exp u`. -/
noncomputable def dx (f : ℂ → ℂ) (u : ℂ) : ℂ := exp (-u) * deriv f u

/-- The Wronskian `f g' - f' g` with respect to `x = exp u`. -/
noncomputable def wr (f g : ℂ → ℂ) (u : ℂ) : ℂ := f u * dx g u - dx f u * g u

/-- The part of the potential carried by the apparent singularities `s i`:
`sum_i 2/(x - s i)^2 + kappa i/(x (x - s i))`. -/
noncomputable def poles {d : ℕ} (s kappa : Fin d → ℂ) (x : ℂ) : ℂ :=
  ∑ i, (2 / (x - s i) ^ 2 + kappa i / (x * (x - s i)))

/-- The coefficient of `x^(m-1)`, `m = 0, 1, 2, ...`, in the Laurent expansion at `x = 0` of `poles s kappa`. -/
noncomputable def poleCoeff {d : ℕ} (s kappa : Fin d → ℂ) (m : ℕ) : ℂ :=
  ∑ i, (2 * (m : ℂ) - kappa i) / s i ^ (m + 1)

/-- The points `u` such that `x = exp u` is not one of the apparent singularities. -/
def regular {d : ℕ} (s : Fin d → ℂ) : Set ℂ := {u | ∀ i, exp u ≠ s i}

/-- `f` is a holomorphic solution on `S` of `f'' = V f`, the derivatives being taken with respect to `x = exp u`. -/
def IsSolution (S : Set ℂ) (V f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f S ∧ ∀ u ∈ S, dx (dx f) u = V u * f u

/-- The Taylor coefficients `c_j` of `sqrt (1 - y) = sum_j c_j y^j`. -/
noncomputable def sqrtCoeff : ℕ → ℝ
  | 0 => 1
  | j + 1 => sqrtCoeff j * (((j : ℝ) - 1 / 2) / ((j : ℝ) + 1))

/-- The potential of the oper `L^G` at `x = exp u`, `lambda = exp nu`. -/
noncomputable def potG {d : ℕ} (k : ℝ) (l nu : ℂ) (s : Fin d → ℂ) (u : ℂ) : ℂ :=
  l * (l + 1) / exp u ^ 2 + exp nu ^ 2 * (exp (k * u) * (exp u - 1))
    + poles s (fun i => (k : ℂ) + s i / (s i - 1)) (exp u)

/-- The potential of the monster potential oper `L^BLZ` at `z = exp w`, with spectral parameter `exp nub`. -/
noncomputable def potB {d : ℕ} (kb : ℝ) (lb nub : ℂ) (z : Fin d → ℂ) (w : ℂ) : ℂ :=
  lb * (lb + 1) / exp w ^ 2 + 1 / exp w - exp nub * exp (((kb : ℂ) - 2) * w)
    + poles z (fun _ => (kb : ℂ) - 2) (exp w)

/-- The truncated action `R(x)` of the source at `x = exp u`, with `a = (k+3)/2`: the divergent part at infinity of a
primitive of `x^(a-1) sqrt (1 - 1/x)`. -/
noncomputable def actionG (k : ℝ) (u : ℂ) : ℂ :=
  let a : ℝ := (k + 3) / 2
  if (⌊a⌋₊ : ℝ) = a then
    1 / (a : ℂ) * exp (a * u) *
        (1 + ∑ j ∈ Finset.Ico 1 ⌊a⌋₊, (sqrtCoeff j : ℂ) * exp (-(j : ℂ) * u) / (1 - (j : ℂ) / a))
      + (sqrtCoeff ⌊a⌋₊ : ℂ) * u
  else
    1 / (a : ℂ) * exp (a * u) *
        (1 + ∑ j ∈ Finset.Icc 1 ⌊a⌋₊, (sqrtCoeff j : ℂ) * exp (-(j : ℂ) * u) / (1 - (j : ℂ) / a))

/-- The corresponding action of the BLZ oper at `z = exp w`, with `a = 1/(2(1-kb))`: the divergent part at infinity of a
primitive of `z^(-1/2) sqrt (1 - exp nub * z^(kb-1))`. -/
noncomputable def actionB (kb : ℝ) (nub w : ℂ) : ℂ :=
  let a : ℝ := 1 / (2 * (1 - kb))
  if (⌊a⌋₊ : ℝ) = a then
    2 * exp (w / 2) *
        (1 + ∑ j ∈ Finset.Ico 1 ⌊a⌋₊,
          (sqrtCoeff j : ℂ) * (exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * w)) / (1 - (j : ℂ) / a))
      + (sqrtCoeff ⌊a⌋₊ : ℂ) * exp nub ^ ⌊a⌋₊ * (w - nub / (1 - kb))
  else
    2 * exp (w / 2) *
        (1 + ∑ j ∈ Finset.Icc 1 ⌊a⌋₊,
          (sqrtCoeff j : ℂ) * (exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * w)) / (1 - (j : ℂ) / a))

/-- `psi` is the Sibuya solution `psi^(0)` of `L^G` at `lambda = exp nu`: the solution with
`x^((k+1)/4) exp(lambda R(x)) psi -> 1` and `x^(-(k+1)/4) exp(lambda R(x)) psi' -> -lambda` as `x` goes to infinity along
the central ray `arg lambda + ((k+3)/2) arg x = 0`, where `x = exp (t - (2/(k+3)) i arg lambda)`. -/
def IsSibuyaG {d : ℕ} (k : ℝ) (l nu : ℂ) (s : Fin d → ℂ) (psi : ℂ → ℂ) : Prop :=
  let ray : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (k + 3) * nu.im : ℝ) : ℂ) * I
  IsSolution (regular s) (potG k l nu s) psi ∧
  Tendsto (fun t : ℝ => exp (((k : ℂ) + 1) / 4 * ray t) * exp (exp nu * actionG k (ray t)) * psi (ray t))
    atTop (𝓝 1) ∧
  Tendsto (fun t : ℝ => exp (-(((k : ℂ) + 1) / 4 * ray t)) * exp (exp nu * actionG k (ray t)) * dx psi (ray t))
    atTop (𝓝 (-exp nu))

/-- `psi` is the Sibuya solution of `L^BLZ`: the solution with `z^(-1/4) exp(action) psi -> 1` and
`z^(1/4) exp(action) psi' -> -1` as `z = exp t` goes to `+infinity`. -/
def IsSibuyaB {d : ℕ} (kb : ℝ) (lb nub : ℂ) (z : Fin d → ℂ) (psi : ℂ → ℂ) : Prop :=
  IsSolution (regular z) (potB kb lb nub z) psi ∧
  Tendsto (fun t : ℝ => exp (-((t : ℂ) / 4)) * exp (actionB kb nub t) * psi t) atTop (𝓝 1) ∧
  Tendsto (fun t : ℝ => exp ((t : ℂ) / 4) * exp (actionB kb nub t) * dx psi t) atTop (𝓝 (-1))

/-- The recursion of the source for the Frobenius solution `x^(1/2 + sigma (l+1/2)) sum_j g_j(xi) x^j` of `L^G`,
`xi = lambda^2 x^(k+2)`, written for the Taylor coefficients `g_j(xi) = sum_n a j n * xi^n`, with `g_0(0) = 1`. -/
def RecursionG {d : ℕ} (k : ℝ) (l sigma : ℂ) (s : Fin d → ℂ) (a : ℕ → ℕ → ℂ) : Prop :=
  a 0 0 = 1 ∧ ∀ j n : ℕ,
    (((k : ℂ) + 2) * n + j) * (((k : ℂ) + 2) * n + j + sigma * (2 * l + 1)) * a j n
      = (if 1 ≤ j ∧ 1 ≤ n then a (j - 1) (n - 1) else 0) - (if 1 ≤ n then a j (n - 1) else 0)
        + ∑ i ∈ Finset.range j, poleCoeff s (fun i => (k : ℂ) + s i / (s i - 1)) (j - 1 - i) * a i n

/-- The same recursion for `L^BLZ`: `z^(1/2 + sigma (lb+1/2)) sum_j g_j(eta) z^j`, `eta = exp nub * z^kb`,
`g_j(eta) = sum_n b j n * eta^n`, `g_0(0) = 1`. -/
def RecursionB {d : ℕ} (kb : ℝ) (lb sigma : ℂ) (z : Fin d → ℂ) (b : ℕ → ℕ → ℂ) : Prop :=
  b 0 0 = 1 ∧ ∀ j n : ℕ,
    ((kb : ℂ) * n + j) * ((kb : ℂ) * n + j + sigma * (2 * lb + 1)) * b j n
      = (if 1 ≤ j then b (j - 1) n else 0) - (if 1 ≤ n then b j (n - 1) else 0)
        + ∑ i ∈ Finset.range j, poleCoeff z (fun _ => (kb : ℂ) - 2) (j - 1 - i) * b i n

/-- Near `x = 0` the function `f` is given by the absolutely convergent expansion
`x^alpha sum_(j,n) b j n * xi^n * x^j`, where `xi = exp mu * x^p` and `x = exp u`. -/
def HasExpansion (alpha mu : ℂ) (p : ℝ) (b : ℕ → ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ rho : ℝ, ∀ u : ℂ, u.re < rho →
    HasSum (fun i : ℕ × ℕ => b i.1 i.2 * (exp mu * exp (p * u)) ^ i.2 * exp u ^ i.1) (exp (-(alpha * u)) * f u)

/-- `chi` is the Frobenius solution `chi^+` (`sigma = 1`) or `chi^-` (`sigma = -1`) of `L^G` at `lambda = exp nu`. -/
def IsFrobeniusG {d : ℕ} (k : ℝ) (l nu sigma : ℂ) (s : Fin d → ℂ) (chi : ℂ → ℂ) : Prop :=
  IsSolution (regular s) (potG k l nu s) chi ∧
  ∃ a, RecursionG k l sigma s a ∧ HasExpansion (1 / 2 + sigma * (l + 1 / 2)) (2 * nu) (k + 2) a chi

/-- `chi` is the Frobenius solution `chi_+` (`sigma = 1`) or `chi_-` (`sigma = -1`) of `L^BLZ`. -/
def IsFrobeniusB {d : ℕ} (kb : ℝ) (lb nub sigma : ℂ) (z : Fin d → ℂ) (chi : ℂ → ℂ) : Prop :=
  IsSolution (regular z) (potB kb lb nub z) chi ∧
  ∃ b, RecursionB kb lb sigma z b ∧ HasExpansion (1 / 2 + sigma * (lb + 1 / 2)) nub kb b chi

/-- `q` is the value at `exp N` of the function `Q_+` (`sigma = 1`) or `Q_-` (`sigma = -1`) of the oper `L^G` with
apparent singularities `s`, where `r = d0 - d1`:
`q = (1/2) exp(-i pi/4) (l+1/2)^(-1/2) lambda^(-1/2 + sigma (2l+2r+1)/(k+3)) Wr(psi^(0), chi^sigma)` at
`lambda = (exp N)^((k+3)/2)`. -/
def IsQG {d : ℕ} (k : ℝ) (l : ℂ) (r : ℤ) (s : Fin d → ℂ) (sigma N q : ℂ) : Prop :=
  let nu : ℂ := ((k : ℂ) + 3) / 2 * N
  ∃ psi chi : ℂ → ℂ, IsSibuyaG k l nu s psi ∧ IsFrobeniusG k l nu sigma s chi ∧
    ∀ u ∈ regular s, q = 1 / 2 * exp (-(Real.pi * I / 4)) * (l + 1 / 2) ^ (-(1 / 2) : ℂ)
      * exp ((-(1 / 2) + sigma * (2 * l + 2 * r + 1) / ((k : ℂ) + 3)) * nu) * wr psi chi u

/-- `q` is the value at `exp nub` of the function `Qbar_+` (`sigma = 1`) or `Qbar_-` (`sigma = -1`) of the monster
potential oper `L^BLZ` with apparent singularities `z`:
`q = (1/2) exp(-i pi/4) (lb+1/2)^(-1/2) Wr(psi^(0), chi_sigma)`. -/
def IsQB {d : ℕ} (kb : ℝ) (lb : ℂ) (z : Fin d → ℂ) (sigma nub q : ℂ) : Prop :=
  ∃ psi chi : ℂ → ℂ, IsSibuyaB kb lb nub z psi ∧ IsFrobeniusB kb lb nub sigma z chi ∧
    ∀ w ∈ regular z, q = 1 / 2 * exp (-(Real.pi * I / 4)) * (lb + 1 / 2) ^ (-(1 / 2) : ℂ) * wr psi chi w

/-- The case `d0 = d = 0`, `r = 0` of the main conjecture: for matched parameters the Q-functions of `L^G` and of `L^BLZ`
have at most one value at each point, and `Qbar_sigma(M) = (k+3)^(-sigma (2 lb + 1)) Q_sigma((k+3)^(2/(k+3)) M)` for
every `M = exp nub`. -/
theorem main :
    ∀ (k : ℝ) (l : ℂ), -2 < k → -(1 / 2) < l.re →
    ∀ (kb : ℝ) (lb : ℂ), kb = (k + 2) / (k + 3) → lb + 1 / 2 = (l + 1 / 2) / ((k : ℂ) + 3) →
    ∀ sigma : ℂ, (sigma = 1 ∨ (sigma = -1 ∧ ∀ i j : ℕ, 2 * l + 1 ≠ ((k : ℂ) + 2) * i + j)) →
    ∀ (s z : Fin 0 → ℂ) (nub : ℂ),
      let N : ℂ := ((2 / (k + 3) * Real.log (k + 3) : ℝ) : ℂ) + nub
      (∀ q q' : ℂ, IsQG k l 0 s sigma N q → IsQG k l 0 s sigma N q' → q = q') ∧
      (∀ q q' : ℂ, IsQB kb lb z sigma nub q → IsQB kb lb z sigma nub q' → q = q') ∧
      (∀ q : ℂ, IsQB kb lb z sigma nub q ↔
        IsQG k l 0 s sigma N (((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)) * q)) := by sorry

end OMA.S_arxiv_2312_08842_c2
