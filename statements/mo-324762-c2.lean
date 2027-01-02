-- corrects: mo-324762
import Mathlib

/-!
# 子代数的表示与交理想的生成元
https://mathoverflow.net/questions/324762

采用域运算和判零作为基本操作。用确定性单步函数和有限迭代描述算法，
不要求任意抽象域或 Mathlib 的多项式表示具有机器代码。
内层循环反复消去首项。外层循环按列表顺序检查所有 S 多项式，
把第一个非零余式加入列表，直至所有余式为零。
对图理想使用 X 在 Y 之前的字典序，保留只含 Y 的多项式。
输出既给出表示的全部关系，代入 f 后又在 B 中生成交理想。
这里 B 写作 (aeval f).range，即由 f 的像生成的 K 子代数。
-/
namespace OMA.S_mo_324762_c2

open MvPolynomial
noncomputable section

def Stops {α : Type} (next : α → Option α) (x y : α) : Prop :=
  ∃ k : ℕ, (fun z => (next z).getD z)^[k] x = y ∧ next y = none

variable {σ K : Type} [Field K]

open Classical in
def divisor (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :=
  G.find? fun b => decide (b ≠ 0 ∧ M.degree b ≤ M.degree p)

open Classical in
def cancelHead (M : MonomialOrder σ) (p b : MvPolynomial σ K) :=
  if M.degree p = 0 then 0 else
    p - monomial (M.degree p - M.degree b) ((M.leadingCoeff b)⁻¹ * M.leadingCoeff p) * b

open Classical in
def inner (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :=
  if p = 0 then none else (divisor M G p).map (cancelHead M p)

abbrev Reducer (σ K : Type) [Field K] :=
  List (MvPolynomial σ K) → MvPolynomial σ K → MvPolynomial σ K

def remainders (M : MonomialOrder σ) (H : Reducer σ K) (G : List (MvPolynomial σ K)) :=
  G.flatMap fun b => G.map fun c => H G (M.sPolynomial b c)

open Classical in
def outer (M : MonomialOrder σ) (H : Reducer σ K) (G : List (MvPolynomial σ K)) :=
  ((remainders M H G).find? fun p => decide (p ≠ 0)).map fun p => p :: G

abbrev V (n m : ℕ) := Fin n ⊕ₗ Fin m
variable {n m r : ℕ}

def xi (i : Fin n) : V n m := toLex (Sum.inl i)
def yi (i : Fin m) : V n m := toLex (Sum.inr i)

def graph (g : Fin r → MvPolynomial (Fin n) K) (f : Fin m → MvPolynomial (Fin n) K) :
    List (MvPolynomial (V n m) K) :=
  List.ofFn (fun i => rename xi (g i)) ++
  List.ofFn (fun j => X (yi j) - rename xi (f j))

def projectY : MvPolynomial (V n m) K →ₐ[K] MvPolynomial (Fin m) K :=
  aeval fun i => Sum.elim (fun _ => 0) X (ofLex i)

def output (G : List (MvPolynomial (V n m) K)) :=
  (G.filter fun b => decide (∀ i : Fin n, xi i ∉ b.vars)).map projectY

def Correct (g : Fin r → MvPolynomial (Fin n) K) (f : Fin m → MvPolynomial (Fin n) K)
    (L : List (MvPolynomial (Fin m) K)) : Prop :=
  let I := Ideal.span (Set.range g)
  let B := (aeval f).range
  Ideal.span {p | p ∈ L} = I.comap (aeval f).toRingHom ∧
  Ideal.span {b : B | b ∈ L.map (aeval f).rangeRestrict} = I.comap B.val.toRingHom

theorem main : ∀ (K : Type) [Field K] (n m : ℕ),
    ∃ H : Reducer (V n m) K,
      (∀ G p, Stops (inner MonomialOrder.lex G) p (H G p)) ∧
      ∀ (r : ℕ) (g : Fin r → MvPolynomial (Fin n) K) (f : Fin m → MvPolynomial (Fin n) K),
        ∃ G, Stops (outer MonomialOrder.lex H) (graph g f) G ∧ Correct g f (output G) := by sorry

end
end OMA.S_mo_324762_c2
