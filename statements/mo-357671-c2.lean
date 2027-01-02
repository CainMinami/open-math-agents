-- corrects: mo-357671
import Mathlib

namespace OMA.S_mo_357671_c2

/-!
MathOverflow 357671, https://mathoverflow.net/questions/357671
生成元与关系取自 Faddeev, Modular Double of Quantum Group, §3, (23)–(28)。
余乘法约定见 Schrader–Shapiro, arXiv:1607.00271, (0.1)–(0.2) 与 §3。
该文的参数对应这里的 q⁻¹。

用 Weyl 有序单项式 X(a) 作 C_q 的基。l = false 时指数取遍 ℕ⁴，给出原题按
生成元和关系定义的代数。l = true 时指数取遍 ℤ⁴，给出生成元可逆的量子环面。
Lex 只为指数提供字典序。乘法为 X(a) X(b) = q ^ form(a,b) X(a+b)。
交替双线性型 form 保证结合律。四个坐标向量依次对应 w₁ 至 w₄，相邻生成元满足
wᵢ wᵢ₊₁ = q² wᵢ₊₁ wᵢ，对顶生成元交换。反过来，用这些关系可将任意单词整理为
有序单项式的标量倍数，而不同指数在此模型中线性无关，故没有额外关系。

代数张量平方以 T a b = X(a) ⊗ X(b) 为基，乘法使用两份 form 之和。
取 E = w₁+w₂，F = w₃+w₄，因余乘法公式两边的归一化因子 i/(q-q⁻¹) 可约去。
K = q⁻¹ w₂w₃ 和 K' = q⁻¹ w₄w₁ 分别为 X(k) 和 X(k')。下文逐项写出
ΔK = K ⊗ K，ΔK' = K' ⊗ K'，ΔE = E ⊗ 1 + K ⊗ E，ΔF = F ⊗ K' + 1 ⊗ F。
-/

noncomputable section

def lattice (laurent : Bool) : AddSubmonoid (Lex (Fin 4 → ℤ)) where
  carrier := {a | laurent = true ∨ ∀ i, 0 ≤ ofLex a i}
  zero_mem' := Or.inr (fun _ => le_rfl)
  add_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl ha
    · exact Or.inl ha
    · exact Or.inl hb
    · exact Or.inr (fun i => add_nonneg (ha i) (hb i))

def axis (l : Bool) (i : Fin 4) : lattice l :=
  ⟨toLex (fun j => if j = i then 1 else 0), Or.inr (by
    intro j
    change (0 : ℤ) ≤ if j = i then 1 else 0
    split <;> norm_num)⟩

def form {l : Bool} (a b : lattice l) : ℤ :=
  ∑ i : Fin 4, (ofLex a.val i * ofLex b.val (i+1) - ofLex b.val i * ofLex a.val (i+1))

abbrev DoubleIndex (l : Bool) := (lattice l) ×ₗ (lattice l)

def doubleForm {l : Bool} (a b : DoubleIndex l) : ℤ :=
  form (ofLex a).1 (ofLex b).1 + form (ofLex a).2 (ofLex b).2

def X {I : Type} (a : I) : I →₀ ℂ := Finsupp.single a 1

def twistedMul {I : Type} [Add I] (q : ℂ) (B : I → I → ℤ)
    (x y : I →₀ ℂ) : I →₀ ℂ :=
  x.sum fun a r => y.sum fun b s => Finsupp.single (a+b) (r * s * q ^ B a b)

/-- 即使不要求余结合律，也不存在延拓上述余乘法的保乘复线性映射。
约去归一化因子后的公式对任意非零复数 q 都有意义。 -/
theorem main : ∀ (q : ℂ), q ≠ 0 → ∀ (l : Bool),
    let a := axis l 0
    let b := axis l 1
    let c := axis l 2
    let d := axis l 3
    let k := b + c
    let k' := d + a
    let T := fun i j : lattice l => X (toLex (i, j))
    ¬ ∃ Δ : (lattice l →₀ ℂ) →ₗ[ℂ] (DoubleIndex l →₀ ℂ),
      (∀ x y, Δ (twistedMul q form x y) = twistedMul q doubleForm (Δ x) (Δ y)) ∧
      Δ (X k) = T k k ∧
      Δ (X k') = T k' k' ∧
      Δ (X a + X b) = (T a 0 + T b 0) + (T k a + T k b) ∧
      Δ (X c + X d) = (T c k' + T d k') + (T 0 c + T 0 d) := by sorry

end

end OMA.S_mo_357671_c2
