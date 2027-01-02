-- corrects: mo-416568
import Mathlib

/-!
# 完整删点信道解码与图重构的双向搜索归约

原题 https://mathoverflow.net/questions/416568

重构输入以严格上三角存储每张卡，信道输入以完整二进制矩阵存储。
两者均以任意顺序列出所有卡，保留重数，各卡允许独立重标号。
目标是恢复发送图的同构类。归约对每个隐藏的原图逐一保持输入关系和答案关系，
因此即使有歧义也保留所有候选，不预设重构猜想。

每个方向先按固定规则转换各卡，调用一次另一问题的求解器，再转换其答案。
采用随机访问位模型，每个输出位执行一条复制或置零指令，地址由下标比较、
交换和投影给出。开销计入全部输出位，另计一次求解器调用。
结论只涉及题述信道，不推广到任意线性码的译码。
-/

namespace OMA.S_mo_416568_c2

abbrev Graph (m : ℕ) := SimpleGraph (Fin m)
abbrev Pos (m : ℕ) := Fin m × Fin m
abbrev Upper (m : ℕ) := {p : Pos m // p.1 < p.2}
abbrev Tri (m : ℕ) := Upper m → Bool
abbrev Word (m : ℕ) := Pos m → Bool

def graph {m : ℕ} (t : Tri m) : Graph m where
  Adj i j := (∃ h : i < j, t ⟨(i,j), h⟩ = true) ∨
    (∃ h : j < i, t ⟨(j,i), h⟩ = true)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (lt_irrefl i h)⟩

def card {n : ℕ} (G : Graph (n+1)) (v : Fin (n+1)) : Graph n :=
  G.comap v.succAbove

def Deck {n : ℕ} (G : Graph (n+1)) (D : Fin (n+1) → Tri n) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n+1)), ∀ k, Nonempty (graph (D k) ≃g card G (σ k))

def Encodes {m : ℕ} (w : Word m) (H : Graph m) : Prop :=
  ∀ i j, w (i,j) = true ↔ H.Adj i j

def Channel {n : ℕ} (G : Graph (n+1)) (W : Fin (n+1) → Word n) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n+1)), ∀ k, ∃ π : Equiv.Perm (Fin n),
    ∀ i j, W k (i,j) = true ↔ (card G (σ k)).Adj (π i) (π j)

def Reconstructed {m : ℕ} (G : Graph m) (t : Tri m) : Prop :=
  Nonempty (graph t ≃g G)

def Decoded {m : ℕ} (G : Graph m) (w : Word m) : Prop :=
  ∃ H : Graph m, Encodes w H ∧ Nonempty (H ≃g G)

inductive Instr (α : Type) where
  | zero
  | copy (src : α)

def run {α β : Type} (p : β → Instr α) (x : α → Bool) (b : β) : Bool :=
  match p b with
  | .zero => false
  | .copy a => x a

def steps {α β : Type} [Fintype β] (_ : β → Instr α) : ℕ := Fintype.card β

def pack (m : ℕ) (p : Upper m) : Instr (Pos m) := .copy p.val

def expand (m : ℕ) (p : Pos m) : Instr (Upper m) :=
  if h : p.1 < p.2 then .copy ⟨p, h⟩
  else if h : p.2 < p.1 then .copy ⟨(p.2,p.1), h⟩
  else .zero

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((n+1) * steps (pack n) + steps (expand (n+1)) ≤ 2 * (n+1)^3) ∧
      ((n+1) * steps (expand n) + steps (pack (n+1)) ≤ 2 * (n+1)^3) ∧
      (∀ (rc : (Fin (n+1) → Tri n) → Tri (n+1)) (G : Graph (n+1)) W,
        Channel G W →
        (∀ D, Deck G D → Reconstructed G (rc D)) →
        Decoded G (run (expand (n+1)) (rc (run (pack n) ∘ W)))) ∧
      (∀ (dec : (Fin (n+1) → Word n) → Word (n+1)) (G : Graph (n+1)) D,
        Deck G D →
        (∀ W, Channel G W → Decoded G (dec W)) →
        Reconstructed G (run (pack (n+1)) (dec (run (expand n) ∘ D)))) ∧
      (∀ G : Graph (n+1),
        (∀ W, Channel G W →
          (∀ H : Graph (n+1), Channel H W ↔ Deck H (run (pack n) ∘ W))) ∧
        (∀ t, Reconstructed G t ↔ Decoded G (run (expand (n+1)) t)) ∧
        (∀ D, Deck G D ↔ Channel G (run (expand n) ∘ D)) ∧
        (∀ w, Decoded G w → Reconstructed G (run (pack (n+1)) w))) := by
  sorry

end OMA.S_mo_416568_c2
