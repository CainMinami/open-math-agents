-- corrects: mo-382834
import Mathlib

/-!
MathOverflow 382834 的群作用表述。次数为 d+1，循环型省略长度为 1 的部分。
由 Hurwitz 对应，连通标号对按同时共轭取商，稳定子为自同构群，
故标号总数除以 (d+1)! 就是所求的加权和。第三个置换为乘积的逆，
取逆不改变循环型。三个分歧量之和为 2d 即亏格零条件。

右端只需固定第一类中的任一代表 s。对每个分划 R，先数逐块作用的
第二置换，再减去所有严格细分的结果。分母为第一循环型的中心化子阶。
-/
namespace OMA.S_mo_382834_c2
open Finset
open scoped Nat
noncomputable section
open Classical

abbrev P (d : ℕ) := Equiv.Perm (Fin (d+1))
abbrev Part (d : ℕ) := Setoid (Fin (d+1))

def valid (d : ℕ) (a : Multiset ℕ) : Prop :=
  a.sum ≤ d+1 ∧ ∀ i ∈ a, 2 ≤ i

def defect (a : Multiset ℕ) := a.sum - a.card

def orbits {d} (s t : P d) : Part d :=
  Relation.EqvGen.setoid (fun i j => s i = j ∨ t i = j)

def hurwitz (d : ℕ) (a b c : Multiset ℕ) : ℚ :=
  ((univ.filter fun u : P d × P d =>
    u.1.cycleType = a ∧ u.2.cycleType = b ∧ (u.1*u.2).cycleType = c ∧
      orbits u.1 u.2 = ⊤).card : ℚ) / (d+1)!

def z (d : ℕ) (a : Multiset ℕ) : ℕ :=
  (d+1-a.sum)! * a.prod * ∏ i ∈ a.toFinset, (a.count i)!

def partitions (d : ℕ) : Finset (Part d) :=
  letI : Finite (Part d) := Finite.of_injective (fun R : Part d => R.r)
    (fun R S h => Setoid.ext fun i j => Iff.of_eq (congrFun (congrFun h i) j))
  letI := Fintype.ofFinite (Part d)
  univ

def blockCount {d} (s : P d) (b c : Multiset ℕ) (R : Part d) : ℚ :=
  ((univ.filter fun t : P d => t.cycleType = b ∧ (s*t).cycleType = c ∧
    ∀ i, R i (s i) ∧ R i (t i)).card : ℚ)

def connected {d} (s : P d) (b c : Multiset ℕ) (R : Part d) : ℚ :=
  blockCount s b c R -
    ∑ Q ∈ (partitions d).filter (· < R), if h : Q < R then connected s b c Q else 0
termination_by ((partitions d).filter (· < R)).card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
    lt_trans (mem_filter.mp hx).2 h⟩, ?_⟩
  intro hsub
  have hQ : Q ∈ partitions d := by simp [partitions]
  exact lt_irrefl Q (mem_filter.mp (hsub (mem_filter.mpr ⟨hQ, h⟩))).2

theorem main : ∀ (d : ℕ) (a b c : Multiset ℕ),
    valid d a → valid d b → valid d c →
    defect a + defect b + defect c = 2*d →
    ∀ s : P d, s.cycleType = a →
    hurwitz d a b c = connected s b c ⊤ / z d a := by sorry

end
end OMA.S_mo_382834_c2
