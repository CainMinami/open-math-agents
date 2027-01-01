-- corrects: mo-298147
import Mathlib

/-!
# 指定立方对角线的全部二元方阵
https://mathoverflow.net/questions/298147

每个起点 i 选 b i 个有序中间点对 (j,k)，允许顶点重复。
取所有选中游走的边并集作为下界。对每条未选游走至少禁用一条边，
剩余边构成上界。丢弃上下界冲突的区间，其余区间内的边可自由选取。
-/

namespace OMA.S_mo_298147_c2

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

def adj {n : ℕ} (E : Finset (Edge n)) : Mat n :=
  fun i j => if (i,j) ∈ E then 1 else 0

def steps {n : ℕ} (i : Fin n) (p : Edge n) : Finset (Edge n) :=
  {(i,p.1), (p.1,p.2), (p.2,i)}

def required {n : ℕ} (T : Fin n → Finset (Edge n)) : Finset (Edge n) :=
  Finset.univ.biUnion fun i => (T i).biUnion (steps i)

def coversMissing {n : ℕ} (T : Fin n → Finset (Edge n)) (D : Finset (Edge n)) : Prop :=
  ∀ i p, p ∉ T i → ∃ e ∈ steps i p, e ∈ D

theorem main : ∀ (n : ℕ) (b : Fin n → ℕ) (A : Mat n),
    ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ (A ^ 3).diag = b) ↔
    ∃ T : Fin n → Finset (Edge n), (∀ i, (T i).card = b i) ∧
      ∃ D : Finset (Edge n), coversMissing T D ∧
        ∃ E ∈ Finset.Icc (required T) (Finset.univ \ D), A = adj E := by sorry

end OMA.S_mo_298147_c2
