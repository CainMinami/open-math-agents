-- corrects: oeis-a237274
import Mathlib

/-!
https://oeis.org/A237274 and https://oeis.org/A236283
Howroyd 已给出计数公式。这里从三元组轨道重新推导已知结论。
将首字母旋转至零，余下两坐标为相对位移。反射同时取负，
故两个三元组同轨当且仅当它们的位移对相同或互为相反数。
取字典序较小者作为轨道代表。零项按 A237274 的约定延拓。
-/
namespace OMA.S_oeis_a237274_c2

abbrev Pair (n : ℕ) := Fin n × Fin n

def rep {n : ℕ} [NeZero n] (p : Pair n) : Pair n :=
  ofLex (min (toLex p) (toLex (-p)))

def A236283 (n : ℕ) : ℕ :=
  if h : n = 0 then 2 else
    haveI : NeZero n := ⟨h⟩
    (Finset.univ.image fun t : Fin n × Fin n × Fin n =>
      rep (t.2.1 - t.1, t.2.2 - t.1)).card

def a (n : ℕ) := A236283 n % 9

theorem main : (∀ n : ℕ, a n =
    ([2,1,4,5,1,4,2,7,7,5,7,7,2,4,1,5,4,1] : List ℕ).getD (n % 18) 0) ∧
    List.insertionSort (· ≤ ·) ((List.range 18).map a) = [1,1,1,1,2,2,2,4,4,4,4,5,5,5,7,7,7,7] := by
  sorry

end OMA.S_oeis_a237274_c2
