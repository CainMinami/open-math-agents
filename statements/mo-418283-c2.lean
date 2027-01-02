-- corrects: mo-418283
import Mathlib

namespace OMA.S_mo_418283_c2

open Finset

variable {n : ℕ}

def edges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => ¬ e.IsDiag

def inc (e : Sym2 (Fin n)) : Fin n → ℕ :=
  fun x => if x ∈ e then 1 else 0

def graphs (E : Finset (Sym2 (Fin n))) (d : Fin n → ℕ) :=
  E.powerset.filter fun G => (∑ e ∈ G, inc e) = d

def prob (d : Fin n → ℕ) (u v : Fin n) : ℚ :=
  ((graphs (edges n) d).filter fun G => s(u,v) ∈ G).card /
    ((graphs (edges n) d).card : ℚ)

/-- 逐边递推，a 为已选边贡献的度数。 -/
def countDeg (d : Fin n → ℕ) : List (Sym2 (Fin n)) → (Fin n → ℕ) → ℕ
  | [], a => if a = d then 1 else 0
  | e :: es, a => countDeg d es a + countDeg d es (a + inc e)

theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ) (u v : Fin n), u ≠ v →
    (graphs (edges n) d).Nonempty →
    (∀ L : List (Sym2 (Fin n)), L.Nodup → L.toFinset = (edges n).erase s(u,v) →
      prob d u v = (countDeg d L (inc s(u,v)) : ℚ) /
        (countDeg d L 0 + (countDeg d L (inc s(u,v)) : ℚ))) ∧
    (∀ ε : ℚ, 0 < ε →
      ε * (((univ.erase u).filter fun w =>
        1 - (d u : ℚ) * d w / (∑ x, (d x : ℚ)) - prob d u w < 1 - ε).card : ℚ)
        ≤ 2 * d u) ∧
    ((∀ w, w ≠ u → d w = d v) → prob d u v = (d u : ℚ) / (n - 1 : ℚ)) := by sorry

end OMA.S_mo_418283_c2
