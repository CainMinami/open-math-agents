-- corrects: mo-37582
import Mathlib

/-!
https://mathoverflow.net/questions/37582

对任意维数给出一族非渐近上界。右端的系数只需将一元级数截到 n 次后做卷积。
k = 0 给出按元组数计的界，增大 k 可压低大系数对应的权重。
两边同除以 (n!)^k 即为尾和的上界。
-/

namespace OMA.S_mo_37582_c2
open Finset

def tailSum (n d B : ℕ) : ℕ :=
  ∑ c ∈ (piAntidiag (univ : Finset (Fin d)) n).filter
    (fun c => Nat.multinomial univ c < B), Nat.multinomial univ c

def weights (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun j => j.factorial ^ k

theorem main : ∀ n d B k : ℕ,
    tailSum n d B * n.factorial ^ k ≤
      (B - 1) ^ (k + 1) * PowerSeries.coeff n (weights k ^ d) := by sorry

end OMA.S_mo_37582_c2
