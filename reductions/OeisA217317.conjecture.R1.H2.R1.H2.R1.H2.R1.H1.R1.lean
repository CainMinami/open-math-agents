import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Convert a strict real logarithm comparison into an integer certificate
at a sufficiently fine scale. A first prime with such a certificate would
end a gap of length at least 3819 across the preceding square. It remains
to check the integer bound at those gap endpoints.
-/

namespace OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n d : ℕ, 4000000000000001000 < n → (Real.logb 2 (n:ℝ))^2 < d →
    3818 < d ∧ ∃ M : ℕ, 0 < M ∧ (Nat.log 2 (n^M) + 1)^2 < d*M^2

def H2 : Prop :=
  ∀ n d : ℕ, 4000000000000001000 < n → n ≤ 8000000000000002000 →
    d < (Nat.log 2 n + 1)^2 → Nat.Prime (n^2+d) →
    (¬ ∃ e : ℕ, 0 < e ∧ e < d ∧ Nat.Prime (n^2+e)) →
    ∃ i : ℕ, Nat.nth Nat.Prime (i+1) = n^2+d ∧ Nat.nth Nat.Prime i ≤ n^2 ∧
      (n^2+d).sqrt = n ∧ d < 3969

def H3 : Prop :=
  ∀ i : ℕ,
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i+1)
    let n := q.sqrt
    let d := q-n^2
    p+3818 < q → p ≤ n^2 →
    4000000000000001000 < n → n ≤ 8000000000000002000 →
    3818 < d → d < 3969 → d < (Nat.log 2 n + 1)^2 →
    ∀ M : ℕ, 0 < M → d*M^2 ≤ (Nat.log 2 (n^M) + 1)^2

theorem main : H1 → H2 → H3 → OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hu d hd ht hp
  obtain ⟨hl,M,hM,hs⟩ := h1 n d hn ht
  by_contra he
  obtain ⟨i,hq,hle,hr,hcap⟩ := h2 n d hn hu hd hp he
  have bound := h3 i
  dsimp only at bound
  rw [hq,hr,Nat.add_sub_cancel_left] at bound
  exact (not_le_of_gt hs) (bound (by omega) hle hn hu hl hcap hd M hM)

end OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
