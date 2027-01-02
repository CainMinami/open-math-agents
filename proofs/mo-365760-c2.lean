import OMAStatements.S_mo_365760_c2

open OMA.S_mo_365760_c2
open scoped Pointwise

namespace Slope

def cone (a : ℤ) : Set G := {g | |g.val 0 0 - a * g.val 1 0| ≤ |g.val 1 0|}

lemma sep {a b : ℤ} (h : 2 < |a-b|) : Disjoint (cone a) (cone b) := by
  apply Set.disjoint_left.mpr
  intro g ha hb
  unfold cone at ha hb
  simp only [Set.mem_ofPred_eq] at ha hb
  have hy : g.val 1 0 ≠ 0 := by
    intro hz
    have hx : g.val 0 0 = 0 := by simpa [hz] using ha
    have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 0 0) g.inv_val
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hz] at e
  have t := abs_sub_le (g.val 0 0 - b * g.val 1 0) 0 (g.val 0 0 - a * g.val 1 0)
  rw [sub_zero, zero_sub, abs_neg, show g.val 0 0 - b * g.val 1 0 -
    (g.val 0 0 - a * g.val 1 0) = (a-b) * g.val 1 0 by ring, abs_mul] at t
  linarith [mul_lt_mul_of_pos_right h (abs_pos.mpr hy)]

lemma sends (a : ℤ) : gen a • (cone (-a))ᶜ ⊆ cone a := by
  rintro _ ⟨g, hg, rfl⟩
  change ¬ |g.val 0 0 - -a * g.val 1 0| ≤ |g.val 1 0| at hg
  change |((gen a).val * g.val) 0 0 - a * ((gen a).val * g.val) 1 0| ≤
    |((gen a).val * g.val) 1 0|
  simp [gen, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show a * g.val 0 0 + (a * a + 1) * g.val 1 0 -
    a * (g.val 0 0 + a * g.val 1 0) = g.val 1 0 by ring]
  simpa [sub_eq_add_neg] using (lt_of_not_ge hg).le

end Slope

open Slope

theorem OMA.solution : type_of% @OMA.S_mo_365760_c2.main := by
  intro n hn
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  refine FreeGroup.injective_lift_of_ping_pong _ (fun i : Fin n => cone (center i))
    (fun i => cone (-center i)) ?_ ?_ ?_ ?_ (fun i => sends (center i)) ?_
  · intro i
    exact ⟨gen (center i), by simp [cone, gen]⟩
  · intro i j hij
    apply sep
    unfold center
    rw [lt_abs]
    omega
  · intro i j hij
    apply sep
    unfold center
    rw [lt_abs]
    omega
  · intro i j
    apply sep
    unfold center
    rw [lt_abs]
    omega
  · intro i
    have e : (gen (center i))⁻¹ = gen (-center i) := by
      apply Units.ext
      change (gen (center i)).inv = (gen (-center i)).val
      simp [gen]
    change (gen (center i))⁻¹ • (cone (center i))ᶜ ⊆ cone (-center i)
    rw [e]
    simpa only [neg_neg] using sends (-center i)
