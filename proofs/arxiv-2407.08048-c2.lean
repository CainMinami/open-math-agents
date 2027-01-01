import OMAStatements.S_arxiv_2407_08048_c2
import Mathlib

/-
Route: `⟨D_{a,b} ψ, D_{a',b'} ψ⟩ = e((b'-b) a) ⟨ψ, D_{a'-a, b'-b} ψ⟩` (shift the summation index by `a`),
and `|e(x)| = 1`. For the discriminant, `(d-2)² < Δ_d = (d-1)² - 4 < (d-1)²` when `d ≥ 4`.
-/

namespace K2_arxiv_2407_08048

open OMA.S_arxiv_2407_08048_c2

lemma star_chi {d : ℕ} [NeZero d] (x : ZMod d) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]
  rfl

lemma norm_chi {d : ℕ} [NeZero d] (x : ZMod d) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma ip_D {d : ℕ} [NeZero d] (ψ : ZMod d → ℂ) (a b a' b' : ZMod d) :
    ip (D a b ψ) (D a' b' ψ) =
      ZMod.stdAddChar ((b' - b) * a) * ip ψ (D (a' - a) (b' - b) ψ) := by
  unfold ip D
  rw [← (Equiv.addRight a).sum_comp, Finset.mul_sum]
  on_goal 2 => simp
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, star_mul', star_chi]
  have key : ZMod.stdAddChar (-(b * (k + a))) * ZMod.stdAddChar (b' * (k + a)) =
      ZMod.stdAddChar ((b' - b) * a) * ZMod.stdAddChar ((b' - b) * k) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  have hk : k + a - a' = k - (a' - a) := by ring
  rw [hk]
  linear_combination (star (ψ k) * ψ (k - (a' - a))) * key

lemma norm_ip_D {d : ℕ} [NeZero d] (ψ : ZMod d → ℂ) (p q : ZMod d × ZMod d) :
    ‖ip (D p.1 p.2 ψ) (D q.1 q.2 ψ)‖ = ‖ip ψ (D (q - p).1 (q - p).2 ψ)‖ := by
  rw [ip_D, norm_mul, norm_chi, one_mul]
  rfl

lemma disc (d : ℤ) (hd : 4 ≤ d) :
    0 < (d + 1) * (d - 3) ∧ ¬ IsSquare ((d + 1) * (d - 3)) ∧
      ((d + 1) * (d - 3) % 4 = 0 ∨ (d + 1) * (d - 3) % 4 = 1) ∧
      (d - 1) ^ 2 - (d + 1) * (d - 3) = 4 := by
  refine ⟨by nlinarith, ?_, ?_, by ring⟩
  · rintro ⟨m, hm⟩
    have hm' : (d + 1) * (d - 3) = |m| * |m| := by rw [hm, abs_mul_abs_self]
    have h0 : 0 ≤ |m| := abs_nonneg m
    rcases le_or_gt |m| (d - 2) with h | h
    · nlinarith
    · have h' : d - 1 ≤ |m| := by omega
      nlinarith
  · obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' d
    · right
      rw [show (2 * k + 1) * (2 * k - 3) = 4 * (k * k - k - 1) + 1 by ring]
      omega
    · left
      rw [show (2 * k + 1 + 1) * (2 * k + 1 - 3) = 4 * (k * k - 1) by ring]
      omega

end K2_arxiv_2407_08048

open OMA.S_arxiv_2407_08048_c2 K2_arxiv_2407_08048 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_08048_c2.main := by
  refine ⟨fun d _ ψ => ⟨fun h p hp => ?_, fun h p q hpq => ?_⟩, disc⟩
  · have := h 0 p (Ne.symm hp)
    rwa [norm_ip_D, sub_zero] at this
  · rw [norm_ip_D]
    exact h (q - p) (sub_ne_zero.mpr (Ne.symm hpq))
