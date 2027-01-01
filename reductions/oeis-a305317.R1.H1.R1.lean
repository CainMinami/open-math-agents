import OMAReductions.R_oeis_a305317_R1
import Mathlib

/-!
Even maxima in the Markoff uniqueness problem (OEIS A305317, #426277).
Descent rules out common even coordinates. An even maximum therefore has
the form 2t with t odd. For such t, the product p of the two remaining
coordinates gives two simultaneous square tests, with both roots bounded
by 2t. Only uniqueness of the admissible product remains open.

Statement by @HenryHe520 and parent by @adavidzh.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a305317_R1_H1_R1
open OMA.S_oeis_a305317

def H1 : Prop := ∀ a b c r : ℕ, 0 < c →
  a^2 + b^2 + c^2 ≠ 2 * r * a * b * c

def H2 : Prop := ∀ t : ℕ, t % 2 = 1 →
  let fits (p : ℕ) := p % 2 = 1 ∧ ∃ a b : ℕ, b < a ∧ a + b ≤ 2*t ∧
    2*a^2 + 2*t^2 = (3*t+1)*p ∧ 2*b^2 + 2*t^2 + p = 3*t*p
  ∀ p q : ℕ, fits p → fits q → p = q

lemma square_residue (x : ℕ) : ∃ k : ℕ, x^2 = 4*k + x%2 := by
  rcases Nat.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨a^2, ?_⟩
    rw [show x%2 = 0 by omega, ha]
    ring
  · refine ⟨a^2 + a, ?_⟩
    rw [show x%2 = 1 by omega, ha]
    ring

theorem descent : H1 := by
  intro x y z
  induction z using Nat.strong_induction_on generalizing x y with
  | h z ih =>
    intro r hz e
    obtain ⟨i, hi⟩ := square_residue x
    obtain ⟨j, hj⟩ := square_residue y
    obtain ⟨k, hk⟩ := square_residue z
    have one : x%2 = 0 ∨ y%2 = 0 ∨ z%2 = 0 := by
      rw [show 2*r*x*y*z = 2*(r*x*y*z) by ring] at e
      omega
    have four : 4 ∣ 2*r*x*y*z := by
      rcases one with hx | hy | hw
      · obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hx
        exact ⟨r*a*y*z, by rw [ha]; ring⟩
      · obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hy
        exact ⟨r*x*b*z, by rw [hb]; ring⟩
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hw
        exact ⟨r*x*y*c, by rw [hc]; ring⟩
    obtain ⟨w, hw⟩ := four
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero (show x%2 = 0 by omega)
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero (show y%2 = 0 by omega)
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (show z%2 = 0 by omega)
    apply ih c (by omega) a b (2*r) (by omega)
    rw [ha, hb, hc] at e
    linarith only [e]

lemma ordered {m : ℕ} (hm : IsMarkoffNumber m) :
    ∃ x y, x ≤ y ∧ y ≤ m ∧ IsMarkoffTriple x y m := by
  have sort (x y z : ℕ) (h : IsMarkoffTriple x y z) (hx : x ≤ z) (hy : y ≤ z) :
      ∃ a b, a ≤ b ∧ b ≤ z ∧ IsMarkoffTriple a b z := by
    rcases le_total x y with hxy | hyx
    · exact ⟨x, y, hxy, hy, h⟩
    exact ⟨y, x, hyx, hx, h.2.1, h.1, h.2.2.1, by linarith only [h.2.2.2]⟩
  obtain ⟨x, y, z, h, hm⟩ := hm
  rcases le_total y z with hy | hz
  · rw [max_eq_right hy] at hm
    rcases le_total x z with hx | hx
    · rw [max_eq_right hx] at hm
      exact hm ▸ sort x y z h hx hy
    rw [max_eq_left hx] at hm
    rw [← hm]
    exact sort y z x ⟨h.2.1, h.2.2.1, h.1, by linarith only [h.2.2.2]⟩ (hy.trans hx) hx
  rw [max_eq_left hz] at hm
  rcases le_total x y with hx | hx
  · rw [max_eq_right hx] at hm
    rw [← hm]
    exact sort x z y ⟨h.1, h.2.2.1, h.2.1, by linarith only [h.2.2.2]⟩ hx hz
  rw [max_eq_left hx] at hm
  rw [← hm]
  exact sort y z x ⟨h.2.1, h.2.2.1, h.1, by linarith only [h.2.2.2]⟩ hx (hz.trans hx)

lemma encode (noEven : H1) {x y t : ℕ} (hxy : x ≤ y) (hy : y ≤ 2*t)
    (h : IsMarkoffTriple x y (2*t)) :
    t%2 = 1 ∧ (x*y)%2 = 1 ∧ ∃ a b : ℕ, b < a ∧ a+b ≤ 2*t ∧
      2*a^2 + 2*t^2 = (3*t+1)*(x*y) ∧ 2*b^2 + 2*t^2 + x*y = 3*t*(x*y) := by
  obtain ⟨px, _, pt, e⟩ := h
  obtain ⟨i, hi⟩ := square_residue x
  obtain ⟨j, hj⟩ := square_residue y
  have par : x%2 = y%2 := by
    rw [show 3*x*y*(2*t) = 2*(3*x*y*t) by ring, show (2*t)^2 = 4*t^2 by ring] at e
    omega
  have ox : x%2 = 1 := by
    by_contra hn
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero (show x%2 = 0 by omega)
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero (show y%2 = 0 by omega)
    apply noEven a b t 3 (by omega)
    rw [ha, hb] at e
    linarith only [e]
  have ot : t%2 = 1 := by
    by_contra hn
    obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero (show t%2 = 0 by omega)
    rw [hw, show 3*x*y*(2*(2*w)) = 4*(3*x*y*w) by ring,
      show (2*(2*w))^2 = 4*(4*w^2) by ring] at e
    omega
  have op : (x*y)%2 = 1 := by rw [Nat.mul_mod, ← par, ox]
  let a := (x+y)/2
  let b := (y-x)/2
  have ha : x+y = 2*a := by unfold a; omega
  have hb : y = x+2*b := by unfold b; omega
  refine ⟨ot, op, a, b, by omega, by omega, ?_, ?_⟩
  · linarith only [e, congrArg (fun w : ℕ => w^2) ha]
  · have eq : y^2 + x^2 = 4*b^2 + 2*x*y := by rw [hb]; ring
    linarith only [e, eq]

lemma sq_inj {a b : ℕ} (e : a^2 = b^2) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · nlinarith
  · exact h
  · nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a305317_R1.H1 := by
  intro noEven unique m evenM mark
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero evenM
  obtain ⟨x, y, hxy, hy, h⟩ := ordered mark
  refine ⟨(x, y), ⟨hxy, hy, h⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨huv, hv, g⟩
  change u ≤ v at huv
  change v ≤ 2*t at hv
  change IsMarkoffTriple u v (2*t) at g
  have a := encode noEven hxy hy h
  have b := encode noEven huv hv g
  have prodEq : u*v = x*y := unique t a.1 _ _ b.2 a.2
  have sumEq : u+v = x+y := by
    apply sq_inj
    linarith only [h.2.2.2, g.2.2.2, prodEq, congrArg (fun w : ℕ => w*t) prodEq]
  have diffEq : v-u = y-x := by
    apply sq_inj
    have e (i j : ℕ) (hij : i ≤ j) : (j-i)^2 + 4*(i*j) = (i+j)^2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Nat.add_sub_cancel_left]
      ring
    have a1 := e u v huv
    rw [prodEq, sumEq] at a1
    exact Nat.add_right_cancel (a1.trans (e x y hxy).symm)
  exact Prod.ext (show u = x by omega) (show v = y by omega)

end OMA.R_oeis_a305317_R1_H1_R1
