import OMAReductions.R_oeis_a352148_R1_H1_R1_H2_R1
import Mathlib

/-!
The leading estimate adapts A352148.leading_mask from oeis-a352148.R1.H2.R1
to the even case. The low four places are independent of the shift length.
We enumerate a pair of four-bit words for each possible nonzero digit.
-/

namespace EvenBlocks352E

open A352148

private def word (d : ℕ) (a b c e : Fin 2) : ℕ :=
  a.val*d + 10*(b.val*d + 10*(c.val*d + 10*(e.val*d)))

private lemma bit {d n : ℕ} (h : n = 0 ∨ n = d) :
    ∃ a : Fin 2, n = a.val * d := by
  rcases h with rfl | rfl
  · exact ⟨0, (zero_mul d).symm⟩
  · exact ⟨1, (one_mul _).symm⟩

private lemma encode {d n : ℕ} (h : ∀ z ∈ Nat.digits 10 n, z = 0 ∨ z = d) :
    ∃ a b c e : Fin 2, n % 10000 = word d a b c e := by
  obtain ⟨ha,h⟩ := (allowed_step d n).mp h
  obtain ⟨hb,h⟩ := (allowed_step d _).mp h
  obtain ⟨hc,h⟩ := (allowed_step d _).mp h
  obtain ⟨he,_⟩ := (allowed_step d _).mp h
  obtain ⟨a,ha'⟩ := bit ha
  obtain ⟨b,hb'⟩ := bit hb
  obtain ⟨c,hc'⟩ := bit hc
  obtain ⟨e,he'⟩ := bit he
  refine ⟨a,b,c,e,?_⟩
  unfold word
  rw [← ha', ← hb', ← hc', ← he']
  omega

set_option maxRecDepth 10000 in
private theorem four :
    ∀ (d : Fin 10) (a b c e f g h i : Fin 2),
    let x := word d.val a b c e
    let q := word d.val f g h i
    (2 * x) % 10 ≠ 0 ∧ x % 10 = d.val →
    ¬ ∀ z ∈ Nat.digits 10 ((q + 2 * x ^ 2) % 10000), z = 0 ∨ z = d.val := by
  decide +kernel

private lemma obstruction {u b d : ℕ} (hu : (2*u) % 10 ≠ 0) (hd : u % 10 = d)
    (hx : ∀ z ∈ Nat.digits 10 (u % 10000), z = 0 ∨ z = d)
    (hb : ∀ z ∈ Nat.digits 10 (b % 10000), z = 0 ∨ z = d)
    (hy : ∀ z ∈ Nat.digits 10 (b + 2 * u ^ 2), z = 0 ∨ z = d) : False := by
  obtain ⟨a,c,e,f,ex⟩ := encode hx
  obtain ⟨g,h,i,j,eb⟩ := encode hb
  rw [Nat.mod_mod] at ex eb
  have bad := four ⟨d, by omega⟩ a c e f g h i j
  dsimp only at bad
  rw [← ex, ← eb] at bad
  apply bad ⟨by omega, by omega⟩
  have eu : u % 10000 ≡ u [MOD 10000] := Nat.mod_mod _ _
  have eq : b % 10000 ≡ b [MOD 10000] := Nat.mod_mod _ _
  have em := eq.add ((eu.pow 2).mul_left 2)
  unfold Nat.ModEq at em
  rw [em]
  have p := (allowed_blocks (d := d) (l := (b + 2 * u ^ 2) % 10000)
    (u := (b + 2 * u ^ 2) / 10000) 4 (Nat.mod_lt _ (by decide))).mp
  exact (p (by rw [show (10:ℕ)^4 = 10000 by decide, Nat.mod_add_div]; exact hy)).1

theorem root (u Q : ℕ) (hQ : 0 < Q) :
    u / Q = Nat.sqrt ((u / Q + 2 * u ^ 2) / Q ^ 2 / 2) := by
  let b := u / Q
  have lo : Q*b ≤ u := Nat.mul_div_le _ _
  have up : u + 1 ≤ Q*(b+1) := by
    rw [mul_add, mul_one]
    have hh : u % Q + Q*b = u := Nat.mod_add_div _ _
    have := Nat.mod_lt u hQ
    omega
  have small : b ≤ u := Nat.div_le_self _ _
  apply Nat.eq_sqrt'.mpr
  rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity),
    Nat.div_lt_iff_lt_mul (by positivity)]
  constructor
  · calc
      b^2 * (Q^2 * 2) = 2 * (Q*b)^2 := by ring
      _ ≤ 2 * u^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2)
      _ ≤ b + 2*u^2 := Nat.le_add_left _ _
  · calc
      b + 2*u^2 < 2 * (u+1)^2 := by nlinarith only [small, Nat.zero_le u]
      _ ≤ 2 * (Q*(b+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up 2)
      _ = (b+1)^2 * (Q^2 * 2) := by ring

theorem blocks : OMA.R_oeis_a352148_R1_H1_R1_H2_R1.H1 := by
  intro u k _h hunit b y ha hy
  constructor
  · dsimp only [y, b]
    rw [pow_mul]
    exact root u (10^k) (by positivity)
  intro hb
  let w := u % 10 ^ k + 10 ^ k * (b % 10000)
  have hw : ∀ z ∈ Nat.digits 10 w, z = 0 ∨ z = u % 10 :=
    (allowed_blocks k (Nat.mod_lt _ (by positivity))).mpr ⟨ha,hb⟩
  have he : w ≡ u [MOD 10000] := by
    have r : b % 10000 ≡ b [MOD 10000] := Nat.mod_mod _ _
    have e := (Nat.ModEq.refl (u % 10 ^ k)).add (r.mul_left (10^k))
    dsimp only [b] at e
    rw [Nat.mod_add_div] at e
    exact e
  have hx : ∀ z ∈ Nat.digits 10 (u % 10000), z = 0 ∨ z = u % 10 := by
    unfold Nat.ModEq at he
    rw [← he]
    have p := (allowed_blocks (d := u % 10) (l := w % 10000)
      (u := w / 10000) 4 (Nat.mod_lt _ (by decide))).mp
    exact (p (by rw [show (10:ℕ)^4 = 10000 by decide, Nat.mod_add_div]; exact hw)).1
  exact obstruction hunit rfl hx hb hy

end EvenBlocks352E

theorem OMA.solution : OMA.R_oeis_a352148_R1_H1_R1_H2_R1.H1 := EvenBlocks352E.blocks
