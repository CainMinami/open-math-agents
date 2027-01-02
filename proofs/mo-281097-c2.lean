import OMAStatements.S_mo_281097_c2

open OMA.S_mo_281097_c2 Polynomial

namespace NormExample
noncomputable section

def Hit (t : F) : Prop := ∃ x : G F, (phi F x : F) = t

lemma Hit.mul {a b : F} (ha : Hit a) (hb : Hit b) : Hit (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, by rw [map_mul, Units.val_mul]⟩

lemma Hit.div {a b : F} (ha : Hit a) (hb : Hit b) : Hit (a / b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x / y, by simp⟩

lemma Hit.zpow {a : F} (ha : Hit a) (n : ℤ) : Hit (a ^ n) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x ^ n, by simp⟩

lemma hitFirst (a b t : F) (ht : t ≠ 0) (h : a*a + b*b = t) : Hit t := by
  let x : Q F 1 := ⟨a,b⟩
  have e : x.norm = t := by simpa [QuadraticAlgebra.norm_def, x] using h
  have u := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (e.symm ▸ isUnit_iff_ne_zero.mpr ht : IsUnit x.norm)
  refine ⟨(u.unit, 1), ?_⟩
  change x.norm * QuadraticAlgebra.norm (1 : Q F 5) = t
  rw [map_one, mul_one, e]

lemma hitTwo : Hit 2 := hitFirst 1 1 2 (by norm_num) (by norm_num)
lemma hitFive : Hit 5 := hitFirst 1 2 5 (by norm_num) (by norm_num)

lemma hitThree : Hit 3 := by
  have six : Hit 6 := by
    let x : Q F 5 := ⟨1,1⟩
    have e : x.norm = 6 := by norm_num [x, QuadraticAlgebra.norm_def]
    have u : IsUnit x := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, e, isUnit_iff_ne_zero]
      norm_num
    refine ⟨(1, u.unit), ?_⟩
    change QuadraticAlgebra.norm (1 : Q F 1) * x.norm = 6
    rw [map_one, one_mul, e]
  convert six.div hitTwo using 1
  norm_num

lemma squareOfCongruence (v : R) (h : PadicInt.toZModPow 3 v = 1) :
    ∃ z : R, z^2 = v := by
  have hk : 1 - v ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := by
    rw [RingHom.mem_ker, map_sub, map_one, h, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hk
  let f : Polynomial R := X^2 - C v
  have hs : ‖f.aeval (1 : R)‖ < ‖f.derivative.aeval (1 : R)‖ ^ 2 := by
    have ht : ‖(2 : R)‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    simp [f, derivative_pow, ht]
    norm_num at hk
    linarith
  obtain ⟨z, hz, _⟩ := hensels_lemma hs
  exact ⟨z, sub_eq_zero.mp (by simpa [f] using hz)⟩

lemma hitUnit (u : Rˣ) : Hit ((u : R) : F) := by
  let m := PadicInt.toZModPow (p := 2) 3
  have cases8 : ∀ a b : ZMod (2^3), a*b = 1 →
      a*1 = 1 ∨ a*3 = 1 ∨ a*5 = 1 ∨ a*(3*5) = 1 := by decide
  have aux (r : R) (hr : Hit (r : F)) (hn : (r : F) ≠ 0)
      (he : m u * m r = 1) : Hit ((u : R) : F) := by
    obtain ⟨z,hz⟩ := squareOfCongruence (u * r) (by rw [map_mul]; exact he)
    have hz' : (z : F)^2 = ((u : R) : F) * (r : F) := congrArg (fun t : R => (t : F)) hz
    have hu : ((u : R) : F) ≠ 0 := by exact fun e => u.ne_zero (Subtype.ext e)
    have hh := hitFirst z 0 _ (mul_ne_zero hu hn) (by simpa [pow_two] using hz')
    simpa [hn] using hh.div hr
  rcases cases8 (m u) (m ↑(u⁻¹)) (by rw [← map_mul, Units.mul_inv, map_one]) with h|h|h|h
  · exact aux 1 (by exact ⟨1, by simp⟩) (by simp) (by simpa using h)
  · exact aux 3 (by exact hitThree) (by norm_num) (by rw [map_ofNat]; exact h)
  · exact aux 5 (by exact hitFive) (by norm_num) (by rw [map_ofNat]; exact h)
  · exact aux (3*5) (by exact hitThree.mul hitFive) (by norm_num) (by rw [map_mul, map_ofNat, map_ofNat]; exact h)

lemma onto : Function.Surjective (phi F) := by
  intro t
  let n := (t : F).valuation
  have h : ‖(t : F) / 2^n‖ = 1 := by
    have h2 : ‖(2 : F)‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    rw [norm_div, norm_zpow, h2, Padic.norm_eq_zpow_neg_valuation t.ne_zero]
    simp [n, zpow_neg]
    exact inv_mul_cancel₀ (by positivity)
  have hu : Hit ((t : F) / 2^n) := hitUnit (PadicInt.mkUnits h)
  have ht : Hit (t : F) := by
    simpa only [div_mul_cancel₀ _ (show (2 : F)^n ≠ 0 by exact zpow_ne_zero n (by norm_num))] using hu.mul (hitTwo.zpow n)
  obtain ⟨x,hx⟩ := ht
  exact ⟨x, Units.ext hx⟩

lemma norm_extend (d : ℕ) (x : Q R d) :
    (extendQ d x).norm = (x.norm : F) := by
  simp [QuadraticAlgebra.norm_def, extendQ]

lemma obstruction (x : G R) : (phi R x : R) ≠ 3 := by
  intro e
  change (x.1.val.norm * x.2.val.norm : R) = 3 at e
  let m := PadicInt.toZModPow (p := 2) 2
  have he := congrArg m e
  simp only [QuadraticAlgebra.norm_def, map_mul, map_sub, map_add, map_neg,
    map_natCast, map_zero, map_ofNat] at he
  have bad : ∀ a b c d : ZMod (2^2),
      (a*a + b*b) * (c*c + 5*d*d) ≠ 3 := by decide
  apply bad (m x.1.val.re) (m x.1.val.im) (m x.2.val.re) (m x.2.val.im)
  simpa using he

lemma missed : phi F '' sourceParahoric ≠ targetParahoric := by
  intro e
  have h3 : ‖(3 : F)‖ = 1 := by
    exact Padic.norm_natCast_eq_one_iff (p := 2) (n := 3) |>.mpr (by decide)
  let u := PadicInt.mkUnits h3
  have hm : Units.map (algebraMap R F).toMonoidHom u ∈ targetParahoric := ⟨u, rfl⟩
  rw [← e] at hm
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hm
  have hv := congrArg (fun t : Fˣ => (t : F)) hx
  change (extendQ 1 x.1.val).norm * (extendQ 5 x.2.val).norm = (3 : F) at hv
  rw [norm_extend, norm_extend] at hv
  apply obstruction x
  apply Subtype.ext
  exact hv

end
end NormExample

theorem OMA.solution : type_of% @OMA.S_mo_281097_c2.main := by
  refine ⟨NormExample.onto, ?_, NormExample.missed⟩
  intro t
  refine ⟨1, ?_⟩
  rw [map_one]
  exact Subsingleton.elim _ _
