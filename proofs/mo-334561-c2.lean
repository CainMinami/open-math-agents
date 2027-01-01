import OMAStatements.S_mo_334561_c2
open OMA.S_mo_334561_c2
namespace Lens

/-- Diagonal translation quotient of the join of two directed triangles.
Index j is the difference of the initial vertices of the two edges. -/
def space : Gluing 3 2 5 where
  mate := fun (j,d) => ![(j-1,1),(j+1,0),(j+1,3),(j-1,2)] d
  vertex := fun _ => ![0,0,1,1]
  edge := ![![0,2,3,4,2,1], ![0,3,4,2,3,1], ![0,4,2,3,4,1]]

theorem manifold : ClosedOriented3 space := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, ?_, rfl⟩
  · unfold Function.Involutive
    decide
  · intro f h t u
    have h01 : f 0 = f 1 := h 0 1
    have h12 : f 1 = f 2 := h 1 1
    fin_cases t <;> fin_cases u <;> simp [h01, h12]
  · refine ⟨by decide, by decide, ?_⟩
    intro f h
    refine ⟨![f 0 0, f 0 2], ?_⟩
    intro t i
    fin_cases t <;> fin_cases i
    · rfl
    · exact ((h 0 0 0)).trans (h 2 2 0)
    · rfl
    · exact ((h 0 0 2)).trans (h 2 2 2)
    · exact (h 1 3 0)
    · exact (h 1 0 0)
    · exact (h 1 0 1)
    · exact ((h 1 1 2)).trans (h 2 2 2)
    · exact (h 2 2 0)
    · exact ((h 2 0 0)).trans (h 1 3 0)
    · exact (h 2 1 1)
    · exact (h 2 2 2)
  · refine ⟨by decide, by decide, ?_⟩
    intro f h
    refine ⟨![f 0 0, f 0 5, f 0 1, f 0 2, f 0 3], ?_⟩
    intro t i
    fin_cases t <;> fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ((h 0 0 2)).trans (h 2 2 2)
    · rfl
    · exact (h 1 3 0)
    · exact (h 1 3 2)
    · exact ((h 1 1 2)).trans (h 2 2 1)
    · exact (h 1 0 0)
    · exact (h 1 0 2)
    · exact (h 1 0 1)
    · exact (h 2 2 0)
    · exact (h 2 1 0)
    · exact (h 2 2 2)
    · exact ((h 2 0 0)).trans (h 1 3 2)
    · exact (h 2 2 1)
    · exact (h 2 1 1)

def color (a c : G) : Fin 5 → G := ![a,a,c,a+c,a+(a+c)]

theorem flatColor : ∀ a c, Flat space (color a c) := by
  unfold Flat
  decide

theorem recover (x : Fin 5 → G) (h : Flat space x) : color (x 0) (x 2) = x := by
  have h₁ : x 2 + x 1 = x 3 := h 0 1
  have h₂ : x 0 + x 2 = x 3 := h 0 2
  have h₃ : x 0 + x 3 = x 4 := h 1 2
  have hb : x 0 = x 1 := add_right_cancel (h₂.trans (h₁.symm.trans (add_comm _ _)))
  funext i
  fin_cases i
  · rfl
  · exact hb
  · rfl
  · exact h₂
  · exact (congrArg (x 0 + ·) h₂).trans h₃

def weight (x : Fin 5 → G) := ∑ t, twist (x (space.edge t 0))
  (x (space.edge t 3)) (x (space.edge t 5))

theorem wt : ∀ a c, weight (color a c) = if a = 0 then 0 else 1 := by
  unfold weight
  simp only [Fin.sum_univ_three]
  decide

theorem partition : DW space twist =
    ((3 : ℂ)^2)⁻¹ * ∑ p : G × G, phase (if p.1 = 0 then 0 else 1) := by
  classical
  unfold DW
  congr 1
  symm
  apply Finset.sum_bij (fun p _ => color p.1 p.2)
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, flatColor _ _⟩
  · intro p _ q _ h
    exact Prod.ext (congrFun h 0) (congrFun h 2)
  · intro x hx
    exact ⟨(x 0, x 2), Finset.mem_univ _, recover x (Finset.mem_filter.mp hx).2⟩
  · intro p _
    exact congrArg phase (wt p.1 p.2).symm

noncomputable def z : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem cube : z^3 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [z, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> simp [hs, show Real.sqrt 3 ^ 3 = Real.sqrt 3 * 3 by rw [pow_succ, hs, mul_comm]] <;> ring

theorem character (a b : G) : phase (a+b) = phase a * phase b := by
  change z ^ ((a.val + b.val) % 3) = z ^ a.val * z ^ b.val
  rw [← pow_add]
  exact (show z ^ (a.val + b.val) = z ^ ((a.val + b.val) % 3) from by
    conv_lhs => rw [← Nat.mod_add_div (a.val + b.val) 3]
    rw [pow_add, pow_mul, cube, one_pow, mul_one]).symm

theorem unitPhase (a : G) : ‖phase a‖ = 1 := by
  have hz : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, cube, norm_one]
  have hu : ‖z‖ = 1 := by
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z,
      mul_nonneg (norm_nonneg z) (sq_nonneg (‖z‖ - 1))]
  change ‖z ^ a.val‖ = 1
  rw [norm_pow, hu, one_pow]

theorem nontrivialTwist :
    ¬ ∃ f : G → G → ℂ, (∀ a b, f a b ≠ 0) ∧ ∀ a b c,
      phase (twist a b c) * f (a+b) c * f a b = f b c * f a (b+c) := by
  rintro ⟨f, hn, h⟩
  have h0 : z^0 * f 1 1 * f 1 0 = f 0 1 * f 1 1 := h 1 0 1
  have h1 : z^0 * f 2 1 * f 1 1 = f 1 1 * f 1 2 := h 1 1 1
  have h2 : z^1 * f 0 1 * f 1 2 = f 2 1 * f 1 0 := h 1 2 1
  rw [pow_zero, one_mul, mul_comm] at h0
  rw [pow_zero, one_mul, mul_comm] at h1
  rw [pow_one, mul_right_cancel₀ (hn 1 1) h0, mul_left_cancel₀ (hn 1 1) h1,
    mul_comm (f 1 2), mul_assoc] at h2
  have bad : z = 1 := mul_right_cancel₀ (mul_ne_zero (hn 0 1) (hn 1 2))
    (h2.trans (one_mul _).symm)
  have := congrArg Complex.re bad
  norm_num [z] at this

theorem imaginary : (DW space twist).im ≠ 0 := by
  rw [partition, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  have hr : ((3 : ℂ)^2)⁻¹ = Complex.ofReal (1/9) := by norm_num [one_div]
  rw [hr]
  change (Complex.ofReal (1/9) * ((z^0 + z^0 + z^0) + (z^1 + z^1 + z^1) +
    (z^1 + z^1 + z^1))).im ≠ 0
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp only [pow_zero, pow_one, Complex.add_im, Complex.one_im, z]
  positivity

end Lens

theorem OMA.solution : type_of% @OMA.S_mo_334561_c2.main := by
  exact ⟨Lens.character, Lens.unitPhase, by decide, by decide, Lens.nontrivialTwist,
    3, 2, 5, Lens.space, Lens.manifold, Lens.imaginary⟩
