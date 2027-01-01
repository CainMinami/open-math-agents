import OMAStatements.S_mo_247953_c2

open OMA.S_mo_247953_c2 Polynomial
namespace Counterexample
noncomputable section

def ident (A : CDGA ℚ) : Hom A A where
  app _ x := x
  mem _ _ h := h
  add _ _ _ _ _ := rfl
  smul _ _ _ _ := rfl
  unit := rfl
  mul _ _ _ _ _ _ := rfl
  diff _ _ _ := rfl

abbrev base : CDGA ℚ where
  M := ℚ
  V i := if i = 0 then ⊤ else ⊥
  one := 1
  unit_mem := by simp
  mul _ _ x y := x*y
  d _ _ := 0
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · subst i
      simpa using Submodule.smul_mem (if j = 0 then (⊤ : Submodule ℚ ℚ) else ⊥) x hy
    · simp [hi] at hx
      simp [hx]
  unit := by simp
  assoc := by intros; exact mul_assoc _ _ _
  comm := by
    intro i j x y hx _
    by_cases hi : i = 0
    · simp [hi, mul_comm]
    · simp [hi] at hx
      simp [hx]
  mul_add := by intros; exact mul_add _ _ _
  mul_smul := by intros; simp [mul_left_comm]
  d_mem := by simp
  d_add := by simp
  d_smul := by simp
  d_unit := rfl
  sq := by simp
  leibniz := by simp

/- In degree 2n use u^n ℚ[z], in degree 2n+1 use u^n η ℚ[z].
Here u is invertible, du = 2uη, dz = η and η² = 0. -/
def L (i : ℤ) (x : ℚ[X]) := derivative x + C (i : ℚ) * x

abbrev K : CDGA ℚ where
  M := ℚ[X]
  V _ := ⊤
  one := 1
  unit_mem := by simp
  mul i j x y := if i % 2 = 1 ∧ j % 2 = 1 then 0 else x*y
  d i x := if i % 2 = 1 then 0 else L i x
  mul_mem := by simp
  unit := by simp
  assoc := by
    intro i j l x y z _ _ _
    split_ifs <;> first | omega | simp [mul_assoc]
  comm := by
    intro i j x y _ _
    by_cases h : i % 2 = 1 ∧ j % 2 = 1
    · simp [h.1, h.2]
    · simp [h, show ¬ (j % 2 = 1 ∧ i % 2 = 1) from mt And.symm h, mul_comm]
  mul_add := by intros; split_ifs <;> simp [mul_add]
  mul_smul := by intros; split_ifs <;> simp
  d_mem := by simp
  d_add := by intros; split_ifs <;> simp [L, mul_add]; ring
  d_smul := by intros; split_ifs <;> simp [L, smul_add]
  d_unit := by simp [L]
  sq := by
    intro i x _
    split_ifs <;> first | rfl | omega | simp [L]
  leibniz := by
    intro i j x y _ _
    by_cases hi : i % 2 = 1
    · by_cases hj : j % 2 = 1
      · simp [hi, hj, L]
      · simp [hi, hj, show (i+j)%2 = 1 by omega, show (j+1)%2 = 1 by omega]
    · by_cases hj : j % 2 = 1
      · simp [hi, hj, show (i+j)%2 = 1 by omega, show (i+1)%2 = 1 by omega]
      · simp [hi, hj, show (i+j)%2 ≠ 1 by omega, L, derivative_mul]
        ring

def incl : Hom base K where
  app _ x := C (x : ℚ)
  mem := by intros; exact Submodule.mem_top
  add := by intros; exact map_add C _ _
  smul := by
    intro i x r _
    change C (r * (x : ℚ)) = r • C (x : ℚ)
    rw [map_mul, smul_eq_C_mul]
  unit := map_one C
  mul := by
    intro i j x y hx _
    change C ((x : ℚ) * (y : ℚ)) = if i%2 = 1 ∧ j%2 = 1 then 0 else C x * C y
    rw [map_mul]
    split
    · have hi : i ≠ 0 := by omega
      have e : (x : ℚ) = 0 := by simpa [base, hi] using hx
      simp [e]
    · rfl
  diff := by
    intro i x hx
    change C (0 : ℚ) = if i%2 = 1 then 0 else L i (C (x : ℚ))
    by_cases hi : i = 0
    · simp [hi, L]
    · have e : (x : ℚ) = 0 := by simpa [base, hi] using hx
      simp [e, L]

lemma L_surj (i : ℤ) (p : ℚ[X]) : ∃ q, p = L i q := by
  by_cases hi : i = 0
  · subst i
    simp only [L, Int.cast_zero, map_zero, zero_mul, add_zero]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x+y, (map_add derivative x y).symm⟩
    | monomial n a =>
      refine ⟨monomial (n+1) (a / ((n+1 : ℕ) : ℚ)), ?_⟩
      rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]
  have hn : (i : ℚ) ≠ 0 := by exact_mod_cast hi
  have hC : C (i : ℚ) * C (i : ℚ)⁻¹ = (1 : ℚ[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hn, map_one]
  suffices ∀ n : ℕ, ∀ x : ℚ[X], x.natDegree ≤ n → ∃ y, x = L i y from
    this _ p le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    have hd : ∃ y, derivative x = L i y := by
      by_cases h : x.natDegree = 0
      · exact ⟨0, by simp [L, derivative_of_natDegree_zero h]⟩
      · exact ih _ (lt_of_lt_of_le (natDegree_derivative_lt h) hx) _ le_rfl
    obtain ⟨y, hy⟩ := hd
    refine ⟨C (i : ℚ)⁻¹ * (x-y), ?_⟩
    unfold L at *
    rw [derivative_C_mul, map_sub, hy, ← mul_assoc, hC, one_mul]
    rw [add_sub_cancel_left, ← mul_assoc, mul_comm (C (i : ℚ)⁻¹), hC, one_mul]
    ring

lemma L_inj (i : ℤ) (hi : i ≠ 0) (p : ℚ[X]) (h : L i p = 0) : p = 0 := by
  have hn : (i : ℚ) ≠ 0 := by exact_mod_cast hi
  have e : derivative p = -(C (i : ℚ) * p) := eq_neg_of_add_eq_zero_left h
  by_cases hp : p.natDegree = 0
  · rw [derivative_of_natDegree_zero hp] at e
    exact (mul_eq_zero.mp (neg_eq_zero.mp e.symm)).resolve_left (by simp [hi])
  · have hlt := natDegree_derivative_lt hp
    rw [e, natDegree_neg, natDegree_C_mul hn] at hlt
    exact (lt_irrefl _ hlt).elim

lemma acyclic : Acyclic K := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ hx
    change ℚ[X] at x
    change L 0 x = 0 at hx
    have e : derivative x = 0 := by simpa [L] using hx
    refine ⟨x.coeff 0, 0, Submodule.zero_mem _, ?_⟩
    change x = x.coeff 0 • (1 : ℚ[X]) + 0
    rw [smul_eq_C_mul, mul_one, add_zero]
    exact eq_C_of_derivative_eq_zero e
  · intro r y _ h
    change r • (1 : ℚ[X]) = 0 at h
    simpa [smul_eq_C_mul] using h
  · intro i hi x _ hx
    change ℚ[X] at x
    by_cases h : i % 2 = 1
    · obtain ⟨y, hy⟩ := L_surj (i-1) x
      refine ⟨y, by simp [K], ?_⟩
      change x = if (i-1)%2 = 1 then 0 else L (i-1) y
      rwa [if_neg (by omega)]
    · change (if i%2 = 1 then 0 else L i x) = 0 at hx
      rw [if_neg h] at hx
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      change x = if (i-1)%2 = 1 then 0 else L (i-1) 0
      rw [if_pos (by omega)]
      exact L_inj i hi x hx

lemma initial {T : CDGA ℚ} (a b : Hom base T) : a.EqOn b := by
  intro i x hx
  change ℚ at x
  by_cases hi : i = 0
  · subst i
    have e : x • base.one = x := mul_one x
    have ha := a.smul 0 base.one x base.unit_mem
    have hb := b.smul 0 base.one x base.unit_mem
    rw [e, a.unit] at ha
    rw [e, b.unit] at hb
    exact ha.trans hb.symm
  · have e : x = 0 := by simpa [base, hi] using hx
    have ha := a.smul i x 0 hx
    have hb := b.smul i x 0 hx
    rw [zero_smul, zero_smul] at ha hb
    subst x
    exact ha.trans hb.symm

lemma tensor : TensorInclusion incl K := by
  refine ⟨ident K, fun T a b => ⟨b, initial _ _, fun _ _ _ => rfl, ?_⟩⟩
  intro h _ e
  exact e

lemma impossible (f : Hom K base) : False := by
  have h := f.mul 2 (-2) 1 1 (by simp [K]) (by simp [K])
  have hx := f.mem 2 1 (by simp [K])
  have e : f.app 2 1 = 0 := by simpa [base] using hx
  have prod : K.mul 2 (-2) 1 1 = K.one := by
    change (1 : ℚ[X]) * 1 = 1
    exact mul_one _
  rw [prod, show (2 : ℤ) + (-2) = 0 by decide, f.unit, e] at h
  change (1 : ℚ) = 0 * _ at h
  simp at h

def point : SimplexForms base 0 where
  obj := base
  incl := ident base
  coord _ := base.one
  coord_mem _ := base.unit_mem
  sum_coord := by simp
  universal := by
    intro T g t _ ht
    refine ⟨g, initial _ _, ?_, fun h _ _ => initial _ _⟩
    intro i
    rw [g.unit]
    have e : t 0 = T.one := by simpa using ht
    rw [show i = 0 by omega, e]

def points (m : ℕ) (hm : m ≤ 0) : SimplexForms base m :=
  (Nat.eq_zero_of_le_zero hm).symm ▸ point

lemma noLift (h : IsTrivialKanFibration incl base) : False := by
  obtain ⟨a, _⟩ := h 0 points (ident base)
    (fun m hm => (Nat.not_lt_zero m hm).elim)
    (fun m hm => (Nat.not_lt_zero m hm).elim)
    (fun l _ hl => (Nat.not_lt_zero l hl).elim)
  exact impossible a

end
end Counterexample

open Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247953_c2.main) := by
  intro h
  exact noLift (h ℚ base base K K incl acyclic tensor)
