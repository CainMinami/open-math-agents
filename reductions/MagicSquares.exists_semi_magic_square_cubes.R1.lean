import FormalConjectures.Wikipedia.MagicSquares

/-! Three translates of the same three-point pattern of cubes give a square
by indexing the two summands along opposite cyclic diagonals. -/

namespace OMA.R_MagicSquares_exists_semi_magic_square_cubes_R1

/-- Some pair of positive gaps occurs at three different starting cubes.
No disjointness between the translated triples is required. -/
def H1 : Prop :=
  ∃ d e : ℕ, 0 < d ∧ d < e ∧ ∃ S : Finset ℕ, 2 < S.card ∧
    ∀ x ∈ S, ∀ h ∈ ({0, d, e} : Finset ℕ), ∃ n : ℕ, 0 < n ∧ x + h = n ^ 3

/-- Positive cubes contain no nonconstant three-term progression. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ 3 + c ^ 3 = 2 * b ^ 3 → a = b

lemma distinct (h : H2) (u v : Fin 3 → ℕ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (cube : ∀ i j, ∃ n : ℕ, 0 < n ∧ u i + v j = n ^ 3) :
    Function.Injective2 (fun i j => u i + v j) := by
  intro i k j l he
  change u i + v j = u k + v l at he
  obtain ⟨a, ha, ea⟩ := cube i l
  obtain ⟨b, hb, eb⟩ := cube i j
  obtain ⟨c, hc, ec⟩ := cube k j
  have hab := h a b c ha hb hc (by omega)
  subst a
  exact ⟨hu (by omega), hv (by omega)⟩

theorem main : H1 → H2 → type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  rintro ⟨d, e, hd, he, S, hs, cubes⟩ h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hs
  let u : Fin 3 → ℕ := ![x, y, z]
  let v : Fin 3 → ℕ := ![0, d, e]
  have hu : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u] <;> omega
  have hv : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v] <;> omega
  have cube (i j : Fin 3) : ∃ n : ℕ, 0 < n ∧ u i + v j = n ^ 3 := by
    apply cubes (u i) _ (v j)
    · fin_cases j <;> simp [v]
    · fin_cases i <;> simp [u, hx, hy, hz]
  let m (i j : Fin 3) := u (i + j) + v (i - j)
  refine ⟨m, (∑ i, u i) + ∑ i, v i, ?_, fun i j => cube _ _, ?_, ?_⟩
  · intro i k j l eq
    obtain ⟨a, b⟩ := distinct h u v hu hv cube (a₁ := i + j) (a₂ := k + l)
      (b₁ := i - j) (b₂ := k - l) eq
    have latin : ∀ i j k l : Fin 3, i + j = k + l → i - j = k - l → i = k ∧ j = l := by
      decide
    exact latin i j k l a b
  · intro i
    unfold m
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.addLeft i) u) ((Equiv.subLeft i).sum_comp v)
  · intro j
    unfold m
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.addRight j) u) ((Equiv.subRight j).sum_comp v)

end OMA.R_MagicSquares_exists_semi_magic_square_cubes_R1
