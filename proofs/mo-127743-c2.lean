import OMAStatements.S_mo_127743_c2

open OMA.S_mo_127743_c2

namespace OMA.P_mo_127743_c2

lemma intertwines_id (n : ℕ) (U : Set ℂ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    Intertwines U A A (fun _ => 1) := by
  intro z _ i j
  simpa using hasDerivAt_const z ((1 : Matrix (Fin n) (Fin n) ℂ) i j)

lemma intertwines_comp {n m k : ℕ} (U : Set ℂ)
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (C : ℂ → Matrix (Fin k) (Fin k) ℂ)
    (M : ℂ → Matrix (Fin m) (Fin n) ℂ)
    (N : ℂ → Matrix (Fin k) (Fin m) ℂ)
    (hM : Intertwines U A B M) (hN : Intertwines U B C N) :
    Intertwines U A C (fun z => N z * M z) := by
  intro z hz i j
  have hsum : HasDerivAt
      (fun t => ∑ r : Fin m, N t i r * M t r j)
      (∑ r : Fin m, ((C z * N z - N z * B z) i r * M z r j +
        N z i r * (B z * M z - M z * A z) r j)) z := by
    exact HasDerivAt.fun_sum fun r _ => (hN z hz i r).mul (hM z hz r j)
  have hval :
      (∑ r : Fin m, ((C z * N z - N z * B z) i r * M z r j +
        N z i r * (B z * M z - M z * A z) r j)) =
      (C z * (N z * M z) - (N z * M z) * A z) i j := by
    have h1 : (∑ r : Fin m, (C z * N z - N z * B z) i r * M z r j) =
        ((C z * N z - N z * B z) * M z) i j := Matrix.mul_apply.symm
    have h2 : (∑ r : Fin m, N z i r * (B z * M z - M z * A z) r j) =
        (N z * (B z * M z - M z * A z)) i j := Matrix.mul_apply.symm
    rw [Finset.sum_add_distrib, h1, h2]
    have hmat : (C z * N z - N z * B z) * M z + N z * (B z * M z - M z * A z) =
        C z * (N z * M z) - (N z * M z) * A z := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [← Matrix.add_apply, hmat]
  rw [hval] at hsum
  exact hsum

lemma intertwines_horizontal {n m : ℕ} (U : Set ℂ)
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M : ℂ → Matrix (Fin m) (Fin n) ℂ)
    (y : ℂ → Fin n → ℂ)
    (hM : Intertwines U A B M) (hy : Horizontal U A y) :
    Horizontal U B (fun z => (M z).mulVec (y z)) := by
  intro z hz i
  have hsum : HasDerivAt
      (fun t => ∑ j : Fin n, M t i j * y t j)
      (∑ j : Fin n, ((B z * M z - M z * A z) i j * y z j +
        M z i j * (A z).mulVec (y z) j)) z := by
    exact HasDerivAt.fun_sum fun j _ => (hM z hz i j).mul (hy z hz j)
  have hval :
      (∑ j : Fin n, ((B z * M z - M z * A z) i j * y z j +
        M z i j * (A z).mulVec (y z) j)) =
      (B z).mulVec ((M z).mulVec (y z)) i := by
    have h1 : (∑ j : Fin n, (B z * M z - M z * A z) i j * y z j) =
        ((B z * M z - M z * A z).mulVec (y z)) i := rfl
    have h2 : (∑ j : Fin n, M z i j * (A z).mulVec (y z) j) =
        ((M z).mulVec ((A z).mulVec (y z))) i := rfl
    rw [Finset.sum_add_distrib, h1, h2]
    have hvec : (B z * M z - M z * A z).mulVec (y z) + (M z).mulVec ((A z).mulVec (y z)) =
        (B z).mulVec ((M z).mulVec (y z)) := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]
    exact congrFun hvec i
  rw [hval] at hsum
  exact hsum

lemma intertwines_linear {n m : ℕ} (U : Set ℂ)
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M₁ M₂ : ℂ → Matrix (Fin m) (Fin n) ℂ) (c : ℂ)
    (h₁ : Intertwines U A B M₁) (h₂ : Intertwines U A B M₂) :
    Intertwines U A B (fun z => c • M₁ z + M₂ z) := by
  intro z hz i j
  have h := ((h₁ z hz i j).const_mul c).add (h₂ z hz i j)
  have hval : c * (B z * M₁ z - M₁ z * A z) i j + (B z * M₂ z - M₂ z * A z) i j =
      (B z * (c • M₁ z + M₂ z) - (c • M₁ z + M₂ z) * A z) i j := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hval] at h
  exact h

end OMA.P_mo_127743_c2

theorem OMA.solution : type_of% @OMA.S_mo_127743_c2.main :=
  ⟨OMA.P_mo_127743_c2.intertwines_id,
   fun _ _ _ U A B C M N hM hN => OMA.P_mo_127743_c2.intertwines_comp U A B C M N hM hN,
   fun _ _ U A B M y hM hy => OMA.P_mo_127743_c2.intertwines_horizontal U A B M y hM hy,
   fun _ _ U A B M₁ M₂ c h₁ h₂ => OMA.P_mo_127743_c2.intertwines_linear U A B M₁ M₂ c h₁ h₂⟩
