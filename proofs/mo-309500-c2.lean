import OMAStatements.S_mo_309500_c2

open OMA.S_mo_309500_c2

-- At a fixed edge, reflection exchanges the two face sums and reverses
-- each signed difference. Thus the two triangle factors are invariant together.
private theorem faces (x b c e f s : ℕ) (h : Adm x b c) (k : Adm x e f)
    (hs : 2 * s = b + c + e + f) :
    Adm x (s-b) (s-c) ∧ Adm x (s-e) (s-f) ∧
    triSq x b c * triSq x e f = triSq x (s-b) (s-c) * triSq x (s-e) (s-f) := by
  unfold Adm at *
  have hb : b ≤ s := by omega
  have hc : c ≤ s := by omega
  have he : e ≤ s := by omega
  have hf : f ≤ s := by omega
  have hbc : s-b + (s-c) = e + f := by omega
  have hef : s-e + (s-f) = b + c := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [add_assoc x (s-b), hbc]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [add_assoc x (s-e), hef]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · unfold triSq
    rw [show x + (s-b) - (s-c) = x + c - b by omega,
        show x + (s-c) - (s-b) = x + b - c by omega,
        show x + (s-e) - (s-f) = x + f - e by omega,
        show x + (s-f) - (s-e) = x + e - f by omega,
        add_assoc x (s-b), add_assoc x (s-e), hbc, hef,
        ← add_assoc x e f, ← add_assoc x b c, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ac_rfl

private theorem permuteCore (p q r u v w z : ℕ) :
    racahCore p q r u v w z = racahCore q p u r z w v := by
  unfold racahCore
  have lo : max (max p q) (max r u) = max (max q p) (max u r) := by omega
  have hi : min (min v w) z = min (min z w) v := by omega
  rw [lo, hi]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  ac_rfl

private theorem reflectSum (a b c d e f s : ℕ) (hs : 2*s = b+c+e+f)
    (hb : b ≤ s) (hc : c ≤ s) (he : e ≤ s) (hf : f ≤ s) :
    racahSum a b c d e f = racahSum a (s-b) (s-c) d (s-e) (s-f) := by
  unfold racahSum
  rw [permuteCore]
  congr 1 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_309500_c2.main := by
  intro a b c d e f h₁ h₂ h₃ h₄
  let s := (b+c+e+f)/2
  have hs : 2*s = b+c+e+f := by
    unfold Adm at h₁ h₂
    dsimp [s]
    omega
  obtain ⟨k₁, k₂, ha⟩ := faces a b c e f s h₁ h₂ hs
  obtain ⟨k₃, k₄, hd⟩ := faces d b f e c s h₃ h₄ (by omega)
  have hr := reflectSum a b c d e f s hs (by unfold Adm at h₁ h₂; omega)
    (by unfold Adm at h₁ h₂; omega) (by unfold Adm at h₁ h₂; omega)
    (by unfold Adm at h₁ h₂; omega)
  unfold sixj
  rw [if_pos ⟨h₁, h₂, h₃, h₄⟩, if_pos ⟨k₁, k₂, k₃, k₄⟩,
      mul_assoc (triSq a b c * triSq a e f), ha, hd, hr, ← mul_assoc]
