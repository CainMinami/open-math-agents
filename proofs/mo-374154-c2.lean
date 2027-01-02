import OMAStatements.S_mo_374154_c2

namespace OMA.S_mo_374154_c2
noncomputable section
variable {n d k : ℕ}

private def rows (n d k : ℕ) : Rows n d k ≃ Degree n d k where
  toFun z := ⟨k + z.1.val * n - z.2.val, z.2.val, d - z.1.val, z.1.val,
    Nat.sub_add_cancel (Nat.le_of_lt_succ z.2.isLt),
    Nat.sub_add_cancel (Nat.le_of_lt_succ z.1.isLt)⟩
  invFun m := ⟨⟨m.V, by have := m.vertical; omega⟩,
    ⟨m.B, by change m.B < k + m.V * n + 1; have := m.horizontal; omega⟩⟩
  left_inv _ := rfl
  right_inv m := by
    obtain ⟨a,b,u,v,h,g⟩ := m
    dsimp
    have ha : k + v * n - b = a := by omega
    have hu : d - v = u := by omega
    simp only [ha, hu]

private theorem nz (p : Frame) : (evaluation p : Degree n d k → ℂ) ≠ 0 := by
  intro h
  rcases p.base with ha | hb <;> rcases p.fibre with hu | hv
  · have := congrFun h ⟨k,0,d,0,by simp,by simp⟩
    simp [evaluation, ha, hu] at this
  · have := congrFun h ⟨k+d*n,0,0,d,by simp,by simp⟩
    simp [evaluation, ha, hv] at this
  · have := congrFun h ⟨0,k,d,0,by simp,by simp⟩
    simp [evaluation, hb, hu] at this
  · have := congrFun h ⟨0,k+d*n,0,d,by simp,by simp⟩
    simp [evaluation, hb, hv] at this

private def morphism (n d k : ℕ) :
    Hirzebruch n → Projectivization ℂ (Degree n d k → ℂ) :=
  Quot.lift (fun p => Projectivization.mk ℂ (evaluation p) (nz p)) (by
    intro p q h
    obtain ⟨r,t,_,_,ha,hb,hu,hv⟩ := h
    symm
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨r ^ (k + d * n) * t ^ d, ?_⟩
    funext m
    have hdeg : k + d * n = m.A + m.B + n * m.U := by
      simp only [m.horizontal, ← m.vertical]
      ring
    rw [hdeg]
    simp only [Pi.smul_apply, smul_eq_mul, evaluation, ha, hb, hu, hv,
      ← m.vertical, pow_add, pow_mul, mul_pow]
    ring)

private theorem chart (p : Frame) (ha : p.a ≠ 0) (hu : p.u ≠ 0) :
    Quot.mk (Rescale n) p = patch n (p.b / p.a) (p.a ^ n * p.v / p.u) := by
  apply Quot.sound
  refine ⟨p.a⁻¹, p.a ^ n / p.u, inv_ne_zero ha, div_ne_zero (pow_ne_zero _ ha) hu,
    ?_, ?_, ?_, ?_⟩
  all_goals dsimp; try simp only [inv_pow]
  all_goals field_simp

private def point (x y : ℂ) : Frame :=
  ⟨1,x,1,y,Or.inl one_ne_zero,Or.inl one_ne_zero⟩

private theorem formula (x y : ℂ) (w : Degree n d k → ℂ) (hw : w ≠ 0) :
    morphism n d k (patch n x y) = Projectivization.mk ℂ w hw ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Rows n d k,
        w (rows n d k z) = c * x ^ z.2.val * y ^ z.1.val := by
  change Projectivization.mk ℂ (evaluation (point x y)) (nz _) = _ ↔ _
  rw [eq_comm, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c, ?_, fun z => ?_⟩
    · rintro rfl
      exact hw (by rw [← h, zero_smul])
    · rw [← h]
      simp [evaluation, point, rows, mul_assoc]
  · rintro ⟨c,_,h⟩
    refine ⟨c, ?_⟩
    funext m
    obtain ⟨z,rfl⟩ := (rows n d k).surjective m
    rw [h]
    simp [evaluation, point, rows, mul_assoc]

end
end OMA.S_mo_374154_c2

open OMA.S_mo_374154_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_374154_c2.main := by
  intro n d k hd hk
  refine ⟨rows n d k, morphism n d k, fun _ => ⟨rfl,rfl⟩,
    fun p => ⟨nz p,rfl⟩, fun p => chart p, formula, ?_⟩
  rintro ⟨x,y⟩ ⟨s,t⟩ h
  obtain ⟨c,_,hc⟩ := (formula x y (evaluation (point s t) : Degree n d k → ℂ)
    (nz _)).mp h
  have h₀ := hc ⟨⟨0,by omega⟩,⟨0,Nat.zero_lt_succ _⟩⟩
  have hx := hc ⟨⟨0,by omega⟩,⟨1,by change 1 < k + 0 * n + 1; omega⟩⟩
  have hy := hc ⟨⟨1,by omega⟩,⟨0,Nat.zero_lt_succ _⟩⟩
  simp [rows, evaluation, point] at h₀
  subst c
  simp [rows, evaluation, point] at hx hy
  exact Prod.ext hx.symm hy.symm
