import OMAStatements.S_mo_303976_c2

open Matrix OMA.S_mo_303976_c2

namespace TorusExample

abbrev M := Matrix (Fin 2) (Fin 2) ℚ
abbrev G := GL (Fin 2) ℚ

def T (k a b : ℚ) : M := !![a, -k*b; b, a]

def E (k : ℚ) : Subalgebra ℚ M where
  carrier := {x | ∃ a b, x = T k a b}
  algebraMap_mem' r := by
    refine ⟨r, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.algebraMap_eq_diagonal]
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c,b+d,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T] <;> ring
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-k*b*d,b*c+a*d,?_⟩
    simp only [T, Matrix.mul_fin_two]
    congr 2 <;> ring

theorem fieldE (k : ℚ) (hk : 0 < k) : IsField (E k) := by
  refine ⟨⟨0,1,zero_ne_one⟩, ?_, ?_⟩
  · rintro ⟨_,a,b,rfl⟩ ⟨_,c,d,rfl⟩
    apply Subtype.ext
    change T k a b * T k c d = T k c d * T k a b
    simp only [T, Matrix.mul_fin_two]
    congr 2 <;> ring
  · rintro ⟨_,a,b,rfl⟩ h
    have hn : a^2+k*b^2 ≠ 0 := by
      intro he
      have hb : b = 0 := by
        by_contra hb
        nlinarith [mul_pos hk (sq_pos_of_ne_zero hb)]
      have ha : a = 0 := by rw [hb] at he; nlinarith
      apply h
      apply Subtype.ext
      change T k a b = 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T,ha,hb]
    let c := a/(a^2+k*b^2)
    let d := -b/(a^2+k*b^2)
    refine ⟨⟨T k c d,c,d,rfl⟩,?_⟩
    apply Subtype.ext
    change T k a b * T k c d = 1
    simp only [T, Matrix.mul_fin_two, Matrix.one_fin_two, c, d]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;>
      first | ring1 | linear_combination mul_inv_cancel₀ hn

theorem inter : E 1 ⊓ E 4 = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨⟨a,b,rfl⟩,c,d,h⟩
  have h₁ := congrArg (fun x : M => x 0 1) h
  have h₂ := congrArg (fun x : M => x 1 0) h
  simp [T] at h₁ h₂
  have hb : b = 0 := by linarith
  refine Algebra.mem_bot.mpr ⟨a,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,hb,Matrix.algebraMap_eq_diagonal]

theorem shape (k : ℚ) (g : G) (hg : g ∈ aut (E k)) :
    ∃ a b, (g : M) = T k a b := by
  have h := (hg (T k 0 1) ⟨0,1,rfl⟩).eq
  have h₁ := congrArg (fun x : M => x 0 0) h
  have h₂ := congrArg (fun x : M => x 1 0) h
  simp [T, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
  refine ⟨g.val 0 0,g.val 1 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T] <;> linarith

-- A rational scalar times an integral matrix invertible modulo 3.
def Good (x : M) : Prop :=
  ∃ (s : ℚ) (a b c d : ℤ), x = !![s*a,s*b;s*c,s*d] ∧
    (a : ZMod 3)*d - (b : ZMod 3)*c ≠ 0

theorem good_mul {x y : M} (hx : Good x) (hy : Good y) : Good (x*y) := by
  obtain ⟨s,a,b,c,d,rfl,h⟩ := hx
  obtain ⟨t,e,f,g,i,rfl,j⟩ := hy
  refine ⟨s*t,a*e+b*g,a*f+b*i,c*e+d*g,c*f+d*i,?_,?_⟩
  · rw [Matrix.mul_fin_two]
    push_cast
    congr 2 <;> ring
  · push_cast
    convert mul_ne_zero h j using 1
    ring

theorem primitive (a b : ℚ) :
    ∃ (s : ℚ) (u v : ℤ), a = s*u ∧ b = s*v ∧
      ((u : ZMod 3) ≠ 0 ∨ (v : ZMod 3) ≠ 0) := by
  by_cases hb : b = 0
  · exact ⟨a,1,0,by simp,by simp [hb],Or.inl (by simp)⟩
  let q := a/b
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨b/q.den,q.num,q.den,?_,by push_cast; field_simp,?_⟩
  · have he : (q.num : ℚ) / q.den = a/b := q.num_div_den
    have hh := (div_eq_div_iff hd hb).mp he
    field_simp
    nlinarith
  · by_contra! h
    have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1
    have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2
    have hu : 3 ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr h₁
    have hv : 3 ∣ q.den := by exact_mod_cast h₂
    have hh := Nat.dvd_gcd hu hv
    rw [q.reduced.gcd_eq_one] at hh
    norm_num at hh

theorem good_aut (k : ℤ) (hk : (k : ZMod 3) = 1) (g : G)
    (hg : g ∈ aut (E k)) : Good g.val := by
  obtain ⟨a,b,h⟩ := shape k g hg
  obtain ⟨s,u,v,rfl,rfl,hv⟩ := primitive a b
  refine ⟨s,u,-k*v,v,u,?_,?_⟩
  · rw [h]
    simp only [T]
    push_cast
    congr 2 <;> ring
  · push_cast
    rw [hk]
    exact (by decide : ∀ x y : ZMod 3, x ≠ 0 ∨ y ≠ 0 →
      x*x - -1*y*y ≠ 0) _ _ hv

theorem good_join (g : G) (hg : g ∈ aut (E 1) ⊔ aut (E 4)) : Good g.val := by
  rw [Subgroup.sup_eq_closure] at hg
  suffices Good g.val ∧ Good (g⁻¹).val from this.1
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · have h := good_aut 1 (by decide)
      norm_num at h
      exact ⟨h x hx, h _ ((aut (E 1)).inv_mem hx)⟩
    · have h := good_aut 4 (by decide)
      norm_num at h
      exact ⟨h x hx, h _ ((aut (E 4)).inv_mem hx)⟩
  | one =>
    rw [inv_one]
    have h : Good (1 : M) := by
      refine ⟨1,1,0,0,1,?_,?_⟩ <;> norm_num
      exact Matrix.one_fin_two
    exact ⟨h,h⟩
  | mul x y _ _ hx hy =>
    rw [_root_.mul_inv_rev]
    exact ⟨good_mul hx.1 hy.1, good_mul hy.2 hx.2⟩
  | inv x _ hx =>
    rw [inv_inv]
    exact hx.symm

def W : M := !![1,1/3;0,1]

theorem bad : ¬ Good W := by
  rintro ⟨s,a,b,c,d,h,hd⟩
  have h₀ := congrArg (fun x : M => x 0 0) h
  have h₁ := congrArg (fun x : M => x 0 1) h
  have h₂ := congrArg (fun x : M => x 1 0) h
  simp only [W, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁ h₂
  have hs : s ≠ 0 := by intro he; simp [he] at h₀
  have ha : (a : ℚ) = 3*b := mul_left_cancel₀ hs (by linarith)
  have hA : a = 3*b := by exact_mod_cast ha
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp h₂.symm).resolve_left hs
  apply hd
  rw [hA,hc]
  push_cast
  rw [show (3 : ZMod 3) = 0 by decide]
  ring

end TorusExample

open TorusExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976_c2.main) := by
  intro h
  have hw : W.det = 1 := by norm_num [W,Matrix.det_fin_two]
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero W (by rw [hw]; norm_num)
  exact bad (good_join g (h ℚ 2 (E 1) (E 4) (fieldE 1 (by decide))
    (fieldE 4 (by decide)) inter g hw))
