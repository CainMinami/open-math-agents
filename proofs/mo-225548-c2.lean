import OMAStatements.S_mo_225548_c2

section
open OMA.S_mo_225548_c2 MvPolynomial
open scoped ComplexConjugate

private lemma locus {R : Set (ℝ × ℝ)} {p : Poly} (h : ∀ q, Vanishes R q ↔ p ∣ q)
    {x y : ℂ} (e : val p x y = 0) : ComplexLocus R x y := fun q hq =>
  eq_zero_of_zero_dvd (e ▸ map_dvd (aeval _) ((h q).mp hq))

private lemma line (p : Poly) (x y : ℂ) {s : Set ℝ} (hs : s.Infinite)
    (h : ∀ t ∈ s, val p (t*x) (t*y) = 0) (w : ℂ) : val p (w*x) (w*y) = 0 := by
  let q : Polynomial ℂ := aeval (fun i => .X * .C (if i then y else x)) p
  have hq (z) : q.eval z = val p (z*x) (z*y) :=
    (comp_aeval_apply _ ((Polynomial.aeval z).restrictScalars ℝ) p).trans
      (by unfold val; congr; ext i; cases i <;> simp <;> apply mul_comm)
  have := q.eq_zero_of_infinite_isRoot ((hs.image Complex.ofReal_injective.injOn).mono <| by
    rintro _ ⟨t,ht,rfl⟩
    exact (hq _).trans (h t ht))
  simp [← hq, this]

theorem OMA.solution : type_of% @OMA.S_mo_225548_c2.main := by
  intro R h
  obtain ⟨⟨p, _, d, gen⟩, dense, inv⟩ := h
  constructor
  · constructor
    · rintro ⟨f, df, real⟩ x y hl det
      have e := hl f (fun a b => (df a b).mp)
      by_cases hx : x = 0
      · subst x
        exact ⟨by simp, real none y e⟩
      obtain ⟨k,hk⟩ := Complex.conj_eq_iff_real.mp <| Complex.conj_eq_iff_im.mpr <|
        show (y/x).im = 0 by rw [Complex.div_im, mul_comm, det, mul_comm, sub_self]
      obtain rfl := (div_eq_iff hx).mp hk
      have hi := real (some k) x e
      exact ⟨hi, by simp [hi]⟩
    · intro geom
      refine ⟨p,d,?_⟩
      rintro (_|k) z e
      · exact (geom 0 z (locus gen e) (by simp)).2
      · exact (geom z (k*z) (locus gen e) (by simp; ring)).1
  constructor
  · rintro ⟨f,df,symm⟩ x y t hr
    have cl : IsClosed R := by
      rw [show R = {a | val f a.1 a.2 = 0} from Set.ext fun _ => df _ _]
      refine isClosed_eq ?_ continuous_const
      simp only [val, aeval_def, eval₂_eq_eval_map]
      exact (continuous_eval _).comp (continuous_pi fun i => by cases i <;> simp <;> fun_prop)
    have ray (e : ℝ × ℝ) (h : {u : ℝ | u • e ∈ R}.Infinite) (t : ℝ) : t • e ∈ R :=
      (df _ _).mpr <| by simpa using line f e.1 e.2 h (fun u hu => by simpa using (df _ _).mp hu) t
    have fin : {a | a ∈ R ∧ t • a ∉ R}.Finite := by
      have ax (e : ℝ × ℝ) : {a | a ∈ R ∧ t • a ∉ R ∧ ∃ u : ℝ, u • e = a}.Finite := by_contra fun h => by
        obtain ⟨_,_,hn,u,rfl⟩ := Set.Infinite.nonempty h
        exact hn (smul_smul t u e ▸ ray e (fun fin => h ((fin.image _).subset <| by
          rintro _ ⟨ha,_,u,rfl⟩; exact ⟨u,ha,rfl⟩)) _)
      apply ((ax (1,0)).union (ax (0,1))).subset
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      by_cases h₁ : u = 0
      · exact Or.inr ⟨hu,hv,v,by simp [h₁]⟩
      by_cases h₂ : v = 0
      · exact Or.inl ⟨hu,hv,u,by simp [h₂]⟩
      obtain ⟨k,rfl⟩ : ∃ k, v = k*u := ⟨v/u, (div_mul_cancel₀ v h₁).symm⟩
      refine (hv <| ray _ (fun fin => ?_) t).elim
      obtain ⟨m,hm,max⟩ := Set.exists_max_image _ id fin ⟨1, by simpa⟩
      have hk : k ≠ 0 := left_ne_zero_of_mul h₂
      have m0 : 0 < m := one_pos.trans_le (max 1 (by simpa))
      apply (max (m*(1+k^2)) ?_).not_gt
      · exact lt_mul_of_one_lt_right m0 (by simpa [sq_pos_iff])
      let b := (m*(1+k^2)*u)⁻¹
      have hb : b ≠ 0 := by unfold b; positivity
      have : (b, k*b) ∈ R := by
        convert inv (m*u) (m*(k*u)) hm (by positivity) using 2 <;> simp [b] <;> field_simp
      apply (df _ _).mpr
      simpa [sectionAt, b, mul_left_comm] using symm (some k) (b:ℂ) (by simpa)
        (by simpa [sectionAt] using (df _ _).mp this)
    by_contra hn
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      ((cl.isOpen_compl.preimage (continuous_const_smul t)).mem_nhds (x := (x,y)) hn)
      ((fin.sdiff (t := {(x,y)})).isClosed.compl_mem_nhds fun e => e.2 rfl)
    obtain ⟨b,hb,ne,dist⟩ := dense _ hr ε hε
    obtain ⟨hu,hb'⟩ := sub (Metric.mem_ball'.mpr dist)
    exact hb' ⟨⟨hb,hu⟩,ne⟩
  · intro cone
    refine ⟨p,d,?_⟩
    have key (x y : ℂ) (e : val p x y = 0) (w : ℂ) : val p (w*x) (w*y) = 0 := by
      refine line p x y Set.infinite_univ (fun t _ => ?_) w
      have sc (x y : ℂ) : val (aeval (fun i => C t * X i) p) x y = val p (t*x) (t*y) := by
        simp [val, aeval_bind₁, mul_ite]
      rw [← sc]
      exact locus gen e _ fun u v h => by rw [sc]; exact_mod_cast (d _ _).mp (cone u v t h)
    rintro (_|k) z hz e <;> simpa [sectionAt, hz, mul_left_comm] using key _ _ e ((conj z)⁻¹ / z)
end
