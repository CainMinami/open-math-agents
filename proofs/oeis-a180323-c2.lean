import OMAStatements.S_oeis_a180323_c2

namespace Cubic

private theorem flt {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a^3 + b^3 + c^3 = 0) : False :=
  (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b (-c) ha hb
    (neg_ne_zero.mpr hc) (by linarith)

private theorem two (a : ℚ) : a^3 ≠ 2 := by
  intro h
  exact flt (a := 1) (b := 1) (c := -a) one_ne_zero one_ne_zero
    (by
      intro e
      have : a = 0 := by linarith
      simp [this] at h) (by linarith)

private def Goal (l : ℚ) := ∃ t w : ℚ, 0 < t ∧ 1 - 4*t^3 = l*w^2

private theorem descend (l : ℚ) (n : ℕ) (t w : ℚ) (ht : t ≠ 0)
    (h : 1 - 4*t^3 = l*w^2) (hn : -2*t < n) : Goal l := by
  induction n generalizing t w with
  | zero => exact ⟨t,w,by norm_num at hn; linarith,h⟩
  | succ n ih =>
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · have u : t^3 < 0 := by simpa using (show Odd 3 by decide).strictMono_pow ht'
      have d : 4*t^3-1 < 0 := by linarith
      let s := t*(t^3+2)/(4*t^3-1)
      let v := w*(2*(t^3)^2-10*t^3-1)/(4*t^3-1)^2
      have e : 1-4*s^3 = l*v^2 := by
        dsimp [s,v]
        field_simp [d.ne]
        linear_combination (2*(t^3)^2-10*t^3-1)^2 * h
      rcases lt_or_gt_of_ne (show t^3+2 ≠ 0 by intro he; apply two (-t); linarith) with a | a
      · have b : t < -1 := (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp (by linarith)
        have c : s < 0 := div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ht' a) d
        have f : t/4 < s := by
          apply (lt_div_iff_of_neg d).mpr
          linarith
        push_cast at hn
        exact ih s v c.ne e (by linarith)
      · exact ⟨s,v,div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht' a) d,e⟩
    · exact ⟨t,w,ht',h⟩

theorem finish (l : ℕ) (g : Goal l) :
    ∃ k m : ℤ, 0 < k ∧ 0 < m ∧ 0 < k ^ 4 - 4 * k * m ^ 3 ∧
      IsSquare ((l : ℤ) * (k ^ 4 - 4 * k * m ^ 3)) := by
  obtain ⟨t,w,ht,h⟩ := g
  have hp : 0 < 1-4*t^3 := by
    have h0 : 1-4*t^3 ≠ 0 := by intro e; apply two (2*t); linarith
    exact lt_of_le_of_ne (by rw [h]; positivity) (Ne.symm h0)
  have hd : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have he : (t.den : ℚ)^4 - 4*t.den*(t.num : ℚ)^3 = (t.den : ℚ)^4*(1-4*t^3) := by
    have hn : (t.num : ℚ) = t*t.den := (div_eq_iff hd.ne').mp t.num_div_den
    rw [hn]; ring
  refine ⟨t.den,t.num,by exact_mod_cast t.den_pos,Rat.num_pos.mpr ht,?_,?_⟩
  · have : 0 < (t.den : ℚ)^4 - 4*t.den*(t.num : ℚ)^3 := by rw [he]; exact mul_pos (by positivity) hp
    exact_mod_cast this
  · apply Rat.isSquare_intCast_iff.mp
    refine ⟨(l : ℚ)*t.den^2*w,?_⟩
    push_cast
    rw [he,h]; ring

private theorem param (l r v : ℚ) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (h : 4*r^3-1 = 3*l*v^2) : Goal l := by
  let t := (1-r^3)/(3*r^2)
  have ht : t ≠ 0 := by
    refine div_ne_zero ?_ (by positivity)
    intro e
    apply hr1
    apply (show Odd 3 by decide).strictMono_pow.injective
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (-2*t)
  refine descend l n t (v*(r^3+2)/(3*r^3)) ht ?_ hn
  dsimp [t]
  field_simp
  linear_combination (r^3+2)^2 * h

private theorem splitQ {s : ℝ} (hs : Irrational s) (a b : ℚ)
    (h : (a : ℝ) + b*s = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  · exfalso
    apply hs.ne_rat (-a/b)
    push_cast
    apply (eq_div_iff (show (b : ℝ) ≠ 0 by exact_mod_cast hb)).mpr
    linarith

private def E (s : ℝ) (a b : ℚ) : ℝ := a + b*s

private theorem quotient {s : ℝ} {l : ℚ} (hs : Irrational s) (hl : s^2 = l)
    (a b c d : ℚ) (hc : E s c d ≠ 0) :
    ∃ u v : ℚ, E s a b / E s c d = E s u v := by
  have hm : E s c (-d) ≠ 0 := by
    intro h
    obtain ⟨h1,h2⟩ := splitQ hs c (-d) h
    simp at h2
    simp [E,h1,h2] at hc
  have hD : ((c^2-l*d^2 : ℚ) : ℝ) = E s c d * E s c (-d) := by
    unfold E; push_cast; rw [← hl]; ring
  refine ⟨(a*c-l*b*d)/(c^2-l*d^2),(b*c-a*d)/(c^2-l*d^2),?_⟩
  rw [← mul_div_mul_right (E s a b) (E s c d) hm]
  unfold E at *
  rw [Rat.cast_div,Rat.cast_div,hD,div_mul_eq_mul_div,← add_div]
  apply congrArg (fun x : ℝ => x / (((c : ℝ) + d*s) * (c + ((-d : ℚ) : ℝ)*s)))
  push_cast
  rw [← hl]
  ring

private theorem fromRatio {s : ℝ} {l : ℚ} (hs : Irrational s) (hl : s^2 = l)
    {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x^3+y^3+z^3 = 0) (r : ℚ) (he : (r : ℝ)*(x+y) = -z)
    (hd : ∃ u v : ℚ, (x-y)/(x+y) = E s u v) : Goal l := by
  have hp : x+y ≠ 0 := by intro e; rw [e,mul_zero] at he; apply hz; linarith
  have hr : r ≠ 0 := by intro e; simp [e,hz] at he
  have hr1 : r ≠ 1 := by
    intro e
    simp [e] at he
    apply mul_ne_zero (mul_ne_zero hx hy) hp
    rw [show z = -(x+y) by linarith] at h
    linarith
  obtain ⟨u,v,hd⟩ := hd
  have hd' := (div_eq_iff hp).mp hd
  have eq : 4*(r : ℝ)^3-1 = 3*(E s u v)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hp)
    rw [show z = -(r : ℝ)*(x+y) by linarith] at h
    linear_combination -4*h + 3*(x+y)*(x-y+E s u v*(x+y))*hd'
  obtain ⟨e,f⟩ := splitQ hs (4*r^3-1-3*(u^2+l*v^2)) (-6*u*v) (by
    push_cast; rw [← hl]; unfold E at eq; linear_combination eq)
  rcases mul_eq_zero.mp f with hu | hv
  · have : u = 0 := by linarith
    rw [this] at e
    exact param l r v hr hr1 (by linarith)
  · simp [E,hv] at hd'
    have h1 : 1+u ≠ 0 := by
      intro a
      have b : (u : ℝ) = -1 := by exact_mod_cast (show u = -1 by linarith)
      rw [b] at hd'; apply hx; linarith
    have h2 : 1-u ≠ 0 := by
      intro a
      have b : (u : ℝ) = 1 := by exact_mod_cast (show u = 1 by linarith)
      rw [b] at hd'; apply hy; linarith
    rw [hv] at e
    exact (flt h1 h2 (show -2*r ≠ 0 by simp [hr]) (by linarith)).elim

private theorem direction {s : ℝ} {l : ℚ} (hs : Irrational s) (hl : s^2 = l)
    (a b c d e f : ℚ)
    (h : E s a b ^ 3 + E s c d ^ 3 + E s e f ^ 3 = 0) :
    ∃ U V : ℚ, (U ≠ 0 ∨ V ≠ 0) ∧
      (U*a+V*b)^3+(U*c+V*d)^3+(U*e+V*f)^3 = 0 := by
  let A := b^3+d^3+f^3
  let B := 3*(a*b^2+c*d^2+e*f^2)
  obtain ⟨h0,h1⟩ := splitQ hs (a^3+c^3+e^3+l*B) (3*(a^2*b+c^2*d+e^2*f)+l*A) (by
    dsimp [A,B]; push_cast; rw [← hl]; unfold E at h; linear_combination h)
  by_cases ha : A = 0
  · exact ⟨0,1,Or.inr one_ne_zero,by simpa using ha⟩
  refine ⟨A,-B,Or.inl ha,?_⟩
  have aux (U V : ℚ) :
      (U*a+V*b)^3+(U*c+V*d)^3+(U*e+V*f)^3 =
        (V^2-l*U^2)*(A*V+B*U) := by
    dsimp [A,B] at *
    linear_combination U^3*h0 + U^2*V*h1
  rw [aux]; ring

private theorem ratio {s : ℝ} {l : ℚ} (hs : Irrational s) (hl : s^2 = l)
    (a b c d e f U V : ℚ) (hn : U ≠ 0 ∨ V ≠ 0)
    (hx : E s a b ≠ 0) (hy : E s c d ≠ 0) (hz : E s e f ≠ 0)
    (h : E s a b ^ 3 + E s c d ^ 3 + E s e f ^ 3 = 0)
    (hz' : U*e+V*f = 0) (hp : (U*a+V*b)^3+(U*c+V*d)^3 = 0) : Goal l := by
  have eq : U*a+V*b = -(U*c+V*d) := by
    apply (show Odd 3 by decide).strictMono_pow.injective
    linarith
  have det : (a+c)*f = (b+d)*e := by
    rcases hn with hu | hv
    · apply mul_left_cancel₀ hu
      linear_combination f*eq - (b+d)*hz'
    · apply mul_left_cancel₀ hv
      linear_combination (a+c)*hz' - e*eq
  have hnz : E s a b + E s c d ≠ 0 := by
    intro hh
    rw [show E s a b = -E s c d by linarith] at h
    exact pow_ne_zero 3 hz (by linarith)
  obtain ⟨r,h1,h2⟩ : ∃ r : ℚ, r*(a+c) = -e ∧ r*(b+d) = -f := by
    by_cases ha : a+c = 0
    · have hb : b+d ≠ 0 := by
        intro hb
        apply hnz
        have aa : (a : ℝ)+c = 0 := by exact_mod_cast ha
        have bb : (b : ℝ)+d = 0 := by exact_mod_cast hb
        unfold E; linear_combination aa + s*bb
      refine ⟨-f/(b+d),?_,by field_simp⟩
      field_simp
      linarith
    · refine ⟨-e/(a+c),by field_simp,?_⟩
      field_simp
      linarith
  refine fromRatio hs hl hx hy hz h r ?_ ?_
  · have ha : (r : ℝ)*(a+c) = -e := by exact_mod_cast h1
    have hb : (r : ℝ)*(b+d) = -f := by exact_mod_cast h2
    unfold E; linear_combination ha + s*hb
  · have ha : E s a b + E s c d = E s (a+c) (b+d) := by unfold E; push_cast; ring
    have hb : E s a b - E s c d = E s (a-c) (b-d) := by unfold E; push_cast; ring
    rw [ha,hb]
    exact quotient hs hl _ _ _ _ (ha ▸ hnz)

theorem solve {s : ℝ} {l : ℚ} (hl : s^2 = l)
    (a b c d e f : ℚ)
    (hx : E s a b ≠ 0) (hy : E s c d ≠ 0) (hz : E s e f ≠ 0)
    (h : E s a b ^ 3 + E s c d ^ 3 + E s e f ^ 3 = 0) : Goal l := by
  by_cases hs : Irrational s
  · obtain ⟨U,V,hn,hp⟩ := direction hs hl a b c d e f h
    by_cases h1 : U*a+V*b = 0
    · rw [h1] at hp
      exact ratio hs hl c d e f a b U V hn hy hz hx (by linarith) h1 (by linarith)
    by_cases h2 : U*c+V*d = 0
    · rw [h2] at hp
      exact ratio hs hl a b e f c d U V hn hx hz hy (by linarith) h2 (by linarith)
    have h3 : U*e+V*f = 0 := by by_contra hh; exact flt h1 h2 hh hp
    rw [h3] at hp
    exact ratio hs hl a b c d e f U V hn hx hy hz h h3 (by linarith)
  · obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational hs
    unfold E at hx hy hz h
    exfalso
    apply flt (a := a+b*q) (b := c+d*q) (c := e+f*q)
    · exact_mod_cast hx
    · exact_mod_cast hy
    · exact_mod_cast hz
    · exact_mod_cast h

end Cubic

theorem OMA.solution : type_of% @OMA.S_oeis_a180323_c2.main := by
  rintro l _ _ x y z ⟨a,b,rfl⟩ ⟨c,d,rfl⟩ ⟨e,f,rfl⟩ hx hy hz h
  apply Cubic.finish
  apply Cubic.solve (l := (l : ℚ)) (s := Real.sqrt l) (by push_cast; exact Real.sq_sqrt (by positivity)) a b c d e f
  · simpa [Cubic.E] using hx
  · simpa [Cubic.E] using hy
  · simpa [Cubic.E] using hz
  · simpa [Cubic.E] using h
