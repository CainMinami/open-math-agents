import OMAStatements.S_mo_370851_c2

open OMA.S_mo_370851_c2

private lemma transposeGram (a b d e : ℝ)
    (h : a^2+d^2=b^2+e^2) (j : a*b+d*e=0) :
    a^2+b^2=d^2+e^2 ∧ a*d+b*e=0 := by
  have eq : (a^2+b^2-(d^2+e^2))^2 + 4*(a*d+b*e)^2 = 0 := by
    linear_combination (a^2+d^2-(b^2+e^2))*h + 4*(a*b+d*e)*j
  constructor
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith only [eq, sq_nonneg (a*d+b*e), sq_nonneg (a^2+b^2-(d^2+e^2))]
  · apply sq_eq_zero_iff.mp
    nlinarith only [eq, sq_nonneg (a*d+b*e), sq_nonneg (a^2+b^2-(d^2+e^2))]

private lemma gram (a b d e : ℝ)
    (hc : ((a : ℂ)*Complex.I+b)^2+((d : ℂ)*Complex.I+e)^2=0) :
    a^2+d^2=b^2+e^2 ∧ a*b+d*e=0 := by
  have hr := congrArg Complex.re hc
  have hi := congrArg Complex.im hc
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

private lemma zeroPair {x y : ℝ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  constructor <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg x, sq_nonneg y]

private lemma forward (a b c d e f g h k : ℝ)
    (hs : Stabilizes a b c d e f g h k) :
    ∃! F, Similarity F ∧ DualAction a b c d e f g h k F := by
  obtain ⟨det, hc⟩ := hs
  have hz := (hc 0 0 1).mp (by norm_num)
  simp only [mul_zero, zero_add, mul_one] at hz
  obtain ⟨rfl, rfl⟩ := zeroPair (x := c) (y := f) (by exact_mod_cast hz)
  have nd : (a*e-b*d)*k ≠ 0 := by
    convert det using 2
    ring
  obtain ⟨hd, hk⟩ := mul_ne_zero_iff.mp nd
  have hi := (hc Complex.I 1 0).mp (by simp)
  simp only [mul_zero, add_zero, mul_one] at hi
  obtain ⟨hu, hv⟩ := gram a b d e hi
  obtain ⟨hn, ho⟩ := transposeGram a b d e hu hv
  have hp : 0 < a^2+b^2 := by
    by_contra! le
    obtain ⟨ha,hb⟩ := zeroPair (x := a) (y := b) (by nlinarith [sq_nonneg a, sq_nonneg b])
    simp [ha,hb] at hd
  let F : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((a*p.1+d*p.2+g)/k, (b*p.1+e*p.2+h)/k)
  let G : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((e*(k*p.1-g)-d*(k*p.2-h))/(a*e-b*d), (a*(k*p.2-h)-b*(k*p.1-g))/(a*e-b*d))
  have li : Function.LeftInverse G F := by
    intro p
    apply Prod.ext <;> dsimp [F,G] <;> rw [div_eq_iff hd] <;> field_simp <;> ring
  have ri : Function.RightInverse G F := by
    intro p
    apply Prod.ext <;> dsimp [F,G] <;>
      rw [div_eq_iff hk, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
        ← eq_sub_iff_add_eq, div_eq_iff hd] <;> ring
  have inc : DualAction a b 0 d e 0 g h k F := by
    intro x y z p
    have he : ∀ t : ℝ, k*t=0 ↔ t=0 := fun t => by simp [hk]
    rw [← he (x*(F p).1+y*(F p).2+z)]
    dsimp [F]
    field_simp
    <;> ring_nf
  refine ⟨F, ⟨⟨⟨li.injective, ri.surjective⟩, (a^2+b^2)/k^2, by positivity, ?_⟩, inc⟩, ?_⟩
  · intro p q
    dsimp [F]
    field_simp
    linear_combination -(p.2-q.2)^2*hn + 2*(p.1-q.1)*(p.2-q.2)*ho
  · rintro T ⟨_, ht⟩
    funext p
    have hx := (ht 1 0 (-(F p).1) p).mp ((inc _ _ _ _).mpr (by ring))
    have hy := (ht 0 1 (-(F p).2) p).mp ((inc _ _ _ _).mpr (by ring))
    apply Prod.ext <;> linarith

private lemma recover (a b d e r u v x y : ℝ)
    (ha : a^2+b^2=r) (hb : d^2+e^2=r) (ho : a*d+b*e=0)
    (h0 : u^2+v^2=r*(x^2+y^2))
    (h1 : (u-a)^2+(v-b)^2=r*((x-1)^2+y^2))
    (h2 : (u-d)^2+(v-e)^2=r*(x^2+(y-1)^2)) :
    u=a*x+d*y ∧ v=b*x+e*y := by
  have hz : (u-(a*x+d*y))^2+(v-(b*x+e*y))^2=0 := by
    linear_combination (1-x-y)*h0 + x*h1 + y*h2 + (x^2-x)*ha + (y^2-y)*hb + 2*x*y*ho
  exact ⟨sub_eq_zero.mp (zeroPair hz).1, sub_eq_zero.mp (zeroPair hz).2⟩

private lemma liftGram (a b d e g h r : ℝ) (hr : 0 < r)
    (ha : a^2+b^2=r) (hb : d^2+e^2=r) (ho : a*d+b*e=0) :
    Stabilizes a b 0 d e 0 g h 1 := by
  have L : (a*e-b*d)^2 = r^2 := by
    linear_combination (d^2+e^2)*ha + r*hb - (a*d+b*e)*ho
  obtain ⟨hu,hv⟩ := transposeGram a d b e (ha.trans hb.symm) ho
  constructor
  · simp only [mul_one, zero_mul, sub_zero, add_zero]
    intro hz
    rw [hz, zero_pow (by decide)] at L
    exact (pow_ne_zero 2 hr.ne') L.symm
  · intro x y z
    have hn : (a:ℂ)^2+d^2=b^2+e^2 := by exact_mod_cast hu
    have hp : (a:ℂ)*b+d*e=0 := by exact_mod_cast hv
    have hpos : 0 < a^2+d^2 := by linarith
    have nz : (a:ℂ)^2+d^2 ≠ 0 := by exact_mod_cast hpos.ne'
    have iden : ((a:ℂ)*x+b*y)^2+(d*x+e*y)^2=((a:ℂ)^2+d^2)*(x^2+y^2) := by
      linear_combination -y^2*hn + 2*x*y*hp
    simp only [Complex.ofReal_zero, zero_mul, add_zero, iden, mul_eq_zero, nz, false_or]

theorem OMA.solution : type_of% @OMA.S_mo_370851_c2.main := by
  refine ⟨forward, ?_⟩
  rintro F ⟨_, r, hr, dist⟩
  let g := (F (0,0)).1
  let h := (F (0,0)).2
  let a := (F (1,0)).1-g
  let b := (F (1,0)).2-h
  let d := (F (0,1)).1-g
  let e := (F (0,1)).2-h
  have ha : a^2+b^2=r := by
    simpa [a,b,g,h] using dist (1,0) (0,0)
  have hb : d^2+e^2=r := by
    simpa [d,e,g,h] using dist (0,1) (0,0)
  have ho : a*d+b*e=0 := by
    have ht := dist (1,0) (0,1)
    dsimp [a,b,d,e,g,h] at ha hb ⊢
    dsimp at ht
    linear_combination ha/2 + hb/2 - ht/2
  refine ⟨a,b,0,d,e,0,g,h,1,liftGram a b d e g h r hr ha hb ho, ?_⟩
  intro x y z p
  have recov := recover a b d e r ((F p).1-g) ((F p).2-h) p.1 p.2 ha hb ho
    (by simpa [g,h] using dist p (0,0))
    (by simpa [a,b,g,h] using dist p (1,0))
    (by simpa [d,e,g,h] using dist p (0,1))
  rw [sub_eq_iff_eq_add.mp recov.1, sub_eq_iff_eq_add.mp recov.2]
  ring_nf
