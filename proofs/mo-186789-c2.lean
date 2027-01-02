import OMAStatements.S_mo_186789_c2

open MvPolynomial

private abbrev Form := ℚ × (ℚ × ℚ) × (ℚ × ℚ × ℚ)
private def lin (v : ℚ × ℚ) (y z : ℚ) := v.1*y + v.2*z
private def bin (v : ℚ × ℚ × ℚ) (y z : ℚ) := v.1*y^2 + v.2.1*y*z + v.2.2*z^2
private def form (v : Form) (x y z : ℚ) :=
  v.1*x^2 + x*lin v.2.1 y z + bin v.2.2 y z

private theorem form_add (p q : Form) (x y z : ℚ) :
    form (p+q) x y z = form p x y z+form q x y z := by
  simp [form,lin,bin]; ring

private theorem form_smul (a : ℚ) (p : Form) (x y z : ℚ) : form (a•p) x y z = a*form p x y z := by
  simp [form,lin,bin]; ring

private theorem quartic (a b c d e : ℚ)
    (h : ∀ t : ℚ, a*t^4+b*t^3+c*t^2+d*t+e=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (h 2+h (-2)-4*h 1-4*h (-1)+6*h 0)/24
  · linear_combination (h 2-h (-2)-2*h 1+2*h (-1))/12
  · linear_combination (-h 2-h (-2)+16*h 1+16*h (-1)-30*h 0)/24
  · linear_combination (-h 2+h (-2)+8*h 1-8*h (-1))/12
  · linear_combination h 0

private theorem expand_form (p : MvPolynomial (Fin 3) ℚ) (hp : p.IsHomogeneous 2) :
    ∃ v : Form, ∀ x y z, eval ![x,y,z] p = form v x y z := by
  let f (x y z : ℚ) := eval ![x,y,z] p
  refine ⟨(f 1 0 0, (f 1 1 0-f 1 0 0-f 0 1 0, f 1 0 1-f 1 0 0-f 0 0 1),
    f 0 1 0, f 0 1 1-f 0 1 0-f 0 0 1, f 0 0 1), fun x y z => ?_⟩
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, sq,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span] at hp
  simp only [f,form,lin,bin]
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := hq
    fin_cases i <;> fin_cases j <;> simp <;> ring
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]; ring
  | smul c a _ ha => simp only [smul_eval, ha]; ring

private theorem nosquare (r : ℚ) (h : r^2=2) : False :=
  Nat.prime_two.prime.not_isSquare (Rat.isSquare_ofNat_iff.1 ⟨r, by rw [← sq, h]⟩)

private theorem binary_factor (a b c d e f : ℚ)
    (h : ∀ y z : ℚ, y^4+z^4=(a*y^2+b*y*z+c*z^2)*(d*y^2+e*y*z+f*z^2)) :
    False := by
  obtain ⟨had, hae, haf, hbf, hcf⟩ := quartic (1-a*d) (-a*e-b*d) (-a*f-b*e-c*d) (-b*f-c*e)
    (1-c*f) (fun t => by linear_combination h t 1)
  have ha : a ≠ 0 := by rintro rfl; simp at had
  have hc : c ≠ 0 := by rintro rfl; simp at hcf
  have h₁ : b*(a^2-c^2)=0 := by
    linear_combination -a^2*c*hbf+a^2*b*hcf+a^2*c^2*d*hae-(a^2*c^2*e+b*c^2*(a*d+1))*had
  have h₂ : a*(a^2+c^2)=b^2*c := by
    linear_combination -a^2*c*haf+a^3*hcf+a*b*c*hae+(a*c^2-b^2*c)*had
  rcases mul_eq_zero.mp h₁ with rfl | hh
  · exact mul_ne_zero ha (by positivity) (h₂.trans (by ring))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hh) with hh | hh <;> rw [hh] at h₂
  · exact nosquare (b/c) (by field_simp; exact mul_left_cancel₀ hc (by linear_combination -h₂))
  · exact mul_ne_zero hc (by positivity : b^2+2*c^2 ≠ 0) (by linear_combination -h₂)

private theorem binary_square (k t a b c : ℚ) (hk : k ≠ 0)
    (h : ∀ y z : ℚ, y^4+z^4=k^2/4*(y+t*z)^4-k*(a*y^2+b*y*z+c*z^2)^2) : False := by
  have hh := quartic (1-k^2/4+k*a^2) (-4*t+k*2*a*(b-2*a*t))
    (6*t^2+k*((b-2*a*t)^2+2*a*(a*t^2-b*t+c)))
    (-4*t^3+2*k*(b-2*a*t)*(a*t^2-b*t+c))
    (t^4+1+k*(a*t^2-b*t+c)^2)
    (fun v => by linear_combination h (v-t) 1)
  generalize b-2*a*t = B, a*t^2-b*t+c = C at hh
  obtain ⟨h₄,h₃,h₂,h₁,h₀⟩ := hh
  by_cases ht : t=0
  · subst t
    have hC : C ≠ 0 := by rintro rfl; simp at h₀
    obtain rfl : B = 0 := by simpa [hk,hC] using h₁
    obtain rfl : a = 0 := by simpa [hk,hC] using h₂
    have hh : (2*C^2-1)*(2*C^2+1)=0 := by linear_combination 4*C^4*h₄+(k*C^2-1)*h₀
    exact nosquare (2*C) (by linear_combination 2*(mul_eq_zero.mp hh).resolve_right (by positivity))
  · have hh : t^3*(k^2*(k^2+4))=0 := by
      linear_combination 8*k*a^2*t*h₂+(4*k^2*a^3*C-4*t*(k*a*B+2*t))*h₃-4*k^2*a^4*h₁
        -16*t^3*(2+k^2/4+k*a^2)*h₄
    exact mul_ne_zero (pow_ne_zero 3 ht) (by positivity) hh

private theorem normalize_forms (r p q : Form)
    (h : ∀ x y z, x^4+y^4+z^4=(form r x y z)^2+form p x y z*form q x y z) :
    ∃ r' p' q' : Form, r'.1=1 ∧ p'.1=0 ∧ q'.1=0 ∧
      ∀ x y z, x^4+y^4+z^4=(form r' x y z)^2+form p' x y z*form q' x y z := by
  wlog hr : r.1 ≠ -1 generalizing r
  · exact this ((-1:ℚ)•r) (fun x y z => by rw [h x y z,form_smul]; ring)
      (by norm_num [not_not.1 hr])
  have hnorm : r.1^2+p.1*q.1=1 := by simpa [form,lin,bin] using (h 1 0 0).symm
  have hd : 1+r.1 ≠ 0 := fun hd => hr (by linarith)
  obtain ⟨s,hs⟩ : ∃ s, s = r.1•r+((q.1/2)•p+(p.1/2)•q) := ⟨_,rfl⟩
  have hs₁ : s.1=1 := by simp [hs]; linear_combination hnorm
  refine ⟨s, p+(-p.1/(1+r.1))•(s+r), q+(-q.1/(1+r.1))•(s+r), hs₁, ?_, ?_, fun x y z => ?_⟩
  · simp [hs₁]; field_simp; ring
  · simp [hs₁]; field_simp; ring
  rw [h x y z]
  simp only [hs,form_add,form_smul]
  generalize form r x y z = R, form p x y z = P, form q x y z = Q
  field_simp
  linear_combination -4*(((1+r.1)*R+(q.1*P+p.1*Q)/2)^2)*hnorm

private theorem reduce_binary (l m : ℚ × ℚ) (a b : ℚ × ℚ × ℚ)
    (hx : ∀ y z, lin l y z*bin b y z+lin m y z*bin a y z=0)
    (hf : ∀ y z, y^4+z^4=(lin l y z*lin m y z)^2/4+bin a y z*bin b y z) : False := by
  wlog hl : l.1 ≠ 0 generalizing l m a b
  · rw [not_not] at hl
    by_cases hz : l.2=0
    · apply binary_factor a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
      intro y z
      simpa [lin,bin,hl,hz] using hf y z
    · refine this (l.2,l.1) (m.2,m.1) (a.2.2,a.2.1,a.1) (b.2.2,b.2.1,b.1) ?_ ?_ hz <;>
        intro y z <;> unfold lin bin at * <;> dsimp
      · linear_combination hx z y
      · linear_combination hf z y
  obtain ⟨t,ht⟩ : ∃ t, l.1*t=l.2 := ⟨_,mul_div_cancel₀ _ hl⟩
  have hL (y z : ℚ) : lin l y z=l.1*(y+t*z) := by
    unfold lin
    linear_combination -z*ht
  have hA : bin a (-t) 1 ≠ 0 := by
    intro hA
    have hh := hf (-t) 1
    rw [hL,hA] at hh
    nlinarith [sq_nonneg (t^2)]
  have hm : lin m (-t) 1=0 := by simpa [hL,hA] using hx (-t) 1
  have hM (y z : ℚ) : lin m y z=m.1*(y+t*z) := by
    unfold lin at hm ⊢
    linear_combination z*hm
  have hB (y z : ℚ) : l.1*bin b y z+m.1*bin a y z=0 := by
    have hb (z : ℚ) : l.1*bin b (1-t*z) z+m.1*bin a (1-t*z) z=0 := by
      simpa [hL,hM] using hx (1-t*z) z
    simp only [bin] at hb ⊢
    linear_combination ((y+t*z)^2-z^2)*hb 0+(z^2+(y+t*z)*z)/2*hb 1+(z^2-(y+t*z)*z)/2*hb (-1)
  have hm₁ : m.1 ≠ 0 := by
    intro hm₁
    have hb : bin b 1 0=0 := by simpa [hm₁,hl] using hB 1 0
    simpa [hM,hm₁,hb] using hf 1 0
  apply binary_square (m.1*l.1) t (a.1/l.1) (a.2.1/l.1) (a.2.2/l.1) (mul_ne_zero hm₁ hl)
  intro y z
  have hbb : bin b y z = -(m.1*bin a y z)/l.1 := by
    rw [eq_div_iff hl]
    linear_combination hB y z
  rw [hf y z,hL,hM,hbb,bin]
  field_simp
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186789_c2.main) := by
  rintro ⟨Q,R,S,hQ,hR,hS,h⟩
  obtain ⟨q,hq⟩ := expand_form Q hQ
  obtain ⟨r,hr⟩ := expand_form R hR
  obtain ⟨s,hs⟩ := expand_form S hS
  obtain ⟨r',p',s',hr',hp',hs',hh⟩ := normalize_forms r ((-1:ℚ)•q) s (fun x y z => by
    have hh := congrArg (eval ![x,y,z]) h
    simp [hq,hr,hs] at hh
    rw [form_smul]
    linear_combination hh)
  have axes (y z : ℚ) := quartic 0 (-2*lin r'.2.1 y z)
      (-((lin r'.2.1 y z)^2+2*bin r'.2.2 y z+lin p'.2.1 y z*lin s'.2.1 y z))
      (-(2*lin r'.2.1 y z*bin r'.2.2 y z+lin p'.2.1 y z*bin s'.2.2 y z+
        lin s'.2.1 y z*bin p'.2.2 y z))
      (y^4+z^4-(bin r'.2.2 y z)^2-bin p'.2.2 y z*bin s'.2.2 y z)
      (fun x => by
        have hxy := hh x y z
        unfold form at hxy
        rw [hr',hp',hs'] at hxy
        linear_combination hxy)
  apply reduce_binary p'.2.1 s'.2.1 p'.2.2 s'.2.2
  · intro y z
    obtain ⟨_,h₃,_,h₁,_⟩ := axes y z
    linear_combination bin r'.2.2 y z*h₃-h₁
  · intro y z
    obtain ⟨_,h₃,h₂,_,h₀⟩ := axes y z
    linear_combination h₀-(bin r'.2.2 y z-lin p'.2.1 y z*lin s'.2.1 y z/2)*(h₂/2-lin r'.2.1 y z*h₃/4)
