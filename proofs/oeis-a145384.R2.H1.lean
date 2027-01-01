import OMAReductions.R_oeis_a145384_R2

open OMA.S_oeis_a145384 Finset
open scoped Classical

private theorem slope_pell {y k r s : ℕ} (hk : 0 < k) (hr : s < r)
    (h : (1+k*r)^3+y^3=(y+k*s)^3+1) :
    let A := 4*r^3-s^3
    (A*k+6*r^2)^2+12*r*(r^3-s^3) = 3*s*A*(2*y+k*s)^2 := by
  intro A
  have he : 4*r^3 = A+s^3 := by
    have := Nat.pow_le_pow_left hr.le 3
    dsimp [A]; omega
  have hc : r^3 = r^3-s^3+s^3 := by have := Nat.pow_le_pow_left hr.le 3; omega
  apply Nat.eq_of_mul_eq_mul_left hk
  zify at h he hc ⊢
  linear_combination 4*(A:ℤ)*h + (12*k*r-A*k^3)*he - 12*k*r*hc


private theorem pell_gap {C D u v x y : ℕ} (hc : 0 < C)
    (hv : 0 < v) (hvy : v < y) (hu : v ≤ u) (hx : y ≤ x)
    (h₁ : u^2+C=D*v^2) (h₂ : x^2+C=D*y^2) :
    v ≤ C*(y-v) := by
  have hh : (v*x)^2+C*v^2=(y*u)^2+C*y^2 := by
    linear_combination v^2*h₂ - y^2*h₁
  have lt : y*u < v*x := by
    have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hvy (by decide : 2 ≠ 0)) hc
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  have lb : v*(y+v) ≤ v*x + y*u := by
    rw [mul_add]
    exact add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul hvy.le hu)
  have sq : (v*x)^2 = (y*u)^2 + C*(y-v)*(y+v) := by
    have hy : y = y-v+v := by omega
    let w := y-v
    change (v*x)^2 = (y*u)^2 + C*w*(y+v)
    change y = w+v at hy
    rw [hy] at hh ⊢
    linear_combination hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y+v by omega)
  have hd : y*u*(v*x+y*u)+(v*x+y*u) ≤ v*x*(v*x+y*u) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  nlinarith only [sq,hd,lb]

private theorem compare_bucket {v y C : ℕ} (hv : 0 < v) 
    (hlog : Nat.log 2 v = Nat.log 2 y)
    (bucket : C*v/2^(Nat.log 2 v) = C*y/2^(Nat.log 2 y)) :
    C*(y-v) < v := by
  rw [← hlog] at bucket
  have up := Nat.lt_mul_div_succ (C*y) (show 0 < 2^(Nat.log 2 v) by positivity)
  rw [← bucket,Nat.mul_succ] at up
  have lo := Nat.mul_div_le (C*v) (2^(Nat.log 2 v))
  have := Nat.pow_log_le_self 2 hv.ne'
  rw [Nat.mul_sub]
  omega

private theorem normalized {r s k y z : ℕ} (hs : 0 < s) (hr : s < r) (hk : 0 < k)
    (hz : z = y+k*s) (h : (1+k*r)^3+y^3=z^3+1) :
    let A := 4*r^3-s^3
    let C := 12*r*(r^3-s^3)
    let U := A*k+6*r^2
    let V := y+z
    0 < A ∧ 0 < C ∧ 0 < V ∧ V ≤ U ∧ U^2+C=3*s*A*V^2 := by
  intro A C U V
  have rs := Nat.pow_lt_pow_left hr (by decide : 3 ≠ 0)
  have ha : 0 < A := by dsimp [A]; omega
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) (hs.trans hr)) (by omega)
  have hv : 0 < V := by dsimp [V]; rw [hz]; positivity
  have he : U^2+C=3*s*A*V^2 := by
    have eq : V = 2*y+k*s := by dsimp [V]; omega
    rw [eq]
    exact slope_pell hk hr (by rwa [← hz])
  refine ⟨ha,hc,hv,?_,he⟩
  have hC : C ≤ U^2 := by
    calc
      C ≤ 12*r*r^3 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ (6*r^2)^2 := by nlinarith [Nat.zero_le (r^4)]
      _ ≤ U^2 := Nat.pow_le_pow_left (by dsimp [U]; omega) _
  have hd : 2 ≤ 3*s*A := by
    have := Nat.le_mul_of_pos_right (3*s) ha
    omega
  have := Nat.mul_le_mul_right (V^2) hd
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  omega

private theorem same_position {r s k y z j w v : ℕ} (hs : 0 < s) (hr : s < r)
    (hk : 0 < k) (hz : z = y+k*s) (h : (1+k*r)^3+y^3=z^3+1)
    (hj : 0 < j) (hv : v = w+j*s) (h' : (1+j*r)^3+w^3=v^3+1)
    (he : Nat.log 2 (y+z) = Nat.log 2 (w+v))
    (hf : 12*r*(r^3-s^3)*(y+z)/2^(Nat.log 2 (y+z)) =
      12*r*(r^3-s^3)*(w+v)/2^(Nat.log 2 (w+v))) : z = v := by
  obtain ⟨ha,hc,h1,h2,h3⟩ := normalized hs hr hk hz h
  obtain ⟨_,_,h4,h5,h6⟩ := normalized hs hr hj hv h'
  rcases lt_trichotomy (y+z) (w+v) with l|e|l
  · exact ((compare_bucket h1 he hf).not_ge (pell_gap hc h1 l h2 h5 h3 h6)).elim
  · rw [e] at h3
    have u := Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel (h3.trans h6.symm))
    have kj := Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel u)
    subst j
    omega
  · exact ((compare_bucket h4 he.symm hf.symm).not_ge (pell_gap hc h4 l h5 h2 h6 h3)).elim

theorem OMA.solution : OMA.R_oeis_a145384_R2.H1 := by
  intro R N
  let S := (Icc 1 N).filter (fun z =>
    ∃ r s k y : ℕ, 0 < s ∧ s < r ∧ r ≤ R ∧ 0 < k ∧ z = y+k*s ∧
      (1+k*r)^3+y^3=z^3+1)
  let T := Icc 1 R ×ˢ (Icc 1 R ×ˢ (range (Nat.log 2 (2*N)+1) ×ˢ range (24*R^4)))
  have cardT : T.card = R * (R * ((Nat.log 2 (2*N)+1) * (24*R^4))) := by
    simp [T,Nat.card_Icc]
  rw [← cardT]
  choose! r s k y h using fun z (hz : z ∈ S) => (mem_filter.mp hz).2
  let V := fun z => y z + z
  let C := fun z => 12*r z*(r z^3-s z^3)
  let f := fun z => (r z,s z,Nat.log 2 (V z),C z*V z / 2^(Nat.log 2 (V z)))
  apply card_le_card_of_injOn (s := S) f
  · intro z hz
    obtain ⟨hs,hr,hrR,hk,he,eq⟩ := h z hz
    have hzN := (mem_Icc.mp (mem_filter.mp hz).1).2
    obtain ⟨_,hc,_⟩ := normalized hs hr hk he eq
    have hV : V z ≤ 2*N := by dsimp [V]; omega
    have small : C z ≤ 12*R^4 := by
      calc
        C z ≤ 12*R*R^3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hrR)
          ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hrR 3))
        _ = _ := by ring
    change f z ∈ T
    simp only [T,f,mem_product,mem_Icc,mem_range]
    refine ⟨⟨by omega,hrR⟩,⟨hs,by omega⟩,Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hV),?_⟩
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(Nat.log 2 (V z)))).mpr
    calc
      C z * V z < C z * 2^(Nat.log 2 (V z)+1) := Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) hc
      _ ≤ 12*R^4 * 2^(Nat.log 2 (V z)+1) := Nat.mul_le_mul_right _ small
      _ = 24*R^4 * 2^(Nat.log 2 (V z)) := by rw [pow_succ]; ring
  · intro z hz v hv e
    obtain ⟨hs,hr,_,hk,he,eq⟩ := h z hz
    obtain ⟨_,_,_,hj,hv',eq'⟩ := h v hv
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨er,es,el,eb⟩ := e
    dsimp [V,C] at el eb
    rw [← er] at eq'
    rw [← er,← es] at eb
    rw [← es] at hv'
    exact same_position hs hr hk he eq hj hv' eq' el eb

