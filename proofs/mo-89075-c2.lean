import OMAStatements.S_mo_89075_c2

open OMA.S_mo_89075_c2
open MvPolynomial hiding R
noncomputable section
namespace Orbit

lemma cmem (A : Subalgebra ℂ P) (c : ℂ) : C c ∈ A := A.algebraMap_mem c
lemma mr (i j : I) : m i j ∈ R := Algebra.subset_adjoin ⟨i,j,rfl⟩
lemma ss (i j : I) : sym i j ∈ S := Algebra.subset_adjoin ⟨i,j,rfl⟩
lemma tr : t ∈ R := add_mem (sub_mem (mr 0 1) (mr 1 0)) (sub_mem (mr 2 3) (mr 3 2))
lemma tt : t ∈ T := Algebra.subset_adjoin (Set.mem_insert _ _)
lemma sr : S ≤ R := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,j,rfl⟩
  exact add_mem (mr i j) (mr j i)
lemma st : S ≤ T := by
  apply Algebra.adjoin_mono
  exact Set.subset_insert _ _

@[simp] lemma flip_m (i j : I) : flipXY (m i j) = m j i := by
  simp [flipXY, m, mul_comm]
@[simp] lemma flip_c (c : ℂ) : flipXY (C c) = C c := by simp [flipXY]
@[simp] lemma flip_t : flipXY t = -t := by simp [t]; ring
@[simp] lemma flip_flip (p : P) : flipXY (flipXY p) = p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    rcases i with ⟨b,i⟩
    simp [flipXY]

lemma flip_r {p : P} (hp : p ∈ R) : flipXY p ∈ R := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp => obtain ⟨i,j,rfl⟩ := hp; rw [flip_m]; exact mr j i
  | algebraMap c => rw [AlgHom.commutes]; exact cmem _ _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

lemma fixed {p : P} (hp : p ∈ S) : flipXY p = p := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp => obtain ⟨i,j,rfl⟩ := hp; simp [sym, add_comm]
  | algebraMap c => exact AlgHom.commutes _ _
  | add _ _ _ _ h k => rw [map_add,h,k]
  | mul _ _ _ _ h k => rw [map_mul,h,k]

/- 按平衡单项式的长度归纳。 -/
lemma bal_ind {Q : P → Prop} (base : ∀ c, Q (C c))
    (add : ∀ p q, Q p → Q q → Q (p+q))
    (step : ∀ p, p ∈ R → Q p → ∀ i j, Q (p * m i j))
    {p : P} (hp : p ∈ R) : Q p := by
  have aux : ∀ a ∈ R, (∀ c, Q (a*C c)) → ∀ c, Q (a*p*C c) := by
    induction hp using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i,j,rfl⟩ := hb
      intro a ha h c
      rw [mul_right_comm]
      exact step _ (mul_mem ha (cmem _ c)) (h c) i j
    | algebraMap d =>
      intro a ha h c
      rw [algebraMap_eq, mul_assoc, ← map_mul]
      exact h _
    | add _ _ _ _ h k =>
      intro a ha qa c
      rw [mul_add,add_mul]
      exact add _ _ (h a ha qa c) (k a ha qa c)
    | mul b d hb hd h k =>
      intro a ha qa c
      rw [← mul_assoc]
      exact k _ (mul_mem ha hb) (h a ha qa) c
  simpa using aux 1 (one_mem R) (fun c => by simpa using base c) 1

def half : P := C (2⁻¹ : ℂ)
lemma half_sum (p : P) : half * (p+p) = p := by
  have h : half + half = 1 := by
    unfold half
    rw [← map_add, show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, map_one]
  rw [mul_add, ← add_mul, h, one_mul]

lemma undouble {p : P} (h : p+p ∈ S) : p ∈ S :=
  half_sum p ▸ (show half * (p+p) ∈ S from mul_mem (cmem S _) h)

/- 两个反对称因子的积可以用对称坐标的二阶子式表示。 -/
lemma pairdiff (i j k l : I) : (m i j - m j i) * (m k l - m l k) ∈ S := by
  rw [show (m i j - m j i) * (m k l - m l k) =
      sym i l * sym j k - sym i k * sym j l by unfold sym m; ring]
  exact sub_mem (mul_mem (ss _ _) (ss _ _)) (mul_mem (ss _ _) (ss _ _))

lemma parity {p : P} (hp : p ∈ R) :
    p + flipXY p ∈ S ∧ ∀ i j, (p - flipXY p) * (m i j - m j i) ∈ S := by
  refine bal_ind (Q := fun a => a + flipXY a ∈ S ∧
      ∀ i j, (a - flipXY a) * (m i j - m j i) ∈ S) ?_ ?_ ?_ hp
  · intro c
    rw [flip_c,sub_self]
    exact ⟨add_mem (cmem _ _) (cmem _ _), fun _ _ => by simp⟩
  · rintro a b ⟨ha,da⟩ ⟨hb,db⟩
    rw [map_add, add_add_add_comm a b, add_sub_add_comm]
    exact ⟨add_mem ha hb, fun i j => by rw [add_mul]; exact add_mem (da i j) (db i j)⟩
  · rintro a _ ⟨ha,da⟩ i j
    rw [map_mul,flip_m]
    constructor
    · apply undouble
      convert add_mem (mul_mem ha (ss i j)) (da i j) using 1
      unfold sym
      ring
    · intro k l
      apply undouble
      convert add_mem (mul_mem ha (pairdiff i j k l)) (mul_mem (da k l) (ss i j)) using 1
      unfold sym
      ring

lemma evenS {p : P} (hp : p ∈ R) (he : flipXY p = p) : p ∈ S :=
  undouble (by simpa only [he] using (parity hp).1)

lemma tsq : t^2 ∈ S := evenS (pow_mem tr 2) (by simp)

lemma graph {p : P} (hp : p ∈ T) : ∃ a ∈ S, ∃ b ∈ S, p = a + t*b := by
  induction hp using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨i,j,rfl⟩
    · exact ⟨0,zero_mem _,1,one_mem _,by ring⟩
    · exact ⟨_,ss i j,0,zero_mem _,by ring⟩
  | algebraMap c => exact ⟨_,cmem S c,0,zero_mem _,by rw [algebraMap_eq]; ring⟩
  | add a b _ _ h k =>
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    obtain ⟨w,hw,z,hz,rfl⟩ := k
    exact ⟨_,add_mem hu hw,_,add_mem hv hz,by ring⟩
  | mul a b _ _ h k =>
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    obtain ⟨w,hw,z,hz,rfl⟩ := k
    exact ⟨_,add_mem (mul_mem hu hw) (mul_mem tsq (mul_mem hv hz)),
      _,add_mem (mul_mem hu hz) (mul_mem hv hw),by ring⟩

lemma lim {p : P} (hp : p ∈ S) : Jlim p ↔ ∃ q ∈ S, p = t ^ 2 * q := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := graph hq
    have e := congrArg flipXY h
    rw [fixed hp,map_mul,map_add,map_mul,flip_t,fixed ha,fixed hb] at e
    refine ⟨b,hb,?_⟩
    rw [← half_sum p, ← half_sum (t^2*b)]
    congr 1
    linear_combination h + e
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,mul_mem tt (st hq),by ring⟩

lemma tn : t ≠ 0 := by
  intro h
  have e := congrArg (eval (fun a : Bool × I =>
    if a = (false,0) ∨ a = (true,1) then (1 : ℂ) else 0)) h
  simp +decide [t,m] at e

lemma oddQuot {a : P} (ha : t*a ∈ S) : flipXY a = -a := by
  have h := fixed ha
  rw [map_mul,flip_t,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at h
  exact mul_left_cancel₀ tn h

lemma squareZero (p : P) (hp : p ∈ S) (q : P) (hq : q ∈ S)
    (h : Yrel p) (k : Yrel q) : Jlim (p*q) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  apply (lim (mul_mem hp hq)).mpr
  exact ⟨_,evenS (mul_mem ha hb) (by rw [map_mul,oddQuot hp,oddQuot hq,neg_mul_neg]),by ring⟩

lemma witness : ∃ p ∈ S, Yrel p ∧ ¬ Jlim p := by
  have h := sub_mem (mr 0 2) (mr 2 0)
  have e := evenS (mul_mem tr h) (by simp; ring)
  refine ⟨_,e,⟨_,h,rfl⟩,?_⟩
  intro hh
  obtain ⟨b,_,hb⟩ := (lim e).mp hh
  rw [sq, mul_assoc] at hb
  have eq := mul_left_cancel₀ tn hb
  have test := congrArg (eval (fun a : Bool × I =>
    if a = (false,0) ∨ a = (true,2) then (1 : ℂ) else 0)) eq
  simp +decide [t,m] at test

/- 用辛形式收缩混合二阶导数。D 在交换两向量时反号。 -/
abbrev d (b : Bool) (i : I) := (pderiv (R := ℂ) (b,i))
def mix (i j : I) : P →ₗ[ℂ] P :=
  (d false i).toLinearMap.comp (d true j).toLinearMap
def D : P →ₗ[ℂ] P := mix 0 1 - mix 1 0 + (mix 2 3 - mix 3 2)
lemma D_eq (p : P) : D p = d false 0 (d true 1 p) - d false 1 (d true 0 p) +
    (d false 2 (d true 3 p) - d false 3 (d true 2 p)) := rfl

lemma partial_comm (i j : I) (p : P) :
    d true j (d false i p) = d false i (d true j p) := by
  ext a
  simp only [d, coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  simp [add_right_comm a (Finsupp.single (true,j) 1)]
  ring

lemma flip_d (b : Bool) (i : I) (p : P) :
    flipXY (d b i p) = d (!b) i (flipXY p) := by
  have inj : Function.Injective (fun a : Bool × I => (!a.1,a.2)) := by
    rintro ⟨b,i⟩ ⟨c,j⟩
    simp
  exact (pderiv_rename inj (b,i) p).symm

lemma flip_D (p : P) : flipXY (D p) = -D (flipXY p) := by
  simp only [D_eq, map_add, map_sub, flip_d, Bool.not_true, Bool.not_false, partial_comm]
  ring

lemma derivatives {p : P} (hp : p ∈ R) :
    (∀ b i j, X (b,i) * d b j p ∈ R) ∧ ∀ i j, d false i (d true j p) ∈ R := by
  refine bal_ind (Q := fun p => (∀ b i j, X (b,i) * d b j p ∈ R) ∧
    ∀ i j, d false i (d true j p) ∈ R) ?_ ?_ ?_ hp
  · simp [d]
  · rintro a b ⟨ha,ka⟩ ⟨hb,kb⟩
    simp only [map_add, mul_add]
    exact ⟨fun b i j => add_mem (ha b i j) (hb b i j),fun i j => add_mem (ka i j) (kb i j)⟩
  · rintro a ha ⟨h,k⟩ u v
    have df (j : I) : d false j (m u v) = if u = j then X (true,v) else 0 := by
      simp [d,m,pderiv_X,Pi.single_apply]
    have dg (j : I) : d true j (m u v) = if v = j then X (false,u) else 0 := by
      simp [d,m,pderiv_X,Pi.single_apply,mul_ite]
    constructor
    · intro b i j
      rw [pderiv_mul,mul_add,← mul_assoc]
      refine add_mem (mul_mem (h b i j) (mr u v)) ?_
      rw [mul_left_comm]
      apply mul_mem ha
      cases b
      · rw [df]; split
        · exact mr _ _
        · simp
      · rw [dg]; split
        · rw [mul_comm]; exact mr _ _
        · simp
    · intro i j
      rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul,df,dg]
      refine add_mem (add_mem (mul_mem (k i j) (mr u v)) ?_) (add_mem ?_ (mul_mem ha ?_))
      · split
        · rw [mul_comm]; exact h true v j
        · simp
      · split
        · rw [mul_comm]; exact h false u i
        · simp
      · split
        · simp only [pderiv_X,Pi.single_apply]; split <;> simp
        · simp

lemma dr {p : P} (hp : p ∈ R) : D p ∈ R := by
  have h := (derivatives hp).2
  exact add_mem (sub_mem (h 0 1) (h 1 0)) (sub_mem (h 2 3) (h 3 2))

/- E k 是 Euler 算子加 k 倍恒等算子。D 与乘 t 的交换子是 E 4。 -/
def E (k : ℕ) (p : P) : P := k • p + ∑ u : Bool × I, X u * pderiv u p

lemma E_add (k : ℕ) (p q : P) : E k (p+q) = E k p + E k q := by
  simp only [E,smul_add,map_add,mul_add,Finset.sum_add_distrib]
  abel

lemma E_sub (k : ℕ) (p q : P) : E k (p-q) = E k p - E k q := by
  simp only [E,smul_sub,map_sub,mul_sub,Finset.sum_sub_distrib]
  abel

lemma E_X (k : ℕ) (u : Bool × I) (p : P) :
    E k (p * X u) = E (k+1) p * X u := by
  simp only [E,pderiv_mul,mul_add,Finset.sum_add_distrib, pderiv_X,
    Pi.single_apply, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    add_smul,one_smul,add_mul,Finset.sum_mul, mul_assoc,smul_mul_assoc]
  ring

lemma E_m (k : ℕ) (p : P) (i j : I) :
    E k (p * m i j) = E (k+2) p * m i j := by
  rw [m,← mul_assoc, E_X, E_X,mul_assoc]

lemma E_t (k : ℕ) (p : P) : E k (t*p) = t * E (k+2) p := by
  rw [mul_comm t, mul_comm t]
  simp only [t,mul_add,mul_sub,E_add,E_sub,E_m]

lemma E_onto {p : P} (hp : p ∈ R) : ∀ k : ℕ, 0 < k → ∃ q ∈ R, E k q = p := by
  refine bal_ind (Q := fun p => ∀ k : ℕ, 0 < k → ∃ q ∈ R, E k q = p) ?_ ?_ ?_ hp
  · intro c k hk
    refine ⟨_,cmem R (c/k),?_⟩
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [E, pderiv_C,mul_zero,Finset.sum_const_zero,add_zero,nsmul_eq_mul]
    rw [← map_natCast (C (σ := Bool × I) (R := ℂ)) k, ← map_mul,mul_div_cancel₀ _ hn]
  · intro a b h g k hk
    obtain ⟨x,hx,rfl⟩ := h k hk
    obtain ⟨y,hy,rfl⟩ := g k hk
    exact ⟨_,add_mem hx hy,E_add k x y⟩
  · intro a _ h i j k hk
    obtain ⟨x,hx,rfl⟩ := h (k+2) (by omega)
    exact ⟨_,mul_mem hx (mr i j),E_m k x i j⟩

lemma coeff_euler (u : Bool × I) (p : P) (a : Bool × I →₀ ℕ) :
    coeff a (X u * pderiv u p) = a u * coeff a p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,mul_add,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial b c =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial,nsmul_eq_mul]
    split
    · subst_vars; rfl
    · simp

lemma E_inj {p q : P} (h : E 4 p = E 4 q) : p = q := by
  ext a
  have he := congrArg (coeff a) h
  simp only [E,coeff_add,coeff_smul,coeff_sum,coeff_euler,
    ← Finset.sum_mul] at he
  simp only [nsmul_eq_mul,← add_mul] at he
  apply mul_left_cancel₀ _ he
  exact_mod_cast (show (4:ℕ) + ∑ u, a u ≠ 0 by omega)

set_option maxHeartbeats 800000 in
lemma D_t (p : P) : D (t*p) = t*D p + E 4 p := by
  simp only [D_eq,d,E,t,m,pderiv_mul,map_sub,map_add,pderiv_X,Pi.single_apply,
    Fintype.sum_prod_type, Fintype.sum_bool,Fin.sum_univ_four,nsmul_eq_mul]
  simp +decide only [map_zero,pderiv_one,
    if_true, if_false, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  ring

lemma E_flip (p : P) : flipXY (E 4 p) = E 4 (flipXY p) := by
  have h := congrArg flipXY (D_t p)
  rw [flip_D,map_mul,flip_t,neg_mul,map_neg,neg_neg,map_add,map_mul flipXY,
    flip_D,flip_t,neg_mul_neg,D_t] at h
  exact (add_left_cancel h).symm

lemma E_neg (p : P) : E 4 (-p) = -E 4 p := by
  simpa only [zero_sub, show E 4 0 = 0 by simp [E]] using E_sub 4 0 p

/- F 的对称部分保留原多项式，反对称部分给出平方零核对应的函数。 -/
def F : P →ₗ[ℂ] P := LinearMap.id + D

lemma F_eq (p : P) : F p = p + D p := rfl

lemma average {p : P} (hp : p ∈ S) : F p + flipXY (F p) = p+p := by
  rw [F_eq,map_add,flip_D,fixed hp]
  ring

lemma kernelF {p : P} (hp : p ∈ S) : Yrel (F p) ↔ Jlim p := by
  rw [lim hp]
  constructor
  · rintro ⟨q,hq,h⟩
    have h1 := average hp
    rw [h,map_mul,flip_t] at h1
    let a := half * (q - flipXY q)
    have ha : a ∈ R := mul_mem (cmem _ _) (sub_mem hq (flip_r hq))
    have pa : p = t*a := by
      rw [← half_sum p,← h1]
      unfold a
      ring
    rw [F_eq,pa,D_t] at h
    obtain ⟨b,hb,eb⟩ := E_onto (sub_mem (sub_mem hq ha) (dr ha)) 6 (by decide)
    have ab : a = t*b := by
      apply E_inj
      rw [E_t, show 4+2 = 6 by rfl,eb]
      linear_combination h
    rw [ab] at pa
    have e := fixed hp
    rw [pa,← mul_assoc,map_mul,map_mul,flip_t,neg_mul_neg] at e
    exact ⟨b,evenS hb (mul_left_cancel₀ (mul_ne_zero tn tn) e), by rw [pa,sq,mul_assoc]⟩
  · rintro ⟨q,hq,rfl⟩
    have h := sr hq
    have he : E 6 q ∈ R := by
      unfold E
      apply add_mem (Subalgebra.toSubmodule R |>.nsmul_mem h 6)
      apply sum_mem
      rintro ⟨b,i⟩ _
      exact (derivatives h).1 b i i
    refine ⟨_,add_mem (add_mem (mul_mem tr h) (dr (mul_mem tr h))) he,?_⟩
    rw [F_eq,sq,mul_assoc,D_t,E_t]
    ring

lemma ontoF (q : P) (hq : q ∈ R) : ∃ p ∈ S, Yrel (F p - q) := by
  let a := half * (q + flipXY q)
  have ha : a ∈ S := mul_mem (cmem _ _) (parity hq).1
  have hb : q - F a ∈ R := sub_mem hq (add_mem (sr ha) (dr (sr ha)))
  have odd : flipXY (q - F a) = -(q - F a) := by
    rw [map_sub]
    have twice : a+a = q + flipXY q := by
      unfold a
      rw [← mul_add, half_sum]
    linear_combination -twice - average ha
  obtain ⟨b,hb',eb⟩ := E_onto hb 4 (by decide)
  have bo : flipXY b = -b := by
    apply E_inj
    rw [← E_flip,E_neg,eb,odd]
  have ht := evenS (mul_mem tr hb') (by rw [map_mul,flip_t,bo,neg_mul_neg])
  refine ⟨_,add_mem ha ht,_,add_mem hb' (dr hb'),?_⟩
  rw [map_add,F_eq (t*b),D_t,eb]
  ring

lemma act_X (g : Mat) (b : Bool) (i : I) :
    act g (X (b,i)) = ∑ j : I, C (g i j) * X (b,j) := by
  simp [act]
lemma act_C (g : Mat) (c : ℂ) : act g (C c) = C c := by
  simp [act,algebraMap_eq]

def combine (g : Mat) (B : I → I → P) (a b : I) : P :=
  ∑ i, ∑ j, C (g i a * g j b) * B i j

lemma contract (g : Mat) (hg : symplectic g) (B : I → I → P) :
    combine g B 0 1 - combine g B 1 0 + (combine g B 2 3 - combine g B 3 2)
      = B 0 1 - B 1 0 + (B 2 3 - B 3 2) := by
  unfold symplectic at hg
  simp only [combine, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← sub_mul, ← add_mul, ← map_sub, ← map_add, hg]
  simp +decide [Fin.sum_univ_four,J]
  ring

lemma act_m (g : Mat) (i j : I) :
    act g (m i j) = combine (fun i j => g j i) m i j := by
  simp only [m,map_mul,act_X,Finset.sum_mul,Finset.mul_sum,combine]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma act_t (g : Mat) (hg : symplectic (fun i j => g j i)) : act g t = t := by
  simp only [t,map_add,map_sub,act_m]
  exact contract _ hg m

lemma act_R (g : Mat) (p : P) (hp : p ∈ R) : act g p ∈ R := by
  induction hp using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨i,j,rfl⟩ := h
    rw [act_m]
    exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (cmem _ _) (mr _ _)
  | algebraMap c => rw [AlgHom.commutes]; exact cmem _ _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

lemma act_flip (g : Mat) (p : P) : flipXY (act g p) = act g (flipXY p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [act_C,flip_c,act_C]
  | add p q h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X p u h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    obtain ⟨b,i⟩ := u
    simp [act_X,flipXY, map_sum]

/- 验证链式法则和辛收缩的等变性。 -/
lemma chain_X (g : Mat) (b : Bool) (j : I) (c : Bool) (u : I) :
    d b j (act g (X (c,u))) = ∑ i : I, C (g i j) * act g (d b i (X (c,u))) := by
  rw [act_X]
  by_cases e : c = b
  · subst c
    simp [d,map_sum,pderiv_X,Pi.single_apply,mul_ite,apply_ite (act g)]
  · simp [d,map_sum,pderiv_X,e]

lemma chain (g : Mat) (b : Bool) (j : I) (p : P) :
    d b j (act g p) = ∑ i : I, C (g i j) * act g (d b i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [d]
  | add p q h k => simp only [map_add,h,k,mul_add,Finset.sum_add_distrib]
  | mul_X p a h =>
    obtain ⟨c,u⟩ := a
    rw [map_mul,pderiv_mul,h,chain_X]
    simp only [pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [add_right_inj]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma chain_mix (g : Mat) (p : P) (a b : I) :
    d false a (d true b (act g p)) =
      combine g (fun i j => act g (d false i (d true j p))) a b := by
  rw [chain g true b]
  simp only [map_sum,pderiv_C_mul,chain g false a,Finset.mul_sum,combine]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  ring

lemma equivF (g : Mat) (hg : symplectic g) (p : P) :
    F (act g p) = act g (F p) := by
  simp only [F_eq,D_eq,map_add,map_sub,chain_mix]
  rw [contract _ hg]

lemma pull_range : pull.range = S := by
  rw [pull,aeval_range,S]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨i,j,rfl⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨(i,j),rfl⟩

lemma pull_s (f : A) : pull f ∈ S := by
  rw [← pull_range]
  exact ⟨f,rfl⟩

lemma pull_delta : pull delta = t^2 := by
  simp only [delta,minor,pull,map_add,map_mul,map_sub,map_ofNat,aeval_X,t,sym,m]
  ring

lemma specialize (H : Family) : ∃ q ∈ T, graphMap H = pull (atZero H) + t*q := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,zero_mem _,?_⟩
    simp [graphMap,pull,atZero,algebraMap_eq]
  | add a b h k =>
    obtain ⟨x,hx,ex⟩ := h
    obtain ⟨y,hy,ey⟩ := k
    refine ⟨_,add_mem hx hy,?_⟩
    rw [map_add,ex,ey,map_add,map_add]
    ring
  | mul_X a o h =>
    obtain ⟨x,hx,ex⟩ := h
    rw [map_mul,ex,map_mul,map_mul]
    cases o with
    | none =>
      refine ⟨_,add_mem (st (pull_s (atZero a))) (mul_mem tt hx),?_⟩
      rw [show graphMap (X none) = t by simp [graphMap],
          show atZero (X none) = 0 by simp [atZero],map_zero]
      ring
    | some ij =>
      refine ⟨_,mul_mem hx (st (ss ij.1 ij.2)),?_⟩
      rw [show graphMap (X (some ij)) = sym ij.1 ij.2 by simp [graphMap],
          show atZero (X (some ij)) = X ij by simp [atZero],
          show pull (X ij) = sym ij.1 ij.2 by simp [pull]]
      ring

lemma dense {f : P} (h : ∀ z, eval z t ≠ 0 → eval z f = 0) : f = 0 := by
  apply (mul_eq_zero.mp (show t*f = 0 from ?_)).resolve_left tn
  apply MvPolynomial.funext
  intro z
  rw [map_mul,map_zero]
  by_cases hz : eval z t = 0
  · rw [hz,zero_mul]
  · rw [h z hz,mul_zero]

lemma liftEq (f : A) :
    atZero (rename some f) = f ∧ graphMap (rename some f) = pull f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atZero,graphMap,pull,algebraMap_eq]
  | add a b ha hb => simp only [map_add,ha.1,ha.2,hb.1,hb.2,and_self]
  | mul_X a i h =>
    simp only [map_mul,h.1,h.2,rename_X]
    simp [atZero,graphMap,pull]

abbrev V := I → ℂ
def w (x y : V) : ℂ := x 0*y 1 - x 1*y 0 + (x 2*y 3 - x 3*y 2)
lemma skew (x y : V) : w x y = -w y x := by unfold w; ring
lemma alt (x : V) : w x x = 0 := by unfold w; ring
lemma scale (x y : V) (s : ℂ) : w x (s • y) = s*w x y := by
  simp only [w,Pi.smul_apply,smul_eq_mul]
  ring

def proj (x y a : V) : V := a - w a y • x + w a x • y

lemma proj_eq (x y a b : V) :
    w (proj x y a) b = w a b - w a y * w x b + w a x * w y b := by
  unfold proj
  generalize w a y = u
  generalize w a x = v
  simp only [w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma orth (x y : V) (h : w x y = 1) (a : V) :
    w x (proj x y a) = 0 ∧ w y (proj x y a) = 0 := by
  rw [skew x,skew y,proj_eq,proj_eq,alt,alt,skew y x,h]
  constructor <;> ring

lemma proj_pair (x y : V) (h : w x y = 1) (a b : V) :
    w (proj x y a) (proj x y b) = w a b - w b y * w a x + w b x * w a y := by
  rw [proj_eq,(orth x y h b).1,(orth x y h b).2,skew a,proj_eq,skew b a,skew x a,skew y a]
  ring

/- 两个标准辛平面投影后的配对之和为 1，故至少一对可用于补全辛基。 -/
lemma complement_pair (x y : V) (h : w x y = 1) :
    ∃ a b : V, w (proj x y a) (proj x y b) ≠ 0 := by
  by_contra! e
  have h₁ := e ![1,0,0,0] ![0,1,0,0]
  have h₂ := e ![0,0,1,0] ![0,0,0,1]
  rw [proj_pair x y h] at h₁ h₂
  simp [w] at h₁ h₂ h
  have bad : (1:ℂ) = 0 := by linear_combination h + h₁ + h₂
  exact one_ne_zero bad

lemma frame (x y : V) (h : w x y = 1) :
    ∃ g : Mat, symplectic g ∧ g 0 = x ∧ g 1 = y := by
  obtain ⟨a,b,hab⟩ := complement_pair x y h
  let u := proj x y a
  let v := (w u (proj x y b))⁻¹ • proj x y b
  have xu : w x u = 0 := (orth x y h a).1
  have yu : w y u = 0 := (orth x y h a).2
  have xv : w x v = 0 := by unfold v; rw [scale,(orth x y h b).1,mul_zero]
  have yv : w y v = 0 := by unfold v; rw [scale,(orth x y h b).2,mul_zero]
  have uv : w u v = 1 := by
    unfold v
    rw [scale,inv_mul_cancel₀ hab]
  have yx : w y x = -1 := by rw [skew,h]
  have ux : w u x = 0 := by rw [skew,xu,neg_zero]
  have uy : w u y = 0 := by rw [skew,yu,neg_zero]
  have vx : w v x = 0 := by rw [skew,xv,neg_zero]
  have vy : w v y = 0 := by rw [skew,yv,neg_zero]
  have vu : w v u = -1 := by rw [skew,uv]
  refine ⟨![x,y,u,v],?_,rfl,rfl⟩
  intro i j
  change w (![x,y,u,v] i) (![x,y,u,v] j) = J i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [J,alt,h,xu,yu,xv,yv,uv,yx,ux,uy,vx,vy,vu]

def point (g : Mat) (u : ℂ) (a : Bool × I) := if a.1 then u * g 1 a.2 else g 0 a.2

lemma pt_t (g : Mat) (hg : symplectic g) (u : ℂ) : eval (point g u) t = u := by
  have h : w (g 0) (g 1) = 1 := hg 0 1
  simp [point,t,m]
  unfold w at h
  linear_combination u * h

lemma pt_surj (z : Bool × I → ℂ) (hz : eval z t ≠ 0) :
    ∃ g : Mat, symplectic g ∧ point g (eval z t) = z := by
  let x : V := fun i => z (false,i)
  let y : V := fun i => z (true,i)
  have hw : w x y = eval z t := by simp [w,x,y,t,m]
  obtain ⟨g,hg,gx,gy⟩ := frame x ((eval z t)⁻¹ • y) (by rw [scale,hw,inv_mul_cancel₀ hz])
  refine ⟨g,hg,?_⟩
  funext a
  rcases a with ⟨b,i⟩
  cases b
  · simp [point,gx,x]
  · simp [point,gy,y,hz]

lemma pt_eval (g : Mat) (hg : symplectic g) (u : ℂ) (H : Family) :
    eval (point g u) (graphMap H) = eval (orbit g u) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [graphMap,algebraMap_eq]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | mul_X a i h =>
    rw [map_mul,map_mul,h,map_mul,eval_X]
    cases i with
    | none => rw [show graphMap (X none) = t by simp [graphMap],pt_t g hg]; rfl
    | some ij =>
      obtain ⟨i,j⟩ := ij
      refine congrArg (fun x : ℂ => eval (orbit g u) a * x) ?_
      simp [graphMap,sym,m,point,orbit]
      ring

lemma original (f : A) : (Jprime f ↔ Jlim (pull f)) ∧
    (Jprime f ↔ ∃ h : A, pull (f - delta*h) = 0) := by
  have forward : Jprime f → Jlim (pull f) := by
    rintro ⟨H,rfl,h⟩
    obtain ⟨q,hq,e⟩ := specialize H
    have vanish : graphMap H = 0 := by
      apply dense
      intro z hz
      obtain ⟨g,hg,eg⟩ := pt_surj z hz
      have ev := pt_eval g hg (eval z t) H
      rw [eg,h g hg _ hz] at ev
      exact ev
    rw [vanish] at e
    exact ⟨_,neg_mem hq,by linear_combination -e⟩
  have compute : Jlim (pull f) → ∃ h : A, pull (f - delta*h) = 0 := by
    intro h
    obtain ⟨q,hq,e⟩ := (lim (pull_s f)).mp h
    rw [← pull_range] at hq
    obtain ⟨b,rfl⟩ := hq
    change pull f = t^2 * pull b at e
    exact ⟨b,by rw [map_sub,map_mul,pull_delta,e,sub_self]⟩
  have back : (∃ h : A, pull (f - delta*h) = 0) → Jprime f := by
    rintro ⟨b,hb⟩
    refine ⟨rename some f - (X none)^2 * rename some b,?_,?_⟩
    · rw [map_sub,map_mul,map_pow,(liftEq f).1,show atZero (X none) = 0 by simp [atZero]]
      ring
    · intro g hg u _
      rw [← pt_eval g hg u]
      rw [map_sub,map_mul,map_pow,(liftEq f).2,(liftEq b).2,
        show graphMap (X none) = t by simp [graphMap]]
      rw [map_sub,map_mul,pull_delta] at hb
      rw [hb,map_zero]
  exact ⟨⟨forward,back ∘ compute⟩,⟨compute ∘ forward,back⟩⟩

open scoped Matrix

lemma sp_matrix (g : Matrix I I ℂ) :
    symplectic (fun i j => g i j) ↔ g * Matrix.of J * gᵀ = Matrix.of J := by
  have e (i j : I) : (g * Matrix.of J * gᵀ) i j =
      g i 0 * g j 1 - g i 1 * g j 0 + (g i 2 * g j 3 - g i 3 * g j 2) := by
    simp +decide [Matrix.mul_apply,Fin.sum_univ_four,J]
    ring
  constructor
  · intro h
    ext i j
    rw [e]
    exact h i j
  · intro h i j
    rw [← e,h]
    rfl

lemma transpose_sp (g : Mat) (h : symplectic g) : symplectic (fun i j => g j i) := by
  let B : Matrix I I ℂ := Matrix.of J
  let M : Matrix I I ℂ := Matrix.of g
  have sqB : B * B = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [B,Matrix.mul_apply,J]
  have eq : M * B * Mᵀ = B := (sp_matrix M).mp h
  have inv : M * (B * Mᵀ * (-B)) = 1 := by
    rw [← mul_assoc,← mul_assoc,eq,mul_neg,sqB,neg_neg]
  have rev := mul_eq_one_comm.mp inv
  have e := congrArg (fun N => B * N) rev
  change B * (B * Mᵀ * (-B) * M) = B * 1 at e
  rw [← mul_assoc,← mul_assoc,← mul_assoc,sqB,neg_mul,one_mul,neg_mul_neg,mul_one] at e
  apply (sp_matrix Mᵀ).mpr
  rw [Matrix.transpose_transpose]
  exact e

end Orbit
open Orbit

theorem OMA.solution : type_of% @OMA.S_mo_89075_c2.main := by
  refine ⟨pull_range,pull_delta,original,fun _ hp => lim hp, ?_, squareZero, witness, F, ?_, ontoF, ?_⟩
  · intro p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := graph hp
    exact ⟨a,ha,b,st hb,by ring⟩
  · intro p hp
    exact ⟨add_mem (sr hp) (dr (sr hp)),average hp,kernelF hp⟩
  · intro g hg
    refine ⟨act_t g (transpose_sp g hg),act_R g,?_⟩
    intro p hp
    exact ⟨evenS (act_R g _ (sr hp)) (by rw [act_flip,fixed hp]),equivF g hg p⟩

end

