import OMAStatements.S_mo_104179_c2

/-!
前半部分在齐次坐标中计算全局正则函数。当至少有三个坐标时，
在关系 ∑ xᵢyᵢ = 0 上用另一张图消去第一张图的分母。把第一个
坐标置零后，第三个坐标保证余下的关系不被第二个坐标整除。
然后用 ℂˣ 的特征取权零分量，把 x、y 等长的单项式逐项配对。

后半部分用吹起的图方程和同一余切纤维内的两条直线排除点吹起。
最后单独处理射影直线和点，并将函数的计算写成坐标环同构。
-/

open MvPolynomial Submodule
open OMA.S_mo_104179_c2

namespace OMA.ProjectiveCotangent

noncomputable section

section Division
variable {S : Type}

/- 在一个坐标超平面外验证多项式恒等式。 -/
private lemma off_zero (i : S) (P : MvPolynomial S ℂ)
    (h : ∀ z : S → ℂ, z i ≠ 0 → eval z P = 0) : P = 0 := by
  have he : X i * P = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, eval_X, map_zero]
    by_cases hz : z i = 0
    · rw [hz, zero_mul]
    · rw [h z hz, mul_zero]
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)

private lemma cancel_power (i : S) (P R : MvPolynomial S ℂ) (hR : ¬ X i ∣ R)
    (k : ℕ) (h : R ∣ X i ^ k * P) : R ∣ P := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    obtain ⟨q, hq⟩ := h
    rw [pow_succ', mul_assoc] at hq
    have hd : X i ∣ R * q := ⟨_, hq.symm⟩
    obtain ⟨s, rfl⟩ := (X_prime.dvd_or_dvd hd).resolve_left hR
    rw [mul_left_comm R] at hq
    exact ⟨s, mul_left_cancel₀ (X_ne_zero i) hq⟩

/- 把一个变量改成 zⱼ - R(z)/zᵢ。递归清分母，同时保留模 R 的同余。 -/
private lemma clear_change (i j : S) (R P : MvPolynomial S ℂ) [DecidableEq S] :
    ∃ (k : ℕ) (q : MvPolynomial S ℂ), ∀ z : S → ℂ, z i ≠ 0 →
      z i ^ k * (eval z P -
        eval (fun s => z s - if s = j then eval z R / z i else 0) P) =
        eval z R * eval z q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, by simp⟩
  | add P Q ih ik =>
    obtain ⟨k, p, hp⟩ := ih
    obtain ⟨l, q, hq⟩ := ik
    refine ⟨k+l, X i ^ l * p + X i ^ k * q, ?_⟩
    intro z hz
    simp only [map_add, map_mul, map_pow, eval_X, pow_add]
    linear_combination z i ^ l * hp z hz + z i ^ k * hq z hz
  | mul_X P s ih =>
    obtain ⟨k, p, hp⟩ := ih
    by_cases he : s = j
    · subst s
      refine ⟨k+1, X i * p * X j + (X i ^ k * P - R * p), ?_⟩
      intro z hz
      simp only [map_add, map_sub, map_mul, map_pow, eval_X, if_true, pow_succ]
      have h := hp z hz
      field_simp
      linear_combination (z i * z j - eval z R) * h
    · refine ⟨k, p * X s, ?_⟩
      intro z hz
      simp only [map_mul, eval_X, if_neg he, sub_zero]
      linear_combination z s * hp z hz

private def kill [DecidableEq S] (i : S) : MvPolynomial S ℂ →ₐ[ℂ] MvPolynomial S ℂ :=
  bind₁ (fun j => if j = i then 0 else X j)

private lemma kill_dvd [DecidableEq S] (i : S) (P : MvPolynomial S ℂ) : X i ∣ P - kill i P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [kill]
  | add P Q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P j hp =>
    rw [map_mul]
    have hj : kill i (X j) = (if j = i then 0 else X j : MvPolynomial S ℂ) := by simp [kill]
    rw [hj]
    by_cases he : j = i
    · simp [he]
    · rw [if_neg he, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private lemma peel [DecidableEq S] (a b : S) (hab : b ≠ a) (R P Q : MvPolynomial S ℂ)
    (hr : ¬ X b ∣ kill a R) (k l : ℕ)
    (he : R ∣ X b ^ l * P - X a ^ (k+1) * Q) :
    ∃ q, R ∣ P - X a * q := by
  have hd := map_dvd (kill a) he
  have h1 : kill a (X b) = (X b : MvPolynomial S ℂ) := by simp [kill, hab]
  have h2 : kill a (X a) = (0 : MvPolynomial S ℂ) := by simp [kill]
  simp only [map_sub, map_mul, map_pow, h1, h2, zero_pow (Nat.succ_ne_zero k),
    zero_mul, sub_zero] at hd
  obtain ⟨s, hs⟩ := cancel_power b _ _ hr l hd
  obtain ⟨t, ht⟩ := kill_dvd a P
  obtain ⟨u, hu⟩ := kill_dvd a R
  refine ⟨t - u * s, s, ?_⟩
  linear_combination ht + hs - s * hu

private lemma div_by_change [DecidableEq S] (i j : S) (R P : MvPolynomial S ℂ) (hr : ¬ X i ∣ R)
    (h : ∀ z : S → ℂ, z i ≠ 0 →
      eval (fun s => z s - if s = j then eval z R / z i else 0) P = 0) :
    R ∣ P := by
  obtain ⟨k, q, hq⟩ := clear_change i j R P
  refine cancel_power i P R hr k ⟨q, sub_eq_zero.mp (off_zero i _ ?_)⟩
  intro z hz
  have hh := hq z hz
  rw [h z hz, sub_zero] at hh
  rw [map_sub, map_mul, map_mul, map_pow, eval_X, hh, sub_self]

end Division

variable {I : Type} [Fintype I]
private def rel (I : Type) [Fintype I] : MvPolynomial (I ⊕ I) ℂ :=
  ∑ i, X (.inl i) * X (.inr i)

private lemma eval_rel (x y : Vec I) :
    eval (Sum.elim x y) (rel I) = pairing x y := by
  simp [rel, pairing]

private def basisVec [DecidableEq I] (a : I) : Vec I := fun i => if i = a then 1 else 0

private lemma eval_basis [DecidableEq I] (a : I) :
    eval (Sum.elim (basisVec a) (basisVec a)) (rel I) = 1 := by
  simp [eval_rel, pairing, basisVec]

private lemma not_dvd_rel (a b : I) (hab : b ≠ a) :
    ¬ X (.inl a) ∣ rel I := by
  classical
  rintro ⟨p, hp⟩
  have h := eval_basis b
  rw [hp, map_mul, eval_X] at h
  simp [basisVec, Ne.symm hab] at h

private lemma not_dvd_kill [DecidableEq I] (a b c : I) (hca : c ≠ a) (hcb : c ≠ b) :
    ¬ X (.inl b) ∣ kill (.inl a) (rel I) := by
  rintro ⟨p, hp⟩
  obtain ⟨q, hq⟩ := kill_dvd (.inl a) (rel I)
  rw [hp] at hq
  have h := congrArg (eval (Sum.elim (basisVec c) (basisVec c))) hq
  simp only [map_sub, map_mul, eval_X, eval_basis] at h
  simp [basisVec, Ne.symm hca, Ne.symm hcb] at h

private lemma orthogonalize [DecidableEq I] (x y : Vec I) (a : I) (ha : x a ≠ 0) :
    pairing x (fun i => y i - if i = a then pairing x y / x a else 0) = 0 := by
  unfold pairing
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [mul_div_cancel₀ _ ha, sub_self]

private lemma divides_rel (a b : I) (hab : b ≠ a) (P : MvPolynomial (I ⊕ I) ℂ)
    (h : ∀ x y : Vec I, x a ≠ 0 → pairing x y = 0 →
       eval (Sum.elim x y) P = 0) : rel I ∣ P := by
  classical
  refine div_by_change (S := I ⊕ I) (.inl a) (.inr a) (rel I) P (not_dvd_rel a b hab) ?_
  intro z hz
  let x : Vec I := fun i => z (.inl i)
  let y : Vec I := fun i => z (.inr i)
  have he : eval z (rel I) = pairing x y := by simp [rel, pairing, x, y]
  rw [he]
  refine Eq.trans ?_ (h x _ hz (orthogonalize x y a hz))
  apply congrArg (fun u => eval u P)
  funext s
  cases s <;> simp [x, y]

private lemma eval_mod {P Q : MvPolynomial (I ⊕ I) ℂ} (hd : rel I ∣ P - Q)
    (x y : Vec I) (h : pairing x y = 0) :
    eval (Sum.elim x y) P = eval (Sum.elim x y) Q := by
  obtain ⟨r, hr⟩ := hd
  have e := congrArg (eval (Sum.elim x y)) hr
  rw [map_sub, map_mul, eval_rel, h, zero_mul] at e
  exact sub_eq_zero.mp e

/- 在 a 图上的一个表达式与所有其他图上的表达式交叉相乘。 -/
private lemma compare_charts (a b : I) (hab : b ≠ a) (f : Cot I → ℂ)
    (k l : ℕ) (P Q : MvPolynomial (I ⊕ I) ℂ)
    (hp : ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0), x a ≠ 0 →
      x a ^ k * f (pt x y hx h) = eval (Sum.elim x y) P)
    (hq : ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0), x b ≠ 0 →
      x b ^ l * f (pt x y hx h) = eval (Sum.elim x y) Q) :
    rel I ∣ X (.inl b) ^ l * P - X (.inl a) ^ k * Q := by
  refine cancel_power (S := I ⊕ I) (.inl b) _ (rel I) (not_dvd_rel b a (Ne.symm hab)) 1 ?_
  apply divides_rel a b hab
  intro x y ha h
  have hx : x ≠ 0 := fun e => ha (by rw [e]; rfl)
  simp only [map_mul, map_pow, map_sub, eval_X, Sum.elim_inl, pow_one]
  by_cases hb : x b = 0
  · rw [hb, zero_mul]
  · rw [← hp x y hx h ha, ← hq x y hx h hb]
    ring

private lemma extend_section (a b c : I) (hab : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (f : Cot I → ℂ) (hf : Regular f) :
    ∃ P : MvPolynomial (I ⊕ I) ℂ, ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0),
      f (pt x y hx h) = eval (Sum.elim x y) P := by
  classical
  obtain ⟨k, P, hp⟩ := hf a
  induction k generalizing P with
  | succ k ih =>
    obtain ⟨l, Q, hq⟩ := hf b
    have hd := compare_charts a b hab f _ _ P Q hp hq
    obtain ⟨p, he⟩ := peel (S := I ⊕ I) (.inl a) (.inl b) (show Sum.inl b ≠ (Sum.inl a : I ⊕ I) by simpa using hab)
      (rel I) P Q (not_dvd_kill a b c hca hcb) k l hd
    apply ih p
    intro x y hx h ha
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, ← pow_succ', hp x y hx h ha, eval_mod he x y h, map_mul, eval_X]
    rfl
  | zero =>
    refine ⟨P, ?_⟩
    intro x y hx h
    by_cases ha : x a = 0
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      have hja : j ≠ a := fun e => hj (e.symm ▸ ha)
      obtain ⟨l, Q, hq⟩ := hf j
      have he := eval_mod (compare_charts a j hja f _ _ P Q hp hq) x y h
      simp only [map_mul, map_pow, eval_X, Sum.elim_inl, pow_zero, one_mul] at he
      exact mul_left_cancel₀ (pow_ne_zero l hj) ((hq x y hx h hj).trans he.symm)
    · simpa using hp x y hx h ha

/- 利用乘法特征的线性无关性取权零分量。只在有限个特征的线性组合上
   用到线性泛函的值。 -/
private abbrev Weight := ℂˣ →* ℂ
private abbrev Average := (ℂˣ → ℂ) →ₗ[ℂ] ℂ

private lemma weight_zero :
    ∃ L : Average, L (fun _ => 1) = 1 ∧
      ∀ w : Weight, w ≠ 1 → L w = 0 := by
  classical
  let T := Finsupp.linearCombination ℂ (fun w : Weight => (w : ℂˣ → ℂ))
  have hinj : Function.Injective T :=
    (linearIndependent_monoidHom ℂˣ ℂ).finsuppLinearCombination_injective
  obtain ⟨g, hg⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have h (w : Weight) : g (w : ℂˣ → ℂ) = Finsupp.single w 1 := by
    have h' := DFunLike.congr_fun hg (Finsupp.single w 1)
    simpa [T, Finsupp.linearCombination_single] using h'
  refine ⟨(Finsupp.lapply (1 : Weight)).comp g, ?_, ?_⟩
  · change g ((1 : Weight) : ℂˣ → ℂ) 1 = 1
    rw [h, Finsupp.single_eq_same]
  · intro w hw
    change g (w : ℂˣ → ℂ) 1 = 0
    rw [h, Finsupp.single_eq_of_ne (Ne.symm hw)]

private def character (m n : ℕ) : Weight where
  toFun t := (t : ℂ) ^ m * ((t : ℂ)⁻¹) ^ n
  map_one' := by simp
  map_mul' u v := by simp only [Units.val_mul, mul_inv, mul_pow]; ring

private lemma distinct_weight {m n : ℕ} (hne : m ≠ n) : character m n ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (Units.mk0 (2 : ℂ) (by norm_num))
  change (2 : ℂ) ^ m * (2⁻¹ : ℂ) ^ n = 1 at e
  rw [inv_pow, ← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))] at e
  have er : (2 : ℝ) ^ m = (2 : ℝ) ^ n := by exact_mod_cast e
  exact hne ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective er)

private def word (x : Vec I) (u : List I) : ℂ := (u.map x).prod

omit [Fintype I] in
private lemma word_scale (x : Vec I) (u : List I) (t : ℂ) :
    word (t • x) u = t ^ u.length * word x u := by
  induction u with
  | nil => simp [word]
  | cons a l ih =>
    change t * x a * word (t • x) l = t ^ (l.length + 1) * (x a * word x l)
    rw [ih, pow_succ]
    ring

omit [Fintype I] in
private lemma match_words (u v : List I) (h : u.length = v.length) :
    ∃ Q : MvPolynomial (I × I) ℂ, ∀ x y : Vec I,
      eval (outer x y) Q = word x u * word y v := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    exact ⟨1, by simp [hv, word]⟩
  | cons a l ih =>
    cases v with
    | nil => simp at h
    | cons b m =>
      obtain ⟨Q, hQ⟩ := ih m (by simpa using h)
      refine ⟨X (a,b) * Q, ?_⟩
      intro x y
      rw [map_mul, eval_X, hQ]
      change x a * y b * (word x l * word y m) = x a * word x l * (y b * word y m)
      ring

omit [Fintype I] in
private lemma project_poly (L : Average) (hL : ∀ w : Weight, w ≠ 1 → L w = 0)
    (P : MvPolynomial (I ⊕ I) ℂ) (u v : List I) :
    ∃ Q : MvPolynomial (I × I) ℂ, ∀ x y : Vec I,
      L (fun t : ℂˣ => eval (Sum.elim ((t : ℂ) • x) ((t : ℂ)⁻¹ • y)) P *
         (word ((t : ℂ) • x) u * word ((t : ℂ)⁻¹ • y) v)) = eval (outer x y) Q := by
  induction P using MvPolynomial.induction_on generalizing u v with
  | C c =>
    let w := character u.length v.length
    have he (x y : Vec I) :
        (fun t : ℂˣ => eval (Sum.elim ((t : ℂ) • x) ((t : ℂ)⁻¹ • y)) (C c) *
         (word ((t : ℂ) • x) u * word ((t : ℂ)⁻¹ • y) v)) =
          (c * (word x u * word y v)) • (w : ℂˣ → ℂ) := by
      funext t
      rw [eval_C, word_scale, word_scale, Pi.smul_apply, smul_eq_mul]
      simp only [w, character, MonoidHom.coe_mk, OneHom.coe_mk]
      ring
    by_cases h : u.length = v.length
    · obtain ⟨Q, hQ⟩ := match_words u v h
      refine ⟨C (c * L w) * Q, ?_⟩
      intro x y
      rw [he, map_smul, smul_eq_mul, map_mul, eval_C, hQ]
      ring
    · refine ⟨0, ?_⟩
      intro x y
      rw [he, map_smul, hL w (distinct_weight h), smul_zero, map_zero]
  | add p q ih ik =>
    obtain ⟨P, hp⟩ := ih u v
    obtain ⟨Q, hq⟩ := ik u v
    refine ⟨P + Q, ?_⟩
    intro x y
    rw [map_add, ← hp, ← hq, ← map_add]
    congr 1
    funext t
    rw [Pi.add_apply, map_add, add_mul]
  | mul_X p i ih =>
    cases i with
    | inl a =>
      obtain ⟨P, hp⟩ := ih (a :: u) v
      refine ⟨P, ?_⟩
      intro x y
      rw [← hp]
      congr 1
      funext t
      simp only [map_mul, eval_X, Sum.elim_inl, word, List.map_cons, List.prod_cons]
      ring
    | inr a =>
      obtain ⟨P, hp⟩ := ih u (a :: v)
      refine ⟨P, ?_⟩
      intro x y
      rw [← hp]
      congr 1
      funext t
      simp only [map_mul, eval_X, Sum.elim_inr, word, List.map_cons, List.prod_cons]
      ring

omit [Fintype I] in
private lemma outer_scale (x y : Vec I) (t : ℂ) (ht : t ≠ 0) :
    outer (t • x) (t⁻¹ • y) = outer x y := by
  funext ij
  simp only [outer, Pi.smul_apply, smul_eq_mul]
  field_simp

private lemma descends (f : Cot I → ℂ) (P : MvPolynomial (I ⊕ I) ℂ)
    (hp : ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0),
      f (pt x y hx h) = eval (Sum.elim x y) P) :
    ∃ Q : MvPolynomial (I × I) ℂ, ∀ p, f p = eval (μ p) Q := by
  obtain ⟨L, h1, hL⟩ := weight_zero
  obtain ⟨Q, hQ⟩ := project_poly L hL P [] []
  refine ⟨Q, ?_⟩
  rintro ⟨_, x, y, hx, h, rfl⟩
  change f (pt x y hx h) = eval (outer x y) Q
  have e (t : ℂˣ) :
      eval (Sum.elim ((t : ℂ) • x) ((t : ℂ)⁻¹ • y)) P = f (pt x y hx h) := by
    have hxt : (t : ℂ) • x ≠ 0 := smul_ne_zero t.ne_zero hx
    have ht : pairing ((t : ℂ) • x) ((t : ℂ)⁻¹ • y) = 0 := by
      change (∑ i, outer ((t : ℂ) • x) ((t : ℂ)⁻¹ • y) (i,i)) = 0
      rw [outer_scale _ _ _ t.ne_zero]
      exact h
    rw [← hp _ _ hxt ht]
    apply congrArg f
    apply Subtype.ext
    simp only [pt, span_singleton_smul_eq t.isUnit, outer_scale _ _ _ t.ne_zero]
  rw [← hQ]
  simp only [e, word, List.map_nil, List.prod_nil, mul_one]
  calc
    _ = f (pt x y hx h) * L (fun _ => 1) := by rw [h1, mul_one]
    _ = _ := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      funext t
      simp

private lemma regular_pullback (Q : MvPolynomial (I × I) ℂ) :
    Regular (fun p : Cot I => eval (μ p) Q) := by
  intro i
  let g : I × I → MvPolynomial (I ⊕ I) ℂ := fun ij => X (.inl ij.1) * X (.inr ij.2)
  refine ⟨0, bind₁ g Q, ?_⟩
  intro x y hx h _
  rw [pow_zero, one_mul, ← aeval_eq_eval, aeval_bind₁, aeval_eq_eval]
  change eval (outer x y) Q = _
  simp only [g, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
  rfl

omit [Fintype I] in
private lemma basis_ne [DecidableEq I] (a : I) : basisVec a ≠ 0 := by
  intro h
  have e := congrFun h a
  simp [basisVec] at e

private lemma cone_image (a : I) (A : Mat I) :
    (∃ p : Cot I, μ p = A) ↔ Cone A := by
  classical
  constructor
  · rintro ⟨⟨_, x, y, _, hxy, rfl⟩, rfl⟩
    refine ⟨hxy, ?_⟩
    intro i j k l
    simp only [μ, outer]
    ring
  · rintro ⟨ht, hm⟩
    by_cases h : A = 0
    · subst A
      refine ⟨pt (basisVec a) 0 (basis_ne _) (by simp [pairing]), ?_⟩
      funext ij
      simp [pt, μ, outer]
    obtain ⟨⟨i,j⟩, hij⟩ : ∃ ij, A ij ≠ 0 := Function.ne_iff.mp h
    let x : Vec I := fun k => A (k,j)
    let y : Vec I := fun k => A (i,k) / A (i,j)
    have hx : x ≠ 0 := fun e => hij (congrFun e i)
    have e : outer x y = A := by
      funext ⟨k,l⟩
      change A (k,j) * (A (i,l) / A (i,j)) = A (k,l)
      rw [← mul_div_assoc, hm k j i l, mul_div_cancel_right₀ _ hij]
    have hxy : pairing x y = 0 := by
      change (∑ k, outer x y (k,k)) = 0
      rw [e, ht]
    exact ⟨pt x y hx hxy, e⟩

private lemma nilpotent (A : Mat I) (h : Cone A) (i j : I) :
    (∑ k, A (i,k) * A (k,j)) = 0 := by
  simp_rw [fun k => h.2 i k k j]
  rw [← Finset.mul_sum, h.1, mul_zero]

private lemma affinization (a b c : I) (hab : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    Affinization I := by
  refine ⟨cone_image a, nilpotent, ?_⟩
  intro f
  constructor
  · intro hf
    obtain ⟨P, hp⟩ := extend_section a b c hab hca hcb f hf
    exact descends f P hp
  · rintro ⟨Q, hQ⟩
    rw [show f = (fun p => eval (μ p) Q) from funext hQ]
    exact regular_pullback Q

/- 点吹起在中心以外的方向唯一。用图的齐次方程验证。 -/
private lemma unique_direction {c A : Mat I} {L : Submodule ℂ (Mat I)}
    (h : InBlowup c A L) (ha : A ≠ c) : L = Submodule.span ℂ {A - c} := by
  obtain ⟨D, hd, rfl, hp⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, (A - c) i ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr ha)
  have he : D = (D i / (A - c) i) • (A - c) := by
    funext j
    let P : MvPolynomial ((I × I) ⊕ (I × I)) ℂ :=
      (X (.inl i) - C (c i)) * X (.inr j) - (X (.inl j) - C (c j)) * X (.inr i)
    have hP := hp P (by
      intro B _ _ t _
      simp only [P, map_sub, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring)
    simp only [P, map_sub, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr] at hP
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, mul_comm (D i)]
    exact sub_eq_zero.mp hP
  have ht : D i / (A - c) i ≠ 0 := by
    intro e
    rw [e, zero_smul] at he
    exact hd he
  rw [he, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht)]

private lemma fiber_image (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0) (t : ℂ) :
    μ (fiberLine x y hx h t) = t • outer x y := by
  funext ij
  simp only [μ, fiberLine, pt, outer, Pi.smul_apply, smul_eq_mul]
  ring

private lemma limit_direction (d : Cot I → Submodule ℂ (Mat I))
    (hd : ∀ p, InBlowup 0 (μ p) (d p))
    (hc : ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0) (L : Submodule ℂ (Mat I)),
      IsClosed {t : ℂ | d (fiberLine x y hx h t) = L})
    (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0) (ho : outer x y ≠ 0) :
    d (pt x 0 hx (by simp [pairing])) = Submodule.span ℂ {outer x y} := by
  let L := Submodule.span ℂ {outer x y}
  have hs : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | d (fiberLine x y hx h t) = L} := by
    intro t ht
    have ht' : t ≠ 0 := ht
    change d (fiberLine x y hx h t) = L
    rw [unique_direction (hd _) (by rw [fiber_image]; exact smul_ne_zero ht' ho),
      sub_zero, fiber_image, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht')]
  have hcl := closure_minimal hs (hc x y hx h L)
  rw [closure_compl_singleton] at hcl
  have hz : d (fiberLine x y hx h 0) = L := hcl (Set.mem_univ 0)
  simpa [fiberLine, L] using hz

private lemma separate {S : Type} {u v : S → ℂ} (i : S) (hu : u i ≠ 0) (hv : v i = 0) :
    Submodule.span ℂ {u} ≠ Submodule.span ℂ {v} := by
  intro h
  have hm : u ∈ Submodule.span ℂ {v} := h ▸ Submodule.mem_span_singleton_self u
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  apply hu
  rw [← ht, Pi.smul_apply, hv, smul_zero]

private lemma away_from_vertex (a b : I) (hab : b ≠ a) (B : Mat I) (h : B ≠ 0) :
    ¬ BlowupEmbedding B := by
  classical
  rintro ⟨d, hd, hinj, _⟩
  let z (j : I) := pt (basisVec j) 0 (basis_ne j) (by simp [pairing])
  have hz (j : I) : μ (z j) = 0 := by
    funext ij
    simp [μ, z, pt, outer]
  have he (j : I) : d (z j) = Submodule.span ℂ {(0 : Mat I) - B} := by
    rw [unique_direction (hd _) (by rw [hz]; exact Ne.symm h), hz]
  have hzab : z a = z b := hinj (by simp only [hz, he])
  have hs : Submodule.span ℂ {basisVec a} = Submodule.span ℂ {basisVec b} :=
    congrArg (fun p : Cot I => p.val.1) hzab
  exact separate a (by simp [basisVec]) (by simp [basisVec, Ne.symm hab]) hs

private lemma no_point_blowup (a b c : I) (hab : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (B : Mat I) : ¬ BlowupEmbedding B := by
  classical
  rintro ⟨d, hd, hinj, hc⟩
  by_cases h : B = 0
  · subst B
    have he (j : I) (hj : j ≠ a) :
        d (pt (basisVec a) 0 (basis_ne a) (by simp [pairing])) =
          Submodule.span ℂ {outer (basisVec a) (basisVec j)} := by
      apply limit_direction d hd hc _ _ _ (by simp [pairing, basisVec, hj])
      intro ho
      have he' := congrFun ho (a,j)
      simp [outer, basisVec] at he'
    exact separate (u := outer (basisVec a) (basisVec b))
      (v := outer (basisVec a) (basisVec c)) (a,b)
      (by simp [basisVec, outer]) (by simp [basisVec, outer, Ne.symm hcb])
      ((he b hab).symm.trans (he c hca))
  · exact away_from_vertex a b hab B h ⟨d, hd, hinj, hc⟩

/- 射影直线情形。去掉锥顶后的二重覆盖将问题化为两个变量的偶多项式。 -/
private abbrev V := Vec (Fin 2)
private abbrev M := Mat (Fin 2)
private abbrev MP := MvPolynomial (Fin 2 × Fin 2) ℂ
private abbrev VP := MvPolynomial (Fin 2) ℂ
private def rot (x : V) : V := ![-x 1, x 0]

private lemma orth (x : V) : pairing x (rot x) = 0 := by
  simp [pairing, rot, Fin.sum_univ_two]
  ring

private lemma orth_span (x y : V) (hx : x ≠ 0) (h : pairing x y = 0) :
    ∃ s : ℂ, y = s • rot x := by
  rw [pairing, Fin.sum_univ_two] at h
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro he
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact he
    rw [h0, zero_mul, zero_add] at h
    have hy := (mul_eq_zero.mp h).resolve_left h1
    refine ⟨-y 0 / x 1, ?_⟩
    funext i
    fin_cases i <;> simp [rot, h0, hy, h1]
  · refine ⟨y 1 / x 0, ?_⟩
    funext i
    fin_cases i
    · change y 0 = y 1 / x 0 * (-x 1)
      field_simp
      linear_combination h
    · exact (div_mul_cancel₀ _ h0).symm

private lemma v_scale (x : V) (t : ℂ) :
    veronese (t • x) = t ^ 2 • veronese x := by
  funext ⟨i,j⟩
  fin_cases j <;> simp [veronese, outer] <;> ring

private lemma v_ne (x : V) (hx : x ≠ 0) : veronese x ≠ 0 := by
  intro h
  apply hx
  have h0 := congrFun h (0,1)
  have h1 := congrFun h (1,0)
  simp [veronese, outer] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma v_cone (x : V) (hx : x ≠ 0) : Cone (veronese x) :=
  (cone_image 0 _).mp ⟨pt x (rot x) hx (orth x), rfl⟩

private def cover (x : V) (hx : x ≠ 0) : Cot (Fin 2) := pt x (rot x) hx (orth x)

private lemma cover_chart (f : Cot (Fin 2) → ℂ) (hf : Regular f) (i : Fin 2) :
    ∃ (k : ℕ) (p : VP), ∀ (x : V) (hx : x ≠ 0), x i ≠ 0 →
      x i ^ k * f (cover x hx) = eval x p := by
  obtain ⟨k, P, hp⟩ := hf i
  let g : Fin 2 ⊕ Fin 2 → VP := Sum.elim X ![-X 1, X 0]
  refine ⟨k, bind₁ g P, ?_⟩
  intro x hx hi
  rw [cover, hp x (rot x) hx (orth x) hi, ← aeval_eq_eval x, aeval_bind₁, aeval_eq_eval]
  have he : (fun j => aeval x (g j)) = Sum.elim x (rot x) := by
    funext j
    cases j with
    | inl j => simp [g]
    | inr j => fin_cases j <;> simp [g, rot]
  rw [he]

private lemma cover_poly (f : Cot (Fin 2) → ℂ) (hf : Regular f) :
    ∃ p : VP, ∀ (x : V) (hx : x ≠ 0), f (cover x hx) = eval x p := by
  obtain ⟨k, P, hp⟩ := cover_chart f hf 0
  obtain ⟨l, Q, hq⟩ := cover_chart f hf 1
  have cross : X 1 ^ l * P = X 0 ^ k * Q := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (X_ne_zero (1 : Fin 2) (R := ℂ))
    rw [mul_zero]
    apply off_zero 0
    intro x h0
    have hx : x ≠ 0 := fun he => h0 (congrFun he 0)
    simp only [map_mul, map_sub, map_pow, eval_X]
    by_cases h1 : x 1 = 0
    · rw [h1, zero_mul]
    rw [← hp x hx h0, ← hq x hx h1]
    ring
  have hn : ¬ (X (1 : Fin 2) : VP) ∣ X 0 ^ k := by
    intro h
    have he : (1 : Fin 2) = 0 := X_dvd_X.mp (X_prime.dvd_of_dvd_pow h)
    exact one_ne_zero he
  obtain ⟨p, he⟩ := cancel_power 1 P (X 0 ^ k) hn l ⟨Q, cross⟩
  have he' : Q = X 1 ^ l * p := by
    rw [he, mul_left_comm] at cross
    exact (mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero _)) cross).symm
  refine ⟨p, ?_⟩
  intro x hx
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact h
    have hh := hq x hx h1
    rw [he', map_mul, map_pow, eval_X] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ h1) hh
  · have hh := hp x hx h0
    rw [he, map_mul, map_pow, eval_X] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ h0) hh

private lemma even_parts (p : VP) :
    ∃ q r s : MP, ∀ x : V, eval x p = eval (veronese x) q +
      x 0 * eval (veronese x) r + x 1 * eval (veronese x) s := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, 0, by simp⟩
  | add p q ih ik =>
    obtain ⟨a,b,c,h⟩ := ih
    obtain ⟨d,e,f,g⟩ := ik
    refine ⟨a+d, b+e, c+f, ?_⟩
    intro x
    simp only [map_add, h, g]
    ring
  | mul_X p i ih =>
    obtain ⟨a,b,c,h⟩ := ih
    fin_cases i
    · refine ⟨X (0,1) * b + X (1,1) * c, a, 0, ?_⟩
      intro x
      rw [map_mul, h, eval_X, map_add, map_mul, map_mul, eval_X, eval_X, map_zero]
      simp [veronese, outer]
      ring
    · refine ⟨-(X (0,0) * b + X (1,0) * c), 0, a, ?_⟩
      intro x
      rw [map_mul, h, eval_X, map_neg, map_add, map_mul, map_mul, eval_X, eval_X, map_zero]
      simp [veronese, outer]
      ring

private lemma dense_eq {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t : ℂ, t ≠ 0 → f t = g t) (s : ℂ) : f s = g s := by
  have hs : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | f t = g t} := fun t ht => he t ht
  have hcl := closure_minimal hs (isClosed_eq hf hg)
  rw [closure_compl_singleton] at hcl
  exact hcl (Set.mem_univ s)

private lemma cover_eval (f : Cot (Fin 2) → ℂ) (hf : Regular f) :
    ∃ q : MP, ∀ (x : V) (hx : x ≠ 0), f (cover x hx) = eval (veronese x) q := by
  obtain ⟨p, hp⟩ := cover_poly f hf
  obtain ⟨q, r, s, hq⟩ := even_parts p
  refine ⟨q, ?_⟩
  intro x hx
  have hn : -x ≠ 0 := neg_ne_zero.mpr hx
  have hv : veronese (-x) = veronese x := by
    simpa using v_scale x (-1)
  have he : cover (-x) hn = cover x hx := by
    apply Subtype.ext
    change (Submodule.span ℂ {-x}, veronese (-x)) = (Submodule.span ℂ {x}, veronese x)
    rw [hv]
    have hs := span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℂ) ≠ 0)) x
    rw [neg_one_smul] at hs
    rw [hs]
  have h1 := (hp x hx).trans (hq x)
  have h2 := (hp (-x) hn).trans (hq (-x))
  simp only [he, hv, Pi.neg_apply] at h2
  linear_combination h1 / 2 + h2 / 2

private lemma line_affinization : Affinization (Fin 2) := by
  refine ⟨cone_image 0, nilpotent, ?_⟩
  intro f
  constructor
  · intro hf
    obtain ⟨q, hq⟩ := cover_eval f hf
    refine ⟨q, ?_⟩
    rintro ⟨_, x, y, hx, h, rfl⟩
    obtain ⟨s, rfl⟩ := orth_span x y hx h
    change f (fiberLine x (rot x) hx (orth x) s) =
      eval (μ (fiberLine x (rot x) hx (orth x) s)) q
    rw [fiber_image]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨k, P, hp⟩ := hf i
    let u : ℂ → (Fin 2 ⊕ Fin 2 → ℂ) := fun t => Sum.elim x (t • rot x)
    have hu : Continuous u := by
      apply continuous_pi
      intro j
      cases j <;> simp only [u, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> fun_prop
    have hval (t : ℂ) : x i ^ k * f (fiberLine x (rot x) hx (orth x) t) = eval (u t) P :=
      hp x _ hx _ hi
    apply mul_left_cancel₀ (pow_ne_zero k hi)
    rw [hval]
    refine dense_eq (f := fun t => eval (u t) P)
      (g := fun t => x i ^ k * eval (t • veronese x) q)
      ((MvPolynomial.continuous_eval P).comp hu)
      (continuous_const.mul ((MvPolynomial.continuous_eval q).comp
        (continuous_id.smul continuous_const))) ?_ s
    intro t ht
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
    have hw : w ≠ 0 := fun e => ht (by simp [e])
    have hwx := smul_ne_zero hw hx
    have he : fiberLine x (rot x) hx (orth x) (w ^ 2) = cover (w • x) hwx := by
      apply Subtype.ext
      apply Prod.ext
      · exact (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hw) x).symm
      · exact (fiber_image x (rot x) hx (orth x) (w ^ 2)).trans (v_scale x w).symm
    rw [← hval, he, hq, v_scale]
  · rintro ⟨Q, hQ⟩
    rw [show f = (fun p => eval (μ p) Q) from funext hQ]
    exact regular_pullback Q

/- 原点吹起就是射影化锥上的重言线丛。 -/
private lemma cone_smul (D : Mat I) (hD : Cone D) (t : ℂ) : Cone (t • D) := by
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hD.1, mul_zero]
  · intro i j k l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination t ^ 2 * hD.2 i j k l

private lemma vertex_graph (A : Mat I) (L : Submodule ℂ (Mat I)) :
    InBlowup 0 A L ↔ ∃ D : Mat I, D ≠ 0 ∧ Cone D ∧ L = Submodule.span ℂ {D} ∧ A ∈ L := by
  constructor
  · intro h
    have hm : A ∈ L := by
      by_cases ha : A = 0
      · rw [ha]
        exact zero_mem _
      rw [unique_direction h ha, sub_zero]
      exact mem_span_singleton_self _
    obtain ⟨D, hd, he, hp⟩ := h
    refine ⟨D, hd, ?_, he, hm⟩
    constructor
    · have ht := hp (∑ i, X (.inr (i,i))) (by
        intro B hB _ t _
        simpa only [sub_zero, map_sum, eval_X, Sum.elim_inr] using
          (show (∑ i, (t • B) (i,i)) = 0 from (cone_smul B hB t).1))
      simpa only [map_sum, eval_X, Sum.elim_inr] using ht
    · intro i j k l
      have hm' := hp (X (.inr (i,j)) * X (.inr (k,l)) - X (.inr (i,l)) * X (.inr (k,j))) (by
        intro B hB _ t _
        simp only [sub_zero, map_sub, map_mul, eval_X, Sum.elim_inr]
        exact sub_eq_zero.mpr ((cone_smul B hB t).2 i j k l))
      simpa only [map_sub, map_mul, eval_X, Sum.elim_inr, sub_eq_zero] using hm'
  · rintro ⟨D, hd, hD, rfl, hA⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hA
    refine ⟨D, hd, rfl, ?_⟩
    intro P hp
    have hu : Continuous (fun t : ℂ => Sum.elim (t • D) D) := by
      apply continuous_pi
      intro j
      cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> fun_prop
    refine dense_eq (f := fun t => eval (Sum.elim (t • D) D) P) (g := fun _ => 0)
      ((MvPolynomial.continuous_eval P).comp hu) continuous_const ?_ s
    intro t ht
    have he := hp (t • D) (cone_smul D hD t) (smul_ne_zero ht hd) t⁻¹ (inv_ne_zero ht)
    rwa [sub_zero, inv_smul_smul₀ ht] at he

private def direction (p : Cot (Fin 2)) : Submodule ℂ M :=
  Submodule.span ℂ {veronese p.property.choose}

private lemma direction_eq (p : Cot (Fin 2)) (x : V) (hx : p.val.1 = Submodule.span ℂ {x}) :
    direction p = Submodule.span ℂ {veronese x} := by
  obtain ⟨y, _, _, he⟩ := p.property.choose_spec
  have h : Submodule.span ℂ {p.property.choose} = Submodule.span ℂ {x} :=
    (congrArg Prod.fst he).symm.trans hx
  obtain ⟨t, ht⟩ := Submodule.span_singleton_eq_span_singleton.mp h
  change (t : ℂ) • p.property.choose = x at ht
  rw [← ht, v_scale, span_singleton_smul_eq (t.isUnit.pow 2)]
  rfl

private lemma point_mem (p : Cot (Fin 2)) : InBlowup 0 (μ p) (direction p) := by
  rcases p with ⟨_,x,y,hx,h,rfl⟩
  change InBlowup 0 (μ (pt x y hx h)) (direction (pt x y hx h))
  rw [direction_eq _ x rfl, vertex_graph]
  refine ⟨veronese x, v_ne x hx, v_cone x hx, rfl, ?_⟩
  obtain ⟨s, hy⟩ := orth_span x y hx h
  apply Submodule.mem_span_singleton.mpr
  refine ⟨s, ?_⟩
  change s • veronese x = outer x y
  rw [hy]
  exact (fiber_image x (rot x) hx (orth x) s).symm

private def forward (p : Cot (Fin 2)) : VertexBlowup :=
  ⟨(μ p, direction p), point_mem p⟩

private lemma by_column (p : Cot (Fin 2)) (D : M) (hD : direction p = Submodule.span ℂ {D})
    (j : Fin 2) (hj : (fun i => D (i,j)) ≠ 0) :
    p.val.1 = Submodule.span ℂ {fun i => D (i,j)} := by
  rcases p with ⟨_,x,y,hx,h,rfl⟩
  change direction (pt x y hx h) = Submodule.span ℂ {D} at hD
  rw [direction_eq (pt x y hx h) x rfl] at hD
  have hmem : D ∈ Submodule.span ℂ {veronese x} := by rw [hD]; exact mem_span_singleton_self _
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  have he : (fun i => D (i,j)) = (s * rot x j) • x := by
    rw [← hs]
    funext i
    change s * (x i * rot x j) = s * rot x j * x i
    ring
  have ht : s * rot x j ≠ 0 := by
    intro e
    rw [e, zero_smul] at he
    exact hj he
  rw [he, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht)]

private lemma forward_inj : Function.Injective forward := by
  intro p q h
  have hdir : direction p = direction q := congrArg (fun b : VertexBlowup => b.val.2) h
  have hμ : μ p = μ q := congrArg (fun b : VertexBlowup => b.val.1) h
  obtain ⟨D, hd, he, _⟩ := point_mem p
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ ij, D ij ≠ 0 := Function.ne_iff.mp hd
  have hj : (fun i => D (i,j)) ≠ 0 := fun e => hij (congrFun e i)
  apply Subtype.ext
  exact Prod.ext ((by_column p D he j hj).trans
    (by_column q D (hdir.symm.trans he) j hj).symm) hμ

private lemma forward_surj : Function.Surjective forward := by
  rintro ⟨⟨A,L⟩, h⟩
  obtain ⟨D, hd, hD, hL, hA⟩ := (vertex_graph A L).mp h
  obtain ⟨⟨_, x, y, hx, hxy, rfl⟩, he⟩ := (cone_image 0 D).mpr hD
  change outer x y = D at he
  obtain ⟨t, ht⟩ := orth_span x y hx hxy
  have he' : t • veronese x = D := by
    rw [ht] at he
    exact (fiber_image x (rot x) hx (orth x) t).symm.trans he
  have ht' : t ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he'
    exact hd he'.symm
  have hline : L = Submodule.span ℂ {veronese x} := by
    rw [hL, ← he', span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht')]
  rw [hline] at hA
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hA
  refine ⟨fiberLine x (rot x) hx (orth x) s, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact (fiber_image x (rot x) hx (orth x) s).trans hs
  · exact (direction_eq _ x rfl).trans hline.symm

private lemma line_iso : LineIsomorphism := by
  let e := Equiv.ofBijective forward ⟨forward_inj, forward_surj⟩
  refine ⟨e, fun _ => rfl, fun x y hx h => direction_eq (pt x y hx h) x rfl, ?_⟩
  intro q D h j hj
  apply by_column (e.symm q) D _ j hj
  change (e (e.symm q)).val.2 = _
  rw [e.apply_symm_apply, h]

/- 零维时仿射锥只有原点，去掉中心后图为空。 -/
private lemma cone_point {A : Mat (Fin 1)} (h : Cone A) : A = 0 := by
  funext ⟨i,j⟩
  have ht := h.1
  fin_cases i
  fin_cases j
  simpa using ht

private lemma cot_point (p q : Cot (Fin 1)) : p = q := by
  have hμ (r : Cot (Fin 1)) : μ r = 0 := cone_point ((cone_image 0 _).mp ⟨r,rfl⟩)
  have hl (r : Cot (Fin 1)) : r.val.1 = ⊤ := by
    rcases r with ⟨_, x, y, hx, h, rfl⟩
    change Submodule.span ℂ {x} = ⊤
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      funext i
      fin_cases i
      exact h0
    apply eq_top_iff.mpr
    intro v _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v 0 / x 0, ?_⟩
    funext i
    fin_cases i
    exact div_mul_cancel₀ _ hx0
  apply Subtype.ext
  exact Prod.ext ((hl p).trans (hl q).symm) ((hμ p).trans (hμ q).symm)

private lemma affine_point : Affinization (Fin 1) := by
  refine ⟨cone_image 0, nilpotent, ?_⟩
  intro f
  constructor
  · intro _
    let p : Cot (Fin 1) := pt (basisVec 0) 0 (basis_ne 0) (by simp [pairing])
    exact ⟨C (f p), fun r => by rw [eval_C, cot_point r p]⟩
  · rintro ⟨Q, hQ⟩
    rw [show f = (fun p => eval (μ p) Q) from funext hQ]
    exact regular_pullback Q

private lemma empty_point_blowup (B : Mat (Fin 1)) (h : Cone B) : ¬ BlowupEmbedding B := by
  rw [cone_point h]
  rintro ⟨d, hd, _⟩
  let p : Cot (Fin 1) := pt (basisVec 0) 0 (basis_ne 0) (by simp [pairing])
  obtain ⟨D, hne, hD, _⟩ := (vertex_graph _ _).mp (hd p)
  exact hne (cone_point hD)

private lemma line_embedding : BlowupEmbedding (0 : M) := by
  refine ⟨direction, point_mem, ?_, ?_⟩
  · intro p q h
    exact forward_inj (Subtype.ext h)
  · intro x y hx h L
    have he (t : ℂ) : direction (fiberLine x y hx h t) = Submodule.span ℂ {veronese x} :=
      direction_eq _ x rfl
    by_cases hL : Submodule.span ℂ {veronese x} = L
    · simp [he, hL]
    · simp [he, hL]

/- 由满射确定核，由正则函数的坐标图判据确定像。 -/
private def pull (I : Type) [Fintype I] : MvPolynomial (I × I) ℂ →ₐ[ℂ] (Cot I → ℂ) :=
  aeval (fun ij p => μ p ij)

private lemma pull_eval (Q : MvPolynomial (I × I) ℂ) (p : Cot I) :
    pull I Q p = eval (μ p) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add a b ih ik => rw [map_add, Pi.add_apply, ih, ik, map_add]
  | mul_X a i ih =>
    rw [map_mul, Pi.mul_apply, ih, map_mul, eval_X]
    simp [pull]

private lemma pull_range (ha : Affinization I) (f : Cot I → ℂ) :
    f ∈ (pull I).range ↔ Regular f := by
  rw [ha.2.2]
  change (∃ Q, pull I Q = f) ↔ _
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨Q, pull_eval Q⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    funext p
    rw [pull_eval, hQ]

private lemma coordinate_iso (ha : Affinization I) : CoordinateRingIso I := by
  have hk : coneIdeal I = RingHom.ker (pull I) := by
    ext Q
    rw [coneIdeal, mem_vanishingIdeal_iff, RingHom.mem_ker]
    constructor
    · intro h
      funext p
      rw [pull_eval]
      have hh := h (μ p) ((ha.1 _).mp ⟨p,rfl⟩)
      rwa [aeval_eq_eval] at hh
    · intro h A hA
      obtain ⟨p, rfl⟩ := (ha.1 A).mpr hA
      rw [aeval_eq_eval, ← pull_eval, h]
      rfl
  have hkr := hk.trans (AlgHom.ker_rangeRestrict (pull I)).symm
  refine ⟨(pull I).range, pull_range ha, (Ideal.quotientEquivAlgOfEq ℂ hkr).trans
    (Ideal.quotientKerAlgEquivOfSurjective (pull I).rangeRestrict_surjective), ?_⟩
  intro Q p
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact pull_eval Q p

private lemma all_affine : ∀ n : ℕ, Affinization (Fin (n+1)) := by
  rintro (_ | _ | n)
  · exact affine_point
  · exact line_affinization
  · let a : Fin (n+2+1) := ⟨0, by omega⟩
    let b : Fin (n+2+1) := ⟨1, by omega⟩
    let c : Fin (n+2+1) := ⟨2, by omega⟩
    exact affinization a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c])

end
end OMA.ProjectiveCotangent

open OMA.ProjectiveCotangent

theorem OMA.solution : type_of% @OMA.S_mo_104179_c2.main := by
  refine ⟨fun n => ⟨all_affine n, coordinate_iso (all_affine n)⟩,
    fun _ => vertex_graph, line_iso, ?_⟩
  rintro (_ | _ | n) B hB
  · simp [empty_point_blowup B hB]
  · constructor
    · intro he
      exact ⟨rfl, Classical.byContradiction fun hn =>
        away_from_vertex 0 1 (by decide) B hn he⟩
    · rintro ⟨_, rfl⟩
      exact line_embedding
  · let a : Fin (n+2+1) := ⟨0, by omega⟩
    let b : Fin (n+2+1) := ⟨1, by omega⟩
    let c : Fin (n+2+1) := ⟨2, by omega⟩
    have hn : ¬ BlowupEmbedding B :=
      no_point_blowup a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c]) B
    simp [hn]
