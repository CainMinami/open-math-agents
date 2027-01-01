import OMAStatements.S_mo_197787_c2

/-!
固定 k=1 和 d=2。对任意 t≥2，取 n=t+2，在 ℙ¹ × ℙ¹ 上作双覆盖
z² = x₀^(2n) - x₁^(2n)，线丛取 O(1,1) 的拉回。
用第二因子的微分 y₀dy₁ - y₁dy₀ 构造 Čech 余循环。在 y=(1,0)
取 dy₁ 分量，再取关于 z 的奇部，若它是余边界，便会有多项式
A,B 满足 B(1/x) - x² A(x) = x。清除分母后比较系数得到矛盾。
-/

open OMA.S_mo_197787_c2 Polynomial

namespace MO197787

noncomputable section

abbrev Plane := V 2 2
abbrev Point := P 2 2
abbrev Idx := Chart 2 2

def segment (p q : Plane) (r : ℂ) : Plane :=
  (fun i => (1-r) * p.1 i + r * q.1 i, fun i => (1-r) * p.2 i + r * q.2 i)

lemma onLine (p q : Plane) {f df} (h : @Jet 2 2 f df) :
    ∃ A : ℂ[X], ∀ r, eval r A = f (segment p q r) := by
  induction h with
  | const c => exact ⟨C c, by simp⟩
  | x i => exact ⟨(1-X)*C (p.1 i) + X*C (q.1 i), by intro r; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, segment]⟩
  | y i => exact ⟨(1-X)*C (p.2 i) + X*C (q.2 i), by intro r; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, segment]⟩
  | add _ _ ih jh =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := jh
    exact ⟨A+B, by simp [hA, hB]⟩
  | sub _ _ ih jh =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := jh
    exact ⟨A-B, by simp [hA, hB]⟩
  | mul _ _ ih jh =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := jh
    exact ⟨A*B, by simp [hA, hB]⟩
  | pow l _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A^l, by simp [hA]⟩

lemma irreducibleCone (f g : Plane → ℂ) (df dg) (hf : Jet f df) (hg : Jet g dg)
    (h : ∀ p, cone p → f p * g p = 0) :
    (∀ p, cone p → f p = 0) ∨ ∀ p, cone p → g p = 0 := by
  by_contra! bad
  obtain ⟨⟨p, hp, hfp⟩, ⟨q, hq, hgq⟩⟩ := bad
  obtain ⟨i, hi⟩ := hp.1
  obtain ⟨j, hj⟩ := hp.2
  obtain ⟨A, hA⟩ := onLine p q (hf.mul ((Jet.x i).mul (Jet.y j)))
  obtain ⟨B, hB⟩ := onLine p q hg
  have hab : A * B = 0 := by
    apply Polynomial.funext
    intro r
    rw [eval_mul, hA, hB, eval_zero]
    by_cases hx : (segment p q r).1 i = 0
    · simp [hx]
    by_cases hy : (segment p q r).2 j = 0
    · simp [hy]
    rw [mul_right_comm, h _ ⟨⟨i,hx⟩,⟨j,hy⟩⟩, zero_mul]
  rcases mul_eq_zero.mp hab with ha | hb
  · have ha0 := hA 0
    have hp0 : segment p q 0 = p := by ext <;> simp [segment]
    rw [ha, eval_zero, hp0] at ha0
    exact mul_ne_zero hfp (mul_ne_zero hi hj) ha0.symm
  · have hb1 := hB 1
    have hq1 : segment p q 1 = q := by ext <;> simp [segment]
    rw [hb, eval_zero, hq1] at hb1
    exact hgq hb1.symm

def surface (n : ℕ) : Model 2 2 where
  Y := cone
  T := fun _ _ => True
  n := n
  m := 2
  F := fun p => p.1 0 ^ (n*2) - p.1 1 ^ (n*2)
  D := fun p v => ((n*2 : ℕ) : ℂ) * p.1 0 ^ (n*2-1) * v.1 0 -
    ((n*2 : ℕ) : ℂ) * p.1 1 ^ (n*2-1) * v.1 1
  w := fun r s => r * s

lemma surfaceValid (n : ℕ) (hn : 0 < n) : Valid (surface n) 2 where
  inside := fun _ h => h
  stable := by
    rintro p ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ r s hr hs
    exact ⟨⟨i, mul_ne_zero hr hi⟩, ⟨j, mul_ne_zero hs hj⟩⟩
  closed := fun _ h hn' => (hn' h).elim
  irreducible := irreducibleCone
  smooth := by
    intro p _
    refine ⟨0, fun _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0,
      rfl, Jet.const 1, one_ne_zero, fun j => Fin.elim0 j, ?_, ?_, ?_⟩
    · exact fun _ h _ => ⟨fun _ j => Fin.elim0 j, fun _ => h⟩
    · exact fun _ => ⟨0, Subsingleton.elim _ _⟩
    · exact fun _ => ⟨fun _ j => Fin.elim0 j, fun _ => trivial⟩
  pos := ⟨hn, by change 0 < 2; decide⟩
  equation := (Jet.pow (n*2) (Jet.x 0)).sub (Jet.pow (n*2) (Jet.x 1))
  homog := by
    intro p _ r s _ _
    simp only [surface, act, mul_pow, mul_sub]
  zero := by
    refine ⟨(fun _ => 1, fun _ => 1), ⟨⟨0, one_ne_zero⟩, ⟨0, one_ne_zero⟩⟩, ?_⟩
    simp [surface]
  transverse := by
    intro _ p hp _
    obtain ⟨i, hi⟩ := hp.1
    have hN : ((n*2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    fin_cases i
    · refine ⟨(![1,0], 0), trivial, ?_⟩
      change p.1 0 ≠ 0 at hi
      simp only [surface, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, sub_zero]
      exact mul_ne_zero hN (pow_ne_zero _ hi)
    · refine ⟨(![0,1], 0), trivial, ?_⟩
      change p.1 1 ≠ 0 at hi
      simp only [surface, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, zero_sub, neg_ne_zero]
      exact mul_ne_zero hN (pow_ne_zero _ hi)
  ample := by
    have reg : BaseRegular (surface n) (fun _ => 1) :=
      fun _ => ⟨_, Reg.const 1, fun _ _ _ => rfl⟩
    refine ⟨⟨1, 1, by simp [surface]⟩, 1, fun _ => 1, by decide, reg, ?_,
      fun _ _ => one_ne_zero, ?_⟩
    · simpa only [inv_one] using reg
    · simp [surface]

lemma regPow {I : List Idx} {f} (h : Reg I f) (l : ℕ) :
    Reg I (fun p v => f p v ^ l) := by
  induction l with
  | zero => simp only [pow_zero]; exact Reg.const 1
  | succ l ih => simp only [pow_succ]; exact ih.mul h

def flag (i : Idx) : ℂ := if i.1 = 0 then 0 else 1

def form (l : ℕ) (p v : Point) : ℂ :=
  p.2 * (p.1.1 0)⁻¹ * (p.1.1 1)⁻¹ * p.1.2 0 ^ l *
    (p.1.2 0 * v.1.2 1 - p.1.2 1 * v.1.2 0)

def coc (l : ℕ) : Cochain 2 2
  | [i,j], p, v => (flag j - flag i) * form l p v
  | _, _, _ => 0

lemma regForm {I : List Idx} (l : ℕ) (i j : Idx) (hi : i ∈ I) (hj : j ∈ I)
    (hi0 : i.1 = 0) (hj1 : j.1 = 1) : Reg I (form l) := by
  have u := Reg.ix i hi
  have w := Reg.ix j hj
  rw [hi0] at u
  rw [hj1] at w
  exact ((((Reg.z.mul u).mul w).mul (regPow (Reg.y 0) l)).mul
    (((Reg.y 0).mul (Reg.dy 1)).sub ((Reg.y 1).mul (Reg.dy 0))))

lemma regCoc (l : ℕ) (i j : Idx) : Reg [i,j] (coc l [i,j]) := by
  by_cases he : i.1 = j.1
  · have ef : flag i = flag j := by simp [flag, he]
    have ez : coc l [i,j] = fun _ _ => 0 := by funext p v; simp [coc, ef]
    rw [ez]
    exact Reg.const 0
  have h : Reg [i,j] (form l) := by
    by_cases hi : i.1 = 0
    · exact regForm l i j (by simp) (by simp) hi (by omega)
    · exact regForm l j i (by simp) (by simp) (by omega) (by omega)
  exact (Reg.const (flag j - flag i)).mul h

lemma sectionsCoc (l : ℕ) : Sections (surface (l+2+2)) 1 (l+2) 2 (coc l) := by
  intro I hI
  match I with
  | [i,j] =>
    refine ⟨⟨_, regCoc l i j, fun _ _ _ => rfl⟩, ?_⟩
    intro p v _
    refine ⟨?_, ?_, ?_⟩
    · intro u
      simp only [coc, form, Prod.smul_fst, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
      ring
    · intro r s
      simp only [coc, form, vertical, act, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · intro r s hr _
      simp only [surface, coc, form, liftAct, act, mul_inv, mul_pow, pow_add]
      field_simp
  | [] | [_] | _ :: _ :: _ :: _ => simp at hI

lemma closedCoc (l : ℕ) (I : List Idx) (hI : I.length = 3) (p v : Point) :
    delta (coc l) I p v = 0 := by
  match I with
  | [i,j,k] =>
    simp [delta, Finset.sum_range_succ, List.eraseIdx, coc]
    ring
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at hI

/- 在第二因子固定 y=(1,0)，切向量取 ∂/∂y₁。 -/
def baseY : Fin 2 → ℂ := ![1,0]
def vec : Point := ((0, ![0,1]), 0)
def loc (i : Fin 2) (x z : ℂ) : Point :=
  ((fun j => if j = i then 1 else x, baseY), z)

def chart (i : Fin 2) : Idx := (i,0)

lemma restrictReg {i : Fin 2} {f} (h : Reg [chart i] f) (R : ℂ[X]) :
    ∃ A B : ℂ[X], ∀ x z : ℂ, z^2 = eval x R →
      f (loc i x z) vec = eval x A + eval x B * z := by
  induction h with
  | const c => exact ⟨C c, 0, by simp⟩
  | x j =>
    by_cases hj : j = i
    · exact ⟨1, 0, by simp [loc, hj]⟩
    · exact ⟨X, 0, by simp [loc, hj]⟩
  | y j => exact ⟨C (baseY j), 0, by simp [loc]⟩
  | z => exact ⟨0, 1, by simp [loc]⟩
  | dx j => exact ⟨C (vec.1.1 j), 0, by simp⟩
  | dy j => exact ⟨C (vec.1.2 j), 0, by simp⟩
  | dz => exact ⟨C vec.2, 0, by simp⟩
  | ix j hj =>
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨1, 0, by simp [chart, loc]⟩
  | iy j hj =>
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨1, 0, by simp [chart, loc, baseY]⟩
  | add _ _ ih jh =>
    obtain ⟨A, B, hA⟩ := ih
    obtain ⟨U, W, hU⟩ := jh
    refine ⟨A+U, B+W, ?_⟩
    intro x z hz
    simp only [hA _ _ hz, hU _ _ hz, eval_add]
    ring
  | sub _ _ ih jh =>
    obtain ⟨A, B, hA⟩ := ih
    obtain ⟨U, W, hU⟩ := jh
    refine ⟨A-U, B-W, ?_⟩
    intro x z hz
    simp only [hA _ _ hz, hU _ _ hz, eval_sub]
    ring
  | mul _ _ ih jh =>
    obtain ⟨A, B, hA⟩ := ih
    obtain ⟨U, W, hU⟩ := jh
    refine ⟨A*U+B*W*R, A*W+B*U, ?_⟩
    intro x z hz
    simp only [hA _ _ hz, hU _ _ hz, eval_add, eval_mul, ← hz]
    ring

def branchPoly (n : ℕ) (i : Fin 2) : ℂ[X] :=
  if i = 0 then 1 - X ^ (n*2) else X ^ (n*2) - 1

lemma domLoc (n : ℕ) (i : Fin 2) (x z : ℂ) (hz : z^2 = eval x (branchPoly n i)) :
    Domain (surface n) [chart i] (loc i x z) vec := by
  have hx : (loc i x z).1.1 i ≠ 0 := by simp [loc]
  have hy : (loc i x z).1.2 0 ≠ 0 := by simp [loc, baseY]
  refine ⟨⟨⟨i,hx⟩, ⟨0,hy⟩⟩, ?_, ?_, trivial, ?_⟩
  · fin_cases i <;> simpa [surface, loc, branchPoly] using hz
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨hx, hy⟩
  · simp [vec, surface]

lemma domEdge (n : ℕ) (x z : ℂ) (hx : x ≠ 0) (hz : z^2 = 1 - x^(n*2)) :
    Domain (surface n) [chart 0,chart 1] (loc 0 x z) vec := by
  obtain ⟨hY, he, _, ht, hd⟩ := domLoc n 0 x z (by simpa [branchPoly] using hz)
  refine ⟨hY, he, ?_, ht, hd⟩
  simp [OnChart, chart, loc, baseY, hx]

lemma localExpansion {n t : ℕ} {b : Cochain 2 2} (hb : Sections (surface n) 1 t 1 b)
    (i : Fin 2) : ∃ A B : ℂ[X], ∀ x z : ℂ, z^2 = eval x (branchPoly n i) →
      b [chart i] (loc i x z) vec = eval x A + eval x B * z := by
  obtain ⟨f, hf, he⟩ := (hb [chart i] rfl).1
  obtain ⟨A, B, h⟩ := restrictReg hf (branchPoly n i)
  exact ⟨A, B, fun x z hz => (he _ _ (domLoc n i x z hz)).trans (h x z hz)⟩

lemma changeChart (n : ℕ) {x z : ℂ} (hx : x ≠ 0) (hz : z^2 = 1 - x^(n*2)) :
    (z / x^n)^2 = eval x⁻¹ (branchPoly n 1) := by
  simp only [branchPoly, one_ne_zero, ↓reduceIte, eval_sub, eval_pow, eval_X, eval_one,
    div_pow, ← pow_mul, inv_pow, hz]
  field_simp

lemma scalePoint (n : ℕ) (x z : ℂ) (hx : x ≠ 0) :
    liftAct n x 1 (loc 1 x⁻¹ (z / x^n)) = loc 0 x z := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      fin_cases i <;> simp [liftAct, loc, act, hx]
    · funext i
      simp [liftAct, loc, act]
  · simp only [liftAct, loc]
    field_simp

lemma scaleVec (n : ℕ) (x : ℂ) : liftAct n x 1 vec = vec := by
  simp [liftAct, act, vec, funext_iff]

lemma edgeValue {l : ℕ} {b : Cochain 2 2}
    (hb : Sections (surface (l+2+2)) 1 (l+2) 1 b)
    (he : ∀ I, I.length = 2 → ∀ p v, Domain (surface (l+2+2)) I p v →
      delta b I p v = coc l I p v)
    (x z : ℂ) (hx : x ≠ 0) (hz : z^2 = 1 - x^((l+2+2)*2)) :
    x^(l+2) * b [chart 1] (loc 1 x⁻¹ (z / x^(l+2+2))) vec -
      b [chart 0] (loc 0 x z) vec = z * x⁻¹ := by
  have hh := (hb [chart 1] rfl).2 _ _ (domLoc _ _ _ _ (changeChart _ hx hz)) |>.2.2
    x 1 hx one_ne_zero
  simp only [surface, scalePoint _ x z hx, scaleVec, mul_one] at hh
  rw [← hh]
  have h := he _ rfl _ _ (domEdge _ x z hx hz)
  have hc : coc l [chart 0, chart 1] (loc 0 x z) vec = z * x⁻¹ := by
    simp [coc, form, loc, flag, chart, vec, baseY]
  rw [hc] at h
  simpa [delta, Finset.sum_range_succ, List.eraseIdx, sub_eq_add_neg] using h

lemma oddPart {t : ℕ} {x z a b c d : ℂ} (hx : x ≠ 0) (hz : z ≠ 0)
    (hp : x^t * (c + d * (z / x^(t+2))) - (a + b*z) = z*x⁻¹)
    (hm : x^t * (c + d * (-z / x^(t+2))) - (a + b*(-z)) = -z*x⁻¹) :
    d = b*x^2 + x := by
  rw [pow_add] at hp hm
  field_simp at hp hm
  apply mul_left_cancel₀ hz
  linear_combination (hp - hm) / 2

lemma reverseEval (B : ℂ[X]) (x : ℂ) (hx : x ≠ 0) :
    eval x B.reverse = eval x⁻¹ B * x ^ B.natDegree := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ B
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at h
  rw [← h]
  field_simp

/-- 乘上 x(1-x^N) 后等式在分支点和原点也成立，再在多项式环中消去该因子。 -/
lemma noLaurent (A B : ℂ[X]) (N : ℕ) (hN : 0 < N)
    (h : ∀ x : ℂ, x ≠ 0 → 1 - x^N ≠ 0 → eval x⁻¹ B = eval x A * x^2 + x) : False := by
  have hfac : (1 - X^N : ℂ[X]) ≠ 0 := by
    intro he
    have hz := congrArg (eval (0 : ℂ)) he
    simp [zero_pow hN.ne'] at hz
  have he : B.reverse = (A*X^2 + X) * X^B.natDegree := by
    apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℂ)) hfac)
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_sub, eval_one, eval_add, eval_X, eval_pow]
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : 1 - x^N = 0
    · simp [hy]
    rw [reverseEval B x hx, h x hx hy]
  have hd : B.reverse.natDegree < 1 + B.natDegree :=
    lt_of_le_of_lt B.reverse_natDegree_le (by omega)
  have hc := coeff_eq_zero_of_natDegree_lt hd
  rw [he, coeff_mul_X_pow, coeff_add, coeff_mul_X_pow'] at hc
  norm_num at hc

lemma nonvanishing (l : ℕ) : ¬ Vanishes (surface (l+2+2)) 1 (l+2) 1 := by
  intro hv
  obtain ⟨b, hb, he⟩ := hv (coc l) (sectionsCoc l) (fun I hI p v _ => closedCoc l I hI p v)
  obtain ⟨a, A, hA⟩ := localExpansion hb 0
  obtain ⟨c, B, hB⟩ := localExpansion hb 1
  apply noLaurent A B ((l+2+2)*2) (by omega)
  intro x hx hy
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 - x^((l+2+2)*2)) (n := 2) (by decide)
  have hzne : z ≠ 0 := by
    intro hz0
    apply hy
    rw [← hz, hz0]
    norm_num
  have eqn (u : ℂ) (hu : u^2 = 1 - x^((l+2+2)*2)) :
      x^(l+2) * (eval x⁻¹ c + eval x⁻¹ B * (u / x^(l+2+2))) -
        (eval x a + eval x A * u) = u * x⁻¹ := by
    have h := edgeValue hb he x u hx hu
    rw [hA _ _ (by simpa [branchPoly] using hu), hB _ _ (changeChart _ hx hu)] at h
    exact h
  exact oddPart hx hzne (eqn z hz) (eqn (-z) (by simpa using hz))

end

end MO197787

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787_c2.main) := by
  rintro ⟨B, hB⟩
  let l := B 1 2
  exact MO197787.nonvanishing l
    (hB 1 2 le_rfl 2 2 _ (MO197787.surfaceValid (l+2+2) (by omega))
      (l+2) (Nat.le_add_right _ _) 1 (by decide))
