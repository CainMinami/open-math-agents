import OMAStatements.S_mo_54589_c2

open OMA.S_mo_54589_c2
noncomputable section
namespace SphereProof

variable {n k : ℕ}

/- 把每个球面点送到各投影值对应的形式基向量之和。 -/
private def atom (p : Fin n → Sphere k → ℝ) (x : Sphere k) : (Fin n × ℝ) →₀ ℝ :=
  ∑ i, Finsupp.single (i, p i x) 1

private lemma balanced_iff (p : Fin n → Sphere k → ℝ) (w : Sphere k →₀ ℝ) :
    Balanced p w ↔ Finsupp.linearCombination ℝ (atom p) w = 0 := by
  classical
  have ev (j : Fin n) (t : ℝ) :
      Finsupp.linearCombination ℝ (atom p) w (j,t) =
        ∑ x ∈ w.support, if p j x = t then w x else 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [atom, Finsupp.single_apply, Prod.mk.injEq, ite_and]
  constructor
  · intro h
    ext ⟨j,t⟩
    exact (ev j t).trans (h j t)
  · intro h j t
    rw [← ev, h, Finsupp.zero_apply]

private lemma criterion (p : Fin n → Sphere k → ℝ) (H : Sphere k → ℝ) :
    (∃ g : Fin n → ℝ → ℝ, ∀ x, H x = ∑ i, g i (p i x)) ↔
    ∀ w : Sphere k →₀ ℝ, Balanced p w → ∑ x ∈ w.support, w x * H x = 0 := by
  classical
  let A := Finsupp.linearCombination ℝ (atom p)
  let B := Finsupp.linearCombination ℝ H
  constructor
  · rintro ⟨g,hg⟩ w hw
    let L := Finsupp.linearCombination ℝ (fun z : Fin n × ℝ => g z.1 z.2)
    have ha (x : Sphere k) : L (atom p x) = H x := by
      rw [hg, atom, map_sum]
      simp [L, Finsupp.linearCombination_single]
    have hw' : A w = 0 := (balanced_iff p w).mp hw
    have hz : L (A w) = 0 := by rw [hw', map_zero]
    simpa only [A, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      ha, smul_eq_mul] using hz
  · intro h
    have hker : A.ker ≤ B.ker := by
      intro w hw
      change B w = 0
      exact h w ((balanced_iff p w).mpr hw)
    let D := (A.ker.liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L,hL⟩ := D.exists_extend
    have factor (w : Sphere k →₀ ℝ) : L (A w) = B w := by
      have hh := DFunLike.congr_fun hL (A.quotKerEquivRange (Submodule.Quotient.mk w))
      change L (A w) = A.ker.liftQ B hker
        (A.quotKerEquivRange.symm (A.quotKerEquivRange (Submodule.Quotient.mk w))) at hh
      rwa [LinearEquiv.symm_apply_apply, Submodule.liftQ_apply] at hh
    refine ⟨fun i t => L (Finsupp.single (i,t) 1), fun x => ?_⟩
    simpa only [A, B, Finsupp.linearCombination_single, one_smul, atom, map_sum]
      using (factor (Finsupp.single x 1)).symm

/- 在有限区间上，可加性与连续性给出线性。减掉割线后，最大绝对值
只能为零，因为每个点都是某一端点和另一个区间内点的中点。 -/
private lemma segment (F : ℝ → ℝ) (hF : Continuous F) {r : ℝ} (hr : 0 < r)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ r → F (x+y) = F x + F y) :
    ∃ a : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ r → F x = a*x := by
  let a := F r / r
  let E := fun x : ℝ => F x - a*x
  have er : E r = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (F r) hr.ne').symm
  have add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ r) :
      E (x+y) = E x + E y := by
    dsimp [E]
    rw [h x y hx hy hs]
    ring
  have hc : Continuous (fun x => |E x|) := (hF.sub (continuous_const.mul continuous_id)).abs
  obtain ⟨x, ⟨hx,hxr⟩, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hr.le) hc.continuousOn
  have bound (y : ℝ) (hy : 0 ≤ y) (hyr : y ≤ r) : |E y| ≤ |E x| := hm ⟨hy,hyr⟩
  have aux : ∃ y, 0 ≤ y ∧ y ≤ r ∧ E y = 2 * E x := by
    by_cases ht : x+x ≤ r
    · exact ⟨x+x, by linarith, ht, by rw [add x x hx hx ht, two_mul]⟩
    · have h₁ := add x (r-x) hx (by linarith) (by linarith)
      have h₂ := add (2*x-r) (r-x) (by linarith) (by linarith) (by linarith)
      rw [show x+(r-x) = r by ring, er] at h₁
      rw [show 2*x-r+(r-x) = x by ring] at h₂
      exact ⟨2*x-r, by linarith, by linarith, by linarith⟩
  obtain ⟨y,hy,hyr,he⟩ := aux
  have le := bound y hy hyr
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at le
  refine ⟨a, fun t ht htr => sub_eq_zero.mp (show E t = 0 from abs_nonpos_iff.mp ?_)⟩
  linarith [bound t ht htr]


private lemma affine (F : ℝ → ℝ) (hc : Continuous F) {c : ℝ} (cp : 0 < c) (cl : c < 1)
    (diff : ∀ z h : ℝ, |z| ≤ 1-c → |h| ≤ c →
      F (z+h) - F (z-h) = F h - F (-h)) :
    ∃ a : ℝ, ∀ t : ℝ, |t| ≤ 1 → F t = a*t + F 0 := by
  let r := min c (1-c)
  have rp : 0 < r := lt_min cp (by linarith)
  have rc : r ≤ c := min_le_left _ _
  have rs : r ≤ 1-c := min_le_right _ _
  have step (x y : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) (hs : |x+y| ≤ r) :
      F (x+y) - F x = F y - F 0 := by
    rw [abs_le] at hx hy hs
    have ht : |y/2| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ := diff (x+y/2) (y/2) (abs_le.mpr ⟨by linarith, by linarith⟩) ht
    have h₂ := diff (y/2) (y/2) (abs_le.mpr ⟨by linarith, by linarith⟩) ht
    rw [show x+y/2+y/2 = x+y by ring, add_sub_cancel_right] at h₁
    rw [show y/2+y/2 = y by ring, sub_self] at h₂
    exact h₁.trans h₂.symm
  obtain ⟨a,ha⟩ := segment (fun x => F x - F 0) (hc.sub continuous_const) rp (by
    intro x y hx hy hs
    have hh := step x y (by rw [abs_of_nonneg hx]; linarith)
      (by rw [abs_of_nonneg hy]; linarith) (by rwa [abs_of_nonneg (add_nonneg hx hy)])
    linarith)
  have localEq (t : ℝ) (ht : |t| ≤ r) : F t = a*t + F 0 := by
    rcases le_total 0 t with hp | hn
    · linarith [ha t hp ((le_abs_self _).trans ht)]
    · have hs := step t (-t) ht (by rwa [abs_neg]) (by simpa using rp.le)
      rw [add_neg_cancel] at hs
      linarith [ha (-t) (by linarith) ((neg_le_abs _).trans ht)]
  let q := max c |1-2*c|
  have qp : 0 ≤ q := le_trans cp.le (le_max_left _ _)
  have ql : q < 1 := max_lt cl (abs_lt.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one rp ql
  have grow (b : ℝ) (hb : b ≤ 1)
      (ih : ∀ t : ℝ, |t| ≤ b*q → F t = a*t + F 0) :
      ∀ t : ℝ, |t| ≤ b → F t = a*t + F 0 := by
    intro t ht
    have scaled (s : ℝ) (hs : |s| ≤ q) : |s*t| ≤ b*q := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul ht hs (abs_nonneg _) ((abs_nonneg _).trans ht)
    have hc' : |c*t| ≤ b*q := scaled c (by rw [abs_of_pos cp]; exact le_max_left _ _)
    have hd := diff ((1-c)*t) (c*t)
      (by rw [abs_mul, abs_of_pos (sub_pos.mpr cl)]
          exact mul_le_of_le_one_right (by linarith) (ht.trans hb))
      (by rw [abs_mul, abs_of_pos cp]; exact mul_le_of_le_one_right cp.le (ht.trans hb))
    rw [show (1-c)*t+c*t = t by ring, show (1-c)*t-c*t = (1-2*c)*t by ring,
      ih _ (scaled _ (le_max_right _ _)), ih _ hc', ih (-(c*t)) (by rwa [abs_neg])] at hd
    linarith
  have expand (l : ℕ) : ∀ b : ℝ, b ≤ 1 → b*q^l ≤ r →
      ∀ t : ℝ, |t| ≤ b → F t = a*t + F 0 := by
    induction l with
    | zero =>
      intro b _ h t ht
      simp only [pow_zero, mul_one] at h
      exact localEq t (ht.trans h)
    | succ l ih =>
      intro b hb h
      apply grow b hb
      apply ih
      · exact (mul_le_of_le_one_left qp hb).trans ql.le
      · rwa [mul_assoc, ← pow_succ']
  exact ⟨a, expand m 1 le_rfl (by simpa using hm.le)⟩

private lemma sum_at {ι : Type} [Fintype ι] (j : ι) (F G : ι → ℝ)
    (h : ∀ l, l ≠ j → F l = G l) :
    (∑ l, F l) = (∑ l, G l) + F j - G j := by
  classical
  have e : ∑ l ∈ Finset.univ.erase j, F l = ∑ l ∈ Finset.univ.erase j, G l :=
    Finset.sum_congr rfl fun l hl => h l (Finset.mem_erase.mp hl).1
  rw [← Finset.sum_erase_add _ F (Finset.mem_univ j),
      ← Finset.sum_erase_add _ G (Finset.mem_univ j), e]
  ring

private lemma coord_lt {u : Fin n → Fin k → ℝ} (hu : Admissible u) (i : Fin n) (p : Fin k) :
    (u i p)^2 < 1 := by
  obtain ⟨j,l,hjl,hj,hl⟩ := hu.2.2.2.2 i
  obtain ⟨r,hr,hn⟩ : ∃ r, r ≠ p ∧ u i r ≠ 0 := by
    by_cases e : l = p
    · exact ⟨j, e ▸ hjl, hj⟩
    · exact ⟨l, e, hl⟩
  have hs := Finset.single_le_sum (f := fun j => (u i j)^2) (fun j _ => sq_nonneg _)
    (show r ∈ Finset.univ.erase p from Finset.mem_erase.mpr ⟨hr,Finset.mem_univ _⟩)
  have eq := Finset.sum_erase_add Finset.univ (fun j => (u i j)^2) (Finset.mem_univ p)
  rw [hu.2.2.2.1 i] at eq
  linarith [sq_pos_of_ne_zero hn]


variable {u : Fin n → Fin k → ℝ} {f : Fin n → ℝ → ℝ} {g : Fin k → ℝ → ℝ}

/- 把第 p 个分量变号。第 r 个分量用于补足长度，因而其值不影响第 i 个投影。 -/
private lemma flip (hu : Admissible u) (sol : Solves u f g) (i : Fin n)
    (p r : Fin k) (hp : u i p ≠ 0) (hr : u i r = 0)
    (alone : ∀ l, l ≠ i → u l p = 0)
    (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    f i ((1-(u i p)^2)*s + (u i p)^2*t) - f i ((1-(u i p)^2)*s - (u i p)^2*t) =
    g p (u i p*t) - g p (-(u i p*t)) := by
  have pr : p ≠ r := by rintro rfl; contradiction
  let c := (u i p)^2
  have cp : 0 ≤ c := sq_nonneg _
  have cl : c < 1 := coord_lt hu i p
  have ss : s^2 ≤ 1 := by nlinarith [abs_le.mp hs |>.1, abs_le.mp hs |>.2]
  have tt : t^2 ≤ 1 := by nlinarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  let d := 1 - ((1-c)*s^2 + c*t^2)
  have hd : 0 ≤ d := by
    dsimp [d]
    nlinarith [mul_nonneg (sub_nonneg.mpr cl.le) (sub_nonneg.mpr ss),
      mul_nonneg cp (sub_nonneg.mpr tt)]
  let y := fun (b : ℝ) (j : Fin k) => if j = p then u i p*b else u i j*s
  let v := fun (b : ℝ) (j : Fin k) => if j = r then √d else y b j
  have vp (b : ℝ) : v b p = u i p*b := by simp [v,y,pr]
  have vr (b : ℝ) : y b r = 0 := by simp [y,pr.symm,hr]
  have norm (b : ℝ) (hb : b^2 = t^2) : ∑ j, (v b j)^2 = 1 := by
    rw [sum_at r (fun j => (v b j)^2) (fun j => (y b j)^2)
      (fun j hj => by simp [v,hj]), vr, show v b r = √d by simp [v], Real.sq_sqrt hd]
    rw [sum_at p (fun j => (y b j)^2) (fun j => (u i j)^2*s^2)
      (fun j hj => by simp [y,hj,mul_pow]), ← Finset.sum_mul, hu.2.2.2.1 i,
      show y b p = u i p*b by simp [y], mul_pow, hb]
    dsimp [d,c]
    ring
  let x : Sphere k := ⟨v t, norm t rfl⟩
  let z : Sphere k := ⟨v (-t), norm (-t) (neg_sq _)⟩
  have eq (j : Fin k) (hj : j ≠ p) : x.val j = z.val j := by
    simp [x,z,v,y,hj]
  have dots (b : ℝ) : ∑ j, u i j * v b j = (1-c)*s + c*b := by
    rw [sum_at p (fun j => u i j * v b j) (fun j => (u i j)^2*s) (by
      intro j hj
      by_cases h : j = r
      · simp [h,hr]
      · simp [v,y,h,hj]; ring), ← Finset.sum_mul, hu.2.2.2.1 i, vp]
    dsimp [c]
    ring
  have other (l : Fin n) (hl : l ≠ i) : proj u l x = proj u l z := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j = p
    · simp [e,alone l hl]
    · rw [eq j e]
  have lhs := sum_at i (fun l => f l (proj u l x)) (fun l => f l (proj u l z))
    (fun l hl => congrArg (f l) (other l hl))
  have rhs := sum_at p (fun j => g j (coord j x)) (fun j => g j (coord j z))
    (fun j hj => congrArg (g j) (eq j hj))
  rw [sol x, sol z, rhs] at lhs
  rw [show proj u i x = (1-c)*s + c*t from dots t,
      show proj u i z = (1-c)*s + c*(-t) from dots (-t), mul_neg, ← sub_eq_add_neg,
      show coord p x = u i p*t from vp t, show coord p z = u i p*(-t) from vp (-t),
      mul_neg] at lhs
  change f i ((1-c)*s + c*t) - f i ((1-c)*s - c*t) = _
  linarith

private lemma linear_part (hu : Admissible u) (sep : Separated u) (sol : Solves u f g)
    (cf : ∀ i, Continuous (f i)) (i : Fin n) :
    ∃ a : ℝ, ∀ t : ℝ, |t| ≤ 1 → f i t = a*t + f i 0 := by
  obtain ⟨⟨p,hp,hpi⟩,r,hr⟩ := sep.2 i
  let c := (u i p)^2
  have cp : 0 < c := sq_pos_of_ne_zero hp
  have sp : 0 < 1-c := sub_pos.mpr (coord_lt hu i p)
  apply affine (f i) (cf i) cp (coord_lt hu i p)
  intro z h hz hh
  have ht : |h/c| ≤ 1 := by rwa [abs_div, abs_of_pos cp, div_le_one cp]
  have hs : |z/(1-c)| ≤ 1 := by rwa [abs_div, abs_of_pos sp, div_le_one sp]
  have key := flip hu sol i p r hp hr hpi
  have e := (key _ _ hs ht).trans (key 0 _ (by simp) ht).symm
  change f i ((1-c)*(z/(1-c)) + c*(h/c)) - f i ((1-c)*(z/(1-c)) - c*(h/c)) =
    f i ((1-c)*0 + c*(h/c)) - f i ((1-c)*0 - c*(h/c)) at e
  simpa only [mul_div_cancel₀ _ sp.ne', mul_div_cancel₀ _ cp.ne', mul_zero,
    zero_add, zero_sub] using e


/- 只用至多三个非零坐标的点，即可确定坐标函数的剩余部分。 -/
private lemma triple {D : Fin k → ℝ → ℝ} {d : ℝ} (zero : ∀ j, D j 0 = 0)
    (total : ∀ x : Sphere k, ∑ j, D j (x.val j) = d)
    (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s t v : ℝ) (h : s^2+t^2+v^2 = 1) :
    D i s + D j t + D l v = d := by
  let x := fun m => if m = i then s else if m = j then t else if m = l then v else (0:ℝ)
  have eval (F : Fin k → ℝ → ℝ) (hF : ∀ m, F m 0 = 0) :
      ∑ m, F m (x m) = F i s + F j t + F l v := by
    have pt (m : Fin k) : F m (x m) = (if m = i then F i s else 0) +
        (if m = j then F j t else 0) + (if m = l then F l v else 0) := by
      by_cases hi : m = i
      · simp [x,hi,hij,hil]
      by_cases hj : m = j
      · simp [x,hj,hij.symm,hjl]
      by_cases hl : m = l
      · simp [x,hl,hil.symm,hjl.symm]
      simp [x,hi,hj,hl,hF]
    simp_rw [pt,Finset.sum_add_distrib]
    simp
  have hx : ∑ m, (x m)^2 = 1 := (eval (fun _ a => a^2) (by simp)).trans h
  exact (eval D zero).symm.trans (total ⟨x,hx⟩)

private lemma third (hk : 3 ≤ k) (i j : Fin k) : ∃ l, i ≠ l ∧ j ≠ l := by
  have lt : ({i,j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    have h := Finset.card_insert_le i ({j} : Finset (Fin k))
    simp only [Finset.card_singleton] at h
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp at hl
  exact ⟨l,Ne.symm hl.1,Ne.symm hl.2⟩

private lemma radial (hk : 3 ≤ k) {D : Fin k → ℝ → ℝ} {d : ℝ}
    (zero : ∀ j, D j 0 = 0) (cont : ∀ j, Continuous (D j))
    (total : ∀ x : Sphere k, ∑ j, D j (x.val j) = d) :
    ∀ j, ∀ t ∈ Set.Icc (-1 : ℝ) 1, D j t = d*t^2 := by
  let i : Fin k := ⟨0, by omega⟩
  obtain ⟨j,hij,_⟩ := third hk i i
  obtain ⟨l,hil,hjl⟩ := third hk i j
  have eval := triple zero total
  have eq (p q : Fin k) (hpq : p ≠ q) (x y : ℝ) (he : x^2 = y^2) (hx : x^2 ≤ 1) :
      D p x = D q y := by
    obtain ⟨r,hpr,hqr⟩ := third hk p q
    have e := eval p q r hpq hpr hqr
    have hz := Real.sq_sqrt (sub_nonneg.mpr hx)
    have h₁ := e x 0 (√(1-x^2)) (by linarith)
    have h₂ := e 0 y (√(1-x^2)) (by linarith)
    linarith [zero p,zero q]
  let B := fun s : ℝ => D i (√s)
  have common (p : Fin k) (x : ℝ) (hx : x^2 ≤ 1) : D p x = B (x^2) := by
    have hs := Real.sq_sqrt (sq_nonneg x)
    by_cases e : p = i
    · subst p
      exact (eq i j hij x x rfl hx).trans (eq j i hij.symm x (√(x^2)) hs.symm hx)
    exact eq p i e x (√(x^2)) hs.symm hx
  have root (p : Fin k) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) : D p (√s) = B s := by
    rw [common _ _ (by rwa [Real.sq_sqrt hs]), Real.sq_sqrt hs]
  have E := eval i j l hij hil hjl
  have add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
      B (x+y) = B x + B y := by
    have hr := Real.sq_sqrt (sub_nonneg.mpr hs)
    have h₁ := E (√x) (√y) (√(1-(x+y))) (by rw [Real.sq_sqrt hx, Real.sq_sqrt hy,hr]; ring)
    have h₂ := E (√(x+y)) 0 (√(1-(x+y))) (by rw [Real.sq_sqrt (add_nonneg hx hy),hr]; ring)
    rw [root i x hx (by linarith),root j y hy (by linarith)] at h₁
    rw [root i _ (add_nonneg hx hy) hs,zero] at h₂
    linarith
  obtain ⟨a,ha⟩ := segment B ((cont i).comp Real.continuous_sqrt) zero_lt_one add
  have ad : a = d := by
    have h := E 1 0 0 (by norm_num)
    have hb := ha 1 zero_le_one le_rfl
    simp [B] at hb
    rw [zero,zero] at h
    linarith
  intro p t ht
  have le : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  rw [common p t le, ha _ (sq_nonneg _) le, ad]


private lemma proj_bound (hu : Admissible u) (x : Sphere k) (i : Fin n) :
    proj u i x ∈ Set.Icc (-1 : ℝ) 1 := by
  have aux (s : ℝ) (hs : s^2 = 1) : 2*s*proj u i x ≤ 1+1 := by
    unfold proj
    refine le_trans ?_ (le_of_eq (congrArg₂ (· + ·) (hu.2.2.2.1 i) x.property))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := sq_nonneg (s*u i j - x.val j)
    rw [sub_sq, mul_pow, hs] at h
    linarith
  constructor <;> linarith [aux 1 (by norm_num),aux (-1) (by norm_num)]

private lemma coord_bound (x : Sphere k) (j : Fin k) :
    coord j x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := Finset.single_le_sum (f := fun l => (x.val l)^2) (fun l _ => sq_nonneg _)
    (Finset.mem_univ j)
  rw [x.property] at h
  unfold coord
  constructor <;> nlinarith

private lemma rearrange (u : Fin n → Fin k → ℝ) (a : Fin n → ℝ) (x : Sphere k) :
    ∑ i, a i * proj u i x = ∑ j, (∑ i, a i * u i j) * coord j x := by
  simp only [proj,coord,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

private lemma classify (hu : Admissible u) (sep : Separated u)
    (cf : ∀ i, Continuous (f i)) (cg : ∀ j, Continuous (g j)) :
    Solves u f g ↔ NormalForm u f g := by
  constructor
  · intro sol
    choose a ha using linear_part hu sep sol cf
    let d := (∑ i, f i 0) - ∑ j, g j 0
    let D := fun (j : Fin k) (t : ℝ) => g j t - (∑ i, a i * u i j)*t - g j 0
    have zero (j : Fin k) : D j 0 = 0 := by simp [D]
    have cont (j : Fin k) : Continuous (D j) :=
      ((cg j).sub (continuous_const.mul continuous_id)).sub continuous_const
    have tot (x : Sphere k) : ∑ j, D j (x.val j) = d := by
      have e := sol x
      have eq (i : Fin n) := ha i (proj u i x) (abs_le.mpr (proj_bound hu x i))
      simp_rw [eq,Finset.sum_add_distrib,rearrange] at e
      simp only [D,d,Finset.sum_sub_distrib]
      unfold coord at e
      linarith
    refine ⟨a,fun i => f i 0,fun j => g j 0,d,by dsimp [d]; ring,
      fun i t ht => ha i t (abs_le.mpr ht), ?_⟩
    intro j t ht
    have e := radial sep.1 zero cont tot j t ht
    dsimp [D] at e
    linarith
  · rintro ⟨a,b,c,d,hd,hf,hg⟩ x
    have ef (i : Fin n) := hf i _ (proj_bound hu x i)
    have eg (j : Fin k) := hg j _ (coord_bound x j)
    simp_rw [ef,eg,Finset.sum_add_distrib]
    rw [rearrange,hd,← Finset.mul_sum,show ∑ j, (coord j x)^2 = 1 from x.property]
    ring


private lemma quartic : ¬ Quadratic (fun t => t^4) := by
  rintro ⟨a,b,c,h⟩
  have hz := h 0 (by norm_num)
  have hp := h 1 (by norm_num)
  have hn := h (-1) (by norm_num)
  have hh := h (1/2) (by norm_num)
  norm_num at hz hp hn hh
  linarith

private lemma example_two :
    ∃ (u : Fin 2 → Fin 2 → ℝ) (f g : Fin 2 → ℝ → ℝ),
      Admissible u ∧ (∀ i, Continuous (f i)) ∧ (∀ j, Continuous (g j)) ∧
      Solves u f g ∧ (∀ i, ¬ Quadratic (f i)) ∧ (∀ j, ¬ Quadratic (g j)) := by
  let r : ℝ := √(1/2 : ℝ)
  have hr : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have nr : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  let U : Fin 2 → Fin 2 → ℝ := ![![r,r], ![r,-r]]
  refine ⟨U,fun _ t => t^4,fun _ t => 3/4 - t^4,?_,fun _ => by fun_prop,
    fun _ => by fun_prop,?_,fun _ => quartic,?_⟩
  · refine ⟨by decide,by decide,?_,?_,?_⟩
    · apply Fintype.linearIndependent_iff.mpr
      intro b hb i
      have h₀ := congrFun hb 0
      have h₁ := congrFun hb 1
      simp [U,Fin.sum_univ_two] at h₀ h₁
      apply mul_right_cancel₀ nr
      rw [zero_mul]
      fin_cases i
      · change b 0 * r = 0
        linarith
      · change b 1 * r = 0
        linarith
    · intro i
      fin_cases i <;> simp [U,Fin.sum_univ_two] <;> linarith
    · intro i
      refine ⟨0,1,by decide,?_,?_⟩ <;> fin_cases i <;> simp [U,nr]
  · intro x
    have h := x.property
    rw [Fin.sum_univ_two] at h
    simp [proj,coord,U,Fin.sum_univ_two]
    have h4 : r^4 = 1/4 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hr]; norm_num
    linear_combination
      (2*x.val 0^4 + 12*x.val 0^2*x.val 1^2 + 2*x.val 1^4)*h4 +
      (3/2)*(x.val 0^2 + x.val 1^2 + 1)*h
  · rintro _ ⟨a,b,c,h⟩
    apply quartic
    refine ⟨-a,-b,3/4-c,fun t ht => ?_⟩
    linarith [h t ht]

end SphereProof

open SphereProof

theorem OMA.solution : type_of% @OMA.S_mo_54589_c2.main := by
  refine ⟨?_,example_two⟩
  intro n k u hu
  refine ⟨fun f => criterion coord (fun x => ∑ i, f i (proj u i x)), ?_,
    fun hs _ _ cf cg => classify hu hs cf cg⟩
  intro g
  rw [← criterion (proj u) (fun x => ∑ j, g j (coord j x))]
  exact exists_congr fun _ => forall_congr' fun _ => eq_comm

end

