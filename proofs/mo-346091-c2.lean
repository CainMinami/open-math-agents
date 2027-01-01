import OMAStatements.S_mo_346091_c2

open OMA.S_mo_346091_c2

private lemma factorOdd {x y : ℤ} (hx : Odd x) (hy : Odd y) (j : ℕ) :
    ∃ u : ℤ, Odd u ∧ x^(2*j+1) + y^(2*j+1) = (x+y)*u := by
  induction j with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ j ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨x^2*u + y^(2*j+1)*(y-x), (hx.pow.mul hu).add_even
      ((hy.sub_odd hx).mul_left _), ?_⟩
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, pow_add y]
    linear_combination x^2 * he

private lemma cancelOdd {a b : ℤ} (h : Odd b) (d : ℕ)
    (hd : (2:ℤ)^d ∣ a*b) : (2:ℤ)^d ∣ a := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have ha : (2:ℤ) ∣ a := by
      rcases Int.even_or_odd a with he|ho
      · exact even_iff_two_dvd.mp he
      · exact False.elim ((Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp (ho.mul h)))
          (dvd_trans (dvd_pow_self _ (by omega : d+1 ≠ 0)) hd))
    obtain ⟨c,rfl⟩ := ha
    rw [pow_succ', mul_assoc] at hd
    rw [pow_succ']
    obtain ⟨w,hw⟩ := hd
    exact mul_dvd_mul_left _ (ih (a := c) ⟨w, by linarith⟩)

private lemma oddBound {x y : ℤ} {k : ℕ} (hk : Odd k)
    (hp : 0 < x^k+y^k) : (x+y)^k ≤ 2^k*(x^k+y^k) := by
  have hs : 0 < x+y := by
    have := hk.strictMono_pow.lt_iff_lt.mp (show (-x)^k < y^k by rw [hk.neg_pow]; linarith)
    linarith
  have haux : ∀ a b : ℤ, a < 0 → 0 < a+b → (a+b)^k ≤ a^k+b^k := by
    intro a b ha hab
    have aux : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → u^k + v^k ≤ (u+v)^k := by
      intro u v hu hv
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by obtain ⟨j,hj⟩ := hk; omega)
      rw [hl, pow_succ, pow_succ v, pow_succ (u+v), mul_add]
      gcongr <;> linarith
    have h := aux (-a) (a+b) (by linarith) hab.le
    rw [show -a+(a+b) = b by ring, hk.neg_pow] at h
    linarith
  have h1 : x^k+y^k ≤ 2^k*(x^k+y^k) := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
  rcases lt_or_ge x 0 with hx|hx
  · exact (haux x y hx hs).trans h1
  rcases lt_or_ge y 0 with hy|hy
  · rw [add_comm x y] at hs ⊢
    rw [add_comm (x^k)] at h1 ⊢
    exact (haux y x hy hs).trans h1
  exact (add_pow_le hx hy k).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) hp.le)

private lemma oddSq {x : ℤ} (h : Odd x) : x^2 ≡ 1 [ZMOD 4] := by
  obtain ⟨a,rfl⟩ := h
  exact Int.modEq_iff_dvd.mpr ⟨-a^2-a, by ring⟩

private lemma forceEven {k d : ℕ} {z : ℤ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hz : 0 < z) (hv : (2:ℤ)^d ∣ z)
    (hb : Odd k → 2^k*z < (2^d)^k)
    {x y : ℤ} (he : x^k+y^k = z) : Even x ∧ Even y := by
  have h2 : Even (x^k+y^k) := by
    rw [he, even_iff_two_dvd]
    exact dvd_trans (dvd_pow_self _ (by omega : d ≠ 0)) hv
  rcases Int.even_or_odd x with hx|hx <;> rcases Int.even_or_odd y with hy|hy
  · exact ⟨hx,hy⟩
  · have ho := (hx.pow_of_ne_zero (by omega : k ≠ 0)).add_odd (hy.pow (n:=k))
    rw [Int.odd_iff] at ho
    rw [Int.even_iff] at h2
    omega
  · have ho := (hx.pow (n:=k)).add_even (hy.pow_of_ne_zero (by omega : k ≠ 0))
    rw [Int.odd_iff] at ho
    rw [Int.even_iff] at h2
    omega
  exfalso
  rcases Nat.even_or_odd k with h|h
  · obtain ⟨j,rfl⟩ := h
    have hh := (oddSq (hx.pow (n:=j))).add (oddSq (hy.pow (n:=j)))
    rw [sq, sq (y^j), ← pow_add, ← pow_add, he] at hh
    have h4 : (4:ℤ) ∣ z := dvd_trans (show (4:ℤ) ∣ 2^d by
      simpa using (pow_dvd_pow (2:ℤ) hd)) hv
    have := hh.dvd
    omega
  have hs : 0 < x+y := by
    have := h.strictMono_pow.lt_iff_lt.mp (show (-x)^k < y^k by rw [h.neg_pow]; linarith)
    linarith
  have hdv : (2:ℤ)^d ∣ x+y := by
    obtain ⟨j,hj⟩ := h
    obtain ⟨u,hu,heq⟩ := factorOdd hx hy j
    apply cancelOdd hu
    rwa [← heq, ← hj, he]
  have hl := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 2^d) (Int.le_of_dvd hs hdv) k
  have hh := oddBound h (show 0 < x^k+y^k by omega)
  rw [he] at hh
  exact (hb h).not_ge (hl.trans hh)

private lemma exclude {k d : ℕ} {z u : ℤ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hlt : d < k) (hz : 0 < z) (hu : Odd u) (he : z = 2^d*u)
    (hb : Odd k → 2^k*z < (2^d)^k) (t : ℕ) :
    z * (2^t)^k ∉ S k := by
  rintro ⟨x,y,hxy⟩
  induction t generalizing x y with
  | zero =>
    simp at hxy
    obtain ⟨hx,hy⟩ := forceEven hk hd hz ⟨u,he⟩ hb hxy
    have hv : (2:ℤ)^(d+1) ∣ z := by
      rw [← hxy]
      exact dvd_trans (pow_dvd_pow _ hlt) (dvd_add
        (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hx) _)
        (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hy) _))
    rw [he,pow_succ] at hv
    obtain ⟨w,hw⟩ := hv
    rw [mul_assoc] at hw
    exact (Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hu))
      ⟨w,mul_left_cancel₀ (by positivity : (2:ℤ)^d ≠ 0) hw⟩
  | succ t ih =>
    have heq : z * ((2:ℤ)^(t+1))^k = 2^(d+(t+1)*k)*u := by
      rw [he,pow_add (2:ℤ) d, pow_mul]; ring
    have hbound : Odd k → 2^k*(z*(2^(t+1))^k) < (2^(d+(t+1)*k))^k := by
      intro ho
      rw [← mul_assoc,pow_add (2:ℤ) d,mul_pow, pow_mul (2:ℤ) (t+1)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hb ho)
        (le_self_pow₀ (one_le_pow₀ (one_le_pow₀ (by norm_num))) (by omega)) (by positivity) (by positivity)
    obtain ⟨hx,hy⟩ := forceEven hk (show 2 ≤ d+(t+1)*k by omega)
      (by positivity) ⟨u,heq⟩ hbound hxy
    obtain ⟨a,ha⟩ := even_iff_two_dvd.mp hx
    obtain ⟨b,hb'⟩ := even_iff_two_dvd.mp hy
    apply ih (x:=a) (y:=b)
    rw [ha,hb',mul_pow,mul_pow,pow_succ',mul_pow] at hxy
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0)
    linear_combination hxy

private lemma represent {m e f : ℕ} {a b c : ℤ} (ha : 1 < a) (hb : 0 < b)
    (hc : 0 < c) (he : e ≡ 1 [MOD m]) (hf : m ∣ f) (hep : 1 ≤ e) :
    (a^m+1)^e * b^f * c^m ∈ Nondegenerate m := by
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hep).mp he.symm
  obtain ⟨s,rfl⟩ := hf
  have h : e = m*r+1 := by omega
  let w := (a^m+1)^r * b^s * c
  have hw : 0 < w := by unfold w; positivity
  have haw : w < a*w := by simpa using (mul_lt_mul_of_pos_right ha hw)
  refine ⟨a*w,w,by omega,hw.ne',?_,?_⟩
  · rw [abs_of_pos (hw.trans haw), abs_of_pos hw]; omega
  · unfold w
    rw [h,pow_succ,mul_comm m r,mul_comm m s,pow_mul,pow_mul]
    simp only [mul_pow]
    ring

private lemma expBound {m n e f : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ho : Odd (m*n)) (hf : m ∣ f) (hf1 : f ≡ 1 [MOD n])
    (hfp : 2 ≤ f) (he : e < m*n) :
    m*n + ((m+1)*e + 2*n*f) < 2*f*(m*n) := by
  have hm3 : 3 ≤ m := by
    by_contra! h
    have h2 : m = 2 := by omega
    obtain ⟨j,hj⟩ := ho
    rw [h2] at hj
    omega
  have hmf := Nat.le_of_dvd (by omega : 0 < f) hf
  have hf5 : 5 ≤ f := by
    by_contra! h
    have heq : f = m := by
      obtain ⟨r,hr⟩ := hf
      rcases r with _|_|r
      · simp at hr; omega
      · simpa using hr
      · nlinarith
    have h3 : m = 3 := by
      by_contra! h'
      have h4 : m = 4 := by omega
      obtain ⟨j,hj⟩ := ho
      rw [h4] at hj
      omega
    have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ f)).mp hf1.symm
    have hn2 := Nat.le_of_dvd (by omega : 0 < f-1) hd
    have : n = 2 := by omega
    obtain ⟨j,hj⟩ := ho
    rw [this] at hj
    omega
  have hh : (m+2)*m < 2*f*m-2*f := by
    have h1 : 0 ≤ (f:ℤ)-m := by omega
    have h2 : 0 ≤ (m:ℤ)-3 := by omega
    have h3 : 0 ≤ (f:ℤ)-5 := by omega
    have h4 : ((m:ℤ)+2)*m + 2*f < 2*f*m := by
      nlinarith [mul_nonneg h1 h2, mul_nonneg h3 h2]
    have : (m+2)*m + 2*f < 2*f*m := by exact_mod_cast h4
    omega
  have hh' : (m+2)*m + 2*f < 2*f*m := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right hh' (by omega : 0 < n),
    Nat.mul_lt_mul_of_pos_left he (by omega : 0 < m+1)]

private lemma chooseBase {m n f : ℕ} (hfp : 2 ≤ f) (hlt : 2*f ≤ m*n) :
    ∃ (b u : ℤ) (r : ℕ), 1 < b ∧ Odd u ∧ b^n+1 = 2^r*u ∧
      2 ≤ r*f ∧ r*f < m*n ∧ (Odd (m*n) → b = 3 ∧ r = 2) := by
  by_cases ho : Odd (m*n)
  · have hn : Odd n := by
      rcases Nat.even_or_odd n with he|h
      · obtain ⟨j,hj⟩ := he.mul_left m
        obtain ⟨i,hi⟩ := ho
        omega
      exact h
    have hh : (3:ℤ)^n ≡ 3 [ZMOD 8] := by
      obtain ⟨j,rfl⟩ := hn
      rw [pow_succ,pow_mul]
      simpa using (((show (3:ℤ)^2 ≡ 1 [ZMOD 8] by decide).pow j).mul (Int.ModEq.refl 3))
    obtain ⟨w,hw⟩ := hh.dvd
    exact ⟨3,1-2*w,2,by norm_num,Int.odd_iff.mpr (by omega),by norm_num; omega,
      by omega,by obtain ⟨j,hj⟩ := ho; omega,fun _ => ⟨rfl,rfl⟩⟩
  · have hh : (5:ℤ)^n ≡ 1 [ZMOD 4] := by
      simpa using (show (5:ℤ) ≡ 1 [ZMOD 4] by decide).pow n
    obtain ⟨w,hw⟩ := hh.dvd
    exact ⟨5,1-2*w,1,by norm_num,Int.odd_iff.mpr (by omega),by norm_num; omega,
      by omega,by omega,fun h => (ho h).elim⟩

private lemma build {m n e f : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hep : 2 ≤ e) (hfp : 2 ≤ f) (he : e < m*n) (hlt : 2*f ≤ m*n)
    (hem : e ≡ 1 [MOD m]) (hen : n ∣ e) (hfm : m ∣ f) (hfn : f ≡ 1 [MOD n]) :
    ((Nondegenerate n ∩ Nondegenerate m) \ S (m*n)).Infinite := by
  obtain ⟨b,u,r,hb,hu,heq,hd,hdlt,ho⟩ := chooseBase hfp hlt
  let A := (2:ℤ)^m+1
  let B := b^n+1
  let z := A^e*B^f
  have ha : 0 < A := by unfold A; positivity
  have hb' : 0 < B := by unfold B; positivity
  have hz : 0 < z := by unfold z; positivity
  have hao : Odd A := by
    have hh : Even ((2:ℤ)^m) := (show Even (2:ℤ) by decide).pow_of_ne_zero (by omega)
    exact hh.add_odd odd_one
  have hz' : z = 2^(r*f)*(A^e*u^f) := by
    unfold z B
    rw [heq,mul_pow,pow_mul]; ring
  have hbound : Odd (m*n) → 2^(m*n)*z < (2^(r*f))^(m*n) := by
    intro h
    obtain ⟨h3,h2⟩ := ho h
    have hA : A ≤ 2^(m+1) := by
      unfold A
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=m)]
    have hB : B ≤ 2^(2*n) := by
      unfold B
      rw [h3,pow_mul]
      exact Int.add_one_le_of_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
    rw [h2,← pow_mul]
    calc
      _ ≤ (2:ℤ)^(m*n)*((2^(m+1))^e*(2^(2*n))^f) := by unfold z; gcongr
      _ = 2^(m*n+((m+1)*e+2*n*f)) := by rw [pow_add _ (m*n),pow_add _ ((m+1)*e),pow_mul _ (m+1),pow_mul _ (2*n)]
      _ < _ := pow_lt_pow_right₀ (by norm_num) (expBound hm hn h hfm hfn hfp he)
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℤ) < 2)
  refine ⟨z*(2^t)^(m*n), ⟨⟨?_,?_⟩,exclude (by nlinarith) hd hdlt hz
    (hao.pow.mul hu.pow) hz' hbound t⟩,?_⟩
  · unfold z
    rw [mul_comm (A^e),pow_mul]
    exact represent hb ha (by positivity) hfn hen (by omega)
  · unfold z
    rw [mul_comm m n,pow_mul]
    exact represent (by norm_num : (1:ℤ) < 2) hb' (by positivity) hem hfm (by omega)
  · exact ht.trans_le ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by nlinarith : m*n ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by omega)))

theorem OMA.solution : type_of% @OMA.S_mo_346091_c2.main := by
  intro m n hm hn hc
  let f : ℕ := Nat.chineseRemainder hc 0 1
  have hfm : m ∣ f := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder hc 0 1).property.1
  have hfn : f ≡ 1 [MOD n] := (Nat.chineseRemainder hc 0 1).property.2
  have hf : f < m*n := Nat.chineseRemainder_lt_mul hc 0 1 (by omega) (by omega)
  have hfp : 2 ≤ f := by
    have hp : 0 < f := by
      by_contra! h
      have hz : f = 0 := by omega
      rw [hz,Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hn] at hfn
      omega
    exact hm.trans (Nat.le_of_dvd hp hfm)
  let e := m*n+1-f
  have hs : e+f = m*n+1 := by unfold e; omega
  have he : e < m*n := by omega
  have hep : 2 ≤ e := by omega
  have hem : e ≡ 1 [MOD m] := by
    apply Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr hfm)
    rw [hs,add_zero,add_comm (m*n)]
    exact (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m n))
  have hen : n ∣ e := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel hfn
    rw [hs]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left n m)).add (Nat.ModEq.refl 1)
  have hne : e ≠ f := by
    intro h
    rw [h] at hem
    have hh := (Nat.modEq_zero_iff_dvd.mpr hfm).symm.trans hem
    rw [Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hm] at hh
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · rw [Set.inter_comm,mul_comm m n]
    apply build hn hm hfp hep _ _ hfn hfm hen hem <;> rw [mul_comm n m] <;> omega
  · exact build hm hn hep hfp he (by omega) hem hen hfm hfn
