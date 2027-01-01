import OMAStatements.S_mo_234449_c2

open OMA.S_mo_234449_c2 Real Filter Topology
open scoped NNReal

private lemma balance {a b v t : ℝ} (ha : 0 < a) (ht : step v a b = t) :
    √a * (1 + b - t) = √v * √b * (a + t) := by
  unfold step at ht
  rw [sqrt_mul ha.le, sqrt_div' _ ha.le] at ht
  have h := sqrt_pos.2 ha
  rw [div_eq_iff (by positivity : 1 + √b / √a * √v ≠ 0)] at ht
  field_simp at ht
  nlinarith only [ht, congrArg (fun z : ℝ => z * √b * √v) (sq_sqrt ha.le)]

private lemma small {v a b t : ℝ} (hv : v ∈ Set.Ioc 0 0.01)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)
    (he : step v a b = t) (h : 0.5 ≤ a) : 0.5 < t ∧ b < 0.5 := by
  have H := balance ha.1 he
  have va := hv.1
  have ba := hb.1
  have aa := ha.1
  have ta := ht.1
  have A : 0.5 ≤ √a := by nlinarith [sq_sqrt aa.le, sqrt_nonneg a]
  have B : √b ≤ 1 := by nlinarith [sq_sqrt ba.le, hb.2]
  have V : √v ≤ 0.1 := by nlinarith [sq_sqrt va.le, hv.2]
  have U : √v * √b * (a + t) ≤ 0.1 * 1 * 2 := by
    gcongr
    linarith [ha.2, ht.2]
  have L : 0.5 * (1 + b - t) ≤ √a * (1 + b - t) :=
    mul_le_mul_of_nonneg_right A (by linarith [ht.2])
  constructor <;> linarith [ht.2]

private lemma flipOpen {x : ℝ} (h : x ∈ Set.Ioo 0 1) : 1 - x ∈ Set.Ioo 0 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

private abbrev I := Set.Icc (0.48 : ℝ) 0.52
private abbrev V := Set.Icc (0.99 : ℝ) 1.01

private lemma flipBox {x : ℝ} (h : x ∈ I) : 1 - x ∈ I :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma rootI {x : ℝ} (h : x ∈ I) : 0.69 ≤ √x ∧ √x ≤ 0.73 := by
  have hx : 0 ≤ x := by linarith [h.1]
  constructor <;> nlinarith [sq_sqrt hx, sqrt_nonneg x, h.1, h.2]

private lemma rootV {v : ℝ} (h : v ∈ V) : 0.99 ≤ √v ∧ √v ≤ 1.01 := by
  have hv : 0 ≤ v := by linarith [h.1]
  constructor <;> nlinarith [sq_sqrt hv, sqrt_nonneg v, h.1, h.2]

private lemma rootDiff {x y d : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hd : |x - y| ≤ d) : |√x - √y| ≤ d := by
  have e : (√x - √y) * (√x + √y) = x - y := by
    nlinarith [sq_sqrt (show 0 ≤ x by linarith [hx.1]),
      sq_sqrt (show 0 ≤ y by linarith [hy.1])]
  rw [← e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √x + √y)] at hd
  exact le_trans (le_mul_of_one_le_right (abs_nonneg _) (by
    linarith [(rootI hx).1, (rootI hy).1])) hd

private lemma coeff {k p q r u : ℝ} (hk : 0.99 ≤ k ∧ k ≤ 1.01)
    (hp : 0.69 ≤ p ∧ p ≤ 0.73) (hq : 0.69 ≤ q ∧ q ≤ 0.73)
    (hr : 0.69 ≤ r ∧ r ≤ 0.73) (hu : 0.96 ≤ u ∧ u ≤ 1.04) :
    |u - k * p * (q + r)| ≤ 0.2 ∧ |p * (q + r) - k * u| ≤ 0.2 := by
  obtain ⟨kl, ku⟩ := hk
  obtain ⟨pl, pu⟩ := hp
  obtain ⟨ql, qu⟩ := hq
  obtain ⟨rl, ru⟩ := hr
  obtain ⟨ul, uu⟩ := hu
  have kp : 0 < k := by linarith
  have pp : 0 < p := by linarith
  have qp : 0 < q := by linarith
  have rp : 0 < r := by linarith
  have up : 0 < u := by linarith
  have h1 : 0.99 * 0.69 * (0.69 + 0.69) ≤ k * p * (q + r) := by gcongr
  have h2 : k * p * (q + r) ≤ 1.01 * 0.73 * (0.73 + 0.73) := by gcongr
  have h3 : 0.69 * (0.69 + 0.69) ≤ p * (q + r) := by gcongr
  have h4 : p * (q + r) ≤ 0.73 * (0.73 + 0.73) := by gcongr
  have h5 : 0.99 * 0.96 ≤ k * u := by gcongr
  have h6 : k * u ≤ 1.01 * 1.04 := by gcongr
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 1200000 in
private lemma estimate {v a b c e d : ℝ} (hv : v ∈ V)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (he : e ∈ I)
    (ht : step v c e ∈ I) (h₁ : |a - c| ≤ d) (h₂ : |b - e| ≤ d) :
    |step v a b - step v c e| ≤ 1 / 2 * d := by
  let t := step v c e
  have A := balance (show 0 < a by linarith [ha.1]) (b := b) (v := v) rfl
  have B := balance (show 0 < c by linarith [hc.1]) (b := e) (v := v) (t := t) rfl
  have C : (√a - √c) * (√a + √c) = a - c := by
    nlinarith [sq_sqrt (show 0 ≤ a by linarith [ha.1]), sq_sqrt (show 0 ≤ c by linarith [hc.1])]
  have D : (√b - √e) * (√b + √e) = b - e := by
    nlinarith [sq_sqrt (show 0 ≤ b by linarith [hb.1]), sq_sqrt (show 0 ≤ e by linarith [he.1])]
  have eq : (step v a b - t) * (√a + √v * √b) =
      (√a - √c) * (1 + b - t - √v * √b * (√a + √c)) +
      (√b - √e) * (√c * (√b + √e) - √v * (c + t)) := by
    linear_combination -A + B + √v * √b * C - √c * D
  have Ht : t ∈ I := ht
  have L := (coeff (rootV hv) (rootI hb) (rootI ha) (rootI hc)
    (u := 1 + b - t) (by constructor <;> linarith [hb.1,hb.2,Ht.1,Ht.2])).1
  have R := (coeff (rootV hv) (rootI hc) (rootI hb) (rootI he)
    (u := c + t) (by constructor <;> linarith [hc.1,hc.2,Ht.1,Ht.2])).2
  have hD : 1 ≤ √a + √v * √b := by
    linarith [(rootI ha).1, mul_le_mul (rootV hv).1 (rootI hb).1 (by norm_num) (by positivity)]
  have hd := (abs_nonneg _).trans h₁
  calc
    _ ≤ |step v a b - t| * (√a + √v * √b) := le_mul_of_one_le_right (abs_nonneg _) hD
    _ = |(step v a b - t) * (√a + √v * √b)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √v * √b)]
    _ ≤ d * 0.2 + d * 0.2 := by
      rw [eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (rootDiff ha hc h₁) L (abs_nonneg _) hd)
        (mul_le_mul (rootDiff hb he h₂) R (abs_nonneg _) hd)
    _ ≤ _ := by linarith

private lemma inside {v a b : ℝ} (hv : v ∈ V) (ha : a ∈ I) (hb : b ∈ I) :
    step v a b ∈ I := by
  let t := step v 0.5 0.5
  have ht : 1 + 0.5 - t = √v * (0.5 + t) := by
    apply mul_left_cancel₀ (show √(0.5 : ℝ) ≠ 0 by positivity)
    rw [balance (by norm_num : (0 : ℝ) < 0.5) (b := 0.5) (v := v) (t := t) rfl]
    ring
  obtain ⟨hl, hu⟩ := rootV hv
  have h : 0.49 ≤ t ∧ t ≤ 0.51 := by
    constructor
    · by_contra! hh
      nlinarith [mul_pos (sqrt_pos.2 (show 0 < v by linarith [hv.1])) (sub_pos.mpr hh)]
    · by_contra! hh
      nlinarith [mul_pos (sqrt_pos.2 (show 0 < v by linarith [hv.1])) (sub_pos.mpr hh)]
  have m : (0.5 : ℝ) ∈ I := by constructor <;> norm_num
  have H := estimate hv ha hb m m (show t ∈ I from
    ⟨by linarith [h.1], by linarith [h.2]⟩) (d := 0.02)
    (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  change |step v a b - t| ≤ _ at H
  constructor <;> linarith [(abs_le.mp H).1, (abs_le.mp H).2, h.1, h.2]

private lemma complementDist {a b d : ℝ} (h : |a - b| ≤ d) :
    |(1 - a) - (1 - b)| ≤ d := by
  rw [show 1 - a - (1 - b) = b - a by ring, abs_sub_comm]
  exact h

private lemma geometric {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : |a - 0.5| ≤ d) (h₂ : |b - 0.5| ≤ d) : |√a * √b - 0.5| ≤ d := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₂
  have A : √a * √a = a := mul_self_sqrt ha.le
  have B : √b * √b = b := mul_self_sqrt hb.le
  rcases le_total (√a) (√b) with h|h
  · have s := mul_le_mul_of_nonneg_left h (sqrt_nonneg a)
    have t := mul_le_mul_of_nonneg_right h (sqrt_nonneg b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have s := mul_le_mul_of_nonneg_left h (sqrt_nonneg a)
    have t := mul_le_mul_of_nonneg_right h (sqrt_nonneg b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
private lemma extreme {v a b t d : ℝ} (hv : v ∈ V)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)
    (h : step v a b = t) (h₁ : |a - 0.5| ≤ d) (h₂ : |b - 0.5| ≤ d)
    (h₃ : |t - 0.5| = d) : d ≤ 0.02 := by
  have E := balance ha.1 h
  have pa := sqrt_pos.2 ha.1
  have pb := sqrt_pos.2 hb.1
  have S : 0 < a + t := add_pos ha.1 ht.1
  obtain ⟨kl,ku⟩ := rootV hv
  have U : √b * (a + t) ≤ 3 * min (√a) (√b) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    refine le_min ?_ ?_
    · have H := mul_le_mul_of_nonneg_right kl (show 0 ≤ √b * (a + t) by positivity)
      have G := mul_le_mul_of_nonneg_left (show 1 + b - t ≤ 2 by linarith [hb.2,ht.1]) pa.le
      linarith only [H,G,E,pa]
    · nlinarith [mul_le_mul_of_nonneg_left (show a + t ≤ 2 by linarith [ha.2,ht.2]) pb.le]
  have eq : (t - 0.5) * (√a + √b) =
      (√b - √a) * (√a * √b - 0.5) + (1 - √v) * (√b * (a + t)) := by
    linear_combination -E + √b * (sq_sqrt ha.1.le) - √a * (sq_sqrt hb.1.le)
  have H : d * (√a + √b) ≤ |√b - √a| * d + 0.01 * (3 * min (√a) (√b)) := by
    have G := abs_add_le ((√b - √a) * (√a * √b - 0.5)) ((1 - √v) * (√b * (a + t)))
    rw [← eq, abs_mul, h₃, abs_of_pos (add_pos pa pb), abs_mul, abs_mul,
      abs_of_pos (mul_pos pb S)] at G
    refine G.trans (add_le_add (mul_le_mul_of_nonneg_left
      (geometric ha.1 hb.1 h₁ h₂) (abs_nonneg _)) ?_)
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) U (by positivity) (by norm_num)
  by_contra! hd
  rcases le_total (√a) (√b) with L|L
  · rw [min_eq_left L, abs_of_nonneg (sub_nonneg.mpr L)] at H
    nlinarith only [H, mul_pos (sub_pos.mpr hd) pa,pa]
  · rw [min_eq_right L, abs_of_nonpos (sub_nonpos.mpr L)] at H
    nlinarith only [H, mul_pos (sub_pos.mpr hd) pb,pb]

private lemma fixedBox {v x : Triple} (hv : v ∈ cube V) (hx : x ∈ cube (Set.Ioo 0 1))
    (h : F v x = x) : x ∈ box := by
  rcases v with ⟨u,v,w⟩
  rcases x with ⟨x,y,z⟩
  obtain ⟨hu,hv,hw⟩ := hv
  obtain ⟨hx,hy,hz⟩ := hx
  change (step u y z, step v x (1-z), step w (1-x) (1-y)) = (x,y,z) at h
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  let d := max |x-0.5| (max |y-0.5| |z-0.5|)
  have X : |x-0.5| ≤ d := le_max_left _ _
  have Y : |y-0.5| ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have Z : |z-0.5| ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have comp : ∀ {a : ℝ}, |a-0.5| ≤ d → |1-a-0.5| ≤ d := by
    intro a ha
    rwa [show 1-a-0.5 = -(a-0.5) by ring, abs_neg]
  have hd : d ≤ 0.02 := by
    rcases max_choice |x-0.5| (max |y-0.5| |z-0.5|) with e|e
    · exact extreme hu hy hz hx h₁ Y Z e.symm
    rcases max_choice |y-0.5| |z-0.5| with f|f
    · exact extreme hv hx (flipOpen hz) hy h₂ X (comp Z) (e.trans f).symm
    · exact extreme hw (flipOpen hx) (flipOpen hy) hz h₃ (comp X) (comp Y) (e.trans f).symm
  have mem : ∀ {a : ℝ}, |a-0.5| ≤ d → a ∈ I := by
    intro a ha
    obtain ⟨l,r⟩ := abs_le.mp ha
    constructor <;> linarith
  exact ⟨mem X, mem Y, mem Z⟩

theorem OMA.solution : type_of% @OMA.S_mo_234449_c2.main := by
  constructor
  · rintro ⟨u,v,w⟩ ⟨hu,hv,hw⟩ ⟨⟨x,y,z⟩, ⟨hx,hy,hz⟩, h⟩
    change (step u y z, step v x (1-z), step w (1-x) (1-y)) = (x,y,z) at h
    obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have A := small hu hy hz hx h₁
    have B := small hv hx (flipOpen hz) hy h₂
    have C := small hw (flipOpen hx) (flipOpen hy) hz h₃
    rcases le_total 0.5 x with H|H
    · obtain ⟨Y,Z⟩ := B H
      linarith [(A Y.le).2]
    · obtain ⟨Z,Y⟩ := C (by linarith)
      linarith [(A (by linarith)).1]
  rintro ⟨u,v,w⟩ ⟨hu,hv,hw⟩
  let f := F (u,v,w)
  have maps : Set.MapsTo f box box := by
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩
    exact ⟨inside hu hy hz, inside hv hx (flipBox hz), inside hw (flipBox hx) (flipBox hy)⟩
  have lip : ∀ x ∈ box, ∀ y ∈ box, dist (f x) (f y) ≤ 1 / 2 * dist x y := by
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩ ⟨a,b,c⟩ ⟨ha,hb,hc⟩
    let d := dist (x,y,z) (a,b,c)
    have H : |x-a| ≤ d ∧ |y-b| ≤ d ∧ |z-c| ≤ d := by
      unfold d
      simp only [Prod.dist_eq, Real.dist_eq]
      exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    simp only [f, F, Prod.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨estimate hu hy hz hb hc (inside hu hb hc) H.2.1 H.2.2,
      estimate hv hx (flipBox hz) ha (flipBox hc) (inside hv ha (flipBox hc))
        H.1 (complementDist H.2.2),
      estimate hw (flipBox hx) (flipBox hy) (flipBox ha) (flipBox hb)
        (inside hw (flipBox ha) (flipBox hb)) (complementDist H.1) (complementDist H.2.1)⟩
  refine ⟨maps, lip, ?_⟩
  have complete : IsComplete box :=
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).isComplete
  have contr : ContractingWith (1 / 2 : ℝ≥0) (maps.restrict f box box) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact lip x x.property y y.property
  have start : ((0.5,0.5,0.5) : Triple) ∈ box := by
    norm_num [box, cube, Set.mem_prod]
  obtain ⟨p,hp,fp,_⟩ := ContractingWith.exists_fixedPoint' complete maps contr start
    (edist_ne_top _ _)
  have uniq : ∀ q ∈ box, f q = q → q = p := by
    intro q hq fq
    have h := lip q hq p hp
    rw [fq, show f p = p from fp] at h
    exact dist_le_zero.mp (by linarith)
  refine ⟨p,hp,fp,fun q hq fq => uniq q (fixedBox ⟨hu,hv,hw⟩ hq fq) fq,?_⟩
  intro x hx
  obtain ⟨q,hq,fq,hlim,_⟩ := ContractingWith.exists_fixedPoint' complete maps contr hx
    (edist_ne_top _ _)
  rw [uniq q hq fq] at hlim
  exact hlim
