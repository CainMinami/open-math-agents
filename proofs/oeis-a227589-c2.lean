import OMAStatements.S_oeis_a227589_c2

open OMA.S_oeis_a227589_c2
namespace Dice227589

/- 两个计数向量的差恰好是正部与负部的总量均不超过 n 的向量。 -/
def fits (n x y z : ℤ) : Prop :=
  max x 0 + max y 0 + max z 0 ≤ n ∧
  max (-x) 0 + max (-y) 0 + max (-z) 0 ≤ n

def good (n p q r : ℤ) : Prop :=
  ∀ x y z : ℤ, p*x + q*y + r*z = 0 → fits n x y z → x = 0 ∧ y = 0 ∧ z = 0

lemma mem_counts {n : ℕ} {x y z : ℤ} :
    (x,y,z) ∈ counts n ↔ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ n := by
  simp [counts]
  omega

lemma full (n : ℕ) (l p q r : ℤ) :
    (sums n l p q r).card = (counts n).card ↔ good n p q r := by
  unfold sums
  rw [Finset.card_image_iff]
  constructor
  · intro h x y z e f
    have eq : (max x 0, max y 0, max z 0) =
        (max (-x) 0, max (-y) 0, max (-z) 0) := by
      apply h (mem_counts.mpr ⟨le_max_right .., le_max_right .., le_max_right .., f.1⟩)
        (mem_counts.mpr ⟨le_max_right .., le_max_right .., le_max_right .., f.2⟩)
      dsimp
      have aux (u : ℤ) : max u 0 = u + max (-u) 0 := by omega
      rw [aux x, aux y, aux z]
      linarith
    simp only [Prod.mk.injEq] at eq
    omega
  · rintro h ⟨x,y,z⟩ ht ⟨u,v,w⟩ hs e
    simp only [Finset.mem_coe, mem_counts] at ht hs
    dsimp at e
    have f := h (x-u) (y-v) (z-w) (by linarith) (by unfold fits; omega)
    simp only [Prod.mk.injEq]
    omega

lemma optimal {n : ℕ} {p q r : ℤ} (v : valid 1 p q r) (g : good n p q r)
    (lb : ∀ P Q R : ℤ, 0 ≤ P → P ≤ Q → Q ≤ R → good n P Q R → r ≤ R) :
    a n = 1 + r := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨1,p,q,r,v,rfl,?_⟩
    intro L P Q R _
    rw [(full ..).mpr g]
    exact Finset.card_image_le
  · rintro k ⟨L,P,Q,R,⟨hL,hP,hQ,hR⟩,rfl,h⟩
    have b := h 1 p q r v
    rw [(full ..).mpr g] at b
    have t := lb P Q R hP hQ hR ((full ..).mp (le_antisymm Finset.card_image_le b))
    omega

lemma strict {n p q r : ℤ} (hn : 1 ≤ n) (hp : 0 ≤ p) (hq : p ≤ q) (hr : q ≤ r)
    (g : good n p q r) : 0 < p ∧ p < q ∧ q < r := by
  have h₁ : p ≠ 0 := by
    intro e
    have := g 1 0 0 (by simp [e]) (by unfold fits; omega)
    omega
  have h₂ : p ≠ q := by
    intro e
    have := g 1 (-1) 0 (by simp [e]) (by unfold fits; omega)
    omega
  have h₃ : q ≠ r := by
    intro e
    have := g 0 1 (-1) (by simp [e]) (by unfold fits; omega)
    omega
  omega

/- 横坐标为 x+y，纵坐标为 x-y。纵向多留一格时，
   任何非平凡的同余只可能落在最后一行，且须满足下面的精确等式。 -/
lemma edge {n p q r : ℤ} (hn : 0 ≤ n) (hp : 0 < p) (hq : p < q) (hr : q < r)
    (g : good n p q r) (x y z : ℤ) (e : p*x + q*y + r*z = 0)
    (u : -n ≤ x+y) (U : x+y ≤ n) (v : 0 ≤ x-y) (V : x-y ≤ n+2) :
    (x = 0 ∧ y = 0) ∨ (x-y = n+2 ∧ (x+y = n ∨ x+y = -n ∨ p*x - (r-q)*y = r)) := by
  have zero (f : fits n x y z) : x = 0 ∧ y = 0 :=
    ⟨(g x y z e f).1, (g x y z e f).2.1⟩
  have rp : 0 < r := by omega
  by_cases hy : 0 ≤ y
  · have hx : 0 ≤ x := by omega
    have z₁ : z ≤ 0 := by
      by_contra! h
      nlinarith
    have z₂ : -x-y ≤ z := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h rp, mul_le_mul_of_nonneg_right
        (show p ≤ r by omega) hx, mul_le_mul_of_nonneg_right hr.le hy]
    exact Or.inl (zero (by unfold fits; omega))
  by_cases hx : x ≤ 0
  · have z₁ : 0 ≤ z := by
      by_contra! h
      nlinarith
    have z₂ : z ≤ -x-y := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h rp, mul_le_mul_of_nonpos_right
        (show p ≤ r by omega) hx, mul_le_mul_of_nonpos_right hr.le (by omega : y ≤ 0)]
    exact Or.inl (zero (by unfold fits; omega))
  have z₁ : -x < z := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h rp.le,
      mul_lt_mul_of_pos_right (show p < r by omega) (by omega : 0 < x)]
  have z₂ : z < -y := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h rp.le,
      mul_lt_mul_of_pos_right hr (by omega : 0 < -y)]
  have ne : z ≠ 1-x := by
    intro he
    subst z
    nlinarith [mul_le_mul_of_nonneg_right (show p ≤ r by omega) (by omega : 0 ≤ x-1),
      mul_le_mul_of_nonneg_left (show 1 ≤ -y by omega) (show 0 ≤ q by omega)]
  by_cases h : x-y = n+2 ∧ z = -y-1
  · right
    refine ⟨h.1, Or.inr (Or.inr ?_)⟩
    rw [h.2] at e
    linarith
  by_cases big : x > n ∨ -y > n
  · right; refine ⟨by omega, ?_⟩; omega
  exact Or.inl (zero (by unfold fits; omega))

/- 两个奇偶类一起计数，避免分别计算半个矩形的大小。 -/
def key (p q r : ℤ) (hr : 0 < r) (u v : ℤ) : Fin 2 × Fin r.toNat :=
  let x := (u+v)/2
  let w := p*x + q*(u-x)
  (⟨((u+v)%2).toNat, by omega⟩,
   ⟨(w%r).toNat, by have := Int.emod_lt_of_pos w hr; omega⟩)

lemma compareKey {n p q r : ℤ} (hn : 0 ≤ n) (hp : 0 < p) (hq : p < q) (hr : q < r)
    (g : good n p q r) (pos : 0 < r)
    {u v s t : ℤ} (u₀ : 0 ≤ u) (u₁ : u ≤ n) (s₀ : 0 ≤ s) (s₁ : s ≤ n)
    (vt : t ≤ v) (vd : v-t ≤ n+2)
    (he : key p q r pos u v = key p q r pos s t) :
    (u = s ∧ v = t) ∨ (v-t = n+2 ∧
      ∃ x y : ℤ, x+y = u-s ∧ x-y = n+2 ∧ (x+y = n ∨ x+y = -n ∨ p*x - (r-q)*y = r)) := by
  have par := congrArg (fun a => a.1.val) he
  have res := congrArg (fun a => a.2.val) he
  dsimp [key] at par res
  let a := (u+v)/2
  let b := (s+t)/2
  let A := p*a + q*(u-a)
  let B := p*b + q*(s-b)
  have modEq : B ≡ A [ZMOD r] := by
    change (A%r).toNat = (B%r).toNat at res
    change B%r = A%r
    have := Int.emod_nonneg A pos.ne'
    have := Int.emod_nonneg B pos.ne'
    omega
  obtain ⟨z,hz⟩ := modEq.dvd
  let x := a-b
  let y := u-a-(s-b)
  have hx : x+y = u-s := by unfold x y; ring
  have hy : x-y = v-t := by unfold x y a b; omega
  have eq : p*x + q*y + r*(-z) = 0 := by
    unfold A B at hz
    unfold x y
    linarith
  rcases edge hn hp hq hr g x y (-z) eq (by omega) (by omega) (by omega) (by omega) with h|h
  · left; omega
  · exact Or.inr ⟨by omega, x,y,hx,h.1,h.2⟩

abbrev Box (n : ℕ) := Fin (n+1) × Fin (n+2)

def code (n : ℕ) (p q r : ℤ) (pos : 0 < r) (w : Box n) :=
  key p q r pos w.1.val w.2.val

lemma inject {n : ℕ} {p q r : ℤ} (hp : 0 < p) (hq : p < q) (hr : q < r)
    (g : good n p q r) (pos : 0 < r) : Function.Injective (code n p q r pos) := by
  have aux (a b : Box n) (h : b.2.val ≤ a.2.val)
      (e : code n p q r pos a = code n p q r pos b) : a = b := by
    unfold code at e
    have t := compareKey (by omega) hp hq hr g pos (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) e
    rcases t with t|⟨hbad,_⟩
    · apply Prod.ext <;> apply Fin.ext <;> omega
    · omega
  intro a b e
  rcases le_total b.2.val a.2.val with h|h
  · exact aux a b h e
  · exact (aux b a h e.symm).symm

lemma lower {n : ℕ} (hn : 1 < n) {p q r : ℤ} (hp : 0 ≤ p) (hq : p ≤ q) (hr : q ≤ r)
    (g : good n p q r) : ((n : ℤ)+1)*(n+2) ≤ 2*r := by
  obtain ⟨a,b,c⟩ := strict (by omega) hp hq hr g
  have h := Fintype.card_le_of_injective _ (inject a b c g (by omega))
  simp only [Box, Fintype.card_prod, Fintype.card_fin] at h
  have e : ((n : ℤ)+1)*(n+2) ≤ 2*(r.toNat : ℤ) := by exact_mod_cast h
  omega

lemma middle {m A B : ℤ} (hm : 0 < m) (ha : 0 < A) (hb : 0 < B)
    (h : m*A + (m+1)*B = m*(2*m+1)) : A = B := by
  have e : B = m*(2*m+1-A-B) := by linarith
  have lo : 1 ≤ 2*m+1-A-B := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos hm.le (show 2*m+1-A-B ≤ 0 by omega)
    omega
  have hi : 2*m+1-A-B ≤ 1 := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left (show 2 ≤ 2*m+1-A-B by omega) hm.le
    omega
  rw [show 2*m+1-A-B = 1 by omega, mul_one] at e
  omega

/- 奇数时若矩形填满每个余数，则在外侧一行的两个位置都能找到原像。
   它们给出的线性等式迫使 p = r-q，这会产生二骰碰撞。 -/
lemma oddGap {n : ℕ} {m : ℤ} (hn : 1 < n) (hm : (n : ℤ) = 2*m-1)
    {p q r : ℤ} (hp : 0 ≤ p) (hq : p ≤ q) (hr : q ≤ r)
    (g : good n p q r) : m*(2*m+1) < r := by
  obtain ⟨a,b,c⟩ := strict (by omega) hp hq hr g
  have pos : 0 < r := by omega
  have lb := lower hn hp hq hr g
  by_contra! bad
  have hR : r = m*(2*m+1) := by rw [hm] at lb; nlinarith
  have card : Fintype.card (Box n) = Fintype.card (Fin 2 × Fin r.toNat) := by
    simp only [Box, Fintype.card_prod, Fintype.card_fin]
    have e : ((n : ℤ)+1)*(n+2) = 2*(r.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg pos.le, hm, hR]
      ring
    exact_mod_cast e
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject a b c g pos, card⟩).2
  have aux (u : ℤ) (lu : 1 ≤ u) (hu : u ≤ n-2) :
      ∃ x y : ℤ, u-n ≤ x+y ∧ x+y ≤ u ∧ x-y = (n : ℤ)+2 ∧ p*x-(r-q)*y = r := by
    obtain ⟨w, hw⟩ := onto (key p q r pos u (n+2))
    unfold code at hw
    have res := compareKey (by omega) a b c g pos (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hw.symm
    rcases res with h|⟨h,x,y,xy,d,e⟩
    · omega
    · refine ⟨x,y,by omega,by omega,d,?_⟩
      omega
  obtain ⟨x,y,l₁,u₁,d₁,e₁⟩ := aux 1 (by omega) (by omega)
  obtain ⟨i,j,l₂,u₂,d₂,e₂⟩ := aux (n-2) (by omega) (by omega)
  have neq : p ≠ r-q := by
    intro h
    have := g 1 1 (-1) (by linarith) (by unfold fits; omega)
    omega
  have eq : (p-(r-q))*(x-i) = 0 := by
    linear_combination e₁ - e₂ - (r-q)*(d₁-d₂)
  have xi := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr neq)
  apply neq
  rcases (by omega : (x = m ∧ y = -(m+1)) ∨ (x = m+1 ∧ y = -m)) with h|h
  · rw [h.1,h.2] at e₁
    apply middle (m := m) (by omega) a (by omega)
    linarith
  · rw [h.1,h.2] at e₁
    symm
    apply middle (m := m) (by omega) (by omega) a
    linarith

/- 上界采用 Martin Fuller 的面标号。令 d 为最后两个面的差。
   若重复和的后三个计数差为 x,y,z，可交换两次掷骰使 y+z 非负。
   此时 y+z 只能是 0 或 1，后一种情形迫使 y 严格介于相邻整数之间。 -/
lemma upper {n d r k : ℤ} (hn : 1 ≤ n) (hd : n ≤ d) (hr : 0 < r)
    (h₂ : (d+1)*n < 2*r) (hl : (d-1)*k+n+1 < r) (hu : r+n < (d+1)*(k+1)) :
    good n 1 (r-d) r := by
  have aux (x y z : ℤ) (e : 1*x + (r-d)*y + r*z = 0)
      (f : fits n x y z) (t : 0 ≤ y+z) : x = 0 ∧ y = 0 ∧ z = 0 := by
    have f' : -n ≤ x ∧ y ≤ n ∧ -n ≤ x+z ∧ -n ≤ x+y ∧ x+y ≤ n := by
      unfold fits at f
      omega
    clear f
    have h : y+z ≤ 1 := by
      by_contra! bad
      nlinarith only [e,h₂,f'.1, mul_le_mul_of_nonneg_left
        (show 2 ≤ y+z by omega) hr.le, mul_le_mul_of_nonneg_left f'.2.1 (show 0 ≤ d by omega)]
    rcases (show y+z = 0 ∨ y+z = 1 by omega) with h0|h1
    · have eq : x = d*y := by linear_combination e - r*h0
      have hy : y = 0 := by
        rcases lt_trichotomy y 0 with hy|hy|hy
        · have := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) (show 0 ≤ d by omega)
          omega
        · exact hy
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show 0 ≤ d by omega)
          omega
      rw [hy, mul_zero] at eq
      omega
    · have eq : x + r = d*y := by linear_combination e - r*h1
      rcases le_or_gt y k with hy|hy
      · nlinarith only [hl, eq, h1, f'.2.2.1,
          mul_le_mul_of_nonneg_left hy (show 0 ≤ d-1 by omega)]
      · nlinarith only [hu, eq, f'.2.2.2.2,
          mul_le_mul_of_nonneg_left (show k+1 ≤ y by omega) (show 0 ≤ d+1 by omega)]
  intro x y z e f
  rcases le_total 0 (y+z) with h|h
  · exact aux x y z e f h
  · have f' : fits n (-x) (-y) (-z) := by
      simpa only [fits, neg_neg] using And.intro f.2 f.1
    have := aux (-x) (-y) (-z) (by linarith) f' (by omega)
    omega

lemma evenValue (m : ℕ) (hm : 1 ≤ m) :
    a (2*m) = 1 + ((m : ℤ)+1)*(2*m+1) := by
  have h : (1 : ℤ) ≤ m := by omega
  apply optimal (p := 1) (q := ((m : ℤ)+1)*(2*m+1) - 2*m)
  · unfold valid
    refine ⟨le_rfl, by norm_num, ?_, ?_⟩ <;> nlinarith
  · apply upper (k := (m : ℤ)+1) <;> push_cast <;> nlinarith
  · intro P Q R u v w g
    have := lower (by omega : 1 < 2*m) u v w g
    push_cast at this
    nlinarith

lemma oddValue (m : ℕ) (hm : 1 ≤ m) :
    a (2*m+1) = 1 + (((m : ℤ)+1)*(2*m+3)+1) := by
  have h : (1 : ℤ) ≤ m := by omega
  apply optimal (p := 1) (q := (((m : ℤ)+1)*(2*m+3)+1) - (2*m+2))
  · unfold valid
    refine ⟨le_rfl, by norm_num, ?_, ?_⟩ <;> nlinarith
  · apply upper (k := (m : ℤ)+1) <;> push_cast <;> nlinarith
  · intro P Q R u v w g
    have := oddGap (m := (m : ℤ)+1) (by omega : 1 < 2*m+1) (by omega) u v w g
    nlinarith

lemma formula (n : ℕ) (hn : 1 < n) :
    2 * a n = (n : ℤ)^2 + 3*n + 5 - (-1 : ℤ)^n := by
  obtain ⟨m, h | h⟩ : ∃ m : ℕ, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
  · subst n
    rw [evenValue m (by omega), pow_mul]
    push_cast
    norm_num
    ring
  · subst n
    rw [oddValue m (by omega), pow_succ (-1 : ℤ) (2*m), pow_mul]
    push_cast
    norm_num
    ring

lemma zeroValue : a 0 = 1 := by
  have e : a 0 = 1 + 0 := by
    apply optimal (p := 0) (q := 0)
    · unfold valid; omega
    · intro x y z _ f
      unfold fits at f
      omega
    · intros; omega
  exact e

lemma oneValue : a 1 = 4 := by
  change a 1 = 1 + 3
  apply optimal (p := 1) (q := 2)
  · unfold valid; omega
  · intro x y z e f
    unfold fits at f
    omega
  · intro P Q R hp hq hr g
    have := strict (by omega) hp hq hr g
    omega

lemma recFormula (n : ℕ) (hn : 5 < n) :
    a n = 2 * a (n-1) - 2 * a (n-3) + a (n-4) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+4 := ⟨n-4, by omega⟩
  rw [show m+4-1 = m+3 by omega, show m+4-3 = m+1 by omega,
    show m+4-4 = m by omega]
  have h₀ := formula m (by omega)
  have h₁ := formula (m+1) (by omega)
  have h₃ := formula (m+3) (by omega)
  have h₄ := formula (m+4) (by omega)
  simp only [pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h₁ h₃ h₄
  linarith

lemma initial : a 2 = 7 ∧ a 3 = 12 ∧ a 4 = 16 ∧ a 5 = 23 := by
  have a₂ := formula 2 (by decide)
  have a₃ := formula 3 (by decide)
  have a₄ := formula 4 (by decide)
  have a₅ := formula 5 (by decide)
  norm_num at a₂ a₃ a₄ a₅
  omega

open PowerSeries

lemma series :
    mk a * ((1 - X) ^ 3 * (1 + X)) = X ^ 5 - X ^ 4 - X ^ 2 + 2 * X + 1 := by
  rw [show mk a * ((1 - X) ^ 3 * (1 + X)) =
      mk a - mk a * X^1 - mk a * X^1 + mk a * X^3 + mk a * X^3 - mk a * X^4 by ring,
    show (2 * X : PowerSeries ℤ) = X^1 + X^1 by ring]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
  by_cases h : 5 < n
  · have r := recFormula n h
    split_ifs <;> omega
  · obtain ⟨h₂,h₃,h₄,h₅⟩ := initial
    have hn : n ≤ 5 := by omega
    interval_cases n <;> norm_num [zeroValue, oneValue, h₂, h₃, h₄, h₅]

end Dice227589

theorem OMA.solution : type_of% @OMA.S_oeis_a227589_c2.main :=
  ⟨Dice227589.formula, Dice227589.recFormula, Dice227589.series⟩
