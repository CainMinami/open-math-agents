import OMAStatements.S_oeis_a193138_c2
namespace Satin
variable {n : ℕ}
abbrev Roots (n : ℕ) := {r : ZMod n // r ^ 2 = -1}
abbrev Pairs (n : ℕ) := {p : ℤ × ℤ // 0 < p.1 ∧ p.1 < p.2 ∧
    p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ∧ IsCoprime p.1 p.2}

def OnLine (r : Roots n) (x y : ℤ) := r.val * x = (y : ZMod n)

lemma turn {r : Roots n} {x y : ℤ} (h : OnLine r x y) : OnLine r y (-x) := by
  unfold OnLine at *
  rw [← h, ← mul_assoc, ← pow_two, r.property, Int.cast_neg, neg_one_mul]

lemma dot {r : Roots n} {x y u v : ℤ} (h : OnLine r x y) (k : OnLine r u v) :
    (n : ℤ) ∣ x*u+y*v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold OnLine at *
  push_cast
  rw [← h, ← k]
  linear_combination (x : ZMod n) * u * r.property

lemma small (hn : 3 ≤ n) (r : Roots n) :
    ∃ x y : ℤ, OnLine r x y ∧ 0 < x ∧ 0 < y ∧ x^2+y^2 = (n : ℤ) := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r.val
  obtain ⟨j,x,hx,hm,h⟩ := Real.exists_int_int_abs_mul_sub_le (a/n)
    (Nat.sqrt_pos.2 (show 0 < n by omega))
  let y := x*a-j*n
  have hl : OnLine r x y := by simp [OnLine,y,ha,mul_comm]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have bx : x^2 ≤ (n : ℤ) := (pow_le_pow_left₀ hx.le hm 2).trans (mod_cast n.sqrt_le')
  have by' : y^2 < (n : ℤ) := by
    have h' : |(y : ℝ)| * (n.sqrt+1) ≤ n := by
      rw [le_div_iff₀ (by positivity)] at h
      rw [show (y : ℝ) = n*(x*(a/n)-j) by simp [y]; field_simp, abs_mul, Nat.abs_cast]
      nlinarith
    have hs : (n : ℝ) < (n.sqrt+1)^2 := mod_cast n.lt_succ_sqrt'
    have := pow_le_pow_left₀ (by positivity) h' 2
    rw [mul_pow,sq_abs] at this
    exact_mod_cast lt_of_mul_lt_mul_right (show (y : ℝ)^2 * (n.sqrt+1)^2 < n * (n.sqrt+1)^2 by nlinarith) (sq_nonneg _)
  have ht := Int.eq_zero_of_abs_lt_dvd (dvd_sub (dot hl hl) dvd_rfl)
    (abs_lt.2 ⟨show -(n : ℤ) < x*x+y*y-n by nlinarith, by nlinarith⟩)
  have hy : y ≠ 0 := by
    intro h0
    have := Int.le_of_dvd hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x n).1
      (by simpa [OnLine,h0,eq_comm] using turn hl))
    nlinarith
  rcases lt_or_gt_of_ne hy with k|k
  · exact ⟨-y,x,by simpa using turn (turn (turn hl)),neg_pos.2 k,hx,by linear_combination ht⟩
  · exact ⟨x,y,hl,hx,k,by linear_combination ht⟩

lemma primitive (hn : 3 ≤ n) {r : Roots n} {x y : ℤ} (h : OnLine r x y)
    (e : x^2+y^2 = (n : ℤ)) : IsCoprime x y := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r.val
  have k : OnLine r 1 a := by simp [OnLine,ha]
  obtain ⟨u,hu⟩ := dot h k
  obtain ⟨v,hv⟩ := dot h (turn k)
  refine ⟨u,-v,mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) ?_⟩
  linear_combination e - x*hu + y*hv

lemma uniqueVec {r : Roots n} {x y u v : ℤ}
    (h : OnLine r x y) (k : OnLine r u v)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (e : x^2+y^2 = (n : ℤ)) (g : u^2+v^2 = (n : ℤ)) :
    x = u ∧ y = v := by
  have := Int.le_of_dvd (by positivity) (dot h k)
  constructor <;> nlinarith [sq_nonneg (x-u),sq_nonneg (y-v)]

lemma unit {x y : ℤ} (e : x^2+y^2 = (n : ℤ)) (c : IsCoprime x y) : IsUnit (x : ZMod n) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, ← e]
  simpa [pow_two,add_comm] using ((c.pow_right (n := 2)).add_mul_left_right x).symm

lemma existsRoot {x y : ℤ} (e : x^2+y^2 = (n : ℤ)) (c : IsCoprime x y) :
    ∃ r : Roots n, OnLine r x y := by
  obtain ⟨u,hu⟩ := unit e c
  have h := congrArg (Int.cast : ℤ → ZMod n) e
  simp [← hu] at h
  refine ⟨⟨y*↑u⁻¹,?_⟩,by simp [OnLine,← hu]⟩
  linear_combination (↑u⁻¹ : ZMod n)^2*h - (u*↑u⁻¹+1 : ZMod n)*u.mul_inv

def orient (p : Bool × Pairs n) : ℤ × ℤ :=
  cond p.1 p.2.val.swap p.2.val

lemma valid (p : Bool × Pairs n) :
    0 < (orient p).1 ∧ 0 < (orient p).2 ∧
    (orient p).1^2+(orient p).2^2 = (n : ℤ) ∧ IsCoprime (orient p).1 (orient p).2 := by
  rcases p with ⟨_|_,⟨x,y⟩,hx,hxy,e,c⟩
  · exact ⟨hx,hx.trans hxy,e,c⟩
  · exact ⟨hx.trans hxy,hx,by simpa [orient,add_comm] using e,c.symm⟩

lemma inj : Function.Injective (@orient n) := by
  rintro ⟨b,⟨x,y⟩,hx,hxy,e,c⟩ ⟨d,⟨u,v⟩,hu,huv,g,a⟩ h
  dsimp at hxy huv
  cases b <;> cases d <;> simp [orient] at h ⊢ <;> omega

lemma surj (hn : 3 ≤ n) (r : Roots n) :
    ∃ p : Bool × Pairs n, OnLine r (orient p).1 (orient p).2 := by
  obtain ⟨x,y,h,hx,hy,e⟩ := small hn r
  have c := primitive hn h e
  rcases lt_trichotomy x y with hlt|rfl|hgt
  · exact ⟨⟨false,⟨(x,y),hx,hlt,e,c⟩⟩,h⟩
  · rw [Int.isUnit_sq (isCoprime_self.1 c)] at e
    omega
  · exact ⟨⟨true,⟨(y,x),hy,hgt,by rwa [add_comm],c.symm⟩⟩,h⟩

end Satin

open Satin in
theorem OMA.solution : type_of% @OMA.S_oeis_a193138_c2.main := by
  intro n hn
  have ex (p : Bool × Pairs n) : ∃ r : Roots n, OnLine r (orient p).1 (orient p).2 :=
    existsRoot (valid p).2.2.1 (valid p).2.2.2
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro p q he
      obtain ⟨a,b,c,_⟩ := valid p
      obtain ⟨d,e,g,_⟩ := valid q
      have eq := uniqueVec (he ▸ hf p) (hf q) a b d e c g
      exact inj (Prod.ext eq.1 eq.2)
    · intro r
      obtain ⟨p,h⟩ := surj hn r
      exact ⟨p,Subtype.ext ((unit (valid p).2.2.1 (valid p).2.2.2).mul_right_cancel ((hf p).trans h.symm))⟩
  have card := Nat.card_eq_of_bijective f bij
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at card
  change Nat.card (Roots n) / 2 = Nat.card (Pairs n)
  omega
