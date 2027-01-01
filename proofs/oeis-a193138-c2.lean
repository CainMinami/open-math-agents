import OMAStatements.S_oeis_a193138_c2
open OMA.S_oeis_a193138_c2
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
  let : NeZero n := ⟨by omega⟩
  let m := n.sqrt
  let l := (n-1).sqrt
  let f : Fin (m+1) × Fin (l+1) → ZMod n := fun p =>
    r.val * p.1.val - p.2.val
  have hc : Fintype.card (ZMod n) < Fintype.card (Fin (m+1) × Fin (l+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hu : n < (m+1)^2 := Nat.lt_succ_sqrt' n
    have hv : n-1 < (l+1)^2 := Nat.lt_succ_sqrt' (n-1)
    by_cases h : m ≤ l
    · rw [pow_two] at hu
      exact lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (by omega))
    · have hw : n ≤ (l+1)^2 := by omega
      exact lt_of_le_of_lt hw (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hl : OnLine r x y := by
    unfold OnLine x y
    push_cast
    simp only [f] at he
    linear_combination he
  have hp : 0 < x^2+y^2 := by
    by_contra! hh
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    have hac : a.val = c.val := by unfold x at hx; omega
    have hbd : b.val = d.val := by unfold y at hy; omega
    exact hne (Prod.ext (Fin.ext hac) (Fin.ext hbd))
  have bx : x^2 ≤ n := by
    have hh : (m : ℤ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-x by unfold x; omega)
      (show 0 ≤ (m : ℤ)+x by unfold x; omega)]
  have by' : y^2 < n := by
    have hh : (l : ℤ)^2 < n := by
      exact_mod_cast (show l^2 < n from lt_of_le_of_lt (Nat.sqrt_le' (n-1)) (by omega))
    nlinarith [mul_nonneg (show 0 ≤ (l : ℤ)-y by unfold y; omega)
      (show 0 ≤ (l : ℤ)+y by unfold y; omega)]
  obtain ⟨t,ht⟩ := dot hl hl
  have ht' : x^2+y^2 = (n : ℤ)*t := by simpa [pow_two] using ht
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have h1 : t = 1 := by
    have : 0 < t := by by_contra! h; nlinarith
    by_contra h
    nlinarith [show 2 ≤ t by omega]
  rw [h1,mul_one] at ht'
  have hx : x ≠ 0 := by intro h; rw [h] at ht'; norm_num at ht'; omega
  have hy : y ≠ 0 := by
    intro h
    have hz := turn hl
    unfold OnLine at hz
    rw [h,Int.cast_zero,mul_zero,Int.cast_neg,eq_comm,neg_eq_zero] at hz
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp hz
    have hk' : k ≠ 0 := by intro e; simp [e] at hk; contradiction
    have hsq : 1 ≤ k^2 := by
      rcases lt_or_gt_of_ne hk' with hneg | hpos <;> nlinarith
    rw [hk,mul_pow] at bx
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℤ))]
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · exact ⟨-x,-y,turn (turn hl),by omega,by omega,by simpa [add_comm] using ht'⟩
  · exact ⟨y,-x,turn hl,k,by omega,by simpa [add_comm] using ht'⟩
  · exact ⟨-y,x,by simpa using turn (turn (turn hl)),by omega,h,by simpa [add_comm] using ht'⟩
  · exact ⟨x,y,hl,h,k,ht'⟩

lemma primitive (hn : 3 ≤ n) {r : Roots n} {x y : ℤ} (h : OnLine r x y)
    (e : x^2+y^2 = (n : ℤ)) : IsCoprime x y := by
  let : NeZero n := ⟨by omega⟩
  let a : ℤ := r.val.val
  have ha : (a : ZMod n) = r.val := by simp [a]
  have h₁ : (n : ℤ) ∣ x + a*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have k := turn h
    unfold OnLine at k
    push_cast
    rw [ha,k,Int.cast_neg,add_neg_cancel]
  have h₂ : (n : ℤ) ∣ y - a*x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold OnLine at h
    push_cast
    rw [ha,h,sub_self]
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨u,v,mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) ?_⟩
  linear_combination e - x*hu - y*hv

lemma uniqueVec {r : Roots n} {x y u v : ℤ}
    (h : OnLine r x y) (k : OnLine r u v)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (e : x^2+y^2 = (n : ℤ)) (g : u^2+v^2 = (n : ℤ)) :
    x = u ∧ y = v := by
  have low := Int.le_of_dvd (show 0 < x*u+y*v by positivity) (dot h k)
  have hh : (x-u)^2+(y-v)^2 ≤ 0 := by linarith
  constructor <;> nlinarith [sq_nonneg (x-u),sq_nonneg (y-v)]

lemma existsRoot {x y : ℤ} (e : x^2+y^2 = (n : ℤ)) (c : IsCoprime x y) :
    ∃ r : Roots n, OnLine r x y := by
  obtain ⟨a,b,h⟩ := c
  have hc := congrArg (fun t : ℤ => (t : ZMod n)) h
  have he := congrArg (fun t : ℤ => (t : ZMod n)) e
  push_cast at hc he
  have he0 : (x : ZMod n)^2 + (y : ZMod n)^2 = 0 := by simpa using he
  let z : ZMod n := a*y-b*x
  have h₁ : z*x = (y : ZMod n) := by
    unfold z
    linear_combination (y : ZMod n)*hc - (b : ZMod n)*he0
  have h₂ : z*y = -(x : ZMod n) := by
    unfold z
    linear_combination (a : ZMod n)*he0 - (x : ZMod n)*hc
  refine ⟨⟨z,?_⟩,h₁⟩
  linear_combination -(z^2+1)*hc + ((a : ZMod n)*z-b)*h₁ + ((b : ZMod n)*z+a)*h₂

lemma uniqueRoot {x y : ℤ} (c : IsCoprime x y) {r s : Roots n}
    (h : OnLine r x y) (k : OnLine s x y) : r = s := by
  obtain ⟨a,b,hc⟩ := c
  have he := congrArg (fun t : ℤ => (t : ZMod n)) hc
  push_cast at he
  have h' := turn h
  have k' := turn k
  unfold OnLine at *
  apply Subtype.ext
  linear_combination (s.val-r.val)*he + (a : ZMod n)*(h-k) + (b : ZMod n)*(h'-k')

def orient (p : Bool × Pairs n) : ℤ × ℤ :=
  if p.1 then p.2.val.swap else p.2.val

lemma valid (p : Bool × Pairs n) :
    0 < (orient p).1 ∧ 0 < (orient p).2 ∧
    (orient p).1^2+(orient p).2^2 = (n : ℤ) ∧ IsCoprime (orient p).1 (orient p).2 := by
  rcases p with ⟨b,⟨⟨x,y⟩,hx,hxy,e,c⟩⟩
  cases b
  · exact ⟨hx,hx.trans hxy,e,c⟩
  · exact ⟨hx.trans hxy,hx,by simpa [orient,add_comm] using e,c.symm⟩

lemma inj : Function.Injective (@orient n) := by
  rintro ⟨b,⟨⟨x,y⟩,hx,hxy,e,c⟩⟩ ⟨d,⟨⟨u,v⟩,hu,huv,g,a⟩⟩ h
  change x < y at hxy
  change u < v at huv
  cases b <;> cases d <;> simp [orient] at h ⊢ <;> omega

lemma surj (hn : 3 ≤ n) (r : Roots n) :
    ∃ p : Bool × Pairs n, OnLine r (orient p).1 (orient p).2 := by
  obtain ⟨x,y,h,hx,hy,e⟩ := small hn r
  have c := primitive hn h e
  rcases lt_trichotomy x y with hlt|he|hgt
  · exact ⟨⟨false,⟨(x,y),hx,hlt,e,c⟩⟩,h⟩
  · subst y
    obtain ⟨a,b,hab⟩ := c
    have hd : x ∣ 1 := ⟨a+b,by linear_combination -hab⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
    have : x = 1 := by omega
    rw [this] at e
    norm_num at e
    omega
  · exact ⟨⟨true,⟨(y,x),hy,hgt,by dsimp; rw [add_comm,e],c.symm⟩⟩,h⟩

end Satin
open Satin

theorem OMA.solution : type_of% @OMA.S_oeis_a193138_c2.main := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  have ex (p : Bool × Pairs n) : ∃ r : Roots n, OnLine r (orient p).1 (orient p).2 :=
    existsRoot (valid p).2.2.1 (valid p).2.2.2
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro p q he
      have h := hf p
      rw [he] at h
      obtain ⟨a,b,c,_⟩ := valid p
      obtain ⟨d,e,g,_⟩ := valid q
      have eq := uniqueVec h (hf q) a b d e c g
      exact inj (Prod.ext eq.1 eq.2)
    · intro r
      obtain ⟨p,h⟩ := surj hn r
      exact ⟨p,uniqueRoot (valid p).2.2.2 (hf p) h⟩
  have card := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at card
  change Nat.card (Roots n) / 2 = Nat.card (Pairs n)
  omega
