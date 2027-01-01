import OMAReductions.R_Green29_green_29_R1_H2_R2
import Mathlib

-- Reduction Green29.green_29.R1.H2.R2.H2.R1 of step Green29.green_29.R1.H2.R2.H2
-- Credit: @kumagi
-- Background: https://arxiv.org/abs/1301.7718, Problem 6.6

/-!
# Amplifying a single extra factor in a ternary product

H1 is proved below as threeCuts. Synchronize three successive factors
with the same finite set D by fixing the three offsets along a path.
The middle occurrence of D has the opposite orientation.

H2 asks for just four independent factors inside B B⁻¹ B, measured
only by their total volume. This is an open sufficient condition,
applied to arbitrary subsets B of T, not just difference sets.
There is no quotient-set condition on the four factors. We exclude
small sets by using a singleton and two low-growth regimes by proving
that the entire right difference set can serve as a fourth factor.

A gain of one can be iterated: after synchronizing the first three
positions the new word starts with D D⁻¹ D, where D is still in B.
The unused fourth factor, shifted by the final offset, is saved on
the right. Five repetitions give eight large factors inside T³.
Only then do we take quotients, to reach T⁶.
-/

open scoped Pointwise
open Finset

namespace OMA.R_Green29_green_29_R1_H2_R2_H2_R1

/-- Three successive cuts of a product. The loss depends on three
prefix sizes, with alternating left translations. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (B P Q R : Finset G),
    B.Nonempty → P.Nonempty → Q.Nonempty → R.Nonempty →
    ∃ D ⊆ B, ∃ z : G,
      B.card * (P.card * (Q.card * R.card)) ≤
        (B⁻¹ * P).card * ((P*Q).card * (B⁻¹ * (P*Q*R)).card) * D.card ∧
      D * D⁻¹ * D * ({z} : Finset G) ⊆ P*Q*R

/-- A one-factor gain at polynomial cost for sets of small fourth
alternating product. The factors may be located anywhere in G. -/
def H2 : Prop :=
  ∃ e : ℕ, ∀ (G : Type) [Group G] [DecidableEq G], (∃ x y : G, x*y ≠ y*x) →
    ∀ (B : Finset G), B.Nonempty → ∀ K : ℕ, 1 ≤ K →
    (B⁻¹ * (B * B⁻¹ * B)).card ≤ K * B.card →
    K^e < B.card → 2*B.card ≤ (B*B⁻¹*B).card →
    B.card + (B⁻¹*B).card ≤ (B⁻¹*(B*B⁻¹*B)).card →
    ¬ B*B⁻¹*B*(B⁻¹*B) ⊆ B*B⁻¹*B →
    ∃ P Q R S : Finset G,
      B.card^4 ≤ K^e * ((P.card * (Q.card * R.card)) * S.card) ∧
      P*Q*R*S ⊆ B*B⁻¹*B

variable {G : Type} [Group G] [DecidableEq G]

private theorem fiber {α β : Type} [DecidableEq β] (U : Finset α) (V : Finset β)
    (f : α → β) (hf : ∀ a ∈ U, f a ∈ V) (hv : V.Nonempty) :
    ∃ t ∈ V, U.card ≤ V.card * (U.filter fun a => f a = t).card := by
  obtain ⟨t,ht,h⟩ := exists_max_image V (fun y => (U.filter fun a => f a = y).card) hv
  refine ⟨t,ht,?_⟩
  calc
    _ = ∑ b ∈ V, (U.filter fun a => f a = b).card :=
      card_eq_sum_card_fiberwise (f := f) (fun a ha => hf a ha)
    _ ≤ ∑ _b ∈ V, (U.filter fun a => f a = t).card := sum_le_sum h
    _ = _ := by simp

theorem threeCuts : H1 := by
  intro G _ _ B P Q R hb hp hq hr
  let U := B ×ˢ (P ×ˢ (Q ×ˢ R))
  let V := (B⁻¹ * P) ×ˢ ((P*Q) ×ˢ (B⁻¹ * (P*Q*R)))
  let f : G × G × G × G → G × G × G := fun ⟨d,p,q,r⟩ =>
    (d⁻¹*p, p*q, d⁻¹*(p*q*r))
  have hf : ∀ a ∈ U, f a ∈ V := by
    rintro ⟨d,p,q,r⟩ h
    simp only [U,mem_product] at h
    have hi : d⁻¹ ∈ B⁻¹ := mem_inv.mpr ⟨d,h.1,rfl⟩
    have h₂ : p*q ∈ P*Q := mem_mul.mpr ⟨_,h.2.1,_,h.2.2.1,rfl⟩
    have h₃ : p*q*r ∈ P*Q*R := mem_mul.mpr ⟨_,h₂,_,h.2.2.2,rfl⟩
    exact mem_product.mpr ⟨mem_mul.mpr ⟨_,hi,_,h.2.1,rfl⟩,
      mem_product.mpr ⟨h₂,mem_mul.mpr ⟨_,hi,_,h₃,rfl⟩⟩⟩
  have hv : V.Nonempty := (hb.inv.mul hp).product
    ((hp.mul hq).product (hb.inv.mul ((hp.mul hq).mul hr)))
  obtain ⟨⟨x,y,z⟩,_,hc⟩ := fiber U V f hf hv
  let F := U.filter fun a => f a = (x,y,z)
  let D := F.image Prod.fst
  have eqs {d p q r : G} (h : (d,p,q,r) ∈ F) :
      d ∈ B ∧ p ∈ P ∧ q ∈ Q ∧ r ∈ R ∧
      p = d*x ∧ q = x⁻¹*d⁻¹*y ∧ r = y⁻¹*d*z := by
    simp only [F,U,mem_filter,mem_product,f,Prod.mk.injEq] at h
    refine ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,?_⟩
    rw [← h.2.1, ← h.2.2.1, ← h.2.2.2]
    exact ⟨by group, by group, by group⟩
  have inj : D.card = F.card := by
    apply card_image_of_injOn
    rintro ⟨a,p,q,r⟩ ha ⟨b,s,t,u⟩ hb' h
    change a = b at h
    subst b
    obtain ⟨_,_,_,_,e₁,e₂,e₃⟩ := eqs ha
    obtain ⟨_,_,_,_,e₄,e₅,e₆⟩ := eqs hb'
    rw [e₁,e₂,e₃,e₄,e₅,e₆]
  have rows : ∀ a ∈ D, a ∈ B ∧ a*x ∈ P ∧ x⁻¹*a⁻¹*y ∈ Q ∧ y⁻¹*a*z ∈ R := by
    intro a ha
    obtain ⟨⟨d,p,q,r⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hd,hp',hq',hr',rfl,rfl,rfl⟩ := eqs h
    exact ⟨hd,hp',hq',hr'⟩
  refine ⟨D,fun a ha => (rows a ha).1,z,?_,?_⟩
  · rw [inj]
    simpa only [F,U,V,card_product] using hc
  · intro w hw
    obtain ⟨u,hu,v,hv',rfl⟩ := mem_mul.mp hw
    obtain rfl := mem_singleton.mp hv'
    obtain ⟨s,hs,c,hc',rfl⟩ := mem_mul.mp hu
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_mul.mp hs
    obtain ⟨b,hbi,rfl⟩ := mem_inv.mp hb'
    exact mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,(rows a ha).2.1,_,(rows b hbi).2.2.1,rfl⟩,
      _,(rows c hc').2.2.2,by group⟩

private theorem volume {b d s v K e : ℕ} (hb : 0 < b) (hk : 1 ≤ K)
    (h : b^4 ≤ K^e * (v*s)) (ht : b*v ≤ K*b * (K*b * (K*b)) * d)
    (hd : d ≤ b) (hs : s ≤ K*b) :
    b ≤ K^(e+4)*d ∧ b ≤ K^(e+4)*s := by
  have h' : b^5 ≤ K^e * (K*b * (K*b * (K*b)) * d) * s := by
    calc
      b^5 = b * b^4 := by ring
      _ ≤ b * (K^e * (v*s)) := Nat.mul_le_mul_left _ h
      _ = K^e * (b*v) * s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b^4 by positivity)
    rw [← pow_succ]
    exact h'.trans ((Nat.mul_le_mul_left _ hs).trans_eq (by rw [pow_add]; ring))
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b^4 by positivity)
    rw [← pow_succ]
    have hd' := hd.trans (Nat.le_mul_of_pos_left b hk)
    exact h'.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd'))).trans_eq
      (by rw [pow_add]; ring))

/-- Restore a ternary prefix and retain the fourth factor. -/
private theorem normalize (cuts : H1) (B P Q R S : Finset G) (K e : ℕ)
    (hb : B.Nonempty) (hk : 1 ≤ K) (hg : (B⁻¹ * (B * B⁻¹ * B)).card ≤ K * B.card)
    (hv : B.card^4 ≤ K^e * ((P.card * (Q.card * R.card)) * S.card))
    (hi : P*Q*R*S ⊆ B*B⁻¹*B) :
    ∃ D ⊆ B, ∃ E : Finset G, B.card ≤ K^(e+4)*D.card ∧ B.card ≤ K^(e+4)*E.card ∧
      D*D⁻¹*D*E ⊆ B*B⁻¹*B := by
  have hpos := card_pos.mpr hb
  have h : 0 < K^e * ((P.card * (Q.card * R.card)) * S.card) :=
    lt_of_lt_of_le (by positivity) hv
  have h' := Nat.pos_of_mul_pos_left h
  have hs := card_pos.mp (Nat.pos_of_mul_pos_left h')
  have h'' := Nat.pos_of_mul_pos_right h'
  have hp := card_pos.mp (Nat.pos_of_mul_pos_right h'')
  have hqr := Nat.pos_of_mul_pos_left h''
  have hq := card_pos.mp (Nat.pos_of_mul_pos_right hqr)
  have hr := card_pos.mp (Nat.pos_of_mul_pos_left hqr)
  obtain ⟨D,hd,z,hc,hsub⟩ := cuts G B P Q R hb hp hq hr
  have hg' := (card_le_card (mul_subset_mul (Subset.refl B⁻¹) hi)).trans hg
  have h0 : (P*Q*R*S).card ≤ K*B.card :=
    (card_le_card_mul_left hb.inv).trans hg'
  have h1 : (B⁻¹*P).card ≤ K*B.card := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc] at hg'
    exact (card_le_card_mul_right hq).trans ((card_le_card_mul_right hr).trans
      ((card_le_card_mul_right hs).trans hg'))
  have h2 : (P*Q).card ≤ K*B.card :=
    (card_le_card_mul_right hr).trans ((card_le_card_mul_right hs).trans h0)
  have h3 : (B⁻¹*(P*Q*R)).card ≤ K*B.card := by
    rw [← mul_assoc] at hg'
    exact (card_le_card_mul_right hs).trans hg'
  have h4 : S.card ≤ K*B.card :=
    (card_le_card_mul_left ((hp.mul hq).mul hr)).trans h0
  have hm := hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)))
  obtain ⟨ha,he⟩ := volume hpos hk hv hm (card_le_card hd) h4
  refine ⟨D,hd,{z} * S,ha,by rw [card_singleton_mul]; exact he,?_⟩
  rw [← mul_assoc]
  exact (mul_subset_mul hsub (Subset.refl S)).trans hi

private theorem invDiff {B : Finset G} {x : G} (h : x ∈ B⁻¹*B) : x⁻¹ ∈ B⁻¹*B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
  obtain ⟨c,hc,rfl⟩ := mem_inv.mp ha
  exact mem_mul.mpr ⟨_,mem_inv.mpr ⟨b,hb,rfl⟩,_,hc,by simp⟩

/-- If either growth jump is too small, the whole right difference
set is available as the fourth factor, without any loss of size. -/
theorem saturation (B : Finset G)
    (small : (B*B⁻¹*B).card < 2*B.card ∨
      (B⁻¹*(B*B⁻¹*B)).card < B.card + (B⁻¹*B).card) :
    B*B⁻¹*B*(B⁻¹*B) ⊆ B*B⁻¹*B := by
  let U := B⁻¹*B
  change (B*B⁻¹*B).card < 2*B.card ∨ (B⁻¹*(B*B⁻¹*B)).card < B.card + U.card at small
  rw [mul_assoc B B⁻¹ B] at small ⊢
  change B*U*U ⊆ B*U
  rcases small with h | h
  · rw [mul_assoc]
    apply mul_subset_mul (Subset.refl B)
    intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hw
    have a : B * {x} ⊆ B * U := mul_subset_mul (Subset.refl B) (singleton_subset_iff.mpr hx)
    have b : B * {y⁻¹} ⊆ B * U :=
      mul_subset_mul (Subset.refl B) (singleton_subset_iff.mpr (invDiff hy))
    obtain ⟨t,ht⟩ := inter_nonempty_of_card_lt_card_add_card a b
      (by rw [card_mul_singleton,card_mul_singleton,← two_mul]; exact h)
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
    obtain ⟨c,hc,s,hs,rfl⟩ := mem_mul.mp h₁
    obtain rfl := mem_singleton.mp hs
    obtain ⟨d,hd,v,hv,he⟩ := mem_mul.mp h₂
    obtain rfl := mem_singleton.mp hv
    exact mem_mul.mpr ⟨_,mem_inv.mpr ⟨c,hc,rfl⟩,_,hd,by
      rw [← inv_mul_cancel_left c s,← he]; group⟩
  · intro w hw
    obtain ⟨v,hv,u,hu,rfl⟩ := mem_mul.mp hw
    have a : B⁻¹ * {v} ⊆ B⁻¹ * (B*U) :=
      mul_subset_mul (Subset.refl B⁻¹) (singleton_subset_iff.mpr hv)
    have b : U * {u⁻¹} ⊆ B⁻¹ * (B*U) := by
      rw [← mul_assoc B⁻¹ B U]
      exact mul_subset_mul (Subset.refl U) (singleton_subset_iff.mpr (invDiff hu))
    obtain ⟨t,ht⟩ := inter_nonempty_of_card_lt_card_add_card a b
      (by rw [card_mul_singleton,card_mul_singleton,card_inv]; exact h)
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
    obtain ⟨c,hc,s,hs,rfl⟩ := mem_mul.mp h₁
    obtain ⟨d,hd,rfl⟩ := mem_inv.mp hc
    obtain rfl := mem_singleton.mp hs
    obtain ⟨r,hr,z,hz,he⟩ := mem_mul.mp h₂
    obtain rfl := mem_singleton.mp hz
    exact mem_mul.mpr ⟨_,hd,_,hr,by
      rw [← mul_inv_cancel_left d s,← he]; group⟩

private theorem completeGain (gain : H2) :
  ∃ e : ℕ, ∀ (G : Type) [Group G] [DecidableEq G], (∃ x y : G, x*y ≠ y*x) →
    ∀ (B : Finset G), B.Nonempty → ∀ K : ℕ, 1 ≤ K →
    (B⁻¹ * (B * B⁻¹ * B)).card ≤ K * B.card →
    ∃ P Q R S : Finset G,
      B.card^4 ≤ K^e * ((P.card * (Q.card * R.card)) * S.card) ∧
      P*Q*R*S ⊆ B*B⁻¹*B := by
  obtain ⟨e,h⟩ := gain
  refine ⟨e,?_⟩
  intro G _ _ hnc B hb K hk hg
  by_cases hs : B.card ≤ K^e
  · refine ⟨B,B⁻¹,B,1,?_,by rw [mul_one]⟩
    rw [card_one,card_inv]
    exact (show B.card^4 = B.card * (B.card * (B.card * B.card) * 1) by ring).trans_le
      (Nat.mul_le_mul_right _ hs)
  by_cases hu : B*B⁻¹*B*(B⁻¹*B) ⊆ B*B⁻¹*B
  · refine ⟨B,B⁻¹,B,B⁻¹*B,?_,hu⟩
    rw [card_inv]
    calc
      B.card^4 = 1 * (B.card * (B.card * B.card) * B.card) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.one_le_pow _ _ hk)
        (Nat.mul_le_mul_left _ (card_le_card_mul_left hb.inv))
  have hj := mt (saturation B) hu
  push Not at hj
  exact h G hnc B hb K hk hg (lt_of_not_ge hs) hj.1 hj.2 hu

/-- Any fixed number of extra factors. The exponents for the dense
prefix and for the product of the suffix sizes are tracked separately. -/
theorem amplify (cuts : H1) (gain : H2) (n : ℕ) :
    ∃ d a : ℕ, ∀ (G : Type) [Group G] [DecidableEq G], (∃ x y : G, x*y ≠ y*x) →
      ∀ (T : Finset G), 1 ∈ T → T⁻¹ = T → ∀ M : ℕ, 1 ≤ M → (T^4).card ≤ M*T.card →
      ∃ B ⊆ T, B.Nonempty ∧ T.card ≤ M^d * B.card ∧
        ∃ l : List (Finset G), l.length = n ∧ l.prod.Nonempty ∧
          T.card^n ≤ M^a * (l.map Finset.card).prod ∧ B*B⁻¹*B*l.prod ⊆ T^3 := by
  obtain ⟨e,step⟩ := completeGain gain
  induction n with
  | zero =>
    refine ⟨0,0,?_⟩
    intro G _ _ _ T h1 hi M _ _
    refine ⟨T,Subset.rfl,⟨1,h1⟩,by simp,[],rfl,by simp,by simp,?_⟩
    simp only [List.prod_nil,mul_one,hi]
    rw [show (3:ℕ) = 2+1 by rfl, pow_succ,sq]
  | succ n ih =>
    obtain ⟨d,a,ih⟩ := ih
    let k := d+(1+d)*(e+4)
    refine ⟨k,a+k,?_⟩
    intro G _ _ hnc T h1 hi M hm hg
    obtain ⟨B,ht,hb,hc,l,hl,hp,hv,hsub⟩ := ih G hnc T h1 hi M hm hg
    have ht' := inv_subset_inv ht
    rw [hi] at ht'
    have hbound : (B⁻¹*(B*B⁻¹*B)).card ≤ M^(1+d)*B.card := by
      calc
        _ ≤ (T*(T*T*T)).card := card_le_card
          (mul_subset_mul ht' (mul_subset_mul (mul_subset_mul ht ht') ht))
        _ = (T^4).card := by rw [show (4:ℕ) = 3+1 by rfl,pow_succ' T 3,pow_succ T 2,sq]
        _ ≤ _ := hg.trans ((Nat.mul_le_mul_left _ hc).trans_eq (by rw [pow_add,pow_one,mul_assoc]))
    have hk : 1 ≤ M^(1+d) := Nat.one_le_pow _ _ hm
    obtain ⟨P,Q,R,S,hv',hi'⟩ := step G hnc B hb _ hk hbound
    obtain ⟨D,hd,E,hD,hE,hDE⟩ := normalize cuts B P Q R S _ e hb hk hbound hv' hi'
    have lift (u : ℕ) (h : B.card ≤ (M^(1+d))^(e+4) * u) : T.card ≤ M^k*u := by
      exact hc.trans ((Nat.mul_le_mul_left _ h).trans_eq
        (by unfold k; rw [pow_add M d,pow_mul M (1+d),mul_assoc]))
    have nz (U : Finset G) (h : T.card ≤ M^k*U.card) : U.Nonempty :=
      card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨1,h1⟩).trans_le h))
    refine ⟨D,hd.trans ht,nz D (lift _ hD),lift _ hD,E :: l,by simp [hl],
      by simpa only [List.prod_cons] using (nz E (lift _ hE)).mul hp,?_,?_⟩
    · rw [pow_succ,List.map_cons,List.prod_cons,pow_add]
      exact (Nat.mul_le_mul hv (lift _ hE)).trans_eq (by ring)
    · rw [List.prod_cons,← mul_assoc]
      exact (mul_subset_mul hDE (Subset.refl _)).trans hsub

private theorem flipProduct (A B : Finset G) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  ext u
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hv
    exact mem_mul.mpr ⟨_,mem_inv.mpr ⟨b,hb,rfl⟩,_,mem_inv.mpr ⟨a,ha,rfl⟩,by simp⟩
  · intro h
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp h
    obtain ⟨b,hb,rfl⟩ := mem_inv.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_inv.mp hw
    exact mem_inv.mpr ⟨_,mem_mul.mpr ⟨a,ha,b,hb,rfl⟩,by simp⟩

private theorem pairUp (B T : Finset G) (l : List (Finset G))
    (hl : l.length = 5) (hb : B.Nonempty) (hp : l.prod.Nonempty)
    (hi : T⁻¹ = T) (hsub : B*B⁻¹*B*l.prod ⊆ T^3) :
    ∃ L : List (Finset G × Finset G), L.length = 4 ∧
      (L.map (fun p => p.1.card*p.2.card)).prod = B.card^3 * (l.map Finset.card).prod ∧
      let U := (L.map (fun p => p.1*p.2)).prod
      U.Nonempty ∧ U * U⁻¹ ⊆ T^6 := by
  obtain ⟨A,l₁,rfl,h₁⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨C,l₂,rfl,h₂⟩ := List.length_eq_succ_iff.mp h₁
  obtain ⟨D,l₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp h₂
  obtain ⟨E,l₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp h₃
  obtain ⟨F,l₅,rfl,h₅⟩ := List.length_eq_succ_iff.mp h₄
  obtain rfl := List.length_eq_zero_iff.mp h₅
  let L := [(B,B⁻¹),(B,A),(C,D),(E,F)]
  refine ⟨L,rfl,?_,?_⟩
  · simp only [L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,card_inv]
    ring
  · have eq : (L.map (fun p => p.1*p.2)).prod =
        B*B⁻¹*B*([A,C,D,E,F] : List (Finset G)).prod := by
      simp [L,mul_assoc]
    dsimp only
    rw [eq]
    refine ⟨((hb.mul hb.inv).mul hb).mul hp,?_⟩
    have rev : (T^3)⁻¹ = T^3 := by
      rw [show (3:ℕ) = 2+1 by rfl,pow_succ T 2,sq,flipProduct,flipProduct,hi,mul_assoc]
    have h := inv_subset_inv hsub
    rw [rev] at h
    rw [show (6:ℕ) = 3+3 by rfl,pow_add]
    exact mul_subset_mul hsub h

theorem main : H1 → H2 → OMA.R_Green29_green_29_R1_H2_R2.H2 := by
  intro cuts gain
  obtain ⟨d,a,h⟩ := amplify cuts gain 5
  refine ⟨d*3+a,?_⟩
  intro G _ _ hnc X hx T M hm hg
  have hi : T⁻¹ = T := by unfold T; rw [flipProduct,inv_inv]
  obtain ⟨x,hx⟩ := hx
  have h1 : 1 ∈ T := mem_mul.mpr ⟨x,hx,_,mem_inv.mpr ⟨x,hx,rfl⟩,mul_inv_cancel _⟩
  have h4 := (card_le_card (pow_subset_pow_right h1 (by decide : 4 ≤ 7))).trans hg
  obtain ⟨B,_,hb,hc,l,hl,hp,hv,hsub⟩ := h G hnc T h1 hi M hm h4
  obtain ⟨L,hL,hvol,hU⟩ := pairUp B T l hl hb hp hi hsub
  refine ⟨L,hL,?_,hU⟩
  rw [hvol,show (8:ℕ) = 3+5 by rfl,pow_add T.card,pow_add M,pow_mul M d]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hc 3) hv).trans_eq (by rw [mul_pow]; ring)

end OMA.R_Green29_green_29_R1_H2_R2_H2_R1
