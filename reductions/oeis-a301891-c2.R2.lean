import OMAStatements.S_oeis_a301891_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Algebra.Ring.Parity

-- Credit: @kumagi
/- Sun, OEIS A301891, Conjecture 1. Following the scaling observation by
@mattdax and the odd-base split of @Aranduil in R1, prescribe a SINGLE
weight at each base. In half-weight coordinates it lies in (11n/4,11n].
The sphere has squared radius at least 9n². Only two residues mod 65
are needed, as the remaining factor 2 follows from the norm.
The two branches have squared radii 6 and 2 mod 8 respectively. -/
namespace OMA.R_oeis_a301891_c2_R2
open OMA.S_oeis_a301891_c2

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 46 < n →
    ∀ j : ℕ, 2*4^j ≤ 11*n → 11*n < 4*(2*4^j) →
    let t := (2 : ℤ)*4^j
    let good := fun p : ℤ × ℤ × ℤ =>
      let a := p.1
      let b := p.2.1
      let c := p.2.2
      t^2 + a^2 + b^2 + c^2 = 130 * (n : ℤ)^2 ∧
        65 ∣ a - 17*t - 10*c ∧ 65 ∣ b + 10*t - 17*c ∧
        0 ≤ t - 3*a - 5*b - 15*c ∧ 0 ≤ 3*t + a + 15*b - 5*c ∧
        0 ≤ 5*t - 15*a + b + 3*c ∧ 0 ≤ 15*t + 5*a - 3*b + c
    ∃ p q, good p ∧ good q ∧ p ≠ q

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 23 < n →
    ∀ j : ℕ, 4*4^j ≤ 11*n → 11*n < 4*(4*4^j) →
    let t := (4 : ℤ)*4^j
    let good := fun p : ℤ × ℤ × ℤ =>
      let a := p.1
      let b := p.2.1
      let c := p.2.2
      t^2 + a^2 + b^2 + c^2 = 130 * (n : ℤ)^2 ∧
        65 ∣ a - 17*t - 10*c ∧ 65 ∣ b + 10*t - 17*c ∧
        0 ≤ t - 3*a - 5*b - 15*c ∧ 0 ≤ 3*t + a + 15*b - 5*c ∧
        0 ≤ 5*t - 15*a + b + 3*c ∧ 0 ≤ 15*t + 5*a - 3*b + c
    ∃ p q, good p ∧ good q ∧ p ≠ q

lemma sq_parity (x : ℤ) : (x^2) % 2 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h] <;> decide

lemma decode (n : ℕ) (t a b c : ℤ)
    (h : t^2 + a^2 + b^2 + c^2 = 130 * (n : ℤ)^2)
    (ha : 65 ∣ a - 17*t - 10*c) (hb : 65 ∣ b + 10*t - 17*c)
    (hx : 0 ≤ t - 3*a - 5*b - 15*c) (hy : 0 ≤ 3*t + a + 15*b - 5*c)
    (hz : 0 ≤ 5*t - 15*a + b + 3*c) (hw : 0 ≤ 15*t + 5*a - 3*b + c) :
    ∃ x y z w : ℕ, 2*n^2 = x^2 + y^2 + z^2 + w^2 ∧
      (x:ℤ) + 3*y + 5*z + 15*w = 2*t ∧
      -(3:ℤ)*x + y - 15*z + 5*w = 2*a ∧
      -(5:ℤ)*x + 15*y + z - 3*w = 2*b ∧
      -(15:ℤ)*x - 5*y + 3*z + w = 2*c := by
  have he : 2 ∣ t+a+b+c := by
    have := sq_parity t
    have h₁ := sq_parity a
    have h₂ := sq_parity b
    have h₃ := sq_parity c
    omega
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨d,hd⟩ := he
  obtain ⟨x,ex⟩ : ∃ x : ℕ, 130*(x:ℤ) = t-3*a-5*b-15*c :=
    ⟨((t-3*a-5*b-15*c)/130).toNat,by omega⟩
  obtain ⟨y,ey⟩ : ∃ y : ℕ, 130*(y:ℤ) = 3*t+a+15*b-5*c :=
    ⟨((3*t+a+15*b-5*c)/130).toNat,by omega⟩
  obtain ⟨z,ez⟩ : ∃ z : ℕ, 130*(z:ℤ) = 5*t-15*a+b+3*c :=
    ⟨((5*t-15*a+b+3*c)/130).toNat,by omega⟩
  obtain ⟨w,ew⟩ : ∃ w : ℕ, 130*(w:ℤ) = 15*t+5*a-3*b+c :=
    ⟨((15*t+5*a-3*b+c)/130).toNat,by omega⟩
  refine ⟨x,y,z,w,?_,by omega,by omega,by omega,by omega⟩
  zify
  apply mul_left_cancel₀ (show (130:ℤ)^2 ≠ 0 by decide)
  rw [mul_add, mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ex, ey, ez, ew]
  linear_combination -260*h

lemma window (s m : ℕ) (hs : 0 < s) (hm : s ≤ m) :
    ∃ j : ℕ, s * 4^j ≤ m ∧ m < 4*(s*4^j) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 4*s
    · exact ⟨0, by simpa, by simpa⟩
    obtain ⟨j,hj,hj'⟩ := ih (m/4) (by omega) (by omega)
    refine ⟨j+1, ?_⟩
    rw [pow_succ, ← mul_assoc]
    omega

lemma pair (n k r : ℕ) (t : ℤ) (hk : k = 1 ∨ k = 2)
    (hr : (k : ℤ)*(2*t) = 4^r)
    (h :
    let good := fun p : ℤ × ℤ × ℤ =>
      let a := p.1
      let b := p.2.1
      let c := p.2.2
      t^2 + a^2 + b^2 + c^2 = 130 * (n : ℤ)^2 ∧
        65 ∣ a - 17*t - 10*c ∧ 65 ∣ b + 10*t - 17*c ∧
        0 ≤ t - 3*a - 5*b - 15*c ∧ 0 ≤ 3*t + a + 15*b - 5*c ∧
        0 ≤ 5*t - 15*a + b + 3*c ∧ 0 ≤ 15*t + 5*a - 3*b + c
    ∃ p q, good p ∧ good q ∧ p ≠ q) :
    ∃ p q, Represents (k*n) p ∧ Represents (k*n) q ∧ p ≠ q := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨hp,ha,hb,hx,hy,hz,hw⟩,⟨hq,hd,he,hu,hv,hi,hj⟩,hne⟩ := h
  obtain ⟨x,y,z,w,h₁,h₂,h₃,h₄,h₅⟩ := decode n t a b c hp ha hb hx hy hz hw
  obtain ⟨u,v,i,j,g₁,g₂,g₃,g₄,g₅⟩ := decode n t d e f hq hd he hu hv hi hj
  have scale (x y z w : ℕ) (hn : 2*n^2 = x^2+y^2+z^2+w^2)
      (ht : (x:ℤ)+3*y+5*z+15*w = 2*t) :
      Represents (k*n) (k*x,k*y,k*z,k*w) := by
    refine ⟨?_,r,?_⟩
    · linear_combination k^2 * hn
    · zify
      rw [← hr, ← ht]
      ring
  refine ⟨_,_,scale x y z w h₁ h₂,scale u v i j g₁ g₂,?_⟩
  intro heq
  apply hne
  simp only [Prod.mk.injEq] at heq ⊢
  rcases hk with rfl | rfl <;> omega

-- Direct certificates for the small bases. Each row stores two tuples
-- with the corresponding exponents. A multiple of four needs no row.
lemma small (n : ℕ) (hn : 0 < n) (hu : n ≤ 46) (h4 : ¬ 4 ∣ n) :
    (∃ t, Represents n t) ∧ ((∃! t, Represents n t) →
      n ∈ ({2,3,6,10,38} : Finset ℕ)) := by
  let rows : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
    ((1,0,0,1,2),(1,1,0,0,1)),
    ((0,2,2,0,2),(0,2,2,0,2)),
    ((1,1,0,4,3),(1,1,0,4,3)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((1,6,3,2,3),(4,5,0,3,3)),
    ((0,8,2,2,3),(0,8,2,2,3)),
    ((4,0,9,1,3),(6,6,5,1,3)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((6,11,2,1,3),(8,7,7,0,3)),
    ((10,8,6,0,3),(10,8,6,0,3)),
    ((4,15,0,1,3),(15,3,2,2,3)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((0,12,5,13,4),(3,11,8,12,4)),
    ((4,14,6,12,4),(10,2,12,12,4)),
    ((1,5,18,10,4),(3,16,8,11,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((2,3,22,9,4),(2,18,13,9,4)),
    ((0,22,8,10,4),(2,18,16,8,4)),
    ((0,12,23,7,4),(4,9,24,7,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((10,2,27,7,4),(11,10,25,6,4)),
    ((4,4,30,6,4),(16,10,24,6,4)),
    ((4,24,21,5,4),(15,27,2,10,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((1,30,18,5,4),(6,30,17,5,4)),
    ((4,34,12,6,4),(6,30,20,4,4)),
    ((0,37,5,8,4),(8,36,7,7,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((1,40,0,9,4),(4,24,33,1,4)),
    ((4,4,42,2,4),(12,38,14,4,4)),
    ((1,20,39,0,4),(1,25,36,0,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((1,40,24,1,4),(3,46,2,7,4)),
    ((6,40,26,0,4),(22,8,42,0,4)),
    ((7,48,9,4,4),(19,44,12,3,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((0,47,23,0,4),(12,48,17,1,4)),
    ((34,34,24,0,4),(34,34,24,0,4)),
    ((37,38,15,2,4),(41,20,31,0,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((19,54,9,2,4),(36,45,5,4,4)),
    ((12,58,2,4,4),(18,56,8,2,4)),
    ((37,48,0,5,4),(37,48,3,4,4)),
    ((0,0,0,0,0),(0,0,0,0,0)),
    ((0,13,20,59,5),(2,9,22,59,5)),
    ((0,18,8,62,5),(4,20,30,54,5))]
  let coords := fun (p : ℕ × ℕ × ℕ × ℕ × ℕ) => (p.1,p.2.1,p.2.2.1,p.2.2.2.1)
  let valid := fun (m : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (x,y,z,w,j) := p
    2*m^2 = x^2+y^2+z^2+w^2 ∧ x+3*y+5*z+15*w = 4^j
  have table : ∀ k : Fin 46,
      let m := k.val + 1
      let r := rows[k.val]!
      4 ∣ m ∨ (valid m r.1 ∧ valid m r.2 ∧
        (coords r.1 ≠ coords r.2 ∨ m ∈ ({2,3,6,10,38} : Finset ℕ))) := by
    decide +kernel
  have row := table ⟨n-1,by omega⟩
  dsimp only at row
  rw [Nat.sub_add_cancel hn] at row
  obtain ⟨ha,hb,hor⟩ := row.resolve_left h4
  have sound : ∀ p, valid n p → Represents n (coords p) := by
    rintro ⟨x,y,z,w,j⟩ h
    exact ⟨h.1,j,h.2⟩
  refine ⟨⟨_,sound _ ha⟩,?_⟩
  rintro ⟨t,_,uniq⟩
  exact hor.resolve_left (not_not.mpr ((uniq _ (sound _ ha)).trans (uniq _ (sound _ hb)).symm))

-- Scaling and uniqueness descent adapted from @Aranduil, R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a301891-c2.R1.lean#L213-L239 (via LTS Wiki)
lemma lift_four (n x y z w : ℕ) (h : Represents n (x,y,z,w)) :
    Represents (4*n) (4*x,4*y,4*z,4*w) := by
  obtain ⟨he,j,hj⟩ := h
  refine ⟨?_,j+1,?_⟩
  · rw [show 2*(4*n)^2 = 16*(2*n^2) by ring, he]
    ring
  · rw [pow_succ, ← hj]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301891_c2.main := by
  intro odd_case twice_case n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      obtain ⟨⟨⟨x,y,z,w⟩,ht⟩,single⟩ := ih m (by omega) (by omega)
      refine ⟨⟨_,lift_four m x y z w ht⟩, ?_⟩
      rintro ⟨t,_,uniq⟩
      have unique : ∃! v, Represents m v := by
        refine ⟨(x,y,z,w),ht,?_⟩
        rintro ⟨a,b,c,d⟩ hv
        have eq := (uniq _ (lift_four m a b c d hv)).trans
          (uniq _ (lift_four m x y z w ht)).symm
        simp only [Prod.mk.injEq] at eq ⊢
        omega
      obtain ⟨k,s,hs,hm⟩ := single unique
      exact ⟨k+1,s,hs,by rw [hm,pow_succ]; ring⟩
    by_cases h : n ≤ 46
    · obtain ⟨pos,single⟩ := small n hn h h4
      exact ⟨pos, fun hu => ⟨0,n,single hu,by simp⟩⟩
    have two : ∃ p q, Represents n p ∧ Represents n q ∧ p ≠ q := by
      rcases Nat.even_or_odd n with he | ho
      · obtain ⟨m,rfl⟩ := he
        rw [← two_mul]
        have hm : Odd m := ⟨m/2, by omega⟩
        obtain ⟨j,l,u⟩ := window 4 (11*m) (by decide) (by omega)
        exact pair m 2 (j+2) (4*4^j) (.inr rfl) (by push_cast; rw [pow_add]; ring)
          (twice_case m hm (by omega) j l u)
      · obtain ⟨j,l,u⟩ := window 2 (11*n) (by decide) (by omega)
        simpa only [one_mul] using pair n 1 (j+1) (2*4^j) (.inl rfl)
          (by push_cast; rw [pow_succ]; ring) (odd_case n ho (by omega) j l u)
    obtain ⟨p,q,hp,hq,ne⟩ := two
    refine ⟨⟨p,hp⟩,?_⟩
    rintro ⟨v,_,uniq⟩
    exact (ne ((uniq p hp).trans (uniq q hq).symm)).elim

end OMA.R_oeis_a301891_c2_R2
