import OMAReductions.R_oeis_a351871_R2

-- Reduction oeis-a351871.R2.H2.R1 of step oeis-a351871.R2.H2.
-- Credit: @Mate30012

/-!
# Mixed direct-return tails and residue traps

In a mixed orbit, consider three-step blocks whose first two gcds equal one.
An uninterrupted tail of these blocks starts each block with an even, odd
pair x,y and has third gcd d=gcd(x,y+1). The next pair is
(x+2(y+1), d+(2x+3y+3)/d). On shifted residues (x+3,y+1) modulo three,
the allowed edges have a finite rank, strictly decreasing on every
non-loop edge. The only loops are 00 with d=0 and 20 with d=1 modulo three.
Thus no periodicity assumption is needed to obtain an eventual residue
trap. Odd divisors of third gcds also cannot disappear for just one block.

The first two hypotheses ask for bounds on third gcds in these two
narrower trapped tails. The third handles the complementary orbits with
no uninterrupted tail of such blocks. Unit labels and finitely many
initial labels cause no additional boundedness obligation.

Source: OEIS A351871; Robert Gerbicz's conjecture (Sep 2022).
The positive mixed parity invariant follows the argument in
@istamenkovic, reduction oeis-a351871.R1.H2.R1 (Apache-2.0).
-/

namespace OMA.R_oeis_a351871_R2_H2_R1
open OMA.S_oeis_a351871

/-- The finite three-residue transition, including a strict rank for every
    non-loop edge and the exact list of loops. -/
theorem finite_rank : ∀ X Y D U V : Fin 3,
    (Y.val=1 → X.val=1) →
    (D.val=0 ↔ X.val=0 ∧ Y.val=0) →
    U.val=(X.val+2*Y.val)%3 →
    (D.val*V.val)%3=(D.val*(D.val+1)+2*X.val)%3 →
    let rank := fun k : Nat => match k with
      | 0 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 6 | 8 => 5 | _ => 0
    let s := 3*X.val+Y.val
    let t := 3*U.val+V.val
    rank t ≤ rank s ∧ (s ≠ t → rank t < rank s) ∧
      (s=t → (s=0 ∧ D.val=0) ∨ (s=6 ∧ D.val=1)) := by decide

/-- Residue constraints follow from the exact direct-return formulas. -/
theorem arithmetic_residues (x y d a b : Nat)
    (hfirst : x.gcd y=1) (hsecond : (x+1).gcd y=1)
    (hd : d=x.gcd (y+1)) (ha : a=x+2*(y+1))
    (hb : d*(b+1)=d*(d+1)+2*x+3*(y+1)) :
    ((y+1)%3=1 → (x+3)%3=1) ∧
    (d%3=0 ↔ (x+3)%3=0 ∧ (y+1)%3=0) ∧
    (a+3)%3=((x+3)%3+2*((y+1)%3))%3 ∧
    ((d%3)*((b+1)%3))%3=((d%3)*(d%3+1)+2*((x+3)%3))%3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hy
    have dy : 3 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    rcases hx with hx0 | hx1 | hx2
    · have dx : 3 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr hx0
      have hbad := Nat.dvd_gcd dx dy
      rw [hfirst] at hbad
      omega
    · omega
    · have dx : 3 ∣ x+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hbad := Nat.dvd_gcd dx dy
      rw [hsecond] at hbad
      omega
  · constructor
    · intro h
      have dd : 3 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr h
      have dx : 3 ∣ x := Nat.dvd_trans dd (by rw [hd]; exact Nat.gcd_dvd_left x (y+1))
      have dy : 3 ∣ y+1 := Nat.dvd_trans dd (by rw [hd]; exact Nat.gcd_dvd_right x (y+1))
      have hx := Nat.dvd_iff_mod_eq_zero.mp dx
      have hy := Nat.dvd_iff_mod_eq_zero.mp dy
      exact ⟨by omega,hy⟩
    · rintro ⟨hx,hy⟩
      have dx : 3 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have dy : 3 ∣ y+1 := Nat.dvd_iff_mod_eq_zero.mpr hy
      rw [hd]
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_gcd dx dy)
  · omega
  · have hh := congrArg (fun n : Nat => n%3) hb
    change (d*(b+1))%3=(d*(d+1)+2*x+3*(y+1))%3 at hh
    rw [Nat.mul_mod d (b+1), Nat.add_mod (d*(d+1)+2*x) (3*(y+1)),
        Nat.add_mod (d*(d+1)) (2*x), Nat.mul_mod d (d+1)] at hh
    have hsplit : d%3=0 ∨ d%3=1 ∨ d%3=2 := by omega
    rcases hsplit with h0 | h1 | h2
    · rw [h0] at hh ⊢
      omega
    · rw [h1] at hh ⊢
      omega
    · rw [h2] at hh ⊢
      omega

/-- Algebra of the actual recurrence for three successive steps, assuming
    the first two gcds are one. -/
theorem direct_formulas (x y i : Nat)
    (hfirst : (st x y i).1.gcd (st x y i).2=1)
    (hsecond : (st x y (i+1)).1.gcd (st x y (i+1)).2=1) :
    let a := (st x y i).1
    let b := (st x y i).2
    let f := (st x y (i+3)).1
    let z := (st x y (i+3)).2
    let d := (st x y (i+2)).1.gcd (st x y (i+2)).2
    (a+1).gcd b=1 ∧ d=a.gcd (b+1) ∧ f=a+2*(b+1) ∧
      d*(z+1)=d*(d+1)+2*a+3*(b+1) := by
  let a := (st x y i).1
  let b := (st x y i).2
  let e := a.gcd b+(a+b)/a.gcd b
  let f := b.gcd e+(b+e)/b.gcd e
  let d := e.gcd f
  let z := d+(e+f)/d
  change a.gcd b=1 at hfirst
  change b.gcd e=1 at hsecond
  change (a+1).gcd b=1 ∧ d=a.gcd (b+1) ∧ f=a+2*(b+1) ∧
      d*(z+1)=d*(d+1)+2*a+3*(b+1)
  have he : e=a+b+1 := by
    change a.gcd b+(a+b)/a.gcd b=a+b+1
    rw [hfirst,Nat.div_one]
    omega
  have hf : f=a+2*(b+1) := by
    change b.gcd e+(b+e)/b.gcd e=a+2*(b+1)
    rw [hsecond,Nat.div_one]
    omega
  have hsecond' : (a+1).gcd b=1 := by
    rw [Nat.gcd_comm]
    rw [he,show a+b+1=(a+1)+b by omega,Nat.gcd_add_self_right] at hsecond
    exact hsecond
  have hd : d=a.gcd (b+1) := by
    change e.gcd f=a.gcd (b+1)
    rw [show f=(b+1)+e by omega,Nat.gcd_add_self_right,Nat.gcd_comm e (b+1)]
    rw [he,show a+b+1=a+(b+1) by omega,Nat.gcd_add_self_right,Nat.gcd_comm (b+1) a]
  have hsum : d ∣ e+f := Nat.dvd_add (Nat.gcd_dvd_left e f) (Nat.gcd_dvd_right e f)
  have hm : (e+f)/d*d=e+f := Nat.div_mul_cancel hsum
  have hz : z=d+(e+f)/d := rfl
  have hrel : d*(z+1)=d*(d+1)+2*a+3*(b+1) := by
    rw [hz,show d+(e+f)/d+1=(d+1)+(e+f)/d by omega,Nat.mul_add,
        Nat.mul_comm d ((e+f)/d),hm]
    omega
  exact ⟨hsecond',hd,hf,hrel⟩

/-- A natural-valued rank that decreases strictly on state changes forces
    eventual constancy of the states. -/
private theorem stable_aux (k : Nat) :
    ∀ (s r : Nat → Nat), (∀ n, r (n+1) ≤ r n) →
    (∀ n, s n ≠ s (n+1) → r (n+1) < r n) →
    r 0 ≤ k → ∃ N, ∀ n, s (N+n)=s N := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s r hmono hstrict hk
    by_cases hall : ∀ n, s n=s (n+1)
    · refine ⟨0,?_⟩
      intro n
      rw [Nat.zero_add]
      induction n with
      | zero => rfl
      | succ n ih => exact (hall n).symm.trans ih
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp hall
      have hle : ∀ n, r n ≤ r 0 := by
        intro n
        induction n with
        | zero => exact Nat.le_refl _
        | succ n ih => exact Nat.le_trans (hmono n) ih
      have hlt : r (i+1) < k := Nat.lt_of_lt_of_le (hstrict i hi) (Nat.le_trans (hle i) hk)
      let s₁ := fun n => s (i+1+n)
      let r₁ := fun n => r (i+1+n)
      have hm (n : Nat) : r₁ (n+1) ≤ r₁ n := by
        simpa only [r₁,Nat.add_assoc] using hmono (i+1+n)
      have hs (n : Nat) (hne : s₁ n ≠ s₁ (n+1)) : r₁ (n+1) < r₁ n := by
        have hne' : s (i+1+n) ≠ s ((i+1+n)+1) := by
          simpa only [s₁,Nat.add_assoc] using hne
        simpa only [r₁,Nat.add_assoc] using hstrict (i+1+n) hne'
      have hz : r₁ 0 ≤ r (i+1) := by simp [r₁]
      obtain ⟨N,hN⟩ := ih (r (i+1)) hlt s₁ r₁ hm hs hz
      exact ⟨i+1+N,fun n => by simpa only [s₁,Nat.add_assoc] using hN n⟩

theorem eventual_constancy (s r : Nat → Nat)
    (hmono : ∀ n, r (n+1) ≤ r n)
    (hstrict : ∀ n, s n ≠ s (n+1) → r (n+1) < r n) :
    ∃ N, ∀ n, s (N+n)=s N :=
  stable_aux (r 0) s r hmono hstrict (Nat.le_refl _)

/-- Every uninterrupted succession of raw triples with first two unit gcds
    eventually lies in one of the two residue traps. -/
theorem eventual_traps (x y T : Nat)
    (good : ∀ n, let i := T+3*n
      (st x y i).1.gcd (st x y i).2=1 ∧
      (st x y (i+1)).1.gcd (st x y (i+1)).2=1) :
    (∃ N, ∀ n, let i := T+3*(N+n)
      (st x y i).1%3=0 ∧ (st x y i).2%3=2 ∧
      ((st x y (i+2)).1.gcd (st x y (i+2)).2)%3=0) ∨
    (∃ N, ∀ n, let i := T+3*(N+n)
      (st x y i).1%3=2 ∧ (st x y i).2%3=2 ∧
      ((st x y (i+2)).1.gcd (st x y (i+2)).2)%3=1) := by
  let a := fun n => (st x y (T+3*n)).1
  let b := fun n => (st x y (T+3*n)).2
  let d := fun n => (st x y (T+3*n+2)).1.gcd (st x y (T+3*n+2)).2
  let s := fun n => 3*((a n+3)%3)+((b n+1)%3)
  let rank := fun k : Nat => match k with
      | 0 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 6 | 8 => 5 | _ => 0
  let r := fun n => rank (s n)
  have transition (n : Nat) : r (n+1) ≤ r n ∧
      (s n ≠ s (n+1) → r (n+1) < r n) ∧
      (s n=s (n+1) → (s n=0 ∧ d n%3=0) ∨ (s n=6 ∧ d n%3=1)) := by
    obtain ⟨hsecond,hd,ha,hb⟩ := direct_formulas x y (T+3*n) (good n).1 (good n).2
    have hi : T+3*n+3=T+3*(n+1) := by omega
    rw [hi] at ha hb
    have hr := arithmetic_residues (a n) (b n) (d n) (a (n+1)) (b (n+1))
      (good n).1 hsecond hd ha hb
    let X : Fin 3 := ⟨(a n+3)%3,by omega⟩
    let Y : Fin 3 := ⟨(b n+1)%3,by omega⟩
    let D : Fin 3 := ⟨d n%3,by omega⟩
    let U : Fin 3 := ⟨(a (n+1)+3)%3,by omega⟩
    let V : Fin 3 := ⟨(b (n+1)+1)%3,by omega⟩
    have hf := finite_rank X Y D U V hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    exact hf
  obtain ⟨N,hN⟩ := eventual_constancy s r (fun n => (transition n).1) (fun n => (transition n).2.1)
  have hloop (n : Nat) : (s (N+n)=0 ∧ d (N+n)%3=0) ∨ (s (N+n)=6 ∧ d (N+n)%3=1) := by
    apply (transition (N+n)).2.2
    rw [hN n,show N+n+1=N+(n+1) by omega,hN (n+1)]
  rcases hloop 0 with h0 | h1
  · left
    refine ⟨N,?_⟩
    intro n
    have st0 : s (N+n)=0 := by rw [hN n]; simpa using h0.1
    have hd0 : d (N+n)%3=0 := by
      rcases hloop n with h|h
      · exact h.2
      · omega
    change 3*((a (N+n)+3)%3)+((b (N+n)+1)%3)=0 at st0
    change a (N+n)%3=0 ∧ b (N+n)%3=2 ∧ d (N+n)%3=0
    exact ⟨by omega,by omega,hd0⟩
  · right
    refine ⟨N,?_⟩
    intro n
    have st6 : s (N+n)=6 := by rw [hN n]; simpa using h1.1
    have hd1 : d (N+n)%3=1 := by
      rcases hloop n with h|h
      · omega
      · exact h.2
    change 3*((a (N+n)+3)%3)+((b (N+n)+1)%3)=6 at st6
    change a (N+n)%3=2 ∧ b (N+n)%3=2 ∧ d (N+n)%3=1
    exact ⟨by omega,by omega,hd1⟩

/-- A divisor coprime to two cannot disappear at just the middle of
    three consecutive direct-return labels. -/
theorem odd_divisor_gap (m X Y A B C D : Nat) (hm : m.gcd 2=1)
    (hstep₁ : A=X+2*Y) (hstep₂ : C=A+2*B)
    (hleft : m ∣ X.gcd Y) (hright : m ∣ C.gcd D) : m ∣ A.gcd B := by
  have hx : m ∣ X := Nat.dvd_trans hleft (Nat.gcd_dvd_left X Y)
  have hy : m ∣ Y := Nat.dvd_trans hleft (Nat.gcd_dvd_right X Y)
  have ha : m ∣ A := by rw [hstep₁]; exact Nat.dvd_add hx (Nat.dvd_mul_left_of_dvd hy 2)
  have hc : m ∣ C := Nat.dvd_trans hright (Nat.gcd_dvd_left C D)
  rw [hstep₂] at hc
  have h2b : m ∣ 2*B := (Nat.dvd_add_iff_right ha).mpr hc
  have hgb : m ∣ m.gcd 2*B := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h2b
  have hb : m ∣ B := by simpa [hm] using hgb
  exact Nat.dvd_gcd ha hb

theorem actual_gap (x y T : Nat)
    (good : ∀ n, let i := T+3*n
      (st x y i).1.gcd (st x y i).2=1 ∧
      (st x y (i+1)).1.gcd (st x y (i+1)).2=1) :
    ∀ n m, m.gcd 2=1 →
      m ∣ (st x y (T+3*n+2)).1.gcd (st x y (T+3*n+2)).2 →
      m ∣ (st x y (T+3*(n+2)+2)).1.gcd (st x y (T+3*(n+2)+2)).2 →
      m ∣ (st x y (T+3*(n+1)+2)).1.gcd (st x y (T+3*(n+1)+2)).2 := by
  intro n m hm hleft hright
  obtain ⟨_,hd₀,hstep₀,_⟩ := direct_formulas x y (T+3*n) (good n).1 (good n).2
  obtain ⟨_,hd₁,hstep₁,_⟩ := direct_formulas x y (T+3*(n+1)) (good (n+1)).1 (good (n+1)).2
  obtain ⟨_,hd₂,_,_⟩ := direct_formulas x y (T+3*(n+2)) (good (n+2)).1 (good (n+2)).2
  rw [show T+3*n+3=T+3*(n+1) by omega] at hstep₀
  rw [show T+3*(n+1)+3=T+3*(n+2) by omega] at hstep₁
  rw [hd₀] at hleft
  rw [hd₂] at hright
  rw [hd₁]
  exact odd_divisor_gap m _ _ _ _ _ _ hm hstep₀ hstep₁ hleft hright

/-- Positive mixed pairs stay positive and mixed. -/
private theorem mixed_pair {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (hm : ¬ (Odd x ∧ Odd y)) (n : Nat) :
    0 < (st x y n).1 ∧ 0 < (st x y n).2 ∧
      ¬ (Odd (st x y n).1 ∧ Odd (st x y n).2) := by
  induction n with
  | zero => exact ⟨hx,hy,hm⟩
  | succ n ih =>
    let a := (st x y n).1
    let b := (st x y n).2
    let g := a.gcd b
    let c := g+(a+b)/g
    change 0<b ∧ 0<c ∧ ¬ (Odd b ∧ Odd c)
    have hg : 0<g := Nat.gcd_pos_of_pos_left _ ih.1
    refine ⟨ih.2.1,Nat.add_pos_left hg _,?_⟩
    rintro ⟨ob,oc⟩
    have og : Odd g := ob.of_dvd_nat (Nat.gcd_dvd_right a b)
    have dv : g ∣ a+b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    have mul : (a+b)/g*g=a+b := Nat.div_mul_cancel dv
    have he : g*c=g^2+a+b := by
      change g*(g+(a+b)/g)=g^2+a+b
      rw [Nat.mul_add,Nat.mul_comm g ((a+b)/g),mul,pow_two]
      omega
    have h₁ := Nat.odd_iff.mp (show Odd (g^2+a+b) from he ▸ og.mul oc)
    have h₂ := Nat.odd_iff.mp (og.pow (n:=2))
    have h₃ := Nat.odd_iff.mp ob
    exact ih.2.2 ⟨Nat.odd_iff.mpr (show a%2=1 by omega),ob⟩

private theorem unit_parity (a b : Nat) (h : a.gcd b=1) : a%2=1 ∨ b%2=1 := by
  by_contra he
  have dv := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show a%2=0 by omega))
    (Nat.dvd_of_mod_eq_zero (show b%2=0 by omega))
  rw [h] at dv
  omega

/-- A mixed block with two leading unit gcds starts even, odd. -/
theorem direct_parity {x y : Nat} (hx : 0<x) (hy : 0<y)
    (hm : ¬ (Odd x ∧ Odd y)) (i : Nat)
    (hfirst : (st x y i).1.gcd (st x y i).2=1)
    (hsecond : (st x y (i+1)).1.gcd (st x y (i+1)).2=1) :
    (st x y i).1%2=0 ∧ (st x y i).2%2=1 := by
  let a := (st x y i).1
  let b := (st x y i).2
  let c := a.gcd b+(a+b)/a.gcd b
  change a.gcd b=1 at hfirst
  change b.gcd c=1 at hsecond
  change a%2=0 ∧ b%2=1
  have h₁ := unit_parity a b hfirst
  have h₂ := unit_parity b c hsecond
  have hc : c=a+b+1 := by
    change a.gcd b+(a+b)/a.gcd b=a+b+1
    rw [hfirst,Nat.div_one]
    omega
  rw [hc] at h₂
  have hmix : ¬ (Odd a ∧ Odd b) := (mixed_pair hx hy hm i).2.2
  simp only [Nat.odd_iff] at hmix
  omega

/-- Bounded third gcd labels on one uninterrupted tail imply a bound on
    every actual gcd: the other two labels are one, and the prefix is finite. -/
theorem bound_all (g : Nat → Nat) (T G : Nat)
    (unit : ∀ n, g (T+3*n)=1 ∧ g (T+3*n+1)=1)
    (third : ∀ n, g (T+3*n+2) ≤ G) : ∃ B, ∀ i, g i ≤ B := by
  have pre (L : Nat) : ∃ B, ∀ i<L, g i ≤ B := by
    induction L with
    | zero => exact ⟨0,by omega⟩
    | succ L ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨max B (g L),?_⟩
      intro i hi
      by_cases e : i=L
      · rw [e]; exact le_max_right _ _
      · exact (hB i (by omega)).trans (le_max_left _ _)
  obtain ⟨B,hB⟩ := pre T
  refine ⟨max B (max 1 G),?_⟩
  intro i
  by_cases hi : i<T
  · exact (hB i hi).trans (le_max_left _ _)
  · let n := (i-T)/3
    have eq : i=T+3*n+(i-T)%3 := by
      have h := Nat.mod_add_div (i-T) 3
      dsimp only [n]
      omega
    have hr : (i-T)%3=0 ∨ (i-T)%3=1 ∨ (i-T)%3=2 := by omega
    have help : g i ≤ max 1 G → g i ≤ max B (max 1 G) :=
      fun h => h.trans (le_max_right _ _)
    apply help
    rcases hr with h0|h1|h2
    · rw [h0] at eq
      rw [eq,Nat.add_zero,(unit n).1]
      exact le_max_left _ _
    · rw [h1] at eq
      rw [eq,(unit n).2]
      exact le_max_left _ _
    · rw [h2] at eq
      rw [eq]
      exact (third n).trans (le_max_right _ _)

/-- Bounded third gcds on the 00 residue trap. -/
def H1 : Prop := ∀ x y : Nat, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
  let g := fun i => (st x y i).1.gcd (st x y i).2
  ∀ T : Nat,
    (∀ n, let i := T+3*n
      g i=1 ∧ g (i+1)=1 ∧ (st x y i).1%2=0 ∧ (st x y i).2%2=1 ∧
      (st x y i).1%3=0 ∧ (st x y i).2%3=2 ∧ g (i+2)%3=0) →
    (∀ n m, m.gcd 2=1 → m ∣ g (T+3*n+2) → m ∣ g (T+3*(n+2)+2) →
      m ∣ g (T+3*(n+1)+2)) →
    ∃ G, ∀ n, g (T+3*n+2) ≤ G

/-- Bounded third gcds on the 20 residue trap. -/
def H2 : Prop := ∀ x y : Nat, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
  let g := fun i => (st x y i).1.gcd (st x y i).2
  ∀ T : Nat,
    (∀ n, let i := T+3*n
      g i=1 ∧ g (i+1)=1 ∧ (st x y i).1%2=0 ∧ (st x y i).2%2=1 ∧
      (st x y i).1%3=2 ∧ (st x y i).2%3=2 ∧ g (i+2)%3=1) →
    (∀ n m, m.gcd 2=1 → m ∣ g (T+3*n+2) → m ∣ g (T+3*(n+2)+2) →
      m ∣ g (T+3*(n+1)+2)) →
    ∃ G, ∀ n, g (T+3*n+2) ≤ G

/-- The complementary case: no offset starts an uninterrupted succession
    of triples whose first two gcds are one. -/
def H3 : Prop := ∀ x y : Nat, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
  let g := fun i => (st x y i).1.gcd (st x y i).2
  (¬ ∃ T, ∀ n, g (T+3*n)=1 ∧ g (T+3*n+1)=1) →
  ∃ G, ∀ i, g i ≤ G

theorem main : H1 → H2 → H3 → OMA.R_oeis_a351871_R2.H2 := by
  intro h0 h1 rest x y hx hy mix
  let g := fun i => (st x y i).1.gcd (st x y i).2
  change ∃ G, ∀ i, g i ≤ G
  by_cases h : ∃ T, ∀ n, g (T+3*n)=1 ∧ g (T+3*n+1)=1
  · obtain ⟨T,ht⟩ := h
    rcases eventual_traps x y T ht with ⟨N,hN⟩ | ⟨N,hN⟩
    · let T₁ := T+3*N
      have hg (n : Nat) : g (T₁+3*n)=1 ∧ g (T₁+3*n+1)=1 := by
        dsimp only [T₁]
        rw [show T+3*N+3*n=T+3*(N+n) by omega]
        exact ht (N+n)
      have trap (n : Nat) : let i := T₁+3*n
          g i=1 ∧ g (i+1)=1 ∧ (st x y i).1%2=0 ∧ (st x y i).2%2=1 ∧
          (st x y i).1%3=0 ∧ (st x y i).2%3=2 ∧ g (i+2)%3=0 := by
        have par := direct_parity (by omega : 0<x) (by omega : 0<y) mix (T₁+3*n) (hg n).1 (hg n).2
        have hr := hN n
        change (st x y (T+3*(N+n))).1%3=0 ∧ (st x y (T+3*(N+n))).2%3=2 ∧
          g (T+3*(N+n)+2)%3=0 at hr
        dsimp only
        refine ⟨(hg n).1,(hg n).2,par.1,par.2,?_⟩
        simpa only [T₁,show T+3*N+3*n=T+3*(N+n) by omega] using hr
      obtain ⟨G,hG⟩ := h0 x y hx hy mix T₁ trap (actual_gap x y T₁ hg)
      exact bound_all g T₁ G hg hG
    · let T₁ := T+3*N
      have hg (n : Nat) : g (T₁+3*n)=1 ∧ g (T₁+3*n+1)=1 := by
        dsimp only [T₁]
        rw [show T+3*N+3*n=T+3*(N+n) by omega]
        exact ht (N+n)
      have trap (n : Nat) : let i := T₁+3*n
          g i=1 ∧ g (i+1)=1 ∧ (st x y i).1%2=0 ∧ (st x y i).2%2=1 ∧
          (st x y i).1%3=2 ∧ (st x y i).2%3=2 ∧ g (i+2)%3=1 := by
        have par := direct_parity (by omega : 0<x) (by omega : 0<y) mix (T₁+3*n) (hg n).1 (hg n).2
        have hr := hN n
        change (st x y (T+3*(N+n))).1%3=2 ∧ (st x y (T+3*(N+n))).2%3=2 ∧
          g (T+3*(N+n)+2)%3=1 at hr
        dsimp only
        refine ⟨(hg n).1,(hg n).2,par.1,par.2,?_⟩
        simpa only [T₁,show T+3*N+3*n=T+3*(N+n) by omega] using hr
      obtain ⟨G,hG⟩ := h1 x y hx hy mix T₁ trap (actual_gap x y T₁ hg)
      exact bound_all g T₁ G hg hG
  · exact rest x y hx hy mix h

end OMA.R_oeis_a351871_R2_H2_R1
