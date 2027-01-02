import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
For @Deathtr0yer's period-four case, start blocks at indices 4k+0.
The same proof for the other phase is used in my solution to
oeis-a262922.R3.H2.R2.H2.R1.H3.R1.H1. The two statements have
separate imports and require distinct phase specializations.

At a prime in the fourth position, a division is impossible by the
growth at the start of the blocks. An addition there forces all later
fourth steps to add. Write c(i) for the input of the preceding fourth
step, and d(i), e(i) for the two interior gcds. Then c can decrease
by at most seven at a time. An integer slope barrier forces c to be
O(√i): a single crossing of the barrier would bound d and e forever,
and a Chinese-remainder choice would then rule out any more odd divisions.

In a block of W=q^6 indices of comparable size, there are O(q^3)
choices for each interior gcd, with one of them O(q^2). Their residues
determine c modulo their product. The quotient is bounded, so for
steps with bounded change in c there are only O(q^5) possible codes.
Each code recovers the index. This contradicts the lower bound on
the number of such steps from telescoping the changes of c.
-/

namespace A262922Count

/-- Four-index blocks beginning at an even addition. The variable c is
the input of the preceding odd addition, d the gcd at the intermediate
odd index, and e the gcd at the intervening even division. -/
structure Ladder (R V N : ℕ) where
  c : ℕ → ℕ
  d : ℕ → ℕ
  e : ℕ → ℕ
  hr : 4 ≤ R
  hv : V = 2 ∨ V = 4
  inc : ∀ i ≥ N, c i ≤ c (i+1)+7
  even : ∀ i ≥ N, 2 ≤ e i
  dvd : ∀ i ≥ N, d i ∣ 4*i+V+1 ∧ e i ∣ 4*i+V+2
  step : ∀ i ≥ N,
    (d i = 1 ∧ d i*e i*c (i+1) = c i+3*(4*i+V+R)) ∨
    (3 ≤ d i ∧ d i*e i*c (i+1)+1 = c i+2*(4*i+V+R))
  often : ∀ J ≥ N, ∃ i ≥ J, 3 ≤ d i

/-- A discrete slope barrier. Since τD is not a multiple of four, the
growth condition leaves a full unit of slack in the next comparison. -/
theorem barrier (D τ F s c z : ℕ) (hd : D%4=1) (hd' : 5 ≤ D)
    (ht : τ=2 ∨ τ=3) (hf : 2 ≤ F) (hs : 100*D^2 ≤ s)
    (hg : 4*s ≤ D*c) (hi : c ≤ z+7)
    (he : F*z ≤ c+τ*s) (he' : c+τ*s ≤ F*z+1) :
    F ≤ D ∧ (D=9 → τ=2 → F < 6) ∧ 4*(s+4) ≤ D*z := by
  have hlow : 400*D ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < D)
    nlinarith only [hs,hg]
  have hu : 4*F < 4+τ*D := by
    by_contra! big
    have big' : 5+τ*D ≤ 4*F := by rcases ht with rfl|rfl <;> omega
    have h1 := Nat.mul_le_mul_right z big'
    have h2 := Nat.mul_le_mul_left (5+τ*D) hi
    have h3 := Nat.mul_le_mul_left τ hg
    have h4 := Nat.mul_le_mul_right D (show τ ≤ 3 by omega)
    nlinarith only [hlow,h1,h2,h3,h4,he,hd']
  have hup : F ≤ D := by rcases ht with rfl|rfl <;> omega
  refine ⟨hup,by intro h h';subst τ;omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < F)
  have h := Nat.mul_le_mul_left D he'
  have h' := Nat.mul_le_mul_right s (show 4*F+1 ≤ 4+τ*D by omega)
  have sl : 100*D ≤ s := by nlinarith only [hs,hd']
  nlinarith only [h,h',sl,hup,hg]

namespace Ladder

variable {R V N : ℕ} (p : Ladder R V N)

theorem persist (D : ℕ) (hd : D%4=1) (hd' : 5 ≤ D)
    (i : ℕ) (hi : N ≤ i) (hs : 100*D^2 ≤ 4*i+V+R) (hg : 4*(4*i+V+R) ≤ D*p.c i) :
    ∀ j ≥ i, p.d j*p.e j ≤ D ∧ (D=9 → p.d j=1) ∧
      4*(4*(j+1)+V+R) ≤ D*p.c (j+1) := by
  have one (j : ℕ) (hj : i ≤ j) (hc : 4*(4*j+V+R) ≤ D*p.c j) :
      p.d j*p.e j ≤ D ∧ (D=9 → p.d j=1) ∧ 4*(4*(j+1)+V+R) ≤ D*p.c (j+1) := by
    have h := p.inc j (by omega)
    have he := p.even j (by omega)
    have st := p.step j (by omega)
    have hdv : 0 < p.d j := by omega
    have hf := Nat.mul_le_mul hdv he
    have hb (τ : ℕ) := barrier D τ (p.d j*p.e j) (4*j+V+R) (p.c j) (p.c (j+1)) hd hd'
    rcases st with ⟨h1,ha⟩|⟨h3,ha⟩
    · have := hb 3 (Or.inr rfl) hf (by omega) hc h (by omega) (by omega)
      omega
    · have := hb 2 (Or.inl rfl) hf (by omega) hc h (by omega) (by omega)
      have h6 := Nat.mul_le_mul h3 he
      omega
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact one i le_rfl hg
  | succ j hj ih => exact one (j+1) (by omega) ih.2.2

end Ladder

private theorem block (D J : ℕ) :
    ∃ P ≥ J, P%4=1 ∧ ∀ z ≤ D, z%2=1 → z ∣ P := by
  induction D with
  | zero => exact ⟨4*J+1,by omega,by omega,by intro z hz ho;omega⟩
  | succ D ih =>
    obtain ⟨P,hP,hm,all⟩ := ih
    by_cases h : (D+1)%2=1
    · have hm' : (D+1)^2%4=1 := by
        rw [sq,Nat.mul_mod]
        rcases (show (D+1)%4=1 ∨ (D+1)%4=3 by omega) with he|he <;> rw [he]
      refine ⟨P*(D+1)^2,hP.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_,?_⟩
      · rw [Nat.mul_mod,hm,hm']
      · intro z hz ho
        rcases (show z = D+1 ∨ z ≤ D by omega) with rfl|h'
        · rw [sq]
          exact (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_left _ _)
        · exact (all z h' ho).trans (Nat.dvd_mul_right _ _)
    · exact ⟨P,hP,hm,fun z hz ho => all z (by omega) ho⟩

namespace Ladder

variable {R V N : ℕ} (p : Ladder R V N)

/-- For fixed D we can force d=1 and e≤4 simultaneously, by imposing
one congruence on the index for each odd number up to D. -/
theorem thin (D J : ℕ) (hj : N ≤ J) (bound : ∀ j ≥ J, p.d j*p.e j ≤ D) :
    ∃ j ≥ J, p.d j = 1 ∧ p.e j ≤ 4 := by
  obtain ⟨P,hP,hm,all⟩ := block D (4*J+10)
  have hv := p.hv
  have pick : ∃ j ≥ J, ¬ 8 ∣ 4*j+V+2 ∧ (4*j+V = 2*P ∨ 4*j+V = 4*P) := by
    rcases hv with rfl|rfl
    · exact ⟨P/2,by omega,by omega,by omega⟩
    · exact ⟨P-1,by omega,by omega,by omega⟩
  obtain ⟨j,hj',h8,he⟩ := pick
  have pad (z : ℕ) (hz : z ≤ D) (ho : z%2=1) : z ∣ 4*j+V := by
    rcases he with h|h <;> rw [h] <;> exact (all z hz ho).trans (Nat.dvd_mul_left _ _)
  obtain ⟨hd,he'⟩ := p.dvd j (by omega)
  have h1 := p.even j (by omega)
  have h2 := bound j hj'
  have dh : p.d j ≤ D := (Nat.le_mul_of_pos_right _ (by omega)).trans h2
  have d : p.d j = 1 := by
    have ho : (p.d j)%2=1 := by
      by_contra! h
      have := dvd_trans (show 2 ∣ p.d j by omega) hd
      omega
    have := (Nat.dvd_add_iff_right (pad _ dh ho)).mpr hd
    exact Nat.eq_one_of_dvd_one this
  rw [d,Nat.one_mul] at h2
  refine ⟨j,hj',d,?_⟩
  have small (z : ℕ) (hz : z ≤ D) (ho : z%2=1) (h : z ∣ p.e j) : z=1 := by
    have hh := (Nat.dvd_add_iff_right (pad z hz ho)).mpr (dvd_trans h he')
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have h8' : ¬8 ∣ p.e j := fun h => h8 (dvd_trans h he')
  rcases (show p.e j%2=1 ∨ (p.e j/2)%2=1 ∧ 2 ∣ p.e j ∨ (p.e j/4)%2=1 ∧ 4 ∣ p.e j
      by omega) with h|⟨h,h'⟩|⟨h,h'⟩
  · have := small _ h2 h dvd_rfl
    omega
  · have dv : p.e j/2 ∣ p.e j := ⟨2,by omega⟩
    have := small _ (by omega : p.e j/2 ≤ D) h dv
    omega
  · have dv : p.e j/4 ∣ p.e j := ⟨4,by omega⟩
    have := small _ (by omega : p.e j/4 ≤ D) h dv
    omega

theorem below (D j : ℕ) (hd : D%4=1) (hd' : 5 ≤ D)
    (hj : N ≤ j) (hs : 100*D^2 ≤ 4*j+V+R) : D*p.c j < 4*(4*j+V+R) := by
  by_contra! hg
  have pers := p.persist D hd hd' j hj hs hg
  obtain ⟨i,hi,h1,h4⟩ := p.thin D (j+10000) (by omega)
    (fun i h => (pers i (by omega)).1)
  have a : p.d i*p.e i*p.c (i+1) = p.c i+3*(4*i+V+R) := by
    have := p.step i (by omega)
    omega
  rw [h1,one_mul] at a
  have := Nat.mul_le_mul_right (p.c (i+1)) h4
  have g := p.persist 9 (by decide) (by decide) (i+1) (by omega) (by omega) (by omega)
  obtain ⟨l,hl,h3⟩ := p.often (i+1) (by omega)
  have := (g l hl).2.1 rfl
  omega

end Ladder

namespace Ladder

variable {R V N : ℕ} (p : Ladder R V N)

theorem offsets (i : ℕ) (hi : N ≤ i) :
    p.d i ∣ p.c i+(2*R-3) ∧
    p.e i ∣ p.c i+(if p.d i=1 then 3*R-6 else 2*R-5) := by
  have hr := p.hr
  obtain ⟨hd,he⟩ := p.dvd i hi
  have h1 : p.d i ∣ p.d i*p.e i*p.c (i+1) :=
    (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _)
  have h2 : p.e i ∣ p.d i*p.e i*p.c (i+1) :=
    (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _)
  rcases p.step i hi with ⟨ha,h⟩|⟨ha,h⟩
  · rw [if_pos ha]
    refine ⟨ha ▸ one_dvd _,?_⟩
    have hh := Nat.dvd_sub h2 (he.trans (Nat.dvd_mul_left (4*i+V+2) 3))
    rwa [show p.d i*p.e i*p.c (i+1)-3*(4*i+V+2) = p.c i+(3*R-6) by omega] at hh
  · rw [if_neg (by omega : p.d i ≠ 1)]
    have hh := Nat.dvd_sub h1 (hd.trans (Nat.dvd_mul_left (4*i+V+1) 2))
    have hg := Nat.dvd_sub h2 (he.trans (Nat.dvd_mul_left (4*i+V+2) 2))
    rw [show p.d i*p.e i*p.c (i+1)-2*(4*i+V+1) = p.c i+(2*R-3) by omega] at hh
    rw [show p.d i*p.e i*p.c (i+1)-2*(4*i+V+2) = p.c i+(2*R-5) by omega] at hg
    exact ⟨hh,hg⟩

def code (i : ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  ((p.d i,p.e i),p.c i/(p.d i*p.e i),p.c (i+1)+7-p.c i)

/-- As d and e divide successive integers, the two residues above
determine c modulo d*e. Together with the quotient and the change in c,
this recovers c and its successor, and hence the original index. -/
theorem recover (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (h : p.code i = p.code j) : i = j := by
  simp only [code,Prod.mk.injEq] at h
  obtain ⟨⟨hd,he⟩,hq,hc⟩ := h
  have a := p.offsets i hi
  have b := p.offsets j hj
  rw [hd,he] at a hq
  obtain ⟨h1,h2⟩ := p.dvd j hj
  have hp : (p.d j).Coprime (p.e j) :=
    Nat.Coprime.of_dvd h1 h2 (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have hm : p.c i ≡ p.c j [MOD p.d j*p.e j] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hp).mp
    exact ⟨Nat.ModEq.add_right_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr a.1).trans
        (Nat.modEq_zero_iff_dvd.mpr b.1).symm),
      Nat.ModEq.add_right_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr a.2).trans
        (Nat.modEq_zero_iff_dvd.mpr b.2).symm)⟩
  have heq : p.c i = p.c j := by
    have hh := Nat.mod_add_div (p.c i) (p.d j*p.e j)
    rw [hq,hm,Nat.mod_add_div] at hh
    exact hh.symm
  have heq' : p.c (i+1) = p.c (j+1) := by
    have := p.inc i hi
    have := p.inc j hj
    omega
  have q := p.step i hi
  rw [hd,he,heq,heq'] at q
  have := p.step j hj
  omega

end Ladder

namespace Ladder

variable {R V N : ℕ} (p : Ladder R V N)

theorem upper (B W i : ℕ) (hb : B*B=W) (hb' : 50000 ≤ B) (hR : R ≤ W)
    (hn : N ≤ W) (hi : 10000*W ≤ i) (hi' : i ≤ 10001*W) : p.c i ≤ 50000*B := by
  have hv := p.hv
  have hw : 1 ≤ W := by nlinarith only [hb,hb']
  have hs : 100*(4*B+1)^2 ≤ 4*i+V+R := by nlinarith only [hi,hb,hb']
  have hu := p.below (4*B+1) i (by omega) (by omega) (by omega) hs
  by_contra! big
  have hh := Nat.mul_le_mul_left (4*B+1) big.le
  nlinarith only [hb,hu,hh,hi',hR,hw,show V ≤ 4 by omega]

open Finset

def box (A B : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  ((range (1000*A) ×ˢ range (60000*B)) ∪ (range (60000*B) ×ˢ range (1000*A))) ×ˢ
    (range 100000 ×ˢ range 24)

/-- In a long block there are O(B) choices for either divisor, but one
of them has to be O(A), since both divide translates of c. Here A is a
cube root and B is a square root of the block length W. -/
theorem fits (A B W i : ℕ) (ha : A*A*A=W) (hb : B*B=W)
    (ha' : 100 ≤ A) (hb' : 50000 ≤ B) (hab : A ≤ B) (hR : R ≤ A)
    (hn : N ≤ W) (hi : 10000*W ≤ i) (hi' : i < 10001*W)
    (hs : p.c (i+1) ≤ p.c i+16) : p.code i ∈ box A B := by
  have bw : B ≤ W := by nlinarith only [hb,hb']
  have hu := p.upper B W i hb hb' (by omega) hn hi (by omega)
  have hu' := p.upper B W (i+1) hb hb' (by omega) hn (by omega) (by omega)
  have hinc := p.inc i (by omega)
  have hv := p.hv
  have hr := p.hr
  have step := p.step i (by omega)
  have hmax : p.d i*p.e i*p.c (i+1) ≤ 250000*W := by omega
  have hmin : 40000*W ≤ p.d i*p.e i*p.c (i+1) := by omega
  have he := p.even i (by omega)
  have hd : 1 ≤ p.d i := by omega
  obtain ⟨dd,ee⟩ := p.offsets i (by omega)
  have d := Nat.le_of_dvd (by omega : 0 < p.c i+(2*R-3)) dd
  have e := Nat.le_of_dvd (by split <;> omega :
    0 < p.c i+(if p.d i=1 then 3*R-6 else 2*R-5)) ee
  have e' : p.e i ≤ p.c i+3*R := by split at e <;> omega
  have split' : p.d i < 1000*A ∨ p.e i < 1000*A := by
    by_contra! big
    have hc : A ≤ p.c (i+1) := by omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul big.1 big.2) hc
    rw [show 1000*A*(1000*A)*A=1000000*W by rw [← ha];ring] at h
    omega
  have hq : p.c i/(p.d i*p.e i) < 100000 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hd (by omega : 0 < p.e i))).mpr
    by_contra! hh
    have h := Nat.mul_le_mul (show 2*(p.d i*p.e i) ≤ B by omega) hu'
    rw [Nat.mul_assoc 2,show B*(50000*B)=50000*W by rw [← hb];ring] at h
    omega
  simp only [box,code,mem_product,mem_union,mem_range]
  omega

theorem few (A B W : ℕ) (h : 10000000000000000*(A*B) ≤ W) : 24*(box A B).card ≤ W := by
  unfold box
  rw [card_product,card_product,card_range,card_range]
  have hc := card_union_le (range (1000*A) ×ˢ range (60000*B))
    (range (60000*B) ×ˢ range (1000*A))
  simp only [card_product,card_range] at hc
  nlinarith only [hc,h,Nat.zero_le (A*B)]

end Ladder

open Finset

/-- With downward changes bounded by seven, steps increasing by more
than sixteen cannot account for most of the interval. -/
theorem changes (b : ℕ → ℕ) (hb : ∀ i, b i ≤ b (i+1)+7) (W : ℕ) :
    16*W ≤ b W + 24*((range W).filter fun i => b (i+1) ≤ b i+16).card := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
      have := hb W
      omega
    · omega

namespace Ladder

theorem exclude {R V N : ℕ} (p : Ladder R V N) (A B W : ℕ)
    (ha : A*A*A=W) (hb : B*B=W) (bw : 50000*B ≤ W) (ab : A ≤ B)
    (ha' : 50000 ≤ A) (hn : N ≤ W) (hr : R ≤ A)
    (hq : 10000000000000000*(A*B) ≤ W) : False := by
  let b (i : ℕ) := p.c (10000*W+i)
  let good := (range W).filter fun i => b (i+1) ≤ b i+16
  have lower : 16*W ≤ b W + 24*good.card := by
    apply changes
    intro i
    exact p.inc (10000*W+i) (by omega)
  have last : b W ≤ 50000*B :=
    p.upper B W (10000*W+W) hb (by omega) (by omega) hn (by omega) (by omega)
  have inject : good.card ≤ (box A B).card := by
    refine card_le_card_of_injOn (fun i => p.code (10000*W+i)) ?_ ?_
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have := mem_range.mp h1
      exact p.fits A B W (10000*W+i) ha hb (by omega) (by omega) ab hr hn (by omega) (by omega) h2
    · intro i _ j _ eq
      have := p.recover (10000*W+i) (10000*W+j) (by omega) (by omega) eq
      omega
  have h := few A B W hq
  omega

theorem impossible {R V N : ℕ} (p : Ladder R V N) : False := by
  let q := R+N+10000000000000000
  let A := q^2
  let B := q^3
  let W := q^6
  have hq : 10000000000000000 ≤ q := by dsimp [q];omega
  have qp : 1 ≤ q := by omega
  have ha : A*A*A=W := by dsimp [A,W];ring
  have hb : B*B=W := by dsimp [B,W];ring
  have qa : q ≤ A := by dsimp [A];nlinarith only [qp]
  have ab : A ≤ B := by
    dsimp [A,B]
    rw [show q^3=q^2*q by ring]
    exact Nat.le_mul_of_pos_right _ qp
  have bw : 50000*B ≤ W := by
    rw [← hb]
    exact Nat.mul_le_mul_right _ (by omega)
  have hn : N ≤ W := by have h : N ≤ q := by dsimp [q];omega
                        omega
  have hr : R ≤ A := by have h : R ≤ q := by dsimp [q];omega
                        omega
  apply p.exclude A B W ha hb bw ab (by omega) hn hr
  rw [show W = q*(A*B) by dsimp [W,A,B];ring]
  exact Nat.mul_le_mul_right _ hq

end Ladder

private theorem factorThree (n : ℕ) (hn : n%4=3) :
    ∃ p, p.Prime ∧ p%4=3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have ht := hp.two_le
    have hpos : 0 < k := by
      by_contra! bad
      rw [show k=0 by omega,Nat.mul_zero] at hk
      omega
    have hlt : k < n := by
      have := Nat.mul_le_mul_right k ht
      omega
    by_cases h3 : p%4=3
    · exact ⟨p,hp,h3,k,hk⟩
    have hm : k%4=3 := by
      rw [hk,Nat.mul_mod] at hn
      rcases (show p%4=0 ∨ p%4=1 ∨ p%4=2 by omega) with ha|ha|ha <;> rw [ha] at hn <;> omega
    obtain ⟨q,hq,h3',hd⟩ := ih k hlt hm
    exact ⟨q,hq,h3',hd.trans ⟨p,by rw [hk,Nat.mul_comm]⟩⟩

/-- Elementary existence of a late prime at the last modulus of a block. -/
theorem laterPrime (V N : ℕ) (hv : V=2 ∨ V=4) :
    ∃ i ≥ N, (4*i+V+3).Prime := by
  let b := 4*N+10
  let F := b.factorial
  have hf : 1 ≤ F := Nat.factorial_pos _
  have big (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ F) : 4*N+10 < p :=
    Nat.lt_of_not_ge (fun h' => h (Nat.dvd_factorial hp.pos h'))
  rcases hv with rfl|rfl
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by nlinarith : F^2+1 ≠ 1)
    have hn : ¬p ∣ F := by
      intro h
      have h2 : p ∣ F^2 := by rw [sq];exact h.trans (Nat.dvd_mul_right _ _)
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right h2).mpr hd)
    have hh := big p hp hn
    have : Fact p.Prime := ⟨hp⟩
    have h1 : (F : ZMod p)^2 = -1 := by
      have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at he
      exact eq_neg_of_add_eq_zero_left he
    have h3 : p%4 ≠ 3 := by
      intro h3
      have hf' : (F : ZMod p) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have h := ZMod.pow_card_sub_one_eq_one hf'
      rw [show p-1=2*(2*(p/4)+1) by omega,pow_mul,h1,pow_succ,pow_mul,neg_one_sq,
        one_pow,one_mul] at h
      have h2 : ((2 : ℕ) : ZMod p)=0 := by
        rw [Nat.cast_ofNat,show (2 : ZMod p)=1+1 by ring]
        exact neg_eq_iff_add_eq_zero.mp h
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
      omega
    have := hp.eq_two_or_odd
    refine ⟨(p-5)/4,by omega,?_⟩
    rwa [show 4*((p-5)/4)+2+3=p by omega]
  · obtain ⟨p,hp,h3,hd⟩ := factorThree (4*F-1) (by omega)
    have hh := big p hp (by
      intro h
      have := Nat.dvd_sub (h.trans (Nat.dvd_mul_left F 4)) hd
      rw [show 4*F-(4*F-1)=1 by omega] at this
      exact hp.not_dvd_one this)
    refine ⟨(p-7)/4,by omega,?_⟩
    rwa [show 4*((p-7)/4)+4+3=p by omega]

/-- A division in the last position of a block forces its input b to
be small. At a late prime in that position the preceding values would
then have to lie strictly between consecutive multiples of the prime. -/
theorem lastDiv (m R b x y z w d e g : ℕ) (hr : 4 ≤ R)
    (hm : 100*R+100 ≤ m) (hb : ¬2 ∣ b) (hw : ¬2 ∣ w)
    (h1 : x=b+(m+R))
    (h2 : (d=1 ∧ y=x+(m+R)+1) ∨ (3 ≤ d ∧ d*y=x))
    (h3 : (e=1 ∧ ¬2 ∣ y ∧ z=y+(m+R)+2) ∨ (2 ≤ e ∧ e*z=y))
    (hg : 3 ≤ g) (h4 : g*w=z) (hd : g ∣ m+3) (hi : b ≤ w+3) :
    2*b ≤ (m+R)+20 ∧ ¬(m+3).Prime := by
  have h5 := Nat.mul_le_mul_right w hg
  have hp (h : (m+3).Prime) : g=m+3 := by
    have := (Nat.dvd_prime h).mp hd
    omega
  rcases h2 with ⟨_,ha⟩|⟨hd,ha⟩
  · have he : 2 ≤ e ∧ e*z=y := by omega
    have h6 := Nat.mul_le_mul_right z he.1
    refine ⟨by omega,?_⟩
    intro prime
    have hdiv : m+3 ∣ y := by
      rw [← he.2,← h4,hp prime]
      exact (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_left _ _)
    obtain ⟨v,hv⟩ := hdiv
    rcases (show v ≤ 2 ∨ 3 ≤ v by omega) with hv'|hv'
    · have := Nat.mul_le_mul_left (m+3) hv'
      omega
    · have := Nat.mul_le_mul_left (m+3) hv'
      omega
  · have h6 := Nat.mul_le_mul_right y hd
    rcases h3 with ⟨_,_,he⟩|⟨he,hz⟩
    · refine ⟨by omega,?_⟩
      intro prime
      have hh := h4
      rw [hp prime] at hh
      rcases (show w ≤ 1 ∨ 2 ≤ w by omega) with hw'|hw'
      · have := Nat.mul_le_mul_left (m+3) hw'
        omega
      · have := Nat.mul_le_mul_left (m+3) hw'
        omega
    · have h7 := Nat.mul_le_mul_right z he
      refine ⟨by omega,?_⟩
      intro prime
      have hh := h4
      rw [hp prime] at hh
      have := Nat.le_mul_of_pos_right (m+3) (by omega : 0 < w)
      omega

structure Blocks (R V N : ℕ) where
  b : ℕ → ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  z : ℕ → ℕ
  d : ℕ → ℕ
  e : ℕ → ℕ
  g : ℕ → ℕ
  hr : 4 ≤ R
  hv : V=2 ∨ V=4
  inc : ∀ i ≥ N, b i ≤ b (i+1)+3
  odd : ∀ i ≥ N, ¬2 ∣ b i
  first : ∀ i ≥ N, x i=b i+(4*i+V+R)
  second : ∀ i ≥ N, (d i=1 ∧ y i=x i+(4*i+V+R)+1) ∨ (3 ≤ d i ∧ d i*y i=x i)
  third : ∀ i ≥ N, (e i=1 ∧ ¬2 ∣ y i ∧ z i=y i+(4*i+V+R)+2) ∨ (2 ≤ e i ∧ e i*z i=y i)
  fourth : ∀ i ≥ N, (g i=1 ∧ b (i+1)=z i+(4*i+V+R)+3) ∨ (3 ≤ g i ∧ g i*b (i+1)=z i)
  dvd : ∀ i ≥ N, d i ∣ 4*i+V+1 ∧ e i ∣ 4*i+V+2 ∧ g i ∣ 4*i+V+3
  often : ∀ J ≥ N, ∃ i ≥ J, 3 ≤ d i ∨ 3 ≤ g i

namespace Blocks

variable {R V N : ℕ} (p : Blocks R V N)

/-- A prime forces the last step to add. That makes the next input
too large to allow any later division at that position. -/
theorem tail : ∃ L ≥ N, ∀ i ≥ L, p.g i = 1 ∧ p.b (i+1) = p.z i+(4*i+V+R)+3 := by
  obtain ⟨j,hj,hp⟩ := laterPrime V (N+100*R+100) p.hv
  have bad (i : ℕ) (hi : j ≤ i) (hg : 3 ≤ p.g i) (he : p.g i*p.b (i+1)=p.z i) :=
    lastDiv (4*i+V) R (p.b i) (p.x i) (p.y i) (p.z i) (p.b (i+1)) (p.d i) (p.e i)
      (p.g i) p.hr (by omega) (p.odd _ (by omega)) (p.odd _ (by omega))
      (p.first i (by omega)) (p.second i (by omega)) (p.third i (by omega))
      hg he (p.dvd i (by omega)).2.2 (p.inc i (by omega))
  refine ⟨j,by omega,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base =>
    rcases p.fourth j (by omega) with h|⟨hg,he⟩
    · exact h
    · exact ((bad j le_rfl hg he).2 hp).elim
  | succ i hi ih =>
    rcases p.fourth (i+1) (by omega) with h|⟨hg,he⟩
    · exact h
    · have := (bad (i+1) (by omega) hg he).1
      omega

theorem impossible {R V N : ℕ} (q : Blocks R V N) : False := by
  obtain ⟨L,hL,last⟩ := q.tail
  let c (i : ℕ) := q.b i+1-(4*i+V+R)
  have hc (i : ℕ) (hi : L+1 ≤ i) : c i+ (4*i+V+R) = q.b i+1 := by
    have hh := (last (i-1) (by omega)).2
    rw [show i-1+1=i by omega] at hh
    dsimp only [c]
    omega
  have pair (i : ℕ) (hi : L+1 ≤ i) : 2 ≤ q.e i ∧ q.e i*c (i+1) = q.y i := by
    have h := (last i (by omega)).2
    have h' := q.odd (i+1) (by omega)
    have hh : c (i+1) = q.z i := by dsimp only [c];omega
    rw [hh]
    rcases q.third i (by omega) with h3|h3
    · omega
    · exact h3
  refine Ladder.impossible (N:=L+1) (R:=R) (V:=V)
    ⟨c,q.d,q.e,q.hr,q.hv,?_,fun i hi => (pair i hi).1,?_,?_,?_⟩
  · intro i hi
    have h := hc i hi
    have h' := hc (i+1) (by omega)
    have := q.inc i (by omega)
    omega
  · intro i hi
    obtain ⟨h,h',_⟩ := q.dvd i (by omega)
    exact ⟨h,h'⟩
  · intro i hi
    have h := hc i hi
    have h1 := q.first i (by omega)
    rw [Nat.mul_assoc,(pair i hi).2]
    rcases q.second i (by omega) with ⟨hd,hy⟩|⟨hd,hy⟩
    · left
      rw [hd,one_mul]
      omega
    · right
      omega
  · intro J hJ
    obtain ⟨i,hi,h⟩ := q.often J (by omega)
    have := (last i (by omega)).1
    exact ⟨i,hi,by omega⟩

end Blocks

open OMA.S_oeis_a262922

theorem mixed (R u N c : ℕ) (hr : 4 ≤ R) (hc : c=0 ∨ c=2)
    (first : ∀ i ≥ N, (sequence R u (4*i+c)).gcd (4*i+c+2) = 1 ∧
        sequence R u (4*i+c+1) < sequence R u (4*i+c+5))
    (often : ∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2*k+1)).gcd (2*k+3)) :
    False := by
  let V := c+2
  let b (i : ℕ) := sequence R u (4*i+c)
  let x (i : ℕ) := sequence R u (4*i+c+1)
  let y (i : ℕ) := sequence R u (4*i+c+2)
  let z (i : ℕ) := sequence R u (4*i+c+3)
  let d (i : ℕ) := (x i).gcd (4*i+V+1)
  let e (i : ℕ) := (y i).gcd (4*i+V+2)
  let g (i : ℕ) := (z i).gcd (4*i+V+3)
  have hv : V=2 ∨ V=4 := by dsimp only [V];omega
  have h1 (i : ℕ) (hi : N ≤ i) : x i = b i + (4*i+V+R) := by
    dsimp only [x,b]
    rw [recurrence_step262922 R u (4*i+c),if_pos (first i hi).1]
    dsimp only [V]
    omega
  have div (n m : ℕ) (hn : n+2=m) (hg : (sequence R u n).gcd m ≠ 1) :
      (sequence R u n).gcd m * sequence R u (n+1) = sequence R u n := by
    rw [recurrence_step262922 R u n,hn,if_neg hg,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have odd (n m : ℕ) (hn : n+2=m) (hm : ¬2 ∣ m) :
      ((sequence R u n).gcd m=1 ∧ sequence R u (n+1)=sequence R u n+m+R) ∨
      (3 ≤ (sequence R u n).gcd m ∧
        (sequence R u n).gcd m*sequence R u (n+1)=sequence R u n) := by
    by_cases h : (sequence R u n).gcd m=1
    · left
      exact ⟨h,by rw [recurrence_step262922 R u n,hn,if_pos h]⟩
    · right
      refine ⟨?_,div n m hn h⟩
      have hp := Nat.gcd_pos_of_pos_right (sequence R u n) (by omega : 0 < m)
      have h2 : (sequence R u n).gcd m ≠ 2 := by
        intro hh
        have := Nat.gcd_dvd_right (sequence R u n) m
        rw [hh] at this
        exact hm this
      omega
  refine Blocks.impossible (R:=R) (V:=V) (N:=N) ⟨b,x,y,z,d,e,g,hr,hv,?_,?_,h1,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h : x i < x (i+1) := by
      dsimp only [x]
      rw [show 4*(i+1)+c+1=4*i+c+5 by omega]
      exact (first i hi).2
    rw [h1 i hi,h1 (i+1) (by omega)] at h
    omega
  · intro i hi h
    have := Nat.dvd_gcd h (by omega : 2 ∣ 4*i+c+2)
    have hg : (b i).gcd (4*i+c+2) = 1 := (first i hi).1
    omega
  · intro i _
    have h := odd (4*i+c+1) (4*i+V+1) (by dsimp only [V];omega) (by omega)
    dsimp only [d,x,y]
    rcases h with ⟨ha,hb⟩|h
    · rw [show 4*i+c+2=4*i+c+1+1 by omega,hb]
      exact Or.inl ⟨ha,by omega⟩
    · exact Or.inr h
  · intro i _
    by_cases h : e i = 1
    · left
      refine ⟨h,?_,?_⟩
      · intro hh
        have := Nat.dvd_gcd hh (by omega : 2 ∣ 4*i+V+2)
        dsimp only [e] at h
        omega
      · dsimp only [y,z]
        rw [recurrence_step262922 R u (4*i+c+2),show 4*i+c+2+2=4*i+V+2 by dsimp only [V];omega,
          if_pos h]
        omega
    · have hp : 0 < e i := Nat.gcd_pos_of_pos_right _ (by omega)
      exact Or.inr ⟨by omega,div (4*i+c+2) _ (by dsimp only [V];omega) h⟩
  · intro i _
    have h := odd (4*i+c+3) (4*i+V+3) (by dsimp only [V];omega) (by omega)
    dsimp only [g,b,z]
    rw [show 4*(i+1)+c=4*i+c+3+1 by omega]
    rcases h with ⟨ha,hb⟩|h
    · exact Or.inl ⟨ha,by omega⟩
    · exact Or.inr h
  · exact fun _ _ => ⟨Nat.gcd_dvd_right _ _,Nat.gcd_dvd_right _ _,Nat.gcd_dvd_right _ _⟩
  · intro J hJ
    obtain ⟨k,hk,hh⟩ := often (2*J+2) (by omega)
    let i := (2*k-c)/4
    have hi : J ≤ i := by dsimp only [i];omega
    have split : 2*k+1=4*i+c+1 ∨ 2*k+1=4*i+c+3 := by dsimp only [i];omega
    refine ⟨i,hi,?_⟩
    rcases split with h|h
    · left
      dsimp only [d,x]
      rwa [h,show 2*k+3=4*i+V+1 by dsimp only [V];omega] at hh
    · right
      dsimp only [g,z]
      rwa [h,show 2*k+3=4*i+V+3 by dsimp only [V];omega] at hh

end A262922Count

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro R u N hr _ _ alt often
  refine A262922Count.mixed R u N 0 hr (by decide) ?_ often
  intro i hi
  exact (alt i hi).1
