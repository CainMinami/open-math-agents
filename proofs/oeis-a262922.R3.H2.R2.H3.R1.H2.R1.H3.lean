import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H2_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
For @Deathtr0yer's arbitrary even period T=2t, assumed periodicity of
the predicate B first forces periodicity of the actual branch choices.
The argument to that point also proves the sibling H1.R1.H3 and is
shared with my proof there. In this mixed case there are further steps.

The paired increment s(k)=a(2k+2t)-a(2k) eventually repeats because
every division halves the difference between two successive increments.
The bound a(2k) ≤ 12k+C gives s(k) ≤ 12t. At k+1 a multiple of t,
the extrapolated value at k=-1 is ±1 or ±2 by divisibility. For R≥13,
a one-step inequality for s(k)(k+1) excludes all four. For R≤12 it
suffices to transport the first six pairs along one progression whose
multiplier is divisible by each of the small moduli.

Related ideas of signed second differences and extrapolation to
modulus zero appear in @ipt01titus's work on the different R2 branch,
https://github.com/lefttosolve2/open-math-agents/pull/240336
and its cited predecessor
https://github.com/lefttosolve2/open-math-agents/pull/224529 .
This is a separate paired proof using only natural-number arithmetic.
-/

namespace A262922Bound

open OMA.S_oeis_a262922

def B (R u T n : ℕ) : Prop := (sequence R u n).gcd (n+2) ≠ 1 ∨
  sequence R u (n+1+T) ≤ sequence R u (n+1)

theorem grow (R u t N M : ℕ) (ht : 3 ≤ t) (hM : N ≤ M)
    (period : ∀ n ≥ N, B R u (t+t) (n+(t+t)) ↔ B R u (t+t) n)
    (odd : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (i : ℕ) (hi : M ≤ i) :
    sequence R u (2*(i+1)) < sequence R u (2*(i+t+1)) := by
  by_contra! h
  have low (j : ℕ) : B R u (t+t) (2*(i+j*t)+1) := by
    induction j with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      right
      rwa [show 2*i+1+1+(t+t) = 2*(i+t+1) by omega,
        show 2*i+1+1 = 2*(i+1) by omega]
    | succ j ih =>
      rw [Nat.succ_mul j t, show 2*(i+(j*t+t))+1 = 2*(i+j*t)+1+(t+t) by omega]
      exact (period _ (by omega)).mpr ih
  have cap (j : ℕ) : sequence R u (2*(i+j*t)+2) ≤ sequence R u (2*(i+1)) := by
    induction j with
    | zero =>
      rw [Nat.zero_mul t,Nat.add_zero i,show 2*i+2=2*(i+1) by omega]
    | succ j ih =>
      have hh := (low j).resolve_left (fun bad => bad (odd _ (by omega)))
      rw [Nat.succ_mul j t,show 2*(i+(j*t+t))+2=2*(i+j*t)+1+1+(t+t) by omega]
      exact hh.trans ih
  let j := sequence R u (2*(i+1))
  have hh := cap j
  have hj : j ≤ j*t := Nat.le_mul_of_pos_right _ (by omega)
  rw [recurrence_step262922 R u (2*(i+j*t)+1), if_pos (odd _ (by omega))] at hh
  change _ ≤ j at hh
  omega

theorem addsGrow (R u t N M : ℕ) (ht : 3 ≤ t) (hM : N ≤ M)
    (period : ∀ n ≥ N, B R u (t+t) (n+(t+t)) ↔ B R u (t+t) n)
    (odd : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (even : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2) :
    ∃ C L, M ≤ L ∧ (∀ i ≥ L, sequence R u (2*i) ≤ 12*i+C) ∧
    ∀ k ≥ L, (sequence R u (2*k)).gcd (2*k+2) = 1 → ¬ B R u (t+t) (2*k) := by
  let x (i : ℕ) := sequence R u (2*i)
  let y (i : ℕ) := sequence R u (2*i+1)
  let A (i : ℕ) := (x i).gcd (2*i+2) = 1
  have hodd (i : ℕ) (hi : M ≤ i) : x (i+1) = y i + (2*i+3) + R := by
    dsimp only [x,y]
    rw [show 2*(i+1)=2*i+1+1 by omega, recurrence_step262922 R u (2*i+1), if_pos (odd i hi)]
  have add (i : ℕ) (ha : A i) : y i = x i + (2*i+2) + R := by
    dsimp only [x,y]
    rw [recurrence_step262922 R u (2*i),if_pos ha]
  have div (i : ℕ) (hi : M ≤ i) (hd : ¬ A i) : 2*y i = x i := by
    have hg : (x i).gcd (2*i+2) = 2 := by
      have hp := Nat.gcd_pos_of_pos_right (x i) (show 0 < 2*i+2 by omega)
      have h : (x i).gcd (2*i+2) ≤ 2 := even i hi
      dsimp [A] at hd
      omega
    have dv := Nat.gcd_dvd_left (x i) (2*i+2)
    rw [hg] at dv
    dsimp only [A,x,y] at *
    rw [recurrence_step262922 R u (2*i),if_neg hd,hg,Nat.mul_div_cancel' dv]
  have separate (i : ℕ) (hi : M ≤ i) (ha : A i) : ¬ A (i+1) := by
    have ho := hodd i hi
    have he := add i ha
    dsimp [A] at *
    have hoddX : ¬ 2 ∣ x i := by
      intro h
      have hh := Nat.dvd_gcd h (by omega : 2 ∣ 2*i+2)
      omega
    have hh := Nat.dvd_gcd (by omega : 2 ∣ x (i+1)) (by omega : 2 ∣ 2*(i+1)+2)
    omega
  let C := x M + 4*M + 10*R + 10
  have hr : 10*R+10 ≤ C := by dsimp [C];omega
  have bounds (i : ℕ) (hi : M ≤ i) :
      4*i ≤ x i + C ∧ x i ≤ 12*i+C ∧ (A i → x i + 2*R ≤ 8*i+C) := by
    induction i,hi using Nat.le_induction with
    | base => dsimp [C];omega
    | succ i hi ih =>
      have ho := hodd i hi
      by_cases ha : A i
      · have he := add i ha
        have sep := separate i hi ha
        have hx := ih.2.2 ha
        exact ⟨by omega,by omega,fun hh => (sep hh).elim⟩
      · have he := div i hi ha
        exact ⟨by omega,by omega,fun _ => by omega⟩
  have gap (i : ℕ) (hi : M+1 ≤ i) (ha : A i) (hb : B R u (t+t) (2*i)) :
      2*x i + 4*i + 4 + 2*R < x (i+t) + 4*t := by
    have he := add i ha
    have bound : y (i+t) ≤ y i := by
      dsimp only [y]
      rw [show 2*(i+t)+1 = 2*i+1+(t+t) by omega]
      exact hb.resolve_left (fun bad => bad ha)
    have before := grow R u t N M ht hM period odd (i-1) (by omega)
    rw [show i-1+1=i by omega, show i-1+t+1=i+t by omega] at before
    change x i < x (i+t) at before
    have hd : ¬ A (i+t) := by
      intro h
      have := add _ h
      omega
    have hdiv := div (i+t) (by omega) hd
    have after := grow R u t N M ht hM period odd i (by omega)
    change x (i+1) < x (i+t+1) at after
    rw [hodd i (by omega),hodd (i+t) (by omega)] at after
    omega
  refine ⟨C,M+C*5+20*t+5,by omega,fun i hi => (bounds i (by omega)).2.1,?_⟩
  intro k hk ha hb
  have hp := gap k (by omega) ha hb
  have low := (bounds k (by omega)).1
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k+t ≠ 0 by omega)
  change k+t = i+1 at hi
  have ho := hodd i (by omega)
  rw [hi] at hp
  by_cases hai : A i
  · have hb' : B R u (t+t) (2*i) := by
      rw [show 2*i=2*(k-1)+(t+t) by omega,period _ (by omega)]
      left
      intro h
      have hh := separate (k-1) (by omega) h
      rw [show k-1+1=k by omega] at hh
      exact hh ha
    have gp := gap i (by omega) hai hb'
    have upper := (bounds (i+t) (by omega)).2.1
    have he := add i hai
    omega
  · have he := div i (by omega) hai
    have upper := (bounds i (by omega)).2.1
    omega



structure Track (R t M C : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  s : ℕ → ℕ
  ht : 3 ≤ t
  cap : ∀ i ≥ M, x i ≤ 12*i+C
  rise : ∀ i ≥ M, x (i+t) = x i + s i
  odd : ∀ i ≥ M, (y i).gcd (2*i+3) = 1 ∧ x (i+1) = y i + (2*i+3) + R
  phase : ∀ i ≥ M, (x (i+t)).gcd (2*(i+t)+2) = (x i).gcd (2*i+2)
  often : ∀ j ≥ M, ∃ i ≥ j, (x i).gcd (2*i+2) = 2
  step : ∀ i ≥ M,
    ((x i).gcd (2*i+2) = 1 ∧ y i = x i + (2*i+2) + R ∧ s (i+1) = s i + 4*t) ∨
    ((x i).gcd (2*i+2) = 2 ∧ 2*y i = x i ∧ 2*s (i+1) = s i + 4*t)

namespace Track

variable {R t M C : ℕ} (p : Track R t M C)

theorem stable : ∃ L ≥ M, ∀ k ≥ L, p.s (k+t) = p.s k := by
  classical
  let gap (k : ℕ) := p.s (k+t) - p.s k + (p.s k - p.s (k+t))
  have next (k : ℕ) (hk : M ≤ k) :
      gap (k+1) ≤ gap k ∧ ((p.x k).gcd (2*k+2) = 2 → 2*gap (k+1) = gap k) := by
    dsimp only [gap]
    rw [show k+1+t=k+t+1 by omega]
    have h := p.phase k hk
    rcases p.step k hk with ⟨hg,_,hs⟩|⟨hg,_,hs⟩ <;>
      rcases p.step (k+t) (by omega) with ⟨hg',_,hs'⟩|⟨hg',_,hs'⟩ <;> omega
  have later (k j : ℕ) (hk : M ≤ k) (hj : k ≤ j) : gap j ≤ gap k := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (next j (by omega)).1.trans ih
  have hex : ∃ d, ∃ k ≥ M, gap k = d := ⟨gap M,M,le_rfl,rfl⟩
  obtain ⟨k,hk,he⟩ := Nat.find_spec hex
  obtain ⟨i,hi,hg⟩ := p.often k hk
  have hmin : Nat.find hex ≤ gap (i+1) := Nat.find_min' hex ⟨i+1,by omega,rfl⟩
  have hd := (next i (by omega)).2 hg
  have hup := later k i hk hi
  refine ⟨k,hk,?_⟩
  intro j hj
  have := later k j hk hj
  dsimp only [gap] at *
  omega

theorem line {L : ℕ} (hL : M ≤ L) (period : ∀ i ≥ L, p.s (i+t) = p.s i)
    (i : ℕ) (hi : L ≤ i) (j : ℕ) :
    p.x (i+j*t) = p.x i + j*p.s i ∧ p.s (i+j*t) = p.s i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul j t,Nat.add_assoc i (j*t) t |>.symm,period _ (by omega),
      p.rise _ (by omega),ih.1,ih.2,Nat.succ_mul]
    omega

theorem slope {L : ℕ} (hL : M ≤ L) (period : ∀ i ≥ L, p.s (i+t) = p.s i)
    (i : ℕ) (hi : L ≤ i) : p.s i ≤ 12*t := by
  by_contra! h
  let j := 12*i+C+1
  have hx := p.cap (i+j*t) (by omega)
  rw [(p.line hL period i hi j).1] at hx
  have hm := Nat.mul_le_mul_left j (show 12*t+1 ≤ p.s i by omega)
  rw [Nat.mul_add,Nat.mul_one,show j*(12*t) = 12*(j*t) by ring] at hm
  have hj : j = 12*i+C+1 := rfl
  omega

theorem potential {L : ℕ} (hL : M ≤ L) (period : ∀ i ≥ L, p.s (i+t) = p.s i)
    (hr : 13 ≤ R) :
    ∃ H ≥ L, ∀ i ≥ H, p.s i * (i+1) + 3*t ≤ t*p.x i := by
  let w (i : ℕ) := p.s i * (i+1) + 3*t - t*p.x i
  have drop (i : ℕ) (hi : L ≤ i) : w (i+1) = 0 ∨ w (i+1) < w i := by
    have ho := (p.odd i (by omega)).2
    have hu := p.slope hL period (i+1) (by omega)
    have ht := p.ht
    have hm := Nat.mul_le_mul_right t hr
    dsimp only [w]
    rcases p.step i (by omega) with ⟨_,he,hs⟩|⟨_,he,hs⟩
    · have hh : p.s (i+1)*(i+1+1) + 3*t + t*p.x i <
          p.s i*(i+1) + 3*t + t*p.x (i+1) := by
        rw [ho,he,hs]
        rw [hs] at hu
        nlinarith only [hu,ht,hm]
      omega
    · have hh : 2*(p.s (i+1)*(i+1+1) + 3*t) + t*p.x i <
          p.s i*(i+1) + 3*t + 2*(t*p.x (i+1)) := by
        rw [ho]
        nlinarith only [hu,ht,hm,congrArg (fun z => z*t) he,
          congrArg (fun z => z*(i+1)) hs]
      omega
  have descend (j : ℕ) : w (L+j) + j ≤ w L ∨ w (L+j) = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := drop (L+j) (by omega)
      rw [← Nat.add_assoc L j 1]
      omega
  refine ⟨L+w L, by omega, ?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show L ≤ i by omega)
  have := descend j
  dsimp only [w] at *
  omega

theorem four {L : ℕ} (hL : M ≤ L) (period : ∀ i ≥ L, p.s (i+t) = p.s i)
    (i a : ℕ) (hi : L ≤ i) (ha : i+1=a*t) :
    p.x i + 2 = a*p.s i ∨ p.x i + 1 = a*p.s i ∨
    p.x i = a*p.s i + 1 ∨ p.x i = a*p.s i + 2 := by
  have bound (d : ℕ) (hd : 3 ≤ d)
      (he : p.x i + d = a*p.s i ∨ p.x i = a*p.s i ∨ p.x i = a*p.s i+d) : False := by
    let j := (d-1)*a
    have hj : a+j=d*a := by
      dsimp only [j]
      rw [Nat.add_comm,← Nat.succ_mul,show (d-1).succ=d by omega]
    have hs := congrArg (fun z => z*p.s i) hj
    have ht := congrArg (fun z => z*t) hj
    rw [Nat.add_mul, Nat.mul_assoc d a] at hs ht
    have hx : d ∣ p.x (i+j*t) := by
      rw [(p.line hL period i hi j).1]
      rcases he with h|h|h
      · have : p.x i+j*p.s i = d*(a*p.s i)-d := by omega
        rw [this]
        exact Nat.dvd_sub (Nat.dvd_mul_right _ _) dvd_rfl
      · rw [h,hs]
        exact Nat.dvd_mul_right _ _
      · have : p.x i+j*p.s i = d*(a*p.s i)+d := by omega
        rw [this]
        exact Nat.dvd_add (Nat.dvd_mul_right _ _) dvd_rfl
    have hm : d ∣ 2*(i+j*t)+2 := by
      rw [show 2*(i+j*t)+2=d*(a*t)+d*(a*t) by omega]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega : 0 < 2*(i+j*t)+2))
      (Nat.dvd_gcd hx hm)
    rcases p.step (i+j*t) (by omega) with ⟨hg,_,_⟩|⟨hg,_,_⟩ <;> omega
  have h : p.x i ≠ a*p.s i := fun e => bound 3 (by decide) (Or.inr (Or.inl e))
  have h1 : p.x i ≤ a*p.s i+2 := by
    by_contra! ha
    exact bound (p.x i-a*p.s i) (by omega) (Or.inr (Or.inr (by omega)))
  have h2 : a*p.s i ≤ p.x i+2 := by
    by_contra! ha
    exact bound (a*p.s i-p.x i) (by omega) (Or.inl (by omega))
  omega

/-- A multiplier divisible by each small modulus transports any common
divisor of the extrapolated input and modulus to the actual pair. -/
theorem shifted (x m u v b : ℕ) (hm : 0 < m) (hd : m ∣ b) :
    x.gcd m ≤ (x+b*u).gcd (m+b*v) := by
  have h := (Nat.gcd_dvd_right x m).trans hd
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
    (Nat.dvd_gcd (Nat.dvd_add (Nat.gcd_dvd_left _ _) (h.trans (Nat.dvd_mul_right _ _)))
      (Nat.dvd_add (Nat.gcd_dvd_right _ _) (h.trans (Nat.dvd_mul_right _ _))))

def test (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, k, x =>
    let y := if 2 ∣ x then x/2 else x+(2*k+2)+R
    decide (x.gcd (2*k+2) ≤ 2) && decide (y.gcd (2*k+3) ≤ 1) &&
      test R l (k+1) (y+(2*k+3)+R)

theorem small (R x : ℕ) (hr : 4 ≤ R) (hu : R ≤ 12)
    (h : x=R ∨ x=R+2 ∨ x=2*R ∨ x=2*R+2) : test R 6 0 x = false := by
  rcases h with hx|hx|hx|hx <;> rw [hx] <;> interval_cases R <;> decide

theorem transport (b l k X : ℕ) (hb : 360360 ∣ b) (hk : k+l ≤ 6)
    (hi : M ≤ k+2*b*t)
    (hx : p.x (k+2*b*t) = X + 2*b*p.s (k+2*b*t)) :
    test R l k X = true := by
  induction l generalizing k X with
  | zero => rfl
  | succ l ih =>
    let i := k+2*b*t
    change M ≤ i at hi
    change p.x i = X + 2*b*p.s i at hx
    have hd (m : ℕ) (hm : 0 < m) (hu : m ≤ 13) : m ∣ b := by
      refine dvd_trans ?_ hb
      interval_cases m <;> decide
    have ei : 2*i+2 = 2*k+2+b*(4*t) := by dsimp only [i];ring
    have oi : 2*i+3 = 2*k+3+b*(4*t) := by omega
    have ex : p.x i = X+b*(2*p.s i) := by rw [hx];ring
    have even := shifted X (2*k+2) (2*p.s i) (4*t) b (by omega) (hd _ (by omega) (by omega))
    rw [← ex,← ei] at even
    let Y := if 2 ∣ X then X/2 else X+(2*k+2)+R
    have ho := p.odd i hi
    have he : X.gcd (2*k+2) ≤ 2 ∧ (∃ u, p.y i = Y+b*u) ∧
        p.x (i+1) = Y+(2*k+3)+R+2*b*p.s (i+1) := by
      rcases p.step i hi with ⟨hg,hy,hs⟩|⟨hg,hy,hs⟩
      · have h : ¬ 2 ∣ X := by
          intro h
          have hx' : 2 ∣ p.x i := by rw [hx,Nat.mul_assoc];omega
          have hg' := Nat.dvd_gcd hx' (by omega : 2 ∣ 2*i+2)
          omega
        dsimp only [Y]
        rw [if_neg h]
        refine ⟨by omega,⟨2*p.s i+4*t,?_⟩,?_⟩
        · rw [hy,ex,ei];ring
        · rw [ho.2,hy,ex,ei,oi,hs];ring
      · have heven : 2 ∣ X := by rw [Nat.mul_assoc] at hx;omega
        dsimp only [Y]
        rw [if_pos heven]
        have h : p.y i = X/2 + b*p.s i := by rw [Nat.mul_assoc] at hx;omega
        refine ⟨by omega,⟨p.s i,h⟩,?_⟩
        rw [ho.2,h,oi,show 2*b*p.s (i+1)=b*(2*p.s (i+1)) by ring,hs]
        ring
    obtain ⟨hsmall,⟨u,hy⟩,hnext⟩ := he
    have odd := shifted Y (2*k+3) u (4*t) b (by omega) (hd _ (by omega) (by omega))
    rw [← hy,← oi,ho.1] at odd
    have nxt := ih (k+1) (Y+(2*k+3)+R) (by omega) (by omega)
    rw [show k+1+2*b*t=i+1 by dsimp only [i];omega] at nxt
    simp only [test,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hsmall,odd⟩,nxt hnext⟩

theorem impossible (hr : 4 ≤ R) (q : Track R t M C) : False := by
  obtain ⟨L,hL,period⟩ := q.stable
  have ht := q.ht
  by_cases large : 13 ≤ R
  · obtain ⟨H,hH,after⟩ := q.potential hL period large
    let a := H+1
    have ha : H < a*t := Nat.le_mul_of_pos_right a (by omega)
    let i := a*t-1
    have hi : H ≤ i := by dsimp [i];omega
    have hia : i+1 = a*t := by dsimp [i];omega
    have seed := q.four hL period i a (by omega) hia
    have h := after i hi
    rw [hia,show q.s i*(a*t)=t*(a*q.s i) by ring] at h
    have h' := Nat.mul_le_mul_left t (show q.x i ≤ a*q.s i+2 by omega)
    rw [Nat.mul_add,Nat.mul_two] at h'
    omega
  let b := 360360*(L+1)
  have hb : 360360 ∣ b := Nat.dvd_mul_right _ _
  have ha : L < 2*b*t := by
    have := Nat.le_mul_of_pos_right (2*b) (show 0 < t by omega)
    dsimp [b] at *
    omega
  let i := 2*b*t-1
  have hi : L ≤ i := by dsimp [i];omega
  have hia : i+1=2*b*t := by dsimp [i];omega
  have seed := q.four hL period i (2*b) hi hia
  have ho := (q.odd i (by omega)).2
  have start : ∃ X, (X=R ∨ X=R+2 ∨ X=2*R ∨ X=2*R+2) ∧
      q.x (i+1) = X+2*b*q.s (i+1) := by
    have h : 2 ∣ 2*b*q.s i := by rw [Nat.mul_assoc];omega
    rcases q.step i (by omega) with ⟨hg,hy,hs⟩|⟨_,hy,hs⟩
    · have hn : ¬ 2 ∣ q.x i := by
        intro he
        have := Nat.dvd_gcd he (by omega : 2 ∣ 2*i+2)
        omega
      have hm : 2*b*q.s (i+1) = 2*b*q.s i + 4*(2*b*t) := by rw [hs];ring
      by_cases hx : q.x i < 2*b*q.s i
      · exact ⟨2*R,by omega,by omega⟩
      · exact ⟨2*R+2,by omega,by omega⟩
    · have hm : 2*(2*b*q.s (i+1)) = 2*b*q.s i + 4*(2*b*t) := by
        rw [show 2*(2*b*q.s (i+1))=2*b*(2*q.s (i+1)) by ring,hs];ring
      by_cases hx : q.x i < 2*b*q.s i
      · exact ⟨R,by omega,by omega⟩
      · exact ⟨R+2,by omega,by omega⟩
  obtain ⟨X,hX,hline⟩ := start
  rw [hia] at hline
  have test := q.transport b 6 0 X hb (by omega) (by omega) (by rw [Nat.zero_add];exact hline)
  rw [small R X hr (by omega) hX] at test
  contradiction

end Track

end A262922Bound

open OMA.S_oeis_a262922 A262922Bound

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H2_R1.H3 := by
  intro R u T N M hr _ hT he hM period _ _ odd even _ often _
  obtain ⟨t,rfl⟩ := he
  have ht : 3 ≤ t := by omega
  obtain ⟨C,L,hL,cap,after⟩ := addsGrow R u t N M ht hM period odd even
  let x (i : ℕ) := sequence R u (2*i)
  let y (i : ℕ) := sequence R u (2*i+1)
  let s (i : ℕ) := x (i+t) - x i
  let g (i : ℕ) := (x i).gcd (2*i+2)
  have rise (i : ℕ) (hi : L+1 ≤ i) : x (i+t) = x i + s i := by
    have h := grow R u t N M ht hM period odd (i-1) (by omega)
    rw [show i-1+1=i by omega,show i-1+t+1=i+t by omega] at h
    change x i < x (i+t) at h
    dsimp only [s]
    omega
  have ho (i : ℕ) (hi : L+1 ≤ i) :
      (y i).gcd (2*i+3) = 1 ∧ x (i+1) = y i + (2*i+3) + R := by
    refine ⟨odd i (by omega),?_⟩
    dsimp only [x,y]
    rw [show 2*(i+1)=2*i+1+1 by omega,recurrence_step262922 R u (2*i+1),if_pos (odd i (by omega))]
  have casesG (i : ℕ) (hi : L+1 ≤ i) : g i = 1 ∨ g i = 2 := by
    have h : g i ≤ 2 := even i (by omega)
    have h' : 0 < g i := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  have phase (i : ℕ) (hi : L+1 ≤ i) : g (i+t) = g i := by
    have iffB (j : ℕ) (hj : L+1 ≤ j) : B R u (t+t) (2*j) ↔ g j ≠ 1 :=
      ⟨fun hb ha => after j (by omega) ha hb,fun h => Or.inl h⟩
    have h : B R u (t+t) (2*i+(t+t)) ↔ B R u (t+t) (2*i) := period (2*i) (by omega)
    rw [show 2*i+(t+t) = 2*(i+t) by omega,iffB _ (by omega),iffB _ hi] at h
    have h1 := casesG i hi
    have h2 := casesG (i+t) (by omega)
    omega
  refine Track.impossible hr (M:=L+1) (C:=C) (t:=t)
    ⟨x,y,s,ht,fun i hi => cap i (by omega),rise,ho,phase,fun j hj => often j (by omega),?_⟩
  intro i hi
  have a := (ho i hi).2
  have b := (ho (i+t) (by omega)).2
  have r := rise i hi
  have h := rise (i+1) (by omega)
  rw [show i+1+t=i+t+1 by omega] at h
  rcases casesG i hi with hg | hg
  · have add (j : ℕ) (hj : g j = 1) : y j = x j + (2*j+2) + R := by
      dsimp only [x,y]
      rw [recurrence_step262922 R u (2*j),if_pos hj]
    have h1 := add _ hg
    have h2 := add _ ((phase i hi).trans hg)
    exact Or.inl ⟨hg,h1,by omega⟩
  · have div (j : ℕ) (hj : g j = 2) : 2*y j = x j := by
      have dv := Nat.gcd_dvd_left (x j) (2*j+2)
      change g j ∣ x j at dv
      rw [hj] at dv
      dsimp only [g,x,y] at *
      rw [recurrence_step262922 R u (2*j),if_neg (by omega),hj,Nat.mul_div_cancel' dv]
    have h1 := div _ hg
    have h2 := div _ ((phase i hi).trans hg)
    exact Or.inr ⟨hg,h1,by omega⟩
