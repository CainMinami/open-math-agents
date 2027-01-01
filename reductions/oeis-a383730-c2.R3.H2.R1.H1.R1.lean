import OMAReductions.R_oeis_a383730_c2_R3_H2_R1

/-!
# A383730. Local holes and sparse arrivals near row endpoints

Credit: @al5ar8.
Source: https://oeis.org/A383730

Write T m for the m-th triangular number. The corrected coordinate C is
twice the row endpoint minus an alternating phase. It stays constant on
rows where every preferred step is rejected.

The first test asks for a missing integer near this coordinate at one
instant. The second counts exceptional endpoints having few local first
visits in the preceding twelve rows, each with a hole in a given annulus.
A quiet stretch fills a long interval by the three residue classes of
preferred proposals. This bounds returns to a cell of corrected positions.
The other rows admit counting by disjoint first visits and a separate
packing argument for sites surrounded by covered intervals.
-/

namespace OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Finset

/-- At a late qualifying endpoint there is a hole within radius
2m + o(m) of half the corrected coordinate. -/
def H1 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
  let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
  ∀ q : ℕ, ∃ N : ℕ, ∀ m ≥ N, |a (T m)| < 2*(m : ℤ) →
    ∃ z : ℤ, z ∉ pre (T m) ∧ (q : ℤ)*|C m-2*z| ≤ (4*(q : ℤ)+1)*m

/-- W records sites near zero first visited in the last twelve rows.
Count only small nonempty W in which each new site still has a hole at
distance strictly above q and at most q squared. -/
def H2 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
  let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
      |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
  ∀ q : ℕ, ∃ N : ℕ, ∀ D ≥ N,
    let G := fun (m : ℕ) (y : ℤ) => ∃ z ∈ Icc (y-(q : ℤ)*q) (y+(q : ℤ)*q),
        z ∉ pre (T m) ∧ (q : ℤ) < |z-y|
    q * #((Icc 1 D).filter fun m =>
      E m ∧ 0 < #(W m) ∧ #(W m) ≤ q ∧ ∀ y ∈ W m, G m y) ≤ D

lemma earlier {y : ℤ} {m n : ℕ} (h : y ∈ pre m) (hm : m ≤ n) : y ∈ pre n := by
  obtain ⟨i,hi,he⟩ := (mem_pre _ _).mp h
  exact (mem_pre _ _).mpr ⟨i,hi.trans hm,he⟩

lemma in_row (m r : ℕ) (h : r ≤ m) : t (m*(m+1)/2+r+1) = r+1 := by
  let T := fun m : ℕ => m*(m+1)/2
  have inc : StrictMono T := tri_inc
  have tstep (k : ℕ) : T (k+1) = T k + (k+1) := tri_step k
  have e : Nat.findGreatest (fun k => k*(k+1)/2 < T m+r+1) (T m+r+1) = m := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨le_trans (inc.id_le m) (by omega), fun _ => ?_, ?_⟩
    · change T m < _
      omega
    intro k hk _ bad
    change T k < _ at bad
    have u := inc.monotone (show m+1 ≤ k by omega)
    rw [tstep] at u
    omega
  unfold t
  rw [e]
  change T m+r+1-T m = r+1
  omega


lemma center_bound :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
    ∀ m : ℕ, E m → |C m| ≤ 5*(m : ℤ) := by
  intro T u C E m h
  unfold E at h
  rw [abs_lt] at h
  unfold C u
  rw [abs_le]
  split <;> rcases neg_one_pow_eq_or ℤ (T m) with s|s <;> rw [s] <;>
    simp only [one_mul,neg_one_mul] <;> omega

lemma phase_ends :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let F := fun m i : ℕ => 4*a (T m+i) - (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) +
        (-1 : ℤ)^(T m)*(1-2*u m)
    ∀ m : ℕ, F m 0 = 2*C m ∧ F m (m+1) = 2*C (m+1) := by
  intro T u C F m
  constructor
  · unfold F C; simp only [add_zero,Nat.cast_zero]; ring
  have ev (j : ℕ) : u (2*j) = 2*(j : ℤ)+1 := by
    unfold u; rw [if_pos (by omega)]; push_cast; ring
  have od (j : ℕ) : u (2*j+1) = 1 := by unfold u; rw [if_neg (by omega)]
  have h (j : ℕ) : (-1 : ℤ)^(2*j) = 1 := by rw [pow_mul]; norm_num
  have hT : T (m+1) = T m + (m+1) := tri_step m
  unfold F C
  rw [hT, pow_add (-1 : ℤ) (T m) (m+1)]
  rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [show m=2*j by omega,ev,od,pow_succ (-1 : ℤ) (2*j),h]
    push_cast
    ring
  · rw [show m=2*j+1 by omega,od,show 2*j+1+1=2*(j+1) by omega,ev,h]
    push_cast
    ring

/-- Work backwards in one row. Knowing that visits close to the final
coordinate were old suffices to recover the entire row. -/
lemma row_reverse :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let F := fun m i : ℕ => 4*a (T m+i) - (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) +
        (-1 : ℤ)^(T m)*(1-2*u m)
    ∀ b m : ℕ, b ≤ m →
    (∀ z ∈ pre (T (m+1)), |C (m+1)-2*z| ≤ 2*((m : ℤ)+1) → z ∈ pre (T b)) →
    C m = C (m+1) ∧
      ∀ i ≤ m+1, F m i = 2*C (m+1) ∧ a (T m+i) ∈ pre (T b) := by
  intro T u C F b m hb ho
  have hin : StrictMono T := tri_inc
  have hT : T (m+1) = T m+(m+1) := tri_step m
  have h₀ : F m 0 = 2*C m := (phase_ends m).1
  have h₁ : F m (m+1) = 2*C (m+1) := (phase_ends m).2
  have old (i : ℕ) (hi : i ≤ m+1) (e : F m i = 2*C (m+1)) :
      a (T m+i) ∈ pre (T b) := by
    apply ho _ ((mem_pre _ _).mpr ⟨T m+i,by omega,rfl⟩)
    unfold F u at e
    rw [abs_le]
    split at e <;> rcases neg_one_pow_eq_or ℤ (T m+i) with s|s <;>
      rcases neg_one_pow_eq_or ℤ (T m) with t|t <;>
        rw [s,t] at e <;> simp only [one_mul,neg_one_mul] at e <;> omega
  have fixed (j : ℕ) (hj : j ≤ m+1) : F m (m+1-j) = 2*C (m+1) := by
    induction j with
    | zero => exact h₁
    | succ j ih =>
      let i := m+1-(j+1)
      have e : F m (i+1) = 2*C (m+1) := by
        rw [show i+1=m+1-j by unfold i; omega]
        exact ih (by omega)
      have hi : i ≤ m := by unfold i; omega
      have hh := old _ (by omega) e
      rw [← Nat.add_assoc (T m) i 1] at hh
      have hl := earlier hh ((hin.monotone hb).trans (Nat.le_add_right (T m) i))
      have ht : t (T m+i+1) = i+1 := in_row m i hi
      change F m i = _
      rw [← e]
      unfold F
      rw [← Nat.add_assoc (T m) i 1, fallback _ hl,ht,pow_succ (-1 : ℤ) (T m+i)]
      push_cast
      ring
  have f (i : ℕ) (hi : i ≤ m+1) : F m i = 2*C (m+1) := by
    have e := fixed (m+1-i) (by omega)
    rwa [show m+1-(m+1-i) = i by omega] at e
  have := f 0 (by omega)
  exact ⟨by omega,fun i hi => ⟨f i hi,old i hi (f i hi)⟩⟩


lemma reverse_block :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let F := fun m i : ℕ => 4*a (T m+i) - (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) +
        (-1 : ℤ)^(T m)*(1-2*u m)
    ∀ b m : ℕ, b ≤ m →
    (∀ z ∈ pre (T m), |C m-2*z| ≤ 2*(m : ℤ) → z ∈ pre (T b)) →
    C b = C m ∧ (∀ z ∈ pre (T m), z ∈ pre (T b)) ∧
      ∀ n, b ≤ n → n < m → ∀ i ≤ n+1, F n i = 2*C m := by
  intro T u C F b m hb ho
  have hin : StrictMono T := tri_inc
  have back (n : ℕ) (hn : b ≤ n) (hn' : n < m) (ec : C (n+1) = C m) :
      C n = C m ∧ ∀ i ≤ n+1, F n i = 2*C m ∧ a (T n+i) ∈ pre (T b) := by
    have h : ∀ z ∈ pre (T (n+1)), |C (n+1)-2*z| ≤ 2*((n : ℤ)+1) → z ∈ pre (T b) := by
      intro z hz hu
      rw [ec] at hu
      exact ho z (earlier hz (hin.monotone hn')) (by omega)
    have h' : C n = C (n+1) ∧ ∀ i ≤ n+1, F n i = 2*C (n+1) ∧
        a (T n+i) ∈ pre (T b) := row_reverse b n hn h
    rwa [ec] at h'
  have fixed (n : ℕ) (hn : b ≤ n) (hn' : n ≤ m) : C n = C m := by
    have aux (r : ℕ) (hr : b+r ≤ m) : C (m-r) = C m := by
      induction r with
      | zero => rfl
      | succ r ih =>
        apply (back (m-(r+1)) (by omega) (by omega) ?_).1
        rw [show m-(r+1)+1=m-r by omega]
        exact ih (by omega)
    simpa only [show m-(m-n)=n by omega] using aux (m-n) (by omega)
  refine ⟨fixed b le_rfl hb,?_,fun n hn hn' i hi =>
    ((back n hn hn' (fixed _ (by omega) hn')).2 i hi).1⟩
  have sub (n : ℕ) (hn : b ≤ n) (hn' : n ≤ m) (z : ℤ) (hz : z ∈ pre (T n)) :
      z ∈ pre (T b) := by
    induction n, hn using Nat.le_induction with
    | base => exact hz
    | succ n hn ih =>
      obtain ⟨i,hi,hz⟩ := (mem_pre _ _).mp hz
      by_cases h : i ≤ T n
      · exact ih (by omega) ((mem_pre _ _).mpr ⟨i,h,hz⟩)
      · rw [show T (n+1) = T n+(n+1) from tri_step n] at hi
        have v := ((back n hn hn' (fixed _ (by omega) hn')).2 (i-T n) (by omega)).2
        rwa [show T n+(i-T n)=i by omega,hz] at v
  exact sub m hb le_rfl

lemma phase_sign (n : ℕ) (hn : n%2=0) :
    (-1 : ℤ)^(n*(n+1)/2) = if n%4=0 then 1 else -1 := by
  have g : n*(n+1)/2 = n/2*(n+1) := by
    have h : n/2*(n+1)*2 = n*(n+1) := by
      rw [show n/2*(n+1)*2 = n/2*2*(n+1) by ring,show n/2*2=n by omega]
    omega
  rw [g,mul_comm,pow_mul]
  have e : (-1 : ℤ)^(n+1) = -1 := by
    rw [show n+1=2*(n/2)+1 by omega,pow_succ,pow_mul]; norm_num
  rw [e]
  split
  · rw [show n/2=2*(n/4) by omega,pow_mul]; norm_num
  · rw [show n/2=2*(n/4)+1 by omega,pow_succ,pow_mul]; norm_num

/-- Choose one of the twelve recent rows. Its orientation and congruence
give either an actual landing or a preferred proposal at distance d. -/
lemma choose_row (m : ℕ) (hm : 12 ≤ m) (s d : ℤ) (hs : s=1 ∨ s = -1)
    (hd : d%2=1) :
    ∃ n : ℕ, m-12 ≤ n ∧ n < m ∧ n%2=0 ∧ (-1 : ℤ)^(n*(n+1)/2) = s ∧
      (d-n-3)%6=0 := by
  let p : ℤ := if s=1 then 0 else 2
  let r := p+4*(((p+3-d)/2)%3)
  let n := ((m : ℤ)-1-(((m : ℤ)-1-r)%12)).toNat
  have b : (n : ℤ) = (m : ℤ)-1-(((m : ℤ)-1-r)%12) := by unfold n; omega
  have e : ((n : ℤ)-r)%12=0 := by omega
  have h4 : (s=1 ∧ n%4=0) ∨ (s = -1 ∧ n%4=2) := by
    unfold r p at e
    rcases hs with rfl|rfl <;> norm_num at e ⊢ <;> omega
  have h2 : n%2=0 := by omega
  refine ⟨n,by omega,by omega,h2,?_,?_⟩
  · rw [phase_sign n h2]; split <;> omega
  · unfold r p at e
    rcases hs with rfl|rfl <;> norm_num at e <;> omega



lemma center_odd :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    ∀ m, C m % 2 = 1 := by
  intro T u C m
  unfold C u
  split <;> rcases neg_one_pow_eq_or ℤ (T m) with s|s <;>
    rw [s] <;> simp only [one_mul,neg_one_mul] <;> omega

/-- Absence of recent local first visits gives a complete interval,
including the extremes contributed only by preferred proposals. -/
theorem window_fill :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
    let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
        |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
    ∀ m : ℕ, 12 ≤ m → E m → #(W m) = 0 →
      ∀ z : ℤ, |C m-2*z| ≤ 4*(m : ℤ)-48 → z ∈ pre (T m) := by
  intro T u C E W m hm he hw z hz
  let F := fun m i : ℕ => 4*a (T m+i) - (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) +
      (-1 : ℤ)^(T m)*(1-2*u m)
  have hb : |C m| ≤ 5*(m : ℤ) := center_bound m he
  have o : ∀ y ∈ pre (T m), |C m-2*y| ≤ 2*(m : ℤ) → y ∈ pre (T (m-12)) := by
    intro y hy h
    by_contra hno
    have hv : |y| ≤ 4*(m : ℤ) := by rw [abs_le] at hb h ⊢; omega
    have hmem : y ∈ W m := mem_filter.mpr ⟨List.mem_toFinset.mpr hy,hv,hno⟩
    have := card_pos.mpr (show (W m).Nonempty from ⟨y,hmem⟩)
    omega
  have fixed : ∀ n, m-12 ≤ n → n < m → ∀ i ≤ n+1, F n i = 2*C m :=
    (reverse_block (m-12) m (by omega) o).2.2
  let d := |C m-2*z|
  let s : ℤ := if C m ≤ 2*z then 1 else -1
  have hs : s=1 ∨ s = -1 := by unfold s; split <;> simp
  have hd : d%2=1 := by
    have h : C m%2 = 1 := center_odd m
    unfold d; rw [abs_eq_max_neg]; cases le_total (C m-2*z) (-(C m-2*z)) with
    | inl h' => rw [max_eq_right h']; omega
    | inr h' => rw [max_eq_left h']; omega
  have hd' : 0 ≤ d := abs_nonneg _
  have rel : 2*z-C m = s*d := by
    unfold s d
    split
    · rw [abs_of_nonpos (by omega),one_mul]; omega
    · rw [abs_of_nonneg (by omega),neg_one_mul]; omega
  obtain ⟨n,hn,hn',par,sgn,cong⟩ := choose_row m hm s d hs hd
  change (-1 : ℤ)^(T n) = s at sgn
  change d ≤ _ at hz
  have un : u n = (n : ℤ)+1 := by unfold u; rw [if_pos par]
  have ht : T n+(n+1) ≤ T m := by
    rw [← show T (n+1)=T n+(n+1) from tri_step n]
    exact tri_inc.monotone hn'
  by_cases low : d < n
  · let i := ((n : ℤ)-d).toNat
    have hi : i ≤ n := by unfold i; omega
    have odd : i = 2*(i/2)+1 := by unfold i; omega
    have sig : (-1 : ℤ)^(T n+i) = -s := by
      rw [pow_add,sgn]
      conv_lhs => rhs; rw [odd,pow_succ,pow_mul]
      norm_num
    have f := fixed n hn hn' i (by omega)
    unfold F at f
    rw [sig,sgn,un] at f
    refine (mem_pre _ _).mpr ⟨T n+i,by omega,?_⟩
    have hv : (i : ℤ) = n-d := by unfold i; omega
    rcases hs with e|e <;> simp only [e,neg_neg,one_mul,neg_one_mul] at f rel <;> omega
  · let i := ((d-n-3)/3).toNat
    have hi : i ≤ n := by unfold i; omega
    have even : i = 2*(i/2) := by unfold i; omega
    have sig : (-1 : ℤ)^(T n+i) = s := by
      rw [pow_add,sgn]
      conv_lhs => rhs; rw [even,pow_mul]
      norm_num
    have f := fixed n hn hn' i (by omega)
    unfold F at f
    rw [sig,sgn,un] at f
    obtain ⟨j,hj,hj'⟩ := reached (T n+i)
    have ht' : t (T n+i+1) = i+1 := in_row n i hi
    rw [sig,ht'] at hj'
    refine (mem_pre _ _).mpr ⟨j,by omega,?_⟩
    have hv : 3*(i : ℤ) = d-n-3 := by unfold i; omega
    rcases hs with e|e <;> simp only [e,one_mul,neg_one_mul,mul_one,mul_neg_one] at f rel hj' <;> omega




lemma same_bucket {x y k : ℕ} (hk : 0 < k) (h : x/k = y/k) :
    x < y+k ∧ y < x+k := by
  have h1 := Nat.mod_add_div x k
  have h2 := Nat.mod_add_div y k
  rw [h] at h1
  have := Nat.mod_lt x hk
  have := Nat.mod_lt y hk
  omega

lemma mod_gap {x y L : ℕ} (h : x%(L+1) = y%(L+1)) (hxy : y ≤ x+L) : y ≤ x := by
  have a := Nat.mod_add_div x (L+1)
  have b := Nat.mod_add_div y (L+1)
  rw [h] at a
  rcases le_or_gt (y/(L+1)) (x/(L+1)) with l|l
  · have := Nat.mul_le_mul_left (L+1) l
    omega
  · have hh := Nat.mul_le_mul_left (L+1) (show x/(L+1)+1 ≤ y/(L+1) from l)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega

lemma twelve {m n : ℕ} (h : m%12 = n%12) (hp : m < n) : m ≤ n-12 := by omega

/-- A hole at one end of a quiet stretch forbids a later quiet endpoint
in the same cell unless the time difference is short. -/
lemma quiet_gap (hyp : H1) (q : ℕ) (hq : 0 < q) :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
    let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
        |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
    ∃ M : ℕ, ∀ D k m n : ℕ, M ≤ m → 4*k ≤ m → m < n → n ≤ D →
      E m → E n → #(W m) = 0 → #(W n) = 0 →
      n < m+k → |C n-C m| ≤ 4*(k : ℤ) → n ≤ m + (D/q+48) := by
  intro T u C E W
  obtain ⟨N,hN⟩ := hyp q
  refine ⟨N+96,?_⟩
  intro D k m n hour hmk hmn hD em en wm wn ht hc
  obtain ⟨z,ho,hz⟩ : ∃ z : ℤ, z ∉ pre (T m) ∧ (q : ℤ)*|C m-2*z| ≤ (4*(q : ℤ)+1)*m :=
    hN m (by omega) em
  have rev : ∀ w ∈ pre (T n), |C n-2*w| ≤ 2*(n : ℤ) → w ∈ pre (T m) := by
    intro w _ hw
    apply window_fill m (by omega) em wm
    change |C m-2*w| ≤ _
    rw [abs_le] at hc hw ⊢; omega
  have he : C m = C n ∧ (∀ w ∈ pre (T n), w ∈ pre (T m)) :=
    ⟨(reverse_block m n hmn.le rev).1,(reverse_block m n hmn.le rev).2.1⟩
  have lo : 4*(n : ℤ)-48 < |C m-2*z| := by
    by_contra! h
    rw [he.1] at h
    exact ho (he.2 z (window_fill n (by omega) en wn z h))
  have b := (mul_le_mul_of_nonneg_left lo.le (by omega : 0 ≤ (q : ℤ))).trans hz
  have g : q*n ≤ q*(m+48)+D := by
    have h' := Nat.mul_le_mul_left q hmn.le
    zify at h' ⊢
    nlinarith
  by_cases h : n ≤ m+48
  · exact h.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  have le : n-(m+48) ≤ D/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.sub_mul,mul_comm n q,mul_comm (m+48) q]
    omega
  omega

lemma quiet_count (hyp : H1) (q : ℕ) (hq : 0 < q) :
    let T := fun m : ℕ => m*(m+1)/2
    let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
    let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
        |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
    ∃ M : ℕ, ∀ D k : ℕ, 0 < k → M ≤ 4*k →
      ∀ S : Finset ℕ, (∀ m ∈ S, 4*k ≤ m ∧ m ≤ D ∧ E m ∧ #(W m) = 0) →
      #S ≤ (D/k+1)*(12*D/(4*k)+1)*(D/q+49) := by
  intro T E W
  let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
  let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
  obtain ⟨M,hM⟩ := quiet_gap hyp q hq
  refine ⟨M,?_⟩
  intro D k hk hm S h
  let y := fun m => (C m+6*(D : ℤ)).toNat
  let f := fun m : ℕ => ((m/k,y m/(4*k)),m%(D/q+49))
  have hy (m : ℕ) (g : m ∈ S) : (y m : ℤ) = C m+6*(D : ℤ) ∧ y m ≤ 12*D := by
    obtain ⟨_,hd,he,_⟩ := h m g
    have a : |C m| ≤ 5*(m : ℤ) := center_bound m he
    rw [abs_le] at a
    unfold y; omega
  have sep (m n : ℕ) (a : m ∈ S) (b : n ∈ S) (e : f m = f n) (l : m < n) : False := by
    obtain ⟨hl,_,he,hw⟩ := h m a
    obtain ⟨_,hu,he',hw'⟩ := h n b
    have ht := same_bucket hk (show m/k = n/k from congrArg (fun x => x.1.1) e)
    have hc := same_bucket (show 0 < 4*k by omega)
      (show y m/(4*k) = y n/(4*k) from congrArg (fun x => x.1.2) e)
    have g : |C n-C m| ≤ 4*(k : ℤ) := by
      have := (hy m a).1
      have := (hy n b).1
      rw [abs_le]; omega
    have hu' := hM D k m n (hm.trans hl) hl l hu he he' hw hw' ht.2 g
    exact l.not_ge (mod_gap (L := D/q+48) (congrArg Prod.snd e) hu')
  have card : #S ≤ #(((range (D/k+1)) ×ˢ (range (12*D/(4*k)+1))) ×ˢ (range (D/q+49))) := by
    apply card_le_card_of_injOn f
    · intro m g
      refine mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos (D/q+48)))⟩
      · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h m g).2.1))
      · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hy m g).2))
    · intro m a n b e
      exact le_antisymm (le_of_not_gt (sep n m b a e.symm)) (le_of_not_gt (sep m n a b e))
  simpa only [card_product,card_range] using card




/-- Each site belongs to at most twelve windows whose current row
indices have distinct residues modulo twelve. -/
lemma new_far :
    let T := fun m : ℕ => m*(m+1)/2
    let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
        |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
    ∀ m n : ℕ, m%12 = n%12 → m < n → ∀ y ∈ W m, y ∉ W n := by
  intro T W m n e l y hy hz
  have hm := List.mem_toFinset.mp (mem_filter.mp hy).1
  have hn := (mem_filter.mp hz).2.2
  exact hn (earlier hm (tri_inc.monotone (twelve e l)))

lemma many_count (D q : ℕ) :
    let T := fun m : ℕ => m*(m+1)/2
    let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
        |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
    ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ D ∧ q < #(W m)) →
      q * #S ≤ (8*D+1)*12 := by
  intro T W S h
  have c : q * #S ≤ #(S.sigma W) := by
    rw [card_sigma,Nat.mul_comm]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := S) (f := fun _ => q) (g := fun m => #(W m))
        (fun m hm => (h m hm).2.le))
  let f := fun p : (Σ _ : ℕ, ℤ) => (p.2,p.1%12)
  have b : #(S.sigma W) ≤ #((Icc (-(4*(D : ℤ))) (4*(D : ℤ))) ×ˢ (range 12)) := by
    apply card_le_card_of_injOn f
    · rintro ⟨m,y⟩ g
      obtain ⟨hm,hy⟩ := mem_sigma.mp g
      have hu := (h m hm).1
      have hv : |y| ≤ 4*(m : ℤ) := (mem_filter.mp hy).2.1
      rw [abs_le] at hv
      exact mem_product.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega),mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    · rintro ⟨m,y⟩ hm ⟨n,z⟩ hn eq
      have e : y = z := congrArg Prod.fst eq
      have e' : m%12 = n%12 := congrArg Prod.snd eq
      subst z
      have hy : y ∈ W m := (mem_sigma.mp hm).2
      have hz : y ∈ W n := (mem_sigma.mp hn).2
      have hmn : m = n := le_antisymm
        (le_of_not_gt (fun l => new_far n m e'.symm l y hz hy))
        (le_of_not_gt (fun l => new_far m n e' l y hy hz))
      subst n
      rfl
  rw [card_product,Int.card_Icc,card_range] at b
  exact c.trans (b.trans (Nat.mul_le_mul_right _ (by omega)))

/-- A newly visited site y with all distances in (q,q²] already covered
prevents another such site at those distances in later disjoint windows. -/
lemma guarded_count (D q : ℕ) :
    let T := fun m : ℕ => m*(m+1)/2
    let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
        |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
    let G := fun (m : ℕ) (y : ℤ) => ∃ z ∈ Icc (y-(q : ℤ)*q) (y+(q : ℤ)*q),
        z ∉ pre (T m) ∧ (q : ℤ) < |z-y|
    ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ D ∧ ∃ y ∈ W m, ¬G m y) →
      #S ≤ (8*D/(q*q+1)+1)*(q+1)*12 := by
  classical
  intro T W G S h
  have ex (m : ℕ) (hm : m ∈ S) : ∃ y ∈ W m, ¬G m y := (h m hm).2
  choose! y hy using ex
  let x := fun m => (y m+4*(D : ℤ)).toNat
  let f := fun m : ℕ => ((x m/(q*q+1),x m%(q+1)),m%12)
  have hx (m : ℕ) (hm : m ∈ S) : (x m : ℤ) = y m+4*(D : ℤ) ∧ x m ≤ 8*D := by
    have hd := (h m hm).1
    have hb : |y m| ≤ 4*(m : ℤ) := (mem_filter.mp (hy m hm).1).2.1
    rw [abs_le] at hb
    unfold x; omega
  have sep (m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) (hf : f m = f n) (l : m < n) : False := by
    have b := same_bucket (show 0 < q*q+1 by omega)
      (show x m/(q*q+1) = x n/(q*q+1) from congrArg (fun z => z.1.1) hf)
    have e : x m%(q+1) = x n%(q+1) := congrArg (fun z => z.1.2) hf
    have e' : m%12 = n%12 := congrArg Prod.snd hf
    have em := (hx m hm).1
    have en := (hx n hn).1
    have he : y n ∉ pre (T m) := fun hp =>
      (mem_filter.mp (hy n hn).1).2.2 (earlier hp (tri_inc.monotone (twelve e' l)))
    have ha : |y n-y m| ≤ (q : ℤ) := by
      by_contra! bad
      apply (hy m hm).2
      refine ⟨y n,mem_Icc.mpr ?_,he,bad⟩
      rw [← Nat.cast_mul]
      omega
    rw [abs_le] at ha
    have hi := mod_gap e (by omega)
    have hj := mod_gap e.symm (by omega)
    have hy' := List.mem_toFinset.mp (mem_filter.mp (hy m hm).1).1
    exact he (by rw [show y n = y m by omega]; exact hy')
  have card : #S ≤ #(((range (8*D/(q*q+1)+1)) ×ˢ (range (q+1))) ×ˢ (range 12)) := by
    apply card_le_card_of_injOn f
    · intro m hm
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (hx m hm).2)),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩,mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    · intro m hm n hn e
      exact le_antisymm (le_of_not_gt (sep n m hn hm e.symm))
        (le_of_not_gt (sep m n hm hn e))
  simpa only [card_product,card_range] using card



lemma guarded_cost (D q : ℕ) (hq : 0 < q) (hd : q*q ≤ D) :
    q*((8*D/(q*q+1)+1)*(q+1)*12) ≤ 216*D := by
  let L := 8*D/(q*q+1)
  have h : L * (q*q+1) ≤ 8*D := Nat.div_mul_le_self _ _
  have hb : (L+1)*(q*q) ≤ 9*D := by
    rw [Nat.mul_add] at h
    rw [Nat.add_mul,one_mul]
    omega
  calc
    _ = (L+1)*q*12*(q+1) := by unfold L; ring
    _ ≤ (L+1)*q*12*(2*q) := Nat.mul_le_mul_left _ (by omega)
    _ = (L+1)*(q*q)*24 := by ring
    _ ≤ 216*D := by omega

lemma cell_cost (D q B k : ℕ) (hk : 0 < k) (hB : D < 2*B*k) (hd : 49*q ≤ D) :
    q*((D/k+1)*(12*D/(4*k)+1)*(D/q+49)) ≤ (2*B+1)*(6*B+1)*(2*D) := by
  have h1 : D/k < 2*B := (Nat.div_lt_iff_lt_mul hk).mpr hB
  have h2 : 12*D/(4*k) < 6*B := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*k)).mpr
    nlinarith
  have h3 : q*(D/q+49) ≤ 2*D := by
    have h : D/q*q ≤ D := Nat.div_mul_le_self _ _
    rw [Nat.mul_add,mul_comm q (D/q),mul_comm q 49]
    omega
  rw [show q*((D/k+1)*(12*D/(4*k)+1)*(D/q+49)) =
    (D/k+1)*(12*D/(4*k)+1)*(q*(D/q+49)) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h3

lemma both_counts (hs : H1) (ht : H2) (q : ℕ) (hq : 0 < q) :
    let T := fun m : ℕ => m*(m+1)/2
    let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
    ∃ N, ∀ D ≥ N, ∀ k : ℕ, 0 < k → N ≤ 4*k →
      q * #((Icc 1 D).filter E) ≤
        q * (4*k) + q*((D/k+1)*(12*D/(4*k)+1)*(D/q+49)) + 325*D := by
  classical
  intro T E
  let W := fun m : ℕ => (pre (T m)).toFinset.filter fun z =>
      |z| ≤ 4*(m : ℤ) ∧ z ∉ pre (T (m-12))
  let G := fun (m : ℕ) (y : ℤ) => ∃ z ∈ Icc (y-(q : ℤ)*q) (y+(q : ℤ)*q),
      z ∉ pre (T m) ∧ (q : ℤ) < |z-y|
  obtain ⟨M,hm⟩ := quiet_count hs q hq
  obtain ⟨L,hl⟩ := ht q
  refine ⟨M+L+q*q+1,?_⟩
  intro D hd k hk hk'
  let A := (Icc 1 D).filter E
  let X := A.filter fun m => 4*k ≤ m ∧ #(W m) = 0
  let Y := A.filter fun m => q < #(W m)
  let Z := A.filter fun m => ∃ y ∈ W m, ¬G m y
  let U := (Icc 1 D).filter fun m =>
    E m ∧ 0 < #(W m) ∧ #(W m) ≤ q ∧ ∀ y ∈ W m, G m y
  have ax : #X ≤ (D/k+1)*(12*D/(4*k)+1)*(D/q+49) := by
    apply hm D k hk (by omega)
    intro m hx
    obtain ⟨ha,hk,hx⟩ := mem_filter.mp hx
    obtain ⟨hi,he⟩ := mem_filter.mp ha
    exact ⟨hk,(mem_Icc.mp hi).2,he,hx⟩
  have ay : q * #Y ≤ (8*D+1)*12 := by
    apply many_count D q
    intro m hy
    obtain ⟨ha,hq⟩ := mem_filter.mp hy
    exact ⟨(mem_Icc.mp (mem_filter.mp ha).1).2,hq⟩
  have az : q * #Z ≤ 216*D := by
    refine (Nat.mul_le_mul_left q ?_).trans (guarded_cost D q hq (by omega))
    apply guarded_count D q
    intro m hz
    obtain ⟨ha,hz⟩ := mem_filter.mp hz
    exact ⟨(mem_Icc.mp (mem_filter.mp ha).1).2,hz⟩
  have au : q * #U ≤ D := hl D (by omega)
  have sub : A ⊆ (((range (4*k) ∪ X) ∪ Y) ∪ Z) ∪ U := by
    intro m ha
    obtain ⟨hi,he⟩ := mem_filter.mp ha
    simp only [mem_union]
    by_cases old : ∃ y ∈ W m, ¬G m y
    · exact .inl (.inr (mem_filter.mpr ⟨ha,old⟩))
    by_cases big : q < #(W m)
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨ha,big⟩)))
    by_cases empty : #(W m) = 0
    · rcases lt_or_ge m (4*k) with l|l
      · exact .inl (.inl (.inl (.inl (mem_range.mpr l))))
      · exact .inl (.inl (.inl (.inr (mem_filter.mpr ⟨ha,l,empty⟩))))
    · exact .inr (mem_filter.mpr ⟨hi,he,by omega,by omega,fun y hy => by
        by_contra h; exact old ⟨y,hy,h⟩⟩)
  have c : #A ≤ 4*k + #X + #Y + #Z + #U := by
    have h1 := card_union_le (range (4*k)) X
    have h2 := card_union_le (range (4*k) ∪ X) Y
    have h3 := card_union_le ((range (4*k) ∪ X) ∪ Y) Z
    have h4 := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at h1
    omega
  refine (Nat.mul_le_mul_left q c).trans ?_
  rw [Nat.mul_add q _ (#U),Nat.mul_add q _ (#Z),Nat.mul_add q _ (#Y),Nat.mul_add q _ (#X)]
  have a := Nat.mul_le_mul_left q ax
  omega



theorem main : H1 → H2 → OMA.R_oeis_a383730_c2_R3_H2_R1.H1 := by
  intro hs ht p
  by_cases hp : p = 0
  · subst p; exact ⟨0,fun D _ => by simp⟩
  let T := fun m : ℕ => m*(m+1)/2
  let E := fun m : ℕ => |a (T m)| < 2*(m : ℤ)
  let B := 8*p
  let R := (2*B+1)*(6*B+1)
  let f := 2*R+325
  let q := 2*f*p
  have hB : 0 < B := by unfold B; omega
  have hf : 0 < f := by unfold f; omega
  have hq : 0 < q := by unfold q; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨M,hM⟩ := both_counts hs ht q hq
  refine ⟨(M+1)*B+49*q,?_⟩
  intro D hd
  let k := D/B
  have hk : M+1 ≤ k := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hd' : D < 2*B*k := by
    have g : D < (k+1)*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self k)
    have h := Nat.mul_le_mul_right B (show k+1 ≤ 2*k by omega)
    rw [show 2*k*B = 2*B*k by ring] at h
    exact g.trans_le h
  have c := hM D (by nlinarith) k (by omega) (by omega)
  have w : q*((D/k+1)*(12*D/(4*k)+1)*(D/q+49)) ≤ R*(2*D) :=
    cell_cost D q B k (by omega) hd' (by omega)
  let A := #((Icc 1 D).filter E)
  have ha : q*A ≤ q*(4*k)+f*D := by
    rw [show f*D = R*(2*D)+325*D by unfold f; ring]
    change q*A ≤ _ at c
    omega
  have hb : q*(4*k) ≤ f*D := by
    rw [show q*(4*k) = f*(k*B) by unfold q B; ring]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self D B)
  change p*A ≤ D
  apply Nat.le_of_mul_le_mul_left _ hf
  rw [show q*A = 2*(f*(p*A)) by unfold q; ring] at ha
  omega

end OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1
