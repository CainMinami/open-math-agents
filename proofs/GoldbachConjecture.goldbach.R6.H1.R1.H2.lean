import OMAReductions.R_GoldbachConjecture_goldbach_R6_H1_R1

-- Credit: @signal-y-observatory
-- Exact residue-class reduction, analytic lower bound, and finite certificate cover.

-- GoldbachTailAffine.lean
section

open Finset Nat
open scoped ArithmeticFunction BigOperators
namespace GoldbachTailAffine

-- Real signed residue character: 0 on multiples of three, +1 on 1, -1 on 2.
def chiI (n : ℕ) : ℤ := if n%3=0 then 0 else if n%3=1 then 1 else -1
noncomputable def chi (n : ℕ) : ℝ := chiI n

theorem chiI_period (n : ℕ) : chiI (n+3)=chiI n := by
  simp [chiI]

theorem chiI_mul (m n : ℕ) : chiI (m*n)=chiI m*chiI n := by
  unfold chiI
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0<3)
  have hn := Nat.mod_lt n (by decide : 0<3)
  interval_cases h : m%3 <;> interval_cases h' : n%3 <;> norm_num [h,h']

theorem chi_mul (m n : ℕ) : chi (m*n)=chi m*chi n := by
  unfold chi
  rw [chiI_mul,Int.cast_mul]

theorem chi_abs (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi chiI
  split_ifs <;> norm_num

theorem chi_zero (n : ℕ) (h : 3∣n) : chi n=0 := by
  simp [chi,chiI,Nat.mod_eq_zero_of_dvd h]

noncomputable def logMass (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, Real.log j
noncomputable def F (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, chi j * Real.log j
noncomputable def signedPsi (n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 n, chi j * ArithmeticFunction.vonMangoldt j

-- Exact finite hyperbola transport: (original label, factor pair) and
-- (first factor, second factor) name the same physical summand.
theorem hyperbola_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), f d m := by
  classical
  have hfilter (n : ℕ) (hn : n∈Icc 1 N) :
      ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p : ℕ×ℕ => p.1*p.2=n) =
        n.divisorsAntidiagonal := by
    ext p
    rcases p with ⟨d,m⟩
    simp only [mem_filter,mem_product,mem_Icc,Nat.mem_divisorsAntidiagonal]
    have hN := mem_Icc.mp hn
    constructor
    · rintro ⟨_,h⟩
      exact ⟨h,by omega⟩
    · rintro ⟨h,hn0⟩
      have hd : 0< d := by by_contra! hd; simp [show d=0 by omega] at h; omega
      have hm : 0< m := by by_contra! hm; simp [show m=0 by omega] at h; omega
      have hdN : d≤ N := (Nat.le_of_dvd (by omega : 0< n) ⟨m,h.symm⟩).trans hN.2
      have hmN : m≤ N := (Nat.le_of_dvd (by omega : 0< n) ⟨d,by rw [mul_comm]; exact h.symm⟩).trans hN.2
      exact ⟨⟨⟨hd,hdN⟩,⟨hm,hmN⟩⟩,h⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ (Icc 1 N) ×ˢ (Icc 1 N),
      if p.1*p.2=n then f p.1 p.2 else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← hfilter n hn,sum_filter]
    _ = ∑ p ∈ (Icc 1 N) ×ˢ (Icc 1 N),
      if p.1*p.2∈Icc 1 N then f p.1 p.2 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_ite_eq]
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      congr 1
      ext m
      simp only [mem_filter,mem_Icc]
      have hd0 : 0< d := (mem_Icc.mp hd).1
      constructor
      · rintro ⟨⟨hm,_⟩,_,hprod⟩
        exact ⟨hm,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hprod)⟩
      · rintro ⟨hm,hmN⟩
        have hprod := (Nat.le_div_iff_mul_le hd0).mp hmN
        exact ⟨⟨hm,hmN.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hm,by simpa [mul_comm] using hprod⟩

-- Möbius inversion respects the exact residue character as a multiplicative
-- witness. The full unbounded prefix is recovered, rather than a sample.
theorem signed_vonMangoldt (n : ℕ) :
    chi n * ArithmeticFunction.vonMangoldt n =
      ∑ p ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius p.1 : ℤ):ℝ)*chi p.1*(chi p.2*Real.log p.2) := by
  have h : ArithmeticFunction.vonMangoldt n =
      ∑ p ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius p.1 : ℤ):ℝ)*Real.log p.2 := by
    rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,
      ArithmeticFunction.mul_apply]
    rfl
  rw [h,mul_sum]
  apply sum_congr rfl
  intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← he,chi_mul]
  ring

theorem signed_prefix_inversion (N : ℕ) :
    signedPsi N = ∑ d ∈ Icc 1 N,
      ((ArithmeticFunction.moebius d : ℤ):ℝ)*chi d*F (N/d) := by
  unfold signedPsi F
  simp_rw [signed_vonMangoldt]
  rw [hyperbola_sum N (fun d m => ((ArithmeticFunction.moebius d:ℤ):ℝ)*chi d*(chi m*Real.log m))]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]

-- Remove redundant and zero-weight Möbius directions before any estimate.
theorem moebius_chi_zero_of_four (n : ℕ) (h : 4∣n) :
    ((ArithmeticFunction.moebius n : ℤ):ℝ)*chi n=0 := by
  have hn : ¬ Squarefree n := by
    intro hs
    have : Squarefree (4:ℕ) := hs.squarefree_of_dvd h
    exact (by decide : ¬ Squarefree (4:ℕ)) this
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn,Int.cast_zero,zero_mul]

theorem moebius_chi_zero_of_three (n : ℕ) (h : 3∣n) :
    ((ArithmeticFunction.moebius n : ℤ):ℝ)*chi n=0 := by rw [chi_zero n h,mul_zero]

def active (n : ℕ) : Prop := n%3 ≠ 0 ∧ n%4 ≠ 0
instance : DecidablePred active := fun n => inferInstanceAs (Decidable (n%3≠0 ∧ n%4≠0))

theorem weight_bound (n : ℕ) :
    |((ArithmeticFunction.moebius n : ℤ):ℝ)*chi n| ≤ if active n then 1 else 0 := by
  classical
  by_cases h : active n
  · rw [if_pos h,abs_mul]
    have hm : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
    exact mul_le_one₀ hm (abs_nonneg _) (chi_abs n)
  · rw [if_neg h]
    by_cases h3 : n%3=0
    · rw [moebius_chi_zero_of_three n (Nat.dvd_of_mod_eq_zero h3),abs_zero]
    · have h4 : n%4=0 := by
        by_contra! hn
        exact h ⟨h3,hn⟩
      rw [moebius_chi_zero_of_four n (Nat.dvd_of_mod_eq_zero h4),abs_zero]

theorem signed_majorant (N : ℕ) :
    |signedPsi N| ≤ ∑ d ∈ (Icc 1 N).filter active, |F (N/d)| := by
  classical
  rw [signed_prefix_inversion]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, |(((ArithmeticFunction.moebius d : ℤ):ℝ)*chi d)*F (N/d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, if active d then |F (N/d)| else 0 := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (weight_bound d) (abs_nonneg (F (N/d)))
      split_ifs at * <;> simpa using h
    _ = _ := by rw [sum_filter]

-- Chebyshev's 30-period floor coefficient. There is no loss of the
-- original divisor: every coefficient is either 0 or 1.
def coefficient (t : ℕ) : ℤ :=
  (t:ℤ)-((t/2:ℕ):ℤ)-((t/3:ℕ):ℤ)-((t/5:ℕ):ℤ)+((t/30:ℕ):ℤ)

theorem coefficient_range (t : ℕ) : 0≤ coefficient t ∧ coefficient t≤1 := by
  unfold coefficient
  omega

theorem coefficient_period (t : ℕ) : coefficient (t+30)=coefficient t := by
  unfold coefficient
  omega

-- log(N!) is the exact divisor-prefix mass, expressed by the floor chart.
theorem logMass_floor (N : ℕ) :
    logMass N = ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d * (N/d:ℕ) := by
  unfold logMass
  have h (n : ℕ) : Real.log n = ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.vonMangoldt d), ArithmeticFunction.vonMangoldt_sum]
  simp_rw [h]
  rw [hyperbola_sum N (fun d _ => ArithmeticFunction.vonMangoldt d)]
  apply sum_congr rfl
  intro d _
  simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]

theorem logMass_scaled (N k : ℕ) (_hk : 0< k) :
    logMass (N/k) = ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N/d/k:ℕ):ℝ) := by
  rw [logMass_floor]
  have h (d : ℕ) : N/d/k=N/k/d := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]
  simp_rw [h]
  apply sum_subset
  · intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans (Nat.div_le_self _ _)⟩
  · intro d hd hn
    have hd' : N/k< d := by
      by_contra! hh
      exact hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hh⟩)
    rw [Nat.div_eq_of_lt hd',Nat.cast_zero,mul_zero]

theorem chebyshev_floor_lower (N : ℕ) :
    logMass N-logMass (N/2)-logMass (N/3)-logMass (N/5)+logMass (N/30) ≤
      ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d := by
  rw [logMass_floor N, logMass_scaled N 2 (by decide),logMass_scaled N 3 (by decide),
    logMass_scaled N 5 (by decide),logMass_scaled N 30 (by decide)]
  simp_rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have h : (coefficient (N/d):ℝ) ≤ 1 := by
    exact_mod_cast (coefficient_range (N/d)).2
  have hnon := ArithmeticFunction.vonMangoldt_nonneg (n:=d)
  have hh := mul_le_mul_of_nonneg_left h hnon
  simp only [coefficient,Int.cast_add,Int.cast_sub,Int.cast_natCast] at hh
  nlinarith only [hh]

-- Exact density of the surviving directions in a period of twelve.
def activeCount (n : ℕ) : ℕ := ((Icc 1 n).filter active).card

def correction (r : ℕ) : ℤ :=
  if r=1 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=11 then 1 else
  if r=2 then 2 else if r=9 then -1 else 0

theorem activeCount_succ (n : ℕ) : activeCount (n+1)=activeCount n + if active (n+1) then 1 else 0 := by
  have h : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  unfold activeCount
  rw [h,filter_insert]
  by_cases h' : active (n+1)
  · simp [h',show n+1∉(Icc 1 n).filter active by simp]
  · simp [h']

theorem active_count_exact (n : ℕ) :
    2*(activeCount n:ℤ)-(n:ℤ) = correction (n%12) := by
  induction n with
  | zero => simp [activeCount,correction]
  | succ n ih =>
    rw [activeCount_succ]
    have hn : n%12<12 := Nat.mod_lt _ (by decide)
    have h3 : (n+1)%3=(n%12+1)%3 := by omega
    have h4 : (n+1)%4=(n%12+1)%4 := by omega
    have h12 : (n+1)%12=(n%12+1)%12 := by omega
    have he : 2*(if active (n+1) then (1:ℤ) else 0)-1 =
        correction ((n+1)%12)-correction (n%12) := by
      simp only [active,h3,h4,h12]
      interval_cases h : n%12 <;> norm_num [correction,h]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ite,Nat.cast_zero]
    omega

theorem active_count_upper (n : ℕ) : 2*(activeCount n:ℤ) ≤ (n:ℤ)+2 := by
  have h := active_count_exact n
  have hn := Nat.mod_lt n (by decide : 0<12)
  interval_cases hr : n%12 <;> norm_num [correction,hr] at h <;> omega

theorem active_count_lower (n : ℕ) : (n:ℤ)-1 ≤ 2*(activeCount n:ℤ) := by
  have h := active_count_exact n
  have hn := Nat.mod_lt n (by decide : 0<12)
  interval_cases hr : n%12 <;> norm_num [correction,hr] at h <;> omega

theorem active_interval_bound (a b : ℕ) (hab : a≤ b) :
    2*(((Ioc a b).filter active).card:ℤ) ≤ (b:ℤ)-(a:ℤ)+3 := by
  classical
  have hdisj : Disjoint ((Icc 1 a).filter active) ((Ioc a b).filter active) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Icc.mp (mem_filter.mp hx).1).2
    have := (mem_Ioc.mp (mem_filter.mp hy).1).1
    omega
  have hu : (Icc 1 a).filter active ∪ (Ioc a b).filter active = (Icc 1 b).filter active := by
    ext x
    simp only [mem_union,mem_filter,mem_Icc,mem_Ioc]
    constructor <;> intro h
    · rcases h with h|h <;> exact ⟨⟨by omega,by omega⟩,h.2⟩
    · by_cases hh : x≤ a
      · exact Or.inl ⟨⟨h.1.1,hh⟩,h.2⟩
      · exact Or.inr ⟨⟨by omega,h.1.2⟩,h.2⟩
  have hcard : activeCount a + ((Ioc a b).filter active).card = activeCount b := by
    unfold activeCount
    rw [← card_union_of_disjoint hdisj,hu]
  have ha := active_count_lower a
  have hb := active_count_upper b
  omega

theorem F_succ (n : ℕ) : F (n+1)=F n + chi (n+1)*Real.log (n+1:ℕ) := by
  have h : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  unfold F
  rw [h,sum_insert (by simp)]
  ring

-- Alternation of the signed log accumulation, without approximation.
theorem F_sign_bound (n : ℕ) :
    (if n%3=1 then 0≤ F n ∧ F n≤ Real.log (n:ℝ)
      else -Real.log (n:ℝ)≤ F n ∧ F n≤0) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have hlog : Real.log (n:ℝ) ≤ Real.log ((n+1:ℕ):ℝ) := by
      by_cases h : n=0
      · subst n
        simp
      · apply Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero h))
        exact_mod_cast (Nat.le_succ n)
    have hnon : 0≤ Real.log ((n+1:ℕ):ℝ) := Real.log_natCast_nonneg _
    rw [F_succ]
    have hn := Nat.mod_lt n (by decide : 0<3)
    have hnext : (n+1)%3=(n%3+1)%3 := by omega
    push_cast at hlog hnon
    interval_cases hr : n%3 <;> norm_num [hnext,hr,chi,chiI] at ih ⊢ <;>
      rcases ih with ⟨h1,h2⟩ <;> constructor <;> linarith

theorem F_abs_le_log (n : ℕ) : |F n|≤ Real.log (n:ℝ) := by
  have h := F_sign_bound n
  have hl := Real.log_natCast_nonneg n
  split_ifs at h
  · rw [abs_of_nonneg h.1]
    exact h.2
  · rw [abs_of_nonpos h.2]
    linarith

end GoldbachTailAffine
end

-- GoldbachTailBridge.lean
section

open Finset Nat
open scoped BigOperators
namespace GoldbachTailBridge

noncomputable def theta6 (N r : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p%6=r), Real.log p

noncomputable def mass (m r : ℕ) : ℝ :=
  ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)), Real.log (6*a+r:ℕ)

theorem residue_prefix (m r : ℕ) (hm : 1≤ m) (hr : r=1 ∨ r=5) :
    mass m r =
      ∑ p ∈ (Icc 6 (6*m-1)).filter (fun p => p.Prime ∧ p%6=r), Real.log p := by
  classical
  have hr0 : 0< r := by omega
  have hr6 : r<6 := by omega
  unfold mass
  apply sum_bij (fun a _ => 6*a+r)
  · intro a ha
    simp only [mem_filter,mem_Ico,mem_Icc] at ha ⊢
    exact ⟨⟨by omega,by omega⟩,ha.2,by omega⟩
  · intro a _ b _ he
    omega
  · intro p hp
    simp only [mem_filter,mem_Icc] at hp
    refine ⟨p/6,?_,?_⟩
    · simp only [mem_filter,mem_Ico]
      have he : 6*(p/6)+r=p := by omega
      exact ⟨⟨by omega,by omega⟩,by rw [he]; exact hp.2.1⟩
    · omega
  · intro a _
    rfl

theorem initial_residue_mass (r : ℕ) (hr : r=1 ∨ r=5) :
    theta6 5 r = if r=5 then Real.log 5 else 0 := by
  classical
  rcases hr with rfl|rfl
  · have h : (Icc 1 5).filter (fun p => p.Prime ∧ p%6=1) = ∅ := by decide +kernel
    simp [theta6,h]
  · have h : (Icc 1 5).filter (fun p => p.Prime ∧ p%6=5) = {5} := by decide +kernel
    simp [theta6,h]

theorem theta6_mass_exact (m r : ℕ) (hm : 1≤ m) (hr : r=1 ∨ r=5) :
    theta6 (6*m-1) r = mass m r + if r=5 then Real.log 5 else 0 := by
  classical
  have hdisj :
      Disjoint ((Icc 1 5).filter (fun p => p.Prime ∧ p%6=r))
        ((Icc 6 (6*m-1)).filter (fun p => p.Prime ∧ p%6=r)) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Icc.mp (mem_filter.mp hx).1).2
    have := (mem_Icc.mp (mem_filter.mp hy).1).1
    omega
  have hu :
      (Icc 1 5).filter (fun p => p.Prime ∧ p%6=r) ∪
      (Icc 6 (6*m-1)).filter (fun p => p.Prime ∧ p%6=r) =
      (Icc 1 (6*m-1)).filter (fun p => p.Prime ∧ p%6=r) := by
    ext p
    simp only [mem_union,mem_filter,mem_Icc]
    constructor
    · rintro (h|h) <;> exact ⟨⟨by omega,by omega⟩,h.2⟩
    · intro h
      by_cases h5 : p≤5
      · exact Or.inl ⟨⟨h.1.1,h5⟩,h.2⟩
      · exact Or.inr ⟨⟨by omega,h.1.2⟩,h.2⟩
  unfold theta6
  rw [← hu,sum_union hdisj,← residue_prefix m r hm hr]
  change theta6 5 r + mass m r = _
  rw [initial_residue_mass r hr,add_comm]

-- Exact catalog goal, conditional only on the classical explicit estimate.
def OriginalTail : Prop := ∀ m : ℕ, 320< m → ∀ r : ℕ, r=1 ∨ r=5 →
    2*(m:ℝ) ≤ mass m r

def ExplicitEstimate : Prop := ∀ x : ℕ, 1000≤ x → ∀ r : ℕ, r=1 ∨ r=5 →
    |theta6 x r-(x:ℝ)/2| < (2/5:ℝ)*x/Real.log x

theorem explicit_estimate_implies_original (h : ExplicitEstimate) : OriginalTail := by
  intro m hm r hr
  let x := 6*m-1
  have hx : 1000≤ x := by dsimp [x]; omega
  have hxR : (x:ℝ)=6*(m:ℝ)-1 := by
    dsimp [x]
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  have hlogtwo : (2/3:ℝ) ≤ Real.log 2 := by
    have hh := Real.le_log_one_add_of_nonneg (show 0 ≤ (1:ℝ) by norm_num)
    norm_num at hh
    exact hh
  have hlog : 4< Real.log (x:ℝ) := by
    have he : (2:ℝ)^7 ≤ (x:ℝ) := by
      norm_num
      exact_mod_cast (show 128≤ x by omega)
    have hle := Real.log_le_log (by positivity : 0<(2:ℝ)^7) he
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith
  have hxpos : 0<(x:ℝ) := by exact_mod_cast (show 0< x by omega)
  have herr : (2/5:ℝ)*(x:ℝ)/Real.log (x:ℝ) < (x:ℝ)/10 := by
    apply (div_lt_iff₀ (by linarith : 0< Real.log (x:ℝ))).mpr
    nlinarith only [mul_pos hxpos (sub_pos.mpr hlog)]
  have hbound := (abs_lt.mp (h x hx r hr)).1
  have hθ : (2/5:ℝ)*x < theta6 x r := by linarith
  have hlog5 : Real.log 5 < 2 := by
    have h₀ := Real.log_lt_sub_one_of_pos (show 0 < (5/4:ℝ) by norm_num) (by norm_num : (5/4:ℝ)≠1)
    have h₁ : Real.log (5/4:ℝ)=Real.log 5-2*Real.log 2 := by
      rw [Real.log_div (by norm_num : (5:ℝ)≠0) (by norm_num : (4:ℝ)≠0)]
      have he : (4:ℝ)=2^2 := by norm_num
      rw [he,Real.log_pow]
      norm_num
    have h₂ : Real.log 2 < (5/6:ℝ) := by
      have ha := Real.log_lt_sub_one_of_pos (show 0 < (3/2:ℝ) by norm_num) (by norm_num : (3/2:ℝ)≠1)
      have hb := Real.log_lt_sub_one_of_pos (show 0 < (4/3:ℝ) by norm_num) (by norm_num : (4/3:ℝ)≠1)
      have he : Real.log 2 = Real.log (3/2:ℝ)+Real.log (4/3:ℝ) := by
        rw [← Real.log_mul (by norm_num : (3/2:ℝ)≠0) (by norm_num : (4/3:ℝ)≠0)]
        norm_num
      linarith
    rw [h₁] at h₀
    linarith
  have hmR : (320:ℝ)< m := by exact_mod_cast hm
  have heq := theta6_mass_exact m r (by omega) hr
  change theta6 x r = _ at heq
  split_ifs at heq <;> linarith

end GoldbachTailBridge
end

-- GoldbachTailQuotient.lean
section

open Finset Nat
open scoped BigOperators
open GoldbachTailAffine
namespace GoldbachTailQuotient

-- Exact affine hyperbola slices: the quotient is constant throughout this
-- half-open interval; every divisor is recovered without overlap.
theorem quotient_interval (N d k : ℕ) (hd : 0< d) (hk : 0< k) :
    N/d=k ↔ N/(k+1)< d ∧ d≤ N/k := by
  constructor
  · intro h
    have ha : N/d< k+1 := by omega
    have hb : k≤ N/d := by omega
    have h1 := (Nat.div_lt_iff_lt_mul hd).mp ha
    have h2 := (Nat.le_div_iff_mul_le hd).mp hb
    exact ⟨(Nat.div_lt_iff_lt_mul (by omega : 0< k+1)).mpr (by simpa [mul_comm] using h1),
      (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using h2)⟩
  · rintro ⟨ha,hb⟩
    have h1 := (Nat.div_lt_iff_lt_mul (by omega : 0< k+1)).mp ha
    have h2 := (Nat.le_div_iff_mul_le hk).mp hb
    have hc := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using h1 : N<(k+1)*d)
    have he := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using h2 : k*d≤ N)
    omega

def bucket (N k : ℕ) : Finset ℕ := (Ioc (N/(k+1)) (N/k)).filter active

theorem bucket_eq_filter (N k : ℕ) (hk : 0< k) :
    bucket N k = ((Icc 1 N).filter active).filter (fun d => N/d=k) := by
  classical
  ext d
  simp only [bucket,mem_filter,mem_Ioc,mem_Icc]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,ha⟩
    have hd : 0< d := lt_of_le_of_lt (Nat.zero_le _) hlo
    exact ⟨⟨⟨hd,hhi.trans (Nat.div_le_self _ _)⟩,ha⟩,
      (quotient_interval N d k hd hk).mpr ⟨hlo,hhi⟩⟩
  · rintro ⟨⟨⟨hd,hN⟩,ha⟩,he⟩
    exact ⟨(quotient_interval N d k hd hk).mp he,ha⟩

theorem bucket_card (N k : ℕ) (hk : 0< k) :
    2*((bucket N k).card:ℤ) ≤ ((N/k:ℕ):ℤ)-((N/(k+1):ℕ):ℤ)+3 := by
  have hd : N/(k+1)≤ N/k := Nat.div_le_div_left (by omega) hk
  exact active_interval_bound _ _ hd

-- Floor rounding costs at most one in the interval width.
theorem bucket_real_bound (N k : ℕ) (hk : 0< k) :
    ((bucket N k).card:ℝ) ≤ (N:ℝ)/(2*(k:ℝ)*((k:ℝ)+1))+2 := by
  have hc : (2:ℝ)*((bucket N k).card:ℝ) ≤
      ((N/k:ℕ):ℝ)-((N/(k+1):ℕ):ℝ)+3 := by
    exact_mod_cast bucket_card N k hk
  have hkR : (0:ℝ)< k := by exact_mod_cast hk
  have hkpR : 0<(k:ℝ)+1 := by linarith
  have h1 : ((N/k:ℕ):ℝ) ≤ (N:ℝ)/k := by
    apply (le_div_iff₀ hkR).mpr
    exact_mod_cast (Nat.div_mul_le_self N k)
  have h2 : (N:ℝ)/((k:ℝ)+1) < ((N/(k+1):ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hkpR).mpr
    have hh := Nat.lt_mul_div_succ N (by omega : 0< k+1)
    exact_mod_cast (show N<(N/(k+1)+1)*(k+1) by simpa [mul_comm] using hh)
  have hdiff : (N:ℝ)/k-(N:ℝ)/((k:ℝ)+1) =
      (N:ℝ)/((k:ℝ)*((k:ℝ)+1)) := by
    field_simp
    ring
  have he : (N:ℝ)/(2*(k:ℝ)*((k:ℝ)+1)) = ((N:ℝ)/((k:ℝ)*((k:ℝ)+1)))/2 := by
    field_simp
  rw [he]
  linarith

theorem quotient_group (N K : ℕ) :
    (∑ d ∈ (Icc 1 N).filter active, if N/d≤ K then |F (N/d)| else 0) =
      ∑ k ∈ Icc 1 K, ((bucket N k).card:ℝ)*|F k| := by
  classical
  let A := (Icc 1 N).filter active
  have hpos (d : ℕ) (hd : d∈A) : 1≤ N/d := by
    have hm := mem_Icc.mp (mem_filter.mp hd).1
    exact (Nat.le_div_iff_mul_le hm.1).mpr (by simpa using hm.2)
  calc
    _ = ∑ d ∈ A, ∑ k ∈ Icc 1 K, if N/d=k then |F k| else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [sum_ite_eq]
      simp [mem_Icc,hpos d hd]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter,← bucket_eq_filter N k (mem_Icc.mp hk).1]
      simp [nsmul_eq_mul]

theorem quotient_tail (N K : ℕ) :
    (∑ d ∈ (Icc 1 N).filter active, if ¬N/d≤ K then |F (N/d)| else 0) ≤
      ∑ d ∈ Icc 1 (N/(K+1)), Real.log ((N:ℝ)/d) := by
  classical
  rw [← sum_filter]
  let A := ((Icc 1 N).filter active).filter (fun d => ¬N/d≤ K)
  have hsub : A ⊆ Icc 1 (N/(K+1)) := by
    intro d hd
    have hd0 : 0< d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    have hnd : K+1≤ N/d := by
      have := (mem_filter.mp hd).2
      omega
    have hmul := (Nat.le_div_iff_mul_le hd0).mp hnd
    exact mem_Icc.mpr ⟨hd0,(Nat.le_div_iff_mul_le (by omega : 0< K+1)).mpr (by simpa [mul_comm] using hmul)⟩
  calc
    _ ≤ ∑ d ∈ A, Real.log ((N:ℝ)/d) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0< d := (mem_Icc.mp (hsub hd)).1
      have hp : 0< N/d := by
        have := (mem_filter.mp hd).2
        omega
      have hpr : 0<((N/d:ℕ):ℝ) := by exact_mod_cast hp
      have hdR : 0<(d:ℝ) := by exact_mod_cast hd0
      have hdiv : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
      exact (F_abs_le_log _).trans (Real.log_le_log hpr hdiv)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      have hm := mem_Icc.mp hd
      have hN : d≤ N := hm.2.trans (Nat.div_le_self _ _)
      exact Real.log_nonneg ((le_div_iff₀ (by exact_mod_cast hm.1 : (0:ℝ)< d)).mpr (by simpa using (show (d:ℝ)≤ N by exact_mod_cast hN)))

theorem logMass_succ (n : ℕ) : logMass (n+1)=logMass n+Real.log (n+1:ℕ) := by
  have h : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  unfold logMass
  rw [h,sum_insert (by simp)]
  ring

-- No analytic integration or external theorem: the elementary log inequality
-- bounds the discrete factorial from below by the area term.
theorem logMass_lower (m : ℕ) : (m:ℝ)*Real.log m-(m:ℝ) ≤ logMass m := by
  induction m with
  | zero => simp [logMass]
  | succ m ih =>
    rw [logMass_succ]
    by_cases hm : m=0
    · subst m; simp [logMass]
    · have hmR : (0:ℝ)< m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hmp : (0:ℝ)<(m:ℝ)+1 := by linarith
      have h := Real.log_le_sub_one_of_pos (div_pos hmp hmR)
      rw [Real.log_div hmp.ne' hmR.ne'] at h
      have h' := mul_le_mul_of_nonneg_right h hmR.le
      have he : (((m:ℝ)+1)/(m:ℝ)-1)*(m:ℝ)=1 := by field_simp; ring
      rw [he] at h'
      push_cast
      nlinarith only [ih,h']

theorem log_ratio_sum (N M : ℕ) (hM : 0< M) (hMN : M≤ N) :
    (∑ d ∈ Icc 1 M, Real.log ((N:ℝ)/d)) ≤
      (M:ℝ)*(Real.log ((N:ℝ)/M)+1) := by
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  have h (d : ℕ) (hd : d∈Icc 1 M) :
      Real.log ((N:ℝ)/d)=Real.log N-Real.log d :=
    Real.log_div hNR.ne' (by exact_mod_cast (show d≠0 by have := (mem_Icc.mp hd).1; omega))
  calc
    _ = (∑ d ∈ Icc 1 M, (Real.log (N:ℝ)-Real.log d)) := sum_congr rfl h
    _ = (M:ℝ)*Real.log N-logMass M := by simp [sum_sub_distrib,logMass,nsmul_eq_mul]
    _ ≤ _ := by
      rw [Real.log_div hNR.ne' hMR.ne']
      linarith only [logMass_lower M]

theorem tail_log_bound (N K : ℕ) :
    (∑ d ∈ Icc 1 (N/(K+1)), Real.log ((N:ℝ)/d)) ≤
      (N:ℝ)/((K:ℝ)+1)*(1+Real.log ((K:ℝ)+1)) := by
  let M := N/(K+1)
  let X : ℝ := (N:ℝ)/((K:ℝ)+1)
  have hk : 0<(K:ℝ)+1 := by positivity
  have hkl : 0≤ Real.log ((K:ℝ)+1) := Real.log_nonneg (by linarith [show (0:ℝ)≤ K by positivity])
  have hX : 0≤ X := by positivity
  by_cases hm : M=0
  · change (∑ d ∈ Icc 1 M, _) ≤ _
    rw [hm]
    simp; positivity
  · have hm0 : 0< M := Nat.pos_of_ne_zero hm
    have hmR : 0<(M:ℝ) := by exact_mod_cast hm0
    have hMN : M≤ N := Nat.div_le_self _ _
    have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
    have hMX : (M:ℝ)≤ X := by
      apply (le_div_iff₀ hk).mpr
      exact_mod_cast Nat.div_mul_le_self N (K+1)
    have hXpos : 0< X := hmR.trans_le hMX
    have hlog := Real.log_le_sub_one_of_pos (div_pos hXpos hmR)
    have hlog' := mul_le_mul_of_nonneg_left hlog hmR.le
    have hE : (M:ℝ)*(X/(M:ℝ)-1)=X-M := by field_simp
    rw [hE] at hlog'
    have hfactor : (N:ℝ)/(M:ℝ) = ((K:ℝ)+1)*(X/(M:ℝ)) := by
      dsimp [X]
      field_simp
    have hh := mul_le_mul_of_nonneg_right hMX hkl
    change (∑ d ∈ Icc 1 M, _) ≤ X*_
    calc
      _ ≤ (M:ℝ)*(Real.log ((N:ℝ)/M)+1) := log_ratio_sum N M hm0 hMN
      _ = (M:ℝ)*Real.log ((K:ℝ)+1)+(M:ℝ)*Real.log (X/(M:ℝ))+(M:ℝ) := by
        rw [hfactor,Real.log_mul hk.ne' (div_pos hXpos hmR).ne']
        ring
      _ ≤ _ := by linarith only [hh,hlog']

-- This bound holds for every N and every chosen cutoff K. Only the fixed
-- coefficient S_K remains to be checked; the discarded infinite prefix is
-- bounded without enumerating more integers.
noncomputable def coefficientSum (K : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 K, |F k|/((k:ℝ)*((k:ℝ)+1))

theorem signed_quantitative (N K : ℕ) :
    |signedPsi N| ≤
      (N:ℝ)/2*coefficientSum K + 2*(∑ k ∈ Icc 1 K, |F k|) +
        (N:ℝ)/((K:ℝ)+1)*(1+Real.log ((K:ℝ)+1)) := by
  classical
  have h := signed_majorant N
  let A := (Icc 1 N).filter active
  have hs : (∑ d ∈ A, |F (N/d)|) =
      (∑ d ∈ A, if N/d≤ K then |F (N/d)| else 0) +
      ∑ d ∈ A, if ¬N/d≤ K then |F (N/d)| else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [hs,quotient_group] at h
  have hhead : (∑ k ∈ Icc 1 K, ((bucket N k).card:ℝ)*|F k|) ≤
      (N:ℝ)/2*coefficientSum K + 2*(∑ k ∈ Icc 1 K, |F k|) := by
    unfold coefficientSum
    simp_rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have hk0 := (mem_Icc.mp hk).1
    have hb := mul_le_mul_of_nonneg_right (bucket_real_bound N k hk0) (abs_nonneg (F k))
    have he : (((N:ℝ)/(2*(k:ℝ)*((k:ℝ)+1)))+2)*|F k| =
        (N:ℝ)/2*(|F k|/((k:ℝ)*((k:ℝ)+1)))+2*|F k| := by
      have hkR : (0:ℝ)< k := by exact_mod_cast hk0
      field_simp
    rwa [he] at hb
  have ht := (quotient_tail N K).trans (tail_log_bound N K)
  linarith only [h,hhead,ht]

end GoldbachTailQuotient
end

-- GoldbachTailCertificate.lean
section

open Finset Nat
open scoped BigOperators
open GoldbachTailAffine GoldbachTailQuotient
namespace GoldbachTailCertificate

-- Use the existing kernel-proved Taylor inequalities for log. The rational
-- arithmetic itself is executable, never an external floating-point oracle.
def low (z : ℚ) : ℚ := 2 * ∑ i ∈ range 10, z^(2*i+1)/(2*i+1:ℕ)
def high (z : ℚ) : ℚ := low z + 2*z^21/(1-z^2)

theorem low_high_log (z : ℚ) (hz : 0≤ z) (h1 : z<1) :
    (low z:ℝ) ≤ Real.log ((1+(z:ℝ))/(1-(z:ℝ))) ∧
    Real.log ((1+(z:ℝ))/(1-(z:ℝ))) ≤ (high z:ℝ) := by
  have hzR : 0≤(z:ℝ) := by exact_mod_cast hz
  have h1R : (z:ℝ)<1 := by exact_mod_cast h1
  have hl := Real.sum_range_le_log_div hzR h1R 10
  have hu := Real.log_div_le_sum_range_add hzR h1R 10
  unfold high low
  push_cast
  norm_num at hu
  constructor
  · linarith
  · have hh := mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤2 by norm_num)
    convert hh using 1 <;> first | rfl | ring

def zRat (n : ℕ) : ℚ := ((n:ℚ)-2^n.log2)/((n:ℚ)+2^n.log2)
def logLower (n : ℕ) : ℚ := (n.log2:ℚ)*low (1/3) + low (zRat n)
def logUpper (n : ℕ) : ℚ := (n.log2:ℚ)*high (1/3) + high (zRat n)

theorem log_interval (n : ℕ) (hn : 0< n) :
    (logLower n:ℝ) ≤ Real.log n ∧ Real.log n ≤ (logUpper n:ℝ) := by
  have hpow : 2^n.log2≤ n := Nat.log2_self_le hn.ne'
  have hpowR : (2:ℝ)^n.log2≤ n := by exact_mod_cast hpow
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hpR : 0<(2:ℝ)^n.log2 := by positivity
  have hz0 : 0≤ zRat n := by
    unfold zRat
    have hp : (2:ℚ)^n.log2≤ n := by exact_mod_cast hpow
    positivity
  have hz1 : zRat n<1 := by
    unfold zRat
    apply (div_lt_one (by positivity)).mpr
    linarith [show 0<(2:ℚ)^n.log2 by positivity]
  obtain ⟨hl,hu⟩ := low_high_log (zRat n) hz0 hz1
  obtain ⟨hl2,hu2⟩ := low_high_log (1/3) (by norm_num) (by norm_num)
  norm_num at hl2 hu2
  have he : (1+(zRat n:ℝ))/(1-(zRat n:ℝ))=(n:ℝ)/(2:ℝ)^n.log2 := by
    unfold zRat
    push_cast
    have hden : (n:ℝ)+(2:ℝ)^n.log2≠0 := by positivity
    have hsub : 1-((n:ℝ)-2^n.log2)/((n:ℝ)+2^n.log2)≠0 := by
      intro hh
      have h := sub_eq_zero.mp hh
      have h' := (eq_div_iff hden).mp h
      linarith
    field_simp
    ring
  rw [he,Real.log_div hnR.ne' hpR.ne',Real.log_pow] at hl hu
  unfold logLower logUpper
  push_cast
  have hL := mul_le_mul_of_nonneg_left hl2 (show 0≤(n.log2:ℝ) by positivity)
  have hU := mul_le_mul_of_nonneg_left hu2 (show 0≤(n.log2:ℝ) by positivity)
  constructor <;> linarith

def scale : ℕ := 1000000000
def lo (n : ℕ) : ℤ := ⌊(scale:ℚ)*logLower n⌋
def hi (n : ℕ) : ℤ := ⌈(scale:ℚ)*logUpper n⌉

theorem scaled_log_interval (n : ℕ) (hn : 0< n) :
    (lo n:ℝ) ≤ (scale:ℝ)*Real.log n ∧ (scale:ℝ)*Real.log n ≤ (hi n:ℝ) := by
  obtain ⟨hl,hu⟩ := log_interval n hn
  have hlo : (lo n:ℚ)≤(scale:ℚ)*logLower n := Int.floor_le _
  have hhi : (scale:ℚ)*logUpper n≤(hi n:ℚ) := Int.le_ceil _
  constructor
  · have h : (lo n:ℝ)≤(scale:ℝ)*(logLower n:ℝ) := by exact_mod_cast hlo
    exact h.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  · have h : (scale:ℝ)*(logUpper n:ℝ)≤(hi n:ℝ) := by exact_mod_cast hhi
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans h

def addBounds (n : ℕ) (l u : ℤ) : ℤ×ℤ :=
  if n%3=1 then (l+lo n,u+hi n)
  else if n%3=2 then (l-hi n,u-lo n) else (l,u)

def absBound (l u : ℤ) : ℕ := (max (-l) u).toNat

def step (n : ℕ) (s : ℤ×ℤ×ℕ) : ℤ×ℤ×ℕ :=
  let p := addBounds n s.1 s.2.1
  (p.1,p.2,s.2.2+absBound p.1 p.2/(n*(n+1))+1)

def state : ℕ→ℤ×ℤ×ℕ
  | 0 => (0,0,0)
  | n+1 => step (n+1) (state n)

theorem state_bounds (n : ℕ) :
    ((state n).1:ℝ) ≤ (scale:ℝ)*F n ∧
      (scale:ℝ)*F n ≤ ((state n).2.1:ℝ) := by
  induction n with
  | zero => simp [state,F,scale]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := scaled_log_interval (n+1) (by omega)
    simp only [state,step]
    rw [F_succ]
    have hn := Nat.mod_lt (n+1) (by decide : 0<3)
    push_cast at hl hu
    interval_cases hr : (n+1)%3 <;> norm_num [addBounds,chi,chiI,hr] <;>
      rcases ih with ⟨h1,h2⟩ <;> constructor <;> nlinarith only [hl,hu,h1,h2]

theorem state_abs (n : ℕ) :
    (scale:ℝ)*|F n| ≤ (absBound (state n).1 (state n).2.1:ℝ) := by
  obtain ⟨hl,hu⟩ := state_bounds n
  have hs : 0≤(scale:ℝ) := by positivity
  rw [← abs_of_nonneg hs,← abs_mul]
  unfold absBound
  apply abs_le.mpr
  have h1 : -((state n).1:ℝ) ≤ (((max (-(state n).1) (state n).2.1).toNat):ℝ) := by
    exact_mod_cast (le_trans (le_max_left _ _) (Int.self_le_toNat _))
  have h2 : ((state n).2.1:ℝ) ≤ (((max (-(state n).1) (state n).2.1).toNat):ℝ) := by
    exact_mod_cast (le_trans (le_max_right _ _) (Int.self_le_toNat _))
  exact ⟨by linarith,hu.trans h2⟩

theorem coefficient_bound (n : ℕ) :
    (scale:ℝ)*coefficientSum n ≤ ((state n).2.2:ℝ) := by
  induction n with
  | zero => simp [state,coefficientSum]
  | succ n ih =>
    have hI : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
      ext x; simp only [mem_Icc,mem_insert]; omega
    have hterm :
        (scale:ℝ)*(|F (n+1)|/((n+1:ℕ)*((n+1:ℕ)+1):ℝ)) ≤
         ((absBound (state (n+1)).1 (state (n+1)).2.1/((n+1)*(n+1+1))+1:ℕ):ℝ) := by
      have hd : 0< (n+1)*(n+1+1) := by positivity
      have hdiv := Nat.lt_mul_div_succ (absBound (state (n+1)).1 (state (n+1)).2.1) hd
      have hdivR : (absBound (state (n+1)).1 (state (n+1)).2.1:ℝ) <
          (((n+1)*(n+1+1):ℕ):ℝ) *
            ((absBound (state (n+1)).1 (state (n+1)).2.1/((n+1)*(n+1+1))+1:ℕ):ℝ) := by
        exact_mod_cast hdiv
      push_cast at hdivR ⊢
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      exact (state_abs (n+1)).trans (by linarith [hdivR])
    unfold coefficientSum at *
    rw [hI,sum_insert (by simp),mul_add]
    have hs : (state (n+1)).2.2 = (state n).2.2+
        (absBound (state (n+1)).1 (state (n+1)).2.1/((n+1)*(n+1+1))+1) := by
      simp only [state,step]
      omega
    rw [hs]
    push_cast at *
    linarith only [ih,hterm]

-- Bounded rational computation, verified by Lean's kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem coefficient_certificate : (state 1000).2.2 ≤ 460000000 := by
  decide +kernel

theorem coefficient_1000 : coefficientSum 1000 ≤ (46/100:ℝ) := by
  have h := coefficient_bound 1000
  have hh : ((state 1000).2.2:ℝ)≤460000000 := by exact_mod_cast coefficient_certificate
  unfold scale at h
  norm_num at h
  linarith

theorem log1001_lt_seven : Real.log 1001 < 7 := by
  have h := (low_high_log (1/3) (by norm_num) (by norm_num)).2
  norm_num [high,low,Finset.sum_range_succ] at h
  have htwo : Real.log 2 < 7/10 := by linarith
  have hle := Real.log_le_log (by norm_num : (0:ℝ)<1001) (by norm_num : (1001:ℝ)≤2^10)
  rw [Real.log_pow] at hle
  norm_num at hle
  linarith

theorem finite_F_sum_1000 :
    (∑ k ∈ Icc 1 1000, |F k|) ≤ 7000 := by
  calc
    _ ≤ ∑ k ∈ Icc 1 1000, (7:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hm := mem_Icc.mp hk
      have hkR : 0<(k:ℝ) := by exact_mod_cast hm.1
      have hkU : (k:ℝ)≤1001 := by exact_mod_cast (show k≤1001 by omega)
      exact (F_abs_le_log k).trans ((Real.log_le_log hkR hkU).trans log1001_lt_seven.le)
    _ = _ := by norm_num

-- The first actual quantitative estimate: no assumptions about primes in
-- progressions and no unverified analytic result.
theorem signed_bound_large (N : ℕ) (hN : 10000000≤ N) :
    |signedPsi N| ≤ (24/100:ℝ)*N := by
  have h := signed_quantitative N 1000
  have hN0 : 0≤(N:ℝ) := by positivity
  have hNR : (10000000:ℝ)≤ N := by exact_mod_cast hN
  have hcoeff := mul_le_mul_of_nonneg_left coefficient_1000 (show 0≤(N:ℝ)/2 by positivity)
  have htail := mul_le_mul_of_nonneg_left (show 1+Real.log 1001≤(8:ℝ) by linarith [log1001_lt_seven])
      (show 0≤(N:ℝ)/1001 by positivity)
  norm_num at h hcoeff htail
  linarith only [h,hcoeff,htail,finite_F_sum_1000,hNR]

end GoldbachTailCertificate
end

-- GoldbachTailUnsigned.lean
section

open Finset Nat
open scoped BigOperators ArithmeticFunction
open GoldbachTailAffine GoldbachTailQuotient GoldbachTailCertificate
namespace GoldbachTailUnsigned

noncomputable def area (x : ℝ) : ℝ := x*Real.log x-x

theorem logMass_upper (n : ℕ) (hn : 0< n) :
    logMass n ≤ area n+1+Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      norm_num [area,logMass]
    · have hn0 : 0< n := Nat.pos_of_ne_zero h0
      have hnR : (0:ℝ)< n := by exact_mod_cast hn0
      have hp : 0<(n:ℝ)+1 := by linarith
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hnR)
      rw [Real.log_div hp.ne' hnR.ne'] at h
      have he : 1-(((n:ℝ)+1)/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by field_simp; ring
      rw [he] at h
      have hh := mul_le_mul_of_nonneg_right h hp.le
      rw [one_div_mul_cancel hp.ne'] at hh
      have hi := ih hn0
      rw [logMass_succ]
      unfold area at hi ⊢
      push_cast
      nlinarith only [hi,hh]

theorem area_mono (a b : ℝ) (ha : 1≤ a) (hab : a≤ b) :
    area a≤ area b := by
  have ha0 : 0< a := by linarith
  have hb0 : 0< b := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h
  have he : (1-(b/a)⁻¹)*b = b-a := by field_simp
  have hh := mul_le_mul_of_nonneg_right h hb0.le
  rw [he] at hh
  have hl := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  unfold area
  nlinarith only [hh,hl]

theorem area_floor_error (a b : ℝ) (ha : 1≤ a) (hab : a≤ b) (hba : b< a+1) :
    area b-Real.log b≤ area a := by
  have ha0 : 0< a := by linarith
  have hb0 : 0< b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h ha0.le
  have he : (b/a-1)*a=b-a := by field_simp
  rw [he] at hh
  have hl := mul_nonneg (show 0≤1-(b-a) by linarith) (Real.log_nonneg (ha.trans hab))
  unfold area
  nlinarith only [hh,hl]

theorem logMass_scaled_lower (N k : ℕ) (hk : 0< k) (hkN : k≤ N) :
    area ((N:ℝ)/k)-Real.log ((N:ℝ)/k) ≤ logMass (N/k) := by
  have hkR : (0:ℝ)< k := by exact_mod_cast hk
  have hfloor : ((N/k:ℕ):ℝ)≤(N:ℝ)/k :=
    (le_div_iff₀ hkR).mpr (by exact_mod_cast Nat.div_mul_le_self N k)
  have hlt : (N:ℝ)/k<((N/k:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hkR).mpr
    have h := Nat.lt_mul_div_succ N hk
    exact_mod_cast (show N<(N/k+1)*k by simpa [mul_comm] using h)
  have ha : (1:ℝ)≤(N/k:ℕ) := by
    exact_mod_cast ((Nat.le_div_iff_mul_le hk).mpr (by simpa using hkN) : 1≤ N/k)
  exact (area_floor_error _ _ ha hfloor hlt).trans (logMass_lower _)

theorem logMass_scaled_upper (N k : ℕ) (hk : 0< k) (hkN : k≤ N) :
    logMass (N/k) ≤ area ((N:ℝ)/k)+1+Real.log ((N:ℝ)/k) := by
  have hkR : (0:ℝ)< k := by exact_mod_cast hk
  have hfloor : ((N/k:ℕ):ℝ)≤(N:ℝ)/k :=
    (le_div_iff₀ hkR).mpr (by exact_mod_cast Nat.div_mul_le_self N k)
  have haN : 1≤ N/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkN)
  have ha : (1:ℝ)≤(N/k:ℕ) := by exact_mod_cast haN
  have ha0 : 0<((N/k:ℕ):ℝ) := by linarith
  have h1 := logMass_upper (N/k) haN
  have h2 := area_mono _ _ ha hfloor
  have h3 := Real.log_le_log ha0 hfloor
  linarith

theorem area_combo (x : ℝ) (hx : 0< x) :
    area x-area (x/2)-area (x/3)-area (x/5)+area (x/30) =
      x*((14/30:ℝ)*Real.log 2+(9/30:ℝ)*Real.log 3+(5/30:ℝ)*Real.log 5) := by
  unfold area
  rw [Real.log_div hx.ne' (by norm_num : (2:ℝ)≠0),
      Real.log_div hx.ne' (by norm_num : (3:ℝ)≠0),
      Real.log_div hx.ne' (by norm_num : (5:ℝ)≠0),
      Real.log_div hx.ne' (by norm_num : (30:ℝ)≠0)]
  have h30 : Real.log (30:ℝ)=Real.log 2+Real.log 3+Real.log 5 := by
    rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0),
      ← Real.log_mul (by norm_num : (2*3:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]
    norm_num
  rw [h30]
  ring

theorem log2_upper : Real.log 2 < (7/10:ℝ) := by
  have h := (low_high_log (1/3) (by norm_num) (by norm_num)).2
  norm_num [high,low,Finset.sum_range_succ] at h
  linarith

theorem log2_lower : (693/1000:ℝ)≤ Real.log 2 := by
  have h := (low_high_log (1/3) (by norm_num) (by norm_num)).1
  norm_num [low,Finset.sum_range_succ] at h
  linarith

theorem leading_coefficient :
    (9205/10000:ℝ)≤(14/30:ℝ)*Real.log 2+(9/30:ℝ)*Real.log 3+(5/30:ℝ)*Real.log 5 := by
  have h3 := (low_high_log (1/2) (by norm_num) (by norm_num)).1
  norm_num [low,Finset.sum_range_succ] at h3
  have h5 := (log_interval 5 (by decide)).1
  have hex : (1609/1000:ℚ)≤ logLower 5 := by decide +kernel
  have hexR : ((1609/1000:ℚ):ℝ)≤(logLower 5:ℝ) := by exact_mod_cast hex
  norm_num at hexR h5
  linarith [log2_lower]

theorem log_sqrt_bound (N : ℕ) (hN : 10000000≤ N) :
    Real.log (N:ℝ) / Real.sqrt (N:ℝ) ≤ (6/1000:ℝ) := by
  have hN0 : (10000000:ℝ)≤ N := by exact_mod_cast hN
  have hle : Real.exp 2≤(10000000:ℝ) := by
    have hlog := Real.log_le_log (show 0<(2:ℝ)^3 by positivity)
      (show (2:ℝ)^3≤10000000 by norm_num)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have h2 : (2/3:ℝ)≤ Real.log 2 := by
      have hh := Real.le_log_one_add_of_nonneg (show 0≤(1:ℝ) by norm_num)
      norm_num at hh
      exact hh
    have hh : 2≤ Real.log 10000000 := by linarith
    rw [← Real.exp_log (by norm_num : (0:ℝ)<10000000)]
    exact Real.exp_le_exp.mpr hh
  have hmono := Real.log_div_sqrt_antitoneOn (show (10000000:ℝ)∈Set.Ici (Real.exp 2) from hle)
      (show (N:ℝ)∈Set.Ici (Real.exp 2) from hle.trans hN0) hN0
  apply hmono.trans
  have hs : (3000:ℝ)≤ Real.sqrt 10000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hlog := Real.log_le_log (show 0<(10000000:ℝ) by norm_num)
      (show (10000000:ℝ)≤2^24 by norm_num)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  apply (div_le_iff₀ (by positivity : 0< Real.sqrt 10000000)).mpr
  linarith [log2_upper]

theorem sqrt_log_bound (N : ℕ) (hN : 10000000≤ N) :
    Real.sqrt (N:ℝ)*Real.log (N:ℝ) ≤ (6/1000:ℝ)*N := by
  have hs : 0< Real.sqrt (N:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0< N by omega))
  have h := (div_le_iff₀ hs).mp (log_sqrt_bound N hN)
  have hh := mul_le_mul_of_nonneg_right h hs.le
  rw [mul_assoc,← pow_two,Real.sq_sqrt (by positivity : 0≤(N:ℝ))] at hh
  simpa [mul_comm] using hh

theorem log_small_relative (N : ℕ) (hN : 10000000≤ N) :
    Real.log (N:ℝ) ≤ (2/1000000:ℝ)*N := by
  have hN0 : (10000000:ℝ)≤ N := by exact_mod_cast hN
  have hs : (3000:ℝ)≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have hb := sqrt_log_bound N hN
  have hlog := Real.log_natCast_nonneg N
  have hh := mul_le_mul_of_nonneg_right hs hlog
  linarith only [hb,hh]

theorem psi_unsigned_large (N : ℕ) (hN : 10000000≤ N) :
    (92/100:ℝ)*N ≤ Chebyshev.psi N := by
  have hx : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have h1 := logMass_scaled_lower N 1 (by decide) (by omega)
  norm_num at h1
  have h2 := logMass_scaled_upper N 2 (by decide) (by omega)
  have h3 := logMass_scaled_upper N 3 (by decide) (by omega)
  have h5 := logMass_scaled_upper N 5 (by decide) (by omega)
  have h30 := logMass_scaled_lower N 30 (by decide) (by omega)
  have hfloor := chebyshev_floor_lower N
  have he : Chebyshev.psi (N:ℝ)=∑ d∈Icc 1 N, ArithmeticFunction.vonMangoldt d := by
    simp [Chebyshev.psi,← Icc_add_one_left_eq_Ioc]
  rw [← he] at hfloor
  have hl (k : ℝ) (hk : 1≤ k) : Real.log ((N:ℝ)/k)≤ Real.log N := by
    apply Real.log_le_log (div_pos hx (by linarith))
    exact div_le_self hx.le hk
  have hcombo := area_combo (N:ℝ) hx
  have hc := mul_le_mul_of_nonneg_left leading_coefficient hx.le
  have hsmall := log_small_relative N hN
  have hNR : (10000000:ℝ)≤ N := by exact_mod_cast hN
  linarith only [h1,h2,h3,h5,h30,hfloor,hl 2 (by norm_num),hl 3 (by norm_num),
    hl 5 (by norm_num),hl 30 (by norm_num),hcombo,hc,hsmall,hNR]

-- Each prime power surplus belongs to a unique prime p≤ sqrt(N). Its total
-- weight for that prime is at most log N, avoiding a factor of two.
theorem prime_power_error (N : ℕ) (hN : 0< N) :
    Chebyshev.psi N-Chebyshev.theta N≤ Real.sqrt N*Real.log N := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime,Chebyshev.theta_eq_sum_primesLE_log,← sum_sub_distrib]
  have hln := Real.log_natCast_nonneg N
  have hpoint (p : ℕ) (hp : p∈primesLE N) :
      (p.log N:ℝ)*Real.log p-Real.log p ≤ if p≤ Nat.sqrt N then Real.log N else 0 := by
    have hp0 := Nat.one_lt_of_mem_primesLE hp
    have hpN := Nat.le_of_mem_primesLE hp
    have hpl : 0≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
    split_ifs with hs
    · have hpow := Nat.pow_log_le_self p hN.ne'
      have hpR : (p:ℝ)^(p.log N)≤(N:ℝ) := by exact_mod_cast hpow
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(p.log N)) hpR
      rw [Real.log_pow] at hlog
      linarith
    · have hlog1 : p.log N=1 := (Nat.log_eq_one_iff).mpr
        ⟨by have hh := (Nat.sqrt_lt.mp (by omega : Nat.sqrt N< p)); simpa using hh,hp0,hpN⟩
      simp [hlog1]
  calc
    _ ≤ ∑ p∈primesLE N, if p≤ Nat.sqrt N then Real.log N else (0:ℝ) := sum_le_sum hpoint
    _ = ∑ p ∈ (primesLE N).filter (fun p=> p≤ Nat.sqrt N), Real.log N := by rw [sum_filter]
    _ ≤ ∑ p ∈ Icc 1 (Nat.sqrt N), Real.log N := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have hp' := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.one_lt_of_mem_primesLE hp'.1).le,hp'.2⟩
      · intro p _ _; exact hln
    _ = (Nat.sqrt N:ℝ)*Real.log N := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.nat_sqrt_le_real_sqrt hln

theorem prime_power_large (N : ℕ) (hN : 10000000≤ N) :
    Chebyshev.psi N-Chebyshev.theta N≤(6/1000:ℝ)*N :=
  (prime_power_error N (by omega)).trans (sqrt_log_bound N hN)

end GoldbachTailUnsigned
end

-- GoldbachTailClose.lean
section

open Finset Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction
open GoldbachTailAffine GoldbachTailBridge GoldbachTailCertificate GoldbachTailUnsigned
namespace GoldbachTailClose

noncomputable def signedTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime, chi p*Real.log p

theorem theta_prefix (N : ℕ) :
    Chebyshev.theta (N:ℝ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_eq_filter_Icc_one]

theorem signed_error_exact (N : ℕ) :
    signedPsi N-signedTheta N =
      ∑ j ∈ (Icc 1 N).filter (fun j => ¬j.Prime), chi j*vonMangoldt j := by
  classical
  unfold signedPsi signedTheta
  simp_rw [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hp : j.Prime
  · simp [hp,vonMangoldt_apply_prime hp]
  · simp [hp]

theorem signed_prime_error (N : ℕ) :
    |signedPsi N-signedTheta N| ≤ Chebyshev.psi N-Chebyshev.theta N := by
  classical
  rw [signed_error_exact,Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp only [Nat.floor_natCast,← Icc_add_one_left_eq_Ioc]
  calc
    _ ≤ ∑ j ∈ (Icc 1 N).filter (fun j=>¬j.Prime), |chi j*vonMangoldt j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (chi_abs j)

theorem signedTheta_large (N : ℕ) (hN : 10000000≤ N) :
    |signedTheta N| ≤ (246/1000:ℝ)*N := by
  have hs := signed_bound_large N hN
  have he := (signed_prime_error N).trans (prime_power_large N hN)
  calc
    _ = |signedPsi N-(signedPsi N-signedTheta N)| := by ring_nf
    _ ≤ |signedPsi N|+|signedPsi N-signedTheta N| := abs_sub _ _
    _ ≤ _ := by linarith

theorem theta_large (N : ℕ) (hN : 10000000≤ N) :
    (914/1000:ℝ)*N ≤ Chebyshev.theta N := by
  linarith only [psi_unsigned_large N hN,prime_power_large N hN]

theorem large_prime_residue (p : ℕ) (hp : p.Prime) (h6 : 6≤ p) :
    p%6=1 ∨ p%6=5 := by
  have h2 : ¬2∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h3 : ¬3∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h2' : p%2≠0 := fun h=> h2 (Nat.dvd_of_mod_eq_zero h)
  have h3' : p%3≠0 := fun h=> h3 (Nat.dvd_of_mod_eq_zero h)
  omega

theorem chi_residue_one (p : ℕ) (h : p%6=1) : chi p=1 := by
  have h' : p%3=1 := by omega
  simp [chi,chiI,h']

theorem chi_residue_five (p : ℕ) (h : p%6=5) : chi p=-1 := by
  have h' : p%3=2 := by omega
  simp [chi,chiI,h']

noncomputable def largeMass (N r : ℕ) : ℝ :=
  ∑ p ∈ (Icc 6 N).filter (fun p=> p.Prime ∧ p%6=r), Real.log p

noncomputable def bigTheta (N : ℕ) : ℝ := ∑ p ∈ (Icc 6 N).filter Nat.Prime, Real.log p
noncomputable def bigSigned (N : ℕ) : ℝ := ∑ p ∈ (Icc 6 N).filter Nat.Prime, chi p*Real.log p
noncomputable def smallTheta : ℝ := ∑ p ∈ (Icc 1 5).filter Nat.Prime, Real.log p
noncomputable def smallSigned : ℝ := ∑ p ∈ (Icc 1 5).filter Nat.Prime, chi p*Real.log p

theorem split_primes (N : ℕ) (hN : 5≤ N) :
    ((Icc 1 5).filter Nat.Prime ∪ (Icc 6 N).filter Nat.Prime) = ((Icc 1 N).filter Nat.Prime) := by
  ext p
  simp only [mem_union,mem_filter,mem_Icc]
  constructor
  · rintro (h|h) <;> exact ⟨⟨by omega,by omega⟩,h.2⟩
  · intro h
    by_cases h5 : p≤5
    · exact Or.inl ⟨⟨h.1.1,h5⟩,h.2⟩
    · exact Or.inr ⟨⟨by omega,h.1.2⟩,h.2⟩

theorem split_disjoint (N : ℕ) :
    Disjoint ((Icc 1 5).filter Nat.Prime) ((Icc 6 N).filter Nat.Prime) := by
  rw [disjoint_left]
  intro p hp hq
  have := (mem_Icc.mp (mem_filter.mp hp).1).2
  have := (mem_Icc.mp (mem_filter.mp hq).1).1
  omega

theorem split_mass (N : ℕ) (hN : 5≤ N) :
    Chebyshev.theta N=smallTheta+bigTheta N ∧ signedTheta N=smallSigned+bigSigned N := by
  rw [theta_prefix]
  unfold smallTheta bigTheta signedTheta smallSigned bigSigned
  rw [← split_primes N hN,sum_union (split_disjoint N)]
  constructor
  · rfl
  · rw [sum_union (split_disjoint N)]

theorem small_mass_bound : smallTheta≤7 ∧ |smallSigned|≤7 := by
  have h : (Icc 1 5).filter Nat.Prime = {2,3,5} := by decide +kernel
  have h2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 : Real.log 3≤2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h5 : Real.log 5≤4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have htotal : smallTheta≤7 := by
    unfold smallTheta
    rw [h]
    norm_num
    linarith
  refine ⟨htotal,?_⟩
  calc
    _ ≤ ∑ p ∈ (Icc 1 5).filter Nat.Prime, |chi p*Real.log p| := abs_sum_le_sum_abs _ _
    _ ≤ smallTheta := by
      unfold smallTheta
      apply sum_le_sum
      intro p _
      rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg p)]
      exact mul_le_of_le_one_left (Real.log_natCast_nonneg p) (chi_abs p)
    _ ≤ _ := htotal

theorem residue_split (N : ℕ) :
    bigTheta N=largeMass N 1+largeMass N 5 ∧
      bigSigned N=largeMass N 1-largeMass N 5 := by
  classical
  unfold bigTheta bigSigned largeMass
  have hmass (p : ℕ) (hp : p∈Icc 6 N) :
      (if p.Prime then Real.log p else 0) =
        (if p.Prime ∧ p%6=1 then Real.log p else 0)+
        (if p.Prime ∧ p%6=5 then Real.log p else 0) := by
    by_cases hpr : p.Prime
    · rcases large_prime_residue p hpr (mem_Icc.mp hp).1 with h|h <;> simp [hpr,h]
    · simp [hpr]
  have hsign (p : ℕ) (hp : p∈Icc 6 N) :
      (if p.Prime then chi p*Real.log p else 0) =
        (if p.Prime ∧ p%6=1 then Real.log p else 0)-
        (if p.Prime ∧ p%6=5 then Real.log p else 0) := by
    by_cases hpr : p.Prime
    · rcases large_prime_residue p hpr (mem_Icc.mp hp).1 with h|h
      · simp [hpr,h,chi_residue_one p h]
      · simp [hpr,h,chi_residue_five p h]
    · simp [hpr]
  simp_rw [sum_filter,← sum_add_distrib,← sum_sub_distrib]
  exact ⟨sum_congr rfl hmass,sum_congr rfl hsign⟩

theorem residue_large_bound (N r : ℕ) (hN : 10000000≤ N) (hr : r=1 ∨ r=5) :
    (334/1000:ℝ)*N-7≤ largeMass N r := by
  have hsplit := split_mass N (by omega)
  have hsmall := small_mass_bound
  have htotal := theta_large N hN
  have hsigned := signedTheta_large N hN
  have hsmallS := abs_le.mp hsmall.2
  have hsignedS := abs_le.mp hsigned
  have hres := residue_split N
  rcases hr with rfl|rfl <;> linarith only
    [hsplit.1,hsplit.2,hsmall.1,hsmallS.1,hsmallS.2,htotal,hsignedS.1,hsignedS.2,hres.1,hres.2]

-- Exact unrestricted tail of the original problem, no imported AP estimate.
theorem original_large_tail (m : ℕ) (hm : 1666667≤ m) (r : ℕ) (hr : r=1 ∨ r=5) :
    2*(m:ℝ)≤ mass m r := by
  have hn : 10000000≤6*m-1 := by omega
  have h := residue_large_bound (6*m-1) r hn hr
  have he := residue_prefix m r (by omega) hr
  change mass m r=largeMass (6*m-1) r at he
  rw [← he] at h
  have hcast : ((6*m-1:ℕ):ℝ)=6*(m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  rw [hcast] at h
  have hmR : (1666667:ℝ)≤ m := by exact_mod_cast hm
  linarith

end GoldbachTailClose
end

-- GoldbachFinitePlan.lean
section

open Finset Nat
open scoped BigOperators
open GoldbachTailBridge
namespace GoldbachFinitePlan

theorem log2_lower (p : ℕ) (hp : 0< p) :
    (2/3:ℝ)*(p.log2:ℝ) ≤ Real.log p := by
  have hpow : 2^p.log2≤ p := Nat.log2_self_le hp.ne'
  have hpR : (2:ℝ)^p.log2≤(p:ℝ) := by exact_mod_cast hpow
  have h := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^p.log2) hpR
  rw [Real.log_pow] at h
  have h2 : (2/3:ℝ)≤ Real.log 2 := by
    have hh := Real.le_log_one_add_of_nonneg (show 0≤(1:ℝ) by norm_num)
    norm_num at hh
    exact hh
  exact (mul_le_mul_of_nonneg_right h2 (by positivity : 0≤(p.log2:ℝ))).trans (by simpa [mul_comm] using h)

theorem mass_mono (r : ℕ) : Monotone (fun m => mass m r) := by
  intro m n h
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    have hh := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hh.1).1,(mem_Ico.mp hh.1).2.trans_le h⟩,hh.2⟩
  · intro a ha _
    exact Real.log_natCast_nonneg _

-- Only a subset of genuine prime witnesses is required, not an exhaustive
-- primality table. Their integer log₂ mass is sufficient for the full interval.
def PrefixCertificate (m e r : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Ico 1 m ∧ (∀ a∈S, Nat.Prime (6*a+r)) ∧
    3*e ≤ ∑ a∈S, (6*a+r).log2

theorem prefix_interval (m e r : ℕ) (h : PrefixCertificate m e r)
    (t : ℕ) (ht₁ : m≤ t) (ht₂ : t≤ e) :
    2*(t:ℝ)≤ mass t r := by
  obtain ⟨S,hs,hp,hw⟩ := h
  have hs' : S ⊆ (Ico 1 m).filter (fun a=> Nat.Prime (6*a+r)) := by
    intro a ha
    exact mem_filter.mpr ⟨hs ha,hp a ha⟩
  have hl : ((2/3:ℝ)*(∑ a∈S,(6*a+r).log2:ℕ))≤ mass m r := by
    unfold mass
    push_cast
    rw [mul_sum]
    calc
      _ ≤ ∑ a∈S, Real.log (6*a+r:ℕ) := sum_le_sum (fun a ha => log2_lower _ (hp a ha).pos)
      _ ≤ _ := by
        have hh := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => Real.log (6*a+r:ℕ)) hs' (fun a _ _ => Real.log_natCast_nonneg _)
        push_cast at hh
        push_cast; exact hh
  have hh : (3:ℝ)*(e:ℝ)≤(∑ a∈S, (6*a+r).log2:ℕ) := by exact_mod_cast hw
  have hme : 2*(e:ℝ)≤ mass m r := by linarith
  have htR : (t:ℝ)≤ e := by exact_mod_cast ht₂
  linarith [mass_mono r ht₁]

-- Batch primality: a single coprime product certificate proves every prime
-- witness in a block, avoiding a separate large primality scan at each site.
theorem prime_of_factorial_coprime (B p : ℕ) (hp : 2≤ p) (hb : p≤ B^2)
    (hc : Nat.Coprime p B.factorial) : Nat.Prime p := by
  by_contra hn
  have hmin := Nat.minFac_sq_le_self (by omega : 0< p) hn
  have hle : p.minFac≤ B := by
    by_contra! hgt
    have hsq := Nat.pow_lt_pow_left hgt (by decide : 2≠0)
    omega
  have hd := Nat.dvd_factorial (Nat.minFac_pos p) hle
  have hg := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hc] at hg
  have h1 := Nat.dvd_one.mp hg
  exact (ne_of_gt (Nat.minFac_prime (by omega : p≠1)).one_lt) h1

theorem batch_primes (B : ℕ) (L : List ℕ)
    (hc : Nat.Coprime L.prod B.factorial)
    (hb : ∀ p∈L, 2≤ p ∧ p≤ B^2) : ∀ p∈L, Nat.Prime p := by
  intro p hp
  exact prime_of_factorial_coprime B p (hb p hp).1 (hb p hp).2
    ((Nat.coprime_list_prod_left_iff.mp hc) p hp)

-- Proposed finite cover from the computed prime log₂ data. The endpoints
-- are checked as a complete cover; their prime-witness masses remain open.
def bounds : List (ℕ×ℕ) := [
  (321,416),
  (417,542),
  (543,707),
  (708,945),
  (946,1265),
  (1266,1693),
  (1694,2311),
  (2312,3134),
  (3135,4295),
  (4296,5896),
  (5897,8069),
  (8070,11114),
  (11115,15280),
  (15281,21173),
  (21174,29290),
  (29291,40669),
  (40670,56507),
  (56508,78935),
  (78936,110189),
  (110190,154198),
  (154199,215973),
  (215974,303057),
  (303058,425111),
  (425112,597337),
  (597338,839264),
  (839265,1181560),
  (1181561,1663302),
  (1663303,1666666),
]

theorem bounded_cover (m : ℕ) (h1 : 321≤ m) (h2 : m≤1666666) :
    ∃ p∈bounds, p.1≤ m ∧ m≤ p.2 := by
  simp only [bounds,List.mem_cons,exists_eq_or_imp]
  omega

theorem finite_cover_implies (h : ∀ p∈bounds, ∀ r, r=1 ∨ r=5 → PrefixCertificate p.1 p.2 r)
    (m r : ℕ) (h1 : 321≤ m) (h2 : m≤1666666) (hr : r=1 ∨ r=5) :
    2*(m:ℝ)≤ mass m r := by
  obtain ⟨p,hp,hl,hu⟩ := bounded_cover m h1 h2
  exact prefix_interval p.1 p.2 r (h p hp r hr) m hl hu

end GoldbachFinitePlan
end

-- GoldbachBatchWitness.lean
section

open Finset Nat
open scoped BigOperators
open GoldbachFinitePlan
namespace GoldbachBatchWitness

-- Each decoded gap is at least one, so original a labels are recovered
-- distinctly from a compact exact natural-number word.
def decode (start packed : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let a := start + packed%256+1
    a :: decode a (packed/256) n

theorem decode_gt (start packed n : ℕ) :
    ∀ a∈decode start packed n, start< a := by
  induction n generalizing start packed with
  | zero => simp [decode]
  | succ n ih =>
    simp only [decode,List.mem_cons]
    intro a ha
    rcases ha with rfl|ha
    · omega
    · have hh := ih _ _ _ ha
      omega

theorem decode_nodup (start packed n : ℕ) :
    (decode start packed n).Nodup := by
  induction n generalizing start packed with
  | zero => simp [decode]
  | succ n ih =>
    simp only [decode,List.nodup_cons]
    exact ⟨fun h => (lt_irrefl _) (decode_gt _ _ _ _ h),ih _ _⟩

def BlockCertificate (r lo hi w : ℕ) : Prop :=
  ∃ S : Finset ℕ, S⊆Ico lo hi ∧
    (∀ a∈S, Nat.Prime (6*a+r)) ∧ w≤∑ a∈S,(6*a+r).log2

theorem block_empty (r a : ℕ) : BlockCertificate r a a 0 := by
  exact ⟨∅,empty_subset _,by simp,by simp⟩

theorem block_append (r a b c w v : ℕ)
    (h₁ : BlockCertificate r a b w) (h₂ : BlockCertificate r b c v)
    (hab : a≤ b) (hbc : b≤ c) : BlockCertificate r a c (w+v) := by
  classical
  obtain ⟨S,hs,hp,hw⟩ := h₁
  obtain ⟨T,ht,hq,hv⟩ := h₂
  have hd : Disjoint S T := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Ico.mp (hs hx)).2
    have := (mem_Ico.mp (ht hy)).1
    omega
  refine ⟨S∪T,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_Ico.mpr ⟨(mem_Ico.mp (hs hx)).1,(mem_Ico.mp (hs hx)).2.trans_le hbc⟩
    · exact mem_Ico.mpr ⟨hab.trans (mem_Ico.mp (ht hx)).1,(mem_Ico.mp (ht hx)).2⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact hp x hx
    · exact hq x hx
  · rw [sum_union hd]
    omega

theorem block_to_prefix (r m e w : ℕ) (h : BlockCertificate r 1 m w)
    (hw : 3*e≤ w) : PrefixCertificate m e r := by
  obtain ⟨S,hs,hp,hw'⟩ := h
  exact ⟨S,hs,hp,hw.trans hw'⟩

-- For the finite certificates one need only multiply the fixed small-prime
-- primorial, rather than the much larger factorial.
theorem prime_of_primorial_coprime (B p : ℕ) (hp : 2≤ p) (hb : p≤ B^2)
    (hc : Nat.Coprime p (primorial B)) : Nat.Prime p := by
  by_contra hn
  have hmin := Nat.minFac_sq_le_self (by omega : 0< p) hn
  have hle : p.minFac≤ B := by
    by_contra! hgt
    have hsq := Nat.pow_lt_pow_left hgt (by decide : 2≠0)
    omega
  have hm := Nat.minFac_prime (by omega : p≠1)
  have hd := hm.dvd_primorial_iff.mpr hle
  have hg := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hc] at hg
  exact (ne_of_gt hm.one_lt) (Nat.dvd_one.mp hg)

-- Evaluate a product modulo the primorial, avoiding enormous intermediate
-- numbers. Every factor is read exactly once.
def productMod (q : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc p => (acc*p)%q) 1

theorem foldl_productMod (q : ℕ) (L : List ℕ) (acc : ℕ) (_hq : 0< q) :
    L.foldl (fun a p => (a*p)%q) (acc%q) = (acc*L.prod)%q := by
  induction L generalizing acc with
  | nil => simp
  | cons p L ih =>
    simp only [List.foldl_cons,List.prod_cons]
    have he : (acc%q*p)%q=(acc*p)%q := by
      calc
        _ = ((acc%q)%q*(p%q))%q := Nat.mul_mod _ _ _
        _ = ((acc%q)*(p%q))%q := by rw [Nat.mod_mod]
        _ = _ := (Nat.mul_mod _ _ _).symm
    rw [he,ih]
    simp [mul_assoc]

theorem productMod_exact (q : ℕ) (L : List ℕ) (hq : 1< q) :
    productMod q L = L.prod%q := by
  unfold productMod
  rw [← Nat.mod_eq_of_lt hq,foldl_productMod q L 1 (by omega)]
  simp

theorem packed_coprime (B p : ℕ) (L : List ℕ)
    (hp : p=primorial B) (hq : 1< p)
    (hc : Nat.Coprime (productMod p L) p)
    (hb : ∀ x∈L, 2≤ x ∧ x≤ B^2) : ∀ x∈L, Nat.Prime x := by
  rw [productMod_exact p L hq] at hc
  have hprod : Nat.Coprime L.prod p := by
    change Nat.gcd (L.prod%p) p=1 at hc
    change Nat.gcd L.prod p=1
    rw [Nat.gcd_comm (L.prod) p,Nat.gcd_rec]
    simpa [Nat.gcd_comm] using hc
  intro x hx
  exact prime_of_primorial_coprime B x (hb x hx).1 (hb x hx).2 (by
    rw [← hp]
    exact (Nat.coprime_list_prod_left_iff.mp hprod) x hx)

theorem decoded_block (r lo hi w start packed n : ℕ)
    (hbound : ∀ a∈decode start packed n, lo≤ a ∧ a< hi)
    (hprime : ∀ a∈decode start packed n, Nat.Prime (6*a+r))
    (hmass : w≤((decode start packed n).map (fun a => (6*a+r).log2)).sum) :
    BlockCertificate r lo hi w := by
  classical
  let L := decode start packed n
  refine ⟨L.toFinset,?_,?_,?_⟩
  · intro a ha
    exact mem_Ico.mpr (hbound a (List.mem_toFinset.mp ha))
  · intro a ha
    exact hprime a (List.mem_toFinset.mp ha)
  · rw [List.sum_toFinset _ (decode_nodup start packed n)]
    exact hmass

theorem packed_block (r lo hi w start packed n B P : ℕ)
    (hP : P=primorial B) (hP1 : 1< P)
    (hbound : (decode start packed n).all (fun a => decide (lo≤ a ∧ a< hi ∧ 2≤6*a+r ∧ 6*a+r≤ B^2))=true)
    (hcop : Nat.Coprime (productMod P ((decode start packed n).map (fun a => 6*a+r))) P)
    (hmass : w≤((decode start packed n).map (fun a => (6*a+r).log2)).sum) :
    BlockCertificate r lo hi w := by
  have hb : ∀ a∈decode start packed n, lo≤ a ∧ a< hi ∧ 2≤6*a+r ∧ 6*a+r≤ B^2 := by
    intro a ha
    exact of_decide_eq_true ((List.all_eq_true.mp hbound) a ha)
  have hp := packed_coprime B P ((decode start packed n).map (fun a => 6*a+r)) hP hP1 hcop (by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact (hb a ha).2.2)
  exact decoded_block r lo hi w start packed n
    (fun a ha=>⟨(hb a ha).1,(hb a ha).2.1⟩)
    (fun a ha=> hp (6*a+r) (List.mem_map.mpr ⟨a,ha,rfl⟩)) hmass

theorem packed_small_block (r lo hi w start packed n : ℕ)
    (hbound : (decode start packed n).all (fun a => decide (lo≤ a ∧ a< hi ∧ Nat.Prime (6*a+r)))=true)
    (hmass : w≤((decode start packed n).map (fun a => (6*a+r).log2)).sum) :
    BlockCertificate r lo hi w := by
  have hb : ∀ a∈decode start packed n, lo≤ a ∧ a< hi ∧ Nat.Prime (6*a+r) := by
    intro a ha
    exact of_decide_eq_true ((List.all_eq_true.mp hbound) a ha)
  exact decoded_block r lo hi w start packed n (fun a ha=>⟨(hb a ha).1,(hb a ha).2.1⟩)
    (fun a ha=>(hb a ha).2.2) hmass

end GoldbachBatchWitness

namespace GoldbachBatchWitness
def SmallFactorCover (B P : ℕ) : Prop :=
  ∀ n : ℕ, 2≤ n → n≤ B → 1< Nat.gcd n P

theorem small_factor_cover_of_check (B P : ℕ)
    (h : (List.range (B-1)).all (fun d => decide (1< Nat.gcd (d+2) P))=true) :
    SmallFactorCover B P := by
  intro n hn hnb
  have hm : n-2∈List.range (B-1) := List.mem_range.mpr (by omega)
  have hg := of_decide_eq_true ((List.all_eq_true.mp h) (n-2) hm)
  simpa [Nat.sub_add_cancel hn] using hg

theorem prime_of_covered_coprime (B P p : ℕ) (hcover : SmallFactorCover B P)
    (hp : 2≤ p) (hb : p≤ B^2) (hc : Nat.Coprime p P) : Nat.Prime p := by
  by_contra hn
  have hmin := Nat.minFac_sq_le_self (by omega : 0< p) hn
  have hle : p.minFac≤ B := by
    by_contra! hgt
    have hsq := Nat.pow_lt_pow_left hgt (by decide : 2≠0)
    omega
  have hm := Nat.minFac_prime (by omega : p≠1)
  have hh := hcover p.minFac hm.two_le hle
  have hdiv := Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd p)) (Nat.gcd_dvd_right p.minFac P)
  rw [hc] at hdiv
  have he := Nat.dvd_one.mp hdiv
  omega

theorem packed_block_covered (r lo hi w start packed n B P : ℕ)
    (hP : SmallFactorCover B P) (hP1 : 1< P)
    (hbound : (decode start packed n).all (fun a => decide (lo≤ a ∧ a< hi ∧ 2≤6*a+r ∧ 6*a+r≤ B^2))=true)
    (hcop : Nat.Coprime (productMod P ((decode start packed n).map (fun a => 6*a+r))) P)
    (hmass : w≤((decode start packed n).map (fun a => (6*a+r).log2)).sum) :
    BlockCertificate r lo hi w := by
  let L := (decode start packed n).map (fun a => 6*a+r)
  have hb : ∀ a∈decode start packed n, lo≤ a ∧ a< hi ∧ 2≤6*a+r ∧ 6*a+r≤ B^2 := by
    intro a ha
    exact of_decide_eq_true ((List.all_eq_true.mp hbound) a ha)
  change Nat.Coprime (productMod P L) P at hcop
  rw [productMod_exact P L hP1] at hcop
  have hprod : Nat.Coprime L.prod P := by
    change Nat.gcd (L.prod%P) P=1 at hcop
    change Nat.gcd L.prod P=1
    rw [Nat.gcd_comm L.prod P,Nat.gcd_rec]
    simpa [Nat.gcd_comm] using hcop
  refine decoded_block r lo hi w start packed n (fun a ha=>⟨(hb a ha).1,(hb a ha).2.1⟩) ?_ hmass
  intro a ha
  apply prime_of_covered_coprime B P (6*a+r) hP (hb a ha).2.2.1 (hb a ha).2.2.2
  exact (Nat.coprime_list_prod_left_iff.mp hprod) (6*a+r) (List.mem_map.mpr ⟨a,ha,rfl⟩)

end GoldbachBatchWitness
end

-- GoldbachEarlierTail.lean
section
open Finset Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction
open GoldbachTailAffine GoldbachTailBridge GoldbachTailQuotient GoldbachTailCertificate GoldbachTailUnsigned GoldbachTailClose
namespace GoldbachEarlierTail
theorem log_sqrt_bound_2m (N : ℕ) (hN : 2000000≤ N) :
    Real.log (N:ℝ) / Real.sqrt (N:ℝ) ≤ (105/10000:ℝ) := by
  have hN0 : (2000000:ℝ)≤ N := by exact_mod_cast hN
  have hle : Real.exp 2≤(2000000:ℝ) := by
    have hlog := Real.log_le_log (show 0<(2:ℝ)^3 by positivity)
      (show (2:ℝ)^3≤2000000 by norm_num)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have h2 : (2/3:ℝ)≤ Real.log 2 := by
      have hh := Real.le_log_one_add_of_nonneg (show 0≤(1:ℝ) by norm_num)
      norm_num at hh
      exact hh
    have hh : 2≤ Real.log 2000000 := by linarith
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2000000)]
    exact Real.exp_le_exp.mpr hh
  have hmono := Real.log_div_sqrt_antitoneOn (show (2000000:ℝ)∈Set.Ici (Real.exp 2) from hle)
      (show (N:ℝ)∈Set.Ici (Real.exp 2) from hle.trans hN0) hN0
  apply hmono.trans
  have hs : (1400:ℝ)≤ Real.sqrt 2000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hlog := Real.log_le_log (show 0<(2000000:ℝ) by norm_num)
      (show (2000000:ℝ)≤2^21 by norm_num)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  apply (div_le_iff₀ (by positivity : 0< Real.sqrt 2000000)).mpr
  linarith [log2_upper]

theorem sqrt_log_bound_2m (N : ℕ) (hN : 2000000≤ N) :
    Real.sqrt (N:ℝ)*Real.log (N:ℝ) ≤ (105/10000:ℝ)*N := by
  have hs : 0< Real.sqrt (N:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0< N by omega))
  have h := (div_le_iff₀ hs).mp (log_sqrt_bound_2m N hN)
  have hh := mul_le_mul_of_nonneg_right h hs.le
  rw [mul_assoc,← pow_two,Real.sq_sqrt (by positivity : 0≤(N:ℝ))] at hh
  simpa [mul_comm] using hh

theorem log_small_relative_2m (N : ℕ) (hN : 2000000≤ N) :
    Real.log (N:ℝ) ≤ (75/10000000:ℝ)*N := by
  have hN0 : (2000000:ℝ)≤ N := by exact_mod_cast hN
  have hs : (1400:ℝ)≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have hb := sqrt_log_bound_2m N hN
  have hlog := Real.log_natCast_nonneg N
  have hh := mul_le_mul_of_nonneg_right hs hlog
  linarith only [hb,hh]

theorem psi_unsigned_2m (N : ℕ) (hN : 2000000≤ N) :
    (92/100:ℝ)*N ≤ Chebyshev.psi N := by
  have hx : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have h1 := logMass_scaled_lower N 1 (by decide) (by omega)
  norm_num at h1
  have h2 := logMass_scaled_upper N 2 (by decide) (by omega)
  have h3 := logMass_scaled_upper N 3 (by decide) (by omega)
  have h5 := logMass_scaled_upper N 5 (by decide) (by omega)
  have h30 := logMass_scaled_lower N 30 (by decide) (by omega)
  have hfloor := chebyshev_floor_lower N
  have he : Chebyshev.psi (N:ℝ)=∑ d∈Icc 1 N, ArithmeticFunction.vonMangoldt d := by
    simp [Chebyshev.psi,← Icc_add_one_left_eq_Ioc]
  rw [← he] at hfloor
  have hl (k : ℝ) (hk : 1≤ k) : Real.log ((N:ℝ)/k)≤ Real.log N := by
    apply Real.log_le_log (div_pos hx (by linarith))
    exact div_le_self hx.le hk
  have hcombo := area_combo (N:ℝ) hx
  have hc := mul_le_mul_of_nonneg_left leading_coefficient hx.le
  have hsmall := log_small_relative_2m N hN
  have hNR : (2000000:ℝ)≤ N := by exact_mod_cast hN
  linarith only [h1,h2,h3,h5,h30,hfloor,hl 2 (by norm_num),hl 3 (by norm_num),
    hl 5 (by norm_num),hl 30 (by norm_num),hcombo,hc,hsmall,hNR]

theorem signed_bound_2m (N : ℕ) (hN : 2000000≤ N) :
    |signedPsi N| ≤ (245/1000:ℝ)*N := by
  have h := signed_quantitative N 1000
  have hN0 : 0≤(N:ℝ) := by positivity
  have hNR : (2000000:ℝ)≤ N := by exact_mod_cast hN
  have hcoeff := mul_le_mul_of_nonneg_left coefficient_1000 (show 0≤(N:ℝ)/2 by positivity)
  have htail := mul_le_mul_of_nonneg_left (show 1+Real.log 1001≤(8:ℝ) by linarith [log1001_lt_seven])
      (show 0≤(N:ℝ)/1001 by positivity)
  norm_num at h hcoeff htail
  linarith only [h,hcoeff,htail,finite_F_sum_1000,hNR]

theorem prime_power_error_tight (N : ℕ) (hN : 0< N) :
    Chebyshev.psi N-Chebyshev.theta N≤(Real.sqrt N/3+4)*Real.log N := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime,Chebyshev.theta_eq_sum_primesLE_log,← sum_sub_distrib]
  have hln := Real.log_natCast_nonneg N
  have hpoint (p : ℕ) (hp : p∈primesLE N) :
      (p.log N:ℝ)*Real.log p-Real.log p ≤ if p≤ Nat.sqrt N then Real.log N else 0 := by
    have hp0 := Nat.one_lt_of_mem_primesLE hp
    have hpN := Nat.le_of_mem_primesLE hp
    have hpl : 0≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
    split_ifs with hs
    · have hpow := Nat.pow_log_le_self p hN.ne'
      have hpR : (p:ℝ)^(p.log N)≤(N:ℝ) := by exact_mod_cast hpow
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(p.log N)) hpR
      rw [Real.log_pow] at hlog
      linarith
    · have hlog1 : p.log N=1 := (Nat.log_eq_one_iff).mpr
        ⟨by have hh := (Nat.sqrt_lt.mp (by omega : Nat.sqrt N< p)); simpa using hh,hp0,hpN⟩
      simp [hlog1]
  let S := (primesLE N).filter (fun p => p≤ Nat.sqrt N)
  let A := (range (Nat.sqrt N/6+1)).image (fun a => 6*a+1)
  let B := (range (Nat.sqrt N/6+1)).image (fun a => 6*a+5)
  have hsub : S ⊆ A ∪ B ∪ {2,3} := by
    intro p hp
    have hmem := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primesLE hmem.1
    by_cases he : p=2 ∨ p=3
    · rcases he with rfl|rfl <;> simp
    · have h2 : ¬2∣p := by
        intro hd
        rcases (Nat.dvd_prime hprime).mp hd with h|h <;> omega
      have h3 : ¬3∣p := by
        intro hd
        rcases (Nat.dvd_prime hprime).mp hd with h|h <;> omega
      have hm2 : p%2≠0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
      have hm3 : p%3≠0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have hr : p%6=1 ∨ p%6=5 := by omega
      have ha : p/6 ∈ range (Nat.sqrt N/6+1) := mem_range.mpr (by omega)
      rcases hr with hr|hr
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨p/6,ha,by omega⟩))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨p/6,ha,by omega⟩))))
  have hAB : A.card+B.card≤2*(Nat.sqrt N/6+1) := by
    have ha : A.card≤ Nat.sqrt N/6+1 := by
      calc
        A.card ≤ (range (Nat.sqrt N/6+1)).card := Finset.card_image_le
        _ = _ := card_range _
    have hb : B.card≤ Nat.sqrt N/6+1 := by
      calc
        B.card ≤ (range (Nat.sqrt N/6+1)).card := Finset.card_image_le
        _ = _ := card_range _
    omega
  have hcard : S.card≤2*(Nat.sqrt N/6+1)+2 := by
    have hs := card_le_card hsub
    have h1 := card_union_le A B
    have h2 := card_union_le (A∪B) ({2,3}:Finset ℕ)
    have hc : ({2,3}:Finset ℕ).card=2 := by decide
    rw [hc] at h2
    omega
  have hcardR : (S.card:ℝ)≤ Real.sqrt N/3+4 := by
    have h1 : 3*S.card≤ Nat.sqrt N+12 := by omega
    have h2 : (3:ℝ)*S.card≤(Nat.sqrt N:ℝ)+12 := by exact_mod_cast h1
    linarith [Real.nat_sqrt_le_real_sqrt (a:=N)]
  calc
    _ ≤ ∑ p∈primesLE N, if p≤ Nat.sqrt N then Real.log N else (0:ℝ) := sum_le_sum hpoint
    _ = ∑ p ∈ S, Real.log N := by rw [sum_filter]
    _ = (S.card:ℝ)*Real.log N := by simp [nsmul_eq_mul]
    _ ≤ (Real.sqrt N/3+4)*Real.log N := mul_le_mul_of_nonneg_right hcardR hln

theorem prime_power_2m (N : ℕ) (hN : 2000000≤ N) :
    Chebyshev.psi N-Chebyshev.theta N≤(36/10000:ℝ)*N := by
  have h := prime_power_error_tight N (by omega)
  have hs := sqrt_log_bound_2m N hN
  have hl := log_small_relative_2m N hN
  have hn : 0≤(N:ℝ) := by positivity
  rw [add_mul] at h
  have he : Real.sqrt (N:ℝ)/3*Real.log (N:ℝ) = (Real.sqrt (N:ℝ)*Real.log (N:ℝ))/3 := by ring
  rw [he] at h
  linarith only [h,hs,hl,hn]

theorem residue_2m (N r : ℕ) (hN : 2000000≤ N) (hr : r=1 ∨ r=5) :
    (3339/10000:ℝ)*N-7≤ largeMass N r := by
  have hsplit := split_mass N (by omega)
  have hsmall := small_mass_bound
  have hu := psi_unsigned_2m N hN
  have hp := prime_power_2m N hN
  have htotal : (9164/10000:ℝ)*N≤ Chebyshev.theta N := by linarith
  have hs := signed_bound_2m N hN
  have he := signed_prime_error N
  have hsigned : |signedTheta N|≤(2486/10000:ℝ)*N := by
    calc
      _ = |signedPsi N-(signedPsi N-signedTheta N)| := by ring_nf
      _ ≤ |signedPsi N|+|signedPsi N-signedTheta N| := abs_sub _ _
      _ ≤ _ := by linarith
  have hsmallS := abs_le.mp hsmall.2
  have hsignedS := abs_le.mp hsigned
  have hres := residue_split N
  rcases hr with rfl|rfl <;> linarith only
    [hsplit.1,hsplit.2,hsmall.1,hsmallS.1,hsmallS.2,htotal,hsignedS.1,hsignedS.2,hres.1,hres.2]

-- Exact unrestricted tail of the original problem, no imported AP estimate.
theorem original_earlier_tail (m : ℕ) (hm : 333334≤ m) (r : ℕ) (hr : r=1 ∨ r=5) :
    2*(m:ℝ)≤ mass m r := by
  have hn : 2000000≤6*m-1 := by omega
  have h := residue_2m (6*m-1) r hn hr
  have he := residue_prefix m r (by omega) hr
  change mass m r=largeMass (6*m-1) r at he
  rw [← he] at h
  have hcast : ((6*m-1:ℕ):ℝ)=6*(m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  rw [hcast] at h
  have hmR : (333334:ℝ)≤ m := by exact_mod_cast hm
  linarith

end GoldbachEarlierTail
end

-- generated/SmallCommon.lean
section
open Nat GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def P57 : Nat := 32589158477190044730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem P57_covered : SmallFactorCover 57 P57 := by
  apply small_factor_cover_of_check
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem P57_pos : 1< P57 := by decide +kernel
end GoldbachFiniteData
end

-- generated/FiniteCommon.lean
section
open Nat GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def P : Nat := 6175087676275053395027431764042552887265616915930043792850704458420956132289955085513729898672427387009789415128321292494345952517578667133200736568433008552361943815292167949712691954091045218299808627809823531341769813762836328252496639323684596783326547551185417415770429141867484076736978387390354086425731496294299597780019771797716487960689297737354158681109270830182763409181274939000155098928668784728454249514330579686733601258178365840894909364093541938979393659211514769404552558182062831751369798091405248497624830854988835076500964142518741516995897546093909406133034583383959652125868334973699313551519289093367379511611153740920376648550400666920846987898009723076825822017124567349379123360096044292690304191791084582124328026117532965058173497028963072429126186862789569877128805958983780161329166760454763184628319041498228985338875087230569305265716820127112049867111982364742875173698337826115268912122476729929570007791590964863219251227680958982892190464811232111079992036252774802379945359781688090884924609754748396116435504313901552959736042409246480949487128133245971206422820009085980028208503611128259876205215130754918148064547085030909721579255455854474843250995262632928605976584938344790803404648072657794922675430576205462388993535458656845531476836387729671700272598491240573206017621735078684619370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem P_covered : SmallFactorCover 3163 P := by
  apply small_factor_cover_of_check
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem P_pos : 1< P := by decide +kernel
end GoldbachFiniteData
end

-- generated/FiniteRow00.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b00_1_000 : Nat := 16777216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b00_1_000 : BlockCertificate 1 1 10 23 := by
  apply packed_small_block 1 1 10 23 0 p_b00_1_000 6
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc00_1_000 : BlockCertificate 1 1 10 23 := b00_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b00_1_001 : Nat := 793725231299635117501523202245820231377730971369291510408664820475997786521067979162412024365579931523278985093721584016033098245958791121939352817231449399418445297438762964641968140419595371598366569398519252211926171909845664565422223683299844607767192807901266745411955603611706931450735108576292442492295830927572992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b00_1_001 : BlockCertificate 1 10 321 1227 := by
  apply packed_block_covered 1 10 321 1227 9 p_b00_1_001 137 57 P57 P57_covered P57_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc00_1_001 : BlockCertificate 1 1 321 1250 :=
  block_append 1 1 10 321 23 1227 bacc00_1_000 b00_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref00_1 : BlockCertificate 1 1 321 1250 := bacc00_1_001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert00_1 : PrefixCertificate 321 416 1 :=
  block_to_prefix 1 321 416 1250 pref00_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b00_5_000 : Nat := 4294967296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b00_5_000 : BlockCertificate 5 1 9 30 := by
  apply packed_small_block 5 1 9 30 0 p_b00_5_000 7
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc00_5_000 : BlockCertificate 5 1 9 30 := b00_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b00_5_001 : Nat := 852252891569499710643807851025618564256555454747852450565850738567904552694872901514262929742522299136162256565361335289649346583492614503597698225601169921847224390790666285305633126474991678976684627998055933422696603574732380966338405916862007100341626997307751215353745997520900094634784491146342354960026193797320534002827520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b00_5_001 : BlockCertificate 5 9 321 1251 := by
  apply packed_block_covered 5 9 321 1251 8 p_b00_5_001 140 57 P57 P57_covered P57_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc00_5_001 : BlockCertificate 5 1 321 1281 :=
  block_append 5 1 9 321 30 1251 bacc00_5_000 b00_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref00_5 : BlockCertificate 5 1 321 1281 := bacc00_5_001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert00_5 : PrefixCertificate 321 416 5 :=
  block_to_prefix 5 321 416 1281 pref00_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow01.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b01_1_000 : Nat := 119381644003753878970421570969595989854949378794489910982663178883529067718836736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b01_1_000 : BlockCertificate 1 321 417 377 := by
  apply packed_block_covered 1 321 417 377 321 p_b01_1_000 35 57 P57 P57_covered P57_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc01_1_000 : BlockCertificate 1 321 417 377 := b01_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref01_1 : BlockCertificate 1 1 417 1627 :=
  block_append 1 1 321 417 1250 377 pref00_1 bacc01_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert01_1 : PrefixCertificate 417 542 1 :=
  block_to_prefix 1 417 542 1627 pref01_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b01_5_000 : Nat := 65312469876562360386316971448880799361033736580338584295229487799693313271079080758626943488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b01_5_000 : BlockCertificate 5 321 417 421 := by
  apply packed_block_covered 5 321 417 421 320 p_b01_5_000 39 57 P57 P57_covered P57_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc01_5_000 : BlockCertificate 5 321 417 421 := b01_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref01_5 : BlockCertificate 5 1 417 1702 :=
  block_append 5 1 321 417 1281 421 pref00_5 bacc01_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert01_5 : PrefixCertificate 417 542 5 :=
  block_to_prefix 5 417 542 1702 pref01_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow02.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b02_1_000 : Nat := 195684759712275860509581299383087674109984624268145658681258888553728292363983711109170463232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b02_1_000 : BlockCertificate 1 417 528 429 := by
  apply packed_block_covered 1 417 528 429 416 p_b02_1_000 39 57 P57 P57_covered P57_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc02_1_000 : BlockCertificate 1 417 528 429 := b02_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b02_1_001 : Nat := 3302896959744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b02_1_001 : BlockCertificate 1 528 543 66 := by
  apply packed_block_covered 1 528 543 66 527 p_b02_1_001 6 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc02_1_001 : BlockCertificate 1 417 543 495 :=
  block_append 1 417 528 543 429 66 bacc02_1_000 b02_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref02_1 : BlockCertificate 1 1 543 2122 :=
  block_append 1 1 417 543 1627 495 pref01_1 bacc02_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert02_1 : PrefixCertificate 543 707 1 :=
  block_to_prefix 1 543 707 2122 pref02_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b02_5_000 : Nat := 4305349634163172359093010166962583785718117640766847858718964850279153707501424244899503574876416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b02_5_000 : BlockCertificate 5 417 527 451 := by
  apply packed_block_covered 5 417 527 451 420 p_b02_5_000 41 57 P57 P57_covered P57_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc02_5_000 : BlockCertificate 5 417 527 451 := b02_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b02_5_001 : Nat := 4402341544704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b02_5_001 : BlockCertificate 5 527 543 77 := by
  apply packed_block_covered 5 527 543 77 526 p_b02_5_001 7 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc02_5_001 : BlockCertificate 5 417 543 528 :=
  block_append 5 417 527 543 451 77 bacc02_5_000 b02_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref02_5 : BlockCertificate 5 1 543 2230 :=
  block_append 5 1 417 543 1702 528 pref01_5 bacc02_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert02_5 : PrefixCertificate 543 707 5 :=
  block_to_prefix 5 543 707 2230 pref02_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow03.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b03_1_000 : Nat := 52580444364224411741086848336423862082757954785538307096359193778640217676978994307847683339829341096653359048196535543523808017255402600590152151859456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b03_1_000 : BlockCertificate 1 543 708 714 := by
  apply packed_block_covered 1 543 708 714 542 p_b03_1_000 64 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc03_1_000 : BlockCertificate 1 543 708 714 := b03_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref03_1 : BlockCertificate 1 1 708 2836 :=
  block_append 1 1 543 708 2122 714 pref02_1 bacc03_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert03_1 : PrefixCertificate 708 945 1 :=
  block_to_prefix 1 708 945 2836 pref03_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b03_5_000 : Nat := 186797640956047123599863957666284155021452688376902369629347488453416914872550424001954478843995294966850496160416398571469594835950764800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b03_5_000 : BlockCertificate 5 543 708 646 := by
  apply packed_block_covered 5 543 708 646 548 p_b03_5_000 58 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc03_5_000 : BlockCertificate 5 543 708 646 := b03_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref03_5 : BlockCertificate 5 1 708 2876 :=
  block_append 5 1 543 708 2230 646 pref02_5 bacc03_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert03_5 : PrefixCertificate 708 945 5 :=
  block_to_prefix 5 708 945 2876 pref03_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow04.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b04_1_000 : Nat := 2149465273729409861068928237217645940755116173702210201403078746512323249925419573800310414711352661655183192714960942079228697848177954512204630695402672552541733778089437481475965184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b04_1_000 : BlockCertificate 1 708 946 960 := by
  apply packed_block_covered 1 708 946 960 709 p_b04_1_000 80 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc04_1_000 : BlockCertificate 1 708 946 960 := b04_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref04_1 : BlockCertificate 1 1 946 3796 :=
  block_append 1 1 708 946 2836 960 pref03_1 bacc04_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert04_1 : PrefixCertificate 946 1265 1 :=
  block_to_prefix 1 946 1265 3796 pref04_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b04_5_000 : Nat := 19595840431863156341440938749739576191863562830013941946592163008302629360631412877658595830725424132994764184307836050584256301963013156104269047453267560085841854182915200596009044013595904066910748672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b04_5_000 : BlockCertificate 5 708 946 1020 := by
  apply packed_block_covered 5 708 946 1020 707 p_b04_5_000 85 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc04_5_000 : BlockCertificate 5 708 946 1020 := b04_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref04_5 : BlockCertificate 5 1 946 3896 :=
  block_append 5 1 708 946 2876 1020 pref03_5 bacc04_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert04_5 : PrefixCertificate 946 1265 5 :=
  block_to_prefix 5 946 1265 3896 pref04_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow05.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b05_1_000 : Nat := 3761118726331517331159196398386746842962535371352586249824071699047490572010107950680916886350442824044325700874321643122807703956996953915266971343340219542197456252130732489944911194440285216740248414338828804917027129215082158194240744760129458721062912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b05_1_000 : BlockCertificate 1 946 1266 1284 := by
  apply packed_block_covered 1 946 1266 1284 946 p_b05_1_000 107 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc05_1_000 : BlockCertificate 1 946 1266 1284 := b05_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref05_1 : BlockCertificate 1 1 1266 5080 :=
  block_append 1 1 946 1266 3796 1284 pref04_1 bacc05_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert05_1 : PrefixCertificate 1266 1693 1 :=
  block_to_prefix 1 1266 1693 5080 pref05_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b05_5_000 : Nat := 246486799854876196777080700644890224295561012759013101618349957707229875939468721460107748999359400029789306432383038420985236323480791857411107476929553306322939460455362468231702597978826459500395806141611720228993505991821895237363681530499241855236234543616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b05_5_000 : BlockCertificate 5 946 1266 1332 := by
  apply packed_block_covered 5 946 1266 1332 947 p_b05_5_000 111 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc05_5_000 : BlockCertificate 5 946 1266 1332 := b05_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref05_5 : BlockCertificate 5 1 1266 5228 :=
  block_append 5 1 946 1266 3896 1332 pref04_5 bacc05_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert05_5 : PrefixCertificate 1266 1693 5 :=
  block_to_prefix 5 1266 1693 5228 pref05_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow06.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b06_1_000 : Nat := 123301406061363344266137558650919715490689324346482597208742992375808890392936087113679248403062148161797815472046421984276981167535201471057126735027653688391491061649833736053685607787738510043377432241260118875871828744161877252191284631995817137133143495735176171540426497150565285057316625206038157065650096487170189112055584385923247461499392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b06_1_000 : BlockCertificate 1 1266 1694 1854 := by
  apply packed_block_covered 1 1266 1694 1854 1266 p_b06_1_000 145 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc06_1_000 : BlockCertificate 1 1266 1694 1854 := b06_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref06_1 : BlockCertificate 1 1 1694 6934 :=
  block_append 1 1 1266 1694 5080 1854 pref05_1 bacc06_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert06_1 : PrefixCertificate 1694 2311 1 :=
  block_to_prefix 1 1694 2311 6934 pref06_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b06_5_000 : Nat := 852252941774740010265110006357916958156529010675101067682963654240047695832292833942255167196475359597605665882880500613344794297020507837541263362611078309105993746353652652597938655983221476255584164885899334405092644875612764987522956108450612113837798634247266252199779292908782962030191848173112566986601057721570813955540224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b06_5_000 : BlockCertificate 5 1266 1694 1762 := by
  apply packed_block_covered 5 1266 1694 1762 1266 p_b06_5_000 138 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc06_5_000 : BlockCertificate 5 1266 1694 1762 := b06_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref06_5 : BlockCertificate 5 1 1694 6990 :=
  block_append 5 1 1266 1694 5228 1762 pref05_5 bacc06_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert06_5 : PrefixCertificate 1694 2311 5 :=
  block_to_prefix 5 1694 2311 6990 pref06_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow07.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b07_1_000 : Nat := 432128640118806367206731990565346196654058183262341742743385165846050533518917000525147830527281569995920977820199447445517357076014743911993748125496371105324082268860686502564850380783535469699281788765200177903210708145311067105540760149438286448339048802201213069703472968467581116227560671524889154833698206050498720727816657944733579507668830862952909239862395137880747199988630409261309259753184829929492955220606372245097022509589771535182905674240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b07_1_000 : BlockCertificate 1 1694 2312 2470 := by
  apply packed_block_covered 1 1694 2312 2470 1695 p_b07_1_000 190 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc07_1_000 : BlockCertificate 1 1694 2312 2470 := b07_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref07_1 : BlockCertificate 1 1 2312 9404 :=
  block_append 1 1 1694 2312 6934 2470 pref06_1 bacc07_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert07_1 : PrefixCertificate 2312 3134 1 :=
  block_to_prefix 1 2312 3134 9404 pref07_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b07_5_000 : Nat := 1359576925050753454144854270598376199928080963456355813626243864836063509744068281425352233557972426487489154565119973321010428580215172581799535440684625984932932184112889785717060929670192438414853320009401535514525063134220840712130276474359641174854313842598028997727232992688339098886787126077658778138508223919189863421858204177696860894245220536299011709016799216591751760488778075714797958640729482303838914183768446921416492107684459854266375932214702477891920325574912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b07_5_000 : BlockCertificate 5 1694 2312 2587 := by
  apply packed_block_covered 5 1694 2312 2587 1693 p_b07_5_000 199 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc07_5_000 : BlockCertificate 5 1694 2312 2587 := b07_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref07_5 : BlockCertificate 5 1 2312 9577 :=
  block_append 5 1 1694 2312 6990 2587 pref06_5 bacc07_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert07_5 : PrefixCertificate 2312 3134 5 :=
  block_to_prefix 5 2312 3134 9577 pref07_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow08.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b08_1_000 : Nat := 130530904328579488105617186378072820939100608179040613850328388070912545251830758552104644603813114506151726142392914996427461836631666032953465361369686312400356549511393214594093742834127816710446710177868445001369469535202634315929757502999458954374983107955767099423214843623542796833058002884777338085936760747727312131270773708641367617453133512963603273392424700639250929108359428808023507877827173255217405649312514759297603016381407859469640410156918637347457742503174184389954466524970103807295831830074650771873610245903438885156657585231172287371983927724903886565089959007507699427161407823240249234096128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b08_1_000 : BlockCertificate 1 2312 3135 3482 := by
  apply packed_block_covered 1 2312 3135 3482 2311 p_b08_1_000 258 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc08_1_000 : BlockCertificate 1 2312 3135 3482 := b08_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref08_1 : BlockCertificate 1 1 3135 12886 :=
  block_append 1 1 2312 3135 9404 3482 pref07_1 bacc08_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert08_1 : PrefixCertificate 3135 4295 1 :=
  block_to_prefix 1 3135 4295 12886 pref08_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b08_5_000 : Nat := 1350721410589552790015764787653670888408510281032844639742541260009060783257936613956779220498267391212641230187439649656842601698798544058047969276290423824821417381618951417474203382960147138514043765255139542351369432505139732095649615285446428194746233169910613250537649911270415664574938689113302778396796245737004255892582777281365961255001197620669130596026456388805751750888670217971327780636936613423460692422073687200133312963448858212438625613090716494013576961272591113198189494268136141677823830584786594181988978699562844657937174165572878875480721800380255870677712720718301399062020096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b08_5_000 : BlockCertificate 5 2312 3135 3381 := by
  apply packed_block_covered 5 2312 3135 3381 2311 p_b08_5_000 251 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc08_5_000 : BlockCertificate 5 2312 3135 3381 := b08_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref08_5 : BlockCertificate 5 1 3135 12958 :=
  block_append 5 1 2312 3135 9577 3381 pref07_5 bacc08_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert08_5 : PrefixCertificate 3135 4295 5 :=
  block_to_prefix 5 3135 4295 12958 pref08_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow09.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b09_1_000 : Nat := 41664039312203354620626594245818869128891916117132628484179648417200163620346054929848554594707343681710273155254600995898505891988315917648715922303860225863430291772823251275746415548991953815112029099914826658097529217212550095730767667259051910557539283481656175235491022677641907483186331075484155513152548747772115596438318859269256333314262931657053183898379318348268532019124352664909747234600242539449719990730517314451223739152534265258648518222876042777219397025135718205481553470136254485235025452847876815532235960107219262421708588875602488224614372721529140745440074808122206232283220662270929976356468937340493611161579161384856571664592706210174306519332587248909297086095716898851854072443621669608650874939051579576605358095969342079034884464673529082832565145032237153815456070866042905669752959650498560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b09_1_000 : BlockCertificate 1 3135 4296 4802 := by
  apply packed_block_covered 1 3135 4296 4802 3142 p_b09_1_000 343 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc09_1_000 : BlockCertificate 1 3135 4296 4802 := b09_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref09_1 : BlockCertificate 1 1 4296 17688 :=
  block_append 1 1 3135 4296 12886 4802 pref08_1 bacc09_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert09_1 : PrefixCertificate 4296 5896 1 :=
  block_to_prefix 1 4296 5896 17688 pref09_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b09_5_000 : Nat := 46910064340141959888230187393487054545122443653749092689820874993601631157505929151071463718236463654708521526468771897004197792290514019214235791842058305406717050368211331635924109676675121066241993671334812647849881051908183636647586699055251817738270447136587333803112174126198177453057716032942946287770711369395168244694552275400936433499380795372613250531951466158487005663640300086371801042047348408295003587930050931621624041395688365918288605071310822789359816802294251963591614374841768611158394391726096869014485145769033072560307882677781761771442431170397515834999931125525754595826749138985046556283423567645754619034707775159605554572685268182627101301696977649821176130592479205849814819560967707448248100434195565919327763863697369983268114960530956003388308136654175976663574773082206746414040779977030728129959321404416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b09_5_000 : BlockCertificate 5 3135 4296 4886 := by
  apply packed_block_covered 5 3135 4296 4886 3138 p_b09_5_000 349 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc09_5_000 : BlockCertificate 5 3135 4296 4886 := b09_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref09_5 : BlockCertificate 5 1 4296 17844 :=
  block_append 5 1 3135 4296 12958 4886 pref08_5 bacc09_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert09_5 : PrefixCertificate 4296 5896 5 :=
  block_to_prefix 5 4296 5896 17844 pref09_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow10.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b10_1_000 : Nat := 5747569076527092794456943097362102857881128734179045818782672981109757547771249912331335369150376281776777240690889404500208128980496834888986917051176028968991928613407379596028217637176134541726511395329357722605493993625448136705606967763272987202852745408182430390809398737546159671694534600196161031981602948065295160445812802657196412745167545366047755462668122725070707820107990194008602739284883564205600906038918197219374000455989010606977811111697680222838930022998833465256158861980290421943856182044998646744344210851933966260060973236454413715905752215185522135078341674334055879344771120686918401446125022129056568409859965264402633828078169224418204026686422648718326527228637580570958839555902931792520883510705893651569864996836459805521775855664637966643360304890372643977334118196062788737807982853788369589000635069238215401387264831804459091466938373601507767882565496744449376416568660615073157421522349147706172074754829247959429735460881945462955626520617288976880332007865344745366315278288557908683685252271383904309588031773324442907380458170134493852151260798988520260096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_1_000 : BlockCertificate 1 4296 5897 6520 := by
  apply packed_block_covered 1 4296 5897 6520 4299 p_b10_1_000 457 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc10_1_000 : BlockCertificate 1 4296 5897 6520 := b10_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref10_1 : BlockCertificate 1 1 5897 24208 :=
  block_append 1 1 4296 5897 17688 6520 pref09_1 bacc10_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert10_1 : PrefixCertificate 5897 8069 1 :=
  block_to_prefix 1 5897 8069 24208 pref10_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b10_5_000 : Nat := 983635624796973693931410809881542355087558806472040286033223521361052217935283126015583462285311955721057404102238217955308949182893029867199963054194233654346152501901685048658128161869435313327316781589961408946678993218635095050440336571845502249448376459422963565696169524398703846583787863875651704798127594384626640803091263460660890960980793141362736900843974903162240938565911150076603087096892407494938000709002650819514341282293041792469392807596419193661255900257536614907054628156168148737872916103667782787913134047398177104154990754884136590971961031022276347220381544332209901164382678876787960513495183273691319254684091815890629963479367593091064092081729330224069944362378413704368154200969547042757786252582264537267974499622769082434639058787078463992151877269963586321094104011661789403828391102245062568330915467171113736421137977070367778933491811953727874012881478328018457696971956929707528096455549410528996834837550680839017173615556868746729406060124537316359182027492109444012533318454285060022668683546113882027616235163364500809971678246971792811970039080618173720066003683895426602171913904054915595370496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_5_000 : BlockCertificate 5 4296 5897 6756 := by
  apply packed_block_covered 5 4296 5897 6756 4297 p_b10_5_000 473 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc10_5_000 : BlockCertificate 5 4296 5897 6756 := b10_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref10_5 : BlockCertificate 5 1 5897 24600 :=
  block_append 5 1 4296 5897 17844 6756 pref09_5 bacc10_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert10_5 : PrefixCertificate 5897 8069 5 :=
  block_to_prefix 5 5897 8069 24600 pref10_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow11.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b11_1_000 : Nat := 1678510928367506661341540832669817762703548855548361166853468189474349355399878747173531625729585124505730759421172006927236684482812399534884283503122176948291580408256839785562865795011154394644383287607478182650241138437099240411182882733927811496257014636207384375218256713709287431604714872389317277641041260713057328767987895346503400769058087717169080242685476741496314001769576660837750936082944051790134004136599801311821878726279550925751399570757834785169935821865054692349719571837716669649493298666430817720414342705091245520751698325224958602394683776828413447968627716056481342062092024769785005112850681592495546786300846889636453374108578112479384288588428263018441642459386076955446643799090657009027872111553599028133635545848653382770912793882750077423557825575680400348301359385163114720876612531729231122391728527522492521947854046230701299941865694004517333254531284781649699445715186679855666316906867777828453771115712696756479061142478625400683068558961050963534730481730048762026708066798032697155244420844377591067696480433932158384896405239943357737280233093800341787385488733773631117736614375229462205786414935273780381735919668782621308883391410807103583917590764653309851642672764280943966271319220456178380928263402402102755316496768501368676083757599699336025804424963812269980868852051084767310498695018013933014470066915690721193285852213844354585551989967106005113241855915032571332256640182825893381534196480212777053563453440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_1_000 : BlockCertificate 1 5897 8070 9135 := by
  apply packed_block_covered 1 5897 8070 9135 5899 p_b11_1_000 609 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc11_1_000 : BlockCertificate 1 5897 8070 9135 := b11_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref11_1 : BlockCertificate 1 1 8070 33343 :=
  block_append 1 1 5897 8070 24208 9135 pref10_1 bacc11_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert11_1 : PrefixCertificate 8070 11114 1 :=
  block_to_prefix 1 8070 11114 33343 pref11_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b11_5_000 : Nat := 17304135734811725117878900084128457173582010339226285798213925255255653119794310455901675321996713811640610190242424029811946360217106622519081813407938330118164987377713716060581553593248426388244513944723368247825965500391297562452430193320504414386627429623351324641449702545684449574974604011192012616575104007281041669827658828546212350354671146416659952199702653327759537093984433964997776489403885770163597465349777804886579308680398139728531865913000462245605436711155696267530727179312160414032948646355693192232985118054815211996529984411748304605971241053351652398437023525204849688609633220874039605268535774919044110146146769621867936327092732759217965088739288563392239231375632523598772690775668480727784247194746425550295327131649141355788274913447373058361457302139288753887593616569361528613111680628134008359360778021885588211888422958407875986060628787806616558894837847026466028689924221569630982371917293148847587352007866286319419747317618347453144519211867763392170872097753672330590497361520745038974884692745388300612334993286476507349218609825371668568321157866100480847752535846684177760900118123128041136952726878908543658973263803212965178397892213294584696641295828424816945257124608767800113065504102950563938827296497918197507240896694839677218854000637763522440697806898793168194545712689106910423477085397921539954748875101534602207670275191192288489329563216808067768632239247625674040550984431928408538831745385472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_5_000 : BlockCertificate 5 5897 8070 9060 := by
  apply packed_block_covered 5 5897 8070 9060 5897 p_b11_5_000 604 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc11_5_000 : BlockCertificate 5 5897 8070 9060 := b11_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref11_5 : BlockCertificate 5 1 8070 33660 :=
  block_append 5 1 5897 8070 24600 9060 pref10_5 bacc11_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert11_5 : PrefixCertificate 8070 11114 5 :=
  block_to_prefix 5 8070 11114 33660 pref11_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow12.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b12_1_000 : Nat := 162261021816645625693626613942948035478061604161394687450625226806694568909803883282809724822682984021173177637211362180085560451244051006025448770444050503922028965546828270654825737777651283456818997759071166850258564510742522125067287617549638184777566685533197402304249766801031221962648057568035514336415959172998491009114735616701904801891825804696367501883400123316295679435360250462581541145419656030368031932157173489203875983760191463562235564691892522996459463005089609856735099411256935502569285137006720498025667053902132785088750927245955830115153433829529996780310211355206069429751700193717042049722414517784660192247869930343154377712077019792108515178371713172502914957781986707664561258889646472294794750851971671041877951432372021061040104791167142795710329290898831851155113602419850548146258435369176907295311549249630900243156813218396904766592890355475672691386597397096246901476683336082068391332261660310309050318154818387929833395317168360187710700748207018383733779772033132874311972960740949121537708034640112512617369846107792107204935124552237695197657411403377028812005034692695614915932356815590702867990845494477379431142947379736420646125487028204582030917100598316003999032658338421103945446368184959875623235723715768215451069979437406025174040676392944252483686342255387272058540404893205541072770611870512783948503890161096967590156386035201758843741068464700188245112568892641390237061617998446623422969763900047571176254371829589650524436737748376994442377144678817849371780924809936148474190246731834342653954473435487073006736943386971297803742431018336346813407362685215886331927949091175603379715897165978038006126332556858741735797046253143669689994524065682711988617421433952033022649661957835714268584139009851600855154746875616143235053675720867618845265748759065137737351426687122883450042005518952085075532529893847545178910037451787635885977950369345207731392090530321283207774868098600828822680102491067430449211120658820425512672364986728710656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_1_000 : BlockCertificate 1 8070 11115 12497 := by
  apply packed_block_covered 1 8070 11115 12497 8076 p_b12_1_000 830 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc12_1_000 : BlockCertificate 1 8070 11115 12497 := b12_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref12_1 : BlockCertificate 1 1 11115 45840 :=
  block_append 1 1 8070 11115 33343 12497 pref11_1 bacc12_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert12_1 : PrefixCertificate 11115 15280 1 :=
  block_to_prefix 1 11115 15280 45840 pref12_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b12_5_000 : Nat := 118977056318284013394794531368438475534954797769673614467646417420530369327798665302864759601050339611272307674429432791146918696937361776175355550856082902440539281312751508476778200459013168350086769328479480209173807580086851465321491598162319228228852626240232460471889393913314223256734359280511156753070500226432538128439121176228592703224980980424848121898757554294824790010673148184152761972726258226625929332956711784109933239093149654820929321635225009658215834270186516299661396180424899155936208266998131398942817628671419526257774536236426938224930948817657997889673710355302529519092823881624759406187484670155568546419641692218775045842125476154557674030120250493704715204655863215801560298715183485248793893142034606489107681926800319410095414036033904155647821784054316357550863117089090998867270436878725465027503793144630787625074770980131377964443218443580493628409734778968278522753762690693098017805422059490163242620327590214908439770393214334045230370820026665866706881884281846069657123096676407633583431545485418769836640572848926053984572982293037280123438581081904823822518741425947269015928821700056496917813389594692254618784184100485113182400015371501183124571780157656581899798257189824828371700519556383403250736515226041992934214505421454577993901049671930425046579696873141023821006818332781532359411169159531715718472426750384104778886106224213725945840533751235829461300099692758778304691816522645706559209144065423518887585082955375279540328168861738226180996028531242925118564252045553662616231464379917185846484640458673275303121663221119485920480717096269366008397731441033836645005753887471430107264621441069879472295634424995972289444307022990451520322508876113783568327649690660901213391029305055887456688257216289499286480469069804284874963666358307051093662299989396942602492536791230073186144289580418275039442768767041777421811543719956047372156911733550758144129074307009603985536437875928125514677294955169917066412116119681876776494071399443884632897893892352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_5_000 : BlockCertificate 5 8070 11115 12582 := by
  apply packed_block_covered 5 8070 11115 12582 8071 p_b12_5_000 835 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc12_5_000 : BlockCertificate 5 8070 11115 12582 := b12_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref12_5 : BlockCertificate 5 1 11115 46242 :=
  block_append 5 1 8070 11115 33660 12582 pref11_5 bacc12_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert12_5 : PrefixCertificate 11115 15280 5 :=
  block_to_prefix 5 11115 15280 46242 pref12_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow13.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b13_1_000 : Nat := 10030859143832808025529073158014121865454398859058352434314311071675731514742952004175007781122370644442973504318070628486393887682166775357531029993055488808591647789071486352406161788129636025736152568244868524167402022838147447991471895527161213907906935452017530149572764865358612473667346451897807926486378031292395354671719080992063221171541911152426610100598534690788847312264197364487197166022552840650852211157169075376510275677339925161269676110557452446328032315936854030357115518595905027866819921548713825789673723600381993994571979976379195196609810309639847194898909134872160396940832151013707633709170685521553216774244675122872271142087250845137265291386501082877511268479600349344545983509787406596567607170420820315632680617891128836203293165878298631869707278244174674607887558647001547061548321220108442545972055901229172927142728474507248118208468528181623072786934634784579387591931883690358489289590809598890772193631393307397087744734709978149150914804860113264373493227681680284982300690910693091561104857438753209905554169013918630094526081836791229680979762411827720543468964214331272241395831705645114877462099794367109783187947067548199856810628484540442002710539770360107883435044835638716398457324895084880375393318098443382671984027055782898033324996721180770608129907357190414326475623659968049499147650073343835729376836939912183432740098801500633685628570632013156772933217685306111987833213923094736883776064876821913334573633631919127867914218546637204285445067231560213654404070851734155058338975321766815733730979217552263400874733495303114133647130055410259867843159643469206413403155650350993398372213988876674988351439798631210243463288154636064445998562437479166019096433235174022809467960950789415369004383421646454253475074006331063045309526539761661419447690637186979702096991078834582936108843022189631596367377976279987333960618160375821843688587331812566646180539329085173416032674423368486102886374633349030477458483938927336839333572748101972251182748294240499943982674361503065277945665900648161372190623798428978945265483940523009964093916962022308406049073484973969518957564754362815827476965019234591784236589909740326801582833849331216352533059338962482315738358912918458760010953569498680199476904048946340491386230294547332695555122178983301704594097055555400317724734613972842231713820393978212909615181716679302654961555022209827480160319640129406163896030355100413201421483595101925365870187596777310026898231343074269101760578956348596280013737107266953738377849688467252032230833910248496713721232568341356227271617085395370670595326198854417736525481034138151047110679387362333028540917643019008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_1_000 : BlockCertificate 1 11115 15281 17680 := by
  apply packed_block_covered 1 11115 15281 17680 11115 p_b13_1_000 1105 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc13_1_000 : BlockCertificate 1 11115 15281 17680 := b13_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref13_1 : BlockCertificate 1 1 15281 63520 :=
  block_append 1 1 11115 15281 45840 17680 pref12_1 bacc13_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert13_1 : PrefixCertificate 15281 21173 1 :=
  block_to_prefix 1 15281 21173 63520 pref13_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b13_5_000 : Nat := 128827187732373525049206889743085763972976906783403700529790389775975150260270248745736988746750872394009957131634653262562359638614243306132478118380780928094549550674076952079037016530558728959937407921517337491046618249586974582914572294096410459087914535436184521996263758393521221940431289496712913659087663768108234609811374562426440801721263216032477877700191439643603676966674466468028095304374115025113945183829210728398244833285460326376092472220046133341855532809641280739418316376354783134268066455241188387058557040663934157772766002833066401384520701397990216378626116971123667611133084706320085531717985923573115646621753699424119173597807380398342501676801979799611456843114462962221556697679251159770730242191386365194491407514381448384164784797410096670608163036747767367123748738205959417503227237952157950854818424992536439006650744932941894738287224760428669834861643739906409806298133793573584289168645488574429308237139156244762330213223035621890513520585079135000192464741598298072443244574808397556066762831060452066695864929628285063433559993404955883349076544996264908428481745245766885131411924563005137674036172429951814132105917863352601460388776884328876050465421333811329427266352203760292909884802038656533563391081463735139396696257736015617760947047740825997009582057439151795482580442541209758231205081418997777650797051087707269123430336492287783428942053975735151005919748464552627097963318787288515768000806566269712087441932322089617201133032359074941509488090146247560436926390408908244513454607609576856569974538921909118034280575768788030007956966147724188064737342555174702976928209207587792124053105928295065869462459661163471692773728550011555548508192690046079128107175352984599221531441228901704284408002631655871554682873291539978492213242509089989661694827130412295131056211966598830949902955531413378955009088988022822776367441840822859028308949378257304911763253090396053984291787893285887230061829625133479105430672759455102953051988429285034369845819080912316205043763485268135886382124005281877061163345851677988047979356063714092621704874320575900979370564903793568361797399585487607792843097367789853701021507501965314839406060382362991604143063976264997797508561083625052693569477443054442223644587765326275315578406384881635210532878773629799108830258309844765603836985035981248640216816984412634360568644060926081040423360555137715683064044581243396523854003436897361872152019552992298908662993592838344839737684010152860788668320488888221455659569617189691121324860646311441253641063838128091402516450453713122814697738230239844387806157789074324829937582736603126666282135513720444748153079066129072514203904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_5_000 : BlockCertificate 5 11115 15281 17744 := by
  apply packed_block_covered 5 11115 15281 17744 11115 p_b13_5_000 1109 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc13_5_000 : BlockCertificate 5 11115 15281 17744 := b13_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref13_5 : BlockCertificate 5 1 15281 63986 :=
  block_append 5 1 11115 15281 46242 17744 pref12_5 bacc13_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert13_5 : PrefixCertificate 15281 21173 5 :=
  block_to_prefix 5 15281 21173 63986 pref13_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow14.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b14_1_000 : Nat := 8570139714259263533557344326378629580547114697628089119989673905011762912119536795265588993262626883988913623295149172534469951028185562896396968751528301558663505986155909695860927795539226620852690888637662157859876471952161716856073991771346385035161651280626196205750985916368007320752966338588755161077628470165736875740077450702806708120747387572188821420280005614959096524293662346528533012552613413163845430728496745008522119822090326846614278782031062769904185722280233369887617161422142171172470266986156589603188172119709121026586915745994661556259081001218680230533476587380840679868534827499972338016349144191815992864637326349851819599949434394202702902170605571127183946819611572893876332326445312386433587387189940710089622379971103782292660093631614631996863158164844806775040021685822182484368809080568915059739906585099798469158048830783245959015831851060187883480173412414989770307035233982762495179732404238867787603239931305960415834280526465216774425434581408741532720766901249383887454424111184822914689347331041323543928921346486364418069789137139203431407155513050120702063847208078230326562225501706116951361097413860161513125210096413068855735314563202446898181467878637514789235836312078803322436120506297636623755413795827265572016396999576503028000020306768913084057186507059143913652216199865951920999266024984025424333028719606372414005959212954670607743844333299442224048451304791473094205313164635994976709738845713265182181554570694992549728151653554921130190400709905629783901980156538410131603134034258244271435427432863486472098511920000612385739731580586021017721440106277694888918463211897183596488862144833271667330386518541004538086015218367862132825012060898415195660656001726771485894753142119440656196591012659853431144979937889315074997210530811864891183961797176434425699945062794512242431228007441963076641567410723933139764654805985249748832505943693019837706516548236884770767786562573114916323920996361760498219919596547010046513733450773188152174273529843614141014958225078756492142485731988731236461947411962209096069167433830552331988721476401226869667805838594101727105018416557998866188811772687502043545750207199725364487919150591665640730127085824292922127377131283873746179013589023684716964061583178574827612044016262794973345422982287324993252232599886269911657964133902219371531368774088047765928441719744250344171886771495583240532789377351572317043472281820735509550712954930254125239128015844838442673621872986709525313956998506608081885027184306685148648315366578011533930092516935053481824712034419859505493846693135621098535100702808869784542748468500934402142730855475016025609181691096412772433230610886093003328332765769771788063334225022332916790668188006827086104580886811808794464053997217889265038556732716388534445812707925662138318227122513147855709002382817598977465199565344397833377619715502570049618882577179036585740184013982352238115418681510055199345735478104994797247558366139628699884444766528802819832619740103004571184499885228938872525993204235551752406930537816938885873200112470223717479287098209238022120109558462921161883997182571274940227607205721214483106256030321681465499805251545105035647809365493329190720336205041536806828296093027213679386087144469752255855667364836466308559049821651609773026371139753664572031595500386146811565465740090359005501786052677233068564594807816124823701973907158580341686554435917866880648310761161871987829081954748861410847239325817524901319617426217473132516824245187156357739296629957774834402798695629214000545193975742700616861011219171608088451080036190464986781740946497988845696943531642273626420400817790203501783703225856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_1_000 : BlockCertificate 1 15281 21174 24352 := by
  apply packed_block_covered 1 15281 21174 24352 15284 p_b14_1_000 1522 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc14_1_000 : BlockCertificate 1 15281 21174 24352 := b14_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref14_1 : BlockCertificate 1 1 21174 87872 :=
  block_append 1 1 15281 21174 63520 24352 pref13_1 bacc14_1_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert14_1 : PrefixCertificate 21174 29290 1 :=
  block_to_prefix 1 21174 29290 87872 pref14_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b14_5_000 : Nat := 20217514878970002666128851369031022141068621872874442323156246185641426142634585074991286741162911824883046089390296392339688269855377360847147879940645681590021095130272958215363552377364930884573323218515886287442171275376929946177519962168772153127625194641717047109291469314271160752677692496071103440192097959533144054598031259335915696668018914407542616998106381451855058211119507234062457533042211558481258512165746213870946168555752730768162529855873349221556545862984660152574700026029181091733045396818604580542327494929121748789278167092374030061080236528621213428886821523650181096177221735454993023878701154349940552557273768894329344490055449845112915961929365239050779862423315924223521012261821306458806971150259461665339886564850282516441601179945967039276573499535795329588414746986157585304682570835677949965939026292099548426074024196210787086823183731927001418380233263047649541310210518685048347270475537418814058033246505134543093081176441953502669104630682959042049505454844804319148924955563634385157650549505686265712125411088818087661048122114334522535739190282187836024022387672099524817576827982257180318993835705669684498598362783603584506601615963002967901009730505063472411915508761174752692442525615903120290414906224867542727735891625924693353012225726186777476676720288139273333916858629046760621836767470866659595315406877664437166174107135358054812505163192964776959038442325224255554951775736489542003507554812387367102117894694721873446667078880401929482075432778763476618366635788279995744745992444011253829640616408840069915923524680765098074490243055980680678552667443819097943448829513424884908949600547407493104828892694335750087738519770608395053638155380101228709777543510125614963634944375754624692586806144362071165615181139190492963372409468106923248523808422994075680865092586894436364995479827726960690142860617526715605143241932981998759321650185900337188084717766221747505526798638920010194280432313698394210747306075428338047438111776893909062468684887367774036034023349813613882447558998737034009599245618294339730019924264550917365060857028222175969949735480325586134540306014569111284192005671647791495754571460418437161864852369529972903464082568618430775023416685338316662732596410219347318185580850488764271604304254636165839159084184124188519366772025262992793488566862235875146616498874038450053157313178753598497591839846553840947170457220446599467037949639666325054810589966271795774908203150528215205904011686295875360386366226495917301066385953969631211764020213779611081469026616120158374482747204771172157567926636796170348359595878267951704799367886595492487893854190915301253900440968923011368340257089237329917491012501720196844673114795454819582677769946703766939585474064039198123159169521970442786900624910600437827733377628642281740842108353594146130202076715732869698618826137954541059289765786378208543225774195585228548010651417580515537537171033359021023110640482586969286760361842676414577020992033220956926450648710642009014226992619856709374438966969636283930419197970989990446296312141578887257506080962973112990585283610504087539159776709419523889820161852745324809949792780228316364885699331073443209735569817865228401288338816102425818088038446162575579904845904818037114298960679699235316233310509201587032454743777050452670103214479740368516532371113211080012319833364022808106462006021393946297137424955869455259823545459029049623698471489876445650061988228285723566734414130311350029708374410217079671127090409773392386553230965861191943925078403522122117921251362934052324173477185963982375290913187545461649868841275873469569886256317267579266450496226400070495958728960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_5_000 : BlockCertificate 5 15281 21174 24352 := by
  apply packed_block_covered 5 15281 21174 24352 15280 p_b14_5_000 1522 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc14_5_000 : BlockCertificate 5 15281 21174 24352 := b14_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref14_5 : BlockCertificate 5 1 21174 88338 :=
  block_append 5 1 15281 21174 63986 24352 pref13_5 bacc14_5_000 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert14_5 : PrefixCertificate 21174 29290 5 :=
  block_to_prefix 5 21174 29290 88338 pref14_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow15.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b15_1_000 : Nat := 8755803666162725414313367566273169504331860028644290038295560922849393318981605253491559130812810906212116987260167178839782575179215386211406081389460623684458992724997936715721903426070023154444676652094696328613362945173631196854904508676992471365377900219373492665313867961230368276299000014535603498996361752344501525386529877161314700983300876187797553119210037591052991820394370772892362687235039615485527453678112353969697120941693263380887846948208908549578735489131055829060817249427746099323100707143250496035818761460261101022139918611393185137006579292327331202955395056363827731166637816117601255367046004815064090829255803710753453096829590833211381879899484083692933756677176278801462522795020047208555070496037486092656094687492756214402373034616443736963239676588711870437237541377758131652413400457598701427659567573308662536793026623922481155411047697351205626933078848257046092256303163223705044134232773471698421281041741212610704858590901355113795984928133214261992526788886020340876639646134591287285439910118942719773366899181579532476469690064346789164598314031989987062853613889506858468504575354793149713851103490367296886246222933784398242461392021557166840418495825334386597903578617576710436108935355767275976073797422308797358069988931472589683962014301594471342807280675138775893016228186766098530003922026256862446521289153841952073449268957743616498986781975813336759895985831860139539343145812311285662859822186017920281632698989641847270452882668298500301795778723999417970705782248543975317747570014424713354287327558727188750451396157739567034968758526327158103583663103863904733336051574433418587642584200191135049978387114500760590491878318625292507679463913417518692052924299969735290635123396076439995320742525637978844830907097660094529315143791445565237714716525363170990947260916261108666811668784687767843246078761253419457489251802443653275013140665723624462634458924436036404765159135320962950224635109417726146921223428367367865933032042978174285585894827077274943552241606878535201670357676064435926431577934615469943081801865236745201403907923855562551989067693183037161355420670968627574697417545451564769641915699209224942691976455079098341761635893037263026433411173919012719564233466484023709268610967713696917813863345290827615715948851056099050592776437895619036113742518902844566738317698549361023412315948766616858047243737935401153170610983069683223248862727897278680789893304153883489752266163105247412795990369435347188781818712716055848248177219067483132924180985350248881808945716393674666329504540966247241293187391921220302085759611063128175227812135405551425759737837207801998842325866961145314001940175512259403481285213314987111865816178240417016838428087985032614078802448733942824668714305213635900831463219347613101724497366905016021944185724274831883575241169083041246851595331277177805643224788424323251170191897410328543372916730790407035024766194392755020430656160003104617212645576112575656466894960287976854993890924546620257259479373881953861210389278681984310417849186278269976686221395240619200724672533976083357953459763659920401386313739077838798784118937068877857115727744262095421166757311826642466690399711111979620861890765145772956375561320825181726386136914913481784680780943160444144299037969196640854653001778355047086200078814917698079264722616152305460711421609319854221631847457549850490688434831978389800989911387210415243949811726424082092046128680972013037246584656318638199931436958133766197820152517833876620182874039208371359716272697045223474765909891575836224680888542054528407637316327791988013256359915015654922188078757794889694431695469575633152747776663245543605917611719014749643752454989935224756798389472904537413357025441006486201123040770045944048148556427304438995113176720994500917759432902449044712941762181074888515122587211938991836018283638738602018741855874577359856238326817907982788902398828843833420503406403662897461421529720370709487146203995375186562508626275382096046571475398277184258751888716452866249350871170151852197065861145264695113371771406894513325988009120532493570239272230333792438014112342146884651361554346303502946682692073518049992358788274869362902541802956400100791064215709457349971906963725291155552722698229279054891363794869476357804242989196622442865684147964985560410729026697646599815125066740765402746274386521684753666157465974050099947664926477085458518526194321939259524488808751403753519606151261923199955847764847735032708940649609953503069921446153299669436635454395842020179034182568384807944776943764078503010430743335173215160992864806517661311958902162557509359699083935598639469479138370528602558813121067891756365311509042677331476605803294050078063404580707460079076921828945785513345885264797110681607132838573883981890134901921170062761422881792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_1_000 : BlockCertificate 1 21174 29215 33829 := by
  apply packed_block_covered 1 21174 29215 33829 21174 p_b15_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc15_1_000 : BlockCertificate 1 21174 29215 33829 := b15_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b15_1_001 : Nat := 261681148636214715645556589358972628107520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_1_001 : BlockCertificate 1 29215 29291 306 := by
  apply packed_block_covered 1 29215 29291 306 29214 p_b15_1_001 18 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc15_1_001 : BlockCertificate 1 21174 29291 34135 :=
  block_append 1 21174 29215 29291 33829 306 bacc15_1_000 b15_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref15_1 : BlockCertificate 1 1 29291 122007 :=
  block_append 1 1 21174 29291 87872 34135 pref14_1 bacc15_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert15_1 : PrefixCertificate 29291 40669 1 :=
  block_to_prefix 1 29291 40669 122007 pref15_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b15_5_000 : Nat := 354308396958211616279979594639241875284266480498636790581703898570202589263190528240209876685009624094538684338262514312559133502305573909520207330303467903972454981959863607406671868471758987517818893048822871609364785021331802599356718660835300366198024947242240144091106417330957543459331123100206002987163345950169620157418215406611803949264258357873116801287715819757564304847125319610401817961440164476223613328831710312313532718949146665189945607904677641346692967934189591852864176224533945240870226724465788355987635252613164001753246920525091683740686444604931574345863047459631452186461189654828248285285033299362292961440343125701566392184099151607858436495514640448535008627181260966310569360720741395455176204744716835070210380156535126751074410207250512182253465592788561219465171429887493276424880627004029484399737123522342527891602896451314936766838521735703080653703702201056773610956626222469058180664245445117883792699693594342762835253211245851813128707736406883795363088357862022931422205174373895751429915844851896080081959321929066183076214609121468576865360040666128310186073354645904900904124486772149350411616038040608477903797379893897481808440108201222498129773967703262426010387122554562177247884378842209602713857892198486437548327425060528618852378620069278834652446448576956887280754178528460699323501664537982359078374331999161968594428048476812668847269868337981196682107481551005489595357336221681654067999197119079146342486072490086932811093301898856303552941865552723021488851494999769161045020189010048870241923651016829836526527258573358183594410810400844487766332942736004000403978493936180038414329016718436404586360657208916475572058678059555633160780891759025176051591843782723779992272694479268665299142991153616554332030411492485524818352517777169495320121407194230236742345925853644133615522118099870881666475819501244516142083097230318528959025107620644311317868517541923133741988245949099944284058698525967311030787965671960127877377010518675591722382236002443393504446510160141111320404222293378573468167110260375072651202058350104104681428687876481308517918371765735358934831843028580505791862613690544692337114642542330364432795177677732095293100397313612547744295405223851085571596763145338420500970440372610797746806188322051280443841926651918830262101725505896791646657442761712433997806783215054042995555358812311745278047897960802555116211680191415698904979135889519343126102166284494760738298700172174156360856943910875928354195892240649028391597291434135000602124896956563789249452534266461347397226816636034972990537674274756095926388427934905184360411604051230692115661118384699943725921857063077908331807536746488737095361589749419237466146909311733893738352076423095512136271070983754634650964301582706186146227429351855513640377620571620483980298658196244621115762554641760715100878168494505027471030276270223525899812664041848548720707011099886250863314233406162760172141575328023577930901939699488210946482200682794907673627764054141218573207793758127052597969529014516084044761000050133779051902631346120732117131734094061139286825927223123747618977914421695656762466324287050074498383018550520814220355422313356371670973478167709762292908963453981295739096210078754035358891327406540791697301223208692333064465663674034390920273367091614483363324591632335887383114482810960703473785303770607925217711000631706607213936918101035308304628682711607891076583498518004471642052054970147399591397651835417895314894320366245570410013318073594597525944392015443804644509996735827970808151809270909402250733396760725162745527557377520843997774600648561557098291521644603207359764376072447865778158565495256078766849965155471165693382205382974991128424985266126143130671742533532147181046699482907151852035500359090164846043087913977596720253629532078830566206900786733972926964307520127055010349990060092663206862029009565432546369213283270413984135690875642977683388205430344291241370504306378296787939417056081893342163250750953985918514804502314615114424269536156636258027270870847793021570505104335863733010984116366936381642724643853947600798315147819510626096641279779507447277468668958696340828922506637204155241613193409376804717427096442619260928652198958533221262760738572687469110829682741348792545301108147339279454267744493322939056634077577814721565022075340307327137219027948102973015981504145142840436196358935324622967195449284000569853189055789121084956268399796763905410492457943063025487510773788793770971809173088928063724122880617823037735654714130502092309586931829852004943165849005321356424837699935982182218456225741446025881733102751562189740489691652874166814903557842980601469953645948493463483793585431598325702056416907922682372248490006429395755718638581185019949653041361292120588646587166708813812822303667324228250895104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_5_000 : BlockCertificate 5 21174 29081 33824 := by
  apply packed_block_covered 5 21174 29081 33824 21178 p_b15_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc15_5_000 : BlockCertificate 5 21174 29081 33824 := b15_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b15_5_001 : Nat := 18419942372506818002541412408956470846403167540003005448252265555360007110648801362562672252103466262988032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_5_001 : BlockCertificate 5 29081 29291 765 := by
  apply packed_block_covered 5 29081 29291 765 29080 p_b15_5_001 45 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc15_5_001 : BlockCertificate 5 21174 29291 34589 :=
  block_append 5 21174 29081 29291 33824 765 bacc15_5_000 b15_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref15_5 : BlockCertificate 5 1 29291 122927 :=
  block_append 5 1 21174 29291 88338 34589 pref14_5 bacc15_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert15_5 : PrefixCertificate 29291 40669 5 :=
  block_to_prefix 5 29291 40669 122927 pref15_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow16.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b16_1_000 : Nat := 472260017459096901229646916419972259932915960378227997321864376082866940845371307519893005994944096187629310410112019649486918763398142560401349600492998587378036707231163883972652923368973413066128409695191975467268049623980639611921192134104140512735625161743472921186044313741531737019052204266969884041242813284621858739508304450993700323888947139821144337568835811397342920905112865485614998857490588790167346582384569697451095701379306398277331889654462292407357628889738194706682789085185269319018883164281016082267629278048202538211122464418054510474647425330190365684633370135018895322447001907911338215074495327362248201966595332286761500137401081972080425800242413485791280925566346440553555579158421339380475752040194480224856675941770536272740664328406584319288516375394052000082721051753276925680581180403356859400870229206336357820262811072275038700843981944257319383044455366243610449796645353155548584005721585674121673627402474897514626483767824330885306806446236811857810269899014827217134487739761251276532163415384394618133263882422364422634345833118301382248408125185574922648211250582912795580251679912301011564044235369577039637769126642936035085079731398099986755381602870509110437504855925179517149795786048864608191033382232317990718825557757404859836191296734167592489342399684082131151713571337369367539632261283628724019303414632724676101089114540588153765076282385497825398575425004617793940514974480059024400931905045293406801342331614674175403457349853278072864159394693665180850775621523266681145796887107237029709875418831182546361744434477331980012191621309965621784510313060894883610319398653556473345763209684152015936538917029047840712994131856178425646473337060400046008206856133114776649323191899411191125220464664903721611472278786420421724612762791292075136673458432177648332611586317071187979639893458150392442332170297165074086044020492936623874484321089327906473272299355676584411678094509782736003052448648964207002294980955945089926848068404530060508963224751817059935095917529090996404519979362199344228332518756106992075199073492777692481940226033506480615424835187723090254272399573247640343063555393405795131151952238711607838051183439017096486261841180949074813701380302756920023471653586191378473757425824112359313935867531860838520916247820915639390401126902512016716544594593868391569454938295742139182066624231522223176027341604911424591414309890955773407661707502345136436488120650913500945270511905559257376781997586727576555684990030258205260448796981319163458840162617821728359559769575312349036439083392558986983002843033401568157393526303139584399982292694773501735888314698005356947369891565109611439396127300792145086723463154277436281889979100015941329879904175595600446834684553419401021376699799683731946548171291219278115949129748741231716563902729001695134770615436431129855476250601914826554935969661649233885394902956303091706883326602115198036486091582839924824059024237850883197113015561612551090912636538434315711050603442709603260279232742638450678032301407852062031208452038304137204538275236368098597248697573254380662287510270118198062720843576079039264597890994642201822890489323965210446164802964830044913582175137189906358958077977771032594028306212571047195133480738129622867533932747146174134656654499693288817229820997620266875460682096922853939300877442137395537739813127049642941656843692976320997411100893060637649078112172201040551074158835226348755533635136413928049361230436580318135858687332331494049331867451951580513690102004153693434312553589350090155970343198630730345035030794219932186532572010263362375401419498247086602988274713271665821105915767446494775477530989185531221896345471874787892608047447613665320676863205136028473817366534649461351267111810202299602112422582855781818598733122395543164312429599562686099537369537323392391312141892308480563447373718450426051605566578601222971961394457692043233670979663988045020500866416121935451739368168704624206682344572897280883583956764462726686997464419192774498093184121391577305532765703278208863676920140860134988453696755698346545864715214769945419704040933906664403288095998358989298672538160955648310207475506959073816900603219427650489823018097299673241823028605920321100610716476227805793576702478563772771772558058730236379926727297602559361590439719822819517115206439842473038551677647993950081799503219384284831884608799360159264117585789400277220188941997851551825889248414387036879232125535344583983712440674643250275322949274273362574287025867822722708651787430721136329796755337778121025867279872961054649069723741880336545493318672245489525896850397513102657062496072760930677436033362290357515945256550796186898862416842541300842396746161656648203697316927773922828690135792450929898625182978328140567732432891569981839371099917792117203849641984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_1_000 : BlockCertificate 1 29291 37341 34000 := by
  apply packed_block_covered 1 29291 37341 34000 29291 p_b16_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc16_1_000 : BlockCertificate 1 29291 37341 34000 := b16_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b16_1_001 : Nat := 218222560334126594990201761025443022212358288964419564885709009708907962676808789459242166929087670281547625973347985474568487916470674364708790836671615618364441569005646803981690188964252505786205253076949911520711004034876486636625520459469454555186871820482326120841114102240014125795076045870091033592331006628127455594780781975881268775169794382815433631127723762492089319415527678217631583329229623547589448044561849631346135649683750163299099596003400095952964522808365193138491216436799672409210855677141945714971409775632179346457241308993841421681642766860723766214368119267556135084608613662270183547086913253594095119196795025327013266309699295279122327497084122107420289863621851079917421211053734410394687649897842402615599057183381216077585184475769518488662090523832273735046552268515785248160315421850607972468589446960976084991669269601730147140453449102542963024414267904583733116304569589886097544852675342137212029934831248928465970234923858808170056092025816589594126564484933425148597620888744982742284551119810032743793777123166113698232235029062988157769823757894785306622539203837554723808175505099947613936129725642918135196878538455507606951014841570508934408127289598756645566884764545707284334497465055232664644609812858888298015292140732805741771980902137344969616697231784634749202262729471124274406540700714467609833364558223180320128577544951208836801146617571334260370559511244562899101072779364885691037997975736136445242328113119678407995363491294820307102904007278152942825101955911270743663520015929366477190990774903704581516333218486696969030365700396826826512191840791913249438776460134397525853625273601794083124825053696451626102287552862032801224448888764272968256474565919669542749127131976682162213622639048379149810864352776853559921941422940941813211680044350942301300000232475011504707855458341675358447144112364913579853483006202946111334497442863719892910848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_1_001 : BlockCertificate 1 37341 40670 13515 := by
  apply packed_block_covered 1 37341 40670 13515 37340 p_b16_1_001 795 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc16_1_001 : BlockCertificate 1 29291 40670 47515 :=
  block_append 1 29291 37341 40670 34000 13515 bacc16_1_000 b16_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref16_1 : BlockCertificate 1 1 40670 169522 :=
  block_append 1 1 29291 40670 122007 47515 pref15_1 bacc16_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert16_1 : PrefixCertificate 40670 56507 1 :=
  block_to_prefix 1 40670 56507 169522 pref16_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b16_5_000 : Nat := 119799985682247895838827885054524515723009427557882228729053513309215460628372703300884180836590691351053650586040025561139095788922528727116730639388237257477613243446832152281177673809736550754239465984110597666502400757890710367355734341721242664658021779778301025906017814136403209575513562313156859655947051419962475795031233252259266257647016957598526670085555617400338864153552216714273265060692619250958577924373023003293809639359576023329663486096577010070314287203732093640894899677979297880089774765243710838710969670889008947028645360057769772695076002654715399005662829495773886935818882473593101678783643288437107237696271264008717202094271494431430209293503856290394542825597225133551972250852159026775351152415863796946513912167673612536042756690062694712521497680548091819801253935071863555775330201564655858011456392499131718676820056353366341349570720972695023125964205495781951987458595673165996579881338365258404555364531517141220937831042776149398386495195934415499754457898478873141300873139331094747199654444576407915417916906494494897106556896919552039342615016285129074104150312767878913220961657738030549170129135578444218932024547115015522335174621053464083993416540010549510613488339109268219607394895192477999420462287453528420264796707880881057383882789519936458688464515424031916226074224414694408290600344628719221770441919159404748828858885416590084825603710442385786093768650710637066157357524531062392676018718043922395294116357908423670203096234071001721530530939799425116558734619577713877952382036854026913560612837922555977347586313678703886870261216589561697992173753967056246037791880898359264637124621827229505601296596227166497664636388876334402378478984932247471363119060916705986979241143696967695426199093427773062502639191117786338400484449282040633449065308491906120332130843220710357903110924969531469546213191560227229978655843271648306616334606500845602087456555703526256140479970791081645823691947971791746835793235912883313444985172493711677442084322540126673741044295252931922012321855223677829028889693975797636215611241596359577261366742695535781144327223997866007678004456341256565494630245967311547846177076599553799702362986730649498692681479716974558629376604239351261827958290463414337912635428248933920362788309772800015564534161384064067315836019688137491571766003515172596165388935290781008689112072385720054229161975017025538969583385332089112559174114231968067919834384077043824755655793917111019018974122429581295729948850656303261566292143382379140289100552216357743752034973479259649505851663021890833436944499301034073955104814851401347605963702062034235096292148455456644457784164368488476318329540081438942185107274809829360172812265376083366480608700810577022946481994604090731275212241214462783475032807679345518017330389425092486984792028857674787884091912062007336445642496954963313252543560458710778096636495615306136965240404372561969670907125890560042704529470698477418059625534107447615207180724822618458006351717803059968333440562383352826118461783017190982745636582704902416182505095426574013603855546901915730522130706175771855328265474495438889850778485835500934818761510868999805863476556731088153163430757425159523628957030965896547078730219174453925772087445743807727032630949487583860887627860380776194119757176572304583357370190640248144894273105455267725957836263218788865066511298278974083882225542060070091270780885498738189100804336248005256258364670602531731200326543379371406639762143727380056334609967598778588858805380219089404164885214070844413641897049448817315200360302023760195053130002426692370170950904806231867986652105854803150863017608416832588407869856927942094895395529518628316451940608504376577709152661423006842840193910206950879215074861668247608899913876375733874132510343189517655664853310706601338932936820710329183390703369114218595129760451738330847221219867907167820454245663406277376399547868448883205947663564700428839466719386595418786837831900769483488170092721770279239755168106316849521891447572255063697029146944089288829784788430012843418245160955101503466241401880965249340471114060812916724739755396474984960296324639111714880461767694175778830723372359662287391889034124578272126301289370933509567599187474199098539251704733925420932961575424604495686040124080673081754612223764664034313723111594404113481341221960745796969446300410074726932007146234631718177028617436900698024990033733430799093949112094885723700930841023690129072804567035465443656722432296408275502404856573951561815080110684402065153207082601610761666102299826811255258820741432160281560965835835711570750307374814220024229911799404390914092177278077184643208159564844357265484424238431538685254767290944966658079027073040279457052168307728864849877177023117816296803624836322849456895631759882750161723281216111360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_5_000 : BlockCertificate 5 29291 37452 34000 := by
  apply packed_block_covered 5 29291 37452 34000 29291 p_b16_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc16_5_000 : BlockCertificate 5 29291 37452 34000 := b16_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b16_5_001 : Nat := 57649560793376470760303562982341792251822946017199718087233682150076647035976418150125328337482100741572635428940911934617164417575787711159387404557580123057865831066515557231602968519504697231416085583338774335648383724003640410216903349283145749096986664959606671444954410748655704559285224491376777953983082041415715247873597438910781035597249833811816522673331853835890119639621588364118648363177722898643932828312520435064595833015023124977864936864657203149864847483623506541937239070653352561160714289318480706811636226237214052821748087194822293848169017116417510785673600907613924068891323644359195536120217902257772488378941512200288231105758102174430949967575027907787348277614039239464437468597179826652292715328608905382495485756872997012993728008382171170569919902037028351728766027230756215685015998013000168757590317022898974056680563027723377632344460072728641965318139832051677525506985784156284445498780586385969434372485074133445358806738914584339566275536744628400069566420634209718754542543281069538106472260469215153332526490247073247650146485320681640104511584763396681505889704885070127381442025973879499762681243158540616019156075926297029863706204723492779541051942801300396340964814089816837959910803924919326493651636768869339522590208516746575749403397721797942587869030710635705671243180125284851716747777836896623661926139694641147532615806056177519725652455038828320707556468502644163598901321642784687780649741970342408188743834006493927435761651601130573973710096206209564083510857817270673957203047498511313080432229796007439809603452260791844523158298882389230482726264933800613855960891975856843881140870959081269626806582885214752088941733572027801609188360188420019532780572462988929580525547408940215717088422653404516135575014532550148822206404655265678446123916596533767142288185060579778500526588502401049551487094475047999146642261902924972288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_5_001 : BlockCertificate 5 37452 40670 13345 := by
  apply packed_block_covered 5 37452 40670 13345 37451 p_b16_5_001 785 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc16_5_001 : BlockCertificate 5 29291 40670 47345 :=
  block_append 5 29291 37452 40670 34000 13345 bacc16_5_000 b16_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref16_5 : BlockCertificate 5 1 40670 170272 :=
  block_append 5 1 29291 40670 122927 47345 pref15_5 bacc16_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert16_5 : PrefixCertificate 40670 56507 5 :=
  block_to_prefix 5 40670 56507 170272 pref16_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow17.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b17_1_000 : Nat := 118412361988970818569238552754782590837970009634151523235938979460658948436932591915389479465651642198456653260156152999408796846809210243769107328546287231080773438008355909636839007925810038058007320736047956076852002983666615628374392809373746500075775309475757762765551032534755460221355815849015104691976507323140562173479296975226776817487177605245384852258317969979227291650075037337135017727035312131154678074548415109182948894097673978189878456931149507631874072053924016652818565104923973672969106442462021507659731320697198173280338796801562662568281741808224095064854146343391987365534511779488385893079758274302342323975969942127256509488916283365192739209508408198372602803080525200099913853610562067044092728419253435515888641362507081887231144836420330670892696250409483818761474851384291199554009881700582087801694580732502969398178861630246792004643096621550429749593662115749538667476664923512319698555142033221542063595315024337464946983533960946951888870409046113081014222968711560179853324644380249926632402813960626547608370315590629832059993851995059130493047485170888572404514165755586022210917807036835219759485721593777098491701970330115960582818618677785707542572383116409884977707128133602824519018575990355372524582561941072677917886412608172427375100502599245765155229649259130556539332849698387208113779014483933425479541445671130800925852369887205644371075365299986126062735186984663450359462533407903835699879598684764641676314790683178031906095059342075170241608303204211048955714881965810953452475181627878825812941768462228628584184147440308983406635268474968904811902990754094009007770661089249721492285536999627787219396242744498256019929429276348878742169954378061727117330547954564163899720707639443593908863502159801894471248725867159790567994742787016597336211890132030280356886259660666437149318471559663880989250758823732015803753964210180207293512440959714061144055573016075913344585801100539087099128642440051377251175182583159533654865430857376115427518630298904172968838007923782124802921168231314382288601204990776870760545267529745872437854221503508403191856517732595097814081831218995804282489230211002147077063539881063106303242009093778606969815183941538839129307189573695991541693142019315849892384986785026092246114401144336947588753220076757594380107643813452426435701539452993413621901916798433688105709643701990932649782755922647809002638510266417023384581362217196742742126376514805971867142443588654712924700045602756481939025768063946271725051446929889792258430912569597497327414586929127403303104234107000694900925270231786297308050605805772313193861503380987581643424341813109335244169192794492101807509201411519968671392936510590218412635335746231478157074848588318651714309908009067109172575944501195291468797100116743509312996910725497608824280003991485871036910952788227883197800570933796942683536186132212374590429272627655555602990249196212527828605427960806823436533071045247404129801439820205368643945129144262661421069031686513198750118402700734926987853269560152440969628609612360465032632441183120021095527179355210135430854758991503920967689244714898680537058663938996990758039072710542396662430047583078686283045314800011922062290127192382259839707935869220927299698789935091185219419050004059097528891372645815626356243364932075927424614466972500862492010823360390814868291106902565146922801226487047260229191372131631833191705036118438282305511011556903765522014623719607594800740903533815219847268569830253175964679396027817556179933933298587169167853281988443958689440528452369806277477343918047546658432401473551939554068175720189915017919691840972248052472470726972131698840069750184599767376115816228674201238876609405102657593815101217285751484439484099122025879442196450028542711760645153857791012688478440778229484453468294247039704530568733512404844339186361353397210472401365081547450409935392120599720301427661333754525471136930130677314211850506860700491666907285412011933621206101856244364772479326370748924438191709117250668447044195959462326421804074474906228602643860033802170649585637522339761109535367654923226931515966417275796784888661194394072921809310224506623745662923690605576561146898174530642931838976906120422430727496387265272523863844359331553640318840735569338441570990928897178669977925125273382010512074562528341065044412349663107601104092901930146124223487686805280596511369367450507561371623926297998966020016443321694400862264639913011087371603345659475243447812678378512562687223180216163300315692468857020597405989797953395247242965968756297635686544015286722087396010687162425633105910938869623861027904902913625467923484393407098833375294206495599841411723139260183832624037132322397722971896897175678427809531766100168291199058881090334153898097493814400030058168432127872349291967250178983330048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_1_000 : BlockCertificate 1 40670 49040 35281 := by
  apply packed_block_covered 1 40670 49040 35281 40669 p_b17_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc17_1_000 : BlockCertificate 1 40670 49040 35281 := b17_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b17_1_001 : Nat := 277501775356058818321476425211446281198631312588982262340923712544358349132155913186173147634334742259280472122437978441345817505136953488414154231566831783210914260202002539916854766856161583310919956216919880234336904080832466315446442949509436057061999205634888591818883212964119665828579438971205982523352652622719523116075446575500877508711562968821162556226116698814203281770257916661162494668238965140572648507170289247580690747037940364426972211424266687104354324067714082238504103535076256974786834901394112167312027680430466151794221539284527379152323320782831795978400445250708016722210919116743841920864865477316020380511838144353318533333155689226482110139960108508958114725002061345875027150393253666782629871796833293369155864819549114869918182697072914600085584159916225587172113014578065626942576196342465815194623139884392304169900290390272467567350791661079436724747179624196093220601998457560411817278343602182800815555168710570155072005074058100241405662414038199099502874362177266824984601935473420828163554076644392985887379945234509745908654105604549360144859743238184322739180722298418851503607611807753025185549980619128916054674543157031871627833034498530139669865664220001298136990183688107223205857847616137285310501731209322711870008499820015216478087634876073261150943439506540944835407645400698151017139568745631173906602788508461929098809871501813574384554199988568661887033116734101542760573565558707137587676171572946408640586550118492546626302661862495932438034124023738376903361501316457031747816203587120890712848269570972300733744640480735313572966271177567019295353813418711996925963277121116897551694523758403965617689643840908812469810748815229864901425560828335320673162398337904575523512282507578416887826039239755661579897049605234425016203068880863554722890739032874539453504211763680661191299111276667376769653781524119366651952423933469046546482032204893994300178086345071908069920810404535868671593985101293562467110797016251713945557830984075653405222090647850620183184050480819382015331079259800683335724196300305815360240294942953967889796020336708944274049351191835129445227904602289925077107234290826738925828964495504823492269642763336858624630899127179660373243863245208564529810383301024773180817034185788352803768786306481167729878177587806949571092334921373004119789941731480060326574380232783719379951234958217413599923253495474536694223971728505419556709823174233872560344636278974552685654176693921715514885364372244023018943845824523829834821185861849213652243479163999962205263752049143323324977340605673313285279257170690485682990861841149621305772813592464084527850314183215856127742949427386714411368346803863590724621632479170393584687421811141595074682983818926262202569161793845370665783316795840539347679463114593816534188094380863325969072292152354833487100765340898836596742994488874128498971116508215786412549628642037560836318087357578711884452983306342092837604488141090684651780497087639943315596625128633376345155986896807880838465793040473067881136461029147605288062853849763256016736394799043772897247901162654776144886271645148159134780072409344267857697768841768903752669146214090700880865971526976796043447390560861347568592509028180572036426149219540289912155766969607874599840050703412443713359843435340172607416958656455279560717228138049860826730034701641623049347071731274798385548375468415660911750618526553138677531968395134968846948667556300746263486113380002519130442675567753303997977701666312967798136520559352866333303404448574839857774830396673857772583967419142246617574790051896989218223898946205414587893554134049775590312241257870829276515788394604573836662000079469434211607368471964016877803661799954900031649463622656704399623123409979036113266244900891591345608169919497392746443862442700264442830524202754494879415731591834701582376260343105797910640732375079375129706825411954489056238616281736417598344281384661255303716230371145531922490433267925815498708635449188061883664061868515989295536092319967669433514911920035378011001510943908862974031061632655162270044908597626426943743919735637744345130559467163759279787248234517666586314781637638959445128906105881011682516013484026545056110278078935071947259618642047248708966121641234600674850533874726762578630544910974976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_1_001 : BlockCertificate 1 49040 56508 32004 := by
  apply packed_block_covered 1 49040 56508 32004 49039 p_b17_1_001 1778 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc17_1_001 : BlockCertificate 1 40670 56508 67285 :=
  block_append 1 40670 49040 56508 35281 32004 bacc17_1_000 b17_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref17_1 : BlockCertificate 1 1 56508 236807 :=
  block_append 1 1 40670 56508 169522 67285 pref16_1 bacc17_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert17_1 : PrefixCertificate 56508 78935 1 :=
  block_to_prefix 1 56508 78935 236807 pref17_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b17_5_000 : Nat := 1382224628060560665644852994237923488737323293761635609765342462345151675018243517868928968655521663708244623731668112949077770327952716902582650424258285645870005844586522778676089806991638775735198364078034315128741794720830087405692835566200347207105429477140914545438967295411188235828122836516770165211954538511420274641832867609949678060918253084763410132061200566838514908063544845232134012419380018397419820431846315623162734790254841297592447136087995575175676532881507449332523464359752344862100072141710279587533197537125245695209551761682200682417904210159359553228291019589053163496706624713256127770126549345796826611315337558715291503771446599342383934287962900064598934826404125669510475828190089415323453930769628678053400354007173314184799046795498282858997645740228828028396513307851228821389561736865415271891088310806032867317056052240302120220124940902489498175467941047335241993794702835131230478457877460454548959253393173984788938390815451252351259531446552040210915737778224020479528761591935542345397076202437840122397107161501915360568068441951440080337407702901197756620395620117605280521804436298936940073264941855279353249739758120084244783397241623236055876733134851639453360418009319992660733865790253109915823202510000182807241046285604322968022835279694790442084249024770256943191406755871213505458014816818568157571131824901436545486832896395572020484089537796672894179344719261120239999657846425275134882157549238483473105894476551576382955800976519173604770234476963082968613312662514530674553824079066810487479414536363256090923425075809059712651613002619926264271380305839709727614289702309222469050084187070991660747037264549669311958533265636963177603733950317619122409793328910385067278834340057443110510145646589456606518597091206310310059259898858860540141588780137641094234846163474262728951038613055240304346654962392932758615434846003623302872433878969559419079500526462245911339475953833286369716180828109795483664921555867366775725715419854977075433944627516699902441975558832073927775765775224815216631340873484670878093912433962293233626595179208336883096145083639107370042117763909710612708229016913511451291363175500628465276364839293943932463550646127508612194704901862548466737393349888230550920782608166578093009585411062600836730877081727211804852540702866284059807538176060853332175212311453638897162431699718504212277271578716810910271537938688542959632773500763690664378078438063728377142712355510272084603719247781110834142480457521571000400070094000136271813750943822573551310232886454634232613961524645288181132750964801367663196872629920433976507800706233490703406262392450769375347313699495284054155474347261691132280299855445839019286353100920342320976652117908342776004365394763861687550585313826125494081975875610824565624387496609470609115685361382796079544859430749631768607096071503676635072115177372565450647146289129443679249064083732045269950693704114104219930089779979594440916317914800221321637692813992852826295235745374066373512032380091148739420047793259829520884832653789589604781780205415944162723942422003321112373384665516422121202802927927681620331973734262425816236694220438122206057814629457026050667108760750477659524331974922548017929600245859613681718469026776295370428358895345951631253695647357389627662281968539510706392125799721109589675297046367848743107507980581152096955234500498903240322793337531033134082606365424859126590682780118616008023287264552694867075619999747449896290010411162120361040261695279679985835902271997830974592498571879679956032106693289611841002277326016989721735027068555264532279768366652448991084360897659264629702660335670267885002566242304206158830733536876378821161514669066812303051865297134483514045321088316293829459892675430579882864096202618812760472467545011788279968309558503930477262036930865249369113491615523844390520048834263519564077407096065537927301629775179806385849549072656756026667894966887474594137795026546336521900290938873371576399933552133420323316178810532809569387435189510629122839754349712817261945751015352326491015957104429393110786181321212898519129147631445486487829453046838532140821319842519922611039014411946500416280731811349253004626312443780033180922777460167554780307103683793184372353295650593308117678455225619685305318791584562302166997992272848028406653863254023806551610845283407656440463888134682166821902637366431807511833303346836426371365105239675527983246257149498418268043917705907363927536100242306620497218058872043045003604581978894552476003812854674271890793302797072170654272428396830354126126750554017672925993942085513752966625130417203670991009778745304705374110331343677132959913744618021391862305568264327608915227478638457927946504364519266043672099390455312264551590866789701331550605672225982255238161151391316019528962541312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_5_000 : BlockCertificate 5 40670 49021 35266 := by
  apply packed_block_covered 5 40670 49021 35266 40672 p_b17_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc17_5_000 : BlockCertificate 5 40670 49021 35266 := b17_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b17_5_001 : Nat := 6583264492557328195046412964088629201697418486612670997873530544335535582534133399675071957039186391048115147803430549538309558277216992446507078086396026002974817274945071324267617522101087388957041910314097403756496160386038434257967017317271597189936775347779854510274448907761885976178478264261008700445142750879135615682172932758414994115142210573336584778783973212110300003497868437484371459539169615045255723047411330422826047709491099756298480746111393133937428245879978050215195516219813160812453646596617587454441821174022088459327558981521125637333044927561066732928781779498108251581113789266885523499759490973847404943747429763570008261987204923662507576320628517422851301785847647143948455182940851479047329976741432395422938442296566769515943958677166844379320232280215032867795035069150319847946532361576372122527072992971093401460570526911623591926016859770624889115357671747345034376720723883843476560305896825799502587318846676155841591193849785683918002316169587568299335577349994711806321669907253504230481093131926886917550751756162342634808596246697800786313179657764408799115727020295248620974760886979835392272646837329715174021353729974559112661107002046815499162695545422347858209500317090541318814602495445222058177593697714947498186112991055090453782191856723415889182464881422932388019092702789891351453646959342319543923934515311835232720316412986642634679739966553534188784160157858890203702525735345472527017889435266779722677474519382826499062393222084407495363333354392699779291218076419578381423878682554064261164754058772584486435376746083116981449735057690834750450402512199077414127308437616155104658895062981887034931489002356112180441787963562384163880372434844542250686609903517848352034836265895270903372386829138860597924516479343791739398958881154059004016453666938717322283484958335474919609814359062390163744017387697657213773384387337687544417316223920286801883884395174569598887380551590110298398354155229811008372607212446581756220596947745056654233538553066849921114060662863690826476043385565335270357799982875375319504089795223221970488726963566679212101099308103449260964119882603740734122773984336634707030701382713705822343878105573312809087322010766711420291903324805424450455676539580793200376822466904441396000642410009514847983190528574304198043739862433717112639169926573696373085848963783716013221585629009302925644652201941841507741442370772113814682229080763505299115531039163306625627832381625015335519868769174682101046239117856896441768391163900492559537711657532694206937214141552632394237991831363336176175150686011489993183542597957228139467289318986971850832667222864723813749857125468963324232774938042655197275817034249049810321752301716956191263189485241021654193256305741202258940374501722854125298649558689166228269571211466746777754647985507314159077357333078583116251679803492171248959947633606677306021151553093592536788053285266618748604922223203983111832427272760835612375979726766231305974017980466115255211888312158125598934333302230946867496907399905448109353601872403092954166441989728966761220365816687573409216647019315741654035442862465157858222549734479897721573096018174375908659800084481562612195095863813879577425473061983227711433818948529349391318641570234630439277655319141946983076477634606553184364421020679647312069674644862155385054448205782750357942227219016799507556258137681690907764997377891633586893397466717307952680733555472571428090127187380022180246452402907367166207118619685921300538455779575018616086487746050218369107921926039643345366631745215837188232110602445594637427466065708669026675011312951548986747326652692499709540416885812407930772371853448446260401949089738657475070749756284107894203380404928787855545114856003500261049174548766338318880632013973196164891296203156829618615861850586093779020573943218281149664591396265834290258880417546406742097338115450474011189657520707602973964476441920492374628090395571177283448015558253568842758644918239245949602741642077193399062558956924587289976420653337302710326866724597347403715483676827955241735230526333569539551228681751788753782593605440223474856973677827226777932948022325119380505076749304881407038085643076169792816871597730017901598449452777691005667340785606118582864376390730811375275763964582789317832872801441442649230934528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_5_001 : BlockCertificate 5 49021 56508 32220 := by
  apply packed_block_covered 5 49021 56508 32220 49020 p_b17_5_001 1790 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc17_5_001 : BlockCertificate 5 40670 56508 67486 :=
  block_append 5 40670 49021 56508 35266 32220 bacc17_5_000 b17_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref17_5 : BlockCertificate 5 1 56508 237758 :=
  block_append 5 1 40670 56508 170272 67486 pref16_5 bacc17_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert17_5 : PrefixCertificate 56508 78935 5 :=
  block_to_prefix 5 56508 78935 237758 pref17_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow18.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b18_1_000 : Nat := 928801684285931895641105616837566348834266361482189223446439229710340747615307575051599520135537856632515223279821196397435791031188130271798008201664102914410107123692226064472618803907888490969888640979107850087751421405546088930620311399618714724569488861461088031184797446751415127047763779842979479705639944755542344606285643893162366581119391163966642393580232976566949681781259391980470891472518338800398055080758303953961553945629774251542235320390635282145649527574548139430015753353260894330820479971028256567420640782517428944450268538696308783570788727089979111777054628487910403450849103763203742248622082519901566026799542775858177715160367352414741992484517695437248805478284260098383565317491363635726845669750850508870743945687982057921298630030126583879416626856165994857120406980222560412152717926123284768196181803024372993714823924795784970382743998249976843527504328946186535077057768867746588313817496974840402472028361964868627828910259960256821924040997443229788162832230705054822807995726228521529523366864116800113018183257895233616174635765989045568098061409531113393500911452839533464159624473689920897766080515528709971038495150890640938917560893858504894303497023860296287771531014456531871398905935850885647121118095301250216885880501106254377321403931972817699735803922312683784378527880415006084477552045308364941157257045446263335459260902513802666617526682421569751670042718072734575292976422538537304810744501671173622787192842550210718909711758946605879437562130192947239366831603112958776903982815467829195478288543152678234339610338284522101466061130168505819795017046917813026556521624823555231984611942768398145992311411151946365580134252710502353616102171962789375040046075582048644893836319795591760066638604949827074061319859833959499947991247881094552074014566757617626500755637458620598566449940128430295318441490268405072003714011507181315290952516139891991114996656247326767459897068051522189256404336445238368498956669964901058160489206504770281970483427887281989761402893950936231394045468391007893304739280286705155584823035212210059769098135054142682403057078751898873549714537993506709739803311892907762963260589354922562450875313982705676384473630963141012002345670842941130682305042407570050871909847171538256648067963841425676836197056686275708299861755310583421806313584414880762925945234583790805428817475706741546843624558322376808131146985935178600602688046172462050612260388072308327610377058215317964013004301490719333697165394124620173676297180113847341366697141655486765197460106491528936290465678681150759460990630519425893635968279406644862436831615229610637792602307817824648891595603694030518755829457877807501241080208349814663895837721857561824932818020595545791581925560901214826444783780822640855112126687267114963339343525672760640670831187137136703417463695449163438364136702473645092481245236517781655106643315529689842892099669115033825670625743354761491493810253205625967507434411352123354563120299479042429608554527683945470365976769916665799962531842850326473297716064055659488926855050631470374923875336670428770883167692624321913098139630975142693923332750946373296771196488555959062252829825224063356377277755757797936243405538575806394011311213896093542728039117335715077135140673991151833582724026463356822946549147371057975327064340057340847629645485070056414622916994374224017601423232482240719387191427391626100425899722082110646436646751324912574706246736414422030924582559905140741247481146526103247741511868801021978856353993163111297130841921753744045257591623542046289362760308967383414945135794841423889599409312479507053301433266496009389938781465277586198633210380962474478728722181708860405221421653613319315395141905736613670702026277866109058357863973201922063953493625413177169012328747600659472005718910700743980036948463520107132160935016415069355943391061768691332379871303458580882728301970129795062522627227516581600999442202462808961385741659387224639270916973166006090060964460907762619300602975211645886528263658653039450128228485282447392993794097701754310449392823888813586943564006050399270901707325528463822192123876453640946606194427731169803686952232228008752161267853316366333234571947583939730484490578092614263732742886169146198888202789258663735977074109138822823960904795161036471094935965195948258243448726959967487434180526046430074808499199019537985001984714063605536244871494052558640270410602979331368806283085344574987157075660941633077044859117829951573675313494868673178405075535251587825044291181843549100948501796787590205129805942113622196243285451127349043892669108778490271812170898260157321622880588214376007201308067790819643045177540728533294978326751048344334010656352081934287033584591148726361976307125840989259166075201351897372916785177779209880160384260098822591924601344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_1_000 : BlockCertificate 1 56508 65123 36000 := by
  apply packed_block_covered 1 56508 65123 36000 56507 p_b18_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc18_1_000 : BlockCertificate 1 56508 65123 36000 := b18_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b18_1_001 : Nat := 353851297112538579784386582401725239490505889364352654235357369109809522773767720447916436019714253312538897234240214910108913548707064081888152765868053463238108844306900006679599131750327486324484196733452420537563703455736288360752272291028066073131851224412449104819817759467513190207797347702274082949469712422120891363640941100288516907617825238832607217456530665619956761612520965151240211662865680577922684048186961992208266517240378532412717528898943631722400724440821735573165078986799892505611362589326407281595319982382313584930250324421213621082650940422161612970317322328199166176271230862892825355255612185290215218055019202336072352612575716473361854251155924834555584956691774684942159273601248080068712737067846781822848178731563031594591496562468160613234036569768111804332135899209577551773510072431891051987315704276753204339425172963345585697580234290821138397511920209305470542223813351895661063332623875209334974529253161375434536998403526333291296263211028665109640176227481902818358072402642185162053967711940322282746794122056715719979672726836414276476953060345606302769309134625768461955618224106435730619754424884184055620387465672504904949335491734454710911312899607571972428605881105328155673148522869633452889513949882117992916243100676910316645549206811186797588751962115355250616855830545379597742153859195264832075592004653779339289960897954214610803530871808630912611165814907944400603799292146150127581806990579281860336740655023414294633359628893871804294834306986148225242946340135656099981974568469220085731410480482020518980925314724983108248539959371810666302955126262038819221203802186302384962807446440361059962352030168978879175959510584165215988554732999777612479885656743766086405854558085043097837143041629139990762235079320956100368272065433475326894954890906347532326162478125559300854753450442612006077369877221875309672652537490210305015160084366890280569585119418439932366969322059978029968411181338062098932172093535010681042786888187164120545308848889586945159957951237421741002207105258425541211670580064379793885957629627713872056352869181667668486177448506740695592524912981713319837102843060849974939334422831115453034879979067321338337961615450234313716983150813129566382698272836603506979612661532181039329635469842252529692330604764933765558298970906903348837080534797705482726972947389544194984821480553928478098668370499660986864197391356491290093572334593819914005245728335342971671877190167783074658507341136024082071243214818685404075815476540282651717471744593378401904259946394003077710971344977943590203103499270021882841122615943510382489576416339756175431892695689393191123040473794465051636888718368229176673951265516731753625206854291890640582178231897747780014262871481452034265271935904650787418523315577539046058691789011248909457327315595217430626293658446378543163784190791400648065417413337363918326050368398359735310692962047968323274022172182595683379350355719331675558485902473726520928702609361495951943286058520428033535219984344714698502187650778107895688252260792086606715516959178807473029952872139316277594373107348605212514982153734726197271147613639236639578179818803837073788041264114316380006694698920873372271837758972665542560364136277186950136283933368252266473481445441000657835057664816304895966296667578536753791248335772770513603359832703983494002122578101681218014498675163135360648797918083182581325695636891621972616751686368021114926076021023541357126330654193848828040721728790811599368436250527812239523615356757788795907206323078458862648948873232862376641952677569136590451562192166466448594393169206843199278958130522122142821414017619231199470130309249969147426009748735446532020471861752772971811473068774450905571590442416659812728209520892452156632293543020179868050719201883684633608182772744476270102019649854894373010031667420380380914265635473783734824279009131322475900966947531171991095315118511190841194995515356806700790793130815095133283394821736155131420136450014299875838716644640822635177811184089154519563076038324880817829548516663039641098634535441008615121402575787186405720168691597267949735746900228997252541251084153069880499982017557334052980060179984508005213418278364139524566740941904215387633557993207215367360536009448219840133451486231080567680108893581850376157178160252404972354787098455296905819007162840813093836822234398082094083167669056757370782979214711834163704451504750108802134887939179519168270846280112321114170241771095226878879103738726644403544915059303585986520831405899933618929986037412653829566808679364899609547585408877519977523318334741029793256091576696686848671420572429750952851469973695045115087805891671081001894150940309132096696273879573187219104928653870976609215376062352429983499474337518325339347909016062531804623423891606025224885394014464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_1_001 : BlockCertificate 1 65123 73667 36000 := by
  apply packed_block_covered 1 65123 73667 36000 65122 p_b18_1_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc18_1_001 : BlockCertificate 1 56508 73667 72000 :=
  block_append 1 56508 65123 73667 36000 36000 bacc18_1_000 b18_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b18_1_002 : Nat := 1710255514704430710574134261368251108971850283080945317098518280952253003813024520762909575624347518201954626411270501495437524868779088556499344136059536918874957219205490864474662086435494333055830720637145146985675475780141566324253727592438384013046469219987720943638965354107678411191157745672984755931682495124882596288019959082030864437579048667353655600929223014827385029790212435612050846450069648799280043839939148860373523990829828843962868405477382730369815897783621502485288679494196579581385351250301015474524550441886514360226504206825516829022118728450409329169016548871664868335550631834101044462394557537906725104369823687699957520996848702907186686368574718820937362607542985963120326139202702178249585328209892275612229450042894335028589108037501025135234263896214458798870071005421284502773806830425726038674206067077919657140345293291684616449506268305787008082328280417498032892475851421401461903257172118877840859814284336189293603205267768843305015801060424598144552040259833621977106969594834789350828679868956156110369684529561064237626683019524820405777819082670139295779186250969964483642271393131650401725198628743263747205163450750813699967125349952883282800621035184951434671934193400928658698988750877417112695382642625216129819153821105509732509454598702033657402318611997754941883909510872465697636634551330482576419577044845102995357182035532813370643674008525445245783130292540841155410127067053213380223240427784574510745063026939827622982826340140467466766889987607969921249174224987434859663146650680900743898691309245552455601558279208767068522098683885477096113226762166518080068893816042509022988121571891669467208917815651047896236963634802220842171696916532235650276526855592749674310886634673776325789255507912037350283983456340521280195522312636789941398936172230584504835023567901940573785661322121032779889124647027556126015020716091727926741202280438035561084337999501486560481852756245127043184358757609734275961741670597296958591689989725449010254310302079129720996500056282350599849613285938360241834637412246148271198001506104110909789785235908670253602251725912078046374621864845814091178987279884063214983018853387408373333129701007294132874279961777667287477663492129795441489501027647892284391005391394261377929374709982878428935516637123191115375830775839360339383537783671738916203475693104839939952096346673031248397844509747379828181475035077932381282153067463814396929132710310303661882440119100990468554168126329396783879054109900707242422889855295107998099198743902306601032898061964348784653539677210787536937314509450627230242342175201830255301826877882555419161286382333259016533871166630767765843785739322505783940022539559694181000549452830531819552755510199534401508088270458607782439893193278536908332067088914397269860733564229955177496854328500519612667294603259664738689479872944422443924316245967011100901720774838543330237156371333120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_1_002 : BlockCertificate 1 73667 78936 21762 := by
  apply packed_block_covered 1 73667 78936 21762 73666 p_b18_1_002 1209 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc18_1_002 : BlockCertificate 1 56508 78936 93762 :=
  block_append 1 56508 73667 78936 72000 21762 bacc18_1_001 b18_1_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref18_1 : BlockCertificate 1 1 78936 330569 :=
  block_append 1 1 56508 78936 236807 93762 pref17_1 bacc18_1_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert18_1 : PrefixCertificate 78936 110189 1 :=
  block_to_prefix 1 78936 110189 330569 pref18_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b18_5_000 : Nat := 235896056142162099825865744999574267482920314203060349568869681066379587501044030683596809177595127072574033948204709454789885057561629625031784781180662016152975723157177300584183166091611406092859014328391535802780655175882007636710220320356785433121529926616033298050099881059503065974790205184987612708352277992329005277663533993274757663468024433362704204692309002574570571186511645753945813992409187284999769413607749345066705226142321699939129720444388593857555395446661059003170234794359286640254493356341946030431871657108291555245468945553786870788948486702160515781818094336970328744938467840907357646706486907834427566159370239396205633527269891771786228107839190347963225245494381275676167730575751242368560170777834484426773799177112116402111563378910881512601480639074815063782106266803750867447417881355146702502402037615603406731659102951879924307156103757517172595335394708660831493639265803411858736950463071221385765308669984975943777816186738995431665336365482469303141882654371111491396875350023920531540302421875545524135465865967877848178205128918669596607392289909383598899438272440111326508152975753172083045090981231539462733313798596546525707853414104424118435156647173334851110035011961546297739551645404774459089777807105272215204257456803096973451255148785967513468879235313668061195815536050175306728332203308051948484626321546982219346611109597574635573444154691141294147634935337502586000164532550825652300991992698191646991772159388022601811468894063525657998630113574988540232532911297825194734524287583409990971137902351108253731788093564451965076079618645219332433470086502871573570725248344682856026545593581095727923287471077201264138934786756554554705336882699079919734786462412020564623094071880695341605520592542536644837487168466521211103125019216171712500635919966998783832888514554295294318839780895583939608815688121187668984287174698387520346417765457488495484628072128841793615894699297946874570894355955747483565650304051418018739856005672808508877902994775243384059091091793358370130666374902785483417298838186996461361904894686214220659508229333110596640724203910404027961515941279837094156360330977325098878610886679319143177919513556081926831264842385587868996673216072954793959669875532604970656069035828844293536442480948285278656261949502363509306373138991293547992630943862598124441788969968897698091008150728703113531517537313036609377360914352934303081456439723095704509374860042604473194169375126365406074488706271233787248537625954680197208458622317839574843665646272724994614623194865383816245909553289133049888403269687562195349622139776833410151731004240693252902129662448552833091050599309264527761829299517819593738758848091856531930629071506311739810771654274443232004989183523966129587793862100933013180880411066063747448656885491681939421883004022491099984848084398952135912014622998583662939579421018773164101027380491294048043723577769835186357938147737132520668875175555393748004677610265661752895087122578272840736381684191601783980944714776864302334176792586940234901345769573429869087617646558831122573666465279323331454746224959461897541364104248288513494614470114244073130644487469418116289539267154911610724039978668210281346514346042083637087731966050192643798734539571599429413536165673738849054025266848804926826180341732506812596455727356796354760449317956234906594902288335941811426278751660956447524209554336614996523468360396221264810798405373847245070189873209118839719380614446301690463548457433666732265872713398411735367947524046777952440009153602237463533810001756286148661356737365018199313185340328995335718236068424064780197187322799848713405497903762417394476597393173663179015599402574237905132691974859687542757789606751794953958937209296552559825280689779714630478623390766515526395335721146866103111271186515049493930389720972708455260944041155007177765582664245354952832689870246124556309024630344659387401127007979609683773774497295569760804597565734991633447673549839392590493176266681805961498305509483785494679721599424886235322096879551454234005950534650971592348248424077783980148943400781481770741000035213637114287429732163581498582678587155269210612817411717612007854883442989762509546962989870865706144283367844448921166346605998633412716839450711668063045571199036968899838700595961553811656747848296635468681749087605881535110329808161923209004669080515030742240717793900776063534942499354178696700351876819895399738072805069739346871852985017377636629705611468157553073976864067715418610203805154648264432156843340254927671436104001942394601592025323920999888927104896352852655417411742842878760221612902899733921073179526138864406570228285890244835449002952543932291786781599098048317822952522224327575264339245176113412448397021471220630876863270882043853810936988455530249766436265554504903880344832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_5_000 : BlockCertificate 5 56508 65074 36000 := by
  apply packed_block_covered 5 56508 65074 36000 56510 p_b18_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc18_5_000 : BlockCertificate 5 56508 65074 36000 := b18_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b18_5_001 : Nat := 236360418208836001796112238546498947895669903635516520757441552374015276887386212464219361528642485352099759803715570667609821617345539467594292962049608839206650230468664740154704179703485200916959190095042861558200820993318502073134371274739933348557235836559928577234721620723801896601480606569093374765672557427295743228533341311383798116039399743638285824894993187925426935809377108905102185680029286606091000179682932802811269433046144911080467934218261525544514475725944543396374026148098178564612862306413110261367823386154269516379653814625523709310647419659913722206611976621867792212213101630979563730282118195690975137970574385889207112427307904714908642768657746458464234588748843758835051979361662270995548948143722868829171615000214005456485160234128502344817856524714942946589647058220374213528365765054578772987039870611528821117865185866952389795135597536215822507635817657621089047496298553884943391875236768597582625688087928008423409175815071665272018216566383299227229997810589633894942373478127280096958544971598865818572823182170919359958017433143341904404776590310450352601406119565576087535634507759030502357196590481916565377773156014251445276537160472543837054568978031191697925229082965385195457696840085881735644093636577326953084097130080422862443677796460296204660330429176935890288850896615716858200820717632498903107605744658978604841244589840530820524156530031960214120125340571477195170646520953379089947492653754887222893640948721433440192135643348647873941365326099001659850044344233649846281293165919731556814825225849932067284496236689714848820980641385652708940374796792155856948607641758129459477152864739516886615731685147852293783561000582307425224276492341830221792355127270337213951593110057119633600200225524343469921341318105277551520365391844117607888192324376794307052966059390069374898992396865627065318866933076050210594295546587064369590416411337622960274232384283327418678265554758450668904579373111804720127331742395148128155862221161888153199119998702755385858327435380179996597892607047238780885366010087660098151508424049594382795605271289833028837812437242913446098074100419125103687448334802793476796049767025653619381222344835634166160124290499627085015498844280591425590456639155228870324546580902146885187137713858762963589844405582705731800580346226296121210390537012295069941035693800390311742591589841970508170088220524182666645940804779298686892268145683104602092841290088647386477433616455315244426677982091410980700621704579788658377823774051799382275370737123842146974310014733694683966924636957780832974163712439294624253557276689806143429076014738818105827515382779370314696415629359027715080770856876317088672070888347944556687955579811507280159539444310091378984513842884047719830116004887379036945282198809930190238366831429758921373112331259963167690288281439659583201710320497129565856008132069956411840452351606308545216027066159795122164844869447159641222646981237157026089608580600596015241147409711457016231542102331398718997427744281263785660991659699389004501923053122742846893168254814965111873994797101130394920697480885201101616972861565308873563868657070485332223278377885572633825791160592670431638890782275595650631407955181993572921125258522941749260627615496194097451969598445625936863474200321567663575149730701018234125080693500750394331944082547572797428421371181337051136824353482737976906251261560853869862956814880723594813837804977935035548124042956942315424221568004671946528379167338615574674549744495386915790677184111614549744689348824978918962597519244557026355466703907168941725458367171033259349886252503588898195869232157906276629413185138517097978546315589366014732868937924284219573094769371180762254514136831061103504948493866080842913755729871356946493921213295783249466454382744777867184981658393519809562931678194855639265902315836267035333681394733315005750443519610461525724251424030111926291536834427893841075002927236461171569084872116765170633772144246357825541626592636482715368371456792873292485037385117288184813619208499594124101588805265184029285887728663447155271076609724449694116478064808920354953953126783272395861284993083755222876635162960162036124486274900735598506754959710592364679305655718116391041460083833586914179328025087198070856857447935641800166749030848809200762053805223384114135024201893760511117955899198772532122490997576970816220306292811785020635842325840702520127382260045762457586879011557096000036213426492485490271611897095863169714066749493897117075667459840331369656856455634950524623614719961810273715283361098648321674878567963721104895670971781630821220242922044077030039647939921719277159124870354873644266768083055564124754208646591932835847465179653772925406746742852677198486505518817342105072196310106443037340166383056646501595872391644225744254223320064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_5_001 : BlockCertificate 5 65074 73749 36000 := by
  apply packed_block_covered 5 65074 73749 36000 65073 p_b18_5_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc18_5_001 : BlockCertificate 5 56508 73749 72000 :=
  block_append 5 56508 65074 73749 36000 36000 bacc18_5_000 b18_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b18_5_002 : Nat := 11715888209575746274861230913486252291473575949844471122068128168165364899465730226268167270109367882651424640132824117013051562996675660379548227969863486395820062004619009052251782842496097876894686077235144390364850493581384431084495983214131243136815535709318447530673709622497775439887960051150558452354257177623267188821749035333766496862126441270245562931242103551782348601621121502490313791240411690362144511034787547093205858708173037940158995386735964315712217169161766078909713912716404582799066083018665027522177924790881691940344268750170419550060257819179428005514449294718490202198643609990849238158085815983129597630346000422483401359594855596557088648802378776395726672886000255987614907822756267901483647890606301060779141044725388861688213238948027304784122622846816836237889391743619963532338178307635501393985974327565472069455077194243496404805304839319366642828743570498572194636380675051146312710892996884394775542613068793514044949605485918091485831755363008849760372940042425770389548569502636088133746605022534100782838094493800562868613732791739707587438049868611040615427137550676423064788416824212392161061919612990571301164966933441281823308278609109438513290313645801531354552822756351283941996187703249077753118781940635219405523690011493327959446001617921530974764015808048059479848229407437055512186349413677645243088149809135593388578239949687458869490943482859058554392512570367776251564085262347436604417092670970069900357520460115989508674930807206953432669818133791791068384032510589470783722525058854937182878788307197768367368057001586727049648912686974198641031605948979664898979845266178724866457363491526533740315044694976311855219884750928616756202494185666168578659752768724666595242763626952558136563624347272133462104658722817364261972686760261300198650869523156752130136092869748759872291306333647613008320537934409670579144530966938576290981131748366569724254047754234288778743413372084339278509940878111681790930111804420334329700907382132281452245155965139484737837962924437951281220987995132054259211537353945201792468552409940139719322440014952078158367148463517244568078341211667115930972922316862058133236492318643857838380844370411719602952825505344345147600063508893435082200680678993328919888678969621050777735102916527535349220224879491080442718550318374500602468769958869468253245195809064227713901847922465653942492552409042077962638217558592669607644761256894658918421632835365430345948261458970128490852087534273392012712383344984366519206402627540703743385340430582864710291509916825878320135606186123878063654915898786872094184173328328696751714349978978013809321907140244748471064848471915740955170251256079947208550356282558422036402351888584063016109841749435452640845387653181328812639406378008528417787050936412412798911231013090675687155399850671510686868469354198439916816772366848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_5_002 : BlockCertificate 5 73749 78936 21348 := by
  apply packed_block_covered 5 73749 78936 21348 73748 p_b18_5_002 1186 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc18_5_002 : BlockCertificate 5 56508 78936 93348 :=
  block_append 5 56508 73749 78936 72000 21348 bacc18_5_001 b18_5_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref18_5 : BlockCertificate 5 1 78936 331106 :=
  block_append 5 1 56508 78936 237758 93348 pref17_5 bacc18_5_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert18_5 : PrefixCertificate 78936 110189 5 :=
  block_to_prefix 5 78936 110189 331106 pref18_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow19.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_1_000 : Nat := 709072157178915152076824639776309775204419139723435751581342440530137471962461045714337826946878908254151654956015266292904807783533881992093195036400483619672682064440726752207293113907923943661708985137248537340083374630422128746553877399445256856239239828733328899092787558034945027550603294041829930416402894491335944028992920115155215395216642502520290309135277594806016082063199343043497788981034903649957350470538318485755373113043727241046172363797157933228380125046190483906974875195074181391190539134518809631662505814014192967086971323162165417445183019591143773988974189795008638607027827995025261256066683985457421877139560998266849842012757301006008488925585617155981353792729251761894719599625003227779346057590702716231445928694899166408034629829887378105875140199602422807973459272262254126512588331128091553822089713954233044969625411659135506502996068726416811682341481504050573331973319933249272667165261769457976387347391503670222635684179315298822914645710890652302790141875954933198446119017879492183655568138923738048787053047215221174601260511788679623389853566498633332015846793569645533487361987819138977072342039466630570224979140343000948919629386628955341848533406542162074534962495989239441081416053972844804708203181972686861782756620323152354676124724629606585818680004567305379991700224000337866526672421122398114445488210945965632036356551296675127728887011348401071131734007587500301999412309183677560043338772680191355854132107390586488311609552932258538435847248525522716274017037653802284538361015535376260740472848295086440387814466727335466694958211821147790653169631834563894456647033344426236394345242730083994078874942610504241552274884755497719928269671599539072336968505510057890211042716467899567224915930467352208679486699783216231747785314404716115907938538524455038819747273223633014696261908621483518249814213964573213607609903432477545413456725029486227755037970351111615946342824722566517100085067041566057436811384739679175985290713062190049433145644907069927395955318764673157590964879940292242143838109606522266812678371181203868170659603455950493741816819192930583433532352677677821529824634237124394951052817258474993624230892284080588500072305288121086112502144564257981323858823557865912325539035939309351902519142146411394187771957699240072903990240115788051384433933902890332113482220655949443923869513467731196817237186576797622910957051862068429008970621330738232850167962053250411836769172107438553490598098605779897284494366373237787246493929813377750914854043861068889514736233722719457838560483966150026462726268157007497590180559926229897559864258870785405958290499990751437863564436680291959310581731288775347656441001447800120545776576835802988181341487734018150543960391769205862329621585208822754441516496697869293585090369096876642582606084953803090421320329951390115966881037423624837852136969087026758435427644897853404783309340426516403590135072718794347676092251814009649548846992923160672916921706098509203803412093065341873754518862232964529874831581193464278041247465720538037857760604971875696788037046146929603266273730676335631195900163490487391742239524597556445279772195535366570286114661152083449719914837696340443416263533943810891784475310821907409631383664322253635198678927385958013784884609567022022827737058634569233133957717639754620979492819741980436521312355282392695901316594023085419953607756642618293418560293523688758634014113682873099435304674073009135737863507237927511058406703638119708737065649066040202090500965555985648273394057476503751222212663019573949524507123691619575929762946189246632785737883929183030565724267623967015978343774385687606321895941731743814103237392796577235897709611377266716630162381862596721886576980449295324553005540428003529409557229522370190934440204825760440052973692119527493078273098839706440659109544680983825021965749416931790980463988649844096577141878202610411275608878246323673418190680669006673940111049586195837180551029745398112614897029234843969736736598693351396174607652845955706113051451871318058065274615568539475649178621626342000957782128743061697972545061746213117039009553047430334888581651783635716204301312661589780935347107884961648505129337026588209149354289326747275017948886653354959440728256368219808968631611883315612317027301984932518277994430701538997638658824869774538369601796717545179957837972374342990343472070062228488314011036810910856195927808279947808512185060250340994515206881187155452428681675670364339804176257420526145923158226207993240442038149216501547494076754825312424569017861602258917810192122409195948397081916067175807446662055062899051656849029270025368235879841633652357175647756670054619457771930782711974331795895448911145280093149186795910538013254646448734042897423729327055769723697243805080893868426700887049696085869568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_1_000 : BlockCertificate 1 78936 87616 36056 := by
  apply packed_block_covered 1 78936 87616 36056 78935 p_b19_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_1_000 : BlockCertificate 1 78936 87616 36056 := b19_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_1_001 : Nat := 826557629986404977461735400474261489285264317103708040008120193055149446249968310460261812467885164569931018962039100773333563692339129695514814707171042346180926184420186252092857855750194101194135114217986756709170887290947329828309916777605743501109003713872966302369143783289706243658755551122732434908555187840994384783901813548145910035245084586466659789450196169798378616912534277010409377609027269368018122321812111541889059974776579057459954511378412549909232864227768139365383118775283029588475200072334799455121373077689383558611097328295947452649296746268339504478400727123875527539720295885663385820710274311012641065602439544873372031312882728124372107839069121970119513162438805775145385397805124768332784324181253160382876316367371762974736631336822406025792622036352380189001274381076479506976357243459845796149034395939531144041261932936681871968366419987187138495792901367857079008085379385217554465855914717574507079020639282714236352365104774119658215475946285827473541917116169215266625819542292555493686861262864124924657447994659429609713820978314066190580753154649279235277406412247396483533962929968039962748811456530115744591405201895493838523152011303483568708133265633526080768104569851139063340680555094225895654419573346209495717249746494645832161982672955329096396070638823724572102430844735018799656243467623940133433677954082386434178034188834865061323957937556599620882811727349304649423909170177603177037448939669786086501382304044561765854142613256825826005677616443492455999025456228272801597827665595677887633283352162110181658610062599469947292850667261856920004380163803781302120047619999959805341377519409713055998201488242348656171986381384699899254368840993750714070356588549856053458229404358284101237001936356900853124042879475325036613085156824695365791778411722837301633553552552226542358825338750571595702186108734412917872176935335899672772179958894020932142537573133834049458391112843555865578779553237129756914618709424207388531424871242156905393122552448879017973004356311010341582508754601951941537386714420259154208672496303832570320346984285168785997305501329316294750994926795712062504552434529341716651137824788670789426980047916295441537775078141370188498695196390379637246394924587343879393077905766709417987864894781981338697536220148364406151533890766868476515339110689199217423775491191360701029370577122758460578971205967352450206198276380943323109851577072717520580546854726729919231627818108866243890861661682960721944493344858764046820466006412004026554988423542212858163666619082936588188726525728190641438374470576835264913313417606755497520701341065936458683847124177414779625792714547956689364409691212931620492321697404498648217565625670412766525091024815103275136462556114018704656416184722808468425469994535917114323244751156981938345118844798670105545552638783825383536022095488765452224374453724032975380018862965925594008988708286486067978825204635079515652624758071615462042770469250102764120584703342369879698738662168192220479728487416474447202256116035282356937845590190294269188057481296556066188724542718305172444705034627406468487721032347845536258897830576785159551562944237787236517766359857286064479166605476386733055334305574509938502051390544406997729393574428566663151531506210465860229517861311695060679216123940575980930032565620072798241370815926294210051013897534310608474448732050944193127326595004123956525540945461633381064533374781976330305081802208910694324962416627716206069810440039824108321336679082697821168813727668918095551972112626757665246154517593712551087791766490187201612422635968139015765288093342760536197329106305884951321261510534403677363453285936383886731949579439319626979485464393445202156121885305824125384340137796845424364502533100189802521001467355487172380655718451906473261885775421221813515221246057512728864085208932791656779137263739659759724714165928124968248622860436566823810007691569295084463300568384874609889535247929979140747458637906389744987829878111439544125240356359364920391765752609462665636914764831234535249639790864230489716674057508441062811776517812285942245042572470730260129304395963755261000789191740553485845542864294034661661776126976406729992421412903826745397833639604704178543723049084362968041064486651548316637596853187847092249361571988810755230567029647212763396543604012697453265399022194748173774303581120322006777450047992869225347068563402149916478590523672734336244500295709936727722767110673073697414279306838835028227698198613571730695203080035807854036392002039399909675457798175225182882036686692462843073199601875206405119464453653912586741341136214264621980404937380869782918861136552296692773265045420720960204464448198153506103244331256810001437149349634065072272132693372602765172625969740938850161089626256176443649325468831191185050440958208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_1_001 : BlockCertificate 1 87616 96586 38000 := by
  apply packed_block_covered 1 87616 96586 38000 87615 p_b19_1_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_1_001 : BlockCertificate 1 78936 96586 74056 :=
  block_append 1 78936 87616 96586 36056 38000 bacc19_1_000 b19_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_1_002 : Nat := 472713623297604757962976761791063775307881179641795851928743082464380777145799813583488099591512183421563434009732951534997020128915710225432679618636056042920544586448718793143881001701200426499682492439713501077271125488145587284838380117708657148805716460795881690258866652322658603973026702968257468478771135972092895652200695115893692421839590339567075681304889746323614287420346792072728822357597972456842002165946221530307503963410789160145241320296769257212710724397405122209806926964327840335334189031630608499992537481977870450919204673881287449191870739787832771327122597749427485730558140717795620227668815877725372088754121270394723076126187639055877057302794300933647811240795347655094885083053334294991064936101723680318667893811347652637221593101972762573505865357717605293905243071471014101948253362125681642183024682123190700522218709897274571520701352417581458954492193129111915186119312823048072396642039640760059257308160810151255068153717662227144889294197158128682673879860599812435173686329341147406480125391605898500817989965762922270587612068797192337919040371411194123404145746008123166605166981840670712099464949388551759200585462891739761321710418763796870723843722321512640732452595873355291697161029634263569999943023177400020612708832646285745054522290276719277648374874974769580078768451282615164525045815492351074922802102963376732363336929976573831411267359358692596083200209752940592130660462932084657623019831018406363554852444144053654912234877717303526717703615472831888676590076661874431754659690842901442946508157519895231235392084126259432374244408878624433862687894755336190817693722716200761093593468791978921477279967948996434624110572525112564798077511863525940525868399781942717485840555347786781386371322991526079043384899851118730887905843734479005684333658941428892022515464453870955450871120385930261761068808759020633450323486546773803472467883685289771312741250613320484704431717086100324641149693689696887386824498865645270458279805624498210677565889430628175845266337310322252566256682788422070914975227425444814638613133319950819388368149921387246088659769240426640715372006261861324861141540400472268356316112645051092419396927977063840470104651728236806432116814946905962663353549409618155470688106454711755466129660297923448208231132798524322962690831437721770981352715005212353591503228111727686880920355996509433568020192278060255195696390849041992838206975365690246568697249002510954653328419507900556171642271308513025746030095753231950981696171697661288797542410288207894360422478837995350892740402356626154823669044707897520711586544829151185658460410442565768984515104088124173270154822343660540788209656702268325124784009178775154809927629065754319910351336734841429375744258819805656870475178522813802511250152192382767620648642411477771096588814115966358314702274417303571518009648988527409365195130803244205420861741697509610541856933062128697701119567249880611552492829466004299627774727553266281669530561172092448074303976923740752931398880152432258363305524296840671271498241896199536038233127110077825118306057455497226113547871745002112180557180378022596558296795999818753999526840927373664236099284007969119488299927155597242695483472962990653256247423973721641441164577859450588981785889290137274842993609713172094260735916706944055306981969852024563874184947764138857134302421633543048137585521528774762682811850009827981027025179570352141801794964774096436860637976252787398144737721198224677381397144271555450869561791450184374858679690539597751188232667631989149572931523218336303706815456368611830638817435113906746962367560956503108451840644589776227756855812210179379965188091216168933896124335001258696801518890990208574393353738861809198494190617162501751035997910869603404429612029386932509225954617341640986828741300126395234573059997301830769446144466824100524401414923140507660642273950006052193955716375518392923522304433919932941192482626861824513905202005175654261071442452810834489721044700114057022574137197838138875705398238495319844376131264658005515303552550818550079199768199520678362889385424259169751481189101171704073937904177748227462821425362320552369146201397442312355391378280942808435391282996182374696442540943392016493273293047337673619106853241051848416867953422008880008636571163941967142219473601437469987215836476701774778467224670369423956086866336167804457827594983214653531781379787182435201798855392479236480642267266735304539462853330409439094564757934767506315256865759516186274339982799390573384354414818853432649084464894504710362747379984026402934022648354464056602944867550602644622272086226251673616873467494228552314148898182361944256919906194365427736730122679883157357017453513355929400981156148248096606502310103277611941467825336932934401340924081575646909141429882640019681196694896896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_1_002 : BlockCertificate 1 96586 105447 38000 := by
  apply packed_block_covered 1 96586 105447 38000 96585 p_b19_1_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_1_002 : BlockCertificate 1 78936 105447 112056 :=
  block_append 1 78936 96586 105447 74056 38000 bacc19_1_001 b19_1_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_1_003 : Nat := 897484035409561578262963294229873368503868491496814516966954114779090213196455444647882719768619159117211460198309666280636192150505939338753232012382009842284884024772409455043278192278566968712206227080112668681157743391842267303794764712284686208373975437157685882246489690038000286384212547692688264207136042003003013804221544246702773543938300466800734074045932264106308496598846355344206897390988016513180780689438281296010082348248490753104879056323296807350691771317645484879211221406937609887960991608176031349494442037527653484780465240273046890668225735930841548921249565200737492807184219419372840887256008858594579959068820489400875237277544711580935138895788645011909229688220156242982908663020510186393091570920142752303600946956189439260601594177922530388271351963218978335049996516252609359559316180922565558238120557669460861029185272865839589607874718356667447142293527118544902673529639424291624337877099820112892281689176029828705879863081969917198011035605047204492958417588206693810522806873260912242531910438413775064107964276612623153945014385893899898985798934695754520653475745625394651156865754253902328037427485649475844891646661510814330320499035461850313260998183929656076621344056901615569114418002604574550653773136482324153272693761556134584296824282560435795889079380041790106442803067190607094835457921632218201710292118034434424699203265148424156081193661241800097137606031772370499732248494180927229512615809140879888695747546187923444848779675098063247552490881760804892942808021032318654140124571065627340626582236772630800414626865284095942418945311530155532099508900709181128901176461900793469422840476214850260705800237040944997628730560756715958984949909663346454521084979758180917636018472587091146720268608589405532569662020166045254182077338416348872825966372295666418894666397746291583642867536723844831961530023529417310940593320755112985734184138967595527437944258033951491850652788376080196353946248301899112791166495605705630211952861136112315665977532941614523465575280233295833728770687498309848483182024838847958099329688986915917111994079354526931017047626024025269074923189355675393132030137834350900959571219034513081273544390463515493587087069369727767371772594822742227322619626982462802562307084410911793664150012687715922615423679709525250906354983594310613604441114909518170077620232058366556706817795637490029109945338393785080824321794970116151897923318056471939879939354966629711758424242393795626723587742688783983631592104320526253656543224085075781744691774464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_1_003 : BlockCertificate 1 105447 110190 19969 := by
  apply packed_block_covered 1 105447 110190 19969 105446 p_b19_1_003 1051 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_1_003 : BlockCertificate 1 78936 110190 132025 :=
  block_append 1 78936 105447 110190 112056 19969 bacc19_1_002 b19_1_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref19_1 : BlockCertificate 1 1 110190 462594 :=
  block_append 1 1 78936 110190 330569 132025 pref18_1 bacc19_1_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert19_1 : PrefixCertificate 110190 154198 1 :=
  block_to_prefix 1 110190 154198 462594 pref19_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_5_000 : Nat := 121641095700422021068730360806847714369444869807570056034774577237809522621413079402549300752383043960634617787345634730189741033146837567293769300336813705062194142566277007622509694604649140829035060153890101808949234594360130174827863248841784791086310010036907812027569771638873730663728115999930601945117770411211790963175976387546614700115533422258466545961635524124913579544700897508308633109229562818566212307739457864668503956217749681118226878004208120861467997334648968389138059488354666403698858872813947020324855528124913700661978330459988028142469800211122300870763840599759481829757719463887512840078193768889413986360330373455153140188193592141551873345648550733314412966258415587160185054375993164221963369139625622362933098253976728040882340006682325480314879495880184706276556670634864213318597718838013479536172305415320291695604396785884789377134679593743854288584908669016919414585363439406816620761072756554048210962061911608148747105255241965310998605375238167967797245622798745172798551598789836563688653935443314671186231101445288309952997998380771335635992407772095495249217728768672601060004298346931932768358395008383762876185529750944070253507787231169900884633284903446579714851892414066531610422687912418235986809338248286298875606319348142254375152659196172063771654558960012987673606868865924625653223820688648162132302598401536950962719434636955769725385807672062420695222733007586379269379429073943644174239618785176901677616509984404793371004739796401496458460976615237078323852199630916878957252827035458514474699497397514734836823896996684393533929572000366105246069310063613515366985325821819545842573601743935329997115070575954967253781602451307343377064024380505658929350043597737594315804251234590790792998367533356054746205010155927426785219452815225487352473503098895318553646966972366662097273883377909186512445734242185060021109889378829212814537644999005588509416387465651956737838355116493781417121968337191715348076374577701878269844150935480813646998792609850121927737997287444145779923188302313549324326256359550979418315530647724986460297658333022398967969525354115125470902422159227860442147522363280427406524668847808129106902838327746447000347409471051002705506094211014269961651366868084481613211243159236456164090112388916345295042349037210827521114311893521569214148309470769570443871402942788065832177909263898097619566046949580581554741855900977033840592886423968017299612787626573530424828166858942097172743094512631717046038900385366889643582063788437686957866967226250089137958630072706289047822638515378600261187811186087424638727061491032459228201766445191028255792954552171564656451124102929500972830784480991534835772392757209749600517324176139120752668887982395115551396819294431373388880243829315509714733753980433451665962454349381591474825324938768867360039501463331825275006821523389765348586592155365042716250010441180461026771351086781583543854827052262513146058391944561578158801676818241916784832857983749000383429489680422102732291794250383542105100518928612342059189672615416872623945262882173902726816930312262514415866105829074821798223102952505868945411938800732395633075712739908138365210505828097019744549215170276871334313238582214888996573665842452298544856194763936696549708071900510480879183714333141201447693355752535070906489937881571966309041406163639214923207649614319394333506204241345704538989480129483493267622310346029821079601368663185379784163966162123017451597752467288594731392735189689239152807833330379889757955061185097007732486421127774364141042527784430327591179573378880431697831601717327582176740508857139870383134493091255978969013851085270123514853262596983603724063527351853485758016101783489870917369740227819798919351360719155603254626215524714140909274528582021109894699519656799173690945387068844698925480610300106120004518948333992560019550568178862115779781252948391468483151320149432593982708858457941286329903034092326180438995394514131485030784299397125336056358126379328624004552025670603424017911082779290674045327754948244619633833804496611791307924211089206972723552329864232931552055998504143050086654375767655800763772048344924018340099898274997198872007351696298651429750906654609802776717639370295247174227343607905773289425052742114108317584609339866839813409659488125602817509870277295867140535561083718618628641295247843850017897805145870441891798026120504989151843414758055902073952235534046372114197336868901033668428888362607780330948285609207999427466714617606959230497493954115821525005458522856172219460288261746907584041634892867071153509312256283936265041047113344239510052865978641782241476922874205124178244738657704142299149915681197774329929907807615692643179015557228359360332183588781216362746331342869656628826236993612128207794570812087925663756658395960095966985457152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_5_000 : BlockCertificate 5 78936 87677 36064 := by
  apply packed_block_covered 5 78936 87677 36064 78937 p_b19_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_5_000 : BlockCertificate 5 78936 87677 36064 := b19_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_5_001 : Nat := 356160333450733175634725393636843662867584494612143219403073529382740424162890371474531061991251825761256530329629105330336185093946352474751084720962968065256476878105345957802124893549179979926697885619481850411359198720870301676827789970281891379082732945594832661057603143476900530603352104608885342348634968084728223421188580472942564827899376128534058575707792017624600832199114600106434793594172718647645426222925473355236934735568880338922192008745504093883905441279505294110555066902571066253558608793303486908805312864069463948743453361684711771342121987095024036306764120699082255728972483135111815403941787915370455762369643350486732160687752932273451153467699949164163012119095654067682278080740110711739865637186117264416250035156895893874302947197822968109363550537061601904804888600916885581745679114170737839276954813373970082135081398017357629008446553553062368335764662307290742110808258879551256629510656053313105703181480174075965364667392946631965598184213461687130843292561841513569828229079654062744752386811212051895703068926136219525136432955017144359012452252110783443776256919967000059220532553735447031889248062072957623658910754879829213606502836448705423129680147306332707304985239713158341853866915215168404009200927244359748650420508128084229225866570753234672845115736865716923712428491283860960299457534648896779319972132541657282522058559759052199463340100588377177623746010456416236361667523808987274720007268381692426774921479897275755986515300466857949235971857885657119919521968005795969669512686137656487513140126657230967728792013196302834927720906909750781790461527037202598414104303594090987294936837398208032830309933856812999891848143225539514913094123003747258304664293380545808477781163515702627833986391869972752761614667586488123785977523836836863704045996105861007032149695736193824573089125807439112188950797043616234971833865241090023304060981026115991228740155168974900007492074625255890919114317096452541700399392597536529037681494442021708343072222105666282892472479559329035365472349667407841352733179136868929490724680439384264714709171212261870467684644294621530824235129574165980317335261203065631445261929254877748839880153463318004175003373921991489404489225133942221678182103832883651989605713259291399175167113573062240464006213916172270710464575110156824907409640012287169215249533043605041143880351239246434418285794750328571907777716082627640584388395222213751504836093374838718488138099465896660606755645058438335839600280553208382227410973171776462552312830662865491762990900410715981918235290583323250868615803083710228151840987582320345616565763026885422137942684779572477090521057535001589309177132320891268050828059648452853075855338232905298072463180897601770409316123107032711760926081351548462123980263148683982498788219467660196854528048660449118568679867813710563425927609096393209000632329586452018260394894336439882340997398568449934287331914712759933937046858413273108358103157358600061611433700243583337996708474936343159561647324192301446249158479619809576878126805397201633230146743869105926705914427362837812629089254432568429850163715642775795517883399110721464574313225783676898022231430624350578262803948182192788174548494969259850776199046669723645099160589036027764527900204296928870132454247974514700374324124045337201188670820926029952748918278913165694747366710153468424114897225412840745384107417193318680028499666618187202411740399583353679121946465927812906175357139764727200702661736514830136899693478960789256153835731374519947545527512812327205860487967009110651555201535981014354321771814649423907461920538153643243885599946481703854717867269096800841896771745666976891894588112332365308823464610093347218340081566834941197183262270205662299846673057107220824477892903806517646996719909909599782554467096053861122600822710559894762496060727897125223594734845581767305632821773157417449975915566200736076326344098934958251117932044532168444875668020356518242472606275006662113048346018953036237848721881030050720483209269291259240607381252685430263894625627052130881560910356298155378560963158685183809695309015090209167717276819453800665207445550373650047040623100902798034174599955478233235047824011448306633274971329401854045702805108155658807425181989088125222827469904447339428484181214929673625776959321590988836580858137496715269803172230849450192839829020749950086496772493324420109945152022019491869851466518489046212748196219364058373963979406239216413360056012578082075371594021290642888749349261086623785947249735524071641488202126812403981902676353369004230050124213755386079628968977630020962300392176267477384503127080422842597806613271199621806163666328854760058035345877968436869605345158886889767655084165306601907535958443921257240050822644780114877665193570325157951723983454915607441535626838016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_5_001 : BlockCertificate 5 87677 96433 38000 := by
  apply packed_block_covered 5 87677 96433 38000 87676 p_b19_5_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_5_001 : BlockCertificate 5 78936 96433 74064 :=
  block_append 5 78936 87677 96433 36064 38000 bacc19_5_000 b19_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_5_002 : Nat := 471792112339355303242955869739085476970114843282988086376437047722782139664213992631124082211435943398107678119748909741549132558849833655401888186607299419639584708291681137656925586074856326371285563065927819882085081281467777756869291530469832301927284708952756995623289405980054846131015580976236843449519941070874354147921504660557368127000714152945554505278941971408732324844976246292842193199167086789000661557750304293531200651620020991461960693141718399060122219713360721866437575517000994426808656173072876366486970813547890171417350097561208973414732766550843651235605751366048671389826981293858107979370760123693872325367940359343753295526061371869267201879840315215776065053217801758019262150311610173917678062811086392623136356441597889659247912870397349911509609802341541320807175637769598247620856780840387543178682321441075543102388141941750825217815924041214164708881961270095244142497256941412961996986227858126016360970071151040601278483973988980938194562626343775360222861371685325012952859618045409530444113160799233503815447204567654738344172829646778673088888763395825260449304376676382687304915227565805731163863830993390185469933116192575417587307889251486571374858652423726879618783410149373888276199795761963449889326549114616923405086184453979429149364512540768380914648677752563344007629979844753736687251256024076573242515156292479877891993275048005368479633740029621493402543953333045369877625328257413965363714361731079645893097788317162567758770716683559156367326546479083612212962392134851454614425443235912259110683315991941282792666109696480861864774879957994743953561056630176403228468542299583673595534965860922336596271360559350310874580691773175540670332334600084465826405163059709338153558480675039496875962639863249095815106411380379874881008888779552279585989364937993137312525223503808119025799534084927562716619207909759325094264168327481477778726532727955717533774306884771613931394812251466029657666057995459077132356536312483713084065703583521690680549310454363028644820929311496962994717869272155581190648229927485829840961465081732956975767879934763751437887186608157767049729992649230924167973766697847549101970760737151715966147974480758640789290817469236189225354689916955056821000352090702453933231699145013507892917621635082920535913196925732225672091519110264703186643167651144391399534309981218146000754541607367327560954584992627224172536436330211974000488641643005422683360783339828133807139430423144218162621403846349077505631306444877067665914252482616590977592451731040117011543161810966425891856118008108949261951169014800171724619119425825127949568268539302828125716243142792721044757231920551842823327597975664721301710179298358622195095224034547088856992399302175699550337151737239395719617290299341047378375981025571747333837050932639450424017122880475876449762168628759269286172307653244814697985129565646775899292426078856697474314159066521263670813014238696951464320922895542315183908298100906532021744475451331688261005309546824564627228607709373476540390081757421135459828027460840512869233324787267259889589368942576018716272743700025142489878872978480258388875055403496565486078700963506922651762273605075339495103280609763540766240665466451412228838589115319955103920630902655104114720262272295411672129746867610087013310031728426256511346179401695868475291416763232639490554222836546590581510113354556463883468543570281066026974203107617105761402575585847413519531239784168262822881530426099746234602714410288765263458252962708160326347923555956547083207776622028607955899648248256257324671407019115573162988766473486583445854261746640803089484725651198862818420518229831698137890560215930843683203297226409738154442316377488233513931355082676648590126853920805904655597554060442610537851593495223683181754057480263304818613409802139747697971842205932994108195115085373018354477026592648782985760056350123895197866076452022632506628790188723845426311474434134346253761379661490520413352708435214971927578883683138894672529364607370418433325465974455990295142477696470422402342480937103730657640005862759740303936967804879053793320815303797609166549221789444167020373634598089180299278575248177071410492228502740749488941943946357505959406734572702826936882861684470455608530072911647303194742570259775359462119098377177383675913991599014103132850078231254667758799808987874870944685732393884869625433573342577314391841551049595624609531599718477069927141618754219774405642103310069434126175760569616244298077855134971522046696455748663486189795490070165444913193110185412647344914433578267856617572074407586277105812853806415261584470718651548529166883090649543043012798506300562551523818511578380979649859116744426887016105518357999129812616350857983408421762846720288214456618381503026785948050079190392019659107817791454951781334843392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_5_002 : BlockCertificate 5 96433 105316 38000 := by
  apply packed_block_covered 5 96433 105316 38000 96432 p_b19_5_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_5_002 : BlockCertificate 5 78936 105316 112064 :=
  block_append 5 78936 96433 105316 74064 38000 bacc19_5_001 b19_5_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b19_5_003 : Nat := 9069832726800038569531161462902671402432073452672358602368538024774689954557474833613988534234096844809596102003597275430465409346425477713544629732359404954263176781567670365535740761144522467059177368295127941175732289021216587493514083974878409986007150297775569233913471757648791946734748553747742056264862460472825669852066482482923464633253219744912323536186272297640058217737533960648385349593197315032779509102288933859720856628793132050980814433900481035879298821007590000179861905118450446948967676339374469172190982414868690865068844225662258326155614884263212380313025550608416253016325296843037731012186953543800405046965273363881610474658477953400594295600807072824758048429301737944806716666328296267556896816873628254869750731013392476001017953783619214994594183935695290164448620539870015012924196727815948752492004764769722948866315314093800922098195678911864752703609275202274554690774058260166203530281323307900375781853093229948012982992932976833740566071286166213749815911664133814009767275605774124591289106237451224782192906578354687618671103038881274192169323181872394215524247323279900200637378566817481669541696867822846686885570715845927998058281374031382294363619683336090386339759649485454335838873075773591653519761680243420183525785850085417672206093213284499749486790503284135139105679609908808616776741215260597873437857079968882750247649170794184898229468233337366255516444522160825431300962411305042540588950768917509687351474211807477606698135984268045054411049198924924011488885966021729729672394428360072679586178070918399242392930856943058455684822774261448766259875245034994995667081312848421027157304666934419857878447380636146821921939636813915095214864374055591469124256719008504213513242209879168853808438191032550969421173902316903726292067203266313124092940921756085403903616202270620705210520736740098550898742690037617643022370619244233146946463879856630040982686552010452499193126513145557312259158710513393588418727531436719008343778118881579807864171815713712552771234373810335982337327483989540628141879448713928461372703145841990527220701615306333424003099439737795267430520579076036921099746657894944708038132604306897711018262400642942831064184426395964445080816692146316014247910919464116624887187354467169882013407515166295912180543994109780551332112686368774741225959521819963059660224644781131613520989251238182178844450904033874893976575724557421529038510939157164432575483856837949249939376606053515724017733996879248572226388283469723750784387832758970731976787281780288116500464646198241679612497498823406333495102876015545219540310167187446012461819273629748619967979613607235289344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_5_003 : BlockCertificate 5 105316 110190 20900 := by
  apply packed_block_covered 5 105316 110190 20900 105315 p_b19_5_003 1100 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc19_5_003 : BlockCertificate 5 78936 110190 132964 :=
  block_append 5 78936 105316 110190 112064 20900 bacc19_5_002 b19_5_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref19_5 : BlockCertificate 5 1 110190 464070 :=
  block_append 5 1 78936 110190 331106 132964 pref18_5 bacc19_5_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert19_5 : PrefixCertificate 110190 154198 5 :=
  block_to_prefix 5 110190 154198 464070 pref19_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow20.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_1_000 : Nat := 239585538398661408434604147054261644207073883946006167245338431969664255002501626310063700020476046962322900686960618626144859486220737144011121934335914746249437220711727428316937574424203402416106474247628463537134660853038044380917964125960557483838284720510739484148277605061086264430534550935470733346451527960402150273291025890472136141423731706490242310626358956126218538204550486926477633866353848467284285562181067871360302379663396766098897091103279461532000111004983960569442719454908563155405988253084071023600437610904313380714983475656486001066353174045420654417112318013428655965911380667125527337574739602214523966265641727485381111109176482347449012617578343292844795002283235314886250188205126935912328637121257088126902029796514528700317646108149633617009455770356605061178613650122082911421222095877225888429595852531931281473590807982467629052500488557335502597684721583627901182241769925529472493018079320474145450859059822013458688586115830001198329951884912659048754112201062444048651978639382392889632149280406864456248046477893724231323089664697564297433483273358369894436365162209663914880831004541264345311054367972525522325027519988455215713721373378233885004531759245729038545202759942617550799792200160631802262910718846506967457317605662885393928590166377989223263181419116870406143337505253699001486663521486076430364604495296339665053014647710144295624539638269894395029167078915521236791923923357331708389293654742064508995690213339614341846123352785121098563649911812761678652730352115263971659208202161127310150337648970652612609852838195101073479690805686584699382300042289338276652896629844063175193909617725668555532309758048777320972736126641062290430988703832479999319038466485806309732104982283493766203603199198089155619024857047340559244043859781353399577187659374446527843139255651324421702232024041416018128179202134400405083532668649590042811918339844651432688238703654253250958567034668153557448022290338801806014500036115581447470296007182972640581568923670135100012902475003460876494512903527908118612450197254734042379863296493038993616961436718463983285201456155340368411043483156534193846390148246047499912708620384556840258056752484235452242101029825597295963982325709577420540038949800792762711312768444083394874792009406831675543937414467981884611714314773995831057634899209783406079867215346277655342048619207372060483822140248204711339783296094872185043815682828176978013009746662983216514451689745597638075649065449229171878866861979414767077665373416653001261857125254834072903740911077791323032482890539412418700158541591926743657271832905921934659661043926359480411410965004000719477972869865784731552147239763155394932899449585527753686366175377989798873040960118845735765029890104130582870009157796351489028687843836758632304809224311330488881118192085497750954513154121747772741581608723726806689136746790061504689377522343266701873646129898642508768929762821181991561905240651916508114405348879049362202465745438084578219083725746081909464736880521416483306703148786788395765329074942061193087680404423545039781910472337918050431088072181668296012946579558028133071305704274199352925396435801172793909399932436556678365380700757066136076106863978215304302939579389407413794511935418986537371476296181521035105031905526896572725387085064552055554759779068837412142311836507564626351697597239252670814756185776023992257074812586986319235411393713836677053418906004028286545928903681318620559663635569274812291876446329654090958330908541010744893457402768680120852313905799556776549940532986530885099538684947271925661777567996710613049115346954252964392312453378229151400058772139896344339743777352372753443991281828074951405912726332524247968092348702980502832637063631390280542426979992082076932638858990981278184100335976870947498708759898778416339537333987578211259326119445628854757613330160288596370510122336904803093092420974238110226438018210653898408218423391242615024319205321974593463297761392448952446437260668751956604242365221966144862949439279473208495673175358462499772543055416907738326784230168933010560289289339768831957289025017189408918075214240566502309936900925899435576341589378570428999526850293245027515531269759051454681060054976485234017340489674617777198833584395690338234655457965731865327457495560202234289116669587635395053945128888753667380499149237790228299679461252368694934749739806574085394633424195983938686236864385768465273130758374512940858334929965529596719251616286272038872243516457469626427695280760815310619030719722657044605741164824372125593348936890866177490179976987730782367758219276576700420168787329931712702441547114118852356456506640646415670912859107551006720327643338314300756314064309492849832997098874753211006867932893712126427046049473029442154905174400696653686782817742345730438880886784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_1_000 : BlockCertificate 1 110190 119123 38000 := by
  apply packed_block_covered 1 110190 119123 38000 110196 p_b20_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_1_000 : BlockCertificate 1 110190 119123 38000 := b20_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_1_001 : Nat := 118871310926923895825115304928453962456787035154338606429468130020158099711796543170596781678855801582469854671229790871982430026750261099531470785311335125831846035542235174199436653194421611519939802807959791934972203554014690284208358773421294877960654014627461842968582603278669446014436721119912931169394127922218512911847866647503856483531725658988623855939959201363039175291166012239555914936006717537173277525658025666554009418557601669090670541429852573154808099621973964363784779007783580032860410650184104784419278233549940410704625593279901709309278894901737112429364285298933261219522402637038905610794313188146704571457993607549070940286944122249085465727127635477603638486475237685387290063833037217283253792401986977400981831016932371659064298894585785907661822590921571166469943552115233927016497897034736660937130390311882161878908613540800895105923270550831654647483564441018313071202611438213362658245973839146672076978245722551478879879751328905283077892124918582489761289932320942267608714043342617937774446103518289795714297020776086533119785139219687566443317629752559430463064640769681839016273672962859749893183625573422920916307120347884548066964979132723175566034106325876876375661001533446248978841291297075413142646472684824917569379597371405966402324400194683326109536160830369234338840725981885214187344425516759323906064778065270397712403891551455180159050720688783719645107007626975433876002817096912805553734790036522445538709915479037736735535860364258219389245616152544222889771351060372155402236687321961026923182698776700530559992531810240233159573517533871297214814093087945132040151221632748574032617244598075136456528576375353139168226783042067377391431544077233136785155025523699483241909059262569229572509343928960710151333577355418227019176810139947190224933549386531842057555228814091393571507612578825738704463616706547027010741480655935962740306006020559989755457501691230753877134804480553086162197419315287420498975466189765233508207225527933281895196146426879354267582777167070516706935627973546267849117406008068327309948010656912507256836945211146704587557717083948012349200684298051541606347410992416781059178784568446106884696310079442533102654436503401098578862839228093280098302210416920687282131682044997263403386765020680115037382225609874570680035997240695619095463950384275735799460200222216235265627840475467665746793068864012835611149505170482898238648914386537592929896813693974144718368461889595743109175883691781817430182407933313259378832122679203319356453910938869696391566047544302034887887276833902818414138987717044967738044249065047990380166474894566551354674306853594767088335457791571064388699611784596921608169665677310779477690504098961055808250860071175450471215537903714903036114450168288116137940987376554433319205903263210550641145286413890617929707285020217251022448628122982081138498135962320949202616923587113648123552126421837804232902157710420273896593476914178959532193371246360787539624094782906936256453215980965505848934667132296466752745599644880951305198814240624857850887722086907428444640680003606054818357591522514114158480312989153897551119308474861695153213888222808911427120888677371385945666955769859580735527705600203883927613937711147321018164159157283111047274260881125280991928981283132141025127497531431760275582082908597916629606037038148557079840658769885422374142021859356259560744455533725574334098613721607240486485159585865225118048315746172303774073034713301829821908171851117153776049823843205501567645224093526182070646857135426472866132606986642828421073695273293039119356896516449461797449651387758067939907856694405107175529846134692116656760117340568444244789015680942545246529327074578293041369436101889485398768806749746766870216844262707764625159859938177084429662047734284049367981166813196567962874177007321679497080628034705497034466629283367449701647307026004260630497719519878200673875025943304269874694557061977455152662198645692329609292842877331305594067674277338785175271633413862331975931624708367027187548867195629872105369143845737302225078888288203962589179031799611070981760404991975848189308629816688770253519786467828910788694226167786454728475186568040436150151519819748168707453994368097230627982118701511935559046863453425794597752170321247918945886835070191255377570148914590270831543094808092945827551822203739027005565085916688185872681280180589849147341509092314705791658899269632561680024392754750170484970067247663835965977392826687496580375374847926840930018520356830913127766826791805909939824017660812380014850828583931212790349625542216896408011462997957792528665019602460428393195970646469266509022189521412096824115892213093803423252309781778089798016128670665942684811676973214279487591418585555871052658444520346422360614934607180388708603061982723170311067664640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_1_001 : BlockCertificate 1 119123 128216 38000 := by
  apply packed_block_covered 1 119123 128216 38000 119122 p_b20_1_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_1_001 : BlockCertificate 1 110190 128216 76000 :=
  block_append 1 110190 119123 128216 38000 38000 bacc20_1_000 b20_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_1_002 : Nat := 235896049057202925893978784963601976399925182299130296798715522877806176503568959303564566237124276600777931460978377631418123724345687133975184197865672791235418381105368959079637237566153454021722891082586620934841190939980129699332182452327682673291119026797763639803615688353297703910617040924817002070462419235204282083160105607576897152309578938910582429988421893024606902891214493414762959171493455292514392570379535375260940474326326585920155183233860965327263846863911070087803193212005756633658295508269714221526605948482447891364617639707738163452722309613996226951693059920404111935170285246656642767508134934305546692011175962988597561523493029813603367031784646688994955158200605492046766249402953268770691704637133067669007341847606298084456890672095891508302594321515393380054657388778786618595529785684078301945668233273133707356051288820567043333946509903972117200546108135058235888031914273488358073333041020626358038754148353933399718724308017149795558830907624136154403041888589625069697820585200230135085328184523430775182584788313330379902360465276031943149226405835689003416061156052479920787272455303235585020272711958652284139270367902277105752421128577631555301719525994611208326354679794044151005470690968335640906335531299046196016826858765293077412663276338255311474157817671485543009499089440652762670039887110491272553483475997701298369115529827185721025702598793805822317894501775445468005529901392009622035820968202918267364614070042840939910782839622235062079457249081645554390360182792386528331744058649418406238545595877270826930306166851364699337025187368092369506393548060924317450571431162716031642669335009835135813440024225552487415628420525961964834825279009177742478649212623692527774271824162983280081700617465569479355973513817798089879159041430326260559252591606798084217839282982660583040901771394908307310594024839264942958236820731648889788923585257064945202724812888815305773265046332507284351408425234017523171442867767088657993701418701026121672647495841623792045465898642183005735427977958005062795640366838886883559417004204415814600864150500707602376309827434416821083742304737516908478448273847276752225462915086015233390682910034101688066227536258565769508735068084917414414099214740691374460216408010940507718889110187833547322046442665824500428068662158207204116038787577457129979839373183446703048095315553768099478705352515894165218085193587818657687407222105390005637098347323571183089201402112508320985165670660907686921020122343814050856767469045255448892480509422481884706535212755425609137593307875648579776236843798966916495858257587208237691307310030451887722492374023888549908349929589222269824310187819805226934115028812655409718174277606571700220162828244858034456367897518221247465085629225268725991736112465350548536762083994409053854167702542075783486539016806005332135189578617856515587341843087278164646205039191109495575429041975199167153901288752853103743655527762907047503077234606345541582559177485659936790308304169443790420665266700905684747609666264901902705556531653697956694793568780260260738214960190201054744355041872485481786609092460113356859106008910965340473713588619853662644971173485058401192093943820776163339852321448264102821548282299122984756305605111552072566130637260647192059447546423839408904407605132786943951435724019745345945733337366338862272591038372704854498491850505505313773796522173587062206247984241541464180219138405373191957500981105986003519682882652572788271126903925054465199071512078951977928303364085762552344870418468471607478756068701041669957015812105744576985987376486803222165411634592736999387205967960040893606519746225797466736092534968824944213050856341344538104969109875332962341406009627769507830953369483824191575341841897571261430518091635984761605653488966925146149736566865765533628616604293902361690783110999537321994076796980631476397108536925798084834095918464716245166467458796111933259252241666085798727179475887454990332846761267381338776342752403660363975359993079726470694591308740054139247886568768609198528971935834854183825732235472064377619638217247608878429334322805896837510221282601968980862182644257168875074999969888995673824900924311303227229777678370672277245839178984344680041068895725760245798460243463025253302454726677999051086694435942390686317633370586726745078639463971578695680341022675350760472713842772920564555709395789134027274455932945277530110903669608103729087616674760434798724880227630656454282338028552051869609362767180524485003296870073235221088162919577812708345663031686505916142770747771290336687002141340683816176769023871889508864694439646463729322291099414913605023572286934155500843589624886864533218273287843516780728931654938821103481192976309570600967998135560178622283428223174525787890179237128922955670702713164902326777099321600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_1_002 : BlockCertificate 1 128216 137218 38000 := by
  apply packed_block_covered 1 128216 137218 38000 128215 p_b20_1_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_1_002 : BlockCertificate 1 110190 137218 114000 :=
  block_append 1 110190 128216 137218 76000 38000 bacc20_1_001 b20_1_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_1_003 : Nat := 236362175743524659989714959528573055919552508656811826780859947239186113382499493085633955778508078522550005077524999022134394740394988115649775715333626794711571905453807807724426471372023254196155370576248666948981746861364163768250825807356034725725975342036695748702920684429568094664695266268221093657727855189836568825097101476384337641885598436398616495684857370805944910437904971883655001764785935710090085667725806914663475847576235035388306008094590347913566361638701479164782786311949877404000591024798953405168683152610384314865549675282490863014459378143304338538704120222774843578283614130596696631144594058762768545447486850673696898012433155750865281598129902528683779372154264796449607931399365067753724652770581054829398344129624672120990515219479587111867853490723836977129185893049247456412510182970349100789691349359234537279253072021301775877015717904580523371590164343350952631403043086421772619792560961453924668901378235219787125433228324884698676381911398142549966956083325004910451548911532859976925493773520665343913802313357796551831420820465404210877831313201514785980195756084213477602483633579730454459747455114827807437746460380836860929261002437747617610364250296998762396400547904198891112064540641682518419584783313592435604271452460411393725781491482668306021331220345440861674986565082013074946252938321180029877347599958779777458206654101065521995124813597199290495873111811567265471752796151401214921451696975246227947227573273627310211883231675842424561426549791468391568867861472451055909019697539403606778578343819892342366791355135960657281893848487403623143154690128507254274021621311731938446189859076104299903313153530079915540228126754324458656824880358509829720982281494633041398411713819785272201423973935590743002608108431087272207091393653979605883339908692010025927144545117057584056611786031018360615755695794978230275446010645132674809556759078677482617910502147384436097912629734925639591826719267968870358450278045944987426073166225885080382345661816021955719923858883056229787870610395495630129539389123388544059957634832770245593160862045406861600417868837433468231840802827520270115545882631119630048945421882066691541805695054796335110998669327254332005547898526389916456563237074851497461682456463660677887843753597567459675318639290077542176646700736070304628678735215753637609783000834889426157570656955259125432787485177141644369092992208809431580217882153721263428207285805623548960285036791368921507273839564680196852056340056898064007153597221834598449676454279384779986802196496547860614200913461382234790834929663662787462544396992385938454899286000403639562772562071843609494686634313376037954776599350187707044544683005326883301638027506537423341105525826558495545854128137524114170089959017756793694713973392866912804660610435499446645468137165784283955941021247921234686050083450301090637169740074653489852340202629921998712625706447985669892699899972026816771590379318221502347870915465936940277588152439094534489590237716301656586419302868796109389089660826624569665490111997943051475251821373582622081425106554713646914705914409392125260437762472852586270166881897167764708466852538004443270939263787393612700676281390085231059294490462493210183745775479003617785666184012967879524964373659304712552796780578161190207477198255901002277165567409236782788141287175031137209262497119809203831336750863629601067467528448248656127935225994389054117985767696820431370704893234642824853612238404290250498384977862065728442899761238509602207453849636187926208965425126482140260239962464464152593459484546718197058860603194220819120197529025860041637784816241719817539791505882336124067751168270070864223850959537201126743892689732819506331864312927131819277984603172155915008628887626343433658854382932606951478310273035858910078959022863690843956106329080660704213665532466105559359081204363367424186396786456097195632946684047778436235858929737997018596288111649911859676422570302404777502380284235699069983509063004487237819993844159818115669722815689538713234849811569532187447872336153071072646228422771606496006673736798219884344087641593126978356491458483940906278073263821580888991276727729637605524656153166345229466558764176591710573248655100782412428166031387114015462505980841269186844475378577405469673703190713380855843660661359297102340566494077800796573744995437175514140041238157926179840387875214584161995537629797976409385630075119566347032104766715271164158838974166266764307201809054636327151442285907455260961999789693933824280086862973426361486135485888749711140367622522398732890846669219992227107497354790629358343514681046206323413055893599662496706528244276754365449836723169074068957393733642313968585829995719824951867610168556370738362704339189710820055735267513779656573904344474377426632288251950054195461548410368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_1_003 : BlockCertificate 1 137218 146233 38000 := by
  apply packed_block_covered 1 137218 146233 38000 137217 p_b20_1_003 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_1_003 : BlockCertificate 1 110190 146233 152000 :=
  block_append 1 110190 137218 146233 114000 38000 bacc20_1_002 b20_1_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_1_004 : Nat := 17648963664507836869171894451877680199939699053281097241245822889601459150456475252711595702223280995060438965196703795133031199633353741821355535773299331148613740362633732719488227094379368567525477270868193893402065860807874370322870016407558359625722600753060919665873339419877469207479454295920821176031752275732160812479178090364824029129535104514939058929727821652488592045555785516243123777874836148907048365283104859732404625783116898311903194132878915436464191328243359512963169707199708523597046960236716096836882673825653279076227129025084047634590362781712187133272507926946080233483041100666072687402322235111365290336064056428544931111856122463585959549000625328324126789025435897556074668725878187977344836421567877315234535516424458675169350097087334346801754688850430644958272450718516252051054404264205114073064191661914662664027149128912696478774942583100715866841063321765634860712600004105476754465011996998081241150612324163891064394992747313593710133343564621427789814929375395764539573796646546195369050304809655141081783974500317202222787170341398577349550264682041347972708909916994692818208828249840313794798624901350788379638459265654694579805273515267093458273333429016559664933027854338317076968836133997453623828816946003055289298638464526716154225871096152683326046021317658003930773725677542912326036365726977207639088871664453399923635431145576978933203260687853668275225682754347448780189491781008167100829322033261613561212037760649715621093204529123880016786813408659766824387698662004730911719226496459101291073618937112769523347733701427005812521894696085936118534515548587615469899290449060659703860858333729839854951222515803456501889326727131542380036916927156639734042004323267185017849941787753235385964467853314067543847822597391312024700867762844574046897533251655759273321178253548322050382565932016845949929273579821759385344523647626286263636286555969369420242353037678090688731529503039121135737640944551513211008185192364244900682256976128040282587022141683670122277329641151775616391277926345427406026529776864338139720200623729158890242968754435024470237731390174633809798569431120922517906873861869260041658000272732568194488433328659276861646880550052148249591295998044398520795756054437223580953532153561421913887807615961274895627707347301280912118672434431084147362944915704538499248074017599817451850123047892271096257453559270905121098589446826660815272675191759162458240537874117650520448211115746718247756067067093995029917052043441814850374593598048738708883430884824787349163861583958841137716968258606836290582036963776147266639876354992123553404035758034900603412135751281648933129815409034011536882985574269932087826477084252750026763565490788295829869444820327467384708305831093667068005241458649144522199615164744239102191664683286230391380936781765792853854615923490996677425870970867328653088809183501340044861879927134941333271758437274005734842549028260708892905918436357127665164703599185314023095861633122270903979580014610000935762619075090911882826276121372369843838762903773937524308965932311618923886928796817805744285213692001249306928433907735005300588499533660504225358870159067636452690053737024845505527758564353892729371618532913947931277064812346000008487760474404118283542322713251595369603188924254812480765734006609452023674224795456021475031843653429618260669392788981760656812955889999028577674517885843891079075708482241664095076897835938704772961857368482036514501657631421971816319212463634957832339731430241847849052627678727524589260667256934450908200832314182370758383513810202302296379035655068394109170336991541200764068915107960205128922567169282078361932881883092082317428078586355192936918491691674637090765726376638945184936606955235571355148642723527630212924747497097161509443617550470782221373873581821543398161803386669494364532983626875479369913152135087135621173022909166526587574977981690873745645725084956039698418113428956811396289842534648460089871159647379076682419819231183685350394453305212725716032433661451796122392441406126133271437858854738348540404460497274709149173454520564437376605485007595777478579855632221961718244364160524487810292312145067279821950489103921418038094169802294099398485742780672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_1_004 : BlockCertificate 1 146233 154199 33326 := by
  apply packed_block_covered 1 146233 154199 33326 146232 p_b20_1_004 1754 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_1_004 : BlockCertificate 1 110190 154199 185326 :=
  block_append 1 110190 146233 154199 152000 33326 bacc20_1_003 b20_1_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref20_1 : BlockCertificate 1 1 154199 647920 :=
  block_append 1 1 110190 154199 462594 185326 pref19_1 bacc20_1_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert20_1 : PrefixCertificate 154199 215973 1 :=
  block_to_prefix 1 154199 215973 647920 pref20_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_5_000 : Nat := 827027363052642917152305150423533317745019566345797700795977311940160307942349236308905613352519742150052352067030645215793167654353993813704329433231767923263706612229667271209158111764662802240600297254969330683390562990945339217418357957733625914805836024802592084222320033678718163652056804623765641539332600612433416145223892492197114452420019537845854936982717279882745133123373192941355823221233364408694802321646275309042370184598139663454759633200920134285368044396885851467406541127539149111597103332147218207437775952339430992799923731790004669942101426036146525152557105586245556191541568724295779286815762274522397187510948696380011224564319280664752385512292265963995228522505984851041121237346210683781024836735329188102228981276086586707684441448226740944669795610233499583763066021626614661055730682994740408141042124921438122660597421079167898391496088734151933549792646686144405293425485584169966092674457165781771547861727240041498996547328007504308601625086768899289097295954028159935343456786975159067266535574514806529084090239975474318982110291681974582241810744619566662488754680630890991709348768759876741138438703473749196909327141076143652442666119916485539456707464604618752900555359449928412319549623222344110482159920874685480059835355090548102747598526152748991278114894655373526753127838750059987560772559469149150493415669013765567253271337719550048113229792908074614112572221957255424707830267438070545170659263915558159398126097525748365685753966840721032635862159375837018340229871625171666255741030858043269363357153584075144299382941958314625329845247470547845296504778270730713322332248929417248979833398934288473582557521267845807831627797701434215335636991541399693244608142560621245618263844700509288430587865361560539061588953567803597421702276821059454043844807009054047924372493021721243862859113428249544743456384408454542311403990687209601257704172122623771762628136319499898562121241623706753771676095157864495410052994033847841598687532291177471061641587888802159438176197795246707921468181242165946644411272384476667041207697194307011823183510348121063780672099720804428602126454388987369904060233320195463705719060947752839935357727886915026228021763921280127544968527140815914277042132496257839500281188873620319947079174567414220786917835324688881992638875447271955862997441904531612018202860203942809326098704306296099264445198858346268343931378562476664378957974593060234418055258178632109676003535766396526023168833949322088190881918271591704902041313206448290477586026069291962875511127793539427246750469406261637113168473519907902465259771665682989648158384226371608143596042944631111582499310485005624783364098455775611265262304361678960696719059476289020115910325059009318538556571849831921558903571938456538988406951381043681919162053675068328822718508328905899219656054736848960060616747832885204719404491891560183439304361160198457660946891186576183663558603238654778100309763056505969487706464535191417209981837248379627642166421287855159873583442238184367376205031459206216020870333581510241155516720094945568588606079465445634379492288977961575266139322742060067351929969826980776017622941093507263136447481113574126493951434083589149945008464125215239765835213410630579767970440505961896649331000376356062146791103992617375698333074457360815962848861820366701873171502701994725955865879576112188781263743497164994656635199686357322389306345974605336341768440846206174175800359861209957096979808276023190833205680822679348316326878731974789470332007441395953251482620334687523653410096785989623290588556665240404795390427390049456514870977102262797861743032243425659618366242324667855974758096592450355547584335597403794916231945748581467315982982135679303310231904379514492296802696142966283169448477574930784585525180731972767944949144576247651115555269583462154774878377136185986422362901335291582788262788284344305472814572998017827124546661869290306500099714178561868788173450683799331423035828985931612883339201457762420931136314220483350867642433518835354289192912871976459049690168908295141328402416342813183973717319650382968303511387768791223383150592525725908153695129370692380641213664212602653706319702098518739296247178974768354641549991134351227328685274733306998219774491985017813909939177090920979886521922151941690641178193249094269217585337879435916127780777139743710368658765037737610810512695312804515759701258835082445112700735545269495107161839108340367169753010921887994598565417325614221049221670791012199284360576328225676129481142018344984479323300175650994940753835366245915660911097705283120346774419509254045771774932993439717235044627080316741408855021744208585894753135616166399857805633681051549438977063203495006129099465803884045389019304824951697092639802741496941233441686291869364350056798642276035975492994048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_5_000 : BlockCertificate 5 110190 119171 38000 := by
  apply packed_block_covered 5 110190 119171 38000 110196 p_b20_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_5_000 : BlockCertificate 5 110190 119171 38000 := b20_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_5_001 : Nat := 117964281981479462027789872051314512029488526142288872314574425258350819342684340760634926396076115150088276708996286854635581778677223888313366150878263307499114569083275621219900124511029421802686266797936547295070248685276665854664290866001499026957611564897776415599461609405278468188178409947236460417472309524345288943824214663069810913643497919083282749794537975959786515952380013287439254167911478588933949888177994215400490778123174831021063716662465020635747403404769315995177784866153164380189549155265553794832320161848253949920151817290831130423854377181551183642234988575315024009395013457900463779591693652797237148113404530911904027688104546998520679571434715163751922378548160045036924672851119170164173252439675240870058218690252644872056889888238075310303242479516013136286255612095162957993179111992149582612845327686859536882229214119709918679325345638401372029493795761585089406936326050104102458289569927478859998688222055251521286765208239758545613345332384730397241930731511824002346789601700296609870762147063053319501726036790382320049413612442738574929395182306208435962008661422481596453620754143830135782471281266616861481808822563005238271543745916892065614233060634078134530619936099469280619251726970141770011107282237633227048270772722850921543959878168409564312591257414588707115075977230955613413972326673419313115167959956214357290440766267935423717716787382891121835059074497219163574081655611626337196455883761914254031227296741615485699868410170205209193164033480643600247931704020957303643892108890403865127185313544897105063363739895833547956918095698222025344425749933271930935515076097890588485670904733422634533735724493770582615677151205412753829828778002202132510868525964707970254772661927705082700780460004680457761610006055840090976029615495659508935938012444878399671890053846365941182867177170577043474616955144821156901465763331833718799885219587899434994701562785824103995997999335205211265892544982531702785781946647874748059374294008876137182527766380247459808606012968900687178020870624992491168513021147447701008598250092541321511525652968901842916913697098668214938551600565578796585132838126202095312750804162392907774601873957770670483670670325837974605971228832776170168688096688946625088088221125920136667799384456749243654872090755939553627709376348273443496166459686490451843851610110576915260909218696213092235732454694762225717982826831885258572874881011991105195310487876343477761148724300045790190149534216278055818624687559913660951390436408837461339179539475617089742888385582148572101065322718977141871223869793720513208235411133139713200973962433051462768157803829206891033651529461080178504181315698105258896285611096667284003441194344355842112406414483253893164659888713957032027430085571477627928057544760750486761483768036428375636629480376635814151889197646453566917305529423715276107525864839327293424833149500285989573793473659826670626670222032929052756969019012380810551026175997270744528675282427021827061185762752660233168990048842244982861962017394795651626184393000493510390118833487197890947223492989474833509160039885011268628591638919427243282140004441087408615088066859801154199982541840597583564255541490889972838371610306765804044955471291092264210824068164931077262318440872008231151209758577544004479925952113489329565871991532142263517299826759489365867357744722156910154741501964605220199601800630007034129061237781747588222856957454946938621765217546132519396976099822635658733997260302179088129730415265378943623437881394450732642924714174863838644968428792155705776026782980312593643222871732469966342994984068726988827892289842516331898189559180417030783440424602996526427760944361652184073920761427835405348994259094732794379517706622812426713107212563243663975480857354362818690279911454909236147828913305035924997726044104720746461792221237563121330774082569608686874151329353615965453252197042035169213191455181293580231462668950185504490881019868706330377110488322825313941182411371390418124512695256061215473534725828871550244188631023167609413819003795429828767215740013919406909063247212040014512057388397282943768599759147490291744718271014518958966015867168614187395679810286561213662744914520519564161242574024002725111823989258025499484062042588112457062084244391335655838404714707642600531880051911469062048354570303079982143515041494415621003597422975076207983720502994944353669616069709959148401225254877293352536031159371192530523881850456829258882983122470744945453686318905975288640932781961654147005648768158520633762487568781737881610412043898251979239756781282347671148811315173424500283195754706823653597189991268596419738239981105638334324310352775325074414490935375089328878738908719590022619054418793038796140248217922387031242782800710739215661687046015829390492012667282991020838335218176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_5_001 : BlockCertificate 5 119171 128108 38000 := by
  apply packed_block_covered 5 119171 128108 38000 119170 p_b20_5_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_5_001 : BlockCertificate 5 110190 128108 76000 :=
  block_append 5 110190 119171 128108 38000 38000 bacc20_5_000 b20_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_5_002 : Nat := 241426697436139779938260888107319546457485768061815415222796210007046136757521061960009567463082997002840545101244624793938438909268207759812566261891364554533734524118585893164331048606792126515666252730073633625768412433332761029083166004269921712983949822572141931572725676343998040860145497222324981900605801373572559594258943993850830248844295252445102060758257973578410925467362088192487076551244587030316446155597678851351327012106836318806229077637294736468865298867756223917950266194986555800093224655973543651854743472337562340226428246440714365597416428586299298938075840882421995307050348994880353807220496554450116733958966445791255667130557765179659271443257213804978722939052588394883529189199483446249990257827287026528281215621707043660829486728131965122930560862175230171414053925935999543404305084914709668370650030488042602920886256586311235169136654870205968114663813354860920936367975927407946793913120416388839754191976974856861652602748173789320849165401917246232674055027143228260904694345919825493756302052155912005064608660323239845313634116077038661733082401403934859816516136600856124837465074567570343475806963836652280768768769946224871855768071611199866424145170806388904823503178579691053090423797268375939925658432543104249174034376811213847752077892426849896402128897711051417135956349753447341509553250696387277582824275545846726408189056108945350797285387566782821922210077177121302754771022108158068565994263942239002618596356058283393501266234213719507284855973110722726785976048758026569196102756472851509466210450653126925891988890013628217178698027659862087748834465221953716732910310787465702606403263759550591857135949686219215142027358915715511186379885275767562513671245455456287281111104820365732510253770199148391208602642140985189682680818246085423231546748047653209940820677035849415681348939924510526153213842088927808298836526701339963914087725883999203452618610033018735508962078372464622781107274350493646148839106701852364500068696050912975431477404499707198673358554624734504507007351504438688302255814373974900011234589667998732544041550119788027169065328420897855375604710513736505013471110872756040992685474472941188127998922410027688070689178919241214114763672069432548638184753869715035498893559051347359868293603738610211718398879133294814787275820807330892893949353872237426465895369803972937633860697194729422564820916524551831085050911714631124016691382550523979752664523065151937711112844829347481365097437828453445818178342634188416239332909302064888951588956807863302018080166328349039603007825491995904528952363880170953298735838182731957840203839208717650879578229466693917633254134274521126144659369376425047301612314479603243830573514046513469189734970023028055080012201777822699775221951058767020458750587190438164974353580259368907397348007589056213836259213005133473677028840395822618726421084299750426254495237953407354513780543652480434639147594995275730509454427102047676158317428961006068012558920439619547823410971184990693438208261919102559874397319362115429144842149436024864920731520071261081309466554080919911779208407601213018150763873997159344521823444471021049949833785847724496702000633320178883613123054688144343596501373336923451083418152609992634350604549401486165859065525584320427625838489591328927080803206437455714401988750009567529519278737882255112450989577392333571387115125952785494031657591702455661438673327842952262643340331721854766432739954664158821688139627672954592638428442745962820384640162909984875345235418544633275164469544650598002501567336468137133213935675581122706662724274136294301592444632443883744195607519239442959425144355417588345335732426994936475359177193245860587123272121357195853821997355147894274569530767314846560249478678835378443120441297337451894764005468900797576631718989694425989788772150212576757756054152715922736218926989257738847953886222542737404789850924838536302670573115796517499038777209147740323535924734073980306926261679289363452326707709943464715871897216670134213833497826228714689479061699586001034788344070697550505528050655007450219330486331461567177166647406874427657157684878484688139578849504410170119139989411154588169388650499041482613733447501478817487169440365870835148675361978794653137950118215480226928431963388573102335968990885723320781282634974072616130155843299060418043396137621244777684304673179944322875963166733726625369148080830165856381643994186467405602657778413206934009189220916637705136783987015625827730858121626538574722453131626398518728866208542019862239438411753207758306278612638712272252803002458631196485000973497345431334463443490180847673666103470675118518273077777017819204250878282330625957714409825358798762991981782110490356119265028479054407763714927253986341586128739041728116022129489819081814965341383271740335290665861632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_5_002 : BlockCertificate 5 128108 137166 38000 := by
  apply packed_block_covered 5 128108 137166 38000 128107 p_b20_5_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_5_002 : BlockCertificate 5 110190 137166 114000 :=
  block_append 5 110190 128108 137166 76000 38000 bacc20_5_001 b20_5_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_5_003 : Nat := 236378387499347152644307576516095985641177358228329579092216248307123937961432201266353698976603401323192355716261623518502350078888870816594510555701817251427591188424472654170860278157443366464621718101641754926003308364647103310033091246081642184916428710622950239211916251761557725655772928565135756641102619627597799099709936836290659691848103821994990276101627529837656763288353660785145495969005699325614459936472152680850247191328798515605403200767989093983561720670599187798576397959250101097445215352900827761415160491292731805281723518439209535246162071908452427878778053472593974396311440464141674718728900519963999806289893094336332464516858542114247054874819204694357330640110811151819035859971137925988247214082954113807175198339522819462970019323160166857072137180898301886536837056779524080506755951816165127371545523442095601360183865250423373863597921932231217659748551952258922340870496717497861910930414766131907232857748494552082312597648667805260911220810804960358361110355557498709280396977889351879877102086163580019173203075646985581234041445414516776652042148696925966122401141965968437733751403676721344318520900058609179681125136614809864614574126650100875301942910796972376106914564142464985261941913155612423951119034361128246212933250650043212328729009555314252618648980777462806535937221342979318201686766616716757110504178673731436176774810000523832701970165013535326892024158576833659063484540618883604943841084612462399101718782362808740655148910722304776826491928939700908725758008387918326591990813996940393083570763258255244099527708635806964201804218859224679221278994620193068226065030906557370448406788870411349265039407763142570090256161924926101762900119622276026880935169698855552768783560812615793130261223304920453685654531223088263477159342481127025214803288106706284595392803939313244392074333639215645819494342933846540875584742148687234818286812035433908738361347369460839002057251692504138765664412356433418855504819178915654476779443184871203210484457304729107803213041282997693881535089202745812406300079655302626603608281981366449493303201953276380845744221169022767178270709235034503414000538782923820334376641076250656095013693225596226437775667150347472402155150718243378506025554431488435375093571700716532524254091315955491177506570563797057298363135250605412652866080763958046588496560261475495484909436764720240718330304704216104117296064629312210765807313100103063762576108572044236040244752023400756272312957597056226104286227832384272026658989722989223850458135032628725190060394503488217240375360296030746983753861234211084343976210172807993830513260120494877371046130707067672325388844782679566211024307102971022070331899521106665583001229763422927195787536797344429544114847745763642179179027863648051564946705206266154281481860653795420879784164183373970792483730485092810577273803923301544139223359263993573217398853644139181208043142714191219108008018347976379690592527921048258407549891830319151268712370820584663906301395210645804581998295253362766719963779313201678276323941016809961863681941801441423581271687231406803779493543090231946968249787598881999162497228818068005631918115860171901562730404978561342507683653878033661282426925357221626953026201300474836703317853096569733698178163719047670060981438941415228405771049188495047552670313537019278446934745565690306308868390266440155417916495634324471515097486335690252614027958271264148828878016204513121896679522935099997014269544478630871462636653754772352714723285273655330385036900889980012947770989831386468783099747036572236779153289009135969930905351321885708093587182027323390602604037860658653687191035767040359765086448314961269092263712388079641376741032408393776867260349757086755385801051534989148032014655204133736110233358740208655910655297897791481538627670240675391009008681200440214188474943718930315518750573181608388180671493674332785903788455149298340887727270410821154245997240791879389706872900645492049507096859885563241137976407202574255342101718945943116097556105647669647571650755994247140075781955448050626655104738660905161113845477413940752236816833946473719292457638727843594070684187166640376704612420384038776221852868324608450400402780117555938809152581339007711131790296315851487693522819938953930516890463612801074464802357854541714397115798301295424742347393810553211260773519942807772380948688624657836022726108110718069427583074604071613032299307154912268570288434356298209475801806007078513760271547413702173119982001552907366473532603224942039453347046140647760998447717920171319243799778207977625515460966148408237584743824668286507006104914408244767310027405797532543821421234089551881478193474044390511369560505104230301103165405908137917085702055749002783104736556001782564374508113878269844769188046081770964330510125131371392315467890944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_5_003 : BlockCertificate 5 137166 146397 38000 := by
  apply packed_block_covered 5 137166 146397 38000 137165 p_b20_5_003 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_5_003 : BlockCertificate 5 110190 146397 152000 :=
  block_append 5 110190 137166 146397 114000 38000 bacc20_5_002 b20_5_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b20_5_004 : Nat := 2081995547306013816440893450999853801215526932389289354734841097875523862308475129615348194567947454045863989333253564358593627725569496279747728210340219608775231347126174312828243522965671275982720074960356587257483176897590432976596561621414515472359168660491321293622120156992038188960751713202934445525030632466085375430587275094020819523707360131318297705775645537753418212740056978091704773706949198538471452300401948307256188150030127324369908430183989905205614283924741285879199583822518501511529975006431677958332763087376095267069320099337137738031208603125098448951498598254964985574886928041878452654062922138380055848078422521858711934941148070090424905894633011009585494004081872985974958708892258089434854334395547234729109666269598943699225683735772351945344023467238317000604872161561254807578566936932627605489065487209790254676231663430909092595625949847241386845428864935546322651429647016706502685840848285660933275487218604110824543066130202396851728094769569371610806493883606664265385042593264241786518565090909370731535446981277456206966759330501247726052415854870044832383357686104550513736058147214932248415456019104558727818484033207104827587572004722165383705977652766507982114802391989285691904220429622659497213645830828739923608142803014572862091442921463541273582774463400818620365803352655836322135450315619905895299983545077992121769235055193385008023484657333478019682524335508313347658487133851665147490137929831698755553133031115455077729238892364309456675067624687809234974455068904080893598753727775737502050302250603763594816035589484917004264653402804599242212105389301729905544864011511233453042253426039641824869921996090366817106491535618956953022071703279000333054758321866333576728640384964656025034015040017783424511070867865484503041786987882444546850931523947553146376815001788440853379876867837813040129423296044644893626099321687486435743369970255745253958100308081413774992182379574728446495286402642897680291011173128356622892165674836664472821112318619290406443095679213343614992214199948197439284080220199891537794676736493977065200877235054910121797748076389386813714317490753613651934057059221953369120423009961070326148629191646706273735146682721915534999333949625992391324865247477633394713753982871700715267375169896473002992805334645971950468800262883656366412322790130786029644491000345629117920754259247990645247913148346809765830329709600997278889793481812794741233858072597852477838852072273642966033225755192469508830633862611531935794669314294562216539735644753299713281799392872767929289196115158283050803027549111395159798657382093389780794808705293605419770537312474568930309305116774662862391696397727189239983903734373476048125607747573816399536148793868026115074292839625914873940120607851298321621678835080466446365711438844040966722118981878114946073458716954370174968659384717467490954172413833046578606023129899652142854199182559589039730727011040389841994512181062865824541578392765727754399334353364500608143810858620345165892600058249690285695755890351862715755181254888424076448557137172473500739490208322980734747981059455100209166977875817384108143182926666972679074757927485619412095195017233765471111672687984967244881797338316695691296079171273595237897734067862436450257109572674495316743014428804510335580657594680085993036764762313642256034392098485083197633619932476593996471250420568810182805213010867227751502481420959950075667359559765540660891605741740956000930787617514807749639666440126164949637290517433137477364810011659800868808823828681996176355578520913632139862135959061671355162290690233681314353291624004539849442350957020813458693548936305270523164010169977862465701538836708832047142290392293433094450255248461489660271374216442967212530169069788276923585504623653689407987195943108647908423382274913698696478625175059113444224661664806866341765838771839065590077867874827006403626814492232330192699652623232088898083548582408321218687968152464828726864449675682141720196775494760872970711459540545280995511900343290951500519887508688961071501904756501443345419767199990206900912479908675665699899795912946638163149568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_5_004 : BlockCertificate 5 146397 154199 32566 := by
  apply packed_block_covered 5 146397 154199 32566 146396 p_b20_5_004 1714 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc20_5_004 : BlockCertificate 5 110190 154199 184566 :=
  block_append 5 110190 146397 154199 152000 32566 bacc20_5_003 b20_5_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref20_5 : BlockCertificate 5 1 154199 648636 :=
  block_append 5 1 110190 154199 464070 184566 pref19_5 bacc20_5_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert20_5 : PrefixCertificate 154199 215973 5 :=
  block_to_prefix 5 154199 215973 648636 pref20_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow21.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_000 : Nat := 708609594856973934039057077356624508486988226551825647757564863955129460342284189597971122975721164655556493960201310723178180629916850333615336581255480572495457330230799609685797942934953005292240088150601508089810818892233489649061529722794056996814878813154174972205082910522281091881008891110747594603566502338016582908080102771375216171304084575206685039771223996750183830656303730609676825165591759899261908240499921764626536253858840141757060711656573142174483561113940471771833558474305204757878861135919400651355922142932331775120471661985464133653265413761680911648853266988569270851621702915428866250443166190041253338886441742662058532892441671440512524379903580163848060976161912195109133064911369457663246799851625356398848797024166944243505976276118714590352662561241085479841452749511179809724174783861608844070569718930857452085598421026689292758784128878953104247939880722886091199845769125547497197792995814927404106187052463793511394635230890256825024887436668467013722860995724084340422241451645441584342145947618282379385896432412278401798056608132672896014355566564846571962724248873604600454195850386016370983424543946628464920155889456120138747393278482438762478606387668174229834445757715515263876442207050102149733089151410099426335753167838698700455793116442356667507822678284648685653632456736020759864607451991801615807590526116653050617302896536242030469786727833338463219877524777060682710101063352216666290507161649541357949459441005168260741142921993463557775430718965903203991252750032098756840619861982654375362232039165473053423081596833420216490246260117879448954182365239759768014429453747252434639797729989291619158919606321141408345344977149966053825635129778576917640335647849348225584363944713120769095684161953309350821719012829234699179718979670008358185784647711187898061744280919504939878199536019127809391758018219272455777560277431676618188278560508731202882975004000505474633435149766700735642402770123946831700278861996149572466591282350551518144785493818146445345959809977899478006070572699924879883194916447793917120675586878119119074134601920713800579567716875936391224792435730951992597845504571635212635724232641782515987199904699376431491903988595685717408366546428397993880876703645460455956392677467985818122209335702400380395580563739897528077761196608838028177396734059455573111847073658113216831037567565323044202183506378916417564370378938369852112662420960287079384683353352207125706718029994812812436232000615001416551836325558819757726615455262983454483628924943425854876602156917747716330727778194306118825200762618948428714949314219103540443928247892253858409736150364724847353859374391009017230447544283116760685967809145944105279425247156730850209115602221913753254373321617655102555377688222436080165321103807815733194098260480577442593268024620771797692830303040094461642727000567397481231269119301433407110395108828957962987948559871196143314286736390094422174011156818824793547456425951186620079176021298954322331093346450829650934602619543463937446924661872958202346607683565631102767343610522911674061002912553991250391076286654682535173626511257648864898255242688594603810260428674930662826615931463238811546735168639163319920547255624731010915792128743665308000213789892430072260529210271824764111359337995552199351036443048515612169938588437050348751955299506322848877431646735265139236441475352989103763451253244210560705988995967465368466918131992560120636854918996936225180260950937316072922397896326730625252653553020887105271402629237772405861664392556331157685968155608556412311705360162851857036238504953091278417109335004641344397639580672395363393036735973682134012327941996580009494241427048407100623332769983885954771347720885697917840890292022854493398825612337333624623519675177619150310066859824280000284811003392574821815352649105012541044206090687547998844543020707374532240327977940178165003988445661773696202268671232059522203779886747327996377614735176998871662767861391627355877623888999030040445415501820504144905670555726343220488747989547818119203607236286102004156255748938919962068172461337290754514689006130665807836753718999846048533730454587893368946241324453074456064255536843487102032118102822149240821719035507926234620572468877391915634184871797431433376801920166069086504510270534214171058003227285465807131976402252093766250867989145251620243940574796331276570031675730464449232550048606896273370592990086702417183450105117571990941794318731137747868803269396337851908155675377938594186574152429216861341917978215299971095805123138323384465872183944351434585094784027194159884405880184219413770735098352902540353460471973178204099398078876154626305845576576922645476717596550267593413370084104195820350166155838604632326470348014201826969898245453144086795065474717400334244758081911788069889226310912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_000 : BlockCertificate 1 154199 163523 38000 := by
  apply packed_block_covered 1 154199 163523 38000 154205 p_b21_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_000 : BlockCertificate 1 154199 163523 38000 := b21_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_001 : Nat := 472258245837949637333158577846242757248882741576047966644519863931878655205606710212766207470900703308535868818150829602896627980351720070756008045754567225469974028971669742912852962115299989356043071618622394702708154299207700335132156662317711940525689260119336140446907554315533170684081629549408714506048429904644007140188229804061703592536955045367962570326425117156491716264452740057024822052863734697353364176339409129139228080651069072830169369741035895213111693316268370238782389314031255194003174724045870236184857774065532925392280583732332497484038319766233277849826572555232157956566933791897883559565236895043438416058823963422059424043726589194693486295996282174689775714864257385541684109213701511306495693732151834750487362251368360713959731625165310605673006006316748361447155387004589352327224708495160834356368363274806677916985658140172986965144057375878185366074020870129194524000512649745418769700057096494706400401975167901559762149186098988348280088686582447976278315686181874116721918558123200361105393033710945012525614148729841288655963365898890195325880448488680792322937578193492975448912592851170331237541080379213284601917746677241371467426692192786370660757089595317221839806825376180558865525630776415254578908845862577237118374615954045807246341591138356316149799110173603233654657567277392261069222122225605143386452398183375350278710354560671512299043321324929006919260019554574626108022129973741010032275934674318322880630262015272894179903330794977685346032343589477104441294624042210972735654280217995589877512247378558207532580341612148341600955733950862465533025422034486367807716277041602890477334440883134268639046504418535410833017151355165907937599603933131989369904662760716712658486343452501980511519525650269503593427116171104277490552252827161937504552455661468196377750120503514620303779396640311066123255825736508859200477489070839761605514374531555131916940887634409149382960923976582196757971569104507176465248872426217172461742702707429982938980245991015962391889899734501020476720723146737227634100917417129509953067939362959085753234155622519848786090938224189654386367893596834735448903483174563756506957879596174810120937394498210990262177769533560576219870551789075222162399026893939550182540486220109646202346760969377671176194872988116925398306346363104194345100174795776654858826360035262082369446439992772174117011656837164385849518977151683506149706155919037058603928791390054290888484929945874767585182662937732249490562235074664172029609473671001767671112866866429771289629358660073861485594570264287618470923707618824275369106199596210169972109402669603620753189286389687521701672265718829395197128324142879125058405608533752487247150100836087689509622507231968759912402854883135118034202467735327675793449283270698516805052008010480676985125084131170515655755345152616311110597086205143116410148067790937435448387463047428697001561190667149631090053494334686586432259784075501039736391339814210680375578666747993177424011484012257509079374993434488415172722162458659709506300404568197683804521590364411632570610757984013567179881877151785797826658034493040172678576799542578465708818509467674511303060833523728079725063105961464486983110932311862630283192441143807503363800379911825824771099852571290183796716243351602497617891392950739988731879679526205022663052106336574042288943533077729308949027012954718556246427362316084618569289497148120152837981749366714630048951638656798250290116012534689524241674049047093241780836064390803593136560212836875639471830448824086852425656288099088179543668875125244082060613015417977128222605307756547055625630812689531107031010352279117753390327557351232341083212484118766850233157215957924262357655037899057211955470552608352128823804993144037167608743096631517133069459503139330001864037850783058898743964668126634553849963458331185137546018911666281590469336915537624240618807372002768156110408109893473224969329432662136679543750741750600793194210070712654705852112111486699006621457844424228372333747861720634998401974658586233138476530385413917019139679512384579177795540653158437116018540976205441813555664441505661533203857924136351533533754864926968256229674767822720835979021094089444625508901384524606438168297189694015204593332109507961188891108447028856276063203916785370896148046787385879583981516231854525677018408166474593370202979389573550733608069813660223361379741924679246036851916298206155727677629688610139446859064482501377203329028141699798486360198915294117703163202790580031024686661898886371551159736648434720305980482411487038453397726715919344010607873939490446545731782606735417106889332848933835981498064472042145066246224839746337650987686474222585100013755285609556962181455641796678493289546583877950555678100626140921245503132888507129209878131536346409673043130777856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_001 : BlockCertificate 1 163523 172682 38000 := by
  apply packed_block_covered 1 163523 172682 38000 163522 p_b21_1_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_001 : BlockCertificate 1 154199 172682 76000 :=
  block_append 1 154199 163523 172682 38000 38000 bacc21_1_000 b21_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_002 : Nat := 355237072015184221665537946012093342481677829728063499865583886730136045450174080094201349037526808124095279658096050155920069020797082155592014989665661660545500356269106133711713885518878103996153929440189063224315613113495771380925646408851659106087150264918416511946363306805144016790497847963574428575214534321424836942984846257493361370787041360330113713728691006642700395009797358222278878981237245773217489475760966354787507274669936696559301358352879421696888511644705221450121313084046543924345971864385388624027605106558403303576578300460612867836827528165415853596867541998612243576253640371254389556450163070627960468202225140038420326208904474797981081834583048875175776104318490858480225752643956385019404585352937757681074183869771438501121955449797268240984110266317754640691912141584800675442998058097140200147302917475422658817792777886349357902987015308479915315691736350557247918671340122558993327866958015999293044608192290953988854889480809024915687197021023393013256157865116395355167647577085620792429720013015426321940855120382971742694165799226183368527739053836975998353977038350267131200788469848616122449513596837812004793641979998890365146653399924061213053576600746845920770330588468749498144258980954093916440792064743310369278310687381722276352631689262035015927770815917067633950716047172583018913229107952323171520389802515900287456073824906463629996458638896134330752047822071811176736353506275753293988975151344982878625583066714070475798757545424650887537795757430584462916702909984459447509116988971764767978450730739923647911634308071209551243980720896506252052986670129107086692852633182974390013043274506408992001826317733706811114846202714305246101160412651122679060245130566957605233746237973312095796934538319832198587115109134333275609257909539245250094535627179913145324428104538967367962223743016423486993037938187960908354709926500566422556531090302072044603227868971409858644699132249661059188888766430115724154928828014552139764245546945345045725862768439758275115601076574564977591035889498216219317050542244756662365010847458574958184606717209568659132666503907003608091841745724244195011744277438828797454721035005127572346730181924590806931574935173127967350388802971913686748149946953111941422428198872737637855228639074540339357527663405609778680508165964561399711885730094217473450280557842854067017476577399750994368014863881080598286973480222817996279085573221568998614715773636509173733506581033873746639378961875974932914168384003774254235549165238279686393518580945502852168697312576742102581256247940144788894734044751363806816374071032350160390593161242272103420891262338960472560922626993095642127172020935024715026831513503638996409597881709902136563497658900366396134268629558453708759076864054993814987540417984881600090810931555591362544376485746340467536984789105544302699008274797397943579033924542657332232443002069727923864204053956646806202248552519214309622228350386956617832825294405902813983963813467468841470718999700910607464300928615919043280413691519587124713382549512174827930394409818816731238909214588529842926812779934097715551990791917879907795221377993698454789703542992590794052725598648375523436829885836635171252147670078687004425727407310786510452324438897724796595305016030808250090481483999560224745918822935566285217233181994140762998986661017237378620627825998706005011237779934508216250506567677729112658421292663535935214336272809706654429305413373760126793118443554350000957613422974815383380470219505251736358102250195494285665799999007640213885495564662580203266001156237704057768317589986195024949277273551914689196611940710123362404001474465948581243216112492808079977044064250026286983453891055682158493242846431113359679007863881838808524891850966962526545235917495502148171725776890863145254885859889083680143291355193035285337178007341585852227947512754462403612106408886026758809456691549373733871396634587539347133342510360108735608850450531071239837616562802844460087893607864873020236737866703448818155320473384858173520220158143180332323175650961870395064200771556722472736028229394419488946726836447508283859192549051421289295258705336281606649078449060902598845888175313497404204834833232574733015390951729047976028344399983562112974579727409633778346034762062389523003444569399334792199441850769334608720380068082053445640856430976200815745019070465677748744173191576095628241908673792344757040819270310774363301550063055751299364498048394380795569853856234245709894047521327245234386542746456482094831324274971097220517796189825191060874113444855623692596418541358064735462147820058773090960076357922698645629744594056127949207883925648442091992703849047973684874464272171051277854884093230151080734568966489067095190563365483261710172985686646249848815098650729659395917507624587348077055636996864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_002 : BlockCertificate 1 172682 182056 39553 := by
  apply packed_block_covered 1 172682 182056 39553 172681 p_b21_1_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_002 : BlockCertificate 1 154199 182056 115553 :=
  block_append 1 154199 172682 182056 76000 39553 bacc21_1_001 b21_1_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_003 : Nat := 472254618365024295583859470807874591839011855906420548812572490487665923923819122859579586736033069533684313356907430756906788527347174821052108497799697411836731637062530311036646168621743682118604083765075784806552872744909659461414599936196904562503349481867912061107964054258707278676522173675528813369497882529316319214603210316798855854922356283588925084047273900365396058770007369323936224507324952247481583869942481038970982484181259712639187356142866034514367608678262341664362699196548991027865969749691489033336752546792784553021063377826184912501521440046462520033255814754222772454286838477120354429943666087124611103834587016317872264814491674029257939653879475306876434131910454218679780057605293034013587974555531588021524492619785017162313023120988131594725954599960658590112082167987220273896453439071951174022737640208886709363206345147272938210012379502804772820052638232057015335114493541145955730969745063576172785950118742012914662152398548912063195909580063036589408012511967620353746285635135732654954787086393528335434097400701345276379801562093590807741927636770938463544923341463114207264927648358399625537790912502540052335870399505768611991435425190034801168059942586136816675034673514262995418380470138176464127819392094250451597677099142802087266845325771323437502252470381810773368504987435465773890375820276846988450466439748451764273710906459264502704949710273522683473614705872016794150806824406135044827171250244422083470692265389111994042843421333196098191927523844946065165193552806865350764190826623142751374265480992226318571285368370473598041001497114883105702874514855030731996054788789805792883682702123021581777772836792163908166656200590822756940427560342644849309506587445416817592982418016565366837231211776552760383150431330322450485851785248508350979753719511298276217039074904721646883013439858715450858293395820735018639270591515247578309457223113144608027743880711499037936857523384030127064424168591436235503096051454347013285634811075180796949033355819191969368459488754631574568446683311350262750552060487137911535947337203577586633587809450181219332000719157529731989642598549650787276530558268169364318500211668751867871051364787744207160741026007264759728508135726083861452510383204964352523792627705961776375237957051123377964101211335953713204054292485833191222624285965640861408022312269272352673754583212131371211651584287422543303599089161044937199438068959187690151646406966546166632479084975020785104521446474226177812064139064012779746235988970052150540434899833923470362011566492282859403842344115242958679187961933565468700262391523157783478758950022799239039675092515032954750096634949390564136888659033415696384206442355564519424865368933215685242259696898990078501883768805667571606322377032433363116140646939453178924792642670128456582690566653178137562555665765952384643060153533662268120121819105518111359953291739739073636702987102379679790231032329043488644056084348374408253491781174201218820178758322252894006895189039299099171450037418499456380780223823345447128341243991630881920162080831703690897992874686544734654354014149097103665316506393675324826785472234181740013601679682792212102132353148865356672187571774340383325874115037999355360906228796180448868724028869965455417596289341731212913916309158739584558253106214270166694963800619512095540052582357083652550991432121876820079852808265278041420013225356979665673817845896270956482700880551470866147292319883457673392355450527987953047228171041841612501126013997994067353397724058385980355871033449724961025637111917813153839108945443867741596510144718261840438740426284546461694542193716778748902963202464106996063463240125056821195814903034782156620683854079876608251141681956920448849177233733378546337140552980597630343746465195574553062590170004875136973977035594405970923967590100334537913623691732048974187252994762803880812437949334768720255147849189843044044235941872857441862074589889888920545860635892168315006785841270309532288808275581749035314803581383585080868906075441607829965452546032995823502194482618051535067707425962293838620034795985487297613282514135841012642016764953429298431306810651316083348110441572287565474044301327631595996919387638184962496972637069055118749436137516745629479767781083811180029666781494205528609501026996228651997635753392415365381410846745029944356726798625244181478554523410432068995385615756571406192947622983287353247478461388827445081809095041594889571215473494986678984949206971279263048627755549006791810673080181909876899183069084394215593738481783377172257089836921102797620297256665433421074390025038827699051657048614928431937114375896991941642762784230062346815740011438931118594712179879949206738261527019965123724982049194974902724430568178539376315535052583807987714630896544038060940857336418614271229074407680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_003 : BlockCertificate 1 182056 191273 40000 := by
  apply packed_block_covered 1 182056 191273 40000 182055 p_b21_1_003 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_003 : BlockCertificate 1 154199 191273 155553 :=
  block_append 1 154199 182056 191273 115553 40000 bacc21_1_002 b21_1_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_004 : Nat := 708631205817998099243642848524860271511729018643241966778595001006546655298353410985943909691402737377774946123858366565654314736536664548366547327040202698367523747437720166986670439719815496498160097930816788749034170633295687456901668447388761213794047180693710876253925188673509132035406679615034995986643788653878882219917059432179155944141768613002769497472003762433216779868313844050844542191861625402212135332973604281405540100643772810472535103216309171276613389882285115646525870662977115030160724495877668676645220838216058739589523853491178359055044484430721600636717394842054678735381275351733949881401683586014306492791741671832097471601762802235110200954677304516269714079272792539242886081586422661462848164296272069484270200631322972504842909975252470347770379863109990695723260773447736125196344329268565567191930714377037256978164152599245323547437689795187695296418780417146385332660117309535440099254788455548701286981239357360904768567768026629552586452332825613302715199114243035839289804658707642730101803401557351956095978951624272174373314447904098608988852056467956325943281080058153591138775740696868750926939440396103125138321979956027124729515846498378750579877618756415119966741600708272822780340759377715649231207663924365019717165519233413464260543416708735967173854430277918470622637425195051430300566032705884519677147310080241548401068826882879496426204680300497931607619976538283888687335157696327701542991059218626246077217501134199597515077407683737271184624951514245558881421178469311299818690997869603868440882629394092551845630398386470719052947163002204353704775623024756789970471157793839582194684714979996614963464170785648473526747034310423076225972903612244630226812742961533702564141680782339873920373349753674482156975559440608913796986532385492766411479736354257152758027062557888383428223051649906562718974857348847294479534714705900701908179923682841339300788989182195517724719929163957975791448294182446577208961590550626653589444905683143420092593034323465560387651749161123600404966165645087675961912681475201162330809870288200150293300252443807365632349631084715770288299329844656405718357330169180706151613135597611931281238742212199415762901875894331269450058895618506181127813712192214617155621238776995252226240641609342041391110258960363764734376372912722955645483031910509747634294305716676914470117134376433548444254115809149644341388549155641132911597673873973491922756588372308077335958913038831554889052008246559490492121180148846891509125022011417378842719041868805653900266536007130062307492910596686721426106533632978986698230637417438886358198518738531817343125849321420891168639008411413877915559736448002338876628060061227085232694456090150206632981098318599493888154064581759648699351319127539246758450227281396782577814273827342390678607646694888869501943013821164602689009153002504818248080039858328580797058897943885133542066974903764068690435640864252354355146372518656158326110435715424179910675819651569368719431275338130746377914261463281509574559520797231970303053169841602379757837539205976601138774633761925715155277909886475510062117105960145651201369830666278729899290060331905361013270609376067723951233392537737725147223015726826524233581120600890189060098003742505532212792729005893765667461969160855976092142177713130097844128348406081860306409303858397236799943708173109142379377924784336926475495445585190521434249213589635132619675563605556411683744867585445518590612789645201373366826678707177576400099451302624471080475740853164543675432905487360966752321098869633597555453677751316856775074911075314867335147868297727704630773078235387534142637362293908862899457803613579970066859101613430210333012199815188388318007251047320174757558368581661070029997868587478895142442267681528683038583156691246838771879901564108801797635300027015232865457427402670259869126331098642026985174736381607148820203387649214073511108100242509439778891244835167361596614807184078708973251439704836718930367740097451179302691901170726150864298449346779445754933528254141820158614068228736831894923628198967968637049174411758438131527138626024089194750552814503618130423812922965558248632986552361493071214604935233570048261510063506891638794095895446883345896729581548397445936068333610954117829291281938777969837848831209720681748101127366734722233103436106028888929296835268702382379416599417129477123377191944158295098214643130430008027248214068579281817554158310913096631257177656283020176740308215873516286280748084172074212456301518740801226739523093784661066659519955048105845970196112448385227687713942291395063968926285604702755685020567284544862188848038249945809505012571167548985822531440712062254617736726416915087371425825237900521233023964290624171599121535858602372265180833373100733732551867541365574220865717174004420576256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_004 : BlockCertificate 1 191273 200511 40000 := by
  apply packed_block_covered 1 191273 200511 40000 191272 p_b21_1_004 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_004 : BlockCertificate 1 154199 200511 195553 :=
  block_append 1 154199 191273 200511 155553 40000 bacc21_1_003 b21_1_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_005 : Nat := 709991854662019426428278612791886651345982299221057277192427971476374335819414599021130547788635370491891308442010279409631867628054315530439229739277074202052556598878666485024032658221194028452841693093263349558015997553805491581727338980160164303383418127041950274446770554456260959012899662634308726662546177685081637005787755870794941154530607876489717985991764305584275255828483909713472369719405396306266578157299271278560297452188508469918995854036821071532869367759347211949385035944894799098474409178139424402487772654680865510002262274570122216634893251501781361276374041869250636791429493020374944712295803891692902721986188300191977156698276305826861646623822451417761375201780167588550476345535506708058117173111332258024610600974010772208361540655098259754459692344498452499800742512098682841939700918656477041614333015833859620124391604436114911328899784934265625463820323539767457036785458083807255453059272508517196295880006285725681513160311403333097871824930635936631461256745740175982521998191539162131399640656847186193300457976893370901306688945337786980761804312322417173073718652366550750441095949676363180783715441317401621856209354098761076939717344743303338513824766104257917246964415100553370658641750432129975283230493535217640017373490184405820472225694148332379204172240537348885244045408476059316898436831027218721118631116178739052968164510432834333725501415028264101715221914101027251360340859564767317475736220092114618779487376536479122285572322502752763027920777482993146083713854514895400401441935650215063131341452049689482179752921356658334026455133990458616317479956059959515604041574011752944018403314426692986202697541303092583394650975429539113191901980555347763318921247019999163387273028966818295909022651551724759931635999156531115958257765381023891893229529533666628336571829798774463637594495176976011096780558037246365053785236024894643565114391569223045638941731226289012275516390361847644497590764138556615570536989132049695016118652256828027031686912920323482420951287370171041459275367449223648455680964218580297565716339880082974498492350261709172088068740763501725976730248794252731084368540389169284819750897757484617115918167720128253270465545515068495159355128930770659303868187697919451052185023862905079560641383419130344288300664092309084093911639867839188980434454832666801661566656915886040287172799094705095109931929056102805596227447561750011340910268658377213811140719191900203234783916024876602454001634504543816758671275090447752128527687919722144264183889007736586277609093826350108275028151019615347518882873700276437738695098414112334647349969011897296206409190424383838127209025583000261165584113723000231701271628648674118817891780382827415210006277606448769644367445608467177597622090555378298760387868018467135005040124360504133981825987139470379627181506064415194833511927935722870486420436932189171380410580483001450695255762629364333546159927191965082071965362721015805012720695864906878398066456431411809549489164237073331191599875544648291929628369306512543089279508111999967300827253630981158836410329479387849062489191640687707791036281848964806424066757788257106608542507492447716428335204431120511700558803289279299535383316383856487928384755737420606216184766684122612669711810589391408030450799512184706764432340995126064425089439705932393870457597521318172907414174655678566971776998984744225189182362857890846883727274683188135971939303370409322158946947765980347326081058675354316184206660820710008451880553484022182306129023072481453053578738515545512776613105260316479214497398729484416703786487251841745778879928230546564299049410573016303411617518142746040979586650326556585422233921626061666642195095533386424632802721365715818444615452769816233236164861221918902798058855142232324746046941639549198457565559344679640005632064136690266553232134196264287247365013585465883299312824009963457336600622859265627716653070539523477105418931085412829817512933328787533301067828354476077799922926324180218688502565254800738105655639534463755555121503565912006536626075445685336350071202053417064885253066675072763878018921496684296127089137947075876152468001435080830771516116413427134127878978255559118161750483659122733343005719838525454515085067437915805035842241749815582818352387412413726055130486846770683785898744816964286549052528801279056845708840243192728022305882823017774254533722182648907339158092757979951427198202548759444194448230799960917749977959203066673685346751373141685884285879946549076380679214366174211898894161394011095375487280654883274357168485697920525279927838169501314075506493649028252612578406729823171013255594780030920546917501082475536568740139318687739060681099582222325845951620212331735478005865427704664607971779139738059989950552789748052025952125337895572701620707121558806374543001600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_005 : BlockCertificate 1 200511 210073 40000 := by
  apply packed_block_covered 1 200511 210073 40000 200510 p_b21_1_005 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_005 : BlockCertificate 1 154199 210073 235553 :=
  block_append 1 154199 200511 210073 195553 40000 bacc21_1_004 b21_1_005 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_1_006 : Nat := 605599365655234392987614019861056312944990534909962417006188855040694632671641252834943518080588245134089793015437032757427755462712353506176564837547409645321161619517361908834879366884080317115279238332503647886419362059434227803274668535728034416576559631865565886606817664879260169037894466716386232105732516929127576010534962554475839365266123291869878948947380609288173946208316994562601325971614993855739157789152862765888745825600518179268448291296981737677901603443862075654612352765949189802812054319272472502366696483683119450953429557527993487597951320149793195038395964448733444284114541318256979873772330979816239115661311787256773363776917701617300092018102627750501658447948691242188020012575132390518776933314772220125006547103710328003825914662018746459440960478150431252091166829659101244746020787922432602718134329813737285696957402937937494755334018399965657611709368697157436741405571530519419507383801663744814659646463870123878946215523243256239528083366244813459970838928262334226395084334952920945282122168693523227848518899947111778617404186997447610853670317595464018323161209242080842272519273752830063203219573965726589689037251671387261150586306163205981104895181366467371354223540331568898200657276145923254195183247251818477965584460431236245319253378625984965371394003289383594519669336684783628992070887464027183292490022293654779288050489362032477792530414354045168364406559493042930174025472012474872908101969884964025014881414663033160373285342576364051615985723374236831301183430029857866374540726700637570228092561579137250201987137295554796554510336999945911710047615663299130843627905584423742226008636653985959790688858230638237114414524814234998646996703807231670577195745157873544877208465759110978187130349649091421834582565248954594862219229792675649394042747457255038007315032096355641184908905388154733456084459007985564409877939843115566719638962542428055241477003178963535462722500759264329266538371281782792766328294128047111246446682525448165934293555549848905553669430412103724723318888749017332811907415496528991843739137347421888620016457566766178276142770493102989417087102674927684453622763246760656325104392954098629700637694266854423189685641902600679934373794738410226020083252315285377691250534718539555401452453537834536713242268022306523343428099766330435708906733611838941259331468763794573926242975435575343727966441057533253099276133638348027665335601931878773590434001990671047070472659797490060919928469342197720032610056973670719608144545393208304523644942818348847244994627116222051188735392637362158138620061213185561841301738132384654388075779811088047051424217350114159267227316820534265106357396075175011818837942329620282788909259870592040469268305018959097442934845412662830002578387035732923087211572938860455742443151303628799364506844405826049489920962251198003882591353202836511974100326516283072060082507385285437854351345912337336305543557386676602136627091791333284700127757673410004067494151296992064041959148395545482112984139593930079180422100715129586382594417175195011838720377261410147934964462355744256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_1_006 : BlockCertificate 1 210073 215974 25700 := by
  apply packed_block_covered 1 210073 215974 25700 210072 p_b21_1_006 1285 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_1_006 : BlockCertificate 1 154199 215974 261253 :=
  block_append 1 154199 210073 215974 235553 25700 bacc21_1_005 b21_1_006 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref21_1 : BlockCertificate 1 1 215974 909173 :=
  block_append 1 1 154199 215974 647920 261253 pref20_1 bacc21_1_006 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert21_1 : PrefixCertificate 215974 303057 1 :=
  block_to_prefix 1 215974 303057 909173 pref21_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_000 : Nat := 472260080703777993944615539954181417889993118795344682315239386129860599549049330193016773365776089704499188358686258120643224419255525136389822971289424305933243838926595516972004231086143449004438940095761401705515366814423713243691421586855013858401375174567888882243840541451776743936438998710536626376986464598880501869745031959968738983559150718857822292008522782216852488168495041022649054618194052562063674101237882352337190342624944107954552458196913250077072675871428620860384642477162625837541515806847457085316344248611770915050923893322861747187927059002138516239343100226700411157519376073086643319154835865997489992753321034185505562905510294439804696997995815587643805215576159859655657054086252648377133023522361169763357965265353752836840750766608446596644656889859750507292207922702938026954284616026585820300625121602161564878291675370545106360386542776006692169124042333967159464654094795017940756782305750941260813684212752284689633021982639536530702260683238487093970023245913915242400498937884436538742300055138882855816422707198084193033954755681336021484083066832287679813593157721642435994519598690969295225345143366938085783784015840763196644200596451869730887586622501563054160188568316362998107753742389946492465333427120727517351864711430240728362210027321753517234007507575696638776677155755460321809444434872129525256235643571040725638469323024657351338221299691184648892366303305417026839471995765478796015568408064643613706151109729990260608979633816524291021602651439522473569583788479758143920336123690120943341810460235888637494728417830783515731194596225543387407964816012472072014181865773965664972613048777345476975312978727644562103854840867292290018864418960859134430637759546298725853821377608039003996182876414652297532867657178829189135478718031980729192075434917059994488938407287140647407966951075952025247938545589803577732672586527129223360125351664942803147447280513392076490979664984203279701478814085981157633792735271172473852048561845350985749868965692946747811377243653256594125115344589953607652630441074704375971317576428589893496253263674587204016259211562019646678611696093068110476199256731786907459236331162568787956835027167121997451146806552185208655476443406862690395570749097244578282832191946643657652869156061717770019463964561360422230783787359291084049529723035111160914554799777578219129538326348117190418606629667272667177420781006220961822738204584320172299662733545217826246530083894911527617949809858044436299494566562048742243863348788303547323445140940524145442404479944812201845174966409126103233483723783831610340575106385666785045797920085110643276517434653341022656075328776813926205436408092005868194204515578279529962821418030753548989629972655867216054073767771221020313581106394099384892281458639707481953687393564277517920547149405968076396530008792737081968651250616462375384927288213641764591872754326483128073196852571293260323551279511848197563080851932090387253274206429504633987190592378778127401553914078571275115674920478048038181936407747869987291235787775262139773776083244476040347178030014614277599509925767246461822370076949928091354108668294204664815888423341720721825916988681622609093626175579032958657109528742577682005927957344897368644736947121093922082329706868967953517977288206763658304911112063590917596591547367905099655962337150630713763863491503820987721041705741398833486106626151866366493033660233427038424353906928275839051667446024563233634111169153555069344222497549661558415294535832366348889050837550318100174709031393966108220681271274255187542099725194883333725453571884911753917836228961990668941511745637880922644218435983781405833658511139210364953808188671859090814101216180083900002799233159977070719088787526258943988765878609826639593940622451755519290253147092144286255192756004389781248602405322276637707718845890323825343341532480818554092359533715952874458283281152367317977816981267331367047252166929624554571309905496933886569036645126604880144262587072976009736668581365100924317027114470341594796145914780596443640548516761843345141192914336941594914685812465430294315910392061714345678120128792757982810489622604296205901298248742265823813886504982123486019438862529353574011138879440309835303159122536132385965490244994382201224685922296874998331507409209105563408770575135255108598048553982756789447004266769003904119004118488628452384335343362834937161116490399174137933542340486446546229414427430264824114539217733695862681631494923732504871437389306085238045736159054922334443214791408649152820367951147555370434027430875285440713868780127399828103626749022755838647509238447866432202659745212916147915129267066316991763742135613013283933683010351473833888582977696279680772384420262372754131118355791350878784380907347889897630966853067976956379205916232259578380228494080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_000 : BlockCertificate 5 154199 163447 38000 := by
  apply packed_block_covered 5 154199 163447 38000 154201 p_b21_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_000 : BlockCertificate 5 154199 163447 38000 := b21_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_001 : Nat := 2309092937521273239441686954612853154922904194429474272248114133245567668085579851682001214816106672249340568351210440859918387806889688638778848041910493603691359999542202549113218178176591879304296094992039257590596539171563447315239685671302383208848127536316959021260072304997154705253087108555582838863847593226646695541676559286255789190404600209192766082366792319953819616635655473864228794218222628430894768196870491543070189069601454999498249894912633022033535484621303543734255150881073310634584131141136567888242330539879863938205769072362884385301726459936679468605391377269462658898962565985846006855571994579246292771042259226985585883969366358923792467240467120475115038510642573667885670217811963823514271793666763909790797987513084537272870808607836237067886992286943035817320760081916433847231586471965473801672522408159585757937698055590262174940898948401580376357476560124109878560943592442729106668932215177859265928953020079388779022954056950901978426203802146584364145561256013037506911677035066349591825696372528859919706059491573690652080832051305975263844240558461840221675602476276767411565898571079402110059536042474500526377242702361857222623747082787638967605641514496126380381410745459612236071525558131727167454285233225674040385242892232950193077720994262660362416467296527523738808042442748462598331255682587434295971718613149285336577503999846547539142836519277573317119743367433108864522784973019379383268973261871859540923347695536567929566626873203105196401287000959842496941762616945127583731217596798370354182722145179870481684413067855348399216556250391807156275602332235710329620933184578879284878918329413978769064103813808776424594654798722299434191107785930403155713320323154099875616276256991883778043370363433989264831490661425015113359665374110212763794349777146501836324559245420057383642265800570499860975229264796911360845630739836952547982950611317074345350945410082240895698535621212313388263157942342534708856511162621765602133503749957684403769288882587903046603480195842836734903748573420173967318557138914879132080787645761214701889082194133706069703511510496146731267960714986810162607797436020048172164252831243928498835786122171109469307058415394413780590624961042070298603595613179395772787103872855199730746932237055103335233072949301949562877133074427681646919942740684418767042030135014635978210559038760556848011337513366911602327605068629367510433798115218757354363212345316221575977227889391781758344907753051465557279568823915716658506979668843809569778099627201534625740356215457928544716288104310061339615942612332886570226052251883309466152251152071945802478497744428433537849012150646319845983161572480727001055116848537147312128864897782142746473754645978600244790661518651709166405912794281259356984446232361775614702483414243545048895902218478634313255690126479648970039808995364648700547509213824903883812773110936930039230698425754379609954530269376898807208520546323899784604584426727974047917276080599239123657926141366023834954887716092227860992264446615831408690853286746566695640885245462265536627135147135958895708571039801359426795605300774246872472361921816723265173762017313616836324611918697087934176953632391647230247007698822323440505922327881794710374173001885618095339748668653788969905647055471946895958148172483093927831155610880628424244873088771819663079386690773142144360326018362781184124272763784235131682038528775227320225957357193105206006256152466538631294077397154494199060097952225499488133182520632538206895972117949448639015593845335338810069000698651482825452808892929001804806108268958864851532891344326568813274340656204021290112134859165462291528364893377984770629426099944532698805102746952510986156425546813392052729866829496399582923818676034780394581706547395804242845682980134082036322277925052838990339938779218406654959448052109367571328940688998927164386985525976005052803271644133696047927221813305275066263299629124274096845809752268351747632761863460323494403568764633929379941903013733779117851167612435789227681053927994866973075594416631035710450860652642488758477528453158537247671905808184132200030287231640084205294265500044235040035963362606734774850420631715920317183182386875801733877883961960007627749576373746472140997381789457696304966314402369651410641238075439431428695346281617886516518079405328737472914812466338134228127663263466182601482395231785463671662577753368410540525181062475339888944065901142301490550777528988306767929581485500086241444673786257009752283497348505490175980574339484316298625320488901407886736790576961544686412962305995298188008095228783091784566505265942918854941005743431127962327807914998650519670346828113545458194690725196364835746763224404984979554205861640523008206229756572978263490523598305973237795787052940251028105378898157489003052401408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_001 : BlockCertificate 5 163447 172662 38000 := by
  apply packed_block_covered 5 163447 172662 38000 163446 p_b21_5_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_001 : BlockCertificate 5 154199 172662 76000 :=
  block_append 5 154199 163447 172662 38000 38000 bacc21_5_000 b21_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_002 : Nat := 237740856876551048987946621796641653632063087630034907186915847146654621640658413963012832005606523657370060889043312198174097855235357552265138920659661239850372958178824862087707917074943447834398559304629541594237253899650629012888891030409158061443733922422831005620335218642985715285315544004589996065072098664098732117603245591957798956983201083954654185756170792039070415173866581885729381167411080796460083919650165139250324795686518966719538840522011761086858564052089986987169676429669220126176446189353727503730411514216109881456567857984308304820925131081701141052557491863219422450345060506233476422813484410203327053968261402180110041563190490082859455371096364058199516607735911767771945428969539240988375228522446424684084951129406152010695773340708839768181236156017913949093285437386432005130964122628485027518512910167869154982515308038411929741898195610939302624930459668252372661446062436624993459349582766406336237856475727789291094914135917470890794337716892732023089721641692905608888013187500090293094224810705411403198144764023372624491193467422328229934871341834043652395307318858301708143495220232970079530935604576862162397801774573376486318270457970559096565744207300617804658058041890540507961109637002540768726644220130227888841100144515143907510234610302814738686386417707159998972553427953838327842183989563772239412461444073325204892946746580000155094410737268659226854375251241789367543160786197978879121142082419055567734200270061460194575296924769743496598817543932735560379423642749686544536111536243200017790296222477975465732508935113448805693049920927730845993173827717735917349532341432123512417232978035032276077655996178039882673691069078132027118920781120071221664618808647754418370834294465843706051814489357797917646026600843376305310941603582278551082165965896018864587393146065080546341430191525892427218989246430035543940560455716438133289528561449672788676770055468227849506958348868924987992474454967211588347267803278683889405773216443685897518685982176806084309747336091040212735499648240221817259086612787367999736823417790704075401087190354189320211499182443419947713794942383700659241437946602664658455347862168753590807215214233030116073644329369511505243641577750267868236620667950822261875033357463420126623571914842059649086966441394343301385987944284671766380280239414078457386764726189773295936878652479716804961705605424778318744369656714593247643168884349030958123445758332224230969565050567424326847026105414763562477051581915001982613481457556726185203991007952159523269496856972487041238395464915744512298360176725930439746068438252740553869316754965588417231601695549886208189523029854229509888745620488220308706481465544789390189117905811579932206922259512524664092760952381854438185308854836203039565266635559710211287089570177596573629034957080036929046181241518193655451267791685871012635159696744436561539350763823144577616347788009436133388556973009291040680476390817407123882798399688626779555780180703966300380214537989751513440608882450922565044052021401508970951853359044168169924334411276521602064485307136034289311264389572502682979988708208937138885325271069794566672252821934146609286711336564477377432993552167624434595421159197544134287343783434467585379505535223126489243373621584617742351668111583195371280227514122815835519885070016819597407486751110529198566964270448728764418664153440773811249309409406034354955496886937088087059430420214951684549213161692012723667691460339186035231993380203193066939456326073073999821582137449275108185977814255257196722916863851724476556281895277205097851352899454558053403916970367345254886697653897844805285117778235918862904392894110822846878414148615545666243760289364834822477823378011761431223780137586708519630134036065405635577020834937175785323536410331226043922923201768170665064033243235074600981713357433312968847927223688468351035857261154521469407143944698118514206684127962346321138012250419688631880716411524047180551755518092011866706167205928374505748796087028129051713994118012767745354873238418934014671872155268054640690862587763868421737158537022936884106684125594382715989480733340472044718669008461221222909488048444109720833571969178922900880698771352873591044821682438721784841594909730120012307745808085234944761712211998384883410765679072944603007954125810649437316432582014397389259139214022931554027627675256658664802538158730555042987404876612066604761748348424387172640127963945945000360928800810433502917971594829154131685389558408575890444213510262233367925621362035627948703347750496989927330661674444545218951711275501638719667923991561781962613280169543080570393844224819751029030130676314494338399431461269459467475517862298033276346524596388035407072911077491081579903032559912127853115695493021493230411315644827118066103439147538636154507520246528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_002 : BlockCertificate 5 172662 181937 39551 := by
  apply packed_block_covered 5 172662 181937 39551 172661 p_b21_5_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_002 : BlockCertificate 5 154199 181937 115551 :=
  block_append 5 154199 172662 181937 76000 39551 bacc21_5_001 b21_5_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_003 : Nat := 238199728482290420113486982729847869495298983009498671232483933580735700284016140409031522280930656663343471555129415359329882063245944633346846983129114555890721253922817291131189385416180789563692372880044632206668411994229573449249320080224737609275947888308228149079867341967218789321688295738979831869161777100190220066316210335499336510260912066221209801975335141731328209284272037110548572026138245943633613357789715439846997359523879779538617949725452263764309404573957806960157625164092657922839574690085174243900906063113083430325643493725089818955081881299874359657547027949292956397927964365862230169998877711901397859926074300984611604625672173789308182782243808644251470418189610835266709310052682308750601050899241351827291000877215041951356003702407425162581390910589180531621585978740345008668343333231260694167010177701364386725887972156810926806566369246381287228619979284877812884106181696811238318292068648040477652619440612883541518920263451193524336023810558638434495473544010747147044182055243752343338719654941505633904675828269932757306836006790191343394235788797499184462913895255985382017032532176360507330009308137691796134986267491443941246376472589765057473333378485374148748816663916226416815076380110911755491663591817751772334589854523534188798021013742098107923785454018545572761812845571083404297174190283951389025456725610093117377197854841925608942173249049922795847501448685980996742306294078105989154349913227024318278419325595257110355764666293498437626307409260061573367968976127651549990954109015952236058516591438820328492760029294473019939524889555916900810946596520098712449260144985441597559091572040134631210370333879741437775107300010946380173991895752040776864987690804001207989098477740346890368993207348341348291560133161542997040535827512107780400311037592686807629904383716856464810427914937248054353974830933568721773621383728222523494051200330680376966147515607030202041955928476019602621202908801878619505829735162402268405174538517645584521962369865346804718671296332384909150245874892888761774820921446171718297548907326032617715502918938488712102910687653535806681384921293696441401156831472615801298652019103822981201533689072319146427985217420803901913435146199789943490922462004007493280858721002958676862202606111440366005750936118009420781450815089843900914881177984862105389614492300719515213353359546746332299799439745434027285206606664338038651846976901236036315232619121665454915750283874758226550307484547188128580287315735598338894040446732271311530731134884846184115252094626211541219243249245897762157089301742468182683981765131635223572378452290996876966472998770883212135332949972159371810710210318556004435227501044578047170530774843481411897816983471981211085269894945442323515736668363526989952065394544313219510057178432494081328319995643701604734147050464332767104043330641586106895966170467461131465731145592100412387979864729567913892116892216985757321111241929614495131252478976864946475074209342335899019185747188811539591314761586776809588441852820095154249476842829458639498077209817541430573787557472403740224061920272204724243346389845715143010796471521549804564269536911513598338794962119888856701686988623682650699014197683328429871779895226688521137383567944363989774669274236998563667527857772810630461464231032665960193277167131253722084835260082677054601894135385449065933214100232061130868856691036856960383920343196463879301641247616743094258943804910893371940741541275675465428642353510840929014500957926175141192770572723329960689916448922704400950382238039324464694268021382136096287586314617676020178685257684486889753701396550309610115370533722943599389982881971943130751521407280453222789889665387724869931628603874239740833282974362058060260524418553040969001681675088085904785369608911337998098832933377372053810196694979017766178209946158658903952615131547570639684616284306298815964431088348628656577972882666081565737913444204996443240466213712221507382026973401677723625971962518332293888474553044577755442232609323604900305448538346223135770649115521387157168525819596743105347938088661159916193292089867149292181847187621682594175697844616976466743508069477865096347639023167438978741976771616995394984416573290604341931405999510202296933403569536268143671963969696132495200924859806350033920399894726833268737780829287900963136708324605299584977868124702578695906324517819364269220396950346987362655866985783914471493013146270588296239326050769514559786054435929295312710729907020343288823878043864584469063779779207810792602388292387034020684006111213396243015786686575371931661628990541026005578655876464836626377084259356821940995896998321293191953496290228919046923212177496227572752175467136815905571325612680378932245431483765098313559814231864055932409348539175228073183303253412837855777433583616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_003 : BlockCertificate 5 181937 191208 40000 := by
  apply packed_block_covered 5 181937 191208 40000 181936 p_b21_5_003 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_003 : BlockCertificate 5 154199 191208 155551 :=
  block_append 5 154199 181937 191208 115551 40000 bacc21_5_002 b21_5_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_004 : Nat := 708159658891179376360079084206345767503056838236136322112848081656843042472524657281540286296384607180649505632112200933086268478755530825706971279567034102465959048107809847117997680246026284221513278732340036740862994432984626967295349166053394483125656636003685608293638403098542202998365183956269176980279831460360989076822672344046272160098354048311124327226798987170229369380512932498901161410894740112453229903805152980475602585922261911970582780196946372603837781923329403262041828453067464051201965897093069939994392139647915664624047313837868896488309453648187253633870338005839841398691370117027444032873204376786821444770016716584560257819474320606639655544403876060604853731666183877958526628454323001630193807905603552191555512223048345198059731240367222472591398188072824836354995576560550834479937934927004305271127724183221935247532245554498498818133638737925835491929117661882947561065871797676034035936778258849781898825051821618864635265146390121985699442251341107435544698150060025766345545248785794838531515386318631469165265648651285476904827319337790971030593699129353364970063418593202262358793158724368470965822680370708594825140960310448244690932105432419616309237186456852042986412377348239334251357539182918632636577653626664240353298962920891120481484707026053506376097057054728149454460178766649741682969575627714483016684828028464505968159373080537499505353560819896113940882150991437310338640270800922388032801139249793822076328689241041169893911782938786686896483764633104155957351631982454575387488648533282391513364848199380687212064939267179572877172450787359614700813526656678269726480902926884540542196297339215609611352540349361532288162515670473957060342416569647559370219301954360318550619261825650875019486935985307630168079380259401534582095556978453408269435805313668370387872016791336242403082380342548111461054583807943455795738115452445267781160238084240172787598902041593233988969407366213610683829902534616113108322711811643527563193076171016161303731218564220124395132292231312497608872362867011123981785763247097565524443634189309628270597748468849557380669350489963368457752848566751070415814999371002549528274112255340806048495124416114863797337776931150660903824872803039614468714998653435645721289619625235055404003877009308470341476504597178796392235203010127246903857560503414945087985072078162451004469745194066156731809470365172767909104362584077716925131243727595596389517117074902644862880307974451298945889662358433233922450328258892505524598678142622980777675594026574836458456258142459078489910281270703974519533055319362921381358434660321221949959083000055343040286035679067277414585623256366838998178360641474437794917147483645957159326857591789535391353275913466097669909639115651512158611301624377182624251384150589029957133186117746887968214659688081897719072403084219175192430304502512979723905427927355097945419242469127073745018363831961608163419316303524733777255539478016663776135778137273952380199844870507626906562092066326269101045467389707426236963867913849117936518280391919956740168358185989156887831800081181401436864582923797125093253614150456294362047243043123107217031637482327391907953368426142745437594059838157076293270253685629345787878493201830856690380831417423518220847086735255560122171066774042672328341014401361039033929851061921504110676946020581912260014706816500661156054179595898505870550973209567852972858006308605436496002095596207594686118059373941091539379508959070481942024447694914171229655705924012894988110468668540506708066639316427135905210543969493497275062124636834571146755956094769008976607221993683183834220166292080332327563012288641407931051562214729574399392756731513711984121190598300935810255393863639096288693461235107747606674231714158358497629010647144962089789770722876604528449050266653050677914813062749030499708009206449198577023747304278161498862043847920732520599657391348938248792012515860103501622466378797348854268075681068493978933446294201918645131072578902840842622816438120921615034294828431305759805364642962148402461494586249983206727440882896445013565352995685041525774154773944525985655488403962181136226897988144541620524628221102042819917249310443630191622421869102158809548787764328420650058032058671704622542376164803675991422831017197879640520662166447555348669607193231804090814172964899323223173735469298399423852361012036377241767987680218055915200000406099836115705128821395512085036627428599029313985518419444471796338721787029717742676796653566991632474894539556606392934974262116871007349403071440885445369733345781044829323957640469192622675758529529758916776089437138796012687350506295339311570987189488813945132241243329179762473288792185490127159095932331283908016561697899951024302087883042960652774951770536332218232119126690843583084784933337626942101520896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_004 : BlockCertificate 5 191208 200434 40000 := by
  apply packed_block_covered 5 191208 200434 40000 191207 p_b21_5_004 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_004 : BlockCertificate 5 154199 200434 195551 :=
  block_append 5 154199 191208 200434 155551 40000 bacc21_5_003 b21_5_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_005 : Nat := 236358576255257286909198998158087830508291994166138012041129641489947407901342108373199908707672570043052165126584132389511724024987227980871906239051332291058736010990132549391854777924004387885096005216689000016287084575870221641535801267198371831195000133592449668588169509336176725291028194153431038457336588880513718762432833057683433856185586944831924967190028937440730073461649293106064819501647477312090962563288810644471368492286866341592702481440325612864016477302271968787895882779677517734294274441643316368131489903292382667532437806021339297248374585005146434666522026035546613357314134769149359074741916334318221651329055756451912843617146430668623325193745548167208230592640762012019585104946155126522708517077503302565579693782355327679092444713552022197387434585750553193507041982665904091484873473637411705767682441602523689580224037835782951618323712417825054401257710198938988414589797356745646656777956728858759004990052662117281613710573672646164385758636300715229835035630588519060369899186539318060099276873051730872722195753435213022130738265036719196913805534757951052385841511752594863902531888482039716624660447436275012541281938019444325338639852225647502775287073047861743048068347060258595071175981681806468261925749400616191251659173217749711531878817254402985124976231694892850404023888388209888256660282499202571640530799862430569328650436678355229586240574694221353102454391913659197970731631702997386335848464548462088243240006596049924824479333075799042993081895487061327289784106536359271867234242496985036566782754113088610494974269294573053279924061981540722445213428592289221653943908958402019576160888694241176060263771499170935387718730480147360686468120615736399653041112319597186739200231433214529895464608598941517103701936560433101341078829452218122755548377438490205417646831452932211889640205089013547409825224085229700892793669156555099108803646803885093915478900849010262965800815416391162543874921248554528748367890820234750617259581046176724919506683238263965317448439971486587426988981010943669662989583375052701108962913510317557617732657884233098593279493419909586948635551334742607968480219832827411546559069006166509268753102186592591032492196420931292388281155943183659593170823704817962818416857326225804053266489163599325762605846255147771427090177014165991215742613688250891038452556155822808263678264012010253407420422638854748607064223170473029665246731907376938570573572734423944132455381925531264242545592670750634030603713225403251403389131765628486817948583458330657743176894302965939119135842970138086940920483211400767024059648118476866573329991320238902619206569888816097061860732878260601921664380683567617954661482570910904102271957022851716494361111456161619119318318463510614798433155173537718044578743419397090469121952726862918707888090303528144859336519029257717683992311469432802972029235360269675909514663235466048316470647876314796088270502400226170587490777582138628654699522029119728243497427086136220686914916378161668478166152013792808167909468071062078486743634763137162937568223367262774687421855891413801439414946458482079733369906785118437998960574581492037354073867645860913471417107549131037341465548055924143074540842920806139746486849921876866668395114544406824733434940534888471792897251090326991515885766420213258886857557821081995487423637745787485400310986333310816861822810722712547406944248814732762850687011469939039092320151741357321402120414150359935450113598174467136846339445578553275276400922081586304398136748984939329949017539808189847004650232644787920296457575917169635917341914225492177101108360585121906344875690017711075865161806793999789304135217812868707114263792724574777861894873307653028321551754386036275367748019186706093058588391179029725343357378489612450074081059970208076387632311751239541682457405357337638065184301667894613702130537495277266923042631536674891647699931849360926831737307899742679718786499035468024496894270993385284425753660571137711913780420591230038209452712992255124667676185249040665450223739866021879884611834450273012727213153526062282183608036782610351966995124195300053624622993318855283839247325791976566966237730423079188953446302170378292723322311261281718410269008158622736045422864003762307197069285777135271610928037456500325446967314378709196790530970153929113219706851652930790487348112804046335837186621343164416702417333774033703928655780872709703568321647331176928644304870451143828189851355933867967071151856768981026713157825675422581192372008261432945594110507709274304682568780327245267392373029733909172913319243111563316953886061944765000146647254632133505711846500988484246744539299564632673351594695861112592020501344505808219696526473068163620373540460356050968672737380806496310640074425294641782439734539475203974188846829923521690932887945728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_005 : BlockCertificate 5 200434 209701 40000 := by
  apply packed_block_covered 5 200434 209701 40000 200433 p_b21_5_005 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_005 : BlockCertificate 5 154199 209701 235551 :=
  block_append 5 154199 200434 209701 195551 40000 bacc21_5_004 b21_5_005 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b21_5_006 : Nat := 70464403387045231160747724472307893139771781977140832731214958395250425750790887997293025982434968938110600995175558211533054876802430382760647185839292432719441742499465694877775362877250256559812345153076130009758666504309862672301824289080287044764937222711503835220048500906076618479130949237127433775405477577833882055188972231066521825208460618290812053378625516632318576312721280133984234879016639108747638445484416606481983377703000381291056898906669230360057318674141056275709868682943892505525053186756678400064007823515244713489950038563286522131239500202666064041673021104686550329278007848548050742864478649210162389021838372287558932065009208649067618653218180212341359251150099964000703092670840459726872946217128893097942397788446342186029193504575125892986384214691394040582287882317101898498180064605639654852032394229100010220446173640863106227492719162198601655917558940977072028849037489565037383463493407617341347636144867763781848908640564591701949572262061757541402678284427818390292297225313652977074037631082269529318483491293966591318164074872718882517170551512709050203856920848619548094188277029198214445533841017047003895756011531659568248522867179145788615672524003691445868185632236001104833184758326386130263747813891428414339797040313624908442435686339115105424854479722514919966404053923980571920473853947064451712094390601238226007450458945964309543455080380937530702953540546518104108801592770323624617410058355962529580003094816288231033299041257064574445453898048964978309243962977358853761766883927028721377497422684923858785417187563266134046139095557056492721131255476756068686897327454540359429829880852333140585947405920891075011124615107468263976479264205008899920103294180738753144125010087494281075173423703143742655040277930939425988319021292482628906001254755751725493901182182756091403992292395077299185379346265559019985314261171706348525587952574120011947125316883852536407172214267423780390400521863232245704795973274077263409585526647046092533367482308759493143198154119501235197546685433210525692086670033630886597630290343759225018471352304726281178892351697153345603678479668009999057712682745150308579173796593670858392727120160606940693637672950295591538101037802147891654528254469413388551676333088995637865939651849899861100163428072181713177190526997491668690575345213580559564214064647488236362509524587381567534607268691025707690758725072338641053584671006700199962075328592431653495793835929219923009489976441779770051832590945207699729556759386541560203808802637829081937012677793786895184828574934060696421118878892436299705295293548464614475944710394358772576107302052720942442192230765717465093479189457648421330479996305629678816437968360447933460102090640759090246960060910832405045156012830860261497495952050169115252568588309766391801152372566017269692621304698299873748974155518502296466520056514266307085808600573955394147854377544943178163196523923594803275878957129436235446648412514352410806405992480339251617325865388724213235336705636221900634955585175149642562356720847070236254674951683374904385455669201417560517868765564774150318057043588735451570598139471428431398152222247613332914176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_5_006 : BlockCertificate 5 209701 215974 26340 := by
  apply packed_block_covered 5 209701 215974 26340 209700 p_b21_5_006 1317 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc21_5_006 : BlockCertificate 5 154199 215974 261891 :=
  block_append 5 154199 209701 215974 235551 26340 bacc21_5_005 b21_5_006 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref21_5 : BlockCertificate 5 1 215974 910527 :=
  block_append 5 1 154199 215974 648636 261891 pref20_5 bacc21_5_006 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert21_5 : PrefixCertificate 215974 303057 5 :=
  block_to_prefix 5 215974 303057 910527 pref21_5 (by decide)
end GoldbachFiniteData
end

-- generated/FiniteRow22.lean
section
open Nat GoldbachFinitePlan GoldbachBatchWitness
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_000 : Nat := 710918673487259321342256768372657788407375675058320702732096569084687844384480713568197700441918018267801025631796963072124647762935391879210622867572684321227296918410503403610465923285941756301743723323937242783597641714660030789304799416791866728077192792688409453690794957164154366233662370948271155494797562805045249195838092241813807500636919476424110234016087840268267398692126496826983652356839981701375281953310168935584904943492353760185882209533508421780764831739760736662631239787273959263387512818343385661603849969826700666892028623502059838680842469318910672627106398576242839177089522413074512721263157319064844387832612314288815631254331345262203048680639975373057953360935096665969834779564448285991232207534611557257809115367071062233752541053249966546526166384036201330771801541487045832256333306306417078553664498545275690521364387572812417672397323418455708458502187712869085851903782086247076318117078784959727550516318324186748082925659375171568764890952929631679356280327226824672168331737167384092764932591183055510584401407526482253533333536694148633227209116217372625232441444441611577561799552335717287062064411876197256352599271912878485652257055179558805641073847879515509717228293414620587377975872336346302561108448018578655910924227628934134368995062018332934970575677780945171970016121718104886315966305525228703344004579375176085232608629941324545371153122214203677663473046251669527420538861562112034456165247622833951867803493472953594040145810587066997243781487041122453710222404432913925372593912416206420229108644500613370320814945908968692339730970251366488820761740076097485261320589037570889837589796693505003669146187056716781222527805337448399359077325674175302709826534753605053313637650418513508222541115753808530706360232845349737565240260614919340816468138277451934128354906785699840410414568956066060155460393909703696963838563809856649734021682433692277640397711346531419740266657196950347461849288586007518912643372653372888281035450031376378223556805507559796479971520203597182508177229282867702059622762228208789009404001223205662685455746293916861715907211358143670454694193403809762818131161452659582274136988510818319611668028949663982437179586011011951758319542808447844939755277585076789705750825784045393037578895411561999853211332434803029578996855363839157973226418845881782768500030671115898647680137853339648613321597987392624257089283210808361179878407613784464444576339771126251930406732468686978910621818073918053080330148295330231878358615292864444189277446310169351047760685858817465091373338859586239099292510942896872505911895555127954922953348439568845583492789018931352567418718686313943580058874457825269065582134161427088919843812836014263073794463970732411540168920579161096593592729281094662243283605311063084502217198996587590634053738538042174151249944398070407227077996437594797857654813759846404307771881461796834225650072297704694784369637213118963069968611239572349068109463641042739287728833710065527329284284130325668150734183982068484915053127909799621792563000064307274583733160737586461965927900498549608861433276857311508077057355757424991965888109485468346609896012949703267074756238876153029388652291570101578431080025386365649816153807736254724594070771782745122526243151721657033189080214300061039579280872339124908243210536515195716129339034208530045705769377939291144942370264051122458698559885033901398039779239900826350748507979668546247744762324621175454427630687133430251467432396980391879113078313875388998739511700409678886981280142006806932284229729307246549020248909207553231819112858681086416820136812208999383761196870181400864920309876425741968948224707209158161252335760856312456070485701920549280529803878257727574994536912074628938500692765720581847738151153181188985387080387592884268192443513449770912546415452499799012721086695666216644384783990961892261401922301881055078664171684553705501746180997699770130752603692435877132960821143504973107517422431785468704323165543648785206572440893760029959144729400203456037906956231076989541837821412308459363400184026064402488865192778099090628353634968764528803241289348732823291774824430695560593559607395269941695247589087089099811012331177046011561542012905694231306048505935036903759328708559631056406230951609681101080442611421680903370245654273840620070731095097600060359540991418451699763749568276508894451794640835188299487099150937521732893564460927928548687242269916165139576744386928232610310316915994140053910881929022435719396245139554868737368787628088723073159473843648736473712002064656746960251853002028996607019384377806871172341906378129324538299696654694692497533219726677695817571762140162988660707566254713139274986282072604454831837346007090823923754078187648099891170366580985211078906685880476497894014269430789175098832277245395200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_000 : BlockCertificate 1 215974 225537 40000 := by
  apply packed_block_covered 1 215974 225537 40000 215977 p_b22_1_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_000 : BlockCertificate 1 215974 225537 40000 := b22_1_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_001 : Nat := 235901469325590100628758037900379268964329127358384856733872701783789032179165899665976816704824640238609517904059347507261051556452564574115913324619266757484667125529179758733127050077796038893161895585221731266285631684459962237776325020316459758843378276769546777710281855464787793351508402151925419863863387289576154236109937467100307422640928917784081583758003260735227753375712433166183473861974329916259856756475738445502196100902362212624016799840731882481445447217909243383442808413300818855866180957710493630398061282401531825420433544704547393737729371197034757358829753972371558858720442129620516860471437375540326509434264034893928483972980753295033422414253970664399944459471980970980062035777665141353969028693365491955509958833045831051777322514138429945173997792856632375285494980787754838340290949623758987875556014473560483449624179908921881794525310810541588584514136576408654741935164355446552348468742236946380786193792939910333519285684675690685586137228541010457679356665287862912799791410230579950016031791219248346670911645164979044667474926208875696502629825020272642970106336701870526582175113271042085460522132052638588675972389535657916501986479319504552867345603566196916841890815114194618317221521345489281561687644296196560739179354592315713630228226785707859010965801877581424108295380761070208479189030847814907754830017216708562692250759761773708516527864022214663171532706263644599690705186778081275235310830534946128117505636872118859718788384593821016256789820047633843667918404295304416387279649510812968715434584727939914384829157346474338272253086701359514880455685376398440587987596425532847727006141296195248345159288526057526677766402771286139432728446649577969768668182528196702929117215685873830674231213307026022191156597615695547626793199983965583310840328832696241123211518283342780398593817137650888058384053488582689880802188527310745289093477102467004744856284516499491942479180619002061032029220650289283311064630298872810928315205287544860608892270839273894150774492775782049890726292913022667858175765720376736698479480405376023898852551712968566100492518902290502358958649229747113630183392960444304894904753676562711831845351048128204334566539220798994360230327238447708550045868195519401847735692058758690413136525988812140025053169528688289410321538739800596340624422445352618201794194880540576832988601888291009608736315639105159035711068690915617461848629944613326200250773075171486235961454268756124051173641390731020641362911066924810205632211721650407368532732162940405330289327473469735027222190543492975258138882654834853869338388559499434547459321923440346817733136919848836291308040796844540668984706879870695886895077405247376164619660133547373348366358938421153016199898496859150808188447272767649011307318883669763849354196725031556863149575757374746249863744128011943896190261254177453088204070813228995996575348860536037364441895737845585654749797053812594921529403056076003530075721917605780195012103386407931724244380215292451843592723703438389149905337339554556877184551842331561755682406050535951767720748946677124859205151107008253474614320650846000584234816146418103655080979154210920829654758654487749244870738881759130871747912633378284591428498676745728160223976198219968803077085047365134305087275909785582660786959855191395755298661245861445203886710620251116472122663029819177294539730214008987249706109364655127235670490870177618178842001924051995470783888719244390755205402608741339469615287266178548639445446404482061448356209424591122730477563247420465163857037509084843863860039124252213469847368415171036909196064406773005550871425709915369462021979982036131445876379167479520847785505843850564710034806144514797246220333746689869014082912654115137553027106517593658456954034873877160619546352481621538935675213163402021090022403780410501554586215073128217496627706775965047793861434696489097446968469958594885920382294890166499255346879922259418124440251130644202160245749575905262507333350557821880829835234534534292742308091176021195466738975751637475173229114209046609986549564018425534526614263974550340134655447453091729335805007801944065007027755559188262420179245888174093590090979876645896731260357213558875419269733304478723652125436392706382882367600957923867119838303711117614906943600799128050161553433244944941209275726948174344317651491639098369274176287503020004705439416084961145600629573656255583289448025909447153976538012370201424569054253118241596370591754077738698701239053356256450013463150289008902684408557690462545654879635020033707760903347526894019475870946129670636168407584117687893688248860774874888192057749952510794660989117274954993686897983095098968141659448197261606760122703043140951213631117186042585464908663968302976212004133995364684560736767614501759827407533295525215274507829760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_001 : BlockCertificate 1 225537 235036 40000 := by
  apply packed_block_covered 1 225537 235036 40000 225536 p_b22_1_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_001 : BlockCertificate 1 215974 235036 80000 :=
  block_append 1 215974 225537 235036 40000 40000 bacc22_1_000 b22_1_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_002 : Nat := 1061537588517226889922980156895450456265476580953381764760398428472512284293355904066431665847761281774703257218471785367993593433653257867877363846955759505455853098807989085771663002431028102295888780332941350280168444900758803331299042937342836574006615903447093766290047768790479645883369753444264225031836130242558614683059805981703571599133468787336863468065673995526559952133507904341719551225586645488431855409739397708845427089079190373151478564710936361014581843653387185555020222890307545922406354043687346575369545439237501915985333455218225587251273849327576992203932322871721896199125051107177432791350638109250663095774843488559785046508627602661667235723536904864678542683821513015455288255525459092029119173257516240353735283785429537138499339372170355053523192083605602749399941462641558099375283111854476520309100716258900219040941530569051269500770030350313828177951535003535201805446616014284919259999855189591354787023201648760510622848809403597405197583876517885738958040337502102261931842805935231939629393855186637767326918530073691372349841824417370756984646975893437343337417532712050891238948683368078194144315771100751803381775712283639374509938214238821843987845580886548023587279617794426300366539609712534692162311218497199230395516688878448021884691685627667609975220831336185166821045142382634460185128018967589286301249398064903943400508745997647934947080573803832217653209740866241472431278173402616415011872290360346392959134511935054804832019617992164260654582360101819939967318499038849311156027080888033377270038133456976314219846843490136479831787584754364117894312178241650370435483258148136148950420847430681756361950645133298616307902586001653378009447036564020685033082458514171739763529011600722131929131218608889974371656361530633510032474287753808506610129203026057547952558582451835848808844644197200203557994743824705340919972274646743117675577305544566340147015720762338392568323388093917079533973032433418402656244160040572288056035665895952770775942652145964956732605529805044771845811934394950673200512767027470249353823876931995193793651088309631078360459460157097494197813268472717827865168328202982968178699140605343020474735431631822284555751587750441883816758935250751241046991480823983146396201695846668729045294511978046974448924773086553343813794764545299018516679611554053003221528725923918004786412097123096558137617800978885102412902981483971181407057948184396662756442460941572223239911520338116893739007595765199734157636787140356312070806759277834434147652381778328878611567053003047355484187391697221622124856453812512704313113814124634092169869178359652819300858078324660793270627824068879774983555692135468193863162056894445418858308396428131732792356517774072398107227235161176439973195983062140231946924608041686798380985268513473319355533499781334434078655561659447380423495287969181383318613342840804714331097211947147186402169037529956139122622098825582092056916653709052287339224023590792800598224833391685407208575244862475631082301171607083823280901260202247269662328070338504515086298371576736661315280989033591110905364177810131871322223204643161018458404831926383444712441430573981480914957680625621289386577868706621997888498199371726066788628157683360788550335188603117983618598720631275331997022907435243571197736197201465953022060539478479169901836213685434395867450711612498621102609318027812339042914044760669443219410069538129401538421917341163104744166895342758707234157568308717075591122449403707094172848129247658981714650746272170379325328800969113125916895689739126334316648511019590880239806233815200844476197420459502077734624777773867619329787118537153273682755224355459642403058450564088766158727764296410518445588914035749947956741990885062379752862919369471606926070823025615722021632919372372138069943199181379528164460468054913488009598783583715497727769756618378608544519488170789383944849121454963221527508323062148858596004426068570591414366697809845468745941207648405423041552781571882689572075292752576012055865483536588611988000580241915162099608215942220675770823888065591968795360642224685748267061652232532924512468059829393188267821575773938216502711003955007250338787856042517962585851786638512972577122435300146967478175656661868692592632870335216233375058621751601066578777670219268090987643998409239742158687906040500983209742186929887504498249469215834925651862462990767516225997803916400036064308169307785751919616883325326280774938547168672315438613509849973273414289367836153590180865637798382836492672308328279710756640349092982471611349179635261552781702496403677388716200957627013379326198011901374990353844042973770642313056205216499602175352271901325096197390557226816661617768971211208584955516308010836263791649797201542195149579787437437715948411881533628709130866073102741870302980145152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_002 : BlockCertificate 1 235036 244351 40000 := by
  apply packed_block_covered 1 235036 244351 40000 235035 p_b22_1_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_002 : BlockCertificate 1 215974 244351 120000 :=
  block_append 1 215974 235036 244351 80000 40000 bacc22_1_001 b22_1_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_003 : Nat := 1540240696125947352044124384370759493562542205175052235897807627646626792648533690961101960153726618679597245690212417002038851428656975722621985234240680007894374062695684063948585092127549173732166718112000107611573727778209087919409590918008558825728212368831005261302489937136923531595901865014304401858688709430992211266100378742768549936558001255391090768198483144603310217378098463495856726992077513369927405396941787902951975500216334935401471915985844533871033271294836126102292924250596898601231710486070974015026685438930039287370366475608871827065848724435292647399626913822759557637814626356216146589453820306596605784672595852621013191500114619036491391648176925721939316520471828398661503266346994264178082790102607174131217742639707110949880433638049226856741014909567841842141219269361470378503034605910288029215899392194541813617968351276995323080733475021737727837978587524372162996433522911657772959268049458708052503806937212858516230954759250181334962780013716209563556216994557823370641135451222530280636054151942683874830344336414440652641454820592874957981273297664824860730893266698946091719613579040849964615612554485754764491588478162378643700865410487092944505862628670584034019970703693915561247515891611372775027689163447188237381253772087559011290248829247455896506482361306168234392223146614519393741611006773785965410884226743021507814972834030782584277839056701610142081389232912927941879868873266306589762981929519017727387703692397701412420699037655720717943736021308627155644211924937790706811819594718940409171569561398478312968684447124259776450734377545703874122681518563658093885170034123344256246875228492083205423444338391893586780004957372655610627739474078960027626377703281668773446504767496922327781877442955044039922355022278919456513549978131424246097149858712197787022186176218258598072272960137541524942885042250716798490768209611857040717236327928631087045734645950100974089961893556868380822369015567363365381309168346128163737901554802694193622137998680523171353469708034298228864112493419648077089960116016627352220985166933881776363449945337116286550579924008599828235501617716811222728981980812077198608488980474946579961867032973152565804719322615880266907916742973428301443488350239866295803965640827055500291628627523045174716201337924979591262636719634334286022918090228861689261836419393771171755133565843473486651744643188647843069173282656569383058900367098089008182306413750654966138209632447712371136783255082992810550218947143208704882434509071882357862642589090832994293468421077549637037791510124546799920627875663297652704136595952648622565607523498783782139557384073464929462333678536216922574392757990274023788147607764188269105259368041972514437382534446287467902291310716262420141586570222375037843387849601643786810666604360628624356348003552340727308341034301762282833670152917341880397255667196023574026511468826251878552219951600796800589158970346193218706432608338453474177203770979463743801383627740051778508846506839795598766582033375240952020365937684503466571057547362634971830957660339501135042367538155593862401624917136090256891328380086146964059809092448817524183544867177252532367694761637304259485690586090956132944113758980905814668753832684276499082916403711594261551543034843611262449770330315749718726898275598099758006541489806075003874384421048273585300987987939213023016793640303738815660450681360437330743982302035914636584749623332645659735318563734731704948549331804511294998932804759989771246851947445157935602100796291596445991471911251708583151441506696456642481777707983765590005498300066512592307416210562263841815383370722394284992106634120008082341897119183294078565800654472949593592822019866845147366478931428874867063177425265516783120716722976085856947301930626386160615804788356996506664518936708755657798213464349428488530137872688364972961975104507638151343537890804967766615889043897326691666217777809299857330327648967645337405896598928876707825714035873296251213865577546717029669495245130381191935133043356216229238362880742416127479738446842248572778679467654665071403957220540875273497295649097026310565249854973246244518135151809953032413522224169634486973795205134503183024105433586728564637617735176861862120775565551407683982590364500474958747392110091439881148735266573011724658436154576926167294607168576790169397195215108183848704979028821738506783103310245848984310967147799223065319682591696435031878236400208286367117603123528526487824242826746872518094644589827203582369222678126384487156518564958880395168565271277229448777941430826538481102056925142854144534510235287903412161764282249408937115764445947267770910683232316144450272944893675730444889978197760920616240700452681351657033615704923394246575695691835015877288813520504191301729435870123259940710656276717501882769105748992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_003 : BlockCertificate 1 244351 253780 40000 := by
  apply packed_block_covered 1 244351 253780 40000 244350 p_b22_1_003 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_003 : BlockCertificate 1 215974 253780 160000 :=
  block_append 1 215974 244351 253780 120000 40000 bacc22_1_002 b22_1_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_004 : Nat := 509377113100163325179594912972378503186248960870653731499983678654732895949875302860076249772671901285323352387452722768849568265134937370757666139916436972793558786714725061908746798934829758795783683024055875486970126633420149211159509257024855690479434487930921873027613593688638029031016282298269311000245092881703894008957876096630200357407970856198364025282432995207336964966558916840175177345511526081799888444185349088669481213044556482452693183878197884631847936107274394371001292896095398523999153058939559537344520017456536446464528231903134484959234616298287106465738523064684965609641868369395945634258050000166118292469661153708551186851602620874961848479295310369687080372588407220096313753347442122526507067261947942853101802750583781897022737046437986630724732258219989539007841398982202437807037306826713214357720504655117920989590684740860654736167555084789091896698394988789050499944912052227807452473821589483928702498978549890533469544341978104008621694584045305089056946462705440717280499308772974562421373580032204140450465629951553731367792310424069452062051156747884502778414677817239065652424288976526970799404560874221460905348431481094088938393234963775530954933780736438130561843241930627742205429012619492029176116649320099187558955460724302486669116575718236078928768941250696251413564837798946152156807901525288602270972742951392739373507771410465315987727916319408075474140639108856101486092783458097577873751583394399327506155955052728691905848565008034721680087620833477147456516936138987362820796498328517974044640365786621515193142333033995211749083158546397995535351521134732082079260628177849923951563237415269247158153081220691290091352464954731612897191199839011256475098353608320421097750171089139349197051489093654600018702072459200433613320627820179554554226058895536977607928153638604602701541200608020314847806446080646692283834814615296650404238164088546485638272032423969899812568105506456165495956040430418420247517317705603268213561300648897114931159569170938618063470517872954308781849258720107174975779860423352517503208165858648149992463379701086752336657836601567098425456605423742675478880730828842404574304189773008934468474360639472881035395417053671073083913031786000840242995014101367941163294024341704175024091633173185053379605878958111296889322088597479127601869529848994462945375251688147839098183296712265145468748823936908541322150962321896660618615949131142760106067075181454536808858387026944033372533024880739374264877597278413649058180298700204431827086077944721646515757969552831191260513650523360883108810234142755142449353464638135781617011297018960038792055315646746616709350207086800614047839624001687177783450539512374234691034883441827969951449162426370568898843518112700081877513476123428510455846321699288299886150266009263595681371594763938978326746248248332827830179674486932077526203263536586250130406188871042889142193285937296226352506398050390779682326119541168204921204427783149421835046082378495371399360084827210444593445096428788916636387594548200742065951420519485397067588169089574780247654452788218970251762724371406938372716211970173505940135419133341795195829807436385985001478410177763861110620837016979824043250850503352031122814599937525331132039450738104700447826088633291816727719985058873167828045501845712848401574415465873014545480255887415613591985941601853876795117570888635014081419665051652180804786150108202745356117040351253517989512328137253495120349040414336425886501373106119398116711558657121322641099454022800203027218345911864796143892864509846540850139167025064303703559327371073103008221483749220718924381773510538913274477848893570950845541020673419926328985077954885298439371496676717845947166353329422023565406020732076861065429439493359751161379168480527045805588668357634895306568872619320016688357360188499563604923888587116689782331565321687610891757881008829999093604153723654032223023542195561854613192340194486931847244075118029974471351990095458395232768746067654837781303551922825627994728932545396974381011650810718791403516121415983146116907463755944236075263767490146977933593195331476256369833536140162768111054805835761429754563708043232034317127101762181448676586033478172251011934232993666933442259954207571761495704045968062635867076227189526338769814760985627212175806830566647626945701240527539216905112603518658566155170699044741932153693459161434433933657404346100687617784275989135758909484762809475839526688303290683511752601701156514664297883495599841294385497420591938152305019320298781106670134849953591772889783053617152346378037559151016198096143300026002098049661250130953395963730956308850797568683295210875208270775892272651276430177683276516133909166703583247093681731282020729680700273244990244588482755726184991904851718894455129691043545127672494994976014592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_004 : BlockCertificate 1 253780 263410 40000 := by
  apply packed_block_covered 1 253780 263410 40000 253779 p_b22_1_004 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_004 : BlockCertificate 1 215974 263410 200000 :=
  block_append 1 215974 253780 263410 160000 40000 bacc22_1_003 b22_1_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_005 : Nat := 358453207381416521086129244996300930152157530109575686005758351249036836517166672007428244107937715916056347248725727833480785935101130509675914462584866602778835393869745090364502218204370641725562653640039708777288557818459985134616098877472976707556213144085525250674341750982304686038183158909553512892703382750003008078768073580256758415920357971467791023119537066549509590761280336902181514678381888968351714193372044179810950878553305324236889627796593783462193087842194512259619552658998013537666652867135868667360971690267742997678691751890697258297476810309415754017678553006102174111069963596340757053334384729205917019498021815415232730708440059278448990983612082161171005710257597927449993352663063582568310620917833792001253431552924366059305692781153830874529470986967994136049445861926764171829507874437250265031787944821267911461678343637947047478918108592662032400484176299464765138085659537090516170681971548914221825059811615567435471983489175345333668937163938965328731349003565529808478451840970184608273455426413253435820818432312788838975915990011635951241247597955562721183391730148619507233414491710856275914090307672425998920202661177308666451901411494897837652507270048452567254327241189614063265686992768251134641266917572158421888864683381615463061599068603218133472381601897471987504513984225877430378122379150226550181228245223038231845055742510750829402184731127450184977276723133623472052283167785931081070687421127654080253069232741584733604681196377984823194292342318466656275203826584994315565544719068333426490701604787807656550296936763830843358785810139532240013295045595003809305996190916245988997788330290616021573308626226582089244539033620315835324064655863295888651272649207739549004564591941313153855655187364409385194462950390347626711695103813136246622822928544379860075609018485150970131959270060797304652411746585100543639057689041273025528100087215043096260872637822121312118150348024007410799486466953737379787788807410648090852948245585369066272926713819841917236748642821952503516944641055201149236067282547097076242490284107276958169530611378368505227843284686594317441933809572597671136771803293691895807533747841942853672603249444118931339499981906811358490812461160804880298034913899468559521055034644246379268599628567080789417705926700493602528626285859227283467457778291488273019580906131255127712938438380490307563846765134118264933900842777088757958809053503566728465858291419205629498512119754960378348341237170649477462200120778267442380035323891556291075900246303266775171461099847409132299754765127719870365166849595474003299322399286789114642212967959849381573534595933996221691411007592198161415585083046748565004557930075794404892285310217097428744698963174785061756457039972315889848005625988767699252695673472178147565133922916957113895426742211374022867143670205389991824831588713006138418732465851889289366717910214928874816674493501064821909931551467961445225884955435336239633476614772713549814223935042749421557027419763695724804822618127173147623205138949114779133399380979854836376461118430180102329680800153298066791441179974575408316573059008087095985345137301534834409235999987711492135417268200449091397630421864489204363095152012386082542004656230523106829023419619530799911381450074336001721380761731887808242565736832593851379777307447846723604765848141213852420909005012182747722604364307279469732417741931540043287303228101734962735357407133493984995379750423447933615544332171400637524467148915387498866418097904507291344804084599373940520196975881105849759037028597484943601425059941230726810450422878301806362026108375066912534091045334787019703836794837477647149167475267604379268334300342739857309636731670630092679085903243157636343778928288291491927532730824317218769332179850098205923393450922021222893414524362875429509943072747796972208411371044009760216044229679082831877556126974851696787112753926319924661471815650019624429200927084164187961615118819811968163330578856364199723201677029646628375741040223824427567879559226504862916401208509398815979125440278275286152884266476196941670220078238660981122553861693869877295945763747099783279491110625155020790623007602173378612081912246489607903456039978485046497089865293322454464590856565387047302544317192381672512033698072234877298481006261243576536478337995704668779496336290549769267865384564126754430969924140659904465644216667615977934124178277695911602846479436916616299904584224970467079954440433753249033032955105294161052390968989353516037325328357743980128040013139539969107856433425007849286476696148796871286454291814939939061367412705204874228318932631604664187317345284294449620624203256860032756212200308050672764723880133078142738581110151535617316990472408223766770268226592963183758705289805923455418724202115967890472889624190306804992055640576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_005 : BlockCertificate 1 263410 272778 40000 := by
  apply packed_block_covered 1 263410 272778 40000 263409 p_b22_1_005 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_005 : BlockCertificate 1 215974 272778 240000 :=
  block_append 1 215974 263410 272778 200000 40000 bacc22_1_004 b22_1_005 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_006 : Nat := 590661644200914313936337688704724254963873435920447782748322117478801889171652192135308944707841716102096610997888927597348304363644821800151384799935420825213494345087513177982689439675544877236498589177732365428757136976667618731474813903025690256679579590455630405705514424729327515105153798235258162694447214926113289067391085507295655186475081818753067959829642668129240204392184892274201194530860067706615765952275932299133094657530333382689538103437909934811712002121886756492182609230654677747895065573322312392689716040797420130263775706858306406887785156939012573691049806998376600159684050285437287476122341527878537619545611595654839482275088848955813665308967323738612368122795483955552826405769907263940891258934200326059198999798178245186103595368988828842668028093268832402609307435605385497955036860027075764868765247967021130405063295245244994139497700693908833175390057062512334564349223956638137425816032251279708446862396931649456740085914250201187224247733116696721862388334388916931142154755204891013063022808331578470083453268477753364084320526578152426316043791299231298898897440688502471730323689269976425471850255997961145095996722730847954052382614793304293687251213711127534112469397969147842105939417818657142456072975570107229547643683290838418480691501033703836572637618990535202394855554287167101519544010763745250691523821350493840868596154366885362215351129766613336162946854503538579494796111126815838867529043620211452537396335529922801646734943855818698188593502378487776120615699436816011466047655159449397123390836317398747679012028872591687215870101192986702044832931627345534226772810445282845247165020912773507664912291917707612858960256376980242486852934275960249571153163490072199837588019604160460105998367147885599863982701740156457806991921310482448377615214014395649959574039283379239569386053514729152940003935279106524962456537846387219054530732031703960011426866815728461120021822538179142391479185474287426495021927785434856498712817111431082856688069816884812392278711068635562111744337000594273739190866801028535708510581662429645010744550975271039805394605196129954144131547286305798949595661409277233818755132236282017486689972621766359976181456111739003850433763887180456806262148071790050258625020676727136149137421017921750548362090736228654059176717491593194913744287951938629843754032343962390702135095339380215951622717661309012893936416745503164822817860408936201975532894251926792847137497780446403792001684031129183377495326900921664910736188435797784298464680995089647496872064992532962628472371927579736001448222210967770756469237264280276663659633411111769839177826128546443478448476114446233208808803112424799750404321351546848015896481171077118096178525267932134157293487006208998132331490142353939240864351567476597902073211069694998778247314822402981478819227568111176039632741263274751878622224390110367597610015724223273180881955102021811971516980289965699214305724015603173200579161906080410317141510073148784492271112906172344600154339971129157624308134110590348341418353324325769755371886480055622160521761653635928760142573778414542277491444453668083171758698253620206779204273673017308974593795963613249824095942581909421127303230717176273844020523330386880463973045295265994563472506135258569168173463838222415662441464695885872549874969872858661860745498372993580664947384402119203705010816069215128551028926455637122280581174350890832542502733965999674339908669702930466653904925048439650552917045586116767481671752573737714846076107378984048588579143509384058332290428909750960943830767994222204044480334103590416150440117363127130809121748659851112066351216251547674409483850256361131268436138757905780965790913341107851868947629528397674146489931556441697514177459493284315805218995931416402969096689829969601800635118635937178144971767319675614092669319721052069474852317443564841244222561285591800370155009411580582032953548264469319216584765799330247096003484560455233325925266611891262803714259607559212981963717488413687357396349840383742196704780570668721405507565505623420064693546038204915644675240915034722318613013537401680375037321408872517347208686295395142960752308725570727129996713181687056665440171776442587467073760722684867441271994879359166490489944539929256856949339974440655875698027747779218233300385652711777456180692575909904316553561104044685383114706268900914134077349748271194490325401198168738304162786114300487936484341049990804006758963341621710443812721221553421213392905173242619655901393325123772695474245329547504573526204615511323951769337437859073276753291836116499995189539459056045173118075098676522213707888684185408716625587922323593376386583390709181858287655770297411384339384219165295027213711486143445754646735232047848689756364648546699097671224953817611123589994334787670075045381120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_006 : BlockCertificate 1 272778 282420 40000 := by
  apply packed_block_covered 1 272778 282420 40000 272777 p_b22_1_006 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_006 : BlockCertificate 1 215974 282420 280000 :=
  block_append 1 215974 272778 282420 240000 40000 bacc22_1_005 b22_1_006 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_007 : Nat := 235901462322158901939321747176845792853393283788730849584702520371931601993740641672240027935593674744650915413656572195404752934018516464693104254077576783227978238919760682462406657749601875439158709203924243129660276331943823684294501724227391619407367106893214658101188803812927265344836137425460073888279339460630492287852966378341757616988829919387068108346338162425218964035612704171353592645217014254501578094817878208049466274914073443622281027413539474026540180645979069052042264259709441450744801186733215706532595456273412291160743965394520245566720492523742241326558038408225038179285787903021125668293517085874101705025484740549580866108129744273142491525640466104275453272218865072560122323731066863035003797889147671343831535682879557061102078378554252947109747692896271779635873299408842579960795603236293795412050600460043874868555134017673354351745963457226250718250655094176724009267648169538854306677879145864748574308951530360782248130699743334512321707173547430868598167693018352026008595356645486816182962677894608408872094039092077952811902430690864610821952316182519397985785478621131059597215272101593526572969956606751847625388255916010794219892458900220746754399290338555078033488249657409894924608340042999504262481843677174132285740073239488261875903730522300627392029834921641058327805123802667612338842802201250811685103119191278038730060896044340185115690698781549487687895433644781789216147101667238964124806059345658219739754231300939837504578436177459669963033231205070494460922498606305520765970018360009764537271107116629434696076836083344588864213875177131456304070982779053620614647314559960255882855623850693468869174133560818491215776192205949458164178336913012659810915050739741359564102105221456815870694452762351143576841475548224894260256581535202855452849184283886962659171063663328478306749184264451036546635363271300835875241034649790984404153374629156708770940172224464157400719342755931706211590374545748826753589093030131994257298223501027040148969184654810517131419647521824882136137156198060696262401364827810296066315362864495207928235588119113905776429529581358199138903430696528384861455326766984972276139057391158803877247390482341483648513908630519574994843692265577926282181976141888805758390807099620841795483009259556782087348560471212738441657125653614860280351566754993479783135011740938856357732076605176447352567841338309204705593382971923265844693587134823796195706238102078153284912709138737087814910497960829780203978760531923079501214517944452532650241676784852813939823263906687848180684067412718564375536908145662608421489247187015903569090231941191976038306781812996364181855968045092007858635285895074232729881714388764980865579951884468910530760870481671899305539204264761274651489978171180336301874715034078037399351102094705942775527806392530974966987821487304319707783422174343600127638872746910318300984491571619503735704381660003781043103523541767977818383237800830618781437019468576027692130628981442590588461386189355470284551012807462447489893416717946811767055476533151147347408322222844525308206427029576172562388821589988468489664510400870527592469147859519812668479709221992268107138810889802639729487078920801966931442056022370193135844364571369509239402120234741963263453020435304448364573576028417769387435360316400401849175846411259279383466210509867795273446874797327622578763806200184621385897692368242906682416516495940760608424282673856191424993004846134089900733580344544292100805748659699170658107664762626827848059864297154413955433656808935233809159036794247858239713531427339769044018679374468214348864442671614116372111762616000556137336411305037447248415591779168673613815205245107090969147222660632380747388298494287646350371452672961632170748240897265960068345321739118360449309466303654961687643112833269955862312525253296379303962966972276326570598152760846979039487173618669140491066810518978600858096952803503415576102140003719373283549160595363883297688039181855328683852644124547832913579326676282111667535956617285779526032348918715678937698336303248033336384366341923077884237921817336830538937501478580504169788956868098153518405808481780501644652005792270808587830926558847404544717908304764351302413451087125379916805728403855391650776295575032458718194462412570366661162319802773666938033226769218922685395050211924029128814590941744922030785700440941524950476238597277750643372923916449914675619456049157280901054399774433307931074302049118117142921145833476812738748665104201384123381133626330090963926697372267486495691543152638121353178266579639685667530402367458671482290608486279470712364690115290844313343760587725972077435303953271049215493493827737591465212269859110880131654548078311138766129823904500680178288086410831078149619681283521620126217714945706899275115451320736535829658337536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_007 : BlockCertificate 1 282420 291947 40000 := by
  apply packed_block_covered 1 282420 291947 40000 282419 p_b22_1_007 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_007 : BlockCertificate 1 215974 291947 320000 :=
  block_append 1 215974 282420 291947 280000 40000 bacc22_1_006 b22_1_007 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_008 : Nat := 354767373797790360855559649832183850782030864532252212875942630616319918374808472421151962216797314745856753890163078900165718996342418154690490416435388263929233625795606699636650133058631304793841774487265667133153120122824869085636859240821388085833969527587335576716605565076102997012451001478410724666736191721754099731722021858722510939918503971353726343046668228057604933167228052614970130322230027434656217269370592415653057091290969682306986086033953625307740695849712657435286481950733666537161251811484599219812218092085867142305012007999680765447658906774222337967381432954587582483672648629500186883164323067420043954589038751817088773170761673726466310740731911682048535713042426356638283506733091001800649509570737532810739884586531504731353458729292021662113277031236171976635363796330464074111169894640185314884077545568328842627038730606035520686760257333273743634435212945282199458122763662585377339973663070981128317821690177505374389746783909161385072996669102565686394566075715237217108010910038232876470694786697730134586122592834746627055113584901234704638788897610205789809608764237986156678213873054559962445030433154823007640550277409657644139372848713201461995336295121418514094885568390137868645444035752932864806340926267136088093187304747578887410795648403473915165848550387849635253912579899576540266983298594204131527243994614890018142950285877715966244131366240615060022456541287115258805343944865229103007724167964359728137541493946434763218608835400121733002165832924708001196031879042997775047349210502137390034674231705299693551104204180859726636731445923397794697906133474278802089830057770242871723076051440393886710615807422932664251449737311082723662391514698707603723049732711797528719821602059013474148429716114787657863346925847082167219202181940544318917630605599366259478424666529380212440308004159726910686025868639299727263450543169408383783703846464030714543066591721944564381833962277961650423787744490794260579838782175670365986423025479906134713826890467092367650139464323932347386535871929119670072279890077836477235770264071226603657186526754191908037820911376461671544032257505398566078261454557988223249795501709570207537629996659437488077887968321306794514885615653182873996194692985439440426515182187912573686852377000357301112153831317429947682840733743509233760313850639902443903105201226320179744286331677390505176008891124384929135442340398618908898613139757248817557488243239055819275248975464510120205866774577709988009360857000990955906347531789840215255229277761784964555142361862282985693430929175697246916407721863758493937195755618558473279045943258407106997749840102048984115614469725256736389956856334509343779881734567696644751378903534151104938203063829075026468956738070714968150721512504874334820823729405131547286146058637886256931366980632397678097287203883803184754627512215361144273398069051826808108171702564733534575310281809429649049875146675546984523687159149768359011483579984173134569001174364201171951879688417067129275710723613744927070013450996714268349611943813315532541548660089431193772196606025197027043127671816416891149661597909330251493418192993024113112785311464156677790096054507500199744534542879887054252459655289552651069251506441087725827000991838575879432343506491332520182401502831809567449665844245465071085072917142843443251246874210111786281251061762304248608858687471903224608881983587145327203808346681416331972934755806481835254991299237992105886097558795653312883617960473506497545436647106563957048925099172197466317746944720058609482685734504288911397946299576091748121061527426346953890920399196978781777200889565467793796915133866084982182516286090876430600370209373313436434203792412431774975482921017629786276895102185565827603744454581637492299162745607038128404317150671794620648978929537995084235628961386227957715105986071430242678590810505083752445027266278356763566054315620910071530983236710427723031235976487746935248656128296847106516495173504563551236837223113220349424871165435148108897262430804306895068394606685708116359893619554769386374523064591037206145391984973704574261146657141041547469630445776117077053607066333909712764105562276900956392773272221488239910509609015503644970751926279472048389854029156693209896811475340976046512793735446175528411316854509083726270664379043509662684176558824924181042198495335430964535465064570857464341237073357536784857372113669424568102695699790588480253599319870761956267223156882034797725311998838548426676888384323969858802864024744985409630184753583415972504336658091396328785387366656139103983030942374804438566662525822942211184803177749739356776584092390879071524040620519796371670603544282854397202123305295617677117600633014565968321868694715086001977897802071859828481575289402097568402632356793806011582509538522280428037728239616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_008 : BlockCertificate 1 291947 301565 40000 := by
  apply packed_block_covered 1 291947 301565 40000 291946 p_b22_1_008 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_008 : BlockCertificate 1 215974 301565 360000 :=
  block_append 1 215974 291947 301565 320000 40000 bacc22_1_007 b22_1_008 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_1_009 : Nat := 64425489169821020263257451324727681369123674851807862777056638633497044298835652669403498210938862813202706483268129593089137380448834887171590751888504153240986935661762668686699903604548126985966538127638531757604008913261144224673307265226122010843492920599222753080017627647060028132156077350707665910232165145638374958603086493909588835765367679463085253459843452470545652299937489017590578061811690243158252695628219978396718156463880253189431513157961463020338599555157481403279576654118952797446421953765346500559903484473113662573617286727967478541492537498505626361184891248323280975603992081798462528703304049396406328740518931462613692160130865362061170022036944615427331038863244277898993267679809039156506528538366303891751168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_1_009 : BlockCertificate 1 301565 303058 6160 := by
  apply packed_block_covered 1 301565 303058 6160 301564 p_b22_1_009 308 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_1_009 : BlockCertificate 1 215974 303058 366160 :=
  block_append 1 215974 301565 303058 360000 6160 bacc22_1_008 b22_1_009 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref22_1 : BlockCertificate 1 1 303058 1275333 :=
  block_append 1 1 215974 303058 909173 366160 pref21_1 bacc22_1_009 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert22_1 : PrefixCertificate 303058 425111 1 :=
  block_to_prefix 1 303058 425111 1275333 pref22_1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_000 : Nat := 473339722925887012857505012739222473699219438860604127203419289999347393421844513998779226147821043094818307566628633296877297413439488443966121575184114427747702161372233194031937345266518715683509517678451984375778860762401878254217148399089751053434884350088359185160712706162508590100743373947843024528751175784021134380104350190822079131087413397772559391970770642709710652633313197969387432604395367903124125060310880690764306461738731661659220415197584297924037338117153687774552992807182105674898804628142431486480707695403771000767441693679016087467117795019177863021835469658629606622383383673469506294044818088641554141976526318475251565296301418823743969593126010765504601858937461311207250076034640603576521919915330928014451959194983070464915829185294355342341612663442975034035879128342960477661912220484563540203508044524061628026224102302369134176737083387590394612065519454547713947687718134197247150175291330710258830922527621174279941041445809453307592605326957628246512078662494328867108401894161456424777881418940434036293217173283902167149727953131105567426781097293524060007667886600755766911229804504576119946180497657432093021868128433712389513583627051360944738167784250501885175888175814840350394194050786629258268998923739235324076776728656890864220894888804914984909560674260626623292955274996589047583443436462169118905610410625245508603098945917932680002129725753779540341635957883184363071269927451297298193437829800297348662291963096904667241641931916927534136740086174404902468992755211047287464008101318794802663256080105993707918774291915672545408267021724295126857232760254978271974063243601912916797109881147290513121422918815021732504583122161646257932811510095821564300568882282338179105092920514895311795149236225867135137908629656800385086982466052530371867462014567721974154061993889002625153445081835258996278752860768719690025662621638859804183390559170803872208181517735036686634696852917202360196412798716411663269852328222309825253312797315064368913174333479923561343545112711759288410321405765623244745547190316922688748166948867374244236121367540085538796547154588649166184161797230681405520207162016332125439508203617773826116992522749315385045403589205142843786932833173863450721812530958455264914079096213189132312684779143368929771063063692140193828703552193809736455226155560325817002969313638779630326800208807997264693545499107829986843624967857436557646638499878105777113580750301286276207299272157166658373309884809278113288377991532661905703839603878317430884076178354580941589658686240037680230125091309404158491474040730859297550815517130047051214638238164829206834718302142316854284664504495166417127050748111439176646303880024898592560228223063809663701718497726823925313101252952484241872104626099572192054936092508330387308166648687578093914064710855641216434058447338949475470501505766559936816790960255526217554176601267571425664762375734278682169569801529226307792223922965088303510085398068669805576301532734561276189046014051869279224048421598104456808155820010434946170093100084813045216428002699612056567668847007366998578364717894309920470038834913963007797311246585932776321067848943756116496059282648401099121814003197895541692138141381392427473606800146996382390689662923760150392435740986693821369268777018302170194787003973280843177292311476786654407589608797474508610515451170305913469339380788569448035732160343719333763161137519367588104136041438363326493525791893133436845474844680530886094304684609055754451578094905300268264123390540592307741823083398214523975679652406369023483046150823937811410289350777228600411669876616373937057643287417540753610925138167075496224040926674802671431889608516084447107254522712631278298342594571079912183589943157060796241335850345541903341420255513725099254856939354502639757995097134666936035241071409345591929994410745988003212479279326328429249295924029101252392003536180929773894121238720687262662566679191714018030766521730975857116997381362269416786096981586631013393050050787264205982216045476647810082458654113640376228820656484047845547025193791281430711470350499210507464711122582935992332578383594276332666195880304105463746244990168515170844741380532543667477970651321272836163726876075623440489416691572430116631845961066717128211449526891513018823839707439544709833790883565347496126812808654648159399260544224871109328589664560381259371378002523212437506814432979011079148392092014867256400292269953991510279596057857658859394620373887953891878210194455262014060993031824699665390570012656805599340171955496109816933225729140255842245060807979701386319149220731419101911604566962061731469871329208726475411057557548883348399543047693054730335357198968573152131137925084863453781581721833661765639391215972364966913650242353109236329905498747574108361430036526502857444164096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_000 : BlockCertificate 5 215974 225324 40000 := by
  apply packed_block_covered 5 215974 225324 40000 215973 p_b22_5_000 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_000 : BlockCertificate 5 215974 225324 40000 := b22_5_000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_001 : Nat := 237740793604410123151951632019983887265996134185614279624457198892315295289957394064687779900770454596973059544181060828036592218981724785709330943559461021304147660398044936471066008734555857048715187459625753720512647976507189925231686558627065552296008179830388437968104502378350476113955072606489770396609081855098596682686039033313383649074087744085977776606771214518212197843307775834902297274859339136989112768523002486215815922824473187898884501736036510436494621530975064718783662901402841165559808168333318074252323259742487309565752944500501550664152143440588475792090459717974180631572550494838754176669134294345417387749849856008918785987185635980087733215312235497096482500488165461710800422169386481399127620957441049569560390933191358236373313534531635593436004030488977973281666322099833903087985566653483748282095180171888403511095616023787790471683430012402297200083321670549677403764869519887232297874107672814412522738215358589548650661177421819958741389141576386065683423363205181470883312802648065575168312281387122123299624515340841361697453628260591577454126024665528048169852762631039147436708294728487574478458780022187808235611411675490810653317886028819576850154798403470546790695521803829716378771646455206143302042876702009132975329165665311894747740334463034482744999745553519234038092135102581573945799116575505053089066279527473468372378283517395258297142735916357950179414446269102195627550065187398478088846664014392839177651255290820276964887216531914181041488346836537797915236066311465523869277770411157334698887301398735678207320991696708546780394751849679312023849516623289143447573637811884234862940495333380881219294997312334431838031387807807033602089571684665474322446236671357356001016109095683614123351223627254046059024993298368686086741994139878481676010659047764770477959650731516804852783425137195843385467778115846105060866010710619185909520840007808088501604676485478649447306657036711132529328082638602347157777071163009661785069449320446548881209769536564467467194362224730151321022348807369976406529174969933873323373243634543930788266381331938832049628254918747668492547009578268789738822292556188090829671202252094593320168597120190479514722534551659884298055830030940154647402402963635887680923630103347796162016013345831567937783561691537052352687534697254733297179972273213083292364943491692208359040533966880298988912808992928794288823522854464256934550879509784724007395299895754481667480771663132267665887250028498771720853255472856555525769410631786419033525778875050287017236658657209592828390561454316732953833360026675659069417599069623629690837007605019635486500288937844852720107632172398744484470058297247853008787009660068021288271796691929130853769049848054040646543751636828202863898582637208427700976044995636262512987837105809445210086401235824448020419597348547526728948280105533024224931953790513283629554984260160602329986807317324206008188580494296415465652038267718395329120006854055311221204264505298814741964157428503474078349141724142982223239444286342652061423235864802154376626528765385802587095964711379554376657200361192698703094126581906698696712266505950136833318904641883932604440687634990826259658264587069288194930000424933399552151301199780047494105577778006030667405315819779369914135371832594473441547383134803567759729230392373473500185250752074366733922640530166528132619355386613966130169496951321275946995343540642691934858528190526223294279721799676937456803316917573427592568815864208095906203006942150779059430492271035248120425981481701815557736675303400988835911224475288305104138795146766296050621268988799856046219382160621432409125053289404891562532271922580521564880135353918053564813334016565635348739993092232247621545844148786197805140358375532477620552658675101759861633200557409098295939167450505637159969397570895354857347070731407344758146140671155844960210279932838887290818930841227749981306378081707860558514774270057845019666915100691069208788782694663581842380027669571376578494539413532370519538778082907564002042905215348942363977114425030255060526120064892621199340573459376966198591476951820449494144250191438005122410678608281238072337686218876681723114574909639086602182854989075355603815939863195251606269959945109260390435701255341622255963813577265241777863367089683867706459946666579267801314875847707154601968744184284022508812086699228845628173192173877695324546141632066530009238928902972181761028334116584623437362663725608833272664459340744349245962842334563865414260667949586073024639390976078749777363390597355514199361625675694406359083871971272057839263486707354568191615422421451903521185484813580638249332119853260203080390084161491443470931986928154121823433664945573521766324724417332648990820110808982202212622843108322901333802498096068121773637519028292358634135945728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_001 : BlockCertificate 5 225324 234592 40000 := by
  apply packed_block_covered 5 225324 234592 40000 225323 p_b22_5_001 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_001 : BlockCertificate 5 215974 234592 80000 :=
  block_append 5 215974 225324 234592 40000 40000 bacc22_5_000 b22_5_001 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_002 : Nat := 119794586450435395331471534090181467960549282230310385700759644402358263157937869645140952094401360460376795534389904327627172589759921544324057098219014146263098698087924109477711856032510992811421150067633054800992988519912724256583715740276193629079779654341206245917514835608923678487821912682458660279008145385638040823919537696417381620232076738590274568314930628082900318771682315290431183291312308894548043914289401684873421467874869122679908057660416365104951119105653014811962484164350297597874193197541638202528194440576128374526064426791766844465145132952484452802260907137552659775539877026830159688700650236012629756105227371878786651960937030684422647494558232717166476672209346510608589858706704902921498820023405244013492653958088630487262263968212256738905283361657658919699520726269332363114459690373163909432428266225430635274664634738550520376730156802031477485205760361732467283412395077694671264527359241858181953904092166559663224954182236142765548359674171363450199949361309596920212535003059532686736335863685228913115674864256744341589785448788742385596573177018501678017084962403236482147167554081931912320337097800020407177497224580630390741989076201247886796007034355662516340066522615849743307556302686631846490941859876151586914823945278830007059866881985571065176754726449352329331774048497913974889328114597702594602762982956915138726998743240314406115398687102574075058512504464455801769254444542871289394911356533887085294218238349828118285088928503958710733275272315880615005047016822345311867678381723626744498542658715522197494360477309507838467019478118695058262651738483556842884239173947610503221813424110804229271336575018766233193729636501931642464875020325360059911800144927236961544091309034471758100784240334259366121135600341933216417810433143853788857417220865536212997420943447906587643388600384265741941932046891265162328820029460748712169698025980931000310103184302186515528550296346514603063751407016784622203210278940032057020503409813605693412163542681938199987178094681251832043412827882397421959579555124883027969357816047647676327332178567485943487138244665037015175595971198923712946945168204655095624505075442008043175487585840119674674352694571656877406773363436974324792287721725507724493268216916742021179911597782346712466360892335092685481669986007796259205477810978689006847142768358552824428137604035538190000275970431430878647249469495105052069410719903670320100941927979586539381164719878418378356130704545648804380461145450560709585952021010354108578468917158694611673724386960190990952278743241518983005267518468291800613651216016739694004146856510138603338814678206858377784921529908189064731841277292142291006596046571667948859666929506372558582436435424381954564707774918203045718964708330562706958580241551569995008112627792539923135422141505028510032050961821106807732288566326544457778287390517513445248766985669510574097199882128417505124839394280929549578663576363148506663191085082923871498829857480569277018267154246948835825931747735071519219641009238495449717585276350283410675962075167453229468163522374018762096951819472596904500381405653876486604716463780777442422714610280530520471902128379725966461726802910380247090023009951962263460091041024890201238836703185894991195801796196793805563848992059515385277174938795661399693801276629180565937802470447652037954997687894236293495479014039937689786928949530963967666881839516547980216251758609547800316324455063450036356831090193725706516311692344681510151277423264822404420632098295812721740736313169072440963960859172125563844107232996040473947785775642964447184899751766089255015979449962359374457652585422211107571584749134589813735938959739019740553399720453827206522883813047597577112343829858499412816121624054521689850967700552240093885861176364675528225953780156176833799038598996495333694641629590275532675216406600375719833161109156219601813257165386947079357710781381027252015842479146729530042742776252164090719346969006843698806222534775063247132612498872473807694671976393465683557180031746270373637236612750933431897081343826052301081426643463962895090033851271836559133414678556085164873565662109229520706315808810178025056514251721770519542120973502795468434865698261968804548149239185333629527444365650389573667246843781474536819632674242800706220419598649871869100506162316504432395080659555275872596616833991110285269215923693702540669927934787249593829750810474119699510901715575925814010186527008784528347957621743227405422535120161571988462951729703953482670570072268973588140092003471945772399651368035231841952569129525205270261900170527862482594928949237911150581671934924522162706223568618555326923724427875811021618060137779820614697126758864099627039798526883836356782963253691960288271423853793927728483647688071991883745318151313022698408797929728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_002 : BlockCertificate 5 234592 244174 40000 := by
  apply packed_block_covered 5 234592 244174 40000 234591 p_b22_5_002 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_002 : BlockCertificate 5 215974 244174 120000 :=
  block_append 5 215974 234592 244174 80000 40000 bacc22_5_001 b22_5_002 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_003 : Nat := 1860935296918930964412054295798111325393967165932055539731256959417912247434109686264656392825311134652519514898254913321450096685644667550171127033557230507659842361542576048909879701569161052605766555893700755018423078542465302631920625688762688857577220832361098563184454259053570773707065051992671469821560719285065256855869545538039593673977076776781105618487230225618259668550137552714616236604768260436231492217261233780862117209372375656359021649252776297774497459144551771434411076856478755412346318396373855452063795626795255850933836903779049453694988166577365916840226497099378751345313141703874370697148407674740255778042866231518523332543605243322686250183887548563800348213098431697422037366899663587331225741531812013936818529868154184459012783382693946987119526378035367841554867560624908308153281938760022248702020573463509697131455387424376309040140924359986971117513845763291376928403207258288467822378218064614567298121631183921492473722048625761910028701438555302259717974352311506798344625431921471734677535178026435045964844610993757312823379565113014849521206538636510651627626685556233865537914694994498772311754470700861200788891740950585884574852233289396128160755963142906753064496231100995968430710744384877163196967597142521476630903944661466909275884464199750147226008777831505790321462734938317481968232559144900730472960291473079427721716290062417307859829087320112760563780551313786336650105839943455056629501196089925040462851368040003337361617460903910956557790589699698182978387962061252301024561959868760784703586378714209822250136574851493201511232261391500698297675931993984855674792285133522320780362272737368617658469024506247185719619835854105226736803919093032100712399363816084311287044286823988350158924943433316200279007479342620461511763294736648663027774688615347180412043375282799599720241138655565931625699576567657200607254464878869316266237599119980141909060693301637135694107909594551474747852317521380381449938504659754695129515450474581442226915748939014326042324120787718112657150184838015465657449937991124301360932069864409138667066806018162581285941182853819511539917967278661124979570541290894864380799194380456035670047774236473314490565974839910509295414008835689748145042022609219344066291987658932155561341233436111280914719174324980051651685982702007008883012198142117394794699354744718427587609730568058821819694643815083920037499510787333010121048244300983711015895505254764226435353329690592528239544452533211239918252689116470165929807127241064445171373867706898885796028016990665282797409844910892134599565641000912480416599948190505036910041278926238988974037218445580619979613996731029270181407415404597217139390456967056750670682058396825489191219759494582075021805611546308066124189369276934952016469880188767111685705757201432714125504733256774829601426513852504471059734367323506588465421779343366542945212995726431647949543483606687335233842888679372766423772189011544270948054936855292845508194755533906752302452764288470578739202989467698825581673582602309557335373934747317084291136083696201884953488322160039454653263488145270541440562079233096839352619712900831150253623271245001925389300279771877004949025511159783888354766837292311039684210731441410917398275295530214598478256988126253017711670555917765380954967577305599894524266979866644552507172031418999017271580164717692631853265656384159484032848025969365975163285479800115775378008153811041259057899856297095800169022003526490688647765439746559414694850618491656261218376857860374111634761975099968062770781664124447906657164080289291549529725697882008035340632797339221522492527660121809056627540075407112120293301477775625321708233258686492133103784031272483266253508873608888318904589557449524494878971781025878013352903741755804139742981302678734483196156686742282271176371365605747158278328308653593350865179577925098271446031644834135903535970977811300788715429830619204773462917011270785592439503080056558234229881042521623052671844799184562134222610823990327629241069836923295923822208345053251273826361806052218895512000130548711740203360452216763530409460885391953587948892380126231634701036226159647567820947226785537621216651182049840022345146318383376536500466697751877580774646170161409334226013519517310150249184097228622436856049631666220929328634840815367527264993349775698181529845876682331849326618332853830006118497776385164013347408018884482885718335377886902008501209477508537994738964762845535537261561501292868763202169999692511638614513228783910602434730107330424162127788081021073294395208484550075008723606236476122113654916328815832128532471139394449330500646282423364351546547701970445076067575074827672200369688219786768861997873714349530168126424188377995252737022585989680659940587753597195460777372218023465262664192021057678374374212096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_003 : BlockCertificate 5 244174 253602 40000 := by
  apply packed_block_covered 5 244174 253602 40000 244173 p_b22_5_003 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_003 : BlockCertificate 5 215974 253602 160000 :=
  block_append 5 215974 244174 253602 120000 40000 bacc22_5_002 b22_5_003 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_004 : Nat := 1655420703687030141995574677755029513192777300099289714486104891691061514159458781446713302279847982101586768307838848939211984430659958117756365140017467455566524705024860603869857856194567966452025685545679762859485614998405840508718211228887272365553019986709682036674310637331463863637389667175073590141439750681006468860585892146209249874193324858792625102830785872266046128493858341656921581145587912326708867392055507147471994889196811409612898940282016063947552025224835333770156490581533337399014498207688820631094757106312421806826922114227466920513435970518769156505546556058754152503403838828528687420703941470283282986191124390348275692888997278245320669041701896551484865365190982063559911554937028933810592115784438685114895838432828672681345590573072269996894672861270726701436567703041302192986384631426885866852630009234841075268213783365261039419475367368869153376795489397542285007902114715164202686676696315958262267046907317395045760714428260253934874758540512573056083669580157010028070133224537917466719486082907244899488773852669432688054397413071366982887330476005473407724320831149760060094182784996382955707990856664486790103153126375599294694046049176024065581991159319768728725672815025402929826160543051664808118400217308573846525338700736042166654611888008724923530481227477146649590025295208874523382949087358832820770479465803018628719550355972814046529430693148122174479214155346767152891709574578477514207043992065696505970150301021646105571793245196197386681974830356478334192135928039930233481549833732550097925138009826403231082327199821089466494168157758157778726420410473609658659814341123494070458551430845286059061132961533148524863640321100131259823248839480901602343401054617439862072260517239237523992267585953717103271080412329582037824521902640299101273132799090851475698747286777057499111444986637929630808212812021355670125901627231769314859061071073262850525669720995292150131766354543649689078917049695221569779924780710060923416168816094941401110254741256252027797096474950183596458845265056453577018942686135454715359455161662818717729596581934291673172809232769490674951852851486257397373436243100066410152388962223500613575599281368804934751533362534994028604939187974193457411168061963176066742487595201764351525328977622816187850204731867476374119434705141475003850033341692923642988704401312667409623634961329322355827184200100692909428634705955140881271415477841886669838258460156395869395034395507409417340412922855966502934027326293851372696133669952372486633889643099340533320482429113048629198101882870628260886794051173209603660601041741106103122494956873244243181406901125928008239694603744296872200943327810728540786550404754436779929393926213821940697200436488899705186182449702162263660373497654875506805368873840319742332553093386972943787669763945412414838751922304028463082138635361593818801525188403826934726087666205307229718881157029965561440138910981827887740007940618426672530285402005088362551002584502650424482436771399588123435257984962037386462980984762582381391155896825098323382765971994434759384507285302035185623373353553306872709286037179193206343758067014640562369017477990127637384068179875612999511597281506976635232514111735425416945810144668031762604070608012684669134829513625693467016226741471931474541175494638185646986884964810020167272401698106040101592848738595908259267938540763467868003107859098254476378708910807786715757183313013619228998713466906813971738784999277696757632218327403275455323021651450648601840803815645053580166140302968389247760704568072874861381568581442782293452674299075570038252989233629880391779064370375532618825371425531998520062955964172537026464534899076391223046528970037212862550719051756489008027081586170186862217929368022189264689121943696818025338641348529723570159730680073595922729975435629739916601983296524159521190885429459950199919167506631472149874774079174180768092900429045201578872006077870086053418658272086273344455897536941292985300290713131153247782522836256365048484606195563415721622961742728345517229105853232152471876167776429883993584881931060070152788174484387816419990082669103053100121104071912247095014021281118327533188550249331178573121024286272035255992019434663313279833031215290752024010341148872856763125191667511904635391417266814695487680177594371706104030211601861577053074607711556754783816655437036800486302514925351185676324199737686394371647208906834524860097750845888181112316592595526403403197140924981005629480969308788940129883982063879570912385134264553188052794626586846303131133445587503456307531694367066605972003453490194568343456423061743334097906476940991923095132441121500914211888073605127097511807083292835555131454953716442632752972046424011385014988882576112935140498397546074184355609902116279811994060905732821027585718495477760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_004 : BlockCertificate 5 253602 263168 40000 := by
  apply packed_block_covered 5 253602 263168 40000 253601 p_b22_5_004 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_004 : BlockCertificate 5 215974 263168 200000 :=
  block_append 5 215974 253602 263168 160000 40000 bacc22_5_003 b22_5_004 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_005 : Nat := 923275935332096272858002030842288078090035070641890828694900696280973241376100788491566812414022841830809633626740477365981521075253008976604069585939762620201840823685599994138909068618973371046370251313153868895021207674453818758789609935107423328388627268611814610972149883719218222642555430029343182501764932442674260817707339535021471696482372014383189144683551421142910975677551588676249406851677212603073170156253750018786271847888701983254272814869878440972727639839280820017536610619093108056700485065954808230657508892387195147248652995855500536150862984189262232765982837256379683094522585659440518576299015530492305189824858214467369922329556573848529842835849492271724271923265004195733565812123174427279917161844245462470918128711932935506971461004237341275762050447722083960822382472800633605178167117560518766645007515896949258271631266765342464114045183084818887677168012377501469192460268625285316551073228207947425655980079024500633145296560886967463590210545144949285528644298538869075498011579528622833265886738910465464484109474484907594130394667224692929363470216461033534124197537434975987050210472704607623816965379912352357962239433796840650075189598866556965953087498341138663906716901048524674439569660733715298891598042996717572310359593792248079027979497552570616958999046361147556409083495941219235328694497189240191817625750895658721431318759987275470029220965287774737759753242236723155991914258607118171376939944127740679502409848517110426435234822577706814807670825220335693889764936714968289890110998667350032756676985574882207681503696339545499898507478398183924257332385217873405943575093199401248901856833267478574152813605709578679798099822082808567769007157426365353602135230813573393204695302274771956011703503668861918043314219419878992657618193279824990239972897990548441352735569377939025168188666429537120285922103615806980782770446342283633740862429170777489308260232568906852297703348255615340021126852290633444377284437970206711077389841389851002825565197990172643119553906825077939382348953022145736886734681117525122857886342331015061951787959903497342830994139513663004383215034992612612286235849883181187310334937054572183605437196801384654478320829854842529400749272893258403911821087752773329277598697579088332245000943911224850295961624404387576563643663875304751879327249740480994891685987750958212243865252563895852744065848403155404291233308044390531828069092129100504947441372210405197892184491913268730289819367763319887801417051093929749666005105258211442975687214061809737915271473923826994952091259454373613752098947852762172865573628924084219426825167473755757448111926158863062654618902240462546407458117415341184445777065294737765741238209954296204480679848960129015475362989405685659433575022528494593236891959820957558248778904713214804747287946661218700124455622981425536096625510172996789944481676223112645664644001065866183040013783468492850482590886621842831216970581404557375222403452376324162241307143260345116519711660072744754597132277690195435227988418880384862819636557586951352971877010239936327268778106243795758749793736414815447591742732304901412955494492076671782113841709845125879838755391838203069452608130504357941839263372468196983277879657796507043415104645896253673563967793064194519918620910345755446337899120997317425295325598996945824073800722186786025941197099728619410154237187884516156147628874970605717331750592891828650802114610959960775655821851625639087548027859705646587066054410537527106282482425948423506358966668743354305057102725613767894895602003254055760725013518226773393080598235396425374077940703830100142776525406230749543496041601047266449469694012928617071383624945412557189829795059701192898727593093685313258443754722186948355110378832424111755842812932722434240794029491994270269757569988469263723955797448366809750572047403643161010219366762426689738941804853483507056749984977902754537861520130310679995840776262247572547879388405049443865480524782461555764425280451082437820910323768404980927891632917314666386730031376135562259030291744840930316502161660586892223361511823155922572365969848253029662202114372951045902293908648548008973803626724750492196920784739185870675726816797987539138636667308269225915940229550256893495507485063429742186807390581735560892192735434559669708887455233496334552404271536374450814206419531147712222978379596306163074823754377060145505443575822812214910328279025179959411433206587717479454385868185161708675124869062145551087983581625183813405070964828837795180130926838859797439725831871494392330323193262797510653227351541271748686469221554929542864009527813680623641463076799605255014015327446709486911098831226322923181001057098244790264709660095476834867235876057015177996203280098659339807499799227464526158843955033244576983816545344293047229604692480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_005 : BlockCertificate 5 263168 272769 40000 := by
  apply packed_block_covered 5 263168 272769 40000 263167 p_b22_5_005 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_005 : BlockCertificate 5 215974 272769 240000 :=
  block_append 5 215974 263168 272769 200000 40000 bacc22_5_004 b22_5_005 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_006 : Nat := 359848008932794652111336983723524286478789655168145176553495316078613028476998282499417465299640849486399517774211719894992856398649084742956505491529823523476334775171055099455646104897009544339901210183965219610755747562539038953406755763885811097727985358240011366142159793899254334142634393575432622185646532845686161071864570486750667004237604355114900910475381372525491752582338601994717810809720911240115429925101308640463229712535643456235765551932795802770134482876321633773945622320396079590621251525787816705912242006732058915400010304885727942093642772089560690546479653098389997689598334861199224171076919535062175885033391612626611298496685959422275232334880622898774546562005051386600195093952684948094324879116975049621640420128961769451665078605428357221224324610552821584948218063777363483022456369750993828547111494649485250198644910857199880815505298800675061988250845008933458091033319516823740456661747107379497086445239637075192955306687901913479572441473463669226445574670643739278154261761883750185349019016665090736226358180532879143716620538760024620029502486397877057233379834296506979937335608768303606638156516754592745608743663106265173900905987701957376155793536939172942032257178531359935720472785935892108158646540926860053136109417302732166567906988839361712653062010168006591502177026767474177783679193744333309572134754323914708784734869584668341252013946945851794222685224853675473227090301115656871803215063062791811709073634120076850874724814241481305391741498035078884784803921226196595913956524382685328172026590972424838433463607422818686584540711571456596029213411330203150688514400525781139386885468068896999945602812156016638469018883908820999754543949931470571172967780923594781216156135430955136686684882339120159252266378008837667550215211272475895928922609966694255530160223286774296420401904367533658910346368944341747569582376688851023269277225818850434758256943427168546333757927621126413738053971564557237154681828146409043007847277403539817084519854900770473903433211471341831948387136080991502143369167550638439038424592799879259512932604425225996573749182121492597851414509281827428019745625568655711817352468527465486691653470237259228846343980986870369751522763008757074381025590871212237907560164136731320066374377624385141773501869930455221070912241142440748405372578766055290435754667159248878769049845161420908564262024772980550965818905867207658145989084157276430144359070285894502937330174751482431407044692519424668179541428292372485570931077846221877585663708271898156749192473678691751157156221089220823552777542093824377479190146387383839089528619849273813678221941232915230715194008978195002487635201494763958538545507974068935413656209059888648088010377774868741933184214833196252908310651327646510006485511425502342031019888134519926938899773285306415236065744793288628371446507448036305004769179124159168229297392891209606274939779654221814734626893713892937316034248743904917268513715966528984682776685838673255249423883960722740369918921638229636475823061401375057672415459470095450345192380290588489582648521348386393044786719100905632716927025793421875416630828682621412999603004396369134763851438934901915671188857758253277509943059180855925316789121793741954337687962386200441686404749005335732135782755001957597256850735875742770635677870142376914500436100832451111155957434414668825898499949134411332463485316960735448612328313496975691438310330546414026596040545206294424066125177070176107317235141261180348898861983082645571768883781215195734790614894997379829200935905876986302712989140759906277453421668680134979920867728072331421915333254392267827621454730640854498847790774484635818463482982179961531350079759388423792423486932583362059286790097986146522001816531878662550840843533189317501589407096945044013937477396422802681741476634979282366557135746278856122345983558079643356583322012634874659976806743161178124499685120867442640521666694100486878518074764975819121669328946407240078414621656486265023999050167910373756428599704492783734729984748021110457556807491423218457597149678513896613901443833730936104112142199516913574192905833280139491048799775436745464884637093719471774016473732054985838092763143274406068987510676664880207773907488000780317476054208598503736465051816987649301338877089907663248409311688614892219515774971211687309319049609335971209032445558875577435240180186006607666268323963722971559910754803740335500233935471378114026593536859709265103359641140707425304745017986115023303525418153785007727019866541505303746464821470003483674065112219806554407868636288132392514294049702862193956164570682231441210886051025338824656050244528651728752221525556893593267887420941409880326727743497227386304300639104927870607849446465616787540954137282980851296092083395983319020365626912638666525878352347648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_006 : BlockCertificate 5 272769 282346 40000 := by
  apply packed_block_covered 5 272769 282346 40000 272768 p_b22_5_006 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_006 : BlockCertificate 5 215974 282346 280000 :=
  block_append 5 215974 272769 282346 240000 40000 bacc22_5_005 b22_5_006 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_007 : Nat := 120712483997976498315175079913758644677400508527486475553977222408047514481170843243171029348197401730658085042918838852759879639154283976512046614520745797821131797274879399584739901373871945657695748637234190284948103312238928433014345711777437243094813776747009333530688510900458384916982280439679572819638195733962523349341554779966298971883928406044727137765244538893290683389190959628825219376923950933178102161868115009970180333065020088734400380923907569756836643920638453008340289938201106803111826255552121444322621758548908922135845343559499780403089670721231455700880183177529206759125789424482067868959051108826257758783633262579118168871823800307572592006130768420788710310846551203690763452795557960391707455960643234762367553042957532345075826499666010928033223217136347348245402019618334105800321049698185231631084283697636727501041989680476415466568765306315179202861805823202620321458548620397698076413587550926323886947648605615239744473721408224241580410223851635266170220931806439305819901223815503576058520022670781785200674316759675294216910201549085474521791360983439434737214096864665602710007133141709241285147918259905398960072701088865403528178126166668603251458291341920326477392560462732487887540574077748758173860747997538178022993870473602943695637915701148542119258341936778519949075205390104702945196815942550810844924582137620907356135130167618449621142963787327701769895689551683765516348903226029562417617582366634569935732068977058692756524893460650492049481147651107465079274845899757283490401954192458849707784253300830179881227990414241077543533642971747326017042058614734608433246559824257046412638305163504347037268483930947834482065813762076423899244413350788409571888135433576833683614170782823038437432638031082870793339230205137279424267857963272352839969813171019149926601617732406338086352706194956519829365281562686904830991323140224045173219926425966920403657051072213448275091012079748700913900173096800645882504556559605198037313424672882799872720207463694430812808666236987026887952034591649249605140053649879586960864402968265222275661502286806800599100571634212008758892980720884894102779991122785647333539714504818168392463967747871103836735100678021269648753391261712129757645990433823884136040339724902869866069773460510545330337648990483361224239514981794882046168450427294921727821689962924465728694242600143644308842266965732255638138783389903395389555682757499555582282723888644321809221391668742908483612209633445513047715439058661280280541066124810451633150119397767616530919228410731877819452422875172575376650647897497259341233803646795730800865190166143271483466081793141934289048664625636774311548728638767557815508495447341062875688881851903095944842997237258398210147651870858874437415421678815997241770137692246812591631032563780987577918489371635742860399241136051033559007053477368885215484683917331885087653702218693800457031194031229072890796758993516783461508185982267574073796217906636530109014577383426393395281436167232701873400773672860351107109231733313483734362537284767761083885678899905923390011409434173682514193288211426484352230173584226457832587149975751866096323290055445603596229918103052532869118471564298300902813105251661453921676346571719894991194372560630584497146557063085943261498850363030110367871359214048048187745152288237660880268993832557247921368657747347670018091268921453788641804897345510622721844095036531875872413181168561469802564700279071890996213069033525155995030040624402876516472264019164315499238410026022663046222937201923394314153567922733018970160968475006635088043057086772059144567809170999913281428517531510355262025989020725326890161465583026719583453635775011418263387786409131650256817934953980511203011308078561718298895410161890074327495076565160135421060173508051098884174975352820956253704402260553113068704506173963070051713928470633859717270994596396247824323805977575316311324275274481420705302061846021848180137851409562689522488888164347089597116787356908658625871933527456624433319166768770761379568136054849181973537222137891294976976956027335530974851430266580801674132151915146505619411371338456207985567294586346875693625429295162261111973791510229144844713873047747139325622874250604072472193428620266361805825223131268020022536802869667343249707022102784273977209356824861819982120152600955384861642349928103123523331284484209443563508819304600754009996089251377829313373051463250747395583342721371439465074193895364499703874483247309239749015494662352470575150803001576855781537460785538191536117677149412078293430400802798895476190969411922951338834759237024929723757918956930428347320446950014138274391905270910979197555359842390628789710337819041212763725050635810424598069705783934283937869406968978672213520297573046284365633132792776730895409298388892583553759446528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_007 : BlockCertificate 5 282346 291966 40000 := by
  apply packed_block_covered 5 282346 291966 40000 282345 p_b22_5_007 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_007 : BlockCertificate 5 215974 291966 320000 :=
  block_append 5 215974 282346 291966 280000 40000 bacc22_5_006 b22_5_007 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_008 : Nat := 471799346274264965821836337205089371992053087494795228740273976196714278455362704443781665073931339724164522600018168721838098074531784500666575259803609507697989522708460591911211418372277459026712081161561639010423070934096831424268584600184166292033798488977860671419026838986630898612138671289528523589966302442854146538502687128580882710958532677068524779946462367441962352140646622833312142133843656684568308769419939262941964727428726758632780221030022884258769717869463208895143445216050534093152307546378757572720411883895329758053879944940550613909421866560849608287126501141856123440069616160451379989158652885088854989648339145971197641132676131040495759599403998783944948019960592004175453512715827253492622871664532332834709185031515549564147864589643172260092051874040387947640115225388317578641364300697670505649299750089804631712243358519674610807980821891090331196612816243328425550973812326652413092974154764722079989622300220720192788716560088001367184383087468116869831726338043566897823223079341082266859716218606588912151905500229918759524480868014594688596291183970387425583136700929024418876786511727603336180197359820824038351361522471003427800240444512382022309098164615277825907815526385307289188940463288818330044607402310458059443424122765658904013275329753102295252144378361971809122427952873586600570741014752155059465761058237796194238960861904382199533345578469774008236664021980708284559725433883952152217102119266194596514760303443265292747061298728632350936909720314651322376999991947758232115549603804673675996980324849336656929495546622363223823341128437928427166136058347413163856888738466179097000781586980315934145636059141177116193766399154569461651412111721206079341921386786224299368431340770025260060403629541561054531061469888679785626909482747418395594073000879285851213601969218318054336472796575364234643351802739547904691523388005559354735488559153955572415737663124449623657749925633995679402046013438904615038793386100688141024405008761318801959538436505571558727605767780113555115657040948266419623971774365191560958451159503337405702771904686995949800099035105271902543694207787576896609097319594581415530332736149508369237570054598769547078522722394878912903191705587822611004312028219698309996370505180403317373590203320368564645497926170777117771844373253440733376141294035600851112196789348117082723225166274151082604173506465166420602912111232025358929761450064767685789898642576400563624460125552394497358212382608924446085804763793680372380672568125434629739181860483405374591421965625500862537081182040940685363941718946676783279316885167186711173540191088898108460887011035184531512458039500619481151117309823320027160704151777563470549459856053010681172381073005851572634306952639787676836410941174390033965695495663591823925126231053121737958520549764894478376916470797701699656405854338393251085776338933198069633910268835836817071301413549631338784622119136620266934766854879557830799968804210159378172221317847151674591239710683140322473300656338984713966803997204267762748019446844931649552736947613630317727660107872108927566974753556239570806698766633688405636462431868312962159782430112427410139659758698044229014725772596682735930118195100437732722171554629909951535695597515150979582908706789289673589622605437628227033522712723281440579142739398350968750505712064172847407436681425587122346865865986156608018163568591755044957662662268660315328358329829102971970257757905001022636452523789777892353235864986237808356618118319862394401474178760992440412951975488675247370192850624279229002563957231125708893168110438463434786957114216345861135627572158311773569610344566849214490642116025673195553590771822789381764773591573883804052655217807971424111476439586726840466086470905216311215047681533855187358236310059640365914201846351072283513866719801219364712904283435032801132754340761276674403256179781617749783588966839730389562991208993690237373631494861191635663789748688785814724316622568886017521947495889504741257959202900212518819811589735665343780141519319203677846377693798405518174715702223920023860270216430102711842678691552430997511284576256614097231172488648029748775094371872265403438689032594259205754122149232180111982716959378388915687419054247797628649843756357519234647678396151652003827439086558383585377934906640491695979372601751570366620753136074568108484973425156480434521593078417189955528909811767741236783792013419299773458223600830552450965765350606481696647228622475361652308139333647881198122297148599373989016961486817617192886195892505631786361304788453649967843817248700743391908420828056524731551821592735734811887496778762843065544505110602512887061261463313591264654591335750237768686991911365442083088856748884261232469078523690853599215279289485891878828705235309556662157258553218965494927938946304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_008 : BlockCertificate 5 291966 301576 40000 := by
  apply packed_block_covered 5 291966 301576 40000 291965 p_b22_5_008 2000 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_008 : BlockCertificate 5 215974 301576 360000 :=
  block_append 5 215974 291966 301576 320000 40000 bacc22_5_007 b22_5_008 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p_b22_5_009 : Nat := 18149096683080650385071459829213337774533645490692955316908118190775760204207983467177853304317346438883294022192489340351559651675000024445152957006777431538032528047140878964029829997727843316637416101143126566350604112077313546554875044654784225644188121797086197779638755574558417070198268019174946381157483533583177456271610151371289287794276362258673470835164979562833989205078338563170312147932072511755355353045871000579178065274244010533970508749347780077064827648950573680608192634414848728152327559666768039595876660175338904461577778816434676717168312162529342943567177903019808783546876743799003537130465834906883900622076551687127914846577538334677681348853483358717407574436031174070000942510926236812288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_5_009 : BlockCertificate 5 301576 303058 5980 := by
  apply packed_block_covered 5 301576 303058 5980 301575 p_b22_5_009 299 3163 P P_covered P_pos
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bacc22_5_009 : BlockCertificate 5 215974 303058 365980 :=
  block_append 5 215974 301576 303058 360000 5980 bacc22_5_008 b22_5_009 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pref22_5 : BlockCertificate 5 1 303058 1276507 :=
  block_append 5 1 215974 303058 910527 365980 pref21_5 bacc22_5_009 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert22_5 : PrefixCertificate 303058 425111 5 :=
  block_to_prefix 5 303058 425111 1276507 pref22_5 (by decide)
end GoldbachFiniteData
end

-- GoldbachShortGate.lean
section
open GoldbachFinitePlan GoldbachTailBridge GoldbachEarlierTail
namespace GoldbachFiniteData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shortBounds : List (ℕ×ℕ) := [
  (321,416),
  (417,542),
  (543,707),
  (708,945),
  (946,1265),
  (1266,1693),
  (1694,2311),
  (2312,3134),
  (3135,4295),
  (4296,5896),
  (5897,8069),
  (8070,11114),
  (11115,15280),
  (15281,21173),
  (21174,29290),
  (29291,40669),
  (40670,56507),
  (56508,78935),
  (78936,110189),
  (110190,154198),
  (154199,215973),
  (215974,303057),
  (303058,425111),
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_cover (m : ℕ) (h1 : 321≤ m) (h2 : m≤333333) :
    ∃ p∈shortBounds, p.1≤ m ∧ m≤ p.2 := by
  simp only [shortBounds,List.mem_cons,exists_eq_or_imp]
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem short_prefixes : ∀ p∈shortBounds, ∀ r, r=1 ∨ r=5 → PrefixCertificate p.1 p.2 r := by
  intro p hp r hr
  simp [shortBounds] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact cert00_1
  · exact cert00_5
  · exact cert01_1
  · exact cert01_5
  · exact cert02_1
  · exact cert02_5
  · exact cert03_1
  · exact cert03_5
  · exact cert04_1
  · exact cert04_5
  · exact cert05_1
  · exact cert05_5
  · exact cert06_1
  · exact cert06_5
  · exact cert07_1
  · exact cert07_5
  · exact cert08_1
  · exact cert08_5
  · exact cert09_1
  · exact cert09_5
  · exact cert10_1
  · exact cert10_5
  · exact cert11_1
  · exact cert11_5
  · exact cert12_1
  · exact cert12_5
  · exact cert13_1
  · exact cert13_5
  · exact cert14_1
  · exact cert14_5
  · exact cert15_1
  · exact cert15_5
  · exact cert16_1
  · exact cert16_5
  · exact cert17_1
  · exact cert17_5
  · exact cert18_1
  · exact cert18_5
  · exact cert19_1
  · exact cert19_5
  · exact cert20_1
  · exact cert20_5
  · exact cert21_1
  · exact cert21_5
  · exact cert22_1
  · exact cert22_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_H2_earlier : OriginalTail := by
  intro m hm r hr
  by_cases hlarge : 333334≤ m
  · exact original_earlier_tail m hlarge r hr
  · obtain ⟨p,hp,hl,hu⟩ := short_cover m (by omega) (by omega)
    exact prefix_interval p.1 p.2 r (short_prefixes p hp r hr) m hl hu
end GoldbachFiniteData
end

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R6_H1_R1.H2 := by
  intro m hm r hr
  exact GoldbachFiniteData.full_H2_earlier m hm r hr
