import OMAReductions.R_oeis_a287299_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.Chebyshev

-- Credit: @Andolini001

section
namespace A287299ChebyReflection
open scoped BigOperators

set_option maxHeartbeats 0 in
def units12 : Finset ℕ := {1,5,7,11}

set_option maxHeartbeats 0 in
def foldCount (d s : ℕ) (k : ℤ) : ℤ :=
  (k-(d:ℤ)*s)/(12*(d:ℤ))+1

set_option maxHeartbeats 0 in
theorem unit_cases {a : ℕ} (ha : a∈units12) :
    a=1 ∨ a=5 ∨ a=7 ∨ a=11 := by simpa [units12] using ha

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem residue_product_units {b r : ℕ} (hb : b∈units12) (hr : r∈units12) :
    (b*r)%12∈units12 := by
  rcases unit_cases hb with rfl|rfl|rfl|rfl <;>
    rcases unit_cases hr with rfl|rfl|rfl|rfl <;> decide

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem fold_add_period_mul {d s L : ℕ} (hd : 0< d) (hL : d∣L) (k t : ℤ) :
    foldCount d s (k+12*(L:ℤ)*t) = foldCount d s k + ((L/d:ℕ):ℤ)*t := by
  let D := 12*(d:ℤ)
  have hD : D≠0 := by dsimp [D]; positivity
  have E : k+12*(L:ℤ)*t-(d:ℤ)*s =
      (k-(d:ℤ)*s)+(((L/d:ℕ):ℤ)*t)*D := by
    have H : (d:ℤ)*((L/d:ℕ):ℤ)=(L:ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hL)
    conv_lhs => rw [←H]
    dsimp [D]
    ring
  unfold foldCount
  change (k+12*(L:ℤ)*t-(d:ℤ)*s)/D+1 = (k-(d:ℤ)*s)/D+1+((L/d:ℕ):ℤ)*t
  rw [E,Int.add_mul_ediv_right _ _ hD]
  omega

end A287299ChebyReflection
end

section
namespace A287299TaggedTwelve
open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
def logRatio (n : ℕ) : ℚ :=
  let p := 2^(Nat.log 2 n)
  ((n:ℚ)-(p:ℚ))/((n:ℚ)+(p:ℚ))

set_option maxHeartbeats 0 in
def logSeries (t : ℚ) : ℚ :=
  2*∑ j∈Finset.range 13, t^(2*j+1)/(2*(j:ℚ)+1)

set_option maxHeartbeats 0 in
def logLower (n : ℕ) : ℚ :=
  logSeries (logRatio n)+(Nat.log 2 n:ℚ)*(6931471803/10^10)

set_option maxHeartbeats 0 in
def logUpper (n : ℕ) : ℚ :=
  logSeries (logRatio n)+2*(logRatio n)^27/(1-(logRatio n)^2)+
    (Nat.log 2 n:ℚ)*(6931471808/10^10)

set_option maxHeartbeats 0 in
theorem log_enclosure {n : ℕ} (hn : 0< n) :
    (logLower n:ℝ) ≤ Real.log n ∧ Real.log n ≤ (logUpper n:ℝ) := by
  let k := Nat.log 2 n
  let p : ℕ := 2^k
  let N := (n:ℝ)
  let P := (p:ℝ)
  let t := (N-P)/(N+P)
  have hnR : 0< N := by unfold N; exact_mod_cast hn
  have hp0 : 0< p := by unfold p; positivity
  have hpR : 0< P := by unfold P; exact_mod_cast hp0
  have hpN := Nat.pow_log_le_self 2 hn.ne'
  have hPN : P≤ N := by
    change (p:ℝ)≤ (n:ℝ)
    exact_mod_cast hpN
  have ht0 : 0≤ t := by unfold t; exact div_nonneg (sub_nonneg.mpr hPN) (by positivity)
  have ht1 : t< 1 := by unfold t; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hEq : (1+t)/(1-t)=N/P := by
    unfold t
    have H : 0< N+P := by positivity
    field_simp [H.ne',hpR.ne']
    <;> ring
  have hPLog : Real.log P=(k:ℝ)*Real.log 2 := by unfold P p; push_cast; rw [Real.log_pow]
  have hNLog : Real.log N=Real.log (N/P)+(k:ℝ)*Real.log 2 := by
    rw [Real.log_div hnR.ne' hpR.ne',hPLog]
    ring
  have hlow := Real.sum_range_le_log_div ht0 ht1 13
  have hhigh := (abs_le.mp (Real.sum_range_sub_log_div_le
    (show |t|<1 by simpa only [abs_of_nonneg ht0]) 13)).2
  rw [hEq] at hlow hhigh
  rw [abs_of_nonneg ht0] at hhigh
  norm_num only [show 2*13+1=27 by decide] at hhigh
  have htRat : (logRatio n:ℝ)=t := by unfold logRatio t N P p k; push_cast; rfl
  have hS : (logSeries (logRatio n):ℝ)=
      2*∑ j∈Finset.range 13,t^(2*j+1)/(2*(j:ℝ)+1) := by
    unfold logSeries
    push_cast
    rw [htRat]
  have hk : 0≤ (k:ℝ) := by positivity
  have H2L : ((6931471803:ℝ)/10^10)≤ Real.log 2 := by
    norm_num
    linarith [Real.log_two_gt_d9]
  have H2U : Real.log 2≤ ((6931471808:ℝ)/10^10) := by
    norm_num
    linarith [Real.log_two_lt_d9]
  have HL := mul_le_mul_of_nonneg_left H2L hk
  have HU := mul_le_mul_of_nonneg_left H2U hk
  constructor
  · unfold logLower
    push_cast
    rw [hS]
    change 2*(∑ j∈Finset.range 13,t^(2*j+1)/(2*(j:ℝ)+1))+
      (k:ℝ)*(6931471803/10^10)≤ Real.log N
    linarith
  · unfold logUpper
    push_cast
    rw [hS,htRat]
    change Real.log N≤ 2*(∑ j∈Finset.range 13,t^(2*j+1)/(2*(j:ℝ)+1))+
      2*t^27/(1-t^2)+(k:ℝ)*(6931471808/10^10)
    rw [hNLog]
    apply add_le_add _ HU
    rw [show 2*t^27/(1-t^2)=2*(t^27/(1-t^2)) by ring]
    linarith only [hhigh]

end A287299TaggedTwelve
end

section
namespace A287299ChebyReflection
open A287299TaggedTwelve
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
structure FloorRow where
  d : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
deriving Repr, DecidableEq

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def FloorRow.main (x : FloorRow) : ℤ := x.a+x.b+x.c+x.e

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def FloorRow.atUnit (x : FloorRow) (b : ℕ) : ℤ :=
  if b=1 then x.a else if b=5 then x.b else if b=7 then x.c else x.e

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def FloorRow.chunk (x : FloorRow) (r k : ℕ) : ℤ :=
  let v := k/x.d
  let u := v/12
  let t := v%12
  x.main*u+(if (1*r)%12≤ t then x.a else 0)+
    (if (5*r)%12≤ t then x.b else 0)+(if (7*r)%12≤ t then x.c else 0)+
      (if (11*r)%12≤ t then x.e else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def certificateRows : List FloorRow := [
  ⟨1,50399999620,0,0,0⟩,
  ⟨2,0,0,0,0⟩,
  ⟨3,0,0,0,0⟩,
  ⟨4,0,0,0,0⟩,
  ⟨5,0,-50400000000,0,0⟩,
  ⟨6,0,0,0,0⟩,
  ⟨7,0,0,-50400000000,0⟩,
  ⟨8,0,0,0,0⟩,
  ⟨9,0,0,0,-4684493520⟩,
  ⟨10,0,0,0,-45715506480⟩,
  ⟨12,-50400000000,0,0,0⟩,
  ⟨14,0,-10531180800,0,0⟩,
  ⟨15,0,-1851953040,0,0⟩,
  ⟨16,0,-38016861120,0,0⟩,
  ⟨18,0,0,-50400000000,-6288725520⟩,
  ⟨20,0,-811944000,0,-10005070320⟩,
  ⟨21,0,811944000,0,-34106204160⟩,
  ⟨24,0,-7549869600,0,0⟩,
  ⟨28,0,-42850130400,0,0⟩,
  ⟨30,-18483983280,0,-50400000000,0⟩,
  ⟨35,-18564421680,-4684493520,0,38388677040⟩,
  ⟨36,-13351595040,-12587904000,0,-15060341520⟩,
  ⟨40,0,-33127602480,0,-6956268480⟩,
  ⟨42,0,0,-50400000000,-16372067040⟩,
  ⟨45,0,0,4684493520,0⟩,
  ⟨48,0,-50400000000,0,-8651139840⟩,
  ⟨56,-33765888240,0,-1021673520,-41748860160⟩,
  ⟨60,-16634111760,39970465920,-2526476400,0⟩,
  ⟨63,0,15114027600,-1136343600,-4346405280⟩,
  ⟨70,10393770240,-4942470960,-18160203600,-46053594720⟩,
  ⟨72,-50262589440,0,-32239796400,0⟩,
  ⟨80,3731999040,-35588906640,0,-50400000000⟩,
  ⟨84,5851213200,-21526540560,14198970240,0⟩,
  ⟨90,-20114393040,6973424640,2094825600,50400000000⟩,
  ⟨105,-45715506480,-30936124800,3425622480,-38016861120⟩,
  ⟨112,23090291280,-19463875200,10239158160,18933657120⟩,
  ⟨120,-20224910160,-17548181280,-52347884400,0⟩,
  ⟨126,-10052642880,-26563093200,-28010687040,428163120⟩,
  ⟨140,12525196320,-2043714960,-47544567840,-21871901520⟩,
  ⟨144,3709102320,-4245010560,-38039757840,-10425975840⟩,
  ⟨168,-43311350880,-27231523200,1851953040,-31776010560⟩,
  ⟨180,-3547776960,13351595040,-3556234080,-10521201600⟩,
  ⟨210,3457198080,-10667961360,-44615466000,-12882859920⟩,
  ⟨240,39267542160,1219548960,54459306720,11621715840⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def den : ℤ := 50400000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def checkWeight (r k : ℕ) : ℤ :=
  certificateRows.foldl (fun s row => s+row.chunk r k) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def checkAt (r k : ℕ) : Prop :=
  checkWeight r k ≤ (if r=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
instance (r k : ℕ) : Decidable (checkAt r k) := by unfold checkAt; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowsPositiveDivisors : certificateRows.all (fun r => decide (0< r.d ∧ r.d∣5040)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowsNormalize : (certificateRows.map (fun r => r.main * ((5040/r.d : ℕ):ℤ))).sum=0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowsAbs : (certificateRows.map (fun r => |r.a|+|r.b|+|r.c|+|r.e|)).sum≤ 43*den := by decide +kernel

end A287299ChebyReflection
end

section
namespace A287299Periodic

set_option maxHeartbeats 0 in
def within (M N : ℕ) (S : Finset ℕ) :=
  (Finset.range N).filter (fun i => i%M∈S)

set_option maxHeartbeats 0 in
def tail (M N : ℕ) (S : Finset ℕ) :=
  S.filter (·< N%M)

set_option maxHeartbeats 0 in
theorem count_range {M N : ℕ} (hm : 0< M) {S : Finset ℕ}
    (hS : ∀ r∈S, r< M) :
    (within M N S).card = (N/M)*S.card + (tail M N S).card := by
  let A := (Finset.range (N/M)) ×ˢ S
  let B := ({N/M} : Finset ℕ) ×ˢ tail M N S
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro ⟨x,y⟩ hx hy
    have H := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have E := Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
    omega
  have hbij : (within M N S).card=(A∪B).card := by
    apply Finset.card_bij (fun i _ => (i/M,i%M))
    · intro i hi
      obtain ⟨hiN,hiS⟩ := Finset.mem_filter.mp hi
      have hin := Finset.mem_range.mp hiN
      apply Finset.mem_union.mpr
      by_cases h : i/M< N/M
      · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h,hiS⟩)
      · have he : i/M=N/M := Nat.le_antisymm (Nat.div_le_div_right hin.le) (by omega)
        have hi' := Nat.mod_add_div i M
        have hn' := Nat.mod_add_div N M
        rw [he] at hi'
        exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he,
          Finset.mem_filter.mpr ⟨hiS,by omega⟩⟩)
    · intro i hi j hj he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      have hI := Nat.mod_add_div i M
      have hJ := Nat.mod_add_div j M
      rw [h1,h2] at hI
      omega
    · intro ⟨j,r⟩ h
      have hR : r∈S := by
        rcases Finset.mem_union.mp h with h|h
        · exact (Finset.mem_product.mp h).2
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
      have hmod : (M*j+r)%M=r := by
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (hS r hR)]
      have hdiv : (M*j+r)/M=j := by
        rw [Nat.mul_add_div hm,Nat.div_eq_of_lt (hS r hR),Nat.add_zero]
      have hlt : M*j+r< N := by
        have hn := Nat.mod_add_div N M
        rcases Finset.mem_union.mp h with h|h
        · have hj := Finset.mem_range.mp (Finset.mem_product.mp h).1
          have hmul := Nat.mul_le_mul_left M (show j+1≤ N/M by omega)
          rw [Nat.mul_add,Nat.mul_one] at hmul
          have hr := hS r hR
          omega
        · have hj := Finset.mem_singleton.mp (Finset.mem_product.mp h).1
          have hr := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
          change j=N/M at hj
          change r< N%M at hr
          rw [hj]
          omega
      exact ⟨M*j+r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,(by rw [hmod]; exact hR)⟩,by simp [hdiv,hmod]⟩
  rw [hbij,Finset.card_union_of_disjoint hd]
  simp [A,B,Finset.card_product]

end A287299Periodic
end

section
namespace A287299ChebyReflection
open scoped BigOperators

set_option maxHeartbeats 0 in
def lane12 (N b : ℕ) : Finset ℕ := (Finset.range (N+1)).filter (·%12=b)

set_option maxHeartbeats 0 in
noncomputable def laneLog (N b : ℕ) : ℝ := ∑ m∈lane12 N b, Real.log m

set_option maxHeartbeats 0 in
theorem unit_pos_lt12 {b : ℕ} (hb : b∈units12) : 0< b ∧ b< 12 := by
  rcases unit_cases hb with rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 0 in
theorem coprime_to_mod12 (n : ℕ) : n.Coprime 12 ↔ n%12∈units12 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm n 12,Nat.gcd_rec 12 n]
  have h : n%12< 12 := by omega
  generalize n%12=r at *
  interval_cases r <;> decide

set_option maxHeartbeats 0 in
theorem lane12_card_fold {N b : ℕ} (hb : b∈units12) :
    ((lane12 N b).card:ℤ)=foldCount 1 b N := by
  obtain ⟨hb0,hb12⟩ := unit_pos_lt12 hb
  have E : lane12 N b=A287299Periodic.within 12 (N+1) {b} := by
    ext x; simp [lane12,A287299Periodic.within]
  rw [E,A287299Periodic.count_range (by decide : 0< 12) (by simpa using hb12)]
  unfold A287299Periodic.tail foldCount
  have H := Nat.mod_add_div (N+1) 12
  by_cases hs : b< (N+1)%12
  · have hsZ : (b:ℤ)< ((N:ℤ)+1)%12 := by exact_mod_cast hs
    simp [Finset.filter_singleton,hs]
    push_cast
    omega
  · have hsZ : ¬(b:ℤ)< ((N:ℤ)+1)%12 := by exact_mod_cast hs
    simp [Finset.filter_singleton,hs]
    push_cast
    omega

set_option maxHeartbeats 0 in
theorem mul_mod_lane_iff {p m b : ℕ} (hb : b∈units12) (hp : p%12∈units12) :
    (p*m)%12=b ↔ m%12=(b*(p%12))%12 := by
  rw [Nat.mul_mod]
  have hh : m%12< 12 := by omega
  generalize m%12=t at *
  generalize p%12=r at *
  rcases unit_cases hp with rfl|rfl|rfl|rfl <;>
    rcases unit_cases hb with rfl|rfl|rfl|rfl <;> interval_cases t <;> decide

set_option maxHeartbeats 0 in
theorem lane_multiples_card {N b p : ℕ} (hb : b∈units12) (hp : p%12∈units12) :
    ((lane12 N b).filter (p∣·)).card=(lane12 (N/p) ((b*(p%12))%12)).card := by
  have hp0 : 0< p := by have H := unit_pos_lt12 hp; omega
  symm
  apply Finset.card_bij (fun m _ => p*m)
  · intro m hm
    obtain ⟨hLim,hTag⟩ := Finset.mem_filter.mp hm
    have H := (Nat.le_div_iff_mul_le hp0).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hLim))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [mul_comm]; omega),
      (mul_mod_lane_iff hb hp).mpr hTag⟩,dvd_mul_right _ _⟩
  · intro i hi j hj hh
    exact Nat.eq_of_mul_eq_mul_left hp0 hh
  · intro m hm
    obtain ⟨hM,hD⟩ := Finset.mem_filter.mp hm
    obtain ⟨hLim,hTag⟩ := Finset.mem_filter.mp hM
    let j := m/p
    have E : p*j=m := Nat.mul_div_cancel' hD
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,E⟩
    · have hJ : j≤ N/p := Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hLim))
      omega
    · apply (mul_mod_lane_iff hb hp).mp
      rwa [E]

set_option maxHeartbeats 0 in
theorem laneLog_mangoldt {N b : ℕ} (hb : b∈units12) :
    laneLog N b =
      ∑ p∈(Finset.range (N+1)).filter (fun p => p%12∈units12),
        ArithmeticFunction.vonMangoldt p * (foldCount 1 ((b*(p%12))%12) (N/p:ℕ):ℝ) := by
  classical
  have hb0 := (unit_pos_lt12 hb).1
  unfold laneLog
  have H (m : ℕ) (hm : m∈lane12 N b) :
      m.divisors = (Finset.range (N+1)).filter (·∣m) := by
    obtain ⟨hM,he⟩ := Finset.mem_filter.mp hm
    have hmN := Finset.mem_range.mp hM
    have hm0 : 0< m := by omega
    ext p
    rw [Nat.mem_divisors,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun hp => ⟨(Nat.le_of_dvd hm0 hp.1).trans_lt hmN,hp.1⟩,
      fun hp => ⟨hp.2,hm0.ne'⟩⟩
  calc
    _ = ∑ m∈lane12 N b, ∑ p∈(Finset.range (N+1)).filter (·∣m),
        ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [←ArithmeticFunction.vonMangoldt_sum,H m hm]
    _ = ∑ p∈Finset.range (N+1), ∑ m∈(lane12 N b).filter (p∣·),
        ArithmeticFunction.vonMangoldt p := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      split_ifs with hpU
      · rw [lane_multiples_card hb hpU]
        have HH := lane12_card_fold (N:=N/p) (residue_product_units hb hpU)
        have HH' : ((lane12 (N/p) (b*(p%12)%12)).card:ℝ)=
          (foldCount 1 (b*(p%12)%12) (N/p:ℕ):ℝ) := by exact_mod_cast HH
        rw [HH']
      · have hh : ((lane12 N b).filter (p∣·))=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro m hm
          obtain ⟨hmL,hd⟩ := Finset.mem_filter.mp hm
          have hM : m.Coprime 12 := (coprime_to_mod12 m).mpr ((Finset.mem_filter.mp hmL).2 ▸ hb)
          exact hpU ((coprime_to_mod12 p).mp (hM.coprime_dvd_left hd))
        rw [hh]
        simp

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def component (d s k : ℕ) : ℤ :=
  ((k/d/12:ℕ):ℤ)+(if s≤ (k/d)%12 then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def boundComponent (d s : ℕ) (weight : ℤ) (lo hi : ℕ) : ℤ :=
  weight*component d s (if 0≤ weight then hi else lo)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def FloorRow.tile (x : FloorRow) (r lo hi : ℕ) : ℤ :=
  boundComponent x.d ((1*r)%12) x.a lo hi+
  boundComponent x.d ((5*r)%12) x.b lo hi+
  boundComponent x.d ((7*r)%12) x.c lo hi+
  boundComponent x.d ((11*r)%12) x.e lo hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def tileBound (r lo hi : ℕ) : ℤ :=
  certificateRows.foldl (fun s row => s+row.tile r lo hi) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def checkTiles (r : ℕ) (cap : ℤ) : ℕ → List ℕ → ℕ → Bool
  | lo, [], stop => decide (lo=stop)
  | lo, hi::tail, stop =>
    decide (lo≤ hi) && decide (tileBound r lo hi≤ cap) && checkTiles r cap (hi+1) tail stop

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem component_count {d s k : ℕ} (hd : 0< d) (hs : 0< s ∧ s< 12) :
    component d s k=foldCount d s k := by
  let v := k/d
  let u := v/12
  let t := v%12
  let q := k%d
  have E1 : (d:ℤ)*v+q=k := by
    exact_mod_cast (show d*(k/d)+k%d=k by rw [add_comm]; exact Nat.mod_add_div k d)
  have E2 : (12:ℤ)*u+t=v := by
    exact_mod_cast (show 12*(v/12)+v%12=v by rw [add_comm]; exact Nat.mod_add_div v 12)
  have hq : q< d := by dsimp [q]; exact Nat.mod_lt _ hd
  have hq0 : (0:ℤ)≤ q := by positivity
  have ht : t< 12 := by dsimp [t]; exact Nat.mod_lt _ (by decide)
  have d0 : (0:ℤ)< d := by exact_mod_cast hd
  have D0 : (12*(d:ℤ))≠0 := by positivity
  have hqZ : (q:ℤ)< d := by exact_mod_cast hq
  have S (h : s≤ t) : (k-(d:ℤ)*s)/(12*(d:ℤ))=(u:ℤ) := by
    have H : ((k:ℤ)-(d:ℤ)*s) =
        ((d:ℤ)*((t:ℤ)-s)+q)+(u:ℤ)*(12*(d:ℤ)) := by linear_combination -E1-(d:ℤ)*E2
    rw [H,Int.add_mul_ediv_right _ _ D0,Int.ediv_eq_zero_of_lt]
    · ring
    · exact add_nonneg (mul_nonneg d0.le (by omega)) hq0
    · have hT := mul_nonneg d0.le (show 0≤ 11-((t:ℤ)-s) by omega)
      linarith
  have T (h : ¬s≤ t) : (k-(d:ℤ)*s)/(12*(d:ℤ))=(u:ℤ)-1 := by
    have H : ((k:ℤ)-(d:ℤ)*s) =
        ((d:ℤ)*((t:ℤ)-s+12)+q)+((u:ℤ)-1)*(12*(d:ℤ)) := by linear_combination -E1-(d:ℤ)*E2
    rw [H,Int.add_mul_ediv_right _ _ D0,Int.ediv_eq_zero_of_lt]
    · ring
    · exact add_nonneg (mul_nonneg d0.le (by omega)) hq0
    · have hT := mul_nonneg d0.le (show 0≤ 11-((t:ℤ)-s+12) by omega)
      linarith
  unfold component foldCount
  change (u:ℤ)+(if s≤ t then 1 else 0)=_
  split_ifs with h
  · rw [S h]
  · rw [T h]
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowChunk_components (x : FloorRow) (r k : ℕ) :
    x.chunk r k =
      x.a*component x.d ((1*r)%12) k+x.b*component x.d ((5*r)%12) k+
      x.c*component x.d ((7*r)%12) k+x.e*component x.d ((11*r)%12) k := by
  unfold FloorRow.chunk FloorRow.main component
  dsimp only
  split_ifs <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem component_mono {d s k j : ℕ} (hd : 0< d) (hs : 0< s ∧ s< 12) (h : k≤ j) :
    component d s k≤ component d s j := by
  rw [component_count hd hs,component_count hd hs]
  unfold foldCount
  apply Int.add_le_add_right
  exact Int.ediv_le_ediv (show (0:ℤ)< 12*(d:ℤ) from mul_pos (by decide) (by exact_mod_cast hd)) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem bound_component_sound {d s lo hi k : ℕ} {w : ℤ} (hd : 0< d) (hs : 0< s ∧ s< 12)
    (hl : lo≤ k) (hu : k≤ hi) :
    w*component d s k≤ boundComponent d s w lo hi := by
  unfold boundComponent
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left (component_mono hd hs hu) hw
  · exact mul_le_mul_of_nonpos_left (component_mono hd hs hl) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowChunk_le_tile {x : FloorRow} {r k lo hi : ℕ} (hd : 0< x.d) (hr : r∈units12)
    (hl : lo≤ k) (hu : k≤ hi) : x.chunk r k≤ x.tile r lo hi := by
  rw [rowChunk_components]
  unfold FloorRow.tile
  have A (b : ℕ) (hb : b∈units12) (w : ℤ) :
      w*component x.d ((b*r)%12) k ≤ boundComponent x.d ((b*r)%12) w lo hi :=
    bound_component_sound hd (unit_pos_lt12 (residue_product_units hb hr)) hl hu
  exact add_le_add (add_le_add (add_le_add (A 1 (by decide) _) (A 5 (by decide) _))
    (A 7 (by decide) _)) (A 11 (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem foldl_mono_int {α : Type} (f g : α→ℤ) (xs : List α) (a b : ℤ)
    (hab : a≤ b) (h : ∀ x∈xs,f x≤ g x) :
    xs.foldl (fun s x => s+f x) a≤ xs.foldl (fun s x => s+g x) b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (add_le_add hab (h x (by simp))) (fun y hy => h y (by simp [hy]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWeight_le_tile {r k lo hi : ℕ} (hr : r∈units12) (hl : lo≤ k) (hu : k≤ hi) :
    checkWeight r k≤ tileBound r lo hi := by
  apply foldl_mono_int _ _ _ _ _ le_rfl
  intro x hx
  have hp := List.all_eq_true.mp rowsPositiveDivisors x hx
  exact rowChunk_le_tile (of_decide_eq_true hp).1 hr hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkTiles_sound {r : ℕ} {cap : ℤ} {lo hi : ℕ} {xs : List ℕ} (hr : r∈units12)
    (h : checkTiles r cap lo xs hi = true) {k : ℕ} (hl : lo≤ k) (hu : k< hi) :
    checkWeight r k≤ cap := by
  induction xs generalizing lo with
  | nil =>
    simp [checkTiles] at h
    omega
  | cons t xs ih =>
    simp only [checkTiles,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases H : k≤ t
    · exact (checkWeight_le_tile hr hl H).trans h.1.2
    · exact ih h.2 (by omega)

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def logDiscrepancy (b x : ℕ) : ℝ :=
  (if x%12=b then (1:ℝ) else 0)-1/12

set_option maxHeartbeats 0 in
theorem logDiscrepancy_prefix_abs {n b : ℕ} (hb : b∈units12) :
    |∑ i∈Finset.range n, logDiscrepancy b i|≤1 := by
  obtain ⟨hb0,hb12⟩ := unit_pos_lt12 hb
  have E : (∑ i∈Finset.range n, (if i%12=b then (1:ℝ) else 0)) =
      ((A287299Periodic.within 12 n {b}).card:ℝ) := by
    rw [←Finset.sum_filter]
    simp [A287299Periodic.within]
  unfold logDiscrepancy
  rw [Finset.sum_sub_distrib,E,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [A287299Periodic.count_range (by decide : 0< 12) (by simpa using hb12)]
  have hn := Nat.mod_add_div n 12
  have hN : (n:ℝ)=(n%12:ℕ)+12*((n/12:ℕ):ℝ) := by exact_mod_cast hn.symm
  have hr : ((n%12:ℕ):ℝ)< 12 := by exact_mod_cast (Nat.mod_lt n (by decide : 0< 12))
  have hr0 : (0:ℝ)≤ ((n%12:ℕ):ℝ) := by positivity
  unfold A287299Periodic.tail
  by_cases hs : b< n%12
  · simp [Finset.filter_singleton,hs]
    apply abs_le.mpr
    constructor <;> linarith
  · simp [Finset.filter_singleton,hs]
    apply abs_le.mpr
    constructor <;> linarith

set_option maxHeartbeats 0 in
noncomputable def allLog (N : ℕ) : ℝ := ∑ m∈Finset.Ico 1 (N+1), Real.log m

set_option maxHeartbeats 0 in
theorem ap_log_discrepancy {N b : ℕ} (hN : 1≤ N) (hb : b∈units12) :
    |laneLog N b-allLog N/12|≤2*Real.log N := by
  let f : ℕ→ℝ := fun m => Real.log m
  let g : ℕ→ℝ := logDiscrepancy b
  let G : ℕ→ℝ := fun t => ∑ i∈Finset.range t, g i
  have hG (t : ℕ) : |G t|≤1 := logDiscrepancy_prefix_abs hb
  have Z : laneLog N b-allLog N/12 = ∑ m∈Finset.Ico 1 (N+1), f m*g m := by
    have H : lane12 N b=(Finset.Ico 1 (N+1)).filter (·%12=b) := by
      ext m
      simp only [lane12,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      have h := unit_pos_lt12 hb
      omega
    unfold laneLog allLog
    rw [H,Finset.sum_filter, Finset.sum_div,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [f,g,logDiscrepancy]
    split_ifs <;> ring
  have E := Finset.sum_Ico_by_parts f g (m:=1) (n:=N+1) (by omega)
  simp only [Nat.add_sub_cancel,smul_eq_mul] at E
  change (∑ m∈Finset.Ico 1 (N+1), f m*g m)
    = f N*G (N+1) - f 1*G 1 - ∑ m∈Finset.Ico 1 N,(f (m+1)-f m)*G (m+1) at E
  have hf1 : f 1=0 := by simp [f]
  rw [hf1,zero_mul,sub_zero] at E
  have hpos : 0≤ f N := Real.log_nonneg (by exact_mod_cast hN)
  have hinc (m : ℕ) (hm : m∈Finset.Ico 1 N) : 0≤ f (m+1)-f m := by
    have h1 := (Finset.mem_Ico.mp hm).1
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (show 0< m by omega)) (by simp))
  have Au : |f N*G (N+1)|≤f N := by
    rw [abs_mul,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hG _)
  have Bu : |∑ m∈Finset.Ico 1 N, (f (m+1)-f m)*G (m+1)|≤f N := by
    calc
      _ ≤ ∑ m∈Finset.Ico 1 N, |(f (m+1)-f m)*G (m+1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m∈Finset.Ico 1 N, (f (m+1)-f m) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [abs_mul,abs_of_nonneg (hinc m hm)]
        exact mul_le_of_le_one_right (hinc m hm) (hG _)
      _ = _ := by rw [Finset.sum_Ico_sub f hN,hf1,sub_zero]
  rw [Z,E]
  exact (abs_sub _ _).trans (by change _≤ 2*f N; linarith)

set_option maxHeartbeats 0 in
theorem allLog_approx {N : ℕ} (hN : 1≤ N) :
    |allLog N-((N:ℝ)*Real.log N-N)|≤1+Real.log N := by
  have Hmon : MonotoneOn Real.log (Set.Icc (1:ℝ) (N:ℝ)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (by have := hx.1; linarith) hxy
  have HI := MonotoneOn.integral_le_sum_Ico (f:=Real.log) (a:=1) (b:=N) hN
    (by simpa only [Nat.cast_one] using Hmon)
  have HS := MonotoneOn.sum_le_integral_Ico (f:=Real.log) (a:=1) (b:=N) hN
    (by simpa only [Nat.cast_one] using Hmon)
  have J1 : (∑ i∈Finset.Ico 1 N, Real.log ((i+1:ℕ):ℝ))=allLog N := by
    unfold allLog
    calc
      _ = ∑ i∈Finset.Ico (1+1) (N+1), Real.log (i:ℝ) :=
        Finset.sum_Ico_add' (fun i : ℕ => Real.log (i:ℝ)) 1 N 1
      _ = _ := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1< N+1),Nat.cast_one,Real.log_one,zero_add]
  have J2 : (∑ i∈Finset.Ico 1 N, Real.log (i:ℝ))+Real.log N=allLog N := by
    unfold allLog
    exact (Finset.sum_Ico_succ_top hN (fun i : ℕ => Real.log (i:ℝ))).symm
  have I : (∫ x in (1:ℝ)..(N:ℝ), Real.log x)=(N:ℝ)*Real.log N-N+1 := by
    rw [integral_log]
    simp
  simp only [Nat.cast_one] at HI HS
  rw [J1,I] at HI
  rw [I] at HS
  have lpos : 0≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 0 in
theorem laneLog_approx_nat {N b : ℕ} (hN : 1≤ N) (hb : b∈units12) :
    |laneLog N b-((N:ℝ)*Real.log N-N)/12|≤((25:ℝ)/12)*Real.log N+1/12 := by
  have A := ap_log_discrepancy hN hb
  have B := allLog_approx hN
  have E : laneLog N b-((N:ℝ)*Real.log N-N)/12 =
      (laneLog N b-allLog N/12)+(allLog N-((N:ℝ)*Real.log N-N))/12 := by ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤ 12)]
  linarith

set_option maxHeartbeats 0 in
theorem laneLog_approx_frac {X d b : ℕ} (hd0 : 0< d) (hdX : d≤ X) (hb : b∈units12) :
    |laneLog (X/d) b-(((X:ℝ)/d)*Real.log ((X:ℝ)/d)-(X:ℝ)/d)/12|≤3*Real.log ((X:ℝ)+1)+1 := by
  let y : ℝ := (X:ℝ)/d
  let N := X/d
  have hn : 1≤ N := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdX)
  have hnR : (1:ℝ)≤ N := by exact_mod_cast hn
  have hf : ⌊y⌋₊=N := by
    dsimp [y,N]
    rw [Nat.floor_div_natCast,Nat.floor_natCast]
  have hy : 0≤ y := by positivity
  have hyL : (N:ℝ)≤ y := by rw [←hf]; exact Nat.floor_le hy
  have hyU : y< (N:ℝ)+1 := by rw [←hf]; exact Nat.lt_floor_add_one y
  have hyX : y≤ (X:ℝ)+1 := by
    have d1 : (1:ℝ)≤ d := by exact_mod_cast hd0
    have J := div_le_self (show (0:ℝ)≤ X by positivity) d1
    dsimp [y]; linarith
  have hInt : (∫ t in (N:ℝ)..y, Real.log t) =
      (y*Real.log y-y)-((N:ℝ)*Real.log N-N) := by
    rw [integral_log]; ring
  have hInt0 := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hyL
    (f:=Real.log) (fun u hu => Real.log_nonneg (hnR.trans hu.1))
  have hIntU := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hyL
    (f:=Real.log) (g:=fun _ => Real.log y) intervalIntegral.intervalIntegrable_log' intervalIntegrable_const
    (fun u hu => Real.log_le_log (by linarith [hu.1]) hu.2)
  rw [hInt] at hInt0 hIntU
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hIntU
  have hLogy : 0≤ Real.log y := Real.log_nonneg (hnR.trans hyL)
  have hIntUp : (y*Real.log y - y) - ((N:ℝ)*Real.log N-N)≤ Real.log y := by
    exact hIntU.trans (by
      have H := mul_le_mul_of_nonneg_right (show y-(N:ℝ)≤ 1 by linarith) hLogy
      linarith)
  have A := laneLog_approx_nat hn hb
  have B : |((N:ℝ)*Real.log N-N)/12-(y*Real.log y-y)/12|≤Real.log y/12 := by
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have C : laneLog N b-(y*Real.log y-y)/12 =
      (laneLog N b-((N:ℝ)*Real.log N-N)/12)+
        (((N:ℝ)*Real.log N-N)/12-(y*Real.log y-y)/12) := by ring
  change |laneLog N b-(y*Real.log y-y)/12|≤_
  rw [C]
  have hlogNy := Real.log_le_log (by linarith : 0< (N:ℝ)) hyL
  have hlogYX := Real.log_le_log (by linarith : 0< y) hyX
  exact (abs_add_le _ _).trans (by linarith)

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open A287299TaggedTwelve
open scoped BigOperators

set_option maxHeartbeats 0 in
def rowSet : Finset FloorRow := certificateRows.toFinset

set_option maxHeartbeats 0 in
theorem row_mem {d : FloorRow} (h : d∈rowSet) : 0< d.d ∧ d.d∣5040 :=
  of_decide_eq_true (List.all_eq_true.mp rowsPositiveDivisors d (List.mem_toFinset.mp h))

set_option maxHeartbeats 0 in
theorem certRowsNodup : certificateRows.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem sum_finset_list {α M : Type} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (h : l.Nodup) (f : α→M) :
    ∑ a∈l.toFinset, f a = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih ht]
    simp

set_option maxHeartbeats 0 in
theorem sum_rows (f : FloorRow→ℤ) :
    ∑ a∈rowSet, f a = (certificateRows.map f).sum := sum_finset_list _ certRowsNodup f

set_option maxHeartbeats 0 in
theorem sum_units (f : ℕ→ℤ) : ∑ b∈units12, f b = f 1+f 5+f 7+f 11 := by
  simp [units12,Finset.sum_insert]
  ring

set_option maxHeartbeats 0 in
theorem row_sum (u : FloorRow) : ∑ b∈units12, u.atUnit b=u.main := by
  rw [sum_units]
  simp [FloorRow.atUnit,FloorRow.main]

set_option maxHeartbeats 0 in
theorem rowAbs_sum (u : FloorRow) : ∑ b∈units12, |u.atUnit b|=|u.a|+|u.b|+|u.c|+|u.e| := by
  rw [sum_units]
  simp [FloorRow.atUnit]

set_option maxHeartbeats 0 in
theorem folded_cert_norm :
    ∑ d∈rowSet, ∑ b∈units12, d.atUnit b*((5040/d.d:ℕ):ℤ)=0 := by
  simp_rw [←Finset.sum_mul,row_sum]
  rw [sum_rows]
  exact rowsNormalize

set_option maxHeartbeats 0 in
theorem rowSet_abs_sum :
    ∑ d∈rowSet, ∑ b∈units12, |d.atUnit b|≤43*den := by
  simp_rw [rowAbs_sum]
  rw [sum_rows]
  exact rowsAbs

set_option maxHeartbeats 0 in
def kernelInt (r : ℕ) (k : ℤ) : ℤ :=
  ∑ d∈rowSet, ∑ b∈units12, d.atUnit b*foldCount d.d ((b*r)%12) k

set_option maxHeartbeats 0 in
theorem row_chunk_correct {d : FloorRow} (hd : 0< d.d) {r : ℕ} (hr : r∈units12) (k : ℕ) :
    d.chunk r k=∑ b∈units12, d.atUnit b*foldCount d.d ((b*r)%12) k := by
  rw [rowChunk_components]
  have H (b : ℕ) (hb : b∈units12) :=
    component_count (k:=k) hd (unit_pos_lt12 (residue_product_units hb hr))
  rw [H 1 (by decide),H 5 (by decide),H 7 (by decide),H 11 (by decide),sum_units]
  simp [FloorRow.atUnit]

set_option maxHeartbeats 0 in
theorem foldl_add_sum {α : Type} (f : α→ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun s x => s+f x) a = a+(xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,add_assoc]

set_option maxHeartbeats 0 in
theorem kernelInt_cast_nat {r : ℕ} (hr : r∈units12) (k : ℕ) :
    kernelInt r k=checkWeight r k := by
  unfold checkWeight kernelInt
  rw [foldl_add_sum,zero_add,←sum_rows]
  exact Finset.sum_congr rfl fun d hd => (row_chunk_correct (row_mem hd).1 hr k).symm

set_option maxHeartbeats 0 in
theorem kernelInt_period (r : ℕ) (k t : ℤ) :
    kernelInt r (k+60480*t)=kernelInt r k := by
  unfold kernelInt
  have E : (∑ d∈rowSet, ∑ b∈units12, d.atUnit b*foldCount d.d ((b*r)%12) (k+60480*t)) =
      (∑ d∈rowSet, ∑ b∈units12, d.atUnit b*foldCount d.d ((b*r)%12) k)+
      (∑ d∈rowSet, ∑ b∈units12, d.atUnit b*((5040/d.d:ℕ):ℤ))*t := by
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have H : foldCount d.d ((b*r)%12) (k+60480*t) =
        foldCount d.d ((b*r)%12) k+((5040/d.d:ℕ):ℤ)*t :=
      fold_add_period_mul (s:=(b*r)%12) (L:=5040) (row_mem hd).1 (row_mem hd).2 k t
    rw [H]
    ring
  rw [E,folded_cert_norm,zero_mul,add_zero]

set_option maxHeartbeats 0 in
theorem kernelInt_period_residue (r : ℕ) (k : ℕ) :
    kernelInt r k=kernelInt r (k%60480:ℕ) := by
  have H : (k:ℤ)=((k%60480:ℕ):ℤ)+60480*((k/60480:ℕ):ℤ) := by
    exact_mod_cast (Nat.mod_add_div k 60480).symm
  nth_rw 1 [H]
  exact kernelInt_period r _ _

set_option maxHeartbeats 0 in
theorem residue_product_assoc (a b r : ℕ) :
    ((a*b)%12*r)%12=(b*((a*r)%12))%12 := by
  calc
    _ = (a*b*r)%12 := by
      conv_rhs => rw [Nat.mul_mod]
      rw [Nat.mul_mod,Nat.mod_mod]
    _ = (b*(a*r))%12 := by ring_nf
    _ = _ := by
      conv_lhs => rw [Nat.mul_mod]
      conv_rhs => rw [Nat.mul_mod]
      rw [Nat.mod_mod]

set_option maxHeartbeats 0 in
theorem residue_product_one {a r : ℕ} (ha : a∈units12) (hr : r∈units12) :
    (a*r)%12=1 ↔ r=a := by
  rcases unit_cases ha with rfl|rfl|rfl|rfl <;>
    rcases unit_cases hr with rfl|rfl|rfl|rfl <;> decide

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open A287299TaggedTwelve
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def weightedLog (X a : ℕ) : ℝ :=
  ∑ row∈rowSet, ∑ b∈units12, (row.atUnit b:ℝ)*laneLog (X/row.d) ((b*a)%12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def logLead : ℝ :=
  ∑ row∈rowSet, -(row.main:ℝ)*Real.log row.d/(12*(row.d:ℝ))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rowLogFloor (r : FloorRow) : ℚ :=
  (-(r.main:ℚ))*(if 0≤ -r.main then logLower r.d else logUpper r.d)/(12*(r.d:ℚ))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowLogFloor_sum :
    ((227459:ℚ)/1000000)*(den:ℚ)≤ (certificateRows.map rowLogFloor).sum := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem logLead_lower : ((227459:ℝ)/1000000)*(den:ℝ)≤ logLead := by
  have H := Rat.cast_le (K:=ℝ).mpr rowLogFloor_sum
  have H0 : ((227459:ℝ)/1000000)*(den:ℝ)≤ ((∑ d∈rowSet,rowLogFloor d:ℚ):ℝ) := by
    rw [show (∑ d∈rowSet,rowLogFloor d)= (certificateRows.map rowLogFloor).sum from
      sum_finset_list _ certRowsNodup _]
    push_cast at H ⊢
    exact H
  refine H0.trans ?_
  push_cast
  unfold logLead
  apply Finset.sum_le_sum
  intro r hr
  have ra := (row_mem hr).1
  obtain ⟨hl,hu⟩ := log_enclosure ra
  unfold rowLogFloor
  split_ifs with h
  · have hh : (0:ℝ)≤ -(r.main:ℝ) := by exact_mod_cast h
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hh) (by positivity)
  · have hh : -(r.main:ℝ)≤ 0 := by exact_mod_cast (show -r.main≤ 0 by omega)
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hu hh) (by positivity)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weighted_norm_real :
    ∑ d∈rowSet, ∑ b∈units12, (d.atUnit b:ℝ)/(d.d:ℝ)=0 := by
  have H : (∑ d∈rowSet, ∑ b∈units12, (d.atUnit b:ℝ)*((5040/d.d:ℕ):ℝ))=0 := by
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_zero] using
      (congrArg (fun x : ℤ => (x:ℝ)) folded_cert_norm)
  have E : (∑ d∈rowSet, ∑ b∈units12, (d.atUnit b:ℝ)*((5040/d.d:ℕ):ℝ))=
      5040*(∑ d∈rowSet, ∑ b∈units12,(d.atUnit b:ℝ)/(d.d:ℝ)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro b hb
    have d0 := (row_mem hd).1
    have hd0 : (0:ℝ)< (d.d:ℝ) := by exact_mod_cast d0
    have J : ((5040/d.d:ℕ):ℝ)=5040/(d.d:ℝ) := by
      apply (eq_div_iff hd0.ne').mpr
      exact_mod_cast Nat.div_mul_cancel (row_mem hd).2
    rw [J]
    ring
  rw [E] at H
  norm_num at H
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weighted_abs_real :
    ∑ d∈rowSet, ∑ b∈units12, |(d.atUnit b:ℝ)|≤43*(den:ℝ) := by
  have H : ((∑ d∈rowSet, ∑ b∈units12, |d.atUnit b| : ℤ):ℝ)≤ ((43*den:ℤ):ℝ) :=
    Int.cast_le.mpr rowSet_abs_sum
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_abs,Int.cast_ofNat] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weightedLog_lower_of_approx {X a : ℕ} (hX : 240≤ X) (ha : a∈units12) :
    (X:ℝ)*logLead-43*(den:ℝ)*(3*Real.log ((X:ℝ)+1)+1)≤ weightedLog X a := by
  have X0 : (0:ℝ)< X := by exact_mod_cast (show 0< X by omega)
  let E := 3*Real.log ((X:ℝ)+1)+1
  have E0 : 0≤ E := by
    have H := Real.log_nonneg (show (1:ℝ)≤ (X:ℝ)+1 by linarith)
    dsimp [E]
    linarith
  let main (d : FloorRow) : ℝ := ((X:ℝ)/d.d*Real.log ((X:ℝ)/d.d)-(X:ℝ)/d.d)/12
  have hdle (d : FloorRow) (hd : d∈rowSet) : d.d≤ 240 := by
    have H : certificateRows.all (fun r => decide (r.d≤ 240)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp H d (List.mem_toFinset.mp hd))
  have A (d : FloorRow) (hd : d∈rowSet) (b : ℕ) (hb : b∈units12) :
      (d.atUnit b:ℝ)*main d-|(d.atUnit b:ℝ)| * E≤ (d.atUnit b:ℝ)*laneLog (X/d.d) ((b*a)%12) := by
    have H := laneLog_approx_frac (row_mem hd).1 ((hdle d hd).trans hX) (residue_product_units hb ha)
    change |laneLog (X/d.d) ((b*a)%12)-main d|≤E at H
    have J := mul_le_mul_of_nonneg_left H (abs_nonneg (d.atUnit b:ℝ))
    rw [←abs_mul] at J
    have H' := (abs_le.mp J).1
    rw [mul_sub] at H'
    linarith
  have M : (∑ d∈rowSet, ∑ b∈units12,(d.atUnit b:ℝ)*main d)=(X:ℝ)*logLead := by
    have H : (∑ d∈rowSet, ∑ b∈units12,(d.atUnit b:ℝ)*main d)=
        ((X:ℝ)*Real.log X-X)/12*(∑ d∈rowSet, ∑ b∈units12,(d.atUnit b:ℝ)/(d.d:ℝ))+
        (X:ℝ)*(∑ d∈rowSet, ∑ b∈units12,-(d.atUnit b:ℝ)*Real.log d.d/(12*(d.d:ℝ))) := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro b hb
      have d0 : (0:ℝ)< d.d := by exact_mod_cast (row_mem hd).1
      unfold main
      rw [Real.log_div X0.ne' d0.ne']
      ring
    rw [H,weighted_norm_real,mul_zero,zero_add]
    unfold logLead
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    calc
      _ = (∑ b∈units12,(d.atUnit b:ℝ))*(-Real.log d.d/(12*(d.d:ℝ))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = _ := by
        have J := congrArg (fun x : ℤ => (x:ℝ)) (row_sum d)
        push_cast at J
        rw [J]
        ring
  have HH := Finset.sum_le_sum (s:=rowSet) (fun d hd =>
    Finset.sum_le_sum (s:=units12) (A d hd))
  change _≤ weightedLog X a at HH
  simp_rw [Finset.sum_sub_distrib] at HH
  rw [M] at HH
  simp_rw [←Finset.sum_mul] at HH
  have K := mul_le_mul_of_nonneg_right weighted_abs_real E0
  linarith

end A287299ChebyReflection
end

section
namespace A287299SieveAP
open scoped BigOperators

set_option maxHeartbeats 0 in
def raw (X m a : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun n => n % m = a

set_option maxHeartbeats 0 in
theorem mem_raw {X m a n : ℕ} : n ∈ raw X m a ↔ n< X ∧ n%m=a := by
  simp [raw]

set_option maxHeartbeats 0 in
theorem card_raw {X m a : ℕ} (hm : 0< m) (ha : a< m) :
    (raw X m a).card = X/m + if a< X%m then 1 else 0 := by
  rw [←Finset.card_range (n:=X/m + if a< X%m then 1 else 0)]
  refine Finset.card_bij (fun n _ => n/m) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_raw.mp hn
    have hu := Nat.div_le_div_right (c:=m) hl.le
    apply Finset.mem_range.mpr
    split
    · omega
    · have hne : n/m≠X/m := by
        intro he
        have h1 := Nat.mod_add_div n m
        have h2 := Nat.mod_add_div X m
        rw [hr,he] at h1
        omega
      omega
  · intro n hN t hT ht
    have hn := Nat.mod_add_div n m
    have hh := Nat.mod_add_div t m
    rw [(mem_raw.mp hN).2, ht] at hn
    rw [(mem_raw.mp hT).2] at hh
    omega
  · intro j hj
    have hJ := Finset.mem_range.mp hj
    refine ⟨m*j+a, mem_raw.mpr ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩, ?_⟩
    · have hX := Nat.mod_add_div X m
      by_cases h : j< X/m
      · have hh := Nat.mul_le_mul_left m (show j+1≤ X/m by omega)
        rw [Nat.mul_add, Nat.mul_one] at hh
        omega
      · split at hJ
        · next hA =>
          have he : j=X/m := by omega
          rw [he]
          omega
        · omega
    · simp [Nat.mul_add_div hm, Nat.div_eq_of_lt ha]

set_option maxHeartbeats 0 in
theorem fiber_eq_raw {X m a d : ℕ} (hm : 0< m) (hd : 0< d) (ha : a< m)
    (hmd : m.Coprime d) :
    ∃ r : ℕ, r< m*d ∧ ((raw X m a).filter fun n => d∣n) = raw X (m*d) r := by
  let r := Nat.chineseRemainder hmd a 0
  have hr := Nat.chineseRemainder_lt_mul hmd a 0 hm.ne' hd.ne'
  refine ⟨r, hr, ?_⟩
  ext n
  simp only [Finset.mem_filter,mem_raw,Nat.dvd_iff_mod_eq_zero,and_assoc]
  have h1 : n%m=a ↔ n ≡ a [MOD m] := by
    change n%m=a ↔ n%m=a%m
    rw [Nat.mod_eq_of_lt ha]
  have h2 : n%d=0 ↔ n ≡ 0 [MOD d] := by
    change n%d=0 ↔ n%d=0%d
    simp
  have h3 : n%(m*d)=r ↔ n ≡ r [MOD m*d] := by
    change n%(m*d)=r ↔ n%(m*d)=r%(m*d)
    rw [Nat.mod_eq_of_lt hr]
  rw [h1,h2,h3]
  refine and_congr_right (fun _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hmd h.1 h.2, ?_⟩)
  intro h
  have h0 := (Nat.modEq_and_modEq_iff_modEq_mul hmd).mpr h
  exact ⟨h0.1.trans r.prop.1, h0.2.trans r.prop.2⟩

set_option maxHeartbeats 0 in
theorem raw_error {X m a : ℕ} (hm : 0< m) (ha : a< m) :
    |((raw X m a).card:ℝ) - (X:ℝ)/m| ≤ 1 := by
  have hmR : 0< (m:ℝ) := by exact_mod_cast hm
  have hmod := Nat.mod_lt X hm
  have hmodR : ((X%m:ℕ):ℝ)< (m:ℝ) := by exact_mod_cast hmod
  have hX := Nat.mod_add_div X m
  have hXR : ((X%m:ℕ):ℝ)+(m:ℝ)*((X/m:ℕ):ℝ)=(X:ℝ) := by exact_mod_cast hX
  have hh : (X:ℝ)/m = ((X/m:ℕ):ℝ) + ((X%m:ℕ):ℝ)/m := by
    apply (div_eq_iff hmR.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hmR.ne']
    linarith
  have hLo : 0 ≤ ((X%m:ℕ):ℝ)/m := by positivity
  have hHi : ((X%m:ℕ):ℝ)/m ≤ 1 := by
    apply (div_le_iff₀ hmR).mpr
    simpa using hmodR.le
  rw [card_raw hm ha,hh]
  split <;> (push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)

set_option maxHeartbeats 0 in
theorem progression_sieve_error {X m a d : ℕ} (hm : 0< m) (hd : 0< d) (ha : a< m)
    (hmd : m.Coprime d) :
    |(((raw X m a).filter fun n => d∣n).card:ℝ) - (X:ℝ)/(m*d)| ≤ 1 := by
  obtain ⟨r, hr, he⟩ := fiber_eq_raw (X:=X) hm hd ha hmd
  rw [he,←Nat.cast_mul]
  exact raw_error (Nat.mul_pos hm hd) hr

end A287299SieveAP
end

section
namespace A287299CubicScreens

theorem cube_injective_of_mod3 {q : ℕ} [Fact q.Prime] (h : q%3=2) :
    Function.Injective (fun a : ZMod q => a^3) := by
  let m := (2*q-1)/3
  have hm : 3*m=2*(q-1)+1 := by dsimp [m]; omega
  have hh (a : ZMod q) : (a^3)^m=a := by
    by_cases ha : a=0
    · have hpos : m≠0 := by omega
      simp [ha,hpos]
    · have hf := ZMod.pow_card_sub_one_eq_one ha
      rw [←pow_mul,hm,show 2*(q-1)=(q-1)*2 by omega,pow_succ,pow_mul,hf,one_pow,one_mul]
  intro a b hab
  exact (hh a).symm.trans ((congrArg (fun c : ZMod q => c^m) hab).trans (hh b))

theorem lift_unique {q a b : ℤ} (hq : Prime q) (h3 : ¬q∣3) (ha : ¬q∣a)
    (h₁ : q∣b-a) (h₂ : q^2∣b^3-a^3) : q^2∣b-a := by
  obtain ⟨d,hd⟩ := h₁
  obtain ⟨e,he⟩ := h₂
  have hb : b = a+q*d := by omega
  have heq : q*(3*a^2*d+q*(3*a*d^2+q*d^3))=q*(q*e) := by
    calc
      _ = b^3-a^3 := by rw [hb]; ring
      _ = _ := by rw [he]; ring
  have hu := mul_left_cancel₀ hq.ne_zero heq
  have hsv : q∣3*a^2*d := by
    refine ⟨e-(3*a*d^2+q*d^3),?_⟩
    rw [mul_sub]
    omega
  have hs : ¬q∣3*a^2 := by
    intro h
    rcases (hq.dvd_mul.mp h) with h|h
    · exact h3 h
    · exact ha (hq.dvd_of_dvd_pow h)
  obtain ⟨k,hk⟩ := (hq.dvd_mul.mp hsv).resolve_left hs
  refine ⟨k,?_⟩
  rw [hd,hk]
  ring

theorem root_count {q : ℕ} [Fact q.Prime] (b : ZMod q) :
    (Polynomial.nthRootsFinset 3 b).card ≤ if q%3=2 then 1 else 3 := by
  classical
  by_cases h : q%3=2
  · rw [if_pos h, Finset.card_le_one]
    intro x hx y hy
    apply cube_injective_of_mod3 h
    have hx' := (Polynomial.mem_nthRootsFinset (by decide : 0< 3) b).mp hx
    have hy' := (Polynomial.mem_nthRootsFinset (by decide : 0< 3) b).mp hy
    exact hx'.trans hy'.symm
  · rw [if_neg h, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 b)

theorem lift_unique_nat {q a b n : ℕ} (hq : q.Prime) (h3 : ¬q∣3) (ha : ¬q∣a)
    (h₁ : a ≡ b [MOD q]) (h₂ : a^3 ≡ n [MOD q^2]) (h₃ : b^3 ≡ n [MOD q^2]) :
    a ≡ b [MOD q^2] := by
  have Hq : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have H1 := (Nat.modEq_iff_dvd.mp h₁)
  have H2 := (Nat.modEq_iff_dvd.mp (h₂.trans h₃.symm))
  have HH := lift_unique Hq (by exact_mod_cast h3) (by exact_mod_cast ha) H1 (by exact_mod_cast H2)
  exact Nat.modEq_iff_dvd.mpr (by exact_mod_cast HH)

end A287299CubicScreens
end

section
namespace A287299AnalyticBudget

theorem log_lower {n : ℕ} (h : 1000000000000000000≤ n) : 59≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide)
    (Nat.le_trans (show 2^59≤ 1000000000000000000 by decide) h)

end A287299AnalyticBudget
end

section
namespace A287299AnalyticPartition

set_option maxHeartbeats 0 in
noncomputable def bases (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p => p.Prime ∧ p%4=3 ∧ p^3+2< n

set_option maxHeartbeats 0 in
noncomputable def clean (n : ℕ) : Finset ℕ := by
  classical
  exact (bases n).filter fun p =>
    ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬ q^2∣(n-p^3)/2

set_option maxHeartbeats 0 in
noncomputable def killed (n : ℕ) (tag : ℕ→Prop) : Finset ℕ := by
  classical
  exact (bases n).filter fun p =>
    ∃ q ∈ Finset.range n, q.Prime ∧ q≠2 ∧ (q≤ 1009 ∨ q^6≤ n) ∧ q^2∣(n-p^3)/2 ∧ tag q

set_option maxHeartbeats 0 in
def far (n x q : ℕ) : Prop := ¬q∣n ∧ 43< q ∧ x< q^3

set_option maxHeartbeats 0 in
theorem q2_never {n p : ℕ} (hm : n%4=1) (hp : p∈bases n) :
    ¬(2:ℕ)^2∣(n-p^3)/2 := by
  intro hd
  have hh := (Finset.mem_filter.mp hp).2
  have hp4 : p^3%4=3 := Nat.ModEq.pow 3 (show p ≡ 3 [MOD 4] from hh.2.1)
  have he : n-p^3 = 2*((n-p^3)/2) := by omega
  have hD : 2^2 ∣ n-p^3 := by rw [he]; exact dvd_mul_of_dvd_right hd 2
  have hc := (Nat.modEq_iff_dvd' (show p^3≤ n by omega)).2 hD
  change p^3%4=n%4 at hc
  omega

end A287299AnalyticPartition
end

section
namespace A287299AnalyticDivScreen
open A287299AnalyticPartition

set_option maxHeartbeats 0 in
theorem divisor_loss {n : ℕ} (hn : 0< n) (hm : n%4=1) :
    (killed n (·∣n)).card ≤ n.primeFactors.card := by
  classical
  apply Finset.card_le_card
  intro p hp
  simp only [killed,Finset.mem_filter] at hp
  obtain ⟨hb,q,hq,hprime,hq2,hsmall,hdiv,hqn⟩ := hp
  have hb' := (Finset.mem_filter.mp hb).2
  have hD : q ∣ (n-p^3)/2 := (dvd_pow_self q (by decide : 2≠0)).trans hdiv
  have hsub : q ∣ n-p^3 := by
    have hp4 : p^3%4=3 := Nat.ModEq.pow 3 (show p ≡ 3 [MOD 4] from hb'.2.1)
    by_cases hpar : (n-p^3)%2=0
    · have h : n-p^3=2*((n-p^3)/2) := by omega
      rw [h]; exact dvd_mul_of_dvd_right hD _
    · omega
  have hpq := hprime.dvd_of_dvd_pow ((Nat.dvd_sub_iff_right (by omega : p^3≤ n) hqn).mp hsub)
  have he := (Nat.prime_dvd_prime_iff_eq hprime hb'.1).mp hpq
  exact Nat.mem_primeFactors.mpr ⟨hb'.1,he ▸ hqn,by omega⟩

set_option maxHeartbeats 0 in
theorem divisor_power {n : ℕ} (hn : 0< n) (hm : n%4=1) :
    2^(killed n (·∣n)).card ≤ n := by
  have h2 : (2:ℕ)^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  exact (Nat.pow_le_pow_right (by decide) (divisor_loss hn hm)).trans
    (h2.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))

set_option maxHeartbeats 0 in
theorem log_square {x : ℝ} (hx : 10^6≤ x) :
    Real.log x ^2 ≤ (196/10^6)*x := by
  have h0 : 0< x := by linarith
  let s := Real.sqrt (x/10^6)
  have harg : 0≤ x/10^6 := by positivity
  have hs : s^2=x/10^6 := Real.sq_sqrt harg
  have hs0 : 0≤ s := Real.sqrt_nonneg _
  have hs1 : 1≤ s := by
    by_contra! h
    have hy : s^2< 1 := by nlinarith
    linarith
  have hxrepr : x=10^6*s^2 := by linarith
  have hlog0 : Real.log x=Real.log (10^6)+2*Real.log s := by
    conv_lhs => rw [hxrepr]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
  have hmill : Real.log (10^6:ℝ)≤ 14 := by
    calc
      _ ≤ Real.log ((2:ℝ)^20) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 20*Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 14 := by linarith [Real.log_two_lt_d9]
  have hlogs := Real.log_le_sub_one_of_pos (show 0< s by linarith)
  have hz : Real.log x ≤ 14*s := by linarith
  have hlogpos : 0≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : Real.log x*Real.log x ≤ (14*s)*(14*s) :=
    mul_le_mul hz hz hlogpos (by positivity)
  nlinarith

set_option maxHeartbeats 0 in
theorem loss_coefficient {n x : ℕ} (hn : 0< n) (hm : n%4=1)
    (hx : 10^6≤ x) (hupper : n≤ (2*x)^3) :
    ((killed n (·∣n)).card:ℝ) ≤ ((19:ℝ)/10000)*((x:ℝ)/(2*Real.log x)) := by
  let a : ℝ := (killed n (·∣n)).card
  let L : ℝ := Real.log x
  have hxR : (10:ℝ)^6≤ (x:ℝ) := by exact_mod_cast hx
  have hL : 0< L := Real.log_pos (by linarith)
  have h2lo : (69:ℝ)/100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : (2:ℝ)^(killed n (·∣n)).card ≤ (n:ℝ) := by exact_mod_cast divisor_power hn hm
  have hlower : a*Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (show 0< (2:ℝ)^(killed n (·∣n)).card by positivity) hp
    rwa [Real.log_pow] at h
  have hup : Real.log n ≤ 3*(Real.log 2+L) := by
    have hR : (n:ℝ) ≤ (2*(x:ℝ))^3 := by exact_mod_cast hupper
    have h := Real.log_le_log (show 0< (n:ℝ) by exact_mod_cast hn) hR
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at h
    exact h
  have h19 : 19*Real.log 2≤ L := by
    have h := Real.log_le_log (show 0< (2:ℝ)^19 by positivity)
      (show (2:ℝ)^19≤ (x:ℝ) by norm_num at hxR ⊢; linarith)
    rwa [Real.log_pow] at h
  have ha : 0≤ a := by positivity
  have haf : ((69:ℝ)/100)*a ≤ a*Real.log 2 := by nlinarith
  have hratio : a≤ ((14:ℝ)/3)*L := by linarith
  have hsq : L^2≤ (196/10^6)*(x:ℝ) := log_square hxR
  change a ≤ ((19:ℝ)/10000)*((x:ℝ)/(2*L))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have hprod := mul_le_mul_of_nonneg_right hratio (show 0≤ 2*L by positivity)
  nlinarith
end A287299AnalyticDivScreen
end

section
namespace A287299AnalyticFarSums
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem reciprocal_step {a : ℝ} (ha : 0< a) :
    1/(a+6)^2 ≤ 1/(6*a)-1/(6*(a+6)) := by
  have hb : 0< a+6 := by linarith
  have he : 1/(6*a)-1/(6*(a+6))=1/(a*(a+6)) := by
    field_simp
    ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

set_option maxHeartbeats 0 in
theorem shifted_sum {a : ℝ} (ha : 0< a) (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/(a+6*((j:ℝ)+1))^2) ≤
      1/(6*a)-1/(6*(a+6*(k:ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := reciprocal_step (show 0< a+6*(k:ℝ) by positivity)
    rw [show a+6*(k:ℝ)+6=a+6*((k:ℝ)+1) by ring] at h
    linarith

set_option maxHeartbeats 0 in
theorem reciprocal_sum {a : ℝ} (ha : 0< a) (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/(a+6*(j:ℝ))^2) ≤ 1/a^2+1/(6*a) := by
  cases k with
  | zero => simp; positivity
  | succ k =>
    rw [Finset.sum_range_succ']
    push_cast
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have h := shifted_sum ha k
    have hz : 0≤ 1/(6*(a+6*(k:ℝ))) := by positivity
    linarith

end A287299AnalyticFarSums
end

section
namespace A287299AnalyticFarProgressions
open A287299AnalyticFarSums
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem progression_stats {s : Finset ℕ} {a z : ℕ} (ha : 0< a)
    (hs : ∀ q∈s, a≤ q ∧ q≤ z ∧ q%6=a%6) :
    (s.card:ℝ)≤ (z:ℝ)/6+1 ∧
    (∑ q∈s, (1:ℝ)/(q:ℝ)^2)≤ 1/(a:ℝ)^2+1/(6*(a:ℝ)) := by
  let f (q : ℕ) := (q-a)/6
  have shape (q : ℕ) (hq : q∈s) : q=a+6*f q := by
    have hh := hs q hq
    unfold f
    omega
  have hf : Set.InjOn f s := by
    intro q hq r hr he
    have hq' := shape q hq
    have hr' := shape r hr
    omega
  have hsub : s.image f ⊆ Finset.range (z/6+1) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    have hh := (hs q hq).2.1
    apply Finset.mem_range.mpr
    unfold f
    omega
  have hc : s.card ≤ z/6+1 := by
    calc
      _ = (s.image f).card := (Finset.card_image_of_injOn hf).symm
      _ ≤ (Finset.range (z/6+1)).card := Finset.card_le_card hsub
      _ = _ := Finset.card_range _
  constructor
  · have h : ((z/6:ℕ):ℝ)*6≤ (z:ℝ) := by exact_mod_cast Nat.div_mul_le_self z 6
    have hc' : (s.card:ℝ)≤ ((z/6:ℕ):ℝ)+1 := by exact_mod_cast hc
    linarith
  · calc
      _ = ∑ i∈s.image f, (1:ℝ)/((a:ℝ)+6*(i:ℝ))^2 := by
        rw [Finset.sum_image hf]
        apply Finset.sum_congr rfl
        intro q hq
        have hcast : (q:ℝ)=(a:ℝ)+6*(f q:ℝ) := by exact_mod_cast shape q hq
        rw [hcast]
      _ ≤ ∑ i∈Finset.range (z/6+1), (1:ℝ)/((a:ℝ)+6*(i:ℝ))^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := reciprocal_sum (by exact_mod_cast ha) _

set_option maxHeartbeats 0 in
theorem lower_progression_stats {s : Finset ℕ} {r z : ℕ} {y : ℝ} (hy : 0< y)
    (hs : ∀ q∈s, y≤ (q:ℝ) ∧ q≤ z ∧ q%6=r) :
    (s.card:ℝ)≤ (z:ℝ)/6+1 ∧ (∑ q∈s, (1:ℝ)/(q:ℝ)^2)≤ 1/y^2+1/(6*y) := by
  classical
  by_cases hn : s.Nonempty
  · let a := s.min' hn
    have ha := s.min'_mem hn
    have hyA := (hs a ha).1
    have hs' (q : ℕ) (hq : q∈s) : a≤ q ∧ q≤ z ∧ q%6=a%6 :=
      ⟨s.min'_le q hq,(hs q hq).2.1,(hs q hq).2.2.trans (hs a ha).2.2.symm⟩
    have haR : 0< (a:ℝ) := hy.trans_le hyA
    have h := progression_stats (show 0< a by exact_mod_cast haR) hs'
    refine ⟨h.1,h.2.trans ?_⟩
    have hh : y^2≤ (a:ℝ)^2 := by gcongr
    have hha : 6*y≤ 6*(a:ℝ) := by linarith
    exact add_le_add (one_div_le_one_div_of_le (by positivity) hh)
      (one_div_le_one_div_of_le (by positivity) hha)
  · have h : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    constructor <;> simp [h] <;> positivity

end A287299AnalyticFarProgressions
end

section
namespace A287299AnalyticFarWeighted
open A287299AnalyticFarProgressions
open scoped BigOperators

theorem residue {q : ℕ} (h : q.Prime) (hq : 5≤ q) : q%6=1 ∨ q%6=5 := by
  have ho := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two h (by omega))
  have h3 : q%3≠0 := by
    intro he
    have hh := (h.dvd_iff_eq (by decide : 3≠1)).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
    omega
  omega

end A287299AnalyticFarWeighted
end

section
namespace A287299AnalyticFarScreen
open A287299AnalyticPartition
open A287299AnalyticFarWeighted
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def qFar (n x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun q =>
    q.Prime ∧ q≠2 ∧ (q≤ 1009 ∨ q^6≤ n) ∧ far n x q

set_option maxHeartbeats 0 in
theorem upper_q {n x q : ℕ} (hx : 10^6≤ x) (hn : n≤ (x+1)^3+2)
    (hq : q≤ 1009 ∨ q^6≤ n) :
    (q:ℝ)≤ ((101:ℝ)/100)*Real.sqrt x := by
  have hxR : (10:ℝ)^6≤ (x:ℝ) := by exact_mod_cast hx
  rcases hq with hq|hq
  · have hl : (1000:ℝ)≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num at hxR ⊢; linarith)
    have hq' : (q:ℝ)≤ 1009 := by exact_mod_cast hq
    linarith
  · have hs : q^2≤ x+1 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show x+2≤ q^2 by omega) 3
      rw [←pow_mul] at hh
      norm_num at hh
      nlinarith
    have ht : (q:ℝ)^2≤ (x:ℝ)+1 := by exact_mod_cast hs
    have hh : ((101:ℝ)/100)*Real.sqrt x ≥ 0 := by positivity
    have hw : (Real.sqrt x)^2=(x:ℝ) := Real.sq_sqrt (by positivity)
    have heq : (((101:ℝ)/100)*Real.sqrt x)^2=((10201:ℝ)/10000)*(x:ℝ) := by
      rw [mul_pow,hw]
      norm_num
    have hqz : (q:ℝ)^2 ≤ (((101:ℝ)/100)*Real.sqrt x)^2 := by rw [heq]; linarith
    nlinarith

end A287299AnalyticFarScreen
end

section
namespace A287299AnalyticTailBridge
open A287299AnalyticPartition

set_option maxHeartbeats 0 in
noncomputable def scale (x : ℕ) : ℝ := x/(2*Real.log x)
set_option maxHeartbeats 0 in
theorem cube_bracket {n : ℕ} (hn : 10^18+3≤ n) :
    ∃ x : ℕ, 10^6≤ x ∧ x^3+3≤ n ∧ n≤ (x+1)^3+2 := by
  let R (x : ℕ) := n≤ (x+1)^3+2
  have hhN : n+1≤ (n+1)^3 := by
    have hh : 1≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
    calc
      n+1 = (n+1)*1 := by simp
      _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_left _ hh
      _ = (n+1)^3 := by ring
  have he : ∃ x, R x := ⟨n,by unfold R; omega⟩
  let x := Nat.find he
  have hh : n≤ (x+1)^3+2 := Nat.find_spec he
  have hx : 10^6≤ x := by
    by_contra! h
    have hu := Nat.pow_le_pow_left (show x+1≤ 1000000 by omega) 3
    norm_num at hu hn
    omega
  have hh' : ¬R (x-1) := Nat.find_min he (by omega)
  change ¬n≤ (x-1+1)^3+2 at hh'
  rw [show x-1+1=x by omega] at hh'
  exact ⟨x,hx,by omega,hh⟩

end A287299AnalyticTailBridge
end

section
open scoped BigOperators
namespace A287299AnalyticAP
open A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
def ap (x m a : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter fun p => p.Prime ∧ p%m=a

set_option maxHeartbeats 0 in
def classes (q n : ℕ) : Finset ℕ :=
  (Finset.range (4*q^2)).filter fun a => a%4=3 ∧ a^3%q^2=n%q^2

set_option maxHeartbeats 0 in
def roots (q : ℕ) : ℕ := if q%3=2 then 1 else 3

set_option maxHeartbeats 0 in
theorem coprime4 {q : ℕ} (hq : q.Prime) (h2 : q≠2) : (4:ℕ).Coprime (q^2) := by
  have h : ¬q∣2 := fun hd => h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  have h' := (hq.coprime_iff_not_dvd.mpr h).symm.pow 2 2
  exact h'

set_option maxHeartbeats 0 in
theorem root_not_dvd {p q n : ℕ} (h : ¬q∣n) (hp : p^3 ≡ n [MOD q^2]) : ¬q∣p := by
  intro hd
  have H := (hp.of_dvd (dvd_pow_self q (by decide))).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_pow_self p (by decide))))
  exact h (Nat.modEq_zero_iff_dvd.mp H)

set_option maxHeartbeats 0 in
theorem classes_large {q n : ℕ} (hq : q.Prime) (h5 : 5≤ q) (hn : ¬q∣n) :
    (classes q n).card≤ roots q := by
  letI : Fact q.Prime := ⟨hq⟩
  let R := Polynomial.nthRootsFinset 3 (n : ZMod q)
  have hc : (classes q n).card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun a : ℕ => (a:ZMod q)) ?_ ?_
    · intro a ha
      have hw : a^3 ≡ n [MOD q^2] := (Finset.mem_filter.mp (show a∈classes q n from ha)).2.2
      apply (Polynomial.mem_nthRootsFinset (by decide : 0< 3) _).mpr
      rw [←Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hw.of_dvd (dvd_pow_self q (by decide)))
    · intro a ha b hb he
      obtain ⟨ha',h4a,hw⟩ := Finset.mem_filter.mp (show a∈classes q n from ha)
      obtain ⟨hb',h4b,hv⟩ := Finset.mem_filter.mp (show b∈classes q n from hb)
      have hd : ¬q∣3 := fun hd => by have := Nat.le_of_dvd (by decide : 0< 3) hd; omega
      have hq2 := A287299CubicScreens.lift_unique_nat hq hd (root_not_dvd hn hw)
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) hw hv
      have E := (Nat.modEq_and_modEq_iff_modEq_mul (coprime4 hq (by omega))).mp
        ⟨h4a.trans h4b.symm,hq2⟩
      change a%(4*q^2)=b%(4*q^2) at E
      exact (Nat.mod_eq_of_lt (Finset.mem_range.mp ha')).symm.trans
        (E.trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hb')))
  exact hc.trans (A287299CubicScreens.root_count (n:ZMod q))

set_option maxHeartbeats 0 in
theorem totient_four_sq {q : ℕ} (hq : q.Prime) (h2 : q≠2) :
    (4*q^2).totient=2*(q*(q-1)) := by
  rw [Nat.totient_mul (coprime4 hq h2),Nat.totient_prime_pow hq (by decide : 0< 2)]
  norm_num
  left; decide

end A287299AnalyticAP
end

section
namespace A287299SieveAP
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def density : ArithmeticFunction ℝ :=
  ⟨fun d => ((d:ℝ)⁻¹), by simp⟩

set_option maxHeartbeats 0 in
theorem density_mul : density.IsMultiplicative := by
  constructor
  · norm_num [density]
  · intro l r _
    change (↑(l*r):ℝ)⁻¹ = (l:ℝ)⁻¹*(r:ℝ)⁻¹
    rw [Nat.cast_mul,mul_inv]

set_option maxHeartbeats 0 in
noncomputable def sieve (X m a P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := raw X m a
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := by simp
  totalMass := (X:ℝ)/m
  nu := density
  nu_mult := density_mul
  nu_pos_of_prime := by
    intro p hp _
    change 0< (p:ℝ)⁻¹
    have H : 0< (p:ℝ) := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp _
    change (p:ℝ)⁻¹< 1
    have H : 1< (p:ℝ) := by exact_mod_cast hp.one_lt
    rw [←one_div]
    exact (div_lt_iff₀ (by linarith)).mpr (by simpa using H)

set_option maxHeartbeats 0 in
theorem sieve_rem {X m a P d : ℕ} (hP : Squarefree P) (hm : 0< m) (ha : a< m)
    (hc : m.Coprime P) (hD : d∣P) :
    |(sieve X m a P hP).rem d| ≤ 1 := by
  have hd : 0< d := by
    by_contra! h
    have hz : d=0 := by omega
    subst d
    exact hP.ne_zero (by simpa using hD)
  have hc' : m.Coprime d := hc.coprime_dvd_right hD
  have H := progression_sieve_error (X:=X) hm hd ha hc'
  have Hs : (sieve X m a P hP).multSum d =
      (((raw X m a).filter fun n => d∣n).card:ℝ) := by
    simp [BoundingSieve.multSum, sieve]
  rw [BoundingSieve.rem,Hs]
  convert H using 2
  change _ - (d:ℝ)⁻¹*((X:ℝ)/m) = _
  simp only [div_eq_mul_inv,mul_inv]
  ring

set_option maxHeartbeats 0 in
theorem card_primeAP_le_raw {x m a : ℕ} (hm : 0< m) (ha : a< m) :
    ((A287299AnalyticAP.ap x m a).card:ℝ) ≤ (x:ℝ)/m+1 := by
  have hCard : (A287299AnalyticAP.ap x m a).card ≤ (raw (x+1) m a).card := by
    refine Finset.card_le_card ?_
    intro p hp
    simp only [A287299AnalyticAP.ap,Finset.mem_filter,Finset.mem_range] at hp
    exact mem_raw.mpr ⟨hp.1,hp.2.2⟩
  have hU : (raw (x+1) m a).card ≤ x/m+1 := by
    rw [card_raw hm ha]
    have hR := Nat.mod_add_div x m
    by_cases hr : x%m+1< m
    · have hDiv : (x+1)/m=x/m := by
        have h1 : x+1=m*(x/m)+(x%m+1) := by omega
        calc
          _ = (m*(x/m)+(x%m+1))/m := congrArg (· / m) h1
          _ = x/m := by rw [Nat.mul_add_div hm,Nat.div_eq_of_lt hr,add_zero]
      rw [hDiv]
      split <;> omega
    · have hmod := Nat.mod_lt x hm
      have hEq : x+1=m*(x/m+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hDiv : (x+1)/m=x/m+1 := calc
        _ = (m*(x/m+1))/m := by rw [hEq]
        _ = x/m+1 := Nat.mul_div_cancel_left _ hm
      have hMod : (x+1)%m=0 := by rw [hEq,Nat.mul_mod_right]
      rw [hDiv,hMod]
      simp
  have hQ : ((x/m:ℕ):ℝ) ≤ (x:ℝ)/m := by
    apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
    exact_mod_cast Nat.div_mul_le_self x m
  have hc : ((A287299AnalyticAP.ap x m a).card:ℝ) ≤ ((x/m:ℕ):ℝ)+1 := by
    exact_mod_cast hCard.trans hU
  linarith

end A287299SieveAP
end

section
namespace A287299SieveAP
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Nat

set_option maxHeartbeats 0 in
theorem sum_complement {P l : ℕ} (hP : P≠0) (hl : l∣P) (f : ℕ→ℝ) :
    (∑ d∈P.divisors, if l∣d then f (P/d) else 0) = ∑ d∈(P/l).divisors, f d := by
  classical
  rw [←Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => P/d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    have dd := (Finset.mem_filter.mp hd).2
    have dp := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hld := Nat.mul_div_cancel' dd
    have hp := Nat.mul_div_cancel' dp
    have hl0 := (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl))
    have hE : P/l=(d/l)*(P/d) := by
      calc
        _ = (l*((d/l)*(P/d)))/l := by
          congr 1
          rw [←mul_assoc,hld,hp]
        _ = _ := Nat.mul_div_cancel_left _ hl0
    exact Nat.mem_divisors.mpr ⟨by rw [hE]; exact dvd_mul_left _ _, ne_zero_of_dvd_ne_zero hP (Nat.div_dvd_of_dvd hl)⟩
  · intro d hd e he hh
    have dp := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have ep := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have HE := congrArg (fun j => P/j) hh
    rwa [Nat.div_div_self dp hP,Nat.div_div_self ep hP] at HE
  · intro d hd
    have dd := (Nat.mem_divisors.mp hd).1
    have dp := dd.trans (Nat.div_dvd_of_dvd hl)
    have hmul := (Nat.dvd_div_iff_mul_dvd hl).mp dd
    refine ⟨P/d,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dp,hP⟩,?_⟩,Nat.div_div_self dp hP⟩
    exact (Nat.dvd_div_iff_mul_dvd dp).mpr (by simpa [mul_comm] using hmul)

set_option maxHeartbeats 0 in
noncomputable def reverseM (P : ℕ) (Y : ℕ→ℝ) (k : ℕ) : ℝ :=
  ∑ r∈k.divisorsAntidiagonal, (μ r.1:ℝ)*Y (P/r.2)

set_option maxHeartbeats 0 in
theorem reverseM_sum {P} (Y : ℕ→ℝ) (k : ℕ) (hk : 0< k) :
    ∑ d∈k.divisors, reverseM P Y d = Y (P/k) := by
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=reverseM P Y) (g:=fun t => Y (P/t))).mpr (fun _ _ => rfl) k hk

set_option maxHeartbeats 0 in
theorem reverseM_multiples {P l : ℕ} (hP : P≠0) (hl : l∣P) (Y : ℕ→ℝ) :
    (∑ d∈P.divisors, if l∣d then reverseM P Y (P/d) else 0) = Y l := by
  rw [sum_complement hP hl]
  rw [reverseM_sum Y _ (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP (Nat.div_dvd_of_dvd hl)))]
  rw [Nat.div_div_self hl hP]

set_option maxHeartbeats 0 in
noncomputable def normalization (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d∈s.prodPrimes.divisors, if d≤ z then s.selbergTerms d else 0

set_option maxHeartbeats 0 in
theorem norm_pos (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) : 0< normalization s z := by
  have h1 : 1∈s.prodPrimes.divisors := by simp [s.prodPrimes_ne_zero]
  have hPos : 0< s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
  have hlo : s.selbergTerms 1≤ normalization s z := by
    unfold normalization
    have H := Finset.single_le_sum (s:=s.prodPrimes.divisors)
      (f:=fun d => if d≤ z then s.selbergTerms d else 0)
      (fun d hd => by split; exact (s.selbergTerms_pos (Nat.mem_divisors.mp hd).1).le; exact le_rfl) h1
    simpa [hz] using H
  exact lt_of_lt_of_le hPos hlo

set_option maxHeartbeats 0 in
noncomputable def dualY (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d≤ z then (μ d:ℝ)*s.selbergTerms d/normalization s z else 0

set_option maxHeartbeats 0 in
noncomputable def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  reverseM s.prodPrimes (dualY s z) (s.prodPrimes/d) / s.nu d

set_option maxHeartbeats 0 in
theorem optimalWeight_dual (s : BoundingSieve) (z l : ℕ) (hl : l∣s.prodPrimes) :
    (∑ d∈s.prodPrimes.divisors, if l∣d then s.nu d*optimalWeight s z d else 0) = dualY s z l := by
  calc
    _ = ∑ d∈s.prodPrimes.divisors, if l∣d then reverseM s.prodPrimes (dualY s z) (s.prodPrimes/d) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      split
      · unfold optimalWeight
        rw [mul_div_cancel₀ _ (s.nu_ne_zero (Nat.mem_divisors.mp hd).1)]
      · rfl
    _ = _ := reverseM_multiples s.prodPrimes_ne_zero hl _

set_option maxHeartbeats 0 in
theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) :
    optimalWeight s z 1=1 := by
  unfold optimalWeight
  rw [Nat.div_one,s.nu_mult.map_one,div_one,reverseM]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a:ℝ)*dualY s z (s.prodPrimes/b))]
  have H := norm_pos s hz
  calc
    _ = ∑ d∈s.prodPrimes.divisors, (if d≤ z then s.selbergTerms d else 0)/normalization s z := by
      apply Finset.sum_congr rfl
      intro d hd
      have hD := (Nat.mem_divisors.mp hd).1
      rw [Nat.div_div_self hD s.prodPrimes_ne_zero]
      have hsq : (μ d:ℝ)^2=1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hD)
      unfold dualY
      split <;> (first | rw [zero_div,mul_zero] | rw [←mul_div_assoc,←mul_assoc,←pow_two,hsq,one_mul])
    _ = _ := by
      simp only [div_eq_mul_inv, ←Finset.sum_mul]
      exact mul_inv_cancel₀ H.ne'

set_option maxHeartbeats 0 in
theorem optimal_main (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) = (normalization s z)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have H := norm_pos s hz
  calc
    _ = ∑ l∈s.prodPrimes.divisors, (if l≤ z then s.selbergTerms l else 0)/(normalization s z)^2 := by
      apply Finset.sum_congr rfl
      intro l hl
      have hd := (Nat.mem_divisors.mp hl).1
      rw [optimalWeight_dual s z l hd]
      have hsq : (μ l:ℝ)^2=1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
      unfold dualY
      split
      · have hp := (s.selbergTerms_pos hd).ne'
        rw [div_pow,mul_pow,hsq,one_mul]
        field_simp
      · simp
    _ = _ := by
      simp only [div_eq_mul_inv, ←Finset.sum_mul]
      change normalization s z*(normalization s z ^ 2)⁻¹=_
      field_simp

set_option maxHeartbeats 0 in
theorem optimalWeight_support (s : BoundingSieve) {z d : ℕ} (hd : d∣s.prodPrimes) (h : z< d) :
    optimalWeight s z d=0 := by
  unfold optimalWeight
  have hZ : reverseM s.prodPrimes (dualY s z) (s.prodPrimes/d)=0 := by
    unfold reverseM
    apply Finset.sum_eq_zero
    intro i hi
    have hI : i.2 ∣ s.prodPrimes/d := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hi)).1
    have hA := (Nat.dvd_div_iff_mul_dvd hd).mp hI
    have hB := hI.trans (Nat.div_dvd_of_dvd hd)
    have hc : d∣s.prodPrimes/i.2 :=
      (Nat.dvd_div_iff_mul_dvd hB).mpr (by simpa [mul_comm] using hA)
    have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
      (Nat.div_dvd_of_dvd hB))) hc
    simp [dualY,show ¬s.prodPrimes/i.2≤ z by omega]
  rw [hZ,zero_div]

end A287299SieveAP
end

section
namespace A287299SieveAP
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Nat

set_option maxHeartbeats 0 in
def truncMultiples (P d z : ℕ) : Finset ℕ :=
  (P/d).divisors.filter fun a => d*a≤ z

set_option maxHeartbeats 0 in
theorem packed_selberg {s : BoundingSieve} {d z : ℕ} (hd : d∣s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
      (∑ a∈truncMultiples s.prodPrimes d z,s.selbergTerms a) ≤ normalization s z := by
  let P := s.prodPrimes
  let T := truncMultiples P d z
  let F : ℕ×ℕ → ℕ := fun w => w.1*w.2
  have hP : P≠0 := s.prodPrimes_ne_zero
  have he : d*(P/d)=P := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (P/d) := by
    apply Nat.coprime_of_squarefree_mul
    rw [he]
    exact s.prodPrimes_squarefree
  have hT (a : ℕ) (h : a∈T) : a∣P/d ∧ d*a≤ z := by
    exact ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have hsub : ((d.divisors ×ˢ T).image F) ⊆ P.divisors.filter (·≤ z) := by
    intro w hw
    obtain ⟨⟨b,a⟩,hab,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hb,ha⟩ := Finset.mem_product.mp hab
    have H := Nat.mul_dvd_mul (Nat.mem_divisors.mp hb).1 (hT a ha).1
    rw [he] at H
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨H,hP⟩,
      (Nat.mul_le_mul_right a (Nat.le_of_dvd (by exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
        (Nat.mem_divisors.mp hb).1)).trans (hT a ha).2⟩
  have hInj : Set.InjOn F ↑(d.divisors ×ˢ T) := by
    intro U hU V hV hEq
    obtain ⟨hU1,hU2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hU)
    obtain ⟨hV1,hV2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hV)
    have h1 := (Nat.mem_divisors.mp hU1).1
    have h2 := (Nat.mem_divisors.mp hV1).1
    have hU' := (hT _ hU2).1
    have hV' := (hT _ hV2).1
    change U.1*U.2=V.1*V.2 at hEq
    have hUV : U.1∣V.1 := ((hcop.coprime_dvd_left h1).coprime_dvd_right hV').dvd_of_dvd_mul_right
      (hEq ▸ dvd_mul_right _ _)
    have hVU : V.1∣U.1 := ((hcop.coprime_dvd_left h2).coprime_dvd_right hU').dvd_of_dvd_mul_right
      (hEq.symm ▸ dvd_mul_right _ _)
    have hx := Nat.dvd_antisymm hUV hVU
    have hy := Nat.mul_left_cancel (Nat.pos_of_mem_divisors hV1) (hx ▸ hEq)
    exact Prod.ext hx hy
  have hf : (∑ i∈d.divisors,s.selbergTerms i) = s.selbergTerms d/s.nu d := by
    rw [div_eq_mul_inv,←s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd,
      ←Finset.sum_filter,Nat.divisors_filter_dvd_of_dvd hP hd]
  rw [←hf]
  calc
    _ = ∑ b∈d.divisors,∑ a∈T,s.selbergTerms b*s.selbergTerms a := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl
    _ = ∑ w∈d.divisors ×ˢ T, s.selbergTerms (F w) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro a ha
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        ((hcop.coprime_dvd_left (Nat.mem_divisors.mp hb).1).coprime_dvd_right (hT a ha).1)).symm
    _ = ∑ c∈(d.divisors ×ˢ T).image F,s.selbergTerms c := (Finset.sum_image hInj).symm
    _ ≤ _ := by
      unfold normalization
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun r hr _ => (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1).le)

set_option maxHeartbeats 0 in
theorem opt_abs_le_one {s : BoundingSieve} {z d : ℕ} (hz : 1≤ z) (hd : d∣s.prodPrimes) :
    |optimalWeight s z d|≤1 := by
  let P := s.prodPrimes
  have hP : P≠0 := s.prodPrimes_ne_zero
  have hν : 0< s.nu d := s.nu_pos_of_dvd_prodPrimes hd
  have hG := norm_pos s hz
  have he : d*(P/d)=P := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (P/d) := by
    apply Nat.coprime_of_squarefree_mul
    rw [he]
    exact s.prodPrimes_squarefree
  unfold optimalWeight reverseM
  rw [abs_div,abs_of_pos hν]
  apply (div_le_iff₀ hν).mpr
  rw [one_mul,Nat.sum_divisorsAntidiagonal (fun a b => (μ a:ℝ)*dualY s z (P/b))]
  have H := Finset.abs_sum_le_sum_abs (fun a : ℕ => (μ a:ℝ)*dualY s z (P/(P/d/a))) (P/d).divisors
  refine H.trans ?_
  have HB : (∑ a∈(P/d).divisors, |(μ a:ℝ)*dualY s z (P/(P/d/a))|) ≤
      (s.selbergTerms d*(∑ a∈truncMultiples P d z,s.selbergTerms a))/normalization s z := by
    simp only [truncMultiples,Finset.sum_filter,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    have haD := (Nat.mem_divisors.mp ha).1
    have hab := (Nat.dvd_div_iff_mul_dvd hd).mp haD
    rw [Nat.div_div_eq_div_mul,Nat.div_div_self hab hP]
    have hA := (s.selbergTerms_pos hab).le
    have hc := hcop.coprime_dvd_right haD
    have hm : |(μ a:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=a)
    have hm2 : |(μ (d*a):ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d*a)
    unfold dualY
    by_cases h : d*a≤ z
    · simp only [h,ite_true,abs_mul,abs_inv,abs_of_pos hG,abs_of_nonneg hA,div_eq_mul_inv,
        ←s.selbergTerms_isMultiplicative.map_mul_of_coprime hc]
      have hB := mul_le_mul_of_nonneg_right hm2 hA
      have hC := mul_le_mul_of_nonneg_right hm (mul_nonneg (abs_nonneg (μ (d*a):ℝ)) hA)
      have hD := mul_le_mul_of_nonneg_right (show |(μ a:ℝ)| *(|(μ (d*a):ℝ)| *s.selbergTerms (d*a)) ≤
          s.selbergTerms (d*a) by linarith) (show 0≤ (normalization s z)⁻¹ by positivity)
      nlinarith
    · simp [h]
  refine HB.trans ?_
  apply (div_le_iff₀ hG).mpr
  have H' := packed_selberg (z:=z) (s:=s) hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hν] at H'
  simpa [mul_comm] using H'

end A287299SieveAP
end

section
namespace A287299SieveAP
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Nat

set_option maxHeartbeats 0 in
theorem sum_lcm_over {P : ℕ} (f : ℕ→ℕ→ℝ) :
    (∑ d∈P.divisors,∑ a∈d.divisors,∑ b∈d.divisors,
      if d=a.lcm b then f a b else 0) = ∑ a∈P.divisors,∑ b∈P.divisors,f a b := by
  calc
    _ = ∑ d∈P.divisors,∑ a∈P.divisors,∑ b∈P.divisors,
        if d=a.lcm b then f a b else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [mem_divisors] at hd
      suffices ∀ a b, (a∣d ∧ b∣d ∧ d=a.lcm b) = (d=a.lcm b) by
        simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, Finset.sum_filter, ite_sum_zero, ← ite_and, this]
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_ite_eq_of_mem' _ _ (fun _ => f a b)
        (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr ⟨(Nat.mem_divisors.mp ha).1,
          (Nat.mem_divisors.mp hb).1⟩,(Nat.mem_divisors.mp ha).2⟩)

set_option maxHeartbeats 0 in
theorem lambda_abs_sum {P : ℕ} (w : ℕ→ℝ) :
    ∑ d∈P.divisors, |BoundingSieve.lambdaSquared w d| ≤ (∑ d∈P.divisors, |w d|)^2 := by
  calc
    _ ≤ ∑ d∈P.divisors,∑ a∈d.divisors,∑ b∈d.divisors,
        if d=a.lcm b then |w a| * |w b| else 0 := by
      apply Finset.sum_le_sum
      intro d _
      unfold BoundingSieve.lambdaSquared
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro a _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro b _
      split <;> simp [abs_mul]
    _ = _ := by
      rw [sum_lcm_over,sq,Finset.sum_mul]
      simp_rw [Finset.mul_sum]

set_option maxHeartbeats 0 in
theorem sum_weight_abs_le (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) :
    ∑ d∈s.prodPrimes.divisors, |optimalWeight s z d| ≤ z := by
  let T := s.prodPrimes.divisors.filter (·≤ z)
  have he : (∑ d∈s.prodPrimes.divisors, |optimalWeight s z d|) =
      ∑ d∈T, |optimalWeight s z d| := by
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d≤ z
    · simp [h]
    · simp [h,optimalWeight_support s (Nat.mem_divisors.mp hd).1 (by omega : z< d)]
  have hs : T⊆Finset.Icc 1 z := by
    intro d hd
    obtain ⟨hh,hle⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh,hle⟩
  have hc : T.card≤ z := by
    have hh := Finset.card_le_card hs
    rwa [Nat.card_Icc,add_tsub_cancel_right] at hh
  rw [he]
  calc
    _ ≤ ∑ _∈T,(1:ℝ) :=
      Finset.sum_le_sum (fun d hd => opt_abs_le_one hz (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1)
    _ = (T.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

set_option maxHeartbeats 0 in
theorem optimal_error {s : BoundingSieve} {z : ℕ} (hz : 1≤ z)
    (hR : ∀ d, d∣s.prodPrimes → |s.rem d|≤1) :
    s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) ≤ (z:ℝ)^2 := by
  unfold BoundingSieve.errSum
  calc
    _ ≤ ∑ d∈s.prodPrimes.divisors, |BoundingSieve.lambdaSquared (optimalWeight s z) d| := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_of_le_one_right (abs_nonneg _) (hR _ (Nat.mem_divisors.mp hd).1)
    _ ≤ _ := (lambda_abs_sum _).trans (by
      have h := sum_weight_abs_le s hz
      have hs : 0≤∑ d∈s.prodPrimes.divisors, |optimalWeight s z d| := by positivity
      gcongr)

set_option maxHeartbeats 0 in
theorem optimal_sieve {s : BoundingSieve} {z : ℕ} (hz : 1≤ z)
    (hR : ∀ d, d∣s.prodPrimes → |s.rem d|≤1) :
    s.siftedSum ≤ s.totalMass/normalization s z + (z:ℝ)^2 := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [optimal_main s hz,←div_eq_mul_inv] at h
  exact h.trans (add_le_add_right (optimal_error hz hR) _)

end A287299SieveAP
end

section
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat

set_option maxHeartbeats 0 in
noncomputable def recipHom : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intros; simp [Nat.cast_mul,mul_comm]

set_option maxHeartbeats 0 in
noncomputable def eulerMass (S : Finset ℕ) : ℝ :=
  ∏ p∈S, (1-(p:ℝ)⁻¹)⁻¹

set_option maxHeartbeats 0 in
theorem finite_euler_bound {S T : Finset ℕ} (hS : ∀ p∈S,p.Prime)
    (hT : ∀ n∈T,n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈T, (n:ℝ)⁻¹ ≤ eulerMass S := by
  classical
  have H := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f:=recipHom)
    (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖< 1
      have hR : (1:ℝ)< p := by exact_mod_cast hp.one_lt
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←one_div]
      exact (div_lt_iff₀ (by linarith)).mpr (by simpa using hR)) S
  let f : T → Nat.factoredNumbers S := fun u =>
    ⟨u.1,Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr (hT _ u.2)⟩
  have hI : Function.Injective f := by
    intro a b h
    exact Subtype.val_injective (congrArg (fun u : Nat.factoredNumbers S => u.val) h)
  let U := T.attach.image f
  have hSum := H.2.summable.sum_le_tsum U (fun b _ => by change 0≤ (b.1:ℝ)⁻¹; positivity)
  have he : (∑' u : Nat.factoredNumbers S, recipHom (u:ℕ))=eulerMass S := by
    rw [H.2.tsum_eq]
    unfold eulerMass
    rw [Finset.filter_true_of_mem hS]
    rfl
  rw [he] at hSum
  unfold U at hSum
  rw [Finset.sum_image hI.injOn] at hSum
  change (∑ n∈T.attach, (n.1:ℝ)⁻¹)≤ _ at hSum
  rwa [Finset.sum_attach T (fun n : ℕ => (n:ℝ)⁻¹)] at hSum

set_option maxHeartbeats 0 in
def radical (n : ℕ) : ℕ := ∏ p∈n.primeFactors,p

set_option maxHeartbeats 0 in
theorem radical_dvd (n : ℕ) : radical n∣n := Nat.prod_primeFactors_dvd n

set_option maxHeartbeats 0 in
theorem rad_primeFactors (n : ℕ) : (radical n).primeFactors=n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

set_option maxHeartbeats 0 in
theorem selberg_terms_euler {X m a P d : ℕ} (hP : Squarefree P) :
    (sieve X m a P hP).selbergTerms d = (d:ℝ)⁻¹ * eulerMass d.primeFactors := by
  rw [BoundingSieve.selbergTerms_apply]
  rfl

set_option maxHeartbeats 0 in
theorem radical_fiber_euler {X m a P d : ℕ} (hP : Squarefree P) (hd : d≠0)
    {T : Finset ℕ} (hT : ∀ n∈T, n≠0 ∧ radical n=d) :
    ∑ n∈T,(n:ℝ)⁻¹ ≤ (sieve X m a P hP).selbergTerms d := by
  have hdR : (0:ℝ)< d := by exact_mod_cast Nat.pos_of_ne_zero hd
  let U := T.image (· / d)
  have hFun (n : ℕ) (hn : n∈T) : d∣n := (hT n hn).2 ▸ radical_dvd n
  have hI : Set.InjOn (· / d) ↑T := by
    intro n hn k hk he
    exact (Nat.div_left_inj (hFun n hn) (hFun k hk)).mp he
  have hU (v : ℕ) (hv : v∈U) : v≠0 ∧ v.primeFactors ⊆ d.primeFactors := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    have hN := (hT n hn).1
    have hV := Nat.div_dvd_of_dvd (hFun n hn)
    refine ⟨ne_zero_of_dvd_ne_zero hN hV,?_⟩
    have hE : n.primeFactors=d.primeFactors := (rad_primeFactors n).symm.trans (congrArg Nat.primeFactors (hT n hn).2)
    exact (Nat.primeFactors_mono hV hN).trans (hE.subset)
  have HE := finite_euler_bound (fun p hp => Nat.prime_of_mem_primeFactors hp) hU
  have hMul := mul_le_mul_of_nonneg_left HE (show 0≤ (d:ℝ)⁻¹ by positivity)
  rw [Finset.mul_sum] at hMul
  change (∑ v∈U, (d:ℝ)⁻¹*(v:ℝ)⁻¹) ≤ _ at hMul
  unfold U at hMul
  rw [Finset.sum_image hI] at hMul
  rw [selberg_terms_euler]
  refine le_trans (le_of_eq ?_) hMul
  apply Finset.sum_congr rfl
  intro n hn
  rw [←mul_inv,←Nat.cast_mul,Nat.mul_div_cancel' (hFun n hn)]

end A287299SieveAP
end

section
open scoped BigOperators
namespace A287299AnalyticAP
open A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
theorem bases_ap {n x : ℕ} (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    bases n = ap x 4 3 := by
  ext p
  simp only [bases,ap,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨_,hP,h4,hc⟩
    refine ⟨?_,hP,h4⟩
    by_contra! h
    have H := Nat.pow_le_pow_left h 3
    omega
  · rintro ⟨hp,hP,h4⟩
    have H := Nat.pow_le_pow_left (show p≤ x by omega) 3
    have hx : x≤ x^3 := by nlinarith [Nat.zero_le (x*(x+1)*(x-1)),Nat.sub_add_cancel (show 1≤ x by omega)]
    exact ⟨by omega,hP,h4,by omega⟩

end A287299AnalyticAP
end

section
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat

set_option maxHeartbeats 0 in
def coprimeRange (Z m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter fun n => n.Coprime m

set_option maxHeartbeats 0 in
theorem mem_coprimeRange {Z m n : ℕ} : n∈coprimeRange Z m ↔ 1≤ n ∧ n≤ Z ∧ n.Coprime m := by
  simp [coprimeRange,and_assoc]

set_option maxHeartbeats 0 in
noncomputable def coprimeHarmonic (Z m : ℕ) : ℝ :=
  ∑ n∈coprimeRange Z m, (n:ℝ)⁻¹

set_option maxHeartbeats 0 in
theorem coprime_harmonic_mono {Z W m : ℕ} (h : Z≤ W) :
    coprimeHarmonic Z m≤ coprimeHarmonic W m := by
  unfold coprimeHarmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro n hn
  obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hn
  exact mem_coprimeRange.mpr ⟨hl,hu.trans h,hc⟩

set_option maxHeartbeats 0 in
theorem coprime_multiple_sum {Z m q : ℕ} (hq : 0< q) (hcq : q.Coprime m) :
    (∑ n∈(coprimeRange Z m).filter (q∣·), (n:ℝ)⁻¹) =
      (q:ℝ)⁻¹*coprimeHarmonic (Z/q) m := by
  unfold coprimeHarmonic
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n/q) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hm,hD⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hm
    have hh := Nat.div_dvd_of_dvd hD
    refine mem_coprimeRange.mpr ⟨?_,Nat.div_le_div_right hu,hc.coprime_dvd_left hh⟩
    exact Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero (by omega) hh)
  · intro n hn r hr he
    exact (Nat.div_left_inj (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hr).2).mp he
  · intro n hn
    obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hn
    have H := Nat.mul_le_mul_left q hu
    have hu' := H.trans (Nat.mul_div_le Z q)
    refine ⟨q*n,Finset.mem_filter.mpr ⟨mem_coprimeRange.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne' (by omega)),hu',?_⟩,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hq⟩
    exact (Nat.coprime_mul_iff_left).mpr ⟨hcq,hc⟩
  · intro n hn
    rw [←mul_inv,←Nat.cast_mul,Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

set_option maxHeartbeats 0 in
theorem remove_prime_harmonic {Z m q : ℕ} (hq : q.Prime) (hc : q.Coprime m) :
    (1-(q:ℝ)⁻¹)*coprimeHarmonic Z m ≤ coprimeHarmonic Z (m*q) := by
  have he : (coprimeRange Z m).filter (fun n => ¬q∣n)=coprimeRange Z (m*q) := by
    ext n
    simp only [Finset.mem_filter,mem_coprimeRange,Nat.coprime_mul_iff_right,
      (hq.coprime_iff_not_dvd).symm,Nat.coprime_comm (n:=q),and_assoc]
  have H := Finset.sum_filter_add_sum_filter_not (s:=coprimeRange Z m) (p:=(q∣·)) (f:=fun n => (n:ℝ)⁻¹)
  rw [coprime_multiple_sum hq.pos hc,he] at H
  change (q:ℝ)⁻¹*coprimeHarmonic (Z/q) m + coprimeHarmonic Z (m*q) = coprimeHarmonic Z m at H
  have H' := mul_le_mul_of_nonneg_left (coprime_harmonic_mono (m:=m) (Nat.div_le_self Z q))
    (show 0≤ (q:ℝ)⁻¹ by positivity)
  linarith

set_option maxHeartbeats 0 in
theorem coprime_harmonic_one (Z : ℕ) : coprimeHarmonic Z 1 = harmonic Z := by
  simp [coprimeHarmonic,coprimeRange,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

set_option maxHeartbeats 0 in
theorem normalization_coprime_log {z : ℝ} (hz : 1≤ z) {q : ℕ} (hq : q.Prime) (h2 : q≠2) :
    (((4*q^2:ℕ).totient:ℝ)/(4*q^2:ℕ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ (4*q^2) := by
  have hL : Real.log z≤ (harmonic ⌊z⌋₊:ℝ) := log_le_harmonic_floor z (by linarith)
  have hc : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  have h1 := remove_prime_harmonic (Z:=⌊z⌋₊) Nat.prime_two (show (2:ℕ).Coprime 1 by simp)
  have h2' := remove_prime_harmonic (Z:=⌊z⌋₊) hq hc
  rw [one_mul,coprime_harmonic_one] at h1
  norm_num at h1
  have hqR : (1:ℝ)< q := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ)< q := by linarith
  have hp : 0≤ 1-(q:ℝ)⁻¹ := by
    rw [sub_nonneg,←one_div,div_le_iff₀ hq0]
    linarith
  have hMul := mul_le_mul_of_nonneg_left h1 hp
  have hL' := mul_le_mul_of_nonneg_left hL (show 0≤ (1-(q:ℝ)⁻¹)*(1/2) by positivity)
  have hh : coprimeHarmonic ⌊z⌋₊ (2*q)=coprimeHarmonic ⌊z⌋₊ (4*q^2) := by
    have H : 4*q^2=(2*q)^2 := by ring
    rw [H]
    unfold coprimeHarmonic coprimeRange
    simp [Nat.coprime_pow_right_iff (by decide : 0< 2)]
  rw [A287299AnalyticAP.totient_four_sq hq h2]
  have hcoef : (((2*(q*(q-1)):ℕ):ℝ)/(4*q^2:ℕ))=(1-(q:ℝ)⁻¹)*(1/2) := by
    have hOne := hq.one_lt.le
    push_cast [Nat.cast_sub hOne]
    field_simp
    ring
  rw [hcoef,←hh]
  linarith

end A287299SieveAP
end

section
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat

set_option maxHeartbeats 0 in
def sievingSet (Z m : ℕ) : Finset ℕ :=
  (Finset.range (Z+1)).filter fun p => p.Prime ∧ p.Coprime m

set_option maxHeartbeats 0 in
def Pnum (Z m : ℕ) : ℕ := ∏ p∈sievingSet Z m, p

set_option maxHeartbeats 0 in
theorem mem_sievingSet {Z m p : ℕ} : p∈sievingSet Z m ↔ p≤ Z ∧ p.Prime ∧ p.Coprime m := by
  simp [sievingSet,Nat.lt_succ_iff]

set_option maxHeartbeats 0 in
theorem Pnum_squarefree (Z m : ℕ) : Squarefree (Pnum Z m) := by
  unfold Pnum
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hNe
    exact (Nat.coprime_iff_isRelPrime).mp ((Nat.coprime_primes
      (mem_sievingSet.mp hp).2.1 (mem_sievingSet.mp hq).2.1).mpr hNe)
  · intro p hp
    exact (mem_sievingSet.mp hp).2.1.squarefree

set_option maxHeartbeats 0 in
theorem Pnum_coprime (Z m : ℕ) : m.Coprime (Pnum Z m) := by
  unfold Pnum
  exact Nat.Coprime.prod_right (fun p hp => (mem_sievingSet.mp hp).2.2.symm)

set_option maxHeartbeats 0 in
theorem Pnum_pf (Z m : ℕ) : (Pnum Z m).primeFactors=sievingSet Z m := by
  unfold Pnum
  exact Nat.primeFactors_prod (fun p hp => (mem_sievingSet.mp hp).2.1)

set_option maxHeartbeats 0 in
theorem radical_dvd_Pnum {Z m n : ℕ} (hn : n∈coprimeRange Z m) :
    radical n∣Pnum Z m := by
  obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hn
  unfold radical Pnum
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  have H := Nat.mem_primeFactors.mp hp
  exact mem_sievingSet.mpr ⟨(Nat.le_of_dvd (by omega) H.2.1).trans hu,H.1,hc.coprime_dvd_left H.2.1⟩

set_option maxHeartbeats 0 in
theorem coprime_harmonic_le_normalization {Z X m a : ℕ} :
    coprimeHarmonic Z m ≤ normalization (sieve X m a (Pnum Z m) (Pnum_squarefree Z m)) Z := by
  let s := sieve X m a (Pnum Z m) (Pnum_squarefree Z m)
  let A := coprimeRange Z m
  let D := (Pnum Z m).divisors.filter (·≤ Z)
  have hmap : ∀ n∈A,radical n∈D := by
    intro n hn
    have H := mem_coprimeRange.mp hn
    have hD := radical_dvd_Pnum hn
    have hU := (Nat.le_of_dvd (by omega) (radical_dvd n)).trans H.2.1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hD,(Pnum_squarefree Z m).ne_zero⟩,hU⟩
  have he : (∑ d∈D, ∑ n∈A.filter (fun n => radical n=d), (n:ℝ)⁻¹) = coprimeHarmonic Z m := by
    exact Finset.sum_fiberwise_of_maps_to hmap (fun n => (n:ℝ)⁻¹)
  have hB (d : ℕ) (hd : d∈D) :
      ∑ n∈A.filter (fun n => radical n=d),(n:ℝ)⁻¹ ≤ s.selbergTerms d := by
    apply radical_fiber_euler (Pnum_squarefree Z m) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
    intro n hn
    obtain ⟨hN,hE⟩ := Finset.mem_filter.mp hn
    have H := (mem_coprimeRange.mp hN).1
    exact ⟨by omega,hE⟩
  rw [←he]
  refine (Finset.sum_le_sum hB).trans ?_
  change ∑ d∈D,s.selbergTerms d ≤ normalization s Z
  unfold D normalization
  rw [Finset.sum_filter]
  exact le_rfl

end A287299SieveAP
end

section
open scoped BigOperators
namespace A287299AnalyticAP

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def rounded (q : ℕ) := 1+(10^8*roots q)/(q*(q-1))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
noncomputable def weight (q : ℕ) : ℝ := (roots q:ℝ)/(q*(q-1):ℕ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem weight_round {q : ℕ} (h : 2≤ q) : weight q ≤ (rounded q:ℝ)/10^8 := by
  have hD : 0< q*(q-1) := Nat.mul_pos (by omega) (by omega)
  have hc : 10^8*roots q≤ rounded q*(q*(q-1)) := by
    unfold rounded
    have H := Nat.mod_add_div (10^8*roots q) (q*(q-1))
    have L := Nat.mod_lt (10^8*roots q) hD
    rw [add_mul,one_mul,mul_comm ((10^8*roots q)/(q*(q-1)))] at *
    omega
  have H : (10:ℝ)^8*(roots q:ℝ)≤ (rounded q:ℝ)*((q*(q-1):ℕ):ℝ) := by exact_mod_cast hc
  unfold weight
  apply (div_le_div_iff₀ (by exact_mod_cast hD) (by positivity)).mpr
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem weight_recip {q : ℕ} (h : 501≤ q) :
    weight q ≤ (roots q:ℝ)*((501:ℝ)/500)*((1:ℝ)/(q:ℝ)^2) := by
  have hq : (501:ℝ)≤ (q:ℝ) := by exact_mod_cast h
  have h2 : (1:ℝ)/(q*(q-1):ℕ) ≤ ((501:ℝ)/500)*((1:ℝ)/(q:ℝ)^2) := by
    push_cast [Nat.cast_sub (show 1≤ q by omega)]
    have hl : (0:ℝ)< (q:ℝ)-1 := by linarith
    have hq' : 0< (q:ℝ) := by linarith
    have H : (q:ℝ)≤ ((501:ℝ)/500)*((q:ℝ)-1) := by linarith
    have H' := mul_le_mul_of_nonneg_right H hq'.le
    field_simp [hq'.ne',hl.ne']
    nlinarith
  unfold weight
  calc
    _ ≤ (roots q:ℝ)*(((501:ℝ)/500)*((1:ℝ)/(q:ℝ)^2)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h2 (show 0≤ (roots q:ℝ) by positivity)
    _ = _ := by ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem tail_weight {s : Finset ℕ} {z : ℕ}
    (hs : ∀ q∈s, q.Prime ∧ 501≤ q ∧ q≤ z) :
    ∑ q∈s, weight q ≤ (14:ℝ)/10000 := by
  let A := s.filter (fun q => q%3≠2)
  let B := s.filter (fun q => ¬q%3≠2)
  have H (t : Finset ℕ) (r : ℕ) (ht : ∀ q∈t, q∈s ∧ q%6=r) :
      ∑ q∈t, (1:ℝ)/(q:ℝ)^2 ≤ 1/(501:ℝ)^2+1/(6*501) := by
    apply (A287299AnalyticFarProgressions.lower_progression_stats (z:=z) (r:=r) (by norm_num : (0:ℝ)< 501) ?_).2
    intro q hq
    have ⟨hq',hr⟩ := ht q hq
    exact ⟨by exact_mod_cast (hs q hq').2.1,(hs q hq').2.2,hr⟩
  have HA := H A 1 (by
    intro q hq
    have ⟨hp,hr⟩ := Finset.mem_filter.mp hq
    have ⟨hP,hq',_⟩ := hs q hp
    have h := A287299AnalyticFarWeighted.residue hP (by omega)
    exact ⟨hp,by omega⟩)
  have HB := H B 5 (by
    intro q hq
    have ⟨hp,hr⟩ := Finset.mem_filter.mp hq
    push Not at hr
    have ⟨hP,hq',_⟩ := hs q hp
    have h := A287299AnalyticFarWeighted.residue hP (by omega)
    exact ⟨hp,by omega⟩)
  have hA : ∑ q∈A, weight q ≤ (3*(501:ℝ)/500)*(1/(501:ℝ)^2+1/(6*501)) := by
    refine le_trans (Finset.sum_le_sum (s:=A) (g:=fun q : ℕ => (3*(501:ℝ)/500)*((1:ℝ)/(q:ℝ)^2)) ?_) ?_
    · intro q hq
      have ⟨hp,hr⟩ := Finset.mem_filter.mp hq
      have Hw := weight_recip (hs q hp).2.1
      simp only [roots,if_neg hr,Nat.cast_ofNat] at Hw
      exact Hw.trans_eq (by ring)
    · rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left HA (by norm_num)
  have hB : ∑ q∈B, weight q ≤ ((501:ℝ)/500)*(1/(501:ℝ)^2+1/(6*501)) := by
    refine le_trans (Finset.sum_le_sum (s:=B) (g:=fun q : ℕ => ((501:ℝ)/500)*((1:ℝ)/(q:ℝ)^2)) ?_) ?_
    · intro q hq
      have ⟨hp,hr⟩ := Finset.mem_filter.mp hq
      have hr' := not_not.mp hr
      simpa [roots,hr'] using weight_recip (hs q hp).2.1
    · rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left HB (by norm_num)
  rw [←Finset.sum_filter_add_sum_filter_not (p:=fun q => q%3≠2)]
  change (∑ q∈A, weight q)+(∑ q∈B, weight q)≤ _
  norm_num at hA hB ⊢
  linarith

end A287299AnalyticAP
end

section
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def midBin (a b : ℕ) : Finset ℕ := (Finset.Icc a b).filter Nat.Prime

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem finite_middle_bin {a b k : ℕ} (ha : 2≤ a)
    (hc : ∑ q∈midBin a b, rounded q ≤ k) :
    ∑ q∈midBin a b, weight q ≤ (k:ℝ)/10^8 := by
  calc
    _ ≤ ∑ q∈midBin a b, (rounded q:ℝ)/10^8 := by
      apply Finset.sum_le_sum
      intro q hq
      have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact weight_round (by omega)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,←Finset.sum_mul,←Nat.cast_sum]
      gcongr

end A287299AnalyticAP
end

section
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat
open A287299AnalyticAP

set_option maxHeartbeats 0 in
theorem prime_not_in_sieve {Z m p : ℕ} (hp : p.Prime) (hz : Z< p) :
    (Pnum Z m).Coprime p := by
  apply (hp.coprime_iff_not_dvd).mpr ?_ |>.symm
  intro hd
  have H := Nat.mem_primeFactors.mpr ⟨hp,hd,(Pnum_squarefree Z m).ne_zero⟩
  rw [Pnum_pf] at H
  have H' := (mem_sievingSet.mp H).1
  omega

set_option maxHeartbeats 0 in
theorem primeAP_sieve_transfer {x m a Z : ℕ} :
    ((ap x m a).card:ℝ) ≤
      (sieve x m a (Pnum Z m) (Pnum_squarefree Z m)).siftedSum+(Z:ℝ)+1 := by
  let G := (raw x m a).filter fun n => (Pnum Z m).Coprime n
  let D := Finset.Icc 1 Z
  have hsub : ap x m a ⊆ insert x (G∪D) := by
    intro p hp
    obtain ⟨hP,hprime,hmod⟩ := Finset.mem_filter.mp (show p∈ap x m a from hp)
    have hU := Finset.mem_range.mp hP
    by_cases h : p=x
    · simp [h]
    · apply Finset.mem_insert_of_mem
      by_cases hZ : p≤ Z
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hprime.one_lt.le.trans' (by decide),hZ⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨mem_raw.mpr ⟨by omega,hmod⟩,prime_not_in_sieve hprime (by omega)⟩)
  have hc : (ap x m a).card≤ G.card+Z+1 := by
    have H := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have H' : (G∪D).card≤ G.card+D.card := Finset.card_union_le _ _
    have HZ : D.card=Z := by simp [D,Nat.card_Icc]
    omega
  have H : ((ap x m a).card:ℝ)≤ (G.card:ℝ)+(Z:ℝ)+1 := by exact_mod_cast hc
  have hS : ((G.card:ℕ):ℝ)=(sieve x m a (Pnum Z m) (Pnum_squarefree Z m)).siftedSum := by
    change (G.card:ℝ) = ∑ d∈raw x m a, if (Pnum Z m).Coprime d then (1:ℝ) else 0
    rw [←Finset.sum_filter (s:=raw x m a) (fun d => (Pnum Z m).Coprime d) (fun _ => (1:ℝ))]
    change (G.card:ℝ) = ∑ _∈G, (1:ℝ)
    simp
  rw [hS] at H
  exact H

end A287299SieveAP
end

section
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat
open A287299AnalyticAP

set_option maxHeartbeats 0 in
theorem normalization_coprime_log12 {z : ℝ} (hz : 1≤ z) {q : ℕ} (hq : q.Prime)
    (h5 : 5≤ q) :
    (((12*q^2:ℕ).totient:ℝ)/(12*q^2:ℕ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ (12*q^2) := by
  let m := 4*q^2
  have hc : (3:ℕ).Coprime m := by
    have H := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega : 3≠q)
    exact (by decide : (3:ℕ).Coprime 4).mul_right (H.pow_right 2)
  have he : 12*q^2=m*3 := by unfold m; ring
  have hL := normalization_coprime_log hz hq (by omega)
  change (((m.totient:ℕ):ℝ)/(m:ℝ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ m at hL
  have hM := remove_prime_harmonic (Z:=⌊z⌋₊) Nat.prime_three hc
  norm_num at hM
  have hLB := mul_le_mul_of_nonneg_left hL (show 0≤ (2:ℝ)/3 by norm_num)
  rw [he,Nat.totient_mul hc.symm,show Nat.totient 3=2 by decide]
  push_cast
  have hcoef : ((m.totient:ℝ)*2)/((m:ℝ)*3) = ((2:ℝ)/3)*((m.totient:ℝ)/m) := by ring
  rw [hcoef]
  linarith

set_option maxHeartbeats 0 in
theorem normalization_coprime_log4 {z : ℝ} (hz : 1≤ z) :
    (((4:ℕ).totient:ℝ)/4)*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ 4 := by
  have hL : Real.log z≤ (harmonic ⌊z⌋₊:ℝ) := log_le_harmonic_floor z (by linarith)
  have H := remove_prime_harmonic (Z:=⌊z⌋₊) Nat.prime_two (show (2:ℕ).Coprime 1 by simp)
  rw [one_mul,coprime_harmonic_one] at H
  have he : coprimeHarmonic ⌊z⌋₊ 2=coprimeHarmonic ⌊z⌋₊ 4 := by
    unfold coprimeHarmonic coprimeRange
    have H' : (Finset.Icc 1 ⌊z⌋₊).filter (fun i => i.Coprime 2) =
        (Finset.Icc 1 ⌊z⌋₊).filter (fun i => i.Coprime 4) := by
      apply Finset.filter_congr
      intro i _
      change i.Coprime 2 ↔ i.Coprime (2^2)
      exact (Nat.coprime_pow_right_iff (by decide : 0< 2) i 2).symm
    rw [H']
  rw [show Nat.totient 4=2 by decide]
  norm_num at H ⊢
  linarith

set_option maxHeartbeats 0 in
theorem primeAP_of_harmonic_log {x m a : ℕ} {z : ℝ} (hz : 1< z) (hm : 0< m)
    (hlower : (((m.totient:ℕ):ℝ)/(m:ℝ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m a).card:ℝ) ≤
      (x:ℝ)/(((m.totient:ℕ):ℝ)*Real.log z)+z^2+z+1 := by
  have hφ : 0< m.totient := Nat.totient_pos.mpr hm
  have hφR : (0:ℝ)< m.totient := by exact_mod_cast hφ
  have hmr : (0:ℝ)< m := by exact_mod_cast hm
  have hL : 0< Real.log z := Real.log_pos hz
  have hz0 : 0≤ z := by linarith
  by_cases ha : a< m
  · let Z := ⌊z⌋₊
    let s := sieve x m a (Pnum Z m) (Pnum_squarefree Z m)
    have hZ : 1≤ Z := (Nat.le_floor_iff hz0).mpr (by norm_num; linarith)
    have hR : ∀ d, d∣s.prodPrimes → |s.rem d|≤1 :=
      fun d hd => sieve_rem (Pnum_squarefree Z m) hm ha (Pnum_coprime Z m) hd
    have hS := optimal_sieve hZ hR
    have hN : ((m.totient:ℝ)/(m:ℝ))*Real.log z≤ normalization s Z :=
      hlower.trans coprime_harmonic_le_normalization
    have hMain : s.totalMass/normalization s Z ≤ (x:ℝ)/((m.totient:ℝ)*Real.log z) := by
      change ((x:ℝ)/m)/normalization s Z ≤ _
      have H := div_le_div_of_nonneg_left (show 0≤ (x:ℝ)/m by positivity)
        (show 0< ((m.totient:ℝ)/(m:ℝ))*Real.log z by positivity) hN
      refine H.trans_eq ?_
      field_simp
    have hT := primeAP_sieve_transfer (x:=x) (m:=m) (a:=a) (Z:=Z)
    change ((ap x m a).card:ℝ)≤ s.siftedSum+(Z:ℝ)+1 at hT
    have hP : (Z:ℝ)≤ z := Nat.floor_le hz0
    have hP2 : (Z:ℝ)^2≤ z^2 := by gcongr
    linarith
  · have H : ap x m a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2.2
      have hk := Nat.mod_lt p hm
      omega
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity

end A287299SieveAP
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
def tag (n : ℕ) : ℕ := if n%9=1 then 11 else 7
set_option maxHeartbeats 0 in
theorem tag_choices (n : ℕ) : tag n=7 ∨ tag n=11 := by unfold tag; split <;> simp
set_option maxHeartbeats 0 in
theorem tag_mod_four (n : ℕ) : tag n%4=3 := by unfold tag; split <;> decide

set_option maxHeartbeats 0 in
def lane (n x : ℕ) : Finset ℕ := ap x 12 (tag n)

set_option maxHeartbeats 0 in
theorem lane_sub_bases {n x : ℕ} (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    lane n x ⊆ bases n := by
  rw [bases_ap hl hu]
  intro p hp
  obtain ⟨hl',hP,h12⟩ := Finset.mem_filter.mp (show p∈ap x 12 (tag n) from hp)
  have he := Nat.mod_mod_of_dvd p (show (4:ℕ)∣12 by decide)
  change p%12%4=p%4 at he
  rw [h12,tag_mod_four] at he
  exact Finset.mem_filter.mpr ⟨hl',hP,he.symm⟩

set_option maxHeartbeats 0 in
theorem cube_mod_nine_lane {n p : ℕ} (hp : p%12=tag n) :
    p^3%9≠n%9 := by
  have H := Nat.mod_mod_of_dvd p (show (3:ℕ)∣12 by decide)
  have J := Nat.mod_mod_of_dvd p (show (3:ℕ)∣9 by decide)
  change p%12%3=p%3 at H
  change p%9%3=p%3 at J
  have E : p^3%9=(p%9)^3%9 := by simp [Nat.pow_mod]
  have hr : p%9< 9 := Nat.mod_lt p (by decide)
  generalize p%9=r at J E hr
  have H' : (n%9=1 ∧ p%3=2) ∨ (n%9≠1 ∧ p%3=1) := by
    rw [hp] at H
    unfold tag at H
    split at H <;> omega
  interval_cases r <;> norm_num at J E H' ⊢ <;> omega

set_option maxHeartbeats 0 in
theorem lane_q3_never {n x p : ℕ} (hm : n%4=1) (hl : x^3+3≤ n)
    (hu : n≤ (x+1)^3+2) (hp : p∈lane n x) :
    ¬(3:ℕ)^2∣(n-p^3)/2 := by
  intro hv
  have hh := (Finset.mem_filter.mp ((lane_sub_bases hl hu) hp)).2
  have hm4 : p^3%4=3 := Nat.ModEq.pow 3 (show p≡3 [MOD 4] from hh.2.1)
  have hE : n-p^3=2*((n-p^3)/2) := by omega
  have hD : 3^2∣n-p^3 := by rw [hE]; exact dvd_mul_of_dvd_right hv 2
  have hf := (Nat.modEq_iff_dvd' (show p^3≤ n by omega)).mpr hD
  have ht := (Finset.mem_filter.mp (show p∈ap x 12 (tag n) from hp)).2.2
  exact cube_mod_nine_lane ht hf

set_option maxHeartbeats 0 in
def taggedClasses (n q : ℕ) : Finset ℕ :=
  (Finset.range (12*q^2)).filter fun a => a%12=tag n ∧ a^3%q^2=n%q^2

set_option maxHeartbeats 0 in
theorem q_coprime_twelve {q : ℕ} (hq : q.Prime) (hq5 : 5≤ q) : (12:ℕ).Coprime (q^2) := by
  have h3 := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega : 3≠q)
  have h4 := A287299AnalyticAP.coprime4 hq (by omega)
  simpa only [show (12:ℕ)=4*3 by decide] using h4.mul_left (h3.pow_right 2)

set_option maxHeartbeats 0 in
theorem tagged_classes_cap {n q : ℕ} (hq : q.Prime) (hq5 : 5≤ q) (hn : ¬q∣n) :
    (taggedClasses n q).card≤ roots q := by
  let f := fun a : ℕ => a%(4*q^2)
  have hc : (taggedClasses n q).card≤ (classes q n).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      obtain ⟨_,h12,hqR⟩ := Finset.mem_filter.mp (show a∈taggedClasses n q from ha)
      have hd : 0< 4*q^2 := by have H := hq.pos; positivity
      have hmod : a%12%4 = a%4 := Nat.mod_mod_of_dvd a (by decide : 4∣12)
      rw [h12,tag_mod_four] at hmod
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),?_,?_⟩
      · have he := Nat.mod_mod_of_dvd a (dvd_mul_right 4 (q^2))
        exact he.trans hmod.symm
      · have he : a%(4*q^2) ≡ a [MOD q^2] := Nat.mod_mod_of_dvd a (dvd_mul_left (q^2) 4)
        exact (he.pow 3).trans hqR
    · intro a ha b hb he
      obtain ⟨ha',ha12,_⟩ := Finset.mem_filter.mp (show a∈taggedClasses n q from ha)
      obtain ⟨hb',hb12,_⟩ := Finset.mem_filter.mp (show b∈taggedClasses n q from hb)
      have h₁ : a≡b [MOD 12] := ha12.trans hb12.symm
      have h₂ : a≡b [MOD q^2] := (show a≡b [MOD 4*q^2] from he).of_dvd (dvd_mul_left (q^2) 4)
      have H := (Nat.modEq_and_modEq_iff_modEq_mul (q_coprime_twelve hq hq5)).mp ⟨h₁,h₂⟩
      change a%(12*q^2)=b%(12*q^2) at H
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha'),Nat.mod_eq_of_lt (Finset.mem_range.mp hb')] at H
  exact hc.trans (A287299AnalyticAP.classes_large hq hq5 hn)

set_option maxHeartbeats 0 in
def laneFiber (n x q : ℕ) : Finset ℕ := (lane n x).filter fun p => q^2∣(n-p^3)/2

set_option maxHeartbeats 0 in
theorem lane_fiber_cover {n x q : ℕ} (hq : 0< q) (hm : n%4=1) (hl : x^3+3≤ n)
    (hu : n≤ (x+1)^3+2) :
    laneFiber n x q ⊆ (taggedClasses n q).biUnion (ap x (12*q^2)) := by
  intro p hp
  obtain ⟨hL,hD⟩ := Finset.mem_filter.mp hp
  have hb := (lane_sub_bases hl hu) hL
  have ⟨hpr,h4,hw⟩ := (Finset.mem_filter.mp hb).2
  have hp4 : p^3%4=3 := Nat.ModEq.pow 3 (show p≡3 [MOD 4] from h4)
  have hE : n-p^3=2*((n-p^3)/2) := by omega
  have hD' : q^2∣n-p^3 := by rw [hE]; exact dvd_mul_of_dvd_right hD 2
  have hroot := (Nat.modEq_iff_dvd' (show p^3≤ n by omega)).mpr hD'
  have ⟨hX,_,hTag⟩ := Finset.mem_filter.mp (show p∈ap x 12 (tag n) from hL)
  have hM : 0< 12*q^2 := by positivity
  refine Finset.mem_biUnion.mpr ⟨p%(12*q^2),Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),?_,?_⟩,Finset.mem_filter.mpr ⟨hX,hpr,rfl⟩⟩
  · exact (Nat.mod_mod_of_dvd p (dvd_mul_right 12 (q^2))).trans hTag
  · have H : p%(12*q^2) ≡ p [MOD q^2] := Nat.mod_mod_of_dvd p (dvd_mul_left (q^2) 12)
    exact (H.pow 3).trans hroot

set_option maxHeartbeats 0 in
theorem lane_fiber_bound {n x q : ℕ} {R : ℝ} (hq : q.Prime) (hq5 : 5≤ q)
    (hn : ¬q∣n) (hm : n%4=1) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2)
    (hR : 0≤ R) (hc : ∀ a, ((ap x (12*q^2) a).card:ℝ)≤ R) :
    ((laneFiber n x q).card:ℝ)≤ (roots q:ℝ)*R := by
  have hC := (Finset.card_le_card (lane_fiber_cover hq.pos hm hl hu)).trans Finset.card_biUnion_le
  have hC' : ((laneFiber n x q).card:ℝ) ≤
      ∑ a∈taggedClasses n q, ((ap x (12*q^2) a).card:ℝ) := by exact_mod_cast hC
  calc
    _ ≤ _ := hC'
    _ ≤ ∑ _∈taggedClasses n q, R := Finset.sum_le_sum (fun a _ => hc a)
    _ = ((taggedClasses n q).card:ℝ)*R := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast tagged_classes_cap hq hq5 hn) hR

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def scale12 (x : ℕ) : ℝ := scale x/2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem log11_lo {x : ℕ} (hx : 10^11≤ x) : ((253:ℝ)/10) ≤ Real.log x := by
  have H := Real.log_le_log (x:=(10:ℝ)^11) (by positivity) (show (10:ℝ)^11≤ x by exact_mod_cast hx)
  rw [Real.log_pow,Real.log_ten_eq] at H
  norm_num at H
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem log11_hi : Real.log ((10:ℝ)^11) ≤ 26 := by
  rw [Real.log_pow,Real.log_ten_eq]
  norm_num
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def taggedQ (n x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter fun q => q.Prime ∧ 5≤ q ∧ ¬q∣n ∧ q^3≤ x

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mem_taggedQ {n x q : ℕ} (h : q∈taggedQ n x) :
    q.Prime ∧ 5≤ q ∧ ¬q∣n ∧ q^3≤ x := by
  classical
  exact (Finset.mem_filter.mp h).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def decay12 (q : ℕ) : ℝ :=
  if q≤ 7 then (725:ℝ)/1000 else
  if q≤ 19 then (643:ℝ)/1000 else
  if q≤ 43 then (588:ℝ)/1000 else
  if q≤ 100 then (533:ℝ)/1000 else
  if q≤ 200 then (478:ℝ)/1000 else
  if q≤ 500 then (396:ℝ)/1000 else (234:ℝ)/1000

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem decay12_pos (q : ℕ) : 0< decay12 q := by
  unfold decay12
  repeat' split <;> norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem bin_log_bound {x q b k : ℕ} (hx : 10^11≤ x) (hq : 0< q) (hb : q≤ b)
    (hPow : 12*b^2≤ 2^k) {R : ℝ} (hR : R≤ 1)
    (hClose : (k:ℝ)*((694:ℝ)/1000)≤ (1-R)*((253:ℝ)/10)) :
    R*Real.log x ≤ Real.log ((x:ℝ)/(12*q^2:ℕ)) := by
  have hxR : 0< (x:ℝ) := by exact_mod_cast (show 0< x by omega)
  have hqR : (0:ℝ)< q := by exact_mod_cast hq
  have hh : (12*q^2:ℕ)≤ 2^k := (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hb 2)).trans hPow
  have hLog := Real.log_le_log (show 0< ((12*q^2:ℕ):ℝ) by positivity)
    (show ((12*q^2:ℕ):ℝ)≤ (2:ℝ)^k by exact_mod_cast hh)
  rw [Real.log_pow] at hLog
  have hTwo := mul_le_mul_of_nonneg_left (show Real.log 2≤ (694:ℝ)/1000 by linarith [Real.log_two_lt_d9])
    (show 0≤ (k:ℝ) by positivity)
  have H := mul_le_mul_of_nonneg_left (log11_lo hx) (show 0≤ 1-R by linarith)
  rw [Real.log_div hxR.ne' (by positivity : ((12*q^2:ℕ):ℝ)≠0)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tail_log_bound {x q : ℕ} (hx : 10^11≤ x) (hq : 0< q) (hc : q^3≤ x) :
    ((234:ℝ)/1000)*Real.log x ≤ Real.log ((x:ℝ)/(12*q^2:ℕ)) := by
  have H := log11_lo hx
  have hxR : 0< (x:ℝ) := by exact_mod_cast (show 0< x by omega)
  have hqR : (0:ℝ)< q := by exact_mod_cast hq
  have hh := Real.log_le_log (by positivity : (0:ℝ)< (q:ℝ)^3)
    (show (q:ℝ)^3≤ x by exact_mod_cast hc)
  rw [Real.log_pow] at hh
  push_cast at hh ⊢
  rw [Real.log_div hxR.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h12 : Real.log 12 < (2486:ℝ)/1000 := by
    rw [show (12:ℝ)=3*2^2 by norm_num,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem log_decay12 {x q : ℕ} (hx : 10^11≤ x) (hq : 0< q) (hc : q^3≤ x) :
    decay12 q*Real.log x ≤ Real.log ((x:ℝ)/(12*q^2:ℕ)) := by
  unfold decay12
  split
  · exact bin_log_bound hx hq ‹q≤ 7› (k:=10) (by decide) (by norm_num) (by norm_num)
  · split
    · exact bin_log_bound hx hq ‹q≤ 19› (k:=13) (by decide) (by norm_num) (by norm_num)
    · split
      · exact bin_log_bound hx hq ‹q≤ 43› (k:=15) (by decide) (by norm_num) (by norm_num)
      · split
        · exact bin_log_bound hx hq ‹q≤ 100› (k:=17) (by decide) (by norm_num) (by norm_num)
        · split
          · exact bin_log_bound hx hq ‹q≤ 200› (k:=19) (by decide) (by norm_num) (by norm_num)
          · split
            · exact bin_log_bound hx hq ‹q≤ 500› (k:=22) (by decide) (by norm_num) (by norm_num)
            · exact tail_log_bound hx hq hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weight12_bin0 : ∑ q∈midBin 5 7, weight q ≤ (12143000:ℝ)/10^8 :=
  finite_middle_bin (a:=5) (b:=7) (k:=12143000) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weight12_bin1 : ∑ q∈midBin 8 19, weight q ≤ (4077100:ℝ)/10^8 :=
  finite_middle_bin (a:=8) (b:=19) (k:=4077100) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weight12_bin2 : ∑ q∈midBin 20 43, weight q ≤ (1095700:ℝ)/10^8 :=
  finite_middle_bin (a:=20) (b:=43) (k:=1095700) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weight12_bin3 : ∑ q∈midBin 44 100, weight q ≤ (447200:ℝ)/10^8 :=
  finite_middle_bin (a:=44) (b:=100) (k:=447200) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weight12_bin4 : ∑ q∈midBin 101 200, weight q ≤ (208100:ℝ)/10^8 :=
  finite_middle_bin (a:=101) (b:=200) (k:=208100) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem weight12_bin5 : ∑ q∈midBin 201 500, weight q ≤ (94400:ℝ)/10^8 :=
  finite_middle_bin (a:=201) (b:=500) (k:=94400) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tagged_weight_log {n x : ℕ} :
    ∑ q∈taggedQ n x, (((5:ℝ)/2)/decay12 q)*weight q ≤ (68:ℝ)/100 := by
  classical
  let Q := taggedQ n x
  let A0 := Q.filter (fun q => 5≤ q ∧ q≤ 7)
  have hs0 : A0⊆midBin 5 7 := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H.2,(mem_taggedQ H.1).1⟩
  have hW0 := (Finset.sum_le_sum_of_subset_of_nonneg hs0 (f:=weight) (by intros; unfold weight; positivity)).trans weight12_bin0
  let A1 := Q.filter (fun q => 8≤ q ∧ q≤ 19)
  have hs1 : A1⊆midBin 8 19 := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H.2,(mem_taggedQ H.1).1⟩
  have hW1 := (Finset.sum_le_sum_of_subset_of_nonneg hs1 (f:=weight) (by intros; unfold weight; positivity)).trans weight12_bin1
  let A2 := Q.filter (fun q => 20≤ q ∧ q≤ 43)
  have hs2 : A2⊆midBin 20 43 := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H.2,(mem_taggedQ H.1).1⟩
  have hW2 := (Finset.sum_le_sum_of_subset_of_nonneg hs2 (f:=weight) (by intros; unfold weight; positivity)).trans weight12_bin2
  let A3 := Q.filter (fun q => 44≤ q ∧ q≤ 100)
  have hs3 : A3⊆midBin 44 100 := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H.2,(mem_taggedQ H.1).1⟩
  have hW3 := (Finset.sum_le_sum_of_subset_of_nonneg hs3 (f:=weight) (by intros; unfold weight; positivity)).trans weight12_bin3
  let A4 := Q.filter (fun q => 101≤ q ∧ q≤ 200)
  have hs4 : A4⊆midBin 101 200 := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H.2,(mem_taggedQ H.1).1⟩
  have hW4 := (Finset.sum_le_sum_of_subset_of_nonneg hs4 (f:=weight) (by intros; unfold weight; positivity)).trans weight12_bin4
  let A5 := Q.filter (fun q => 201≤ q ∧ q≤ 500)
  have hs5 : A5⊆midBin 201 500 := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H.2,(mem_taggedQ H.1).1⟩
  have hW5 := (Finset.sum_le_sum_of_subset_of_nonneg hs5 (f:=weight) (by intros; unfold weight; positivity)).trans weight12_bin5
  let A6 := Q.filter (fun q => 500< q)
  have hW6 := tail_weight (s:=A6) (z:=x) (by
    intro q hq
    have H := (Finset.mem_filter.mp hq).1
    have H' := (Finset.mem_filter.mp hq).2
    have hqX := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans (mem_taggedQ H).2.2.2
    exact ⟨(mem_taggedQ H).1,by omega,hqX⟩)
  have hf : (∑ q∈Q, (((5:ℝ)/2)/decay12 q)*weight q) =
      (((5:ℝ)/2)/((725:ℝ)/1000))*(∑ q∈A0,weight q) +
      (((5:ℝ)/2)/((643:ℝ)/1000))*(∑ q∈A1,weight q) +
      (((5:ℝ)/2)/((588:ℝ)/1000))*(∑ q∈A2,weight q) +
      (((5:ℝ)/2)/((533:ℝ)/1000))*(∑ q∈A3,weight q) +
      (((5:ℝ)/2)/((478:ℝ)/1000))*(∑ q∈A4,weight q) +
      (((5:ℝ)/2)/((396:ℝ)/1000))*(∑ q∈A5,weight q) +
      (((5:ℝ)/2)/((234:ℝ)/1000))*(∑ q∈A6,weight q) := by
    simp only [A0,A1,A2,A3,A4,A5,A6,Finset.mul_sum,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hMin := (mem_taggedQ hq).2.1
    unfold decay12
    by_cases h0 : q≤ 7
    · simp [h0,show 5≤ q by omega,show ¬(8≤ q ∧ q≤ 19) by omega,show ¬(20≤ q ∧ q≤ 43) by omega,show ¬(44≤ q ∧ q≤ 100) by omega,show ¬(101≤ q ∧ q≤ 200) by omega,show ¬(201≤ q ∧ q≤ 500) by omega,show ¬500< q by omega]
    · by_cases h1 : q≤ 19
      · simp [h0,h1,show 8≤ q by omega,show ¬(5≤ q ∧ q≤ 7) by omega,show ¬(20≤ q ∧ q≤ 43) by omega,show ¬(44≤ q ∧ q≤ 100) by omega,show ¬(101≤ q ∧ q≤ 200) by omega,show ¬(201≤ q ∧ q≤ 500) by omega,show ¬500< q by omega]
      · by_cases h2 : q≤ 43
        · simp [h0,h1,h2,show 20≤ q by omega,show ¬(5≤ q ∧ q≤ 7) by omega,show ¬(8≤ q ∧ q≤ 19) by omega,show ¬(44≤ q ∧ q≤ 100) by omega,show ¬(101≤ q ∧ q≤ 200) by omega,show ¬(201≤ q ∧ q≤ 500) by omega,show ¬500< q by omega]
        · by_cases h3 : q≤ 100
          · simp [h0,h1,h2,h3,show 44≤ q by omega,show ¬(5≤ q ∧ q≤ 7) by omega,show ¬(8≤ q ∧ q≤ 19) by omega,show ¬(20≤ q ∧ q≤ 43) by omega,show ¬(101≤ q ∧ q≤ 200) by omega,show ¬(201≤ q ∧ q≤ 500) by omega,show ¬500< q by omega]
          · by_cases h4 : q≤ 200
            · simp [h0,h1,h2,h3,h4,show 101≤ q by omega,show ¬(5≤ q ∧ q≤ 7) by omega,show ¬(8≤ q ∧ q≤ 19) by omega,show ¬(20≤ q ∧ q≤ 43) by omega,show ¬(44≤ q ∧ q≤ 100) by omega,show ¬(201≤ q ∧ q≤ 500) by omega,show ¬500< q by omega]
            · by_cases h5 : q≤ 500
              · simp [h0,h1,h2,h3,h4,h5,show 201≤ q by omega,show ¬(5≤ q ∧ q≤ 7) by omega,show ¬(8≤ q ∧ q≤ 19) by omega,show ¬(20≤ q ∧ q≤ 43) by omega,show ¬(44≤ q ∧ q≤ 100) by omega,show ¬(101≤ q ∧ q≤ 200) by omega,show ¬500< q by omega]
              · simp [h0,h1,h2,h3,h4,h5,show 500< q by omega]
  change (∑ q∈Q, (((5:ℝ)/2)/decay12 q)*weight q)≤ _
  rw [hf]
  linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def fifth (x : ℝ) : ℝ := x^((1:ℝ)/5)

set_option maxHeartbeats 0 in
theorem fifth_nonneg {x : ℝ} (hx : 0≤ x) : 0≤ fifth x := Real.rpow_nonneg hx _
set_option maxHeartbeats 0 in
theorem fifth_pos {x : ℝ} (hx : 0< x) : 0< fifth x := Real.rpow_pos_of_pos hx _

set_option maxHeartbeats 0 in
theorem fifth_pow {x : ℝ} (hx : 0≤ x) : (fifth x)^5=x := by
  unfold fifth
  rw [←Real.rpow_mul_natCast hx]
  norm_num

set_option maxHeartbeats 0 in
theorem fifth_mul {x y : ℝ} (hx : 0≤ x) (hy : 0≤ y) : fifth (x*y)=fifth x*fifth y :=
  Real.mul_rpow hx hy

set_option maxHeartbeats 0 in
theorem fifth_div {x y : ℝ} (hx : 0≤ x) (hy : 0≤ y) : fifth (x/y)=fifth x/fifth y :=
  Real.div_rpow hx hy _

set_option maxHeartbeats 0 in
theorem fifth_lower {x c : ℝ} (hx : 0≤ x) (h : c^5≤ x) : c≤ fifth x := by
  by_contra! H
  exact (not_lt_of_ge h) ((fifth_pow hx) ▸ pow_lt_pow_left₀ H (fifth_nonneg hx) (by decide : 5≠0))

set_option maxHeartbeats 0 in
theorem log_le_fifth {x : ℕ} (hx : 10^11≤ x) :
    Real.log x ≤ ((26:ℝ)/150)*fifth x := by
  let A : ℝ := (10:ℝ)^11
  let r := fifth ((x:ℝ)/A)
  have hA : 0< A := by norm_num [A]
  have hX : A≤ (x:ℝ) := by unfold A; exact_mod_cast hx
  have hx0 : 0< (x:ℝ) := lt_of_lt_of_le hA hX
  have hR0 : (1:ℝ)≤ (x:ℝ)/A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hX)
  have hR : 1≤ r := fifth_lower (by positivity) (by simpa only [one_pow] using hR0)
  have hr0 : 0< r := by linarith
  have hr5 : r^5=(x:ℝ)/A := fifth_pow (by positivity)
  have hE : (x:ℝ)=A*r^5 := by
    have H := (eq_div_iff hA.ne').mp hr5
    linarith [mul_comm (r^5) A]
  have hLog : Real.log x=Real.log A+5*Real.log r := by
    conv_lhs => rw [hE]
    rw [Real.log_mul hA.ne' (by positivity),Real.log_pow r 5]
    norm_num
  have hAlog : Real.log A≤ 26 := log11_hi
  have hlow : (150:ℝ)≤ fifth A := fifth_lower hA.le (by norm_num [A])
  have hmul := mul_le_mul_of_nonneg_right hlow hr0.le
  have hFr : fifth x = fifth A*r := by
    have hh : r = fifth (x:ℝ)/fifth A := fifth_div hx0.le hA.le
    rw [hh]
    have ha := (fifth_pos hA).ne'
    field_simp
  have HR := Real.log_le_sub_one_of_pos hr0
  linarith

set_option maxHeartbeats 0 in
theorem scale11_ge1000 {x : ℕ} (hx : 10^11≤ x) : 1000≤ scale x := by
  have hX : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  let r := fifth (x:ℝ)
  have Hx : (10:ℝ)^11≤ (x:ℝ) := by exact_mod_cast hx
  have hR : 150≤ r := fifth_lower hX.le (by norm_num at Hx ⊢; linarith)
  have hR0 : 0≤ r := by linarith
  have hp5 : r^5=x := fifth_pow hX.le
  have hP : (150:ℝ)^4≤ r^4 := pow_le_pow_left₀ (by norm_num) hR 4
  have hE := mul_le_mul_of_nonneg_right hP hR0
  have hLog := log_le_fifth hx
  change Real.log x≤ ((26:ℝ)/150)*r at hLog
  unfold scale
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

set_option maxHeartbeats 0 in
theorem totient_twelve_sq {q : ℕ} (hq : q.Prime) (hq5 : 5≤ q) :
    (12*q^2:ℕ).totient=4*(q*(q-1)) := by
  have h3 := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega : 3≠q)
  have hh := (by decide : (3:ℕ).Coprime 4).mul_right (h3.pow_right 2)
  rw [show 12*q^2=3*(4*q^2) by ring,Nat.totient_mul hh,
    A287299AnalyticAP.totient_four_sq hq (by omega),show Nat.totient 3=2 by decide]
  ring

set_option maxHeartbeats 0 in
theorem primeAP_fifth {x m a : ℕ} (hm : 0< m) (hY : (250:ℝ)≤ (x:ℝ)/(m:ℝ))
    (hNorm : ∀ z : ℝ, 1≤ z → ((m.totient:ℝ)/(m:ℝ))*Real.log z ≤
      A287299SieveAP.coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m a).card:ℝ)≤
      ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log ((x:ℝ)/m))+
      ((8:ℝ)/7)*(fifth (x:ℝ))^4/(fifth (m:ℝ))^4+1 := by
  let y : ℝ := (x:ℝ)/(m:ℝ)
  let r : ℝ := fifth y
  let z : ℝ := r^2
  have hmR : 0< (m:ℝ) := by exact_mod_cast hm
  have hy : 0< y := by linarith
  have hr : 3≤ r := fifth_lower hy.le (by norm_num; linarith)
  have hr0 : 0< r := by linarith
  have hZ : 7≤ z := by unfold z; nlinarith
  have hZ0 : 0≤ z := by linarith
  have H := A287299SieveAP.primeAP_of_harmonic_log (x:=x) (m:=m) (a:=a) (z:=z)
    (by linarith) hm (hNorm z (by linarith))
  have hLog : Real.log z=((2:ℝ)/5)*Real.log y := by
    unfold z r fifth
    rw [Real.log_pow,Real.log_rpow hy]
    ring
  have hMain : (x:ℝ)/((m.totient:ℝ)*Real.log z) =
      ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log y) := by rw [hLog]; ring
  have hrE : r = fifth (x:ℝ)/fifth (m:ℝ) := fifth_div (by positivity) hmR.le
  have hE : z^2+z ≤ ((8:ℝ)/7)*(fifth (x:ℝ))^4/(fifth (m:ℝ))^4 := by
    have hmul := mul_le_mul_of_nonneg_right hZ hZ0
    have hA : z^2+z≤ ((8:ℝ)/7)*z^2 := by nlinarith
    refine hA.trans_eq ?_
    unfold z
    rw [hrE,div_pow]
    ring
  rw [hMain] at H
  change ((ap x m a).card:ℝ)≤
    ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log y)+
    ((8:ℝ)/7)*(fifth (x:ℝ))^4/(fifth (m:ℝ))^4+1
  linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def roundErrTable : Array ℕ := #[0,0,0,0,0,1043045,0,608833,0,0,0,295412,0,226124,0,0,0,147210,0,123211,0,0,0,90760,0,0,0,0,0,62636,0,56296,0,0,0,0,0,42417,0,0,0,35992,0,33351,0,0,0,28927,0,0,0,0,0,23868,0,0,0,0,0,20105,0,19061,0,0,0,0,0,16404,0,0,0,14951,0,14301,0,0,0,0,0,12603,0,0,0,11645,0,0,0,0,0,10415,0,0,0,0,0,0,0,9075,0,0,0,8507,0,8244,0,0,0,7757,0,7530,0,0,0,7108,0,0,0,0,0,0,0,0,0,0,0,0,0,5897,0,0,0,5611,0,0,0,0,0,5223,0,5104,0,0,0,0,0,0,0,0,0,4567,0,4470,0,0,0,0,0,4200,0,0,0,0,0,3956,0,0,0,3805,0,0,0,0,0,3596,0,0,0,0,0,3405,0,3345,0,0,0,0,0,0,0,0,0,3070,0,3019,0,0,0,2921,0,2875,0,0,0,0,0,0,0,0,0,0,0,2617,0,0,0,0,0,0,0,0,0,0,0,2396,0,0,0,2329,0,2296,0,0,0,2233,0,0,0,0,0,2144,0,2116,0,0,0,0,0,0,0,0,0,1983,0,0,0,0,0,1909,0,0,0,0,0,1840,0,0,0,0,0,1775,0,1754,0,0,0,0,0,1694,0,0,0,1655,0,1637,0,0,0,0,0,0,0,0,0,1548,0,0,0,0,0,0,0,0,0,0,0,0,0,1437,0,0,0,1407,0,1393,0,0,0,1365,0,0,0,0,0,0,0,0,0,0,0,0,0,1274,0,0,0,0,0,1238,0,0,0,0,0,0,0,0,0,1181,0,1170,0,0,0,1149,0,0,0,0,0,1119,0,0,0,0,0,0,0,1080,0,0,0,0,0,1052,0,0,0,0,0,1026,0,0,0,1009,0,0,0,0,0,984,0,0,0,0,0,0,0,952,0,0,0,937,0,0,0,0,0,0,0,908,0,0,0,0,0,0,0,0,0,874,0,867,0,0,0,0,0,0,0,0,0,835,0,829,0,0,0,0,0,811,0,0,0,799,0,0,0,0,0,782,0,0,0,0,0,0,0,760,0,0,0,750,0,745,0,0,0,735,0,0,0,0,0,0,0,0,0,0,0,705,0,0,0,0,0,0,0,687,0,0,0,678,0,0,0,0,0,0,0,661,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def roundErr (q : ℕ) : ℕ := roundErrTable[q]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem err_cert : ∀ q∈midBin 5 500, 10^40≤ (roundErr q)^5*(12*q^2)^4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem err_sum_cert : ∑ q∈midBin 5 500, roots q*roundErr q ≤ 6000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def errWeight (q : ℕ) : ℝ := (roots q:ℝ)/(fifth (12*(q:ℝ)^2))^4

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem err_le_round {q : ℕ} (hq : q∈midBin 5 500) :
    errWeight q≤ ((roots q*roundErr q:ℕ):ℝ)/10^8 := by
  have hq0 : 0< q := by have H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
  have hqR : (0:ℝ)< q := by exact_mod_cast hq0
  let m := (12:ℝ)*(q:ℝ)^2
  have hm : 0< m := by unfold m; positivity
  have hf := fifth_pow hm.le
  have hpow : ((fifth m)^4)^5=m^4 := by
    rw [←pow_mul,show 4*5=5*4 by decide,pow_mul,hf]
  have H := err_cert q hq
  have HR : (10:ℝ)^40≤ (roundErr q:ℝ)^5*m^4 := by
    unfold m
    exact_mod_cast H
  have hR : (10:ℝ)^8 ≤ (roundErr q:ℝ)*(fifth m)^4 := by
    by_contra! h
    have H' := pow_lt_pow_left₀ h (by positivity : 0≤ (roundErr q:ℝ)*(fifth m)^4) (by decide : 5≠0)
    rw [mul_pow,hpow,←pow_mul] at H'
    exact (not_lt_of_ge HR) H'
  have hQ : (1:ℝ)/(fifth m)^4≤ (roundErr q:ℝ)/10^8 :=
    (div_le_div_iff₀ (by have := fifth_pos hm; positivity) (by positivity)).mpr (by simpa using hR)
  have hF := mul_le_mul_of_nonneg_left hQ (show 0≤ (roots q:ℝ) by positivity)
  unfold errWeight
  push_cast
  change (roots q:ℝ)/(fifth m)^4 ≤ _
  calc
    _ = (roots q:ℝ)*((1:ℝ)/(fifth m)^4) := by ring
    _ ≤ _ := hF.trans_eq (by ring)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem error_weight_front {S : Finset ℕ} (hS : S⊆midBin 5 500) :
    ∑ q∈S, errWeight q≤ (6:ℝ)/100 := by
  have H : ((∑ q∈midBin 5 500, roots q*roundErr q:ℕ):ℝ)≤ 6000000 := by
    exact_mod_cast err_sum_cert
  calc
    _ ≤ ∑ q∈midBin 5 500, errWeight q :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (by intros; unfold errWeight; positivity)
    _ ≤ ∑ q∈midBin 5 500, ((roots q*roundErr q:ℕ):ℝ)/10^8 :=
      Finset.sum_le_sum (fun q hq => err_le_round hq)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,←Finset.sum_mul,←Nat.cast_sum]
      linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem err_weight_tail_point {q : ℕ} (hq : 501≤ q) :
    errWeight q≤ ((5:ℝ)/21) * (1/((q:ℝ)*Real.sqrt q)) := by
  let r := fifth (q:ℝ)
  let t := Real.sqrt (q:ℝ)
  have hqr : (0:ℝ)< q := by exact_mod_cast (show 0< q by omega)
  have hr0 : 0< r := fifth_pos hqr
  have ht0 : 0< t := Real.sqrt_pos_of_pos hqr
  have ht : t^2=q := Real.sq_sqrt hqr.le
  have hr : r^5=q := fifth_pow hqr.le
  have hqR : (501:ℝ)≤ q := by exact_mod_cast hq
  have hlow : ((9:ℝ)/5)^2≤ r := fifth_lower hqr.le (by norm_num; linarith)
  have hbase : 7≤ (fifth (12:ℝ))^4 := by
    have H := fifth_pow (show (0:ℝ)≤ 12 by norm_num)
    by_contra! h
    have T := pow_lt_pow_left₀ h (by positivity : 0≤ (fifth (12:ℝ))^4) (by decide : 5≠0)
    rw [←pow_mul,show 4*5=5*4 by decide,pow_mul,H] at T
    norm_num at T
  have hSq : (((9:ℝ)/5)*((q:ℝ)*t))^2≤ (r^8)^2 := by
    rw [mul_pow,mul_pow,ht,←hr]
    have H := mul_le_mul_of_nonneg_right hlow (show 0≤ r^15 by positivity)
    linarith [show (r^5)^2*r^5=r^15 by ring, show (r^8)^2=r*r^15 by ring]
  have hE : ((9:ℝ)/5)*((q:ℝ)*t)≤ r^8 := by
    by_contra! h
    exact (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (by positivity) (by decide : 2≠0))
  have hmul := mul_le_mul hbase hE
    (show 0≤ ((9:ℝ)/5)*((q:ℝ)*t) by positivity) (show 0≤ (fifth (12:ℝ))^4 by positivity)
  have hDen : 7*(((9:ℝ)/5)*((q:ℝ)*t))≤ (fifth (12*(q:ℝ)^2))^4 := by
    have hh : fifth ((q:ℝ)^2)=r*r := by rw [pow_two,fifth_mul hqr.le hqr.le]
    rw [fifth_mul (by norm_num : (0:ℝ)≤ 12) (sq_nonneg _),hh,mul_pow]
    rw [show (r*r)^4=r^8 by ring]
    exact hmul
  have hD : 0< 7*(((9:ℝ)/5)*((q:ℝ)*t)) := by positivity
  have hR : (roots q:ℝ)≤ 3 := by unfold roots; split <;> norm_num
  have hN : 0≤ (roots q:ℝ) := by positivity
  unfold errWeight
  calc
    _ ≤ (roots q:ℝ)/(7*(((9:ℝ)/5)*((q:ℝ)*t))) :=
      div_le_div_of_nonneg_left hN hD hDen
    _ ≤ 3/(7*(((9:ℝ)/5)*((q:ℝ)*t))) := div_le_div_of_nonneg_right hR hD.le
    _ = _ := by unfold t; ring

set_option maxHeartbeats 0 in
theorem recip_sqrt_telescoping {q : ℕ} (hq : 2≤ q) :
    1/((q:ℝ)*Real.sqrt q) ≤ 2/Real.sqrt ((q-1:ℕ):ℝ)-2/Real.sqrt q := by
  let a := Real.sqrt ((q-1:ℕ):ℝ)
  let b := Real.sqrt (q:ℝ)
  have hqR : (0:ℝ)< q := by exact_mod_cast (show 0< q by omega)
  have hSub : (0:ℝ)< ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0< q-1 by omega)
  have ha : 0< a := Real.sqrt_pos_of_pos hSub
  have hb : 0< b := Real.sqrt_pos_of_pos hqR
  have hAB : a≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q 1)
  have ha2 : a^2=(q:ℝ)-1 := by unfold a; rw [Real.sq_sqrt (by positivity),Nat.cast_sub (by omega : 1≤ q)]; norm_num
  have hb2 : b^2=(q:ℝ) := Real.sq_sqrt hqR.le
  have hDiff : (b-a)*(a+b)=1 := by nlinarith
  have hAB2 : a*(a+b)≤ 2*(q:ℝ) := by
    have H := mul_le_mul hAB (show a+b≤ 2*b by linarith) (show 0≤ a+b by linarith) hb.le
    nlinarith
  have hTot := mul_le_mul_of_nonneg_right hAB2 hb.le
  have hD : (0:ℝ)< a*b*(a+b) := by positivity
  have he : 2/a-2/b=2/(a*b*(a+b)) := by
    field_simp [ha.ne',hb.ne',show a+b≠0 by linarith]
    nlinarith
  change 1/((q:ℝ)*b)≤ 2/a-2/b
  rw [he]
  apply (div_le_div_iff₀ (by positivity) hD).mpr
  nlinarith

set_option maxHeartbeats 0 in
theorem recip_sqrt_full {S : Finset ℕ} {x : ℕ} (hS : ∀ q∈S,501≤ q ∧ q≤ x) :
    ∑ q∈S, (1:ℝ)/((q:ℝ)*Real.sqrt q) ≤ 1/11 := by
  let F : ℕ → ℝ := fun q => -((2:ℝ)/Real.sqrt ((q-1:ℕ):ℝ))
  by_cases h : 501≤ x
  · have hs : S⊆Finset.Ico 501 (x+1) := by
      intro q hq; obtain ⟨hl,hu⟩ := hS q hq; exact Finset.mem_Ico.mpr ⟨hl,by omega⟩
    calc
      _ ≤ ∑ q∈Finset.Ico 501 (x+1), (1:ℝ)/((q:ℝ)*Real.sqrt q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ ≤ ∑ q∈Finset.Ico 501 (x+1), (F (q+1)-F q) := by
        apply Finset.sum_le_sum
        intro q hq
        have hmin := (Finset.mem_Ico.mp hq).1
        unfold F
        rw [show (q+1)-1=q by omega]
        linarith [recip_sqrt_telescoping (q:=q) (by omega)]
      _ = F (x+1)-F 501 := Finset.sum_Ico_sub F (by omega)
      _ ≤ _ := by
        have hB : 22≤ Real.sqrt 500 := by
          exact Real.le_sqrt_of_sq_le (by norm_num)
        have hB' := (div_le_div_iff₀ (by positivity : 0< Real.sqrt (500:ℝ)) (by norm_num : (0:ℝ)< 11)).mpr
          (by linarith : (2:ℝ)*11≤ 1*Real.sqrt 500)
        have hF : F (x+1)≤ 0 := by unfold F; exact neg_nonpos.mpr (by positivity)
        have hE : F 501=-((2:ℝ)/Real.sqrt 500) := by norm_num [F]
        rw [hE,sub_neg_eq_add]
        linarith
  · have hh : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
      obtain ⟨h1,h2⟩ := hS q hq
      omega)
    rw [hh]
    norm_num

set_option maxHeartbeats 0 in
theorem error_weight_tail {S : Finset ℕ} {x : ℕ} (hS : ∀ q∈S,501≤ q ∧ q≤ x) :
    ∑ q∈S, errWeight q≤ (22:ℝ)/1000 := by
  calc
    _ ≤ ∑ q∈S, ((5:ℝ)/21)*(1/((q:ℝ)*Real.sqrt q)) :=
      Finset.sum_le_sum (fun q hq => err_weight_tail_point (hS q hq).1)
    _ = ((5:ℝ)/21)*(∑ q∈S, (1:ℝ)/((q:ℝ)*Real.sqrt q)) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith [recip_sqrt_full hS]

set_option maxHeartbeats 0 in
theorem tagged_err_weight {n x : ℕ} :
    ∑ q∈taggedQ n x, errWeight q≤ (82:ℝ)/1000 := by
  classical
  let Q := taggedQ n x
  let A := Q.filter (fun q => q≤ 500)
  let B := Q.filter (fun q => ¬q≤ 500)
  have hA := error_weight_front (S:=A) (by
    intro q hq
    have H := Finset.mem_filter.mp hq
    have hQ := mem_taggedQ H.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ.2.1,H.2⟩,hQ.1⟩)
  have hB := error_weight_tail (S:=B) (x:=x) (by
    intro q hq
    have H := Finset.mem_filter.mp hq
    have hX := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans (mem_taggedQ H.1).2.2.2
    exact ⟨by have := H.2; omega,hX⟩)
  have H := Finset.sum_filter_add_sum_filter_not (s:=Q) (p:=(·≤ 500)) (f:=errWeight)
  change (∑ q∈A,errWeight q)+(∑ q∈B,errWeight q)=(∑ q∈Q,errWeight q) at H
  change (∑ q∈Q,errWeight q)≤ _
  linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem fifth11_ge150 {x : ℕ} (hx : 10^11≤ x) : 150≤ fifth (x:ℝ) := by
  have HX : (10:ℝ)^11≤ (x:ℝ) := by exact_mod_cast hx
  exact fifth_lower (by positivity) (by norm_num at HX ⊢; linarith)

set_option maxHeartbeats 0 in
theorem scale12_formula (x : ℕ) : scale12 x=(x:ℝ)/(4*Real.log x) := by
  unfold scale12 scale
  ring

set_option maxHeartbeats 0 in
theorem tagged_roots_bound {n x : ℕ} (hx : 10^11≤ x) :
    ∑ q∈taggedQ n x, (roots q:ℝ) ≤ ((1:ℝ)/1000)*scale12 x := by
  let r := fifth (x:ℝ)
  have hr : 150≤ r := fifth11_ge150 hx
  have hr0 : 0≤ r := by linarith
  have hp5 : r^5=(x:ℝ) := fifth_pow (by positivity)
  have hp6 : r^5≤ r^6 := by
    have H := mul_le_mul_of_nonneg_right (show (1:ℝ)≤ r by linarith) (show 0≤ r^5 by positivity)
    nlinarith
  have hsub : taggedQ n x ⊆ Finset.Icc 1 ⌊r^2⌋₊ := by
    intro q hq
    have H := mem_taggedQ hq
    refine Finset.mem_Icc.mpr ⟨by omega,(Nat.le_floor_iff (sq_nonneg r)).mpr ?_⟩
    by_contra! h
    have hQ : (q:ℝ)^3≤ x := by exact_mod_cast H.2.2.2
    have H' := pow_lt_pow_left₀ h (sq_nonneg r) (by decide : 3≠0)
    rw [←pow_mul] at H'
    norm_num at H'
    linarith
  have hcard : ((taggedQ n x).card:ℝ)≤ r^2 := by
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Icc,add_tsub_cancel_right] at hh
    exact (by exact_mod_cast hh : ((taggedQ n x).card:ℝ)≤ (⌊r^2⌋₊:ℕ)).trans (Nat.floor_le (sq_nonneg r))
  have hsum : ∑ q∈taggedQ n x, (roots q:ℝ)≤ 3*r^2 := by
    calc
      _ ≤ ∑ _∈taggedQ n x, (3:ℝ) := Finset.sum_le_sum (by intro q _; unfold roots; split <;> norm_num)
      _ = 3*((taggedQ n x).card:ℝ) := by simp [mul_comm]
      _ ≤ _ := by linarith
  refine hsum.trans ?_
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hLL := log_le_fifth hx
  change Real.log x≤ ((26:ℝ)/150)*r at hLL
  rw [scale12_formula,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_right hLL (sq_nonneg r)
  have HR : (150:ℝ)^2≤ r^2 := pow_le_pow_left₀ (by norm_num) hr 2
  have HB := mul_le_mul_of_nonneg_right HR (show 0≤ r^3 by positivity)
  nlinarith [show r^2*r^3=r^5 by ring]

set_option maxHeartbeats 0 in
theorem mid_lane_loss {n x : ℕ} (hx : 10^11≤ x) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ∑ q∈taggedQ n x, ((laneFiber n x q).card:ℝ)≤ ((75:ℝ)/100)*scale12 x := by
  let Q := taggedQ n x
  let r := fifth (x:ℝ)
  have hR : 0< r := fifth_pos (by exact_mod_cast (show 0< x by omega))
  have hR5 : r^5=(x:ℝ) := fifth_pow (by positivity)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hU : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hOne {q : ℕ} (hq : q∈taggedQ n x) :
      ((laneFiber n x q).card:ℝ)≤
        scale12 x*((((5:ℝ)/2)/decay12 q)*weight q)+((8:ℝ)/7)*r^4*errWeight q+(roots q:ℝ) := by
    obtain ⟨hP,h5,hN,hc⟩ := mem_taggedQ hq
    have hqR : (0:ℝ)< q := by exact_mod_cast hP.pos
    have hqM : (0:ℝ)< ((12*q^2:ℕ):ℝ) := by positivity
    have hY : (250:ℝ)≤ (x:ℝ)/(12*q^2:ℕ) := by
      push_cast
      apply (le_div_iff₀ (by positivity)).mpr
      have hX : (10:ℝ)^11≤ x := by exact_mod_cast hx
      have hQ : (q:ℝ)^3≤ x := by exact_mod_cast hc
      by_cases h : (q:ℝ)≤ 3000
      · have H : (q:ℝ)^2≤ 3000^2 := pow_le_pow_left₀ hqR.le h 2
        norm_num at H
        have hXR : (100000000000:ℝ)≤ (x:ℝ) := by exact_mod_cast hx
        nlinarith
      · have H := mul_le_mul_of_nonneg_right (show (3000:ℝ)≤ q by linarith) (sq_nonneg (q:ℝ))
        nlinarith
    have hPos : 0< ((q*(q-1):ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hP.pos (by omega : 0< q-1)
    have hFifth := fifth_pos hqM
    have hdecay := decay12_pos q
    let E := ((8:ℝ)/7)*r^4/(fifth (12*q^2:ℕ))^4
    let M := ((((5:ℝ)/2)/decay12 q)*scale12 x)/((q*(q-1):ℕ):ℝ)
    have H0 : 0≤ M+E+1 := by unfold M E; positivity
    refine (lane_fiber_bound hP h5 hN hm hl hu H0 ?_).trans ?_
    · intro a
      have hp := primeAP_fifth (x:=x) (m:=12*q^2) (a:=a) (by positivity) hY
        (fun z hz => A287299SieveAP.normalization_coprime_log12 hz hP h5)
      have hd := log_decay12 hx hP.pos hc
      rw [totient_twelve_sq hP h5,Nat.cast_mul,Nat.cast_ofNat] at hp
      have hM := div_le_div_of_nonneg_left (show 0≤ ((5:ℝ)/2)*(x:ℝ) by positivity)
        (show 0< 4*((q*(q-1):ℕ):ℝ)*(decay12 q*Real.log x) by positivity)
        (mul_le_mul_of_nonneg_left hd (show 0≤ 4*((q*(q-1):ℕ):ℝ) by positivity))
      have he : ((5:ℝ)/2)*(x:ℝ)/(4*((q*(q-1):ℕ):ℝ)*(decay12 q*Real.log x)) = M := by
        unfold M
        rw [scale12_formula]
        ring
      rw [he] at hM
      change ((ap x (12*q^2) a).card:ℝ) ≤
        ((5:ℝ)/2)*(x:ℝ)/(4*((q*(q-1):ℕ):ℝ)*Real.log ((x:ℝ)/(12*q^2:ℕ)))+E+1 at hp
      linarith
    · unfold M E weight errWeight
      push_cast
      exact le_of_eq (by ring)
  have hW := mul_le_mul_of_nonneg_left (tagged_weight_log (n:=n) (x:=x)) hU
  have hE := mul_le_mul_of_nonneg_left (tagged_err_weight (n:=n) (x:=x))
    (show 0≤ ((8:ℝ)/7)*r^4 by positivity)
  have hEb : ((8:ℝ)/7)*r^4*((82:ℝ)/1000)≤ ((66:ℝ)/1000)*scale12 x := by
    rw [scale12_formula,show ((66:ℝ)/1000)*((x:ℝ)/(4*Real.log x)) = ((66:ℝ)/1000*(x:ℝ))/(4*Real.log x) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    have hLog := log_le_fifth hx
    change Real.log x≤ ((26:ℝ)/150)*r at hLog
    have H := mul_le_mul_of_nonneg_right hLog (show 0≤ r^4 by positivity)
    nlinarith [show r^4*r=r^5 by ring]
  have hRb := tagged_roots_bound (n:=n) hx
  change scale12 x*(∑ q∈Q, (((5:ℝ)/2)/decay12 q)*weight q)≤ _ at hW
  change ((8:ℝ)/7)*r^4*(∑ q∈Q,errWeight q)≤ _ at hE
  change (∑ q∈Q,(roots q:ℝ))≤ _ at hRb
  calc
    _ ≤ ∑ q∈Q, (scale12 x*((((5:ℝ)/2)/decay12 q)*weight q)+((8:ℝ)/7)*r^4*errWeight q+(roots q:ℝ)) :=
      Finset.sum_le_sum (fun q hq => hOne hq)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem tagged_total_base {n x : ℕ} (hx : 10^11≤ x) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ((bases n).card:ℝ)≤ 3*scale x := by
  rw [bases_ap hl hu]
  let r := fifth (x:ℝ)
  let y := (x:ℝ)/4
  have hr : 150≤ r := fifth11_ge150 hx
  have hr0 : 0≤ r := by linarith
  have hR : r^5=(x:ℝ) := fifth_pow (by positivity)
  have hX : (10:ℝ)^11≤ (x:ℝ) := by exact_mod_cast hx
  have hy : 250≤ y := by
    unfold y
    have hXR : (100000000000:ℝ)≤ (x:ℝ) := by exact_mod_cast hx
    linarith
  have H := primeAP_fifth (x:=x) (m:=4) (a:=3) (by decide) hy
    (fun z hz => A287299SieveAP.normalization_coprime_log4 hz)
  rw [show (4:ℕ).totient=2 by decide,Nat.cast_ofNat,Nat.cast_ofNat] at H
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hL0 := log11_lo hx
  have hL' := log_le_fifth hx
  change Real.log x≤ ((26:ℝ)/150)*r at hL'
  have hLog : ((94:ℝ)/100)*Real.log x≤ Real.log y := by
    unfold y
    rw [Real.log_div (by positivity) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hM : ((5:ℝ)/2)*(x:ℝ)/(2*Real.log y)≤ ((27:ℝ)/10)*scale x := by
    have HH := div_le_div_of_nonneg_left (show 0≤ ((5:ℝ)/2)*(x:ℝ) by positivity)
      (show 0< 2*(((94:ℝ)/100)*Real.log x) by positivity)
      (mul_le_mul_of_nonneg_left hLog (by norm_num : (0:ℝ)≤ 2))
    refine HH.trans ?_
    unfold scale
    rw [show ((27:ℝ)/10)*((x:ℝ)/(2*Real.log x)) = ((27:ℝ)/10*(x:ℝ))/(2*Real.log x) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (0:ℝ)≤ (x:ℝ)*Real.log x := mul_nonneg (by positivity) hL.le
    nlinarith
  have hf : 3≤ (fifth (4:ℝ))^4 := by
    have H4 := fifth_pow (show (0:ℝ)≤ 4 by norm_num)
    by_contra! h
    have HH := pow_lt_pow_left₀ h (by positivity : 0≤ (fifth (4:ℝ))^4) (by decide : 5≠0)
    rw [←pow_mul,show 4*5=5*4 by decide,pow_mul,H4] at HH
    norm_num at HH
  have hE : ((8:ℝ)/7)*r^4/(fifth (4:ℝ))^4 ≤ ((14:ℝ)/100)*scale x := by
    refine (div_le_div_of_nonneg_left (show 0≤ ((8:ℝ)/7)*r^4 by positivity)
      (show (0:ℝ)< 3 by norm_num) hf).trans ?_
    unfold scale
    rw [show ((14:ℝ)/100)*((x:ℝ)/(2*Real.log x)) = ((14:ℝ)/100*(x:ℝ))/(2*Real.log x) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    have HH := mul_le_mul_of_nonneg_right hL' (show 0≤ r^4 by positivity)
    nlinarith [show r^4*r=r^5 by ring]
  change ((ap x 4 3).card:ℝ) ≤ ((5:ℝ)/2)*(x:ℝ)/(2*Real.log y)+
    ((8:ℝ)/7)*r^4/(fifth (4:ℝ))^4+1 at H
  have hU := scale11_ge1000 hx
  linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem raw_primeAP_any {x m a : ℕ} (hm : 0< m) :
    ((ap x m a).card:ℝ)≤ (x:ℝ)/m+1 := by
  by_cases h : a< m
  · exact A287299SieveAP.card_primeAP_le_raw hm h
  · have H : ap x m a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2.2
      have hk := Nat.mod_lt p hm
      omega
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity

set_option maxHeartbeats 0 in
noncomputable def farQ (n x : ℕ) : Finset ℕ := A287299AnalyticFarScreen.qFar n x

set_option maxHeartbeats 0 in
theorem mem_farQ {n x q : ℕ} (hq : q∈farQ n x) :
    q.Prime ∧ q≠2 ∧ (q≤ 1009 ∨ q^6≤ n) ∧ far n x q := by
  classical
  exact (Finset.mem_filter.mp hq).2

set_option maxHeartbeats 0 in
theorem lane_far_bound {n x : ℕ} {y : ℝ} (hx : 10^6≤ x) (hy : 0< y) (hxy : (x:ℝ)=y^3)
    (hm : n%4=1) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ∑ q∈farQ n x, ((laneFiber n x q).card:ℝ)≤
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+
        (4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) := by
  let Q := farQ n x
  let z := ⌊((101:ℝ)/100)*Real.sqrt x⌋₊
  let A := Q.filter (fun q => q%3≠2)
  let B := Q.filter (fun q => ¬q%3≠2)
  have hZ : (z:ℝ)≤ ((101:ℝ)/100)*Real.sqrt x := Nat.floor_le (by positivity)
  have hA (q : ℕ) (hq : q∈Q) : q.Prime ∧ 5≤ q ∧ y≤ (q:ℝ) ∧ q≤ z := by
    obtain ⟨hp,_,hcut,hfar⟩ := mem_farQ hq
    have hyq : y≤ (q:ℝ) := by
      have hw : (x:ℝ) < (q:ℝ)^3 := by exact_mod_cast hfar.2.2
      by_contra! hh
      have hc : (q:ℝ)^3 ≤ y^3 := by gcongr
      linarith
    have hz := A287299AnalyticFarScreen.upper_q hx hu hcut
    exact ⟨hp,by have := hfar.2.1; omega,hyq,(Nat.le_floor_iff (by positivity : 0≤ ((101:ℝ)/100)*Real.sqrt x)).mpr hz⟩
  have ha := A287299AnalyticFarProgressions.lower_progression_stats
    (s:=A) (r:=1) (z:=z) hy (by
      intro q hq
      have H := Finset.mem_filter.mp hq
      obtain ⟨hp,h5,hyq,hqz⟩ := hA q H.1
      have hr := A287299AnalyticFarWeighted.residue hp h5
      exact ⟨hyq,hqz,by have := H.2; omega⟩)
  have hb := A287299AnalyticFarProgressions.lower_progression_stats
    (s:=B) (r:=5) (z:=z) hy (by
      intro q hq
      have H := Finset.mem_filter.mp hq
      obtain ⟨hp,h5,hyq,hqz⟩ := hA q H.1
      have hr := A287299AnalyticFarWeighted.residue hp h5
      exact ⟨hyq,hqz,by have := H.2; omega⟩)
  have hRoots : ∑ q∈Q, (roots q:ℝ) ≤ 4*((z:ℝ)/6+1) := by
    rw [←Finset.sum_filter_add_sum_filter_not (p:=(fun q => q%3≠2))]
    change (∑ q∈A,(roots q:ℝ))+(∑ q∈B,(roots q:ℝ))≤ _
    have h1 : (∑ q∈A,(roots q:ℝ)) = 3*(A.card:ℝ) := by
      calc
        _ = ∑ _∈A,(3:ℝ) := Finset.sum_congr rfl fun q hq => by
          simp [roots,(Finset.mem_filter.mp hq).2]
        _ = _ := by simp [mul_comm]
    have h2 : (∑ q∈B,(roots q:ℝ)) = (B.card:ℝ) := by
      calc
        _ = ∑ _∈B,(1:ℝ) := Finset.sum_congr rfl fun q hq => by
          have H := not_not.mp (Finset.mem_filter.mp hq).2
          simp [roots,H]
        _ = _ := by simp
    rw [h1,h2]
    linarith [ha.1,hb.1]
  have hInv : ∑ q∈Q, (roots q:ℝ)*(1/(q:ℝ)^2) ≤ 4*(1/y^2+1/(6*y)) := by
    rw [←Finset.sum_filter_add_sum_filter_not (p:=(fun q => q%3≠2))]
    change (∑ q∈A,(roots q:ℝ)*(1/(q:ℝ)^2))+(∑ q∈B,(roots q:ℝ)*(1/(q:ℝ)^2))≤ _
    have h1 : (∑ q∈A,(roots q:ℝ)*(1/(q:ℝ)^2)) = (3:ℝ)*(∑ q∈A,1/(q:ℝ)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => by simp [roots,(Finset.mem_filter.mp hq).2]
    have h2 : (∑ q∈B,(roots q:ℝ)*(1/(q:ℝ)^2)) = ∑ q∈B,1/(q:ℝ)^2 := by
      exact Finset.sum_congr rfl fun q hq => by simp [roots,not_not.mp (Finset.mem_filter.mp hq).2]
    rw [h1,h2]
    linarith [ha.2,hb.2]
  have hF {q : ℕ} (hq : q∈Q) : ((laneFiber n x q).card:ℝ) ≤
      ((x:ℝ)/12)*((roots q:ℝ)*(1/(q:ℝ)^2))+(roots q:ℝ) := by
    obtain ⟨hp,_,_,hfar⟩ := mem_farQ hq
    have hh := lane_fiber_bound hp (hA q hq).2.1 hfar.1 hm hl hu
      (show 0≤ (x:ℝ)/(12*q^2:ℕ)+1 by positivity)
      (fun a => raw_primeAP_any (x:=x) (m:=12*q^2) (a:=a) (by have := hp.pos; positivity))
    refine hh.trans_eq ?_
    push_cast
    ring
  calc
    _ ≤ ∑ q∈Q, (((x:ℝ)/12)*((roots q:ℝ)*(1/(q:ℝ)^2))+(roots q:ℝ)) :=
      Finset.sum_le_sum (fun q hq => hF hq)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      have hM := mul_le_mul_of_nonneg_left hInv (show 0≤ (x:ℝ)/12 by positivity)
      linarith

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem log_rpow_ratio_decreases {A X d : ℝ} (hA : 0< A) (hAX : A≤ X)
    (hd : 0< d) (hLd : 1≤ d*Real.log A) :
    Real.log X / X^d ≤ Real.log A / A^d := by
  let R := (X/A)^d
  have hX : 0< X := hA.trans_le hAX
  have hY : 0< X/A := by positivity
  have hRY : 1≤ X/A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hAX)
  have hR : 1≤ R := Real.one_le_rpow hRY hd.le
  have hR0 : 0< R := by linarith
  have hD : 0< A^d := Real.rpow_pos_of_pos hA d
  have hE : A*(X/A)=X := by field_simp
  have hXP : X^d=A^d*R := by
    conv_lhs => rw [←hE]
    exact Real.mul_rpow hA.le hY.le
  have hLL : Real.log X = Real.log A+Real.log (X/A) := by
    conv_lhs => rw [←hE]
    rw [Real.log_mul hA.ne' hY.ne']
  have hL : Real.log R=d*Real.log (X/A) := Real.log_rpow hY d
  have hLB := Real.log_le_sub_one_of_pos hR0
  have hF := mul_le_mul_of_nonneg_right hLd (show 0≤ R-1 by linarith)
  have H : d*Real.log X ≤ d*(Real.log A*R) := by nlinarith
  have hS : Real.log X ≤ Real.log A*R := le_of_mul_le_mul_left H hd
  rw [hXP]
  refine (div_le_div_of_nonneg_right hS (by positivity)).trans_eq ?_
  field_simp

set_option maxHeartbeats 0 in
theorem log_AP_ratio_decreases {A X m : ℝ} (hm : 1≤ m) (hA : m< A) (hAX : A≤ X) :
    Real.log X/Real.log (X/m) ≤ Real.log A/Real.log (A/m) := by
  have hm0 : 0< m := by linarith
  have hA0 : 0< A := by linarith
  have hX0 : 0< X := by linarith
  have hmA : 1< A/m := (lt_div_iff₀ hm0).mpr (by simpa only [one_mul] using hA)
  have hmX : 1< X/m := (lt_div_iff₀ hm0).mpr (by simpa only [one_mul] using hA.trans_le hAX)
  have hLA := Real.log_pos hmA
  have hLX := Real.log_pos hmX
  have hM := Real.log_nonneg hm
  have H := Real.log_le_log hA0 hAX
  have HH := mul_le_mul_of_nonneg_left H hM
  apply (div_le_div_iff₀ hLX hLA).mpr
  rw [Real.log_div hA0.ne' hm0.ne',Real.log_div hX0.ne' hm0.ne']
  nlinarith

set_option maxHeartbeats 0 in
theorem fifth_error_ratio_decreases {A X m : ℝ} (hm : 0< m) (hA : 0< A) (hAX : A≤ X)
    (hL : 5≤ Real.log A) {k : ℕ} (hk : k≤ 4) :
    Real.log X/X*(fifth (X/m))^k ≤ Real.log A/A*(fifth (A/m))^k := by
  let R := fifth (X/A)
  have hX0 : 0< X := hA.trans_le hAX
  have hY : 0< X/A := by positivity
  have hRY : 1≤ X/A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hAX)
  have hR : 1≤ R := fifth_lower hY.le (by simpa using hRY)
  have hR0 : 0< R := by linarith
  have hRp : R^5=X/A := fifth_pow hY.le
  have hE : X=A*R^5 := by rw [hRp]; field_simp
  have hLog : Real.log X=Real.log A+5*Real.log R := by
    conv_lhs => rw [hE]
    rw [Real.log_mul hA.ne' (by positivity),Real.log_pow R 5]
    norm_num
  have hll : Real.log X≤ Real.log A*R := by
    have H := Real.log_le_sub_one_of_pos hR0
    have HH := mul_le_mul_of_nonneg_right hL (show 0≤ R-1 by linarith)
    nlinarith
  have hp : fifth (X/m)=fifth (A/m)*R := by
    rw [show X/m=(A/m)*(X/A) by field_simp]
    exact fifth_mul (by positivity) hY.le
  have hRP : R^k≤ R^4 := pow_le_pow_right₀ hR hk
  have hRLogA : 0≤ Real.log A := by linarith
  have hLC : Real.log X*R^k ≤ Real.log A*R^5 := by
    have h1 := mul_le_mul_of_nonneg_right hll (show 0≤ R^k by positivity)
    have h2 := mul_le_mul_of_nonneg_left hRP (show 0≤ Real.log A*R by positivity)
    nlinarith [show (Real.log A*R)*R^4=Real.log A*R^5 by ring]
  rw [hp,mul_pow]
  calc
    _ = (Real.log X*R^k)/X*(fifth (A/m))^k := by ring
    _ ≤ (Real.log A*R^5)/X*(fifth (A/m))^k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLC hX0.le) (pow_nonneg (fifth_nonneg (by positivity)) _)
    _ = _ := by nth_rw 1 [hE]; field_simp

set_option maxHeartbeats 0 in
theorem primeAP_fifth_raw {x m a : ℕ} (hm : 0< m) (hY : (1:ℝ)< (x:ℝ)/(m:ℝ))
    (hNorm : ∀ z : ℝ, 1≤ z → ((m.totient:ℝ)/(m:ℝ))*Real.log z ≤
      A287299SieveAP.coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m a).card:ℝ)≤
      ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log ((x:ℝ)/m))+
      (fifth ((x:ℝ)/m))^4+(fifth ((x:ℝ)/m))^2+1 := by
  let y : ℝ := (x:ℝ)/(m:ℝ)
  let r : ℝ := fifth y
  let z : ℝ := r^2
  have hy : 0< y := by linarith
  have hr : 1< r := by
    by_contra! h
    have H := pow_le_pow_left₀ (fifth_nonneg hy.le) h 5
    rw [fifth_pow hy.le (x:=y)] at H
    norm_num at H
    linarith
  have hZ : 1< z := by unfold z; nlinarith
  have H := A287299SieveAP.primeAP_of_harmonic_log (x:=x) (m:=m) (a:=a) (z:=z)
    hZ hm (hNorm z hZ.le)
  have hLog : Real.log z=((2:ℝ)/5)*Real.log y := by
    unfold z r fifth
    rw [Real.log_pow,Real.log_rpow hy]
    ring
  have hMain : (x:ℝ)/((m.totient:ℝ)*Real.log z) =
      ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log y) := by rw [hLog]; ring
  have hPow : z^2=r^4 := by unfold z; ring
  rw [hMain,hPow] at H
  exact H

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def rawCoeff (A U m : ℕ) : ℝ :=
  4*Real.log U/(m:ℝ)+4*Real.log A/(A:ℝ)

set_option maxHeartbeats 0 in
noncomputable def sieveCoeff (A m : ℕ) : ℝ :=
  10*Real.log A/((m.totient:ℝ)*Real.log ((A:ℝ)/m))+
    (4*Real.log A/(A:ℝ))*((fifth ((A:ℝ)/m))^4+(fifth ((A:ℝ)/m))^2+1)

set_option maxHeartbeats 0 in
theorem log_at_least_five {A : ℕ} (hA : 10^6≤ A) : (5:ℝ)≤ Real.log A := by
  have H := Real.log_le_log (x:=(10:ℝ)^6) (by positivity) (show (10:ℝ)^6≤ A by exact_mod_cast hA)
  rw [Real.log_pow,Real.log_ten_eq] at H
  norm_num at H
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

set_option maxHeartbeats 0 in
theorem log_over_monotone {A X : ℕ} (hA : 10^6≤ A) (hAX : A≤ X) :
    Real.log X/(X:ℝ) ≤ Real.log A/(A:ℝ) := by
  have ha : (0:ℝ)< A := by exact_mod_cast (show 0< A by omega)
  simpa only [Real.rpow_one] using log_rpow_ratio_decreases (d:=1) ha
    (by exact_mod_cast hAX) (by norm_num) (by linarith [log_at_least_five hA])

set_option maxHeartbeats 0 in
theorem raw_AP_window {A x U m b : ℕ} (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U) (hm : 0< m) :
    ((ap x m b).card:ℝ) ≤ scale12 x * rawCoeff A U m := by
  have hX : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hLog : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hs : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hmon := Real.log_le_log hX (show (x:ℝ)≤ U by exact_mod_cast hU)
  have hM := div_le_div_of_nonneg_right (show 4*Real.log x≤ 4*Real.log U by linarith)
    (show 0≤ (m:ℝ) by positivity)
  have hE := mul_le_mul_of_nonneg_left (log_over_monotone hA hx) (by norm_num : (0:ℝ)≤ 4)
  have hQ : 4*Real.log x/(x:ℝ)≤ 4*Real.log A/(A:ℝ) := by
    simpa only [mul_div_assoc] using hE
  calc
    _ ≤ (x:ℝ)/m+1 := raw_primeAP_any hm
    _ = scale12 x*(4*Real.log x/(m:ℝ)+4*Real.log x/(x:ℝ)) := by
      rw [scale12_formula]
      field_simp [hX.ne',hLog.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hM hQ) hs

set_option maxHeartbeats 0 in
theorem sieve_AP_window {A x m b : ℕ} (hA : 10^6≤ A) (hAx : A≤ x) (hm : 1≤ m)
    (hmA : m< A)
    (hNorm : ∀ z : ℝ, 1≤ z → ((m.totient:ℝ)/(m:ℝ))*Real.log z ≤
      A287299SieveAP.coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m b).card:ℝ) ≤ scale12 x * sieveCoeff A m := by
  let L := Real.log x
  let K := Real.log A
  let y := (x:ℝ)/(m:ℝ)
  let Y := (A:ℝ)/(m:ℝ)
  have hm0 : 0< m := by omega
  have hmR : (0:ℝ)< m := by exact_mod_cast hm0
  have ha : (0:ℝ)< A := by exact_mod_cast (show 0< A by omega)
  have hx : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hLy : 1< y := (lt_div_iff₀ hmR).mpr (by simpa only [one_mul] using
    (show (m:ℝ)< x by exact_mod_cast (hmA.trans_le hAx)))
  have ht := primeAP_fifth_raw (x:=x) (m:=m) (a:=b) hm0 hLy hNorm
  have hL : 0< L := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hLy0 : 0< Real.log y := Real.log_pos hLy
  have hp0 : 0< (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm0
  have hS : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hM := log_AP_ratio_decreases (show (1:ℝ)≤ m by exact_mod_cast hm)
    (show (m:ℝ)< A by exact_mod_cast hmA) (show (A:ℝ)≤ x by exact_mod_cast hAx)
  have hML := mul_le_mul_of_nonneg_left hM (show 0≤ (10:ℝ)/(m.totient:ℝ) by positivity)
  have he {k : ℕ} (hk : k≤ 4) := fifth_error_ratio_decreases (m:=(m:ℝ)) hmR ha
    (show (A:ℝ)≤ x by exact_mod_cast hAx) (log_at_least_five hA) hk
  have h1 := he (k:=4) (by decide)
  have h2 := he (k:=2) (by decide)
  have h3 := log_over_monotone hA hAx
  have hTot : 10*L/((m.totient:ℝ)*Real.log y)+4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1) ≤ sieveCoeff A m := by
    unfold sieveCoeff
    change 10*L/((m.totient:ℝ)*Real.log y)+4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1) ≤
      10*K/((m.totient:ℝ)*Real.log Y)+4*K/(A:ℝ)*((fifth Y)^4+(fifth Y)^2+1)
    have hEq1 : (10:ℝ)/(m.totient:ℝ)*(L/Real.log y)=10*L/((m.totient:ℝ)*Real.log y) := by ring
    have hEq2 : (10:ℝ)/(m.totient:ℝ)*(K/Real.log Y)=10*K/((m.totient:ℝ)*Real.log Y) := by ring
    change (10:ℝ)/(m.totient:ℝ)*(L/Real.log y)≤ (10:ℝ)/(m.totient:ℝ)*(K/Real.log Y) at hML
    rw [hEq1,hEq2] at hML
    change L/(x:ℝ)*(fifth y)^4≤ K/(A:ℝ)*(fifth Y)^4 at h1
    change L/(x:ℝ)*(fifth y)^2≤ K/(A:ℝ)*(fifth Y)^2 at h2
    change L/(x:ℝ)≤ K/(A:ℝ) at h3
    rw [show 4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1) =
            4*(L/(x:ℝ)*(fifth y)^4+L/(x:ℝ)*(fifth y)^2+L/(x:ℝ)) by ring,
        show 4*K/(A:ℝ)*((fifth Y)^4+(fifth Y)^2+1) =
            4*(K/(A:ℝ)*(fifth Y)^4+K/(A:ℝ)*(fifth Y)^2+K/(A:ℝ)) by ring]
    linarith
  calc
    _ ≤ ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log y)+(fifth y)^4+(fifth y)^2+1 := ht
    _ = scale12 x*(10*L/((m.totient:ℝ)*Real.log y)+4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1)) := by
      rw [scale12_formula]
      change _=(x:ℝ)/(4*L)*_
      field_simp [hL.ne',hx.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTot hS

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
def primeUnitResidue (p : ℕ) : Prop := p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11
set_option maxHeartbeats 0 in
instance (p : ℕ) : Decidable (primeUnitResidue p) := inferInstanceAs
  (Decidable (p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11))

set_option maxHeartbeats 0 in
def unitPrimes (x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter fun p => p.Prime ∧ primeUnitResidue p

set_option maxHeartbeats 0 in
noncomputable def theta (x : ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ p∈unitPrimes x, f p*Real.log p

set_option maxHeartbeats 0 in
noncomputable def thetaAP (x a : ℕ) : ℝ :=
  ∑ p∈ap x 12 a, Real.log p

set_option maxHeartbeats 0 in
theorem thetaAP_le_log_count {x a : ℕ} :
    thetaAP x a≤ ((ap x 12 a).card:ℝ)*Real.log x := by
  unfold thetaAP
  calc
    _ ≤ ∑ _∈ap x 12 a, Real.log x := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hl,hp',_⟩ := Finset.mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hp'.pos)
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    _ = _ := by simp

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def farCoeffPow (A : ℕ) : ℝ :=
  ((4:ℝ)/3)*(Real.log A/(A:ℝ)^((2:ℝ)/3))+
  ((2:ℝ)/9)*(Real.log A/(A:ℝ)^((1:ℝ)/3))+
  16*(Real.log A/(A:ℝ))+
  ((202:ℝ)/75)*(Real.log A/(A:ℝ)^((1:ℝ)/2))

set_option maxHeartbeats 0 in
theorem farCoeff_monotone {A x : ℕ} (hA : 10^6≤ A) (hx : A≤ x) :
    farCoeffPow x≤ farCoeffPow A := by
  have hA0 : (0:ℝ)< A := by exact_mod_cast (show 0< A by omega)
  have hAX : (A:ℝ)≤ x := by exact_mod_cast hx
  have LL := log_at_least_five hA
  have H1 := log_rpow_ratio_decreases (d:=(2:ℝ)/3) hA0 hAX (by norm_num) (by linarith)
  have H2 := log_rpow_ratio_decreases (d:=(1:ℝ)/3) hA0 hAX (by norm_num) (by linarith)
  have H3 := log_rpow_ratio_decreases (d:=(1:ℝ)/2) hA0 hAX (by norm_num) (by linarith)
  have H4 := log_over_monotone hA hx
  unfold farCoeffPow
  linarith

set_option maxHeartbeats 0 in
theorem farCoeff_scaled {x : ℕ} (hx : 10^6≤ x) :
    scale12 x * farCoeffPow x =
      ((x:ℝ)/12)*4*(1/((x:ℝ)^((1:ℝ)/3))^2+1/(6*((x:ℝ)^((1:ℝ)/3))))+
        (4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) := by
  let y := (x:ℝ)^((1:ℝ)/3)
  let r := Real.sqrt x
  have hx0 : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hy : 0< y := Real.rpow_pos_of_pos hx0 _
  have hr : 0< r := Real.sqrt_pos_of_pos hx0
  have hy2 : (x:ℝ)^((2:ℝ)/3)=y^2 := by
    unfold y
    rw [←Real.rpow_mul_natCast hx0.le]
    norm_num
  have hr2 : (x:ℝ)/r=r := by
    apply (div_eq_iff hr.ne').mpr
    exact (Real.mul_self_sqrt hx0.le).symm
  rw [scale12_formula]
  unfold farCoeffPow
  rw [hy2,←Real.sqrt_eq_rpow]
  change ((x:ℝ)/(4*Real.log x))*((4/3)*(Real.log x/y^2)+(2/9)*(Real.log x/y)+
      16*(Real.log x/(x:ℝ))+(202/75)*(Real.log x/r)) =
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+(4+((2:ℝ)/3)*((101:ℝ)/100)*r)
  calc
    _ = ((x:ℝ)/y^2)/3+((x:ℝ)/y)/18+4+((101:ℝ)/150)*((x:ℝ)/r) := by
      field_simp [hx0.ne',hL.ne',hy.ne',hr.ne']
      <;> ring
    _ = _ := by rw [hr2]; ring

set_option maxHeartbeats 0 in
noncomputable def possQ (U : ℕ) : Finset ℕ :=
  (Finset.range (U+1)).filter fun q => q.Prime ∧ 5≤ q ∧ q^3≤ U

set_option maxHeartbeats 0 in
theorem tagQ_subset_poss {n x U : ℕ} (h : x≤ U) : taggedQ n x⊆possQ U := by
  intro q hq
  have hQ := mem_taggedQ hq
  have H := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans hQ.2.2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hQ.1,hQ.2.1,hQ.2.2.2.trans h⟩

set_option maxHeartbeats 0 in
noncomputable def windowMiddle (A U : ℕ) : ℝ :=
  ∑ q∈possQ U, (roots q:ℝ)*min (rawCoeff A U (12*q^2)) (sieveCoeff A (12*q^2))

set_option maxHeartbeats 0 in
noncomputable def windowQuota (A : ℕ) : ℝ :=
  4*Real.log A/(A:ℝ)+sieveCoeff A 4/(Nat.log 2 (A^3):ℝ)

set_option maxHeartbeats 0 in
noncomputable def windowTotal (A U : ℕ) : ℝ :=
  windowMiddle A U+farCoeffPow A+(38:ℝ)/10000+windowQuota A

set_option maxHeartbeats 0 in
theorem window_mid_bound {n x A U : ℕ} (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U)
    (hMod : ∀ q∈possQ U, 12*q^2< A) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ∑ q∈taggedQ n x, ((laneFiber n x q).card:ℝ)≤ scale12 x*windowMiddle A U := by
  have hX : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hQA := tagQ_subset_poss (n:=n) hU
  have hU' : 10^6≤ U := hA.trans (hx.trans hU)
  have hS : 0≤ scale12 x := by rw [scale12_formula]; positivity
  let T q := min (rawCoeff A U (12*q^2)) (sieveCoeff A (12*q^2))
  have hT (q : ℕ) (hq : q∈possQ U) : 0≤ T q := by
    have H := (Finset.mem_filter.mp hq).2
    have hqR : (0:ℝ)< q := by exact_mod_cast H.1.pos
    have hmR : (0:ℝ)< ((12*q^2:ℕ):ℝ) := by push_cast; positivity
    have HA : ((12*q^2:ℕ):ℝ)< (A:ℝ) := by exact_mod_cast hMod q hq
    have hY : (1:ℝ)< (A:ℝ)/(12*q^2:ℕ) := (lt_div_iff₀ hmR).mpr (by simpa only [one_mul])
    have hYL : 0< Real.log ((A:ℝ)/(12*q^2:ℕ)) := Real.log_pos hY
    have hUA : 0≤ Real.log U := by linarith [log_at_least_five hU']
    have hLA : 0≤ Real.log A := by linarith [log_at_least_five hA]
    unfold T
    rw [le_min_iff]
    constructor
    · unfold rawCoeff; positivity
    · unfold sieveCoeff; positivity
  have hPoint {q : ℕ} (hq : q∈taggedQ n x) :
      ((laneFiber n x q).card:ℝ) ≤ scale12 x*((roots q:ℝ)*T q) := by
    obtain ⟨hP,h5,hD,_⟩ := mem_taggedQ hq
    have hm0 : 0< (12*q^2:ℕ) := by have H := hP.pos; positivity
    refine (lane_fiber_bound hP h5 hD hm hl hu (mul_nonneg hS (hT q (hQA hq))) ?_).trans_eq (by ring)
    intro a
    have hF := raw_AP_window (b:=a) hA hx hU hm0
    have hV := sieve_AP_window (b:=a) hA hx (by omega : 1≤ 12*q^2) (hMod q (hQA hq))
      (fun z hz => A287299SieveAP.normalization_coprime_log12 hz hP h5)
    change ((ap x (12*q^2) a).card:ℝ) ≤ scale12 x *
      min (rawCoeff A U (12*q^2)) (sieveCoeff A (12*q^2))
    by_cases H : rawCoeff A U (12*q^2)≤ sieveCoeff A (12*q^2)
    · rw [min_eq_left H]; exact hF
    · rw [min_eq_right (le_of_not_ge H)]; exact hV
  calc
    _ ≤ ∑ q∈taggedQ n x, scale12 x*((roots q:ℝ)*T q) := Finset.sum_le_sum (fun q hq => hPoint hq)
    _ = scale12 x*(∑ q∈taggedQ n x,(roots q:ℝ)*T q) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hS
      exact Finset.sum_le_sum_of_subset_of_nonneg hQA (fun q hq _ => mul_nonneg (by positivity) (hT q hq))

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem one_le_window_unit {A x : ℕ} (hA : 10^6≤ A) (hx : A≤ x) :
    (1:ℝ)≤ scale12 x*(4*Real.log A/(A:ℝ)) := by
  have hX0 : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hs : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have H := mul_le_mul_of_nonneg_left (log_over_monotone hA hx) (by norm_num : (0:ℝ)≤ 4)
  have H' : 4*Real.log x/(x:ℝ)≤ 4*Real.log A/(A:ℝ) := by simpa only [mul_div_assoc] using H
  have he : (1:ℝ)=scale12 x*(4*Real.log x/(x:ℝ)) := by
    rw [scale12_formula]
    field_simp [hX0.ne',hL.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left H' hs

set_option maxHeartbeats 0 in
theorem quota_window {n x A : ℕ} (hA : 10^6≤ A) (hx : A≤ x)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ((if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n : ℕ):ℝ)≤ scale12 x*windowQuota A := by
  let l := Nat.log 2 (A^3)
  have hn : A^3≤ n := (Nat.pow_le_pow_left hx 3).trans (by omega)
  have hA3 : 10^18≤ A^3 := by
    have H := Nat.pow_le_pow_left hA 3
    norm_num at H ⊢
    exact H
  have hL : 59≤ l := A287299AnalyticBudget.log_lower hA3
  have hl0 : (0:ℝ)< l := by exact_mod_cast (show 0< l by omega)
  have hlN : l≤ Nat.log 2 n := Nat.log_mono_right hn
  have hn2 : ¬n≤ 2000000 := by omega
  rw [if_neg hn2]
  let k := (bases n).card/Nat.log 2 n
  have hD : k*l≤ (bases n).card :=
    (Nat.mul_le_mul_left _ hlN).trans (Nat.div_mul_le_self _ _)
  have hDR : (k:ℝ)*(l:ℝ)≤ ((bases n).card:ℝ) := by exact_mod_cast hD
  have hbase := sieve_AP_window (b:=3) hA hx (by decide : 1≤ 4) (by omega : 4< A)
    (fun z hz => A287299SieveAP.normalization_coprime_log4 hz)
  rw [←bases_ap hl hu] at hbase
  have hUpper : (k:ℝ)≤ scale12 x*(sieveCoeff A 4/(l:ℝ)) := by
    have H := (le_div_iff₀ hl0).mpr (hDR.trans hbase)
    simpa only [mul_div_assoc] using H
  have h1 := one_le_window_unit hA hx
  push_cast
  change 1+(k:ℝ)≤ _
  unfold windowQuota
  rw [mul_add]
  exact add_le_add h1 hUpper

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
def powDen : ℕ := 10^6
set_option maxHeartbeats 0 in
def scoreDen : ℕ := 10^9

set_option maxHeartbeats 0 in
def roundUp (v : ℚ) : ℚ :=
  (⌈v*(scoreDen:ℚ)⌉:ℤ)/(scoreDen:ℚ)

set_option maxHeartbeats 0 in
theorem roundUp_le {v : ℚ} : v≤ roundUp v := by
  unfold roundUp
  apply (le_div_iff₀ (by norm_num [scoreDen])).mpr
  exact Int.le_ceil _

set_option maxHeartbeats 0 in
def rawRat (A U m : ℕ) : ℚ :=
  4*logUpper U/(m:ℚ)+4*logUpper A/(A:ℚ)

set_option maxHeartbeats 0 in
def sieveRat (A m b c : ℕ) : ℚ :=
  10*logUpper A/((m.totient:ℚ)*(logLower A-logUpper m))+
    (4*logUpper A/(A:ℚ))*((b:ℚ)/powDen+(c:ℚ)/powDen+1)

set_option maxHeartbeats 0 in
theorem fifth_pow_upper {A m k b : ℕ} (hm : 0< m)
    (H : A^k*powDen^5≤ m^k*b^5) :
    (fifth ((A:ℝ)/m))^k ≤ (b:ℝ)/powDen := by
  have hmR : (0:ℝ)< m := by exact_mod_cast hm
  have H' : (A:ℝ)^k*(powDen:ℝ)^5≤ (m:ℝ)^k*(b:ℝ)^5 := by exact_mod_cast H
  have hD : 0< (powDen:ℝ)^5 := by norm_num [powDen]
  have hmP : 0< (m:ℝ)^k := by positivity
  have h5 : ((fifth ((A:ℝ)/m))^k)^5≤ ((b:ℝ)/powDen)^5 := by
    rw [←pow_mul,show k*5=5*k by omega,pow_mul,fifth_pow (by positivity),div_pow,div_pow]
    exact (div_le_div_iff₀ hmP hD).mpr (by nlinarith [H'])
  by_contra! h
  exact (not_lt_of_ge h5) (pow_lt_pow_left₀ h (by positivity) (by decide : 5≠0))

set_option maxHeartbeats 0 in
theorem rawCoeff_le_rat {A U m : ℕ} (hA : 0< A) (hU : 0< U) :
    rawCoeff A U m≤ (rawRat A U m:ℝ) := by
  have hA := (log_enclosure hA).2
  have hU := (log_enclosure hU).2
  unfold rawCoeff rawRat
  push_cast
  gcongr

set_option maxHeartbeats 0 in
theorem sieveCoeff_le_rat {A m b c : ℕ} (hA : 10^6≤ A) (hm : 0< m)
    (hLog : logUpper m< logLower A) (hB : A^4*powDen^5≤ m^4*b^5)
    (hC : A^2*powDen^5≤ m^2*c^5) :
    sieveCoeff A m≤ (sieveRat A m b c:ℝ) := by
  have hA0 : 0< A := by omega
  have hAR : (0:ℝ)< A := by exact_mod_cast hA0
  have hmR : (0:ℝ)< m := by exact_mod_cast hm
  have hp : (0:ℝ)< m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hl := log_enclosure hA0
  have hr := log_enclosure hm
  have hD : 0< (logLower A:ℝ)-(logUpper m:ℝ) :=
    sub_pos.mpr (by exact_mod_cast hLog)
  have he : (logLower A:ℝ)-(logUpper m:ℝ)≤ Real.log ((A:ℝ)/m) := by
    rw [Real.log_div hAR.ne' hmR.ne']
    linarith [hl.1,hr.2]
  have hY : (0:ℝ)< Real.log ((A:ℝ)/m) := hD.trans_le he
  have hL : 0< Real.log A := by linarith [log_at_least_five hA]
  have hb := fifth_pow_upper (k:=4) hm hB
  have hc := fifth_pow_upper (k:=2) hm hC
  unfold sieveCoeff sieveRat
  push_cast
  have h1 : 10*Real.log A/((m.totient:ℝ)*Real.log ((A:ℝ)/m))≤
      10*(logUpper A:ℝ)/((m.totient:ℝ)*((logLower A:ℝ)-(logUpper m:ℝ))) := by
    calc
      _ ≤ 10*Real.log A/((m.totient:ℝ)*((logLower A:ℝ)-(logUpper m:ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left he hp.le)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [hl.2]) (by positivity)
  have h2 : (4*Real.log A/(A:ℝ))*((fifth ((A:ℝ)/m))^4+(fifth ((A:ℝ)/m))^2+1)≤
      (4*(logUpper A:ℝ)/(A:ℝ))*((b:ℝ)/powDen+(c:ℝ)/powDen+1) := by
    have H1 : 4*Real.log A/(A:ℝ)≤ 4*(logUpper A:ℝ)/(A:ℝ) :=
      div_le_div_of_nonneg_right (by linarith [hl.2]) hAR.le
    have H2 : (fifth ((A:ℝ)/m))^4+(fifth ((A:ℝ)/m))^2+1≤
        (b:ℝ)/powDen+(c:ℝ)/powDen+1 := by linarith
    have hL0 : 0≤ (logUpper A:ℝ) := hL.le.trans hl.2
    exact mul_le_mul H1 H2 (by positivity) (by positivity)
  exact add_le_add h1 h2

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
structure PowerRow where
  q : ℕ
  p4 : ℕ
  p2 : ℕ

set_option maxHeartbeats 0 in
structure WindowData where
  a : ℕ
  u : ℕ
  edge : ℕ
  ylo : ℕ
  slo : ℕ
  b4 : ℕ
  b2 : ℕ
  rows : List PowerRow

set_option maxHeartbeats 0 in
def primeSeq (z : ℕ) : List ℕ :=
  (List.range (z+1)).filter fun q => decide (q.Prime ∧ 5≤ q)

set_option maxHeartbeats 0 in
def rowPass (w : WindowData) (r : PowerRow) : Prop :=
  logUpper (12*r.q^2)< logLower w.a ∧
  12*r.q^2< w.a ∧
  w.a^4*powDen^5≤ (12*r.q^2)^4*r.p4^5 ∧
  w.a^2*powDen^5≤ (12*r.q^2)^2*r.p2^5

set_option maxHeartbeats 0 in
instance (w : WindowData) (r : PowerRow) : Decidable (rowPass w r) := inferInstanceAs
  (Decidable (logUpper (12*r.q^2)< logLower w.a ∧ 12*r.q^2< w.a ∧
    w.a^4*powDen^5≤ (12*r.q^2)^4*r.p4^5 ∧ w.a^2*powDen^5≤ (12*r.q^2)^2*r.p2^5))

set_option maxHeartbeats 0 in
def sieveRatFast (A m t b c : ℕ) : ℚ :=
  10*logUpper A/((t:ℚ)*(logLower A-logUpper m))+
    (4*logUpper A/(A:ℚ))*((b:ℚ)/powDen+(c:ℚ)/powDen+1)

set_option maxHeartbeats 0 in
def rowRat (w : WindowData) (r : PowerRow) : ℚ :=
  (roots r.q:ℚ)*roundUp (min (rawRat w.a w.u (12*r.q^2))
    (sieveRatFast w.a (12*r.q^2) (4*(r.q*(r.q-1))) r.p4 r.p2))

set_option maxHeartbeats 0 in
def farRat (w : WindowData) : ℚ :=
  ((4:ℚ)/3)*(logUpper w.a/((w.ylo:ℚ)/powDen)^2)+
  ((2:ℚ)/9)*(logUpper w.a/((w.ylo:ℚ)/powDen))+
  16*(logUpper w.a/(w.a:ℚ))+
  ((202:ℚ)/75)*(logUpper w.a/((w.slo:ℚ)/powDen))

set_option maxHeartbeats 0 in
def quotaRat (w : WindowData) : ℚ :=
  4*logUpper w.a/(w.a:ℚ)+sieveRat w.a 4 w.b4 w.b2/(Nat.log 2 (w.a^3):ℚ)

set_option maxHeartbeats 0 in
def totalRat (w : WindowData) : ℚ :=
  (w.rows.map (rowRat w)).sum + farRat w + (38:ℚ)/10000 + quotaRat w

set_option maxHeartbeats 0 in
structure ValidWindow (w : WindowData) : Prop where
  ha : 10^6≤ w.a
  hu : w.a≤ w.u
  edgeL : w.edge^3≤ w.u
  edgeU : w.u< (w.edge+1)^3
  seq : w.rows.map PowerRow.q=primeSeq w.edge
  row : w.rows.all (fun r => decide (rowPass w r))=true
  roots : 0< w.ylo ∧ 0< w.slo ∧
    w.ylo^3≤ w.a*powDen^3 ∧ w.slo^2≤ w.a*powDen^2
  quota : logUpper 4< logLower w.a ∧
    w.a^4*powDen^5≤ 4^4*w.b4^5 ∧ w.a^2*powDen^5≤ 4^2*w.b2^5
  pass : totalRat w< (99:ℚ)/100

set_option maxHeartbeats 0 in
theorem possQ_eq_seq {U K : ℕ} (hL : K^3≤ U) (hU : U< (K+1)^3) :
    possQ U=(primeSeq K).toFinset := by
  ext q
  simp only [possQ,primeSeq,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,hP,h5,hC⟩
    refine ⟨?_,hP,h5⟩
    by_contra! h
    have H := Nat.pow_le_pow_left (show K+1≤ q by omega) 3
    omega
  · rintro ⟨hQ,hP,h5⟩
    have H := (Nat.pow_le_pow_left (show q≤ K by omega) 3).trans hL
    have hq := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans H
    exact ⟨hq,hP,h5,H⟩

set_option maxHeartbeats 0 in
theorem primeSeq_nodup (z : ℕ) : (primeSeq z).Nodup :=
  (List.nodup_range).filter _

set_option maxHeartbeats 0 in
theorem sum_row_lifts (F : ℕ→ℝ) (G : PowerRow→ℚ) {L : List PowerRow}
    (hN : (L.map PowerRow.q).Nodup) (hP : ∀ r∈L,F r.q≤ (G r:ℝ)) :
    ∑ q∈(L.map PowerRow.q).toFinset,F q ≤ ((L.map G).sum:ℝ) := by
  classical
  induction L with
  | nil => simp
  | cons a t ih =>
    have H := List.nodup_cons.mp hN
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert]
    · rw [List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (hP a (by simp)) (ih H.2 (fun r hr => hP r (by simp [hr])))
    · exact fun h => H.1 (List.mem_toFinset.mp h)

set_option maxHeartbeats 0 in
theorem row_rat_bound {w : WindowData} (hA : 10^6≤ w.a) (hU : w.a≤ w.u) {r : PowerRow}
    (hprime : r.q.Prime) (hq : 5≤ r.q) (h : rowPass w r) :
    (roots r.q:ℝ)*min (rawCoeff w.a w.u (12*r.q^2)) (sieveCoeff w.a (12*r.q^2)) ≤ (rowRat w r:ℝ) := by
  have hA0 : 0< w.a := by omega
  have hU0 : 0< w.u := by omega
  have hr0 := hprime.pos
  have hm : 0< 12*r.q^2 := by positivity
  have hR := rawCoeff_le_rat (m:=12*r.q^2) hA0 hU0
  have hS := sieveCoeff_le_rat hA hm h.1 h.2.2.1 h.2.2.2
  have hh := min_le_min hR hS
  have hRR : ((min (rawRat w.a w.u (12*r.q^2)) (sieveRat w.a (12*r.q^2) r.p4 r.p2):ℚ):ℝ) ≤
      (roundUp (min (rawRat w.a w.u (12*r.q^2)) (sieveRat w.a (12*r.q^2) r.p4 r.p2)):ℝ) :=
    by exact_mod_cast (_root_.le_trans le_rfl roundUp_le)
  change min _ _≤ _ at hh
  have hC : min ((rawRat w.a w.u (12*r.q^2)):ℝ) ((sieveRat w.a (12*r.q^2) r.p4 r.p2):ℝ) =
      ((min (rawRat w.a w.u (12*r.q^2)) (sieveRat w.a (12*r.q^2) r.p4 r.p2):ℚ):ℝ) := by
    exact_mod_cast rfl
  rw [hC] at hh
  have hf : sieveRatFast w.a (12*r.q^2) (4*(r.q*(r.q-1))) r.p4 r.p2 =
      sieveRat w.a (12*r.q^2) r.p4 r.p2 := by
    unfold sieveRatFast sieveRat
    rw [totient_twelve_sq hprime hq]
  unfold rowRat
  rw [hf]
  push_cast
  exact mul_le_mul_of_nonneg_left (hh.trans hRR) (by positivity)

set_option maxHeartbeats 0 in
theorem midRat_bound {w : WindowData} (h : ValidWindow w) :
    windowMiddle w.a w.u≤ ((w.rows.map (rowRat w)).sum:ℝ) := by
  have he := possQ_eq_seq h.edgeL h.edgeU
  have hN : (w.rows.map PowerRow.q).Nodup := h.seq ▸ primeSeq_nodup w.edge
  unfold windowMiddle
  rw [he,←h.seq]
  apply sum_row_lifts _ (rowRat w) hN
  intro r hr
  have hqL : r.q∈primeSeq w.edge := by rw [←h.seq]; exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hq := of_decide_eq_true (List.mem_filter.mp hqL).2
  exact row_rat_bound h.ha h.hu hq.1 hq.2 (of_decide_eq_true ((List.all_eq_true.mp h.row) r hr))

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP

set_option maxHeartbeats 0 in
theorem lowerRoot {A B k : ℕ} (hA : 0< A) (hk : k≠0)
    (H : B^k≤ A*powDen^k) :
    (B:ℝ)/powDen ≤ (A:ℝ)^((1:ℝ)/k) := by
  have H' : (B:ℝ)^k≤ (A:ℝ)*(powDen:ℝ)^k := by exact_mod_cast H
  have hD : 0< (powDen:ℝ)^k := by
    have : (0:ℝ)< powDen := by norm_num [powDen]
    positivity
  have haR : (0:ℝ)≤ A := by positivity
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  have hpow : ((A:ℝ)^((1:ℝ)/k))^k=(A:ℝ) := by
    rw [←Real.rpow_mul_natCast haR,div_mul_cancel₀ _ hkR,Real.rpow_one]
  have hcmp : ((B:ℝ)/powDen)^k≤ ((A:ℝ)^((1:ℝ)/k))^k := by
    rw [div_pow,hpow]
    exact (div_le_iff₀ hD).mpr H'
  by_contra! h
  exact not_lt_of_ge hcmp (pow_lt_pow_left₀ h (by positivity) hk)

set_option maxHeartbeats 0 in
theorem farRat_bound {w : WindowData} (h : ValidWindow w) :
    farCoeffPow w.a≤ (farRat w:ℝ) := by
  have hA0 : 0< w.a := by have H := h.ha; omega
  have hY := lowerRoot hA0 (by decide : 3≠0) h.roots.2.2.1
  have hS := lowerRoot hA0 (by decide : 2≠0) h.roots.2.2.2
  have hY0 : (0:ℝ)< w.ylo := by exact_mod_cast h.roots.1
  have hS0 : (0:ℝ)< w.slo := by exact_mod_cast h.roots.2.1
  norm_num only [Nat.cast_ofNat] at hY hS
  have hD0 : (0:ℝ)< powDen := by norm_num [powDen]
  have hL := (log_enclosure hA0).2
  have hL0 : 0≤ Real.log w.a := by
    apply Real.log_nonneg
    exact_mod_cast (show 1≤ w.a by omega)
  have he : (w.a:ℝ)^((2:ℝ)/3)=((w.a:ℝ)^((1:ℝ)/3))^2 := by
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤ w.a)]
    norm_num
  unfold farCoeffPow farRat
  push_cast
  rw [he]
  gcongr <;> first | positivity | linarith

set_option maxHeartbeats 0 in
theorem quotaRat_bound {w : WindowData} (h : ValidWindow w) :
    windowQuota w.a≤ (quotaRat w:ℝ) := by
  have hA0 : 0< w.a := by have H := h.ha; omega
  have hL := (log_enclosure hA0).2
  have hS := sieveCoeff_le_rat h.ha (by decide : 0< 4) h.quota.1 h.quota.2.1 h.quota.2.2
  unfold windowQuota quotaRat
  push_cast
  exact add_le_add (div_le_div_of_nonneg_right (by gcongr) (by positivity))
    (div_le_div_of_nonneg_right hS (by positivity))

set_option maxHeartbeats 0 in
theorem mod_valid {w : WindowData} (h : ValidWindow w) : ∀ q∈possQ w.u,12*q^2< w.a := by
  rw [possQ_eq_seq h.edgeL h.edgeU,←h.seq]
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact (of_decide_eq_true ((List.all_eq_true.mp h.row) r hr) : rowPass w r).2.1

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample07 : WindowData := ⟨71680000,143360000,523,415399528,8466404195,634848947998,796774089,[
⟨5,20073421019,141680701⟩,
⟨7,11717002875,108245106⟩,
⟨11,5685191581,75400210⟩,
⟨13,4351750991,65967803⟩,
⟨17,2833055786,53226458⟩,
⟨19,2371197012,48694939⟩,
⟨23,1746661964,41793086⟩,
⟨29,1205415035,34719088⟩,
⟨31,1083414617,32915265⟩,
⟨37,816301590,28570993⟩,
⟨41,692658599,26318408⟩,
⟨43,641835703,25334477⟩,
⟨47,556694369,23594372⟩,
⟨53,459337613,21432164⟩,
⟨59,386910203,19670034⟩,
⟨61,366813799,19152384⟩,
⟨67,315684833,17767522⟩,
⟨71,287713370,16962116⟩,
⟨73,275205320,16589314⟩,
⟨79,242532562,15573457⟩,
⟨83,224103404,14970084⟩,
⟨89,200423846,14157113⟩,
⟨97,174637951,13215066⟩,
⟨101,163703967,12794686⟩,
⟨103,158647723,12595544⟩,
⟨107,149265472,12217425⟩,
⟨109,144907547,12037756⟩,
⟨113,136787966,11695639⟩,
⟨127,113471671,10652309⟩,
⟨131,107979007,10391295⟩,
⟨137,100512597,10025598⟩,
⟨139,98208646,9910028⟩,
⟨149,87877031,9374275⟩,
⟨151,86022149,9274813⟩,
⟨157,80822813,8990151⟩,
⟨163,76115523,8724422⟩,
⟨167,73219549,8556843⟩,
⟨173,69198971,8318592⟩,
⟨179,65525230,8094766⟩,
⟨181,64370619,8023131⟩,
⟨191,59063614,7685286⟩,
⟨193,58087370,7621508⟩,
⟨197,56211794,7497453⟩,
⟨199,55310614,7437111⟩,
⟨211,50364146,7096771⟩,
⟨223,46098376,6789579⟩,
⟨227,44805573,6693697⟩,
⟨229,44181111,6646888⟩,
⟨233,42973817,6555442⟩,
⟨239,41260716,6423451⟩,
⟨241,40714222,6380770⟩,
⟨251,38150080,6176576⟩,
⟨257,36735031,6060944⟩,
⟨263,35403338,5950071⟩,
⟨269,34148353,5843660⟩,
⟨271,33746019,5809133⟩,
⟨277,32584104,5708249⟩,
⟨281,31845150,5643151⟩,
⟨283,31485827,5611224⟩,
⟨293,29784150,5457486⟩,
⟨307,27640889,5257461⟩,
⟨311,27074272,5203295⟩,
⟨313,26798005,5176679⟩,
⟨317,26259025,5124356⟩,
⟨331,24504657,4950218⟩,
⟨337,23810338,4879584⟩,
⟨347,22721984,4766759⟩,
⟨349,22514003,4744893⟩,
⟨353,22107207,4701831⟩,
⟨359,21519010,4638859⟩,
⟨367,20773406,4557786⟩,
⟨373,20241341,4499038⟩,
⟨379,19731072,4441968⟩,
⟨383,19402396,4404816⟩,
⟨389,18925791,4350379⟩,
⟨397,18319288,4280104⟩,
⟨401,18027787,4245915⟩,
⟨409,17466912,4179344⟩,
⟨419,16804708,4099355⟩,
⟨421,16677159,4083768⟩,
⟨431,16062376,4007790⟩,
⟨433,15943835,3992974⟩,
⟨439,15596609,3949255⟩,
⟨443,15371897,3920701⟩,
⟨449,15044552,3878731⟩,
⟨457,14625391,3824316⟩,
⟨461,14422878,3797747⟩,
⟨463,14323324,3784617⟩,
⟨467,14127535,3758662⟩,
⟨479,13565525,3683141⟩,
⟨487,13210738,3634658⟩,
⟨491,13038962,3610951⟩,
⟨499,12706108,3564563⟩,
⟨503,12544826,3541868⟩,
⟨509,12309062,3508428⟩,
⟨521,11858590,3443631⟩,
⟨523,11786116,3433092⟩
]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample07_ok : ValidWindow sample07 :=
  ⟨by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide +kernel⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample08 : WindowData := ⟨143360000,286720000,659,523370609,11973303637,1105336218575,1051349713,[
⟨5,34949855950,186948806⟩,
⟨7,20400486905,142830274⟩,
⟨11,9898493467,99491173⟩,
⟨13,7576838552,87045038⟩,
⟨17,4932636620,70232732⟩,
⟨19,4128493789,64253357⟩,
⟨23,3041115113,55146307⟩,
⟨29,2098749475,45812111⟩,
⟨31,1886334410,43431952⟩,
⟨37,1421263617,37699651⟩,
⟨41,1205988666,34727348⟩,
⟨43,1117500866,33429043⟩,
⟨47,969261192,31132960⟩,
⟨53,799753236,28279909⟩,
⟨59,673649790,25954765⟩,
⟨61,638659919,25271722⟩,
⟨67,549639218,23444386⟩,
⟨71,500938071,22381646⟩,
⟨73,479160292,21889731⟩,
⟨79,422273717,20549300⟩,
⟨83,390186689,19753144⟩,
⟨89,348958183,18680423⟩,
⟨97,304062333,17437384⟩,
⟨101,285025161,16882689⟩,
⟨103,276221728,16619920⟩,
⟨107,259886281,16120989⟩,
⟨109,252298693,15883914⟩,
⟨113,238161682,15432488⟩,
⟨127,197565653,14055805⟩,
⟨131,188002370,13711396⟩,
⟨137,175002596,13228855⟩,
⟨139,170991183,13076360⟩,
⟨149,153002797,12369430⟩,
⟨151,149773260,12238189⟩,
⟨157,140720690,11862576⟩,
⟨163,132524823,11511943⟩,
⟨167,127482639,11290821⟩,
⟨173,120482407,10976448⟩,
⟨179,114086051,10681108⟩,
⟨181,112075757,10586584⟩,
⟨191,102835724,10140796⟩,
⟨193,101135984,10056639⟩,
⟨197,97870417,9892948⟩,
⟨199,96301373,9813327⟩,
⟨211,87689071,9364245⟩,
⟨223,80261934,8958903⟩,
⟨227,78011033,8832386⟩,
⟨229,76923782,8770621⟩,
⟨233,74821761,8649958⟩,
⟨239,71839079,8475794⟩,
⟨241,70887577,8419477⟩,
⟨251,66423147,8150040⟩,
⟨257,63959403,7997463⟩,
⟨263,61640791,7851165⟩,
⟨269,59455735,7710755⟩,
⟨271,58755231,7665197⟩,
⟨277,56732219,7532080⟩,
⟨281,55445626,7446182⟩,
⟨283,54820009,7404054⟩,
⟨293,51857217,7201196⟩,
⟨307,48125583,6937261⟩,
⟨311,47139045,6865788⟩,
⟨313,46658037,6830669⟩,
⟨317,45719617,6761629⟩,
⟨331,42665085,6531852⟩,
⟨337,41456207,6438650⟩,
⟨347,39561272,6289776⟩,
⟨349,39199156,6260923⟩,
⟨353,38490883,6204103⟩,
⟨359,37466773,6121011⟩,
⟨367,36168600,6014034⟩,
⟨373,35242221,5936516⟩,
⟨379,34353791,5861211⟩,
⟨383,33781534,5812189⟩,
⟨389,32951716,5740359⟩,
⟨397,31895733,5647631⟩,
⟨401,31388200,5602518⟩,
⟨409,30411659,5514677⟩,
⟨419,29258696,5409131⟩,
⟨421,29036619,5388564⟩,
⟨431,27966220,5288310⟩,
⟨433,27759828,5268760⟩,
⟨439,27155273,5211073⟩,
⟨443,26764026,5173396⟩,
⟨449,26194087,5118016⟩,
⟨457,25464285,5046215⟩,
⟨461,25111689,5011157⟩,
⟨463,24938356,4993832⟩,
⟨467,24597468,4959584⟩,
⟨479,23618950,4859934⟩,
⟨487,23001230,4795960⟩,
⟨491,22702152,4764678⟩,
⟨499,22122619,4703469⟩,
⟨503,21841810,4673523⟩,
⟨509,21431322,4629398⟩,
⟨521,20647004,4543898⟩,
⟨523,20520820,4529992⟩,
⟨541,19439352,4409008⟩,
⟨547,19099310,4370276⟩,
⟨557,18553639,4307394⟩,
⟨563,18238284,4270631⟩,
⟨569,17931548,4234566⟩,
⟨571,17831162,4222696⟩,
⟨577,17535417,4187532⟩,
⟨587,17059899,4130363⟩,
⟨593,16784558,4096897⟩,
⟨599,16516366,4064034⟩,
⟨601,16428513,4053211⟩,
⟨607,16169460,4021127⟩,
⟨613,15916979,3989609⟩,
⟨617,15752198,3968904⟩,
⟨619,15670843,3958642⟩,
⟨631,15196740,3898300⟩,
⟨641,14819193,3849571⟩,
⟨643,14745512,3839989⟩,
⟨647,14599923,3820985⟩,
⟨653,14385876,3792872⟩,
⟨659,14176883,3765221⟩
]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample08_ok : ValidWindow sample08 :=
  ⟨by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide +kernel⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
def fastPrimeSeq (z : ℕ) : List ℕ :=
  (List.range (z+1)).filter fun q => decide (5≤ q ∧ Nat.minFac q=q)
theorem fastPrimeSeq_eq (z : ℕ) : fastPrimeSeq z=primeSeq z := by
  unfold fastPrimeSeq primeSeq
  apply List.filter_congr
  intro q hq
  simp only [decide_eq_decide]
  rw [Nat.prime_def_minFac]
  omega
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample09c0 : List PowerRow := [
⟨5,60851233568,246680429⟩,
⟨7,35519310734,188465676⟩,
⟨11,17234278127,131279390⟩,
⟨13,13192042138,114856616⟩,
⟨17,8588219177,92672646⟩,
⟨19,7188125186,84782812⟩,
⟨23,5294888949,72765988⟩,
⟨29,3654135075,60449443⟩,
⟨31,3284298965,57308804⟩,
⟨37,2474563684,49744987⟩,
⟨41,2099748225,45823010⟩,
⟨43,1945682016,44109886⟩,
⟨47,1687581753,41080187⟩,
⟨53,1392451260,37315564⟩,
⟨59,1172892408,34247517⟩,
⟨61,1111971504,33346237⟩,
⟨67,956977461,30935053⟩,
⟨71,872183840,29532759⟩,
⟨73,834266525,28883673⟩,
⟨79,735221245,27114964⟩,
⟨83,679354484,26064430⟩,
⟨89,607571485,24648966⟩,
⟨97,529403270,23008766⟩,
⟨101,496257629,22276841⟩,
⟨103,480929962,21930116⟩,
⟨107,452488295,21271773⟩,
⟨109,439277539,20958949⟩,
⟨113,414663572,20363290⟩,
⟨127,343981781,18546746⟩,
⟨131,327331139,18092295⟩,
⟨137,304697216,17455579⟩,
⟨139,297712942,17254361⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample09c1 : List PowerRow := [
⟨149,266393341,16321561⟩,
⟨151,260770391,16148387⟩,
⟨157,245008951,15652762⟩,
⟨163,230739118,15190100⟩,
⟨167,221960166,14898328⟩,
⟨173,209772053,14483510⟩,
⟨179,198635352,14093806⟩,
⟨181,195135226,13969082⟩,
⟨191,179047395,13380860⟩,
⟨193,176087976,13269815⟩,
⟨197,170402292,13053823⟩,
⟨199,167670428,12948762⟩,
⟨211,152675541,12356195⟩,
⟨223,139744143,11821343⟩,
⟨227,135825097,11654403⟩,
⟨229,133932083,11572903⟩,
⟨233,130272252,11413688⟩,
⟨239,125079102,11183877⟩,
⟨241,123422440,11109566⟩,
⟨251,115649415,10754042⟩,
⟨257,111359789,10552715⟩,
⟨263,107322850,10359675⟩,
⟨269,103518447,10174402⟩,
⟨271,102298798,10114287⟩,
⟨277,98776530,9938639⟩,
⟨281,96536441,9825296⟩,
⟨283,95447179,9769708⟩,
⟨293,90288659,9502035⟩,
⟨307,83791506,9153771⟩,
⟨311,82073844,9059462⟩,
⟨313,81236360,9013122⟩,
⟨317,79602476,8922022⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample09c2 : List PowerRow := [
⟨331,74284227,8618830⟩,
⟨337,72179448,8495849⟩,
⟨347,68880174,8299409⟩,
⟨349,68249695,8261338⟩,
⟨353,67016519,8186362⟩,
⟨359,65233440,8076723⟩,
⟨367,62973190,7935565⟩,
⟨373,61360271,7833280⟩,
⟨379,59813424,7733914⟩,
⟨383,58817066,7669229⟩,
⟨389,57372270,7574449⟩,
⟨397,55533697,7452094⟩,
⟨401,54650030,7392566⟩,
⟨409,52949773,7276660⟩,
⟨419,50942348,7137391⟩,
⟨421,50555690,7110253⟩,
⟨431,48692017,6977967⟩,
⟨433,48332667,6952170⟩,
⟨439,47280076,6876051⟩,
⟨443,46598875,6826337⟩,
⟨449,45606553,6753263⟩,
⟨457,44335895,6658521⟩,
⟨461,43721990,6612261⟩,
⟨463,43420199,6589401⟩,
⟨467,42826678,6544210⟩,
⟨479,41122980,6412721⟩,
⟨487,40047468,6328307⟩,
⟨491,39526741,6287030⟩,
⟨499,38517716,6206265⟩,
⟨503,38028800,6166750⟩,
⟨509,37314098,6108527⟩,
⟨521,35948522,5995709⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample09c3 : List PowerRow := [
⟨523,35728822,5977360⟩,
⟨541,33845877,5817721⟩,
⟨547,33253830,5766614⟩,
⟨557,32303761,5683640⟩,
⟨563,31754697,5635131⟩,
⟨569,31220638,5587544⟩,
⟨571,31045855,5571881⟩,
⟨577,30530935,5525481⟩,
⟨587,29703008,5450047⟩,
⟨593,29223612,5405887⟩,
⟨599,28756663,5362524⟩,
⟨601,28603702,5348243⟩,
⟨607,28152664,5305909⟩,
⟨613,27713070,5264321⟩,
⟨617,27426168,5237000⟩,
⟨619,27284523,5223459⟩,
⟨631,26459061,5143838⟩,
⟨641,25801714,5079539⟩,
⟨643,25673427,5066896⟩,
⟨647,25419942,5041820⟩,
⟨653,25047265,5004725⟩,
⟨659,24683386,4968238⟩,
⟨661,24563999,4956209⟩,
⟨673,23866971,4885384⟩,
⟨677,23641745,4862278⟩,
⟨683,23310322,4828077⟩,
⟨691,22880027,4783308⟩,
⟨701,22360040,4728641⟩,
⟨709,21957729,4685908⟩,
⟨719,21471144,4633697⟩,
⟨727,21094360,4592860⟩,
⟨733,20818769,4562759⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample09c4 : List PowerRow := [
⟨739,20548982,4533099⟩,
⟨743,20372264,4513565⟩,
⟨751,20026152,4475059⟩,
⟨757,19772792,4446661⟩,
⟨761,19606765,4427953⟩,
⟨769,19281431,4391063⟩,
⟨773,19122040,4372876⟩,
⟨787,18580690,4310533⟩,
⟨797,18209084,4267211⟩,
⟨809,17778854,4216498⟩,
⟨811,17708755,4208178⟩,
⟨821,17364903,4167122⟩,
⟨823,17297434,4159019⟩,
⟨827,17163766,4142918⟩,
⟨829,17097561,4134920⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample09 : WindowData := ⟨286720000,573440000,830,659405647,16932808390,1924502135425,1387264264,sample09c0 ++ sample09c1 ++ sample09c2 ++ sample09c3 ++ sample09c4⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09r0 : sample09c0.all (fun r => decide (rowPass sample09 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09t0 : (sample09c0.map (rowRat sample09)).sum=(781862616:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09r1 : sample09c1.all (fun r => decide (rowPass sample09 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09t1 : (sample09c1.map (rowRat sample09)).sum=(9350366:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09r2 : sample09c2.all (fun r => decide (rowPass sample09 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09t2 : (sample09c2.map (rowRat sample09)).sum=(2543353:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09r3 : sample09c3.all (fun r => decide (rowPass sample09 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09t3 : (sample09c3.map (rowRat sample09)).sum=(1173543:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09r4 : sample09c4.all (fun r => decide (rowPass sample09 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09t4 : (sample09c4.map (rowRat sample09)).sum=(348454:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09_seq : sample09.rows.map PowerRow.q=primeSeq sample09.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09_ok : ValidWindow sample09 := by
  refine ⟨by decide,by decide,by decide,by decide,sample09_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample09c0 ++ sample09c1 ++ sample09c2 ++ sample09c3 ++ sample09c4).all (fun r => decide (rowPass sample09 r))=true
    simp only [List.all_append,sample09r0,sample09r1,sample09r2,sample09r3,sample09r4,Bool.and_self]
  · have H : (795278332:ℚ)/1000000000+farRat sample09+(38:ℚ)/10000+quotaRat sample09< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample09c0 ++ sample09c1 ++ sample09c2 ++ sample09c3 ++ sample09c4).map (rowRat sample09)).sum
      +farRat sample09+(38:ℚ)/10000+quotaRat sample09< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample09t0,sample09t1,sample09t2,sample09t3,sample09t4]
    have hs : ((781862616:ℚ)/1000000000+(9350366:ℚ)/1000000000+(2543353:ℚ)/1000000000+(1173543:ℚ)/1000000000+(348454:ℚ)/1000000000)=(795278332:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10c0 : List PowerRow := [
⟨5,105948151319,325496777⟩,
⟨7,61842711934,248681950⟩,
⟨11,30006621062,173224194⟩,
⟨13,22968679429,151554213⟩,
⟨17,14952958083,122282289⟩,
⟨19,12515252860,111871591⟩,
⟨23,9218937114,96015297⟩,
⟨29,6362218695,79763518⟩,
⟨31,5718296628,75619420⟩,
⟨37,4308465618,65638904⟩,
⟨41,3655874001,60463824⟩,
⟨43,3387629150,58203344⟩,
⟨47,2938250491,54205632⟩,
⟨53,2424398456,49238181⟩,
⟨59,2042124292,45189870⟩,
⟨61,1936054837,44000624⟩,
⟨67,1666194536,40819047⟩,
⟨71,1518560267,38968709⟩,
⟨73,1452542385,38112235⟩,
⟨79,1280094537,35778409⟩,
⟨83,1182824857,34392221⟩,
⟨89,1057843397,32524505⟩,
⟨97,921744629,30360248⟩,
⟨101,864034716,29394468⟩,
⟨103,837347698,28936961⟩,
⟨107,787827881,28068272⟩,
⟨109,764826617,27655499⟩,
⟨113,721971212,26869522⟩,
⟨127,598907066,24472578⟩,
⟨131,569916614,23872927⟩,
⟨137,530508667,23032774⟩,
⟨139,518348338,22767265⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10c1 : List PowerRow := [
⟨149,463817746,21536429⟩,
⟨151,454027622,21307924⟩,
⟨157,426585360,20653943⟩,
⟨163,401740137,20043457⟩,
⟨167,386455094,19658462⟩,
⟨173,365234358,19111106⟩,
⟨179,345844235,18596888⟩,
⟨181,339750161,18432313⟩,
⟨191,311739621,17656150⟩,
⟨193,306586972,17509626⟩,
⟨197,296687623,17224623⟩,
⟨199,291931170,17085994⟩,
⟨211,265823555,16304097⟩,
⟨223,243308684,15598356⟩,
⟨227,236485229,15378077⟩,
⟨229,233189300,15270537⟩,
⟨233,226817165,15060451⟩,
⟨239,217775365,14757214⟩,
⟨241,214890949,14659160⟩,
⟨251,201357327,14190044⟩,
⟨257,193888653,13924391⟩,
⟨263,186859935,13669673⟩,
⟨269,180236084,13425204⟩,
⟨271,178112552,13345882⟩,
⟨277,171979927,13114112⟩,
⟨281,168079706,12964556⟩,
⟨283,166183191,12891206⟩,
⟨293,157201686,12538010⟩,
⟨307,145889485,12078472⟩,
⟨311,142898862,11954032⟩,
⟨313,141440718,11892886⟩,
⟨317,138595960,11772679⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10c2 : List PowerRow := [
⟨331,129336350,11372615⟩,
⟨337,125671717,11210340⟩,
⟨347,119927349,10951135⟩,
⟨349,118829620,10900900⟩,
⟨353,116682537,10801970⟩,
⟨359,113578015,10657299⟩,
⟨367,109642692,10471041⟩,
⟨373,106834436,10336075⟩,
⟨379,104141219,10204961⟩,
⟨383,102406460,10119608⟩,
⟨389,99890924,9994545⟩,
⟨397,96689782,9833097⟩,
⟨401,95151228,9754550⟩,
⟨409,92190910,9601610⟩,
⟨419,88695780,9417844⟩,
⟨421,88022569,9382035⟩,
⟨431,84777725,9207483⟩,
⟨433,84152061,9173444⟩,
⟨439,82319393,9073004⟩,
⟨443,81133354,9007406⟩,
⟨449,79405621,8910984⟩,
⟨457,77193276,8785971⟩,
⟨461,76124405,8724931⟩,
⟨463,75598958,8694767⟩,
⟨467,74565577,8635137⟩,
⟨479,71599266,8461635⟩,
⟨487,69726691,8350251⟩,
⟨491,68820053,8295786⟩,
⟨499,67063238,8189215⟩,
⟨503,66211986,8137075⟩,
⟨509,64967618,8060250⟩,
⟨521,62590012,7911385⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10c3 : List PowerRow := [
⟨523,62207492,7887173⟩,
⟨541,58929095,7676529⟩,
⟨547,57898281,7609092⟩,
⟨557,56244114,7499608⟩,
⟨563,55288138,7435600⟩,
⟨569,54358288,7372808⟩,
⟨571,54053973,7352141⟩,
⟨577,53157444,7290916⟩,
⟨587,51715941,7191380⟩,
⟨593,50881263,7133111⟩,
⟨599,50068258,7075893⟩,
⟨601,49801938,7057049⟩,
⟨607,49016634,7001189⟩,
⟨613,48251257,6946313⟩,
⟨617,47751732,6910263⟩,
⟨619,47505113,6892396⟩,
⟨631,46067900,6787334⟩,
⟨641,44923393,6702492⟩,
⟨643,44700032,6685809⟩,
⟨647,44258689,6652721⟩,
⟨653,43609821,6603774⟩,
⟨659,42976271,6555629⟩,
⟨661,42768406,6539756⟩,
⟨673,41554809,6446302⟩,
⟨677,41162669,6415814⟩,
⟨683,40585628,6370686⟩,
⟨691,39836440,6311612⟩,
⟨701,38931090,6239479⟩,
⟨709,38230627,6183092⟩,
⟨719,37383432,6114200⟩,
⟨727,36727413,6060315⟩,
⟨733,36247582,6020597⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10c4 : List PowerRow := [
⟨739,35777855,5981460⟩,
⟨743,35470172,5955684⟩,
⟨751,34867555,5904876⟩,
⟨757,34426430,5867404⟩,
⟨761,34137361,5842719⟩,
⟨769,33570921,5794042⟩,
⟨773,33293404,5770044⟩,
⟨787,32350860,5687782⟩,
⟨797,31703856,5630618⟩,
⟨809,30954783,5563703⟩,
⟨811,30832734,5552724⟩,
⟨821,30234051,5498550⟩,
⟨823,30116581,5487858⟩,
⟨827,29883852,5466613⟩,
⟨829,29768582,5456060⟩,
⟨839,29202919,5403973⟩,
⟨853,28439827,5332901⟩,
⟨857,28227738,5312979⟩,
⟨859,28122656,5303080⟩,
⟨863,27914389,5283407⟩,
⟨877,27204832,5215826⟩,
⟨881,27007473,5196872⟩,
⟨883,26909664,5187453⟩,
⟨887,26715764,5168730⟩,
⟨907,25779455,5077348⟩,
⟨911,25598587,5059505⟩,
⟨919,25242978,5024239⟩,
⟨929,24809628,4980927⟩,
⟨937,24471582,4946876⟩,
⟨941,24305357,4930047⟩,
⟨947,24059435,4905042⟩,
⟨953,23817532,4880321⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10c5 : List PowerRow := [
⟨967,23268214,4823714⟩,
⟨971,23115039,4807811⟩,
⟨977,22888330,4784175⟩,
⟨983,22665211,4760800⟩,
⟨991,22373172,4730029⟩,
⟨997,22158132,4707243⟩,
⟨1009,21737997,4662403⟩,
⟨1013,21600822,4647669⟩,
⟨1019,21397681,4625763⟩,
⟨1021,21330656,4618513⟩,
⟨1031,21000592,4582641⟩,
⟨1033,20935575,4575541⟩,
⟨1039,20742473,4554391⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample10 : WindowData := ⟨573440000,1146880000,1046,830799056,23946607275,3350752836117,1830506170,sample10c0 ++ sample10c1 ++ sample10c2 ++ sample10c3 ++ sample10c4 ++ sample10c5⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10r0 : sample10c0.all (fun r => decide (rowPass sample10 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10t0 : (sample10c0.map (rowRat sample10)).sum=(761477336:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10r1 : sample10c1.all (fun r => decide (rowPass sample10 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10t1 : (sample10c1.map (rowRat sample10)).sum=(9663034:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10r2 : sample10c2.all (fun r => decide (rowPass sample10 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10t2 : (sample10c2.map (rowRat sample10)).sum=(2622074:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10r3 : sample10c3.all (fun r => decide (rowPass sample10 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10t3 : (sample10c3.map (rowRat sample10)).sum=(1204617:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10r4 : sample10c4.all (fun r => decide (rowPass sample10 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10t4 : (sample10c4.map (rowRat sample10)).sum=(631268:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10r5 : sample10c5.all (fun r => decide (rowPass sample10 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10t5 : (sample10c5.map (rowRat sample10)).sum=(189588:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10_seq : sample10.rows.map PowerRow.q=primeSeq sample10.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10_ok : ValidWindow sample10 := by
  refine ⟨by decide,by decide,by decide,by decide,sample10_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample10c0 ++ sample10c1 ++ sample10c2 ++ sample10c3 ++ sample10c4 ++ sample10c5).all (fun r => decide (rowPass sample10 r))=true
    simp only [List.all_append,sample10r0,sample10r1,sample10r2,sample10r3,sample10r4,sample10r5,Bool.and_self]
  · have H : (775787917:ℚ)/1000000000+farRat sample10+(38:ℚ)/10000+quotaRat sample10< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample10c0 ++ sample10c1 ++ sample10c2 ++ sample10c3 ++ sample10c4 ++ sample10c5).map (rowRat sample10)).sum
      +farRat sample10+(38:ℚ)/10000+quotaRat sample10< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample10t0,sample10t1,sample10t2,sample10t3,sample10t4,sample10t5]
    have hs : ((761477336:ℚ)/1000000000+(9663034:ℚ)/1000000000+(2622074:ℚ)/1000000000+(1204617:ℚ)/1000000000+(631268:ℚ)/1000000000+(189588:ℚ)/1000000000)=(775787917:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c0 : List PowerRow := [
⟨5,184466445622,429495572⟩,
⟨7,107674415419,328137800⟩,
⟨11,52244561736,228570694⟩,
⟨13,39990793629,199976983⟩,
⟨17,26034612165,161352448⟩,
⟨19,21790320853,147615450⟩,
⟨23,16051101794,126692943⟩,
⟨29,11077266137,105248593⟩,
⟨31,9956132701,99780423⟩,
⟨37,7501474342,86611053⟩,
⟨41,6365246341,79782494⟩,
⟨43,5898204929,76799772⟩,
⟨47,5115791240,71524760⟩,
⟨53,4221122883,64970170⟩,
⟨59,3555544906,59628391⟩,
⟨61,3370867258,58059171⟩,
⟨67,2901013183,53861055⟩,
⟨71,2643966990,51419520⟩,
⟨73,2529023183,50289395⟩,
⟨79,2228774040,47209894⟩,
⟨83,2059417690,45380808⟩,
⟨89,1841812330,42916342⟩,
⟨97,1604850611,40060587⟩,
⟨101,1504371817,38786233⟩,
⟨103,1457907020,38182549⟩,
⟨107,1371688010,37036307⟩,
⟨109,1331640484,36491650⟩,
⟨113,1257024890,35454547⟩,
⟨127,1042757767,32291761⟩,
⟨131,992282458,31500516⟩,
⟨137,923669237,30391928⟩,
⟨139,902496874,30041586⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c1 : List PowerRow := [
⟨149,807553600,28417488⟩,
⟨151,790508003,28115975⟩,
⟨157,742728250,27253042⟩,
⟨163,699470205,26447500⟩,
⟨167,672857400,25939495⟩,
⟨173,635909952,25217256⟩,
⟨179,602149787,24538741⟩,
⟨181,591539387,24321583⟩,
⟨191,542770205,23297430⟩,
⟨193,533798922,23104089⟩,
⟨197,516563154,22728026⟩,
⟨199,508281689,22545104⟩,
⟨211,462825691,21513384⟩,
⟨223,423625024,20582154⟩,
⟨227,411744698,20291494⟩,
⟨229,406006153,20149595⟩,
⟨233,394911621,19872384⟩,
⟨239,379168932,19472261⟩,
⟨241,374146872,19342877⟩,
⟨251,350583468,18723875⟩,
⟨257,337579752,18373344⟩,
⟨263,325342043,18037241⟩,
⟨269,313809249,17714662⟩,
⟨271,310111964,17609997⟩,
⟨277,299434445,17304175⟩,
⟨281,292643765,17106834⟩,
⟨283,289341741,17010049⟩,
⟨293,273704032,16544003⟩,
⟨307,254008346,15937640⟩,
⟨311,248801369,15773439⟩,
⟨313,246262593,15692757⟩,
⟨317,241309582,15534143⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c2 : List PowerRow := [
⟨331,225187665,15006255⟩,
⟨337,218807169,14792132⟩,
⟨347,208805641,14450109⟩,
⟨349,206894385,14383824⟩,
⟨353,203156096,14253284⟩,
⟨359,197750810,14062390⟩,
⟨367,190899014,13816621⟩,
⟨373,186009556,13638533⟩,
⟨379,181320393,13465527⟩,
⟨383,178300003,13352903⟩,
⟨389,173920200,13187881⟩,
⟨397,168346688,12974849⟩,
⟨401,165667909,12871205⟩,
⟨409,160513696,12669400⟩,
⟨419,154428322,12426920⟩,
⟨421,153256194,12379669⟩,
⟨431,147606593,12149346⟩,
⟨433,146517248,12104431⟩,
⟨439,143326388,11971900⟩,
⟨443,141261374,11885343⟩,
⟨449,138253216,11758113⟩,
⟨457,134401300,11593158⟩,
⟨461,132540287,11512615⟩,
⟨463,131625430,11472813⟩,
⟨467,129826210,11394131⟩,
⟨479,124661563,11165195⟩,
⟨487,121401220,11018223⟩,
⟨491,119822672,10946355⟩,
⟨499,116763879,10805734⟩,
⟨503,115281764,10736935⟩,
⟨509,113115192,10635563⟩,
⟨521,108975540,10439136⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c3 : List PowerRow := [
⟨523,108309534,10407187⟩,
⟨541,102601513,10129241⟩,
⟨547,100806762,10040258⟩,
⟨557,97926690,9895792⟩,
⟨563,96262239,9811333⟩,
⟨569,94643276,9728478⟩,
⟨571,94113433,9701208⟩,
⟨577,92552486,9620421⟩,
⟨587,90042683,9489083⟩,
⟨593,88589424,9412196⟩,
⟨599,87173899,9336697⟩,
⟨601,86710209,9311832⟩,
⟨607,85342917,9238124⟩,
⟨613,84010318,9165715⟩,
⟨617,83140595,9118147⟩,
⟨619,82711206,9094571⟩,
⟨631,80208873,8955941⟩,
⟨641,78216169,8843991⟩,
⟨643,77827276,8821977⟩,
⟨647,77058853,8778318⟩,
⟨653,75929108,8713731⟩,
⟨659,74826034,8650205⟩,
⟨661,74464119,8629260⟩,
⟨673,72351125,8505947⟩,
⟨677,71668369,8465718⟩,
⟨683,70663682,8406170⟩,
⟨691,69359270,8328222⟩,
⟨701,67782965,8233042⟩,
⟨709,66563387,8158639⟩,
⟨719,65088335,8067735⟩,
⟨727,63946140,7996633⟩,
⟨733,63110705,7944225⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c4 : List PowerRow := [
⟨739,62292863,7892583⟩,
⟨743,61757156,7858573⟩,
⟨751,60707939,7791530⟩,
⟨757,59939896,7742086⟩,
⟨761,59436597,7709514⟩,
⟨769,58450368,7645284⟩,
⟨773,57967184,7613619⟩,
⟨787,56326118,7505073⟩,
⟨797,55199619,7429645⟩,
⟨809,53895407,7341350⟩,
⟨811,53682907,7326862⟩,
⟨821,52640540,7255381⟩,
⟨823,52436012,7241272⟩,
⟨827,52030809,7213239⟩,
⟨829,51830111,7199314⟩,
⟨839,50845234,7130585⟩,
⟨853,49516614,7036805⟩,
⟨857,49147347,7010517⟩,
⟨859,48964388,6997456⟩,
⟨863,48601774,6971498⟩,
⟨877,47366363,6882323⟩,
⟨881,47022741,6857313⟩,
⟨883,46852446,6844885⟩,
⟨887,46514847,6820180⟩,
⟨907,44884639,6699600⟩,
⟨911,44569728,6676057⟩,
⟨919,43950576,6629524⟩,
⟨929,43196071,6572372⟩,
⟨937,42607499,6527442⟩,
⟨941,42318084,6505236⟩,
⟨947,41889910,6472242⟩,
⟨953,41468732,6439622⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c5 : List PowerRow := [
⟨967,40512312,6364929⟩,
⟨971,40245620,6343944⟩,
⟨977,39850896,6312757⟩,
⟨983,39462424,6281913⟩,
⟨991,38953954,6241311⟩,
⟨997,38579548,6211244⟩,
⟨1009,37848052,6152077⟩,
⟨1013,37609216,6132636⟩,
⟨1019,37255526,6103731⟩,
⟨1021,37138829,6094164⟩,
⟨1031,36564154,6046831⟩,
⟨1033,36450952,6037463⟩,
⟨1039,36114742,6009555⟩,
⟨1049,35565475,5963680⟩,
⟨1051,35457250,5954600⟩,
⟨1061,34924064,5909659⟩,
⟨1063,34818990,5900762⟩,
⟨1069,34506830,5874252⟩,
⟨1087,33597126,5796303⟩,
⟨1091,33400256,5779296⟩,
⟨1093,33302523,5770834⟩,
⟨1097,33108445,5753994⟩,
⟨1103,32820755,5728941⟩,
⟨1109,32537106,5704131⟩,
⟨1117,32165056,5671425⟩,
⟨1123,31890533,5647171⟩,
⟨1129,31619798,5623149⟩,
⟨1151,30658357,5536999⟩,
⟨1153,30573313,5529314⟩,
⟨1163,30153786,5491247⟩,
⟨1171,29824856,5461214⟩,
⟨1181,29421822,5424189⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11c6 : List PowerRow := [
⟨1187,29184230,5402244⟩,
⟨1193,28949741,5380497⟩,
⟨1201,28641818,5351806⟩,
⟨1213,28189808,5309408⟩,
⟨1217,28041708,5295443⟩,
⟨1223,27821918,5274649⟩,
⟨1229,27604913,5254038⟩,
⟨1231,27533189,5247208⟩,
⟨1237,27319823,5226837⟩,
⟨1249,26901066,5186624⟩,
⟨1259,26560010,5153641⟩,
⟨1277,25963543,5095444⟩,
⟨1279,25898614,5089069⟩,
⟨1283,25769545,5076372⟩,
⟨1289,25577891,5057459⟩,
⟨1291,25514520,5051190⟩,
⟨1297,25325932,5032488⟩,
⟨1301,25201461,5020106⟩,
⟨1303,25139598,5013941⟩,
⟨1307,25016610,5001661⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample11 : WindowData := ⟨1146880000,2293760000,1318,1046741219,33865616781,5833999537894,2415367372,sample11c0 ++ sample11c1 ++ sample11c2 ++ sample11c3 ++ sample11c4 ++ sample11c5 ++ sample11c6⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r0 : sample11c0.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t0 : (sample11c0.map (rowRat sample11)).sum=(742064026:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r1 : sample11c1.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t1 : (sample11c1.map (rowRat sample11)).sum=(9979616:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r2 : sample11c2.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t2 : (sample11c2.map (rowRat sample11)).sum=(2704682:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r3 : sample11c3.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t3 : (sample11c3.map (rowRat sample11)).sum=(1239860:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r4 : sample11c4.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t4 : (sample11c4.map (rowRat sample11)).sum=(647740:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r5 : sample11c5.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t5 : (sample11c5.map (rowRat sample11)).sum=(426269:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11r6 : sample11c6.all (fun r => decide (rowPass sample11 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11t6 : (sample11c6.map (rowRat sample11)).sum=(176748:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11_seq : sample11.rows.map PowerRow.q=primeSeq sample11.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11_ok : ValidWindow sample11 := by
  refine ⟨by decide,by decide,by decide,by decide,sample11_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample11c0 ++ sample11c1 ++ sample11c2 ++ sample11c3 ++ sample11c4 ++ sample11c5 ++ sample11c6).all (fun r => decide (rowPass sample11 r))=true
    simp only [List.all_append,sample11r0,sample11r1,sample11r2,sample11r3,sample11r4,sample11r5,sample11r6,Bool.and_self]
  · have H : (757238941:ℚ)/1000000000+farRat sample11+(38:ℚ)/10000+quotaRat sample11< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample11c0 ++ sample11c1 ++ sample11c2 ++ sample11c3 ++ sample11c4 ++ sample11c5 ++ sample11c6).map (rowRat sample11)).sum
      +farRat sample11+(38:ℚ)/10000+quotaRat sample11< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample11t0,sample11t1,sample11t2,sample11t3,sample11t4,sample11t5,sample11t6]
    have hs : ((742064026:ℚ)/1000000000+(9979616:ℚ)/1000000000+(2704682:ℚ)/1000000000+(1239860:ℚ)/1000000000+(647740:ℚ)/1000000000+(426269:ℚ)/1000000000+(176748:ℚ)/1000000000)=(757238941:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c0 : List PowerRow := [
⟨5,321174736290,566722804⟩,
⟨7,187472045991,432980423⟩,
⟨11,90963065296,301600838⟩,
⟨13,69628015841,263871211⟩,
⟨17,45328892570,212905831⟩,
⟨19,37939152186,194779754⟩,
⟨23,27946591416,167172341⟩,
⟨29,19286640551,138876350⟩,
⟨31,17334633862,131661057⟩,
⟨37,13060825427,114283969⟩,
⟨41,11082537574,105273632⟩,
⟨43,10269371246,101337907⟩,
⟨47,8907109892,94377487⟩,
⟨53,7349401807,85728653⟩,
⟨59,6190563241,78680133⟩,
⟨61,5869020780,76609535⟩,
⟨67,5050957321,71070088⟩,
⟨71,4603413905,67848463⟩,
⟨73,4403285113,66357254⟩,
⟨79,3880520992,62293828⟩,
⟨83,3585654460,59880335⟩,
⟨89,3206781523,56628452⟩,
⟨97,2794207206,52860262⟩,
⟨101,2619263465,51178741⟩,
⟨103,2538363555,50382175⟩,
⟨107,2388247539,48869700⟩,
⟨109,2318520747,48151021⟩,
⟨113,2188607452,46782555⟩,
⟨127,1815546722,42609233⟩,
⟨131,1727664105,41565179⟩,
⟨137,1608201548,40102389⟩,
⟨139,1571338324,39640111⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c1 : List PowerRow := [
⟨149,1406032482,37497100⟩,
⟨151,1376354375,37099251⟩,
⟨157,1293164993,35960604⟩,
⟨163,1217848362,34897685⟩,
⟨167,1171512777,34227369⟩,
⟨173,1107183534,33274368⟩,
⟨179,1048403673,32379063⟩,
⟨181,1029929893,32092521⟩,
⟨191,945017815,30741143⟩,
⟨193,929397905,30486029⟩,
⟨197,899388689,29989810⟩,
⟨199,884969822,29748443⟩,
⟨211,805826332,28387081⟩,
⟨223,737574006,27158314⟩,
⟨227,716889157,26774786⟩,
⟨229,706897770,26587550⟩,
⟨233,687581067,26221768⟩,
⟨239,660171455,25693802⟩,
⟨241,651427541,25523079⟩,
⟨251,610401271,24706301⟩,
⟨257,587760486,24243773⟩,
⟨263,566453397,23800282⟩,
⟨269,546373636,23374637⟩,
⟨271,539936290,23236530⟩,
⟨277,521345649,22832995⟩,
⟨281,509522388,22572603⟩,
⟨283,503773231,22444894⟩,
⟨293,476546398,21829943⟩,
⟨307,442254217,21029842⟩,
⟨311,433188343,20813178⟩,
⟨313,428768077,20706716⟩,
⟨317,420144385,20497424⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c2 : List PowerRow := [
⟨331,392074497,19800872⟩,
⟨337,380965407,19518336⟩,
⟨347,363551737,19067033⟩,
⟨349,360224047,18979570⟩,
⟨353,353715308,18807321⟩,
⟨359,344304157,18555435⟩,
⟨367,332374488,18231141⟩,
⟨373,323861448,17996151⟩,
⟨379,315697140,17767869⟩,
⟨383,310438335,17619261⟩,
⟨389,302812655,17401514⟩,
⟨397,293108608,17120415⟩,
⟨401,288444583,16983657⟩,
⟨409,279470577,16717374⟩,
⟨419,268875324,16397419⟩,
⟨421,266834531,16335071⟩,
⟨431,256998005,16031158⟩,
⟨433,255101346,15971893⟩,
⟨439,249545735,15797017⟩,
⟨443,245950337,15682804⟩,
⟨449,240712830,15514923⟩,
⟨457,234006254,15297263⟩,
⟨461,230766043,15190986⟩,
⟨463,229173184,15138468⟩,
⟨467,226040560,15034646⟩,
⟨479,217048387,14732563⟩,
⟨487,211371800,14538632⟩,
⟨491,208623389,14443802⟩,
⟨499,203297721,14258251⟩,
⟨503,200717208,14167471⟩,
⟨509,196944988,14033709⟩,
⟨521,189737436,13774522⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c3 : List PowerRow := [
⟨523,188577851,13732366⟩,
⟨541,178639609,13365613⟩,
⟨547,175514767,13248199⟩,
⟨557,170500270,13057576⟩,
⟨563,167602292,12946131⟩,
⟨569,164783513,12836804⟩,
⟨571,163861004,12800821⟩,
⟨577,161143237,12694221⟩,
⟨587,156773416,12520920⟩,
⟨593,154243146,12419467⟩,
⟨599,151778574,12319845⟩,
⟨601,150971243,12287036⟩,
⟨607,148590649,12189777⟩,
⟨613,146270459,12094233⟩,
⟨617,144756183,12031467⟩,
⟨619,144008573,12000358⟩,
⟨631,139651759,11817435⟩,
⟨641,136182260,11669716⟩,
⟨643,135505158,11640669⟩,
⟨647,134167255,11583059⟩,
⟨653,132200256,11497837⟩,
⟨659,130279691,11414013⟩,
⟨661,129649561,11386377⟩,
⟨673,125970624,11223664⟩,
⟨677,124781877,11170581⟩,
⟨683,123032616,11092007⟩,
⟨691,120761503,10989154⟩,
⟨701,118016996,10863563⟩,
⟨709,115893588,10765389⟩,
⟨719,113325374,10645440⟩,
⟨727,111336696,10551621⟩,
⟨733,109882119,10482468⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c4 : List PowerRow := [
⟨739,108458173,10414326⟩,
⟨743,107525454,10369449⟩,
⟨751,105698661,10280986⟩,
⟨757,104361420,10215744⟩,
⟨761,103485126,10172764⟩,
⟨769,101768000,10088013⟩,
⟨773,100926728,10046230⟩,
⟨787,98069467,9903003⟩,
⟨797,96108118,9803475⟩,
⟨809,93837354,9686969⟩,
⟨811,93467369,9667853⟩,
⟨821,91652504,9573532⟩,
⟨823,91296399,9554915⟩,
⟨827,90590899,9517926⟩,
⟨829,90241465,9499551⟩,
⟨839,88526694,9408863⟩,
⟨853,86213432,9285119⟩,
⟨857,85570500,9250433⟩,
⟨859,85251950,9233199⟩,
⟨863,84620602,9198946⟩,
⟨877,82469628,9081279⟩,
⟨881,81871346,9048279⟩,
⟨883,81574846,9031880⟩,
⟨887,80987053,8999281⟩,
⟨907,78148694,8840175⟩,
⟨911,77600404,8809110⟩,
⟨919,76522397,8747709⟩,
⟨929,75208728,8672297⟩,
⟨937,74183965,8613012⟩,
⟨941,73680063,8583710⟩,
⟨947,72934569,8540174⟩,
⟨953,72201255,8497133⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c5 : List PowerRow := [
⟨967,70536032,8398574⟩,
⟨971,70071694,8370884⟩,
⟨977,69384439,8329733⟩,
⟨983,68708071,8289034⟩,
⟨991,67822773,8235459⟩,
⟨997,67170895,8195786⟩,
⟨1009,65897285,8117715⟩,
⟨1013,65481448,8092061⟩,
⟨1019,64865638,8053921⟩,
⟨1021,64662456,8041297⟩,
⟨1031,63661889,7978841⟩,
⟨1033,63464794,7966480⟩,
⟨1039,62879418,7929655⟩,
⟨1049,61923088,7869123⟩,
⟨1051,61734657,7857141⟩,
⟨1061,60806327,7797842⟩,
⟨1063,60623382,7786102⟩,
⟨1069,60079880,7751122⟩,
⟨1087,58495993,7648268⟩,
⟨1091,58153223,7625826⟩,
⟨1093,57983060,7614661⟩,
⟨1097,57645151,7592441⟩,
⟨1103,57144254,7559382⟩,
⟨1109,56650391,7526646⟩,
⟨1117,56002615,7483490⟩,
⟨1123,55524643,7451486⟩,
⟨1129,55053265,7419789⟩,
⟨1151,53379299,7306114⟩,
⟨1153,53231229,7295974⟩,
⟨1163,52500791,7245743⟩,
⟨1171,51928091,7206115⟩,
⟨1181,51226366,7157260⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c6 : List PowerRow := [
⟨1187,50812696,7128303⟩,
⟨1193,50404426,7099608⟩,
⟨1201,49868301,7061750⟩,
⟨1213,49081306,7005806⟩,
⟨1217,48823450,6987378⟩,
⟨1223,48440772,6959941⟩,
⟨1229,48062945,6932745⟩,
⟨1231,47938065,6923733⟩,
⟨1237,47566574,6896853⟩,
⟨1249,46837476,6843792⟩,
⟨1259,46243662,6800270⟩,
⟨1277,45205154,6723478⟩,
⟨1279,45092106,6715066⟩,
⟨1283,44867383,6698312⟩,
⟨1289,44533694,6673357⟩,
⟨1291,44423360,6665086⟩,
⟨1297,44095008,6640408⟩,
⟨1301,43878292,6624070⟩,
⟨1303,43770582,6615934⟩,
⟨1307,43556447,6599731⟩,
⟨1319,42924151,6551653⟩,
⟨1321,42820219,6543716⟩,
⟨1327,42510862,6520036⟩,
⟨1361,40824454,6389402⟩,
⟨1367,40538135,6366957⟩,
⟨1373,40255065,6344688⟩,
⟨1381,39882604,6315268⟩,
⟨1399,39064750,6250180⟩,
⟨1409,38622093,6214668⟩,
⟨1423,38015924,6165706⟩,
⟨1427,37845568,6151876⟩,
⟨1429,37760855,6144987⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c7 : List PowerRow := [
⟨1433,37592351,6131261⟩,
⟨1439,37341875,6110800⟩,
⟨1447,37012101,6083758⟩,
⟨1451,36848985,6070337⟩,
⟨1453,36767864,6063652⟩,
⟨1459,36526236,6043694⟩,
⟨1471,36050651,6004220⟩,
⟨1481,35661967,5971765⟩,
⟨1483,35585047,5965321⟩,
⟨1487,35432014,5952480⟩,
⟨1489,35355898,5946083⟩,
⟨1493,35204461,5933335⟩,
⟨1499,34979273,5914328⟩,
⟨1511,34535858,5876722⟩,
⟨1523,34101505,5839650⟩,
⟨1531,33816845,5815226⟩,
⟨1543,33397035,5779017⟩,
⟨1549,33190296,5761102⟩,
⟨1553,33053622,5749228⟩,
⟨1559,32850320,5731520⟩,
⟨1567,32582394,5708099⟩,
⟨1571,32449760,5696470⟩,
⟨1579,32187110,5673369⟩,
⟨1583,32057077,5661897⟩,
⟨1597,31608619,5622155⟩,
⟨1601,31482358,5610915⟩,
⟨1607,31294498,5594149⟩,
⟨1609,31232282,5588585⟩,
⟨1613,31108452,5577496⟩,
⟨1619,30924197,5560953⟩,
⟨1621,30863173,5555464⟩,
⟨1627,30681268,5539068⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12c8 : List PowerRow := [
⟨1637,30381940,5511982⟩,
⟨1657,29797332,5458694⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample12 : WindowData := ⟨2293760000,4587520000,1661,1318811295,47893214550,10157583167966,3187096354,sample12c0 ++ sample12c1 ++ sample12c2 ++ sample12c3 ++ sample12c4 ++ sample12c5 ++ sample12c6 ++ sample12c7 ++ sample12c8⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r0 : sample12c0.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t0 : (sample12c0.map (rowRat sample12)).sum=(723963867:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r1 : sample12c1.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t1 : (sample12c1.map (rowRat sample12)).sum=(10238861:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r2 : sample12c2.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t2 : (sample12c2.map (rowRat sample12)).sum=(2789342:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r3 : sample12c3.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t3 : (sample12c3.map (rowRat sample12)).sum=(1277253:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r4 : sample12c4.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t4 : (sample12c4.map (rowRat sample12)).sum=(666244:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r5 : sample12c5.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t5 : (sample12c5.map (rowRat sample12)).sum=(437501:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r6 : sample12c6.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t6 : (sample12c6.map (rowRat sample12)).sum=(275758:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r7 : sample12c7.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t7 : (sample12c7.map (rowRat sample12)).sum=(198737:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12r8 : sample12c8.all (fun r => decide (rowPass sample12 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12t8 : (sample12c8.map (rowRat sample12)).sum=(11022:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12_seq : sample12.rows.map PowerRow.q=primeSeq sample12.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12_ok : ValidWindow sample12 := by
  refine ⟨by decide,by decide,by decide,by decide,sample12_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample12c0 ++ sample12c1 ++ sample12c2 ++ sample12c3 ++ sample12c4 ++ sample12c5 ++ sample12c6 ++ sample12c7 ++ sample12c8).all (fun r => decide (rowPass sample12 r))=true
    simp only [List.all_append,sample12r0,sample12r1,sample12r2,sample12r3,sample12r4,sample12r5,sample12r6,sample12r7,sample12r8,Bool.and_self]
  · have H : (739858585:ℚ)/1000000000+farRat sample12+(38:ℚ)/10000+quotaRat sample12< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample12c0 ++ sample12c1 ++ sample12c2 ++ sample12c3 ++ sample12c4 ++ sample12c5 ++ sample12c6 ++ sample12c7 ++ sample12c8).map (rowRat sample12)).sum
      +farRat sample12+(38:ℚ)/10000+quotaRat sample12< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample12t0,sample12t1,sample12t2,sample12t3,sample12t4,sample12t5,sample12t6,sample12t7,sample12t8]
    have hs : ((723963867:ℚ)/1000000000+(10238861:ℚ)/1000000000+(2789342:ℚ)/1000000000+(1277253:ℚ)/1000000000+(666244:ℚ)/1000000000+(437501:ℚ)/1000000000+(275758:ℚ)/1000000000+(198737:ℚ)/1000000000+(11022:ℚ)/1000000000)=(739858585:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c0 : List PowerRow := [
⟨5,559197695187,747795223⟩,
⟨7,326407790479,571321093⟩,
⟨11,158375895465,397964692⟩,
⟨13,121229416823,348180150⟩,
⟨17,78922185920,280930928⟩,
⟨19,66055900613,257013425⟩,
⟨23,48657841799,220585226⟩,
⟨29,33579991590,183248443⟩,
⟨31,30181350545,173727806⟩,
⟨37,22740217865,150798601⟩,
⟨41,19295818656,138909391⟩,
⟨43,17880013845,133716169⟩,
⟨47,15508179067,124531840⟩,
⟨53,12796051766,113119635⟩,
⟨59,10778396632,103819058⟩,
⟨61,10218558691,101086887⟩,
⟨67,8794227481,93777543⟩,
⟨71,8015009136,89526584⟩,
⟨73,7666564671,87558922⟩,
⟨79,6756379471,82197199⟩,
⟨83,6242987019,79012576⟩,
⟨89,5583330922,74721690⟩,
⟨97,4864997315,69749533⟩,
⟨101,4560402569,67530753⟩,
⟨103,4419547645,66479679⟩,
⟨107,4158180481,64483956⟩,
⟨109,4036779085,63535653⟩,
⟨113,3810586900,61729952⟩,
⟨127,3161050443,56223220⟩,
⟨131,3008037919,54845583⟩,
⟨137,2800041527,52915419⟩,
⟨139,2735858926,52305439⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c1 : List PowerRow := [
⟨149,2448044738,49477720⟩,
⟨151,2396372152,48952755⟩,
⟨157,2251531026,47450301⟩,
⟨163,2120397154,46047771⟩,
⟨167,2039722215,45163284⟩,
⟨173,1927718498,43905792⟩,
⟨179,1825376816,42724429⟩,
⟨181,1793212097,42346336⟩,
⟨191,1645371582,40563181⟩,
⟨193,1618175738,40226556⟩,
⟨197,1565926660,39571792⟩,
⟨199,1540821953,39253305⟩,
⟨211,1403025135,37456978⟩,
⟨223,1284190932,35835610⟩,
⟨227,1248176519,35329542⟩,
⟨229,1230780504,35082482⟩,
⟨233,1197148171,34599830⟩,
⟨239,1149425263,33903175⟩,
⟨241,1134201224,33677905⟩,
⟨251,1062770340,32600159⟩,
⟨257,1023350445,31989850⟩,
⟨263,986252648,31404660⟩,
⟨269,951291753,30843018⟩,
⟨271,940083683,30660785⟩,
⟨277,907715496,30128318⟩,
⟨281,887130004,29784728⟩,
⟨283,877120140,29616215⟩,
⟨293,829715470,28804783⟩,
⟨307,770009315,27749042⟩,
⟨311,754224711,27463152⟩,
⟨313,746528582,27322676⟩,
⟨317,731513862,27046513⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c2 : List PowerRow := [
⟨331,682641348,26127407⟩,
⟨337,663299299,25754598⟩,
⟨347,632980339,25159101⟩,
⟨349,627186493,25043692⟩,
⟨353,615854120,24816409⟩,
⟨359,599468355,24484043⟩,
⟨367,578697595,24056135⟩,
⟨373,563875531,23746064⟩,
⟨379,549660646,23444843⟩,
⟨383,540504534,23248754⟩,
⟨389,527227455,22961435⟩,
⟨397,510331727,22590523⟩,
⟨401,502211189,22410069⟩,
⟨409,486586536,22058707⟩,
⟨419,468139130,21636524⟩,
⟨421,464585902,21554255⟩,
⟨431,447459515,21153239⟩,
⟨433,444157240,21075039⟩,
⟨439,434484360,20844289⟩,
⟨443,428224409,20693584⟩,
⟨449,419105379,20472064⟩,
⟨457,407428552,20184860⟩,
⟨461,401787017,20044626⟩,
⟨463,399013688,19975327⟩,
⟨467,393559474,19838334⟩,
⟨479,377903191,19439733⟩,
⟨487,368019679,19183839⟩,
⟨491,363234418,19058710⟩,
⟨499,353961892,18813875⟩,
⟨503,349468957,18694089⟩,
⟨509,342901140,18517590⟩,
⟨521,330352063,18175590⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c3 : List PowerRow := [
⟨523,328333108,18119965⟩,
⟨541,311029625,17636032⟩,
⟨547,305588958,17481103⟩,
⟨557,296858213,17229574⟩,
⟨563,291812539,17082522⟩,
⟨569,286904760,16938264⟩,
⟨571,285298578,16890784⟩,
⟨577,280566671,16750125⟩,
⟨587,272958372,16521452⟩,
⟨593,268552915,16387585⟩,
⟨599,264261846,16256133⟩,
⟨601,262856200,16212841⟩,
⟨607,258711346,16084507⟩,
⟨613,254671661,15958436⟩,
⟨617,252035153,15875616⟩,
⟨619,250733488,15834567⟩,
⟨631,243147834,15593199⟩,
⟨641,237107086,15398282⟩,
⟨643,235928183,15359954⟩,
⟨647,233598759,15283938⟩,
⟨653,230174014,15171487⟩,
⟨659,226830117,15060881⟩,
⟨661,225732996,15024414⟩,
⟨673,219327596,14809713⟩,
⟨677,217257867,14739670⟩,
⟨683,214212226,14635991⟩,
⟨691,210257988,14500276⟩,
⟨701,205479524,14334557⟩,
⟨709,201782456,14205016⟩,
⟨719,197310936,14046742⟩,
⟨727,193848446,13922947⟩,
⟨733,191315881,13831699⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c4 : List PowerRow := [
⟨739,188836647,13741785⟩,
⟨743,187212688,13682569⟩,
⟨751,184032058,13565842⟩,
⟨757,181703785,13479755⟩,
⟨761,180178070,13423043⟩,
⟨769,177188380,13311213⟩,
⟨773,175723640,13256080⟩,
⟨787,170748859,13067091⟩,
⟨797,167333951,12935763⟩,
⟨809,163380322,12782032⟩,
⟨811,162736141,12756808⟩,
⟨821,159576277,12632351⟩,
⟨823,158956263,12607786⟩,
⟨827,157727916,12558978⟩,
⟨829,157119516,12534733⟩,
⟨839,154133927,12415069⟩,
⟨853,150106304,12251788⟩,
⟨857,148986894,12206019⟩,
⟨859,148432267,12183279⟩,
⟨863,147333026,12138082⟩,
⟨877,143587962,11982820⟩,
⟨881,142546293,11939276⟩,
⟨883,142030055,11917637⟩,
⟨887,141006648,11874623⟩,
⟨907,136064779,11664681⟩,
⟨911,135110151,11623690⟩,
⟨919,133233232,11542671⟩,
⟨929,130946001,11443164⟩,
⟨937,129161784,11364937⟩,
⟨941,128284440,11326273⟩,
⟨947,126986460,11268827⟩,
⟨953,125709686,11212034⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c5 : List PowerRow := [
⟨967,122810365,11081984⟩,
⟨971,122001905,11045448⟩,
⟨977,120805325,10991148⟩,
⟨983,119627700,10937445⟩,
⟨991,118086305,10866753⟩,
⟨997,116951320,10814404⟩,
⟨1009,114733836,10711389⟩,
⟨1013,114009822,10677539⟩,
⟨1019,112937635,10627212⟩,
⟨1021,112583875,10610555⟩,
⟨1031,110841787,10528143⟩,
⟨1033,110498623,10511833⟩,
⟨1039,109479424,10463242⟩,
⟨1049,107814358,10383370⟩,
⟨1051,107486281,10367560⟩,
⟨1061,105869965,10289314⟩,
⟨1063,105551439,10273823⟩,
⟨1069,104605147,10227666⟩,
⟨1087,101847439,10091950⟩,
⟨1091,101250641,10062338⟩,
⟨1093,100954370,10047606⟩,
⟨1097,100366037,10018286⟩,
⟨1103,99493925,9974665⟩,
⟨1109,98634060,9931469⟩,
⟨1117,97506216,9874524⟩,
⟨1123,96674019,9832295⟩,
⟨1129,95853301,9790470⟩,
⟨1151,92938758,9640475⟩,
⟨1153,92680953,9627095⟩,
⟨1163,91409185,9560816⟩,
⟨1171,90412057,9508526⟩,
⟨1181,89190284,9444061⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c6 : List PowerRow := [
⟨1187,88470042,9405852⟩,
⟨1193,87759203,9367989⟩,
⟨1201,86825755,9318034⟩,
⟨1213,85455516,9244216⟩,
⟨1217,85006563,9219901⟩,
⟨1223,84340282,9183697⟩,
⟨1229,83682447,9147812⟩,
⟨1231,83465019,9135920⟩,
⟨1237,82818214,9100452⟩,
⟨1249,81548782,9030437⟩,
⟨1259,80514892,8973010⟩,
⟨1277,78706744,8871683⟩,
⟨1279,78509916,8860583⟩,
⟨1283,78118651,8838476⟩,
⟨1289,77537664,8805548⟩,
⟨1291,77345561,8794633⟩,
⟨1297,76773868,8762070⟩,
⟨1301,76396543,8740512⟩,
⟨1303,76209010,8729778⟩,
⟨1307,75836179,8708398⟩,
⟨1319,74735288,8644958⟩,
⟨1321,74554330,8634485⟩,
⟨1327,74015709,8603239⟩,
⟨1361,71079503,8430867⟩,
⟨1367,70580992,8401250⟩,
⟨1373,70088138,8371866⟩,
⟨1381,69439646,8333046⟩,
⟨1399,68015679,8247162⟩,
⟨1409,67244968,8200303⟩,
⟨1423,66189567,8135698⟩,
⟨1427,65892961,8117448⟩,
⟨1429,65745467,8108358⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c7 : List PowerRow := [
⟨1433,65452084,8090247⟩,
⟨1439,65015980,8063249⟩,
⟨1447,64441810,8027566⟩,
⟨1451,64157809,8009857⟩,
⟨1453,64016570,8001036⟩,
⟨1459,63595870,7974702⟩,
⟨1471,62767829,7922615⟩,
⟨1481,62091091,7879790⟩,
⟨1483,61957166,7871288⟩,
⟨1487,61690719,7854344⟩,
⟨1489,61558194,7845903⟩,
⟨1493,61294526,7829083⟩,
⟨1499,60902451,7804003⟩,
⟨1511,60130420,7754381⟩,
⟨1523,59374168,7705464⟩,
⟨1531,58878546,7673236⟩,
⟨1543,58147614,7625459⟩,
⟨1549,57787661,7601820⟩,
⟨1553,57549699,7586152⟩,
⟨1559,57195729,7562786⟩,
⟨1567,56729243,7531882⟩,
⟨1571,56498314,7516536⟩,
⟨1579,56041013,7486055⟩,
⟨1583,55814613,7470918⟩,
⟨1597,55033802,7418478⟩,
⟨1601,54813969,7403646⟩,
⟨1607,54486885,7381524⟩,
⟨1609,54378561,7374183⟩,
⟨1613,54162961,7359549⟩,
⟨1619,53842154,7337722⟩,
⟨1621,53735904,7330478⟩,
⟨1627,53419190,7308844⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c8 : List PowerRow := [
⟨1637,52898030,7273104⟩,
⟨1657,51880168,7202789⟩,
⟨1663,51581003,7181992⟩,
⟨1667,51383114,7168202⟩,
⟨1669,51284632,7161329⟩,
⟨1693,50126369,7079998⟩,
⟨1697,49937459,7066645⟩,
⟨1699,49843437,7059989⟩,
⟨1709,49377612,7026921⟩,
⟨1721,48827894,6987696⟩,
⟨1723,48737241,6981207⟩,
⟨1733,48288052,6948961⟩,
⟨1741,47933523,6923404⟩,
⟨1747,47670393,6904375⟩,
⟨1753,47409603,6885464⟩,
⟨1759,47151123,6866668⟩,
⟨1777,46389266,6810967⟩,
⟨1783,46139750,6792625⟩,
⟨1787,45974615,6780459⟩,
⟨1789,45892407,6774394⟩,
⟨1801,45404139,6738260⟩,
⟨1811,45003663,6708477⟩,
⟨1823,44530617,6673127⟩,
⟨1831,44219725,6649792⟩,
⟨1847,43608420,6603668⟩,
⟨1861,43084711,6563895⟩,
⟨1867,42863386,6547014⟩,
⟨1871,42716860,6535814⟩,
⟨1873,42643902,6530230⟩,
⟨1877,42498593,6519095⟩,
⟨1879,42426239,6513543⟩,
⟨1889,42067456,6485943⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13c9 : List PowerRow := [
⟨1901,41643382,6453169⟩,
⟨1907,41433944,6436921⟩,
⟨1913,41226212,6420765⟩,
⟨1931,40613063,6372838⟩,
⟨1933,40545851,6367563⟩,
⟨1949,40014597,6325710⟩,
⟨1951,39948985,6320521⟩,
⟨1973,39238649,6264077⟩,
⟨1979,39048478,6248879⟩,
⟨1987,38797237,6228743⟩,
⟨1993,38610525,6213737⟩,
⟨1997,38486860,6203778⟩,
⟨1999,38425269,6198812⟩,
⟨2003,38302566,6188907⟩,
⟨2011,38059061,6169203⟩,
⟨2017,37878079,6154517⟩,
⟨2027,37579534,6130215⟩,
⟨2029,37520283,6125381⟩,
⟨2039,37226296,6101336⟩,
⟨2053,36820957,6068028⟩,
⟨2063,36535800,6044486⟩,
⟨2069,36366424,6030459⟩,
⟨2081,36031476,6002623⟩,
⟨2083,35976139,5998012⟩,
⟨2087,35865878,5988813⟩,
⟨2089,35810953,5984226⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample13 : WindowData := ⟨4587520000,9175040000,2093,1661598112,67731233563,17685379497200,4205398852,sample13c0 ++ sample13c1 ++ sample13c2 ++ sample13c3 ++ sample13c4 ++ sample13c5 ++ sample13c6 ++ sample13c7 ++ sample13c8 ++ sample13c9⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r0 : sample13c0.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t0 : (sample13c0.map (rowRat sample13)).sum=(707511250:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r1 : sample13c1.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t1 : (sample13c1.map (rowRat sample13)).sum=(10091165:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r2 : sample13c2.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t2 : (sample13c2.map (rowRat sample13)).sum=(2875050:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r3 : sample13c3.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t3 : (sample13c3.map (rowRat sample13)).sum=(1315772:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r4 : sample13c4.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t4 : (sample13c4.map (rowRat sample13)).sum=(685803:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r5 : sample13c5.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t5 : (sample13c5.map (rowRat sample13)).sum=(449855:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r6 : sample13c6.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t6 : (sample13c6.map (rowRat sample13)).sum=(283151:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r7 : sample13c7.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t7 : (sample13c7.map (rowRat sample13)).sum=(203734:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r8 : sample13c8.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t8 : (sample13c8.map (rowRat sample13)).sum=(173498:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13r9 : sample13c9.all (fun r => decide (rowPass sample13 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13t9 : (sample13c9.map (rowRat sample13)).sum=(92230:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13_seq : sample13.rows.map PowerRow.q=primeSeq sample13.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13_ok : ValidWindow sample13 := by
  refine ⟨by decide,by decide,by decide,by decide,sample13_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample13c0 ++ sample13c1 ++ sample13c2 ++ sample13c3 ++ sample13c4 ++ sample13c5 ++ sample13c6 ++ sample13c7 ++ sample13c8 ++ sample13c9).all (fun r => decide (rowPass sample13 r))=true
    simp only [List.all_append,sample13r0,sample13r1,sample13r2,sample13r3,sample13r4,sample13r5,sample13r6,sample13r7,sample13r8,sample13r9,Bool.and_self]
  · have H : (723681508:ℚ)/1000000000+farRat sample13+(38:ℚ)/10000+quotaRat sample13< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample13c0 ++ sample13c1 ++ sample13c2 ++ sample13c3 ++ sample13c4 ++ sample13c5 ++ sample13c6 ++ sample13c7 ++ sample13c8 ++ sample13c9).map (rowRat sample13)).sum
      +farRat sample13+(38:ℚ)/10000+quotaRat sample13< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample13t0,sample13t1,sample13t2,sample13t3,sample13t4,sample13t5,sample13t6,sample13t7,sample13t8,sample13t9]
    have hs : ((707511250:ℚ)/1000000000+(10091165:ℚ)/1000000000+(2875050:ℚ)/1000000000+(1315772:ℚ)/1000000000+(685803:ℚ)/1000000000+(449855:ℚ)/1000000000+(283151:ℚ)/1000000000+(203734:ℚ)/1000000000+(173498:ℚ)/1000000000+(92230:ℚ)/1000000000)=(723681508:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c0 : List PowerRow := [
⟨5,973619737078,986721713⟩,
⟨7,568308971730,753862701⟩,
⟨11,275748450019,525117559⟩,
⟨13,211072674206,459426463⟩,
⟨17,137411506819,370690581⟩,
⟨19,115010002974,339131248⟩,
⟨23,84718223174,291063951⟩,
⟨29,58466161189,241797770⟩,
⟨31,52548783436,229235215⟩,
⟨37,39593018943,198979947⟩,
⟨41,33595971600,183292040⟩,
⟨43,31130912249,176439543⟩,
⟨47,27001308044,164320748⟩,
⟨53,22279220145,149262253⟩,
⟨59,18766278518,136990068⟩,
⟨61,17791544049,133384947⟩,
⟨67,15311639375,123740210⟩,
⟨71,13954941437,118131036⟩,
⟨73,13348264386,115534690⟩,
⟨79,11763539908,108459854⟩,
⟨83,10869671732,104257718⟩,
⟨89,9721143758,98595861⟩,
⟨97,8470452305,92035061⟩,
⟨101,7940122051,89107363⟩,
⟨103,7694879384,87720462⟩,
⟨107,7239812719,85087090⟩,
⟨109,7028440612,83835796⟩,
⟨113,6634617145,81453160⟩,
⟨127,5503708487,74186984⟩,
⟨131,5237298210,72369180⟩,
⟨137,4875155456,69822314⟩,
⟨139,4763407058,69017441⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c1 : List PowerRow := [
⟨149,4262293451,65286243⟩,
⟨151,4172326254,64593547⟩,
⟨157,3920143206,62611047⟩,
⟨163,3691825874,60760398⟩,
⟨167,3551362646,59593311⟩,
⟨173,3356352848,57934039⟩,
⟨179,3178165630,56375222⟩,
⟨181,3122163602,55876325⟩,
⟨191,2864758315,53523438⟩,
⟨193,2817407601,53079258⟩,
⟨197,2726436671,52215292⟩,
⟨199,2682726838,51795047⟩,
⟨211,2442808642,49424778⟩,
⟨223,2235906278,47285371⟩,
⟨227,2173201543,46617610⟩,
⟨229,2142913321,46291612⟩,
⟨233,2084356028,45654749⟩,
⟨239,2001265621,44735508⟩,
⟨241,1974759029,44438261⟩,
⟨251,1850390636,43016168⟩,
⟨257,1781756612,42210859⟩,
⟨263,1717165596,41438697⟩,
⟨269,1656295143,40697607⟩,
⟨271,1636780758,40457148⟩,
⟨277,1580424472,39754553⟩,
⟨281,1544583049,39301184⟩,
⟨283,1527154863,39078829⟩,
⟨293,1444618539,38008138⟩,
⟨307,1340664086,36615081⟩,
⟨311,1313181494,36237847⟩,
⟨313,1299781754,36052487⟩,
⟨317,1273639609,35688088⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c2 : List PowerRow := [
⟨331,1188547619,34475319⟩,
⟨337,1154871157,33983396⟩,
⟨347,1102082780,33197633⟩,
⟨349,1091995109,33045350⟩,
⟨353,1072264302,32745448⟩,
⟨359,1043735028,32306889⟩,
⟨367,1007571034,31742260⟩,
⟨373,981764322,31333119⟩,
⟨379,957014770,30935656⟩,
⟨383,941073053,30676915⟩,
⟨389,917956316,30297794⟩,
⟨397,888539145,29808374⟩,
⟨401,874400466,29570264⟩,
⟨409,847196365,29106638⟩,
⟨419,815077566,28549564⟩,
⟨421,808891037,28441010⟩,
⟨431,779072266,27911867⟩,
⟨433,773322671,27808680⟩,
⟨439,756481208,27504204⟩,
⟨443,745582000,27305348⟩,
⟨449,729704847,27013050⟩,
⟨457,709374310,26634082⟩,
⟨461,699551828,26449043⟩,
⟨463,694723182,26357602⟩,
⟨467,685226843,26176838⟩,
⟨479,657967671,25650881⟩,
⟨487,640759478,25313228⟩,
⟨491,632427854,25148119⟩,
⟨499,616283448,24825057⟩,
⟨503,608460795,24666999⟩,
⟨509,597025560,24434107⟩,
⟨521,575176348,23982835⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c3 : List PowerRow := [
⟨523,571661144,23909437⟩,
⟨541,541534029,23270884⟩,
⟨547,532061279,23066454⟩,
⟨557,516860168,22734559⟩,
⟨563,508075139,22540523⟩,
⟨569,499530201,22350173⟩,
⟨571,496733675,22287523⟩,
⟨577,488494947,22101922⟩,
⟨587,475248128,21800187⟩,
⟨593,467577783,21623547⟩,
⟨599,460106598,21450096⟩,
⟨601,457659226,21392972⟩,
⟨607,450442615,21223634⟩,
⟨613,443409116,21057282⟩,
⟨617,438818688,20948000⟩,
⟨619,436552358,20893836⟩,
⟨631,423344968,20575349⟩,
⟨641,412827414,20318155⟩,
⟨643,410774826,20267581⟩,
⟨647,406719062,20167278⟩,
⟨653,400756234,20018897⟩,
⟨659,394934172,19872951⟩,
⟨661,393023973,19824833⟩,
⟨673,381871524,19541534⟩,
⟨677,378267916,19449111⟩,
⟨683,372965148,19312306⟩,
⟨691,366080420,19133229⟩,
⟨701,357760631,18914562⟩,
⟨709,351323662,18743630⟩,
⟨719,343538292,18534786⟩,
⟨727,337509747,18371439⟩,
⟨733,333100295,18251036⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c4 : List PowerRow := [
⟨739,328783698,18132394⟩,
⟨743,325956222,18054258⟩,
⟨751,320418422,17900236⟩,
⟨757,316364664,17786643⟩,
⟨761,313708240,17711811⟩,
⟨769,308502887,17564251⟩,
⟨773,305952627,17491502⟩,
⟨787,297291030,17242130⟩,
⟨797,291345331,17068841⟩,
⟨809,284461662,16865992⟩,
⟨811,283340079,16832709⟩,
⟨821,277838436,16668487⟩,
⟨823,276758929,16636074⟩,
⟨827,274620252,16571671⟩,
⟨829,273560966,16539679⟩,
⟨839,268362754,16381782⟩,
⟨853,261350254,16166331⟩,
⟨857,259401248,16105939⟩,
⟨859,258435586,16075932⟩,
⟨863,256521697,16016295⟩,
⟨877,250001162,15811426⟩,
⟨881,248187511,15753969⟩,
⟨883,247288689,15725416⟩,
⟨887,245506834,15668658⟩,
⟨907,236902540,15391639⟩,
⟨911,235240435,15337550⟩,
⟨919,231972530,15230645⟩,
⟨929,227990229,15099346⟩,
⟨937,224883728,14996124⟩,
⟨941,223356183,14945106⟩,
⟨947,221096267,14869307⟩,
⟨953,218873275,14794367⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c5 : List PowerRow := [
⟨967,213825265,14622766⟩,
⟨971,212417655,14574556⟩,
⟨977,210334288,14502907⟩,
⟨983,208283923,14432045⟩,
⟨991,205600199,14338766⟩,
⟨997,203624075,14269691⟩,
⟨1009,199763211,14133762⟩,
⟨1013,198502630,14089097⟩,
⟨1019,196635842,14022691⟩,
⟨1021,196019912,14000712⟩,
⟨1031,192986759,13891968⟩,
⟨1033,192389277,13870447⟩,
⟨1039,190614749,13806331⟩,
⟨1049,187715700,13700938⟩,
⟨1051,187144484,13680077⟩,
⟨1061,184330314,13576831⟩,
⟨1063,183775729,13556391⟩,
⟨1069,182128139,13495486⟩,
⟨1087,177326690,13316407⟩,
⟨1091,176287605,13277335⟩,
⟨1093,175771767,13257895⟩,
⟨1097,174747420,13219207⟩,
⟨1103,173228984,13161649⟩,
⟨1109,171731872,13104651⟩,
⟨1117,169768183,13029512⟩,
⟨1123,168319242,12973791⟩,
⟨1129,166890290,12918603⟩,
⟨1151,161815776,12720683⟩,
⟨1153,161366911,12703028⟩,
⟨1163,159152635,12615572⟩,
⟨1171,157416534,12546575⟩,
⟨1181,155289303,12461513⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c6 : List PowerRow := [
⟨1187,154035289,12411096⟩,
⟨1193,152797647,12361135⟩,
⟨1201,151172420,12295220⟩,
⟨1213,148786695,12197816⟩,
⟨1217,148005022,12165732⟩,
⟨1223,146844960,12117961⟩,
⟨1229,145699602,12070609⟩,
⟨1231,145321039,12054918⟩,
⟨1237,144194886,12008118⟩,
⟨1249,141984677,11915733⟩,
⟨1259,140184569,11839957⟩,
⟨1277,137036400,11706255⟩,
⟨1279,136693702,11691609⟩,
⟨1283,136012470,11662439⟩,
⟨1289,135000914,11618990⟩,
⟨1291,134666443,11604588⟩,
⟨1297,133671067,11561621⟩,
⟨1301,133014107,11533175⟩,
⟨1303,132687592,11519011⟩,
⟨1307,132038456,11490799⟩,
⟨1319,130121693,11407090⟩,
⟨1321,129806628,11393272⟩,
⟨1327,128868835,11352041⟩,
⟨1361,123756602,11124595⟩,
⟨1367,122888645,11085516⟩,
⟨1373,122030536,11046744⟩,
⟨1381,120901445,10995520⟩,
⟨1399,118422175,10882196⟩,
⟨1409,117080290,10820365⟩,
⟨1423,115242730,10735117⟩,
⟨1427,114726309,10711037⟩,
⟨1429,114469507,10699043⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c7 : List PowerRow := [
⟨1433,113958697,10675144⟩,
⟨1439,113199396,10639521⟩,
⟨1447,112199708,10592437⟩,
⟨1451,111705233,10569070⟩,
⟨1453,111459322,10557430⟩,
⟨1459,110726841,10522683⟩,
⟨1471,109285137,10453954⟩,
⟨1481,108106868,10397446⟩,
⟨1483,107873690,10386226⟩,
⟨1487,107409780,10363869⟩,
⟨1489,107179040,10352732⟩,
⟨1493,106719968,10330536⟩,
⟨1499,106037326,10297443⟩,
⟨1511,104693142,10231967⟩,
⟨1523,103376431,10167421⟩,
⟨1531,102513503,10124896⟩,
⟨1543,101240877,10061853⟩,
⟨1549,100614161,10030662⟩,
⟨1553,100199845,10009988⟩,
⟨1559,99583548,9979156⟩,
⟨1567,98771349,9938378⟩,
⟨1571,98369278,9918129⟩,
⟨1579,97573070,9877909⟩,
⟨1583,97178886,9857936⟩,
⟨1597,95819414,9788740⟩,
⟨1601,95436663,9769169⟩,
⟨1607,94867177,9739979⟩,
⟨1609,94678574,9730292⟩,
⟨1613,94303191,9710984⟩,
⟨1619,93744635,9682182⟩,
⟨1621,93559643,9672624⟩,
⟨1627,93008212,9644077⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c8 : List PowerRow := [
⟨1637,92100819,9596918⟩,
⟨1657,90328618,9504137⟩,
⟨1663,89807743,9476695⟩,
⟨1667,89463198,9458499⟩,
⟨1669,89291731,9449431⟩,
⟨1693,87275078,9342114⟩,
⟨1697,86946165,9324493⟩,
⟨1699,86782463,9315711⟩,
⟨1709,85971416,9272078⟩,
⟨1721,85014301,9220320⟩,
⟨1723,84856465,9211757⟩,
⟨1733,84074381,9169209⟩,
⟨1741,83457111,9135487⟩,
⟨1747,82998975,9110378⟩,
⟨1753,82544913,9085424⟩,
⟨1759,82094873,9060623⟩,
⟨1777,80768403,8987125⟩,
⟨1783,80333970,8962922⟩,
⟨1787,80046453,8946869⟩,
⟨1789,79903322,8938866⟩,
⟨1801,79053197,8891187⟩,
⟨1811,78355928,8851889⟩,
⟨1823,77532307,8805244⟩,
⟨1831,76991012,8774453⟩,
⟨1847,75926669,8713592⟩,
⟨1861,75014839,8661111⟩,
⟨1867,74629489,8638837⟩,
⟨1871,74374373,8624058⟩,
⟨1873,74247346,8616690⟩,
⟨1877,73994347,8601997⟩,
⟨1879,73868373,8594672⟩,
⟨1889,73243695,8558254⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c9 : List PowerRow := [
⟨1901,72505340,8515007⟩,
⟨1907,72140686,8493568⟩,
⟨1913,71779004,8472250⟩,
⟨1931,70711450,8409011⟩,
⟨1933,70594426,8402049⟩,
⟨1949,69669459,8346824⟩,
⟨1951,69555223,8339978⟩,
⟨1973,68318456,8265498⟩,
⟨1979,67987349,8245445⟩,
⟨1987,67549913,8218876⟩,
⟨1993,67224828,8199075⟩,
⟨1997,67009515,8185934⟩,
⟨1999,66902279,8179382⟩,
⟨2003,66688640,8166312⟩,
⟨2011,66264674,8140312⟩,
⟨2017,65949566,8120934⟩,
⟨2027,65429768,8088867⟩,
⟨2029,65326607,8082488⟩,
⟨2039,64814745,8050761⟩,
⟨2053,64109009,8006811⟩,
⟨2063,63612522,7975746⟩,
⟨2069,63317622,7957238⟩,
⟨2081,62734444,7920508⟩,
⟨2083,62638096,7914424⟩,
⟨2087,62446120,7902286⟩,
⟨2089,62350491,7896233⟩,
⟨2099,61875893,7866124⟩,
⟨2111,61314079,7830331⟩,
⟨2113,61221249,7824401⟩,
⟨2129,60486760,7777324⟩,
⟨2131,60395956,7771484⟩,
⟨2137,60124869,7754023⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c10 : List PowerRow := [
⟨2141,59945241,7742432⟩,
⟨2143,59855754,7736651⟩,
⟨2153,59411557,7707890⟩,
⟨2161,59060042,7685054⟩,
⟨2179,58281378,7634225⟩,
⟨2203,57268813,7567617⟩,
⟨2207,57102832,7556642⟩,
⟨2213,56855321,7540247⟩,
⟨2221,56528009,7518512⟩,
⟨2237,55882497,7475460⟩,
⟨2239,55802651,7470118⟩,
⟨2243,55643513,7459458⟩,
⟨2251,55327442,7438242⟩,
⟨2267,54703983,7396215⟩,
⟨2269,54626854,7390999⟩,
⟨2273,54473124,7380592⟩,
⟨2281,54167766,7359876⟩,
⟨2287,53940568,7344425⟩,
⟨2293,53714915,7329046⟩,
⟨2297,53565330,7318834⟩,
⟨2309,53120614,7288389⟩,
⟨2311,53047078,7283343⟩,
⟨2333,52248978,7228346⟩,
⟨2339,52034696,7213508⟩,
⟨2341,51963587,7208578⟩,
⟨2347,51751201,7193831⟩,
⟨2351,51610394,7184038⟩,
⟨2357,51400347,7169404⟩,
⟨2371,50915603,7135517⟩,
⟨2377,50710126,7121105⟩,
⟨2381,50573889,7111533⟩,
⟨2383,50505993,7106757⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14c11 : List PowerRow := [
⟨2389,50303192,7092475⟩,
⟨2393,50168725,7082989⟩,
⟨2399,49968117,7068813⟩,
⟨2411,49570790,7040653⟩,
⟨2417,49374049,7026667⟩,
⟨2423,49178572,7012744⟩,
⟨2437,48727321,6980496⟩,
⟨2441,48599627,6971344⟩,
⟨2447,48409102,6957665⟩,
⟨2459,48031675,6930489⟩,
⟨2467,47782706,6912504⟩,
⟨2473,47597352,6899084⟩,
⟨2477,47474431,6890170⟩,
⟨2503,46687866,6832852⟩,
⟨2521,46155645,6793795⟩,
⟨2531,45864213,6772313⟩,
⟨2539,45633214,6755237⟩,
⟨2543,45518423,6746735⟩,
⟨2549,45347113,6734027⟩,
⟨2551,45290243,6729803⟩,
⟨2557,45120325,6717167⟩,
⟨2579,44506069,6671287⟩,
⟨2591,44176725,6646558⟩,
⟨2593,44122220,6642456⟩,
⟨2609,43690081,6609848⟩,
⟨2617,43476585,6593678⟩,
⟨2621,43370472,6585627⟩,
⟨2633,43054644,6561604⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample14 : WindowData := ⟨9175040000,18350080000,2637,2093482438,95786429101,30792034166786,5549057053,sample14c0 ++ sample14c1 ++ sample14c2 ++ sample14c3 ++ sample14c4 ++ sample14c5 ++ sample14c6 ++ sample14c7 ++ sample14c8 ++ sample14c9 ++ sample14c10 ++ sample14c11⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r0 : sample14c0.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t0 : (sample14c0.map (rowRat sample14)).sum=(692592073:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r1 : sample14c1.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t1 : (sample14c1.map (rowRat sample14)).sum=(9655291:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r2 : sample14c2.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t2 : (sample14c2.map (rowRat sample14)).sum=(2960212:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r3 : sample14c3.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t3 : (sample14c3.map (rowRat sample14)).sum=(1354864:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r4 : sample14c4.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t4 : (sample14c4.map (rowRat sample14)).sum=(705902:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r5 : sample14c5.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t5 : (sample14c5.map (rowRat sample14)).sum=(462793:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r6 : sample14c6.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t6 : (sample14c6.map (rowRat sample14)).sum=(291081:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r7 : sample14c7.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t7 : (sample14c7.map (rowRat sample14)).sum=(209258:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r8 : sample14c8.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t8 : (sample14c8.map (rowRat sample14)).sum=(178038:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r9 : sample14c9.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t9 : (sample14c9.map (rowRat sample14)).sum=(115633:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r10 : sample14c10.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t10 : (sample14c10.map (rowRat sample14)).sum=(101579:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14r11 : sample14c11.all (fun r => decide (rowPass sample14 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14t11 : (sample14c11.map (rowRat sample14)).sum=(63234:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14_seq : sample14.rows.map PowerRow.q=primeSeq sample14.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14_ok : ValidWindow sample14 := by
  refine ⟨by decide,by decide,by decide,by decide,sample14_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample14c0 ++ sample14c1 ++ sample14c2 ++ sample14c3 ++ sample14c4 ++ sample14c5 ++ sample14c6 ++ sample14c7 ++ sample14c8 ++ sample14c9 ++ sample14c10 ++ sample14c11).all (fun r => decide (rowPass sample14 r))=true
    simp only [List.all_append,sample14r0,sample14r1,sample14r2,sample14r3,sample14r4,sample14r5,sample14r6,sample14r7,sample14r8,sample14r9,sample14r10,sample14r11,Bool.and_self]
  · have H : (708689958:ℚ)/1000000000+farRat sample14+(38:ℚ)/10000+quotaRat sample14< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample14c0 ++ sample14c1 ++ sample14c2 ++ sample14c3 ++ sample14c4 ++ sample14c5 ++ sample14c6 ++ sample14c7 ++ sample14c8 ++ sample14c9 ++ sample14c10 ++ sample14c11).map (rowRat sample14)).sum
      +farRat sample14+(38:ℚ)/10000+quotaRat sample14< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample14t0,sample14t1,sample14t2,sample14t3,sample14t4,sample14t5,sample14t6,sample14t7,sample14t8,sample14t9,sample14t10,sample14t11]
    have hs : ((692592073:ℚ)/1000000000+(9655291:ℚ)/1000000000+(2960212:ℚ)/1000000000+(1354864:ℚ)/1000000000+(705902:ℚ)/1000000000+(462793:ℚ)/1000000000+(291081:ℚ)/1000000000+(209258:ℚ)/1000000000+(178038:ℚ)/1000000000+(115633:ℚ)/1000000000+(101579:ℚ)/1000000000+(63234:ℚ)/1000000000)=(708689958:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c0 : List PowerRow := [
⟨5,1695170421099,1301987105⟩,
⟨7,989483390932,994727798⟩,
⟨11,480105936983,692896773⟩,
⟨13,367498870853,606216852⟩,
⟨17,239247329328,489129155⟩,
⟨19,200244045748,447486364⟩,
⟨23,147502993810,384061185⟩,
⟨29,101795499113,319054070⟩,
⟨31,91492746042,302477679⟩,
⟨37,68935449887,262555613⟩,
⟨41,58493984001,241855296⟩,
⟨43,54202066389,232813373⟩,
⟨47,47012007855,216822527⟩,
⟨53,38790375293,196952724⟩,
⟨59,32673988670,180759478⟩,
⟨61,30976877387,176002493⟩,
⟨67,26659112565,163276185⟩,
⟨71,24296964257,155874836⟩,
⟨73,23240678160,152448937⟩,
⟨79,20481512585,143113636⟩,
⟨83,18925197697,137568884⟩,
⟨89,16925494348,130098019⟩,
⟨97,14747914051,121440990⟩,
⟨101,13824555447,117577870⟩,
⟨103,13397563163,115747844⟩,
⟨107,12605246081,112273088⟩,
⟨109,12237225867,110621996⟩,
⟨113,11551539385,107478088⟩,
⟨127,9582513047,97890312⟩,
⟨131,9118665814,95491706⟩,
⟨137,8488138657,92131095⟩,
⟨139,8293573395,91069059⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c1 : List PowerRow := [
⟨149,7421083929,86145714⟩,
⟨151,7264441940,85231696⟩,
⟨157,6825365751,82615772⟩,
⟨163,6427842188,80173825⟩,
⟨167,6183281504,78633845⟩,
⟨173,5843749725,76444423⟩,
⟨179,5533507759,74387552⟩,
⟨181,5436002565,73729252⟩,
⟨191,4987833930,70624599⟩,
⟨193,4905391547,70038501⟩,
⟨197,4747001959,68898491⟩,
⟨199,4670898720,68343974⟩,
⟨211,4253176879,65216386⟩,
⟨223,3892938940,62393421⟩,
⟨227,3783763655,61512305⟩,
⟨229,3731028797,61082148⟩,
⟨233,3629074629,60241802⟩,
⟨239,3484405827,59028856⟩,
⟨241,3438255170,58636637⟩,
⟨251,3221717220,56760173⟩,
⟨257,3102218443,55697563⟩,
⟨263,2989758954,54678689⟩,
⟨269,2883777339,53700814⟩,
⟨271,2849800822,53383526⟩,
⟨277,2751678828,52456447⟩,
⟨281,2689275287,51858223⟩,
⟨283,2658931052,51564824⟩,
⟨293,2515226965,50152039⟩,
⟨307,2334231750,48313888⟩,
⟨311,2286381779,47816125⟩,
⟨313,2263051477,47571541⟩,
⟨317,2217535358,47090715⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c2 : List PowerRow := [
⟨331,2069381598,45490457⟩,
⟨337,2010747472,44841359⟩,
⟨347,1918837570,43804539⟩,
⟨349,1901273914,43603600⟩,
⟨353,1866920585,43207877⟩,
⟨359,1817248233,42629195⟩,
⟨367,1754283061,41884163⟩,
⟨373,1709350967,41344298⟩,
⟨379,1666259494,40819842⟩,
⟨383,1638503353,40478431⟩,
⟨389,1598254775,39978179⟩,
⟨397,1547036506,39332385⟩,
⟨401,1522419636,39018197⟩,
⟨409,1475054545,38406439⟩,
⟨419,1419132468,37671375⟩,
⟨421,1408361095,37528138⟩,
⟨431,1356443599,36829929⟩,
⟨433,1346432973,36693773⟩,
⟨439,1317110283,36292015⟩,
⟨443,1298133659,36029622⟩,
⟨449,1270489930,35643933⟩,
⟨457,1235092410,35143882⟩,
⟨461,1217990476,34899721⟩,
⟨463,1209583314,34779065⟩,
⟨467,1193049228,34540545⟩,
⟨479,1145588252,33846540⟩,
⟨487,1115627048,33401004⟩,
⟨491,1101120848,33183142⟩,
⟨499,1073011805,32756859⟩,
⟨503,1059391775,32548300⟩,
⟨509,1039481875,32240997⟩,
⟨521,1001440188,31645540⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c3 : List PowerRow := [
⟨523,995319862,31548691⟩,
⟨541,942865508,30706116⟩,
⟨547,926372493,30436368⟩,
⟨557,899905820,29998431⟩,
⟨563,884610197,29742398⟩,
⟨569,869732596,29491230⟩,
⟨571,864863562,29408563⟩,
⟨577,850519102,29163661⟩,
⟨587,827455050,28765519⟩,
⟨593,814100204,28532442⟩,
⟨599,801092115,28303571⟩,
⟨601,796830993,28228195⟩,
⟨607,784266144,28004753⟩,
⟨613,772020111,27785250⟩,
⟨617,764027711,27641052⟩,
⟨619,760081802,27569582⟩,
⟨631,737086400,27149336⟩,
⟨641,718774276,26809966⟩,
⟨643,715200511,26743233⟩,
⟨647,708139017,26610882⟩,
⟨653,697757130,26415093⟩,
⟨659,687620332,26222516⟩,
⟨661,684294482,26159023⟩,
⟨673,664876940,25785208⟩,
⟨677,658602694,25663256⟩,
⟨683,649370039,25482741⟩,
⟨691,637383031,25246446⟩,
⟨701,622897438,24957914⟩,
⟨709,611690023,24732368⟩,
⟨719,598134907,24456797⟩,
⟨727,587638600,24241259⟩,
⟨733,579961299,24082386⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c4 : List PowerRow := [
⟨739,572445666,23925837⟩,
⟨743,567522744,23822736⟩,
⟨751,557880876,23619503⟩,
⟨757,550822873,23469616⟩,
⟨761,546197770,23370875⟩,
⟨769,537134725,23176168⟩,
⟨773,532694463,23080175⟩,
⟨787,517613746,22751127⟩,
⟨797,507261684,22522471⟩,
⟨809,495276519,22254809⟩,
⟨811,493323730,22210893⟩,
⟨821,483744814,21994200⟩,
⟨823,481865282,21951431⟩,
⟨827,478141630,21866450⟩,
⟨829,476297305,21824237⟩,
⟨839,467246693,21615890⟩,
⟨853,455037222,21331602⟩,
⟨857,451643806,21251913⟩,
⟨859,449962490,21212320⟩,
⟨863,446630215,21133628⟩,
⟨877,435277305,20863301⟩,
⟨881,432119555,20787486⟩,
⟨883,430554614,20749810⟩,
⟨887,427452224,20674918⟩,
⟨907,412471280,20309389⟩,
⟨911,409577386,20238019⟩,
⟨919,403887633,20096956⟩,
⟨929,396954044,19923706⟩,
⟨937,391545311,19787504⟩,
⟨941,388885702,19720186⟩,
⟨947,384950960,19620168⟩,
⟨953,381080505,19521284⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c5 : List PowerRow := [
⟨967,372291409,19294855⟩,
⟨971,369840617,19231241⟩,
⟨977,366213265,19136700⟩,
⟨983,362643372,19043198⟩,
⟨991,357970737,18920115⟩,
⟨997,354530106,18828970⟩,
⟨1009,347807952,18649610⟩,
⟨1013,345613152,18590674⟩,
⟨1019,342362886,18503051⟩,
⟨1021,341290489,18474050⟩,
⟨1031,336009463,18330561⟩,
⟨1033,334969187,18302164⟩,
⟨1039,331879554,18217562⟩,
⟨1049,326832016,18078496⟩,
⟨1051,325837472,18050969⟩,
⟨1061,320937717,17914735⟩,
⟨1063,319972128,17887765⟩,
⟨1069,317103507,17807401⟩,
⟨1087,308743699,17571105⟩,
⟨1091,306934547,17519548⟩,
⟨1093,306036421,17493897⟩,
⟨1097,304252930,17442848⟩,
⟨1103,301609178,17366899⟩,
⟨1109,299002555,17291691⟩,
⟨1117,295583574,17192545⟩,
⟨1123,293060822,17119020⟩,
⟨1129,290572872,17046199⟩,
⟨1151,281737629,16785042⟩,
⟨1153,280956110,16761746⟩,
⟨1163,277100832,16646346⟩,
⟨1171,274078104,16555305⟩,
⟨1181,270374380,16443065⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c6 : List PowerRow := [
⟨1187,268191015,16376539⟩,
⟨1193,266036156,16310615⟩,
⟨1201,263206471,16223640⟩,
⟨1213,259052682,16095114⟩,
⟨1217,257691711,16052779⟩,
⟨1223,255671926,15989745⟩,
⟨1229,253677741,15927265⟩,
⟨1231,253018624,15906560⟩,
⟨1237,251057878,15844807⟩,
⟨1249,247209680,15722904⟩,
⟨1259,244075510,15622917⟩,
⟨1277,238594231,15446496⟩,
⟨1279,237997559,15427170⟩,
⟨1283,236811464,15388680⟩,
⟨1289,235050244,15331349⟩,
⟨1291,234467896,15312345⟩,
⟨1297,232734846,15255650⟩,
⟨1301,231591011,15218115⟩,
⟨1303,231022516,15199425⟩,
⟨1307,229892304,15162200⟩,
⟨1319,226555026,15051745⟩,
⟨1321,226006467,15033512⟩,
⟨1327,224373673,14979108⟩,
⟨1361,215472759,14678991⟩,
⟨1367,213961557,14627425⟩,
⟨1373,212467503,14576266⟩,
⟨1381,210501642,14508675⟩,
⟨1399,206184983,14359143⟩,
⟨1409,203848624,14277557⟩,
⟨1423,200649247,14165072⟩,
⟨1427,199750105,14133298⟩,
⟨1429,199302987,14117471⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c7 : List PowerRow := [
⟨1433,198413615,14085937⟩,
⟨1439,197091595,14038932⟩,
⟨1447,195351038,13976804⟩,
⟨1451,194490106,13945971⟩,
⟨1453,194061950,13930612⟩,
⟨1459,192786628,13884763⟩,
⟨1471,190276475,13794074⟩,
⟨1481,188224989,13719512⟩,
⟨1483,187819004,13704708⟩,
⟨1487,187011289,13675208⟩,
⟨1489,186609547,13660511⟩,
⟨1493,185810256,13631224⟩,
⟨1499,184621707,13587558⟩,
⟨1511,182281348,13501161⟩,
⟨1523,179988820,13415992⟩,
⟨1531,178486375,13359880⟩,
⟨1543,176270604,13276694⟩,
⟨1549,175179429,13235537⟩,
⟨1553,174458062,13208258⟩,
⟨1559,173385027,13167575⟩,
⟨1567,171970906,13113768⟩,
⟨1571,171270860,13087050⟩,
⟨1579,169884582,13033978⟩,
⟨1583,169198267,13007624⟩,
⟨1597,166831290,12916319⟩,
⟨1601,166164882,12890496⟩,
⟨1607,165173348,12851979⟩,
⟨1609,164844971,12839197⟩,
⟨1613,164191393,12813719⟩,
⟨1619,163218889,12775715⟩,
⟨1621,162896799,12763104⟩,
⟨1627,161936702,12725436⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c8 : List PowerRow := [
⟨1637,160356839,12663209⟩,
⟨1657,157271258,12540784⟩,
⟨1663,156364361,12504574⟩,
⟨1667,155764475,12480564⟩,
⟨1669,155465932,12468598⟩,
⟨1693,151954736,12326993⟩,
⟨1697,151382065,12303742⟩,
⟨1699,151097044,12292154⟩,
⟨1709,149684928,12234580⟩,
⟨1721,148018494,12166286⟩,
⟨1723,147743686,12154987⟩,
⟨1733,146381999,12098843⟩,
⟨1741,145307269,12054347⟩,
⟨1747,144509609,12021215⟩,
⟨1753,143719040,11988288⟩,
⟨1759,142935476,11955563⟩,
⟨1777,140625957,11858582⟩,
⟨1783,139869565,11826647⟩,
⟨1787,139368970,11805464⟩,
⟨1789,139119763,11794905⟩,
⟨1801,137639610,11731991⟩,
⟨1811,136425594,11680137⟩,
⟨1823,134991587,11618588⟩,
⟨1831,134049137,11577960⟩,
⟨1847,132196008,11497653⟩,
⟨1861,130608420,11428405⟩,
⟨1867,129937488,11399013⟩,
⟨1871,129493305,11379513⟩,
⟨1873,129272138,11369791⟩,
⟨1877,128831641,11350403⟩,
⟨1879,128612306,11340737⟩,
⟨1889,127524680,11292683⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c9 : List PowerRow := [
⟨1901,126239128,11235619⟩,
⟨1907,125604230,11207330⟩,
⟨1913,124974504,11179200⟩,
⟨1931,123115784,11095756⟩,
⟨1933,122912035,11086570⟩,
⟨1949,121301573,11013700⟩,
⟨1951,121102677,11004667⟩,
⟨1973,118949340,10906390⟩,
⟨1979,118372850,10879929⟩,
⟨1987,117611229,10844872⟩,
⟨1993,117045224,10818745⟩,
⟨1997,116670342,10801405⟩,
⟨1999,116483632,10792759⟩,
⟨2003,116111666,10775513⟩,
⟨2011,115373498,10741206⟩,
⟨2017,114824863,10715637⟩,
⟨2027,113919843,10673324⟩,
⟨2029,113740229,10664907⟩,
⟨2039,112849026,10623043⟩,
⟨2053,111620267,10565050⟩,
⟨2063,110755834,10524060⟩,
⟨2069,110242382,10499638⟩,
⟨2081,109227010,10451173⟩,
⟨2083,109059259,10443145⟩,
⟨2087,108725010,10427129⟩,
⟨2089,108558509,10419142⟩,
⟨2099,107732186,10379412⟩,
⟨2111,106754011,10332184⟩,
⟨2113,106592385,10324359⟩,
⟨2129,105313565,10262240⟩,
⟨2131,105155467,10254534⟩,
⟨2137,104683477,10231495⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c10 : List PowerRow := [
⟨2141,104370727,10216200⟩,
⟨2143,104214920,10208571⟩,
⟨2153,103441528,10170621⟩,
⟨2161,102829506,10140489⟩,
⟨2179,101473772,10073420⟩,
⟨2203,99710795,9985530⟩,
⟨2207,99421805,9971049⟩,
⟨2213,98990864,9949416⟩,
⟨2221,98420979,9920735⟩,
⟨2237,97297079,9863929⟩,
⟨2239,97158058,9856879⟩,
⟨2243,96880983,9842814⟩,
⟨2251,96330670,9814819⟩,
⟨2267,95245166,9759363⟩,
⟨2269,95110876,9752481⟩,
⟨2273,94843217,9738749⟩,
⟨2281,94311558,9711414⟩,
⟨2287,93915984,9691026⟩,
⟨2293,93523099,9670735⟩,
⟨2297,93262657,9657260⟩,
⟨2309,92488361,9617087⟩,
⟨2311,92360327,9610429⟩,
⟨2333,90970754,9537859⟩,
⟨2339,90597668,9518281⟩,
⟨2341,90473859,9511775⟩,
⟨2347,90104075,9492317⟩,
⟨2351,89858915,9479395⟩,
⟨2357,89493201,9460085⟩,
⟨2371,88649214,9415372⟩,
⟨2377,88291457,9396354⟩,
⟨2381,88054254,9383723⟩,
⟨2383,87936041,9377422⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c11 : List PowerRow := [
⟨2389,87582943,9358576⟩,
⟨2393,87348823,9346060⟩,
⟨2399,86999544,9327355⟩,
⟨2411,86307759,9290197⟩,
⟨2417,85965211,9271743⟩,
⟨2423,85624868,9253371⟩,
⟨2437,84839193,9210820⟩,
⟨2441,84616864,9198743⟩,
⟨2447,84285142,9180694⟩,
⟨2459,83628004,9144835⟩,
⟨2467,83194523,9121104⟩,
⟨2473,82871803,9103396⟩,
⟨2477,82657785,9091633⟩,
⟨2503,81288295,9016003⟩,
⟨2521,80361646,8964466⟩,
⟨2531,79854233,8936120⟩,
⟨2539,79452040,8913588⟩,
⟨2543,79252177,8902370⟩,
⟨2549,78953909,8885602⟩,
⟨2551,78854892,8880028⟩,
⟨2557,78559048,8863355⟩,
⟨2579,77489566,8802816⟩,
⟨2591,76916146,8770186⟩,
⟨2593,76821246,8764774⟩,
⟨2609,76068850,8721746⟩,
⟨2617,75697131,8700410⟩,
⟨2621,75512377,8689786⟩,
⟨2633,74962490,8658089⟩,
⟨2647,74329133,8621435⟩,
⟨2657,73882042,8595467⟩,
⟨2659,73793148,8590294⟩,
⟨2663,73615880,8579970⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c12 : List PowerRow := [
⟨2671,73263414,8559405⟩,
⟨2677,73000861,8544055⟩,
⟨2683,72739833,8528766⟩,
⟨2687,72566656,8518607⟩,
⟨2689,72480318,8513538⟩,
⟨2693,72308143,8503420⟩,
⟨2699,72051124,8488294⟩,
⟨2707,71710734,8468220⟩,
⟨2711,71541517,8458222⟩,
⟨2713,71457152,8453234⟩,
⟨2719,71205025,8438307⟩,
⟨2729,70788012,8413562⟩,
⟨2731,70705086,8408632⟩,
⟨2741,70292812,8384081⟩,
⟨2749,69965798,8364557⟩,
⟨2753,69803217,8354832⟩,
⟨2767,69238990,8320997⟩,
⟨2777,68840492,8297018⟩,
⟨2789,68367194,8268446⟩,
⟨2791,68288825,8263706⟩,
⟨2797,68054591,8249521⟩,
⟨2801,67899160,8240095⟩,
⟨2803,67821661,8235391⟩,
⟨2819,67206806,8197976⟩,
⟨2833,66676202,8165550⟩,
⟨2837,66525851,8156339⟩,
⟨2843,66301354,8142565⟩,
⟨2851,66003935,8124281⟩,
⟨2857,65782291,8110629⟩,
⟨2861,65635199,8101556⟩,
⟨2879,64979851,8061009⟩,
⟨2887,64691992,8043134⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c13 : List PowerRow := [
⟨2897,64335071,8020915⟩,
⟨2903,64122452,8007650⟩,
⟨2909,63910972,7994434⟩,
⟨2917,63630757,7976889⟩,
⟨2927,63283286,7955080⟩,
⟨2939,62870373,7929084⟩,
⟨2953,62394148,7898997⟩,
⟨2957,62259160,7890448⟩,
⟨2963,62057565,7877663⟩,
⟨2969,61857029,7864924⟩,
⟨2971,61790418,7860689⟩,
⟨2999,60869962,7801921⟩,
⟨3001,60805069,7797761⟩,
⟨3011,60482282,7777036⟩,
⟨3019,60226052,7760545⟩,
⟨3023,60098598,7752329⟩,
⟨3037,59655942,7723726⟩,
⟨3041,59530442,7715598⟩,
⟨3049,59280724,7699398⟩,
⟨3061,58909325,7675242⟩,
⟨3067,58725042,7663227⟩,
⟨3079,58359273,7639325⟩,
⟨3083,58238172,7631394⟩,
⟨3089,58057285,7619534⟩,
⟨3109,57460873,7580296⟩,
⟨3119,57166391,7560846⟩,
⟨3121,57107789,7556970⟩,
⟨3137,56642465,7526119⟩,
⟨3163,55899339,7476586⟩,
⟨3167,55786418,7469031⟩,
⟨3169,55730096,7465260⟩,
⟨3181,55394099,7442722⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15c14 : List PowerRow := [
⟨3187,55227334,7431510⟩,
⟨3191,55116609,7424057⟩,
⟨3203,54786591,7401797⟩,
⟨3209,54622784,7390723⟩,
⟨3217,54405609,7376016⟩,
⟨3221,54297548,7368687⟩,
⟨3229,54082468,7354079⟩,
⟨3251,53498084,7314239⟩,
⟨3253,53445467,7310641⟩,
⟨3257,53340485,7303458⟩,
⟨3259,53288120,7299872⟩,
⟨3271,52975676,7278440⟩,
⟨3299,52258107,7228977⟩,
⟨3301,52207457,7225473⟩,
⟨3307,52055985,7214984⟩,
⟨3313,51905225,7204529⟩,
⟨3319,51755174,7194107⟩,
⟨3323,51655531,7187179⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample15 : WindowData := ⟨18350080000,36700160000,3323,2637622591,135462467126,53612045377858,7322024678,sample15c0 ++ sample15c1 ++ sample15c2 ++ sample15c3 ++ sample15c4 ++ sample15c5 ++ sample15c6 ++ sample15c7 ++ sample15c8 ++ sample15c9 ++ sample15c10 ++ sample15c11 ++ sample15c12 ++ sample15c13 ++ sample15c14⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r0 : sample15c0.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t0 : (sample15c0.map (rowRat sample15)).sum=(679029010:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r1 : sample15c1.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t1 : (sample15c1.map (rowRat sample15)).sum=(9184933:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r2 : sample15c2.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t2 : (sample15c2.map (rowRat sample15)).sum=(2912724:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r3 : sample15c3.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t3 : (sample15c3.map (rowRat sample15)).sum=(1394259:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r4 : sample15c4.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t4 : (sample15c4.map (rowRat sample15)).sum=(726287:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r5 : sample15c5.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t5 : (sample15c5.map (rowRat sample15)).sum=(476019:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r6 : sample15c6.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t6 : (sample15c6.map (rowRat sample15)).sum=(299310:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r7 : sample15c7.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t7 : (sample15c7.map (rowRat sample15)).sum=(215080:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r8 : sample15c8.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t8 : (sample15c8.map (rowRat sample15)).sum=(182900:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r9 : sample15c9.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t9 : (sample15c9.map (rowRat sample15)).sum=(118713:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r10 : sample15c10.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t10 : (sample15c10.map (rowRat sample15)).sum=(104205:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r11 : sample15c11.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t11 : (sample15c11.map (rowRat sample15)).sum=(74089:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r12 : sample15c12.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t12 : (sample15c12.map (rowRat sample15)).sum=(70568:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r13 : sample15c13.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t13 : (sample15c13.map (rowRat sample15)).sum=(54673:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15r14 : sample15c14.all (fun r => decide (rowPass sample15 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15t14 : (sample15c14.map (rowRat sample15)).sum=(29204:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15_seq : sample15.rows.map PowerRow.q=primeSeq sample15.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15_ok : ValidWindow sample15 := by
  refine ⟨by decide,by decide,by decide,by decide,sample15_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample15c0 ++ sample15c1 ++ sample15c2 ++ sample15c3 ++ sample15c4 ++ sample15c5 ++ sample15c6 ++ sample15c7 ++ sample15c8 ++ sample15c9 ++ sample15c10 ++ sample15c11 ++ sample15c12 ++ sample15c13 ++ sample15c14).all (fun r => decide (rowPass sample15 r))=true
    simp only [List.all_append,sample15r0,sample15r1,sample15r2,sample15r3,sample15r4,sample15r5,sample15r6,sample15r7,sample15r8,sample15r9,sample15r10,sample15r11,sample15r12,sample15r13,sample15r14,Bool.and_self]
  · have H : (694871974:ℚ)/1000000000+farRat sample15+(38:ℚ)/10000+quotaRat sample15< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample15c0 ++ sample15c1 ++ sample15c2 ++ sample15c3 ++ sample15c4 ++ sample15c5 ++ sample15c6 ++ sample15c7 ++ sample15c8 ++ sample15c9 ++ sample15c10 ++ sample15c11 ++ sample15c12 ++ sample15c13 ++ sample15c14).map (rowRat sample15)).sum
      +farRat sample15+(38:ℚ)/10000+quotaRat sample15< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample15t0,sample15t1,sample15t2,sample15t3,sample15t4,sample15t5,sample15t6,sample15t7,sample15t8,sample15t9,sample15t10,sample15t11,sample15t12,sample15t13,sample15t14]
    have hs : ((679029010:ℚ)/1000000000+(9184933:ℚ)/1000000000+(2912724:ℚ)/1000000000+(1394259:ℚ)/1000000000+(726287:ℚ)/1000000000+(476019:ℚ)/1000000000+(299310:ℚ)/1000000000+(215080:ℚ)/1000000000+(182900:ℚ)/1000000000+(118713:ℚ)/1000000000+(104205:ℚ)/1000000000+(74089:ℚ)/1000000000+(70568:ℚ)/1000000000+(54673:ℚ)/1000000000+(29204:ℚ)/1000000000)=(694871974:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c0 : List PowerRow := [
⟨5,2951463129941,1717982285⟩,
⟨7,1722790646696,1312551198⟩,
⟨11,835912987765,914282773⟩,
⟨13,639852698063,799907931⟩,
⟨17,416553794627,645409789⟩,
⟨19,348645133644,590461797⟩,
⟨23,256817628698,506771772⟩,
⟨29,177236258187,420994369⟩,
⟨31,159298123208,399121690⟩,
⟨37,120023589460,346444209⟩,
⟨41,101843941442,319129976⟩,
⟨43,94371278853,307199087⟩,
⟨47,81852659839,286099039⟩,
⟨53,67537966124,259880677⟩,
⟨59,56888718483,238513561⟩,
⟨61,53933876116,232236682⟩,
⟨67,46416210921,215444218⟩,
⟨71,42303471840,205678079⟩,
⟨73,40464370926,201157578⟩,
⟨79,35660384636,188839574⟩,
⟨83,32950683031,181523231⟩,
⟨89,29468997277,171665365⟩,
⟨97,25677609768,160242347⟩,
⟨101,24069949063,155144930⟩,
⟨103,23326512317,152730195⟩,
⟨107,21947008153,148145227⟩,
⟨109,21306247743,145966599⟩,
⟨113,20112398237,141818188⟩,
⟨127,16684124261,129167041⟩,
⟨131,15876519321,126002061⟩,
⟨137,14778707778,121567709⟩,
⟨139,14439949981,120166343⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c1 : List PowerRow := [
⟨149,12920857590,113669951⟩,
⟨151,12648128046,112463897⟩,
⟨157,11883651999,109012165⟩,
⟨163,11191523275,105789997⟩,
⟨167,10765718393,103757980⟩,
⟨173,10174559229,100869021⟩,
⟨179,9634396592,98154963⟩,
⟨181,9464630190,97286331⟩,
⟨191,8684323274,93189717⟩,
⟨193,8540782749,92416356⟩,
⟨197,8265010458,90912103⟩,
⟨199,8132507024,90180414⟩,
⟨211,7405211055,86053536⟩,
⟨223,6778000373,82328613⟩,
⟨227,6587915162,81165973⟩,
⟨229,6496098441,80598378⟩,
⟨233,6318585924,79489534⟩,
⟨239,6066702910,77889043⟩,
⟨241,5986349949,77371507⟩,
⟨251,5609335481,74895498⟩,
⟨257,5401276026,73493375⟩,
⟨263,5205472683,72148962⟩,
⟨269,5020947974,70858648⟩,
⟨271,4961791421,70439985⟩,
⟨277,4790951107,69216697⟩,
⟨281,4682300232,68427336⟩,
⟨283,4629467851,68040193⟩,
⟨293,4379264501,66176012⟩,
⟨307,4064133530,63750558⟩,
⟨311,3980821891,63093755⟩,
⟨313,3940201475,62771025⟩,
⟨317,3860953310,62136570⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c2 : List PowerRow := [
⟨331,3603002631,60025017⟩,
⟨337,3500914689,59168528⟩,
⟨347,3340890255,57800435⟩,
⟨349,3310310154,57535295⟩,
⟨353,3250497533,57013135⟩,
⟨359,3164012945,56249560⟩,
⟨367,3054384214,55266484⟩,
⟨373,2976152894,54554129⟩,
⟨379,2901126282,53862105⟩,
⟨383,2852800034,53411610⟩,
⟨389,2782723190,52751524⟩,
⟨397,2693547003,51899394⟩,
⟨401,2650686542,51484819⟩,
⟨409,2568219130,50677600⟩,
⟨419,2470853138,49707677⟩,
⟨421,2452099089,49518675⟩,
⟨431,2361705479,48597382⟩,
⟨433,2344275966,48417724⟩,
⟨439,2293222198,47887600⟩,
⟨443,2260181977,47541372⟩,
⟨449,2212051449,47032452⟩,
⟨457,2150420786,46372630⟩,
⟨461,2120644589,46050457⟩,
⟨463,2106006871,45891251⟩,
⟨467,2077219354,45576522⟩,
⟨479,1994584997,44660777⟩,
⟨487,1942419509,44072889⟩,
⟨491,1917162749,43785418⟩,
⟨499,1868222062,43222935⟩,
⟨503,1844508213,42947739⟩,
⟨509,1809843064,42542251⟩,
⟨521,1743608639,41756541⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c3 : List PowerRow := [
⟨523,1732952533,41628747⟩,
⟨541,1641624198,40516962⟩,
⟨547,1612908190,40161029⟩,
⟨557,1566827037,39583167⟩,
⟨563,1540195810,39245329⟩,
⟨569,1514292402,38913911⟩,
⟨571,1505814921,38804832⟩,
⟨577,1480839766,38481681⟩,
⟨587,1440682920,37956330⟩,
⟨593,1417430782,37648782⟩,
⟨599,1394782384,37346786⟩,
⟨601,1387363339,37247327⟩,
⟨607,1365486666,36952493⟩,
⟨613,1344165085,36662858⟩,
⟨617,1330249508,36472586⟩,
⟨619,1323379281,36378281⟩,
⟨631,1283341961,35823763⟩,
⟨641,1251458701,35375963⟩,
⟨643,1245236416,35287908⟩,
⟨647,1232941640,35113269⟩,
⟨653,1214865725,34854924⟩,
⟨659,1197216534,34600817⟩,
⟨661,1191425893,34517038⟩,
⟨673,1157617988,34023786⟩,
⟨677,1146693893,33862869⟩,
⟨683,1130618906,33624678⟩,
⟨691,1109748313,33312886⟩,
⟨701,1084527430,32932165⟩,
⟨709,1065014187,32634556⟩,
⟨719,1041413360,32270937⟩,
⟨727,1023138229,31986532⟩,
⟨733,1009771270,31776899⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c4 : List PowerRow := [
⟨739,996685794,31570331⟩,
⟨743,988114489,31434289⟩,
⟨751,971327021,31166120⟩,
⟨757,959038324,30968344⟩,
⟨761,950985551,30838054⟩,
⟨769,935205874,30581136⟩,
⟨773,927474930,30454474⟩,
⟨787,901217876,30020292⟩,
⟨797,883193889,29718579⟩,
⟨809,862326505,29365397⟩,
⟨811,858926502,29307448⟩,
⟨821,842248640,29021521⟩,
⟨823,838976185,28965086⟩,
⟨827,832492931,28852954⟩,
⟨829,829281774,28797253⟩,
⟨839,813523742,28522338⟩,
⟨853,792265819,28147217⟩,
⟨857,786357538,28042068⟩,
⟨859,783430197,27989824⟩,
⟨863,777628370,27885989⟩,
⟨877,757861805,27529290⟩,
⟨881,752363843,27429252⟩,
⟨883,749639123,27379539⟩,
⟨887,744237549,27280718⟩,
⟨907,718154209,26798400⟩,
⟨911,713115648,26704226⟩,
⟨919,703209212,26518093⟩,
⟨929,691137133,26289488⟩,
⟨937,681719982,26109768⟩,
⟨941,677089333,26020941⟩,
⟨947,670238550,25888966⟩,
⟨953,663499697,25758488⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c5 : List PowerRow := [
⟨967,648196992,25459714⟩,
⟨971,643929915,25375775⟩,
⟨977,637614328,25251027⟩,
⟨983,631398784,25127650⟩,
⟨991,623263254,24965241⟩,
⟨997,617272766,24844975⟩,
⟨1009,605568817,24608308⟩,
⟨1013,601747448,24530542⟩,
⟨1019,596088407,24414922⟩,
⟨1021,594221255,24376654⟩,
⟨1031,585026455,24187321⟩,
⟨1033,583215228,24149850⟩,
⟨1039,577835864,24038217⟩,
⟨1049,569047590,23854719⟩,
⟨1051,567315989,23818397⟩,
⟨1061,558785021,23638635⟩,
⟨1063,557103833,23603048⟩,
⟨1069,552109273,23497006⟩,
⟨1087,537554002,23185211⟩,
⟨1091,534404084,23117182⟩,
⟨1093,532840357,23083336⟩,
⟨1097,529735119,23015976⟩,
⟨1103,525132080,22915761⟩,
⟨1109,520593685,22816523⟩,
⟨1117,514640894,22685698⟩,
⟨1123,510248527,22588682⟩,
⟨1129,505916755,22492594⟩,
⟨1151,490533703,22147996⟩,
⟨1153,489173000,22117256⟩,
⟨1163,482460571,21964986⟩,
⟨1171,477197695,21844856⟩,
⟨1181,470749138,21696755⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c6 : List PowerRow := [
⟨1187,466947677,21608973⟩,
⟨1193,463195850,21521986⟩,
⟨1201,458269082,21407221⟩,
⟨1213,451036915,21237630⟩,
⟨1217,448667327,21181769⟩,
⟨1223,445150677,21098595⟩,
⟨1229,441678600,21016151⟩,
⟨1231,440531010,20988831⟩,
⟨1237,437117154,20907347⟩,
⟨1249,430417052,20746495⟩,
⟨1259,424960145,20614562⟩,
⟨1277,415416683,20381774⟩,
⟨1279,414377817,20356273⟩,
⟨1283,412312707,20305485⟩,
⟨1289,409246244,20229836⟩,
⟨1291,408232317,20204760⟩,
⟨1297,405214902,20129951⟩,
⟨1301,403223370,20080423⟩,
⟨1303,402233562,20055762⟩,
⟨1307,400265750,20006643⟩,
⟨1319,394455210,19860897⟩,
⟨1321,393500113,19836838⟩,
⟨1327,390657254,19765052⟩,
⟨1361,375159864,19369044⟩,
⟨1367,372528708,19301003⟩,
⟨1373,369927409,19233498⟩,
⟨1381,366504646,19144312⟩,
⟨1399,358988905,18947003⟩,
⟨1409,354921069,18839349⟩,
⟨1423,349350629,18690924⟩,
⟨1427,347785133,18648999⟩,
⟨1429,347006655,18628115⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c7 : List PowerRow := [
⟨1433,345458168,18586505⟩,
⟨1439,343156397,18524482⟩,
⟨1447,340125913,18442503⟩,
⟨1451,338626943,18401820⟩,
⟨1453,337881479,18381553⟩,
⟨1459,335661015,18321054⟩,
⟨1471,331290585,18201390⟩,
⟨1481,327718740,18103004⟩,
⟨1483,327011878,18083470⟩,
⟨1487,325605566,18044544⟩,
⟨1489,324906091,18025152⟩,
⟨1493,323514446,17986508⟩,
⟨1499,321445061,17928889⟩,
⟨1511,317370260,17814889⟩,
⟨1523,313378736,17702507⟩,
⟨1531,310762828,17628467⟩,
⟨1543,306904947,17518703⟩,
⟨1549,305005100,17464396⟩,
⟨1553,303749129,17428401⟩,
⟨1559,301880865,17374720⟩,
⟨1567,299418738,17303721⟩,
⟨1571,298199887,17268466⟩,
⟨1579,295786237,17198438⟩,
⟨1583,294591293,17163662⟩,
⟨1597,290470147,17043185⟩,
⟨1601,289309863,17009112⟩,
⟨1607,287583501,16958288⟩,
⟨1609,287011765,16941422⟩,
⟨1613,285873818,16907804⟩,
⟨1619,284180590,16857657⟩,
⟨1621,283619800,16841016⟩,
⟨1627,281948173,16791313⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c8 : List PowerRow := [
⟨1637,279197473,16709204⟩,
⟨1657,273825164,16547664⟩,
⟨1663,272246165,16499884⟩,
⟨1667,271201702,16468203⟩,
⟨1669,270681909,16452414⟩,
⟨1693,264568562,16265564⟩,
⟨1697,263571484,16234885⟩,
⟨1699,263075233,16219595⟩,
⟨1709,260616597,16143625⟩,
⟨1721,257715167,16053510⟩,
⟨1723,257236698,16038601⟩,
⟨1733,254865863,15964519⟩,
⟨1741,252994649,15905806⟩,
⟨1747,251605843,15862089⟩,
⟨1753,250229383,15818641⟩,
⟨1759,248865117,15775460⟩,
⟨1777,244844011,15647493⟩,
⟨1783,243527057,15605354⟩,
⟨1787,242655470,15577403⟩,
⟨1789,242221576,15563470⟩,
⟨1801,239644480,15480455⟩,
⟨1811,237530755,15412033⟩,
⟨1823,235034005,15330819⟩,
⟨1831,233393104,15277209⟩,
⟨1847,230166619,15171244⟩,
⟨1861,227402468,15079870⟩,
⟨1867,226234306,15041088⟩,
⟨1871,225460938,15015357⟩,
⟨1873,225075864,15002529⟩,
⟨1877,224308915,14976947⟩,
⟨1879,223927031,14964192⟩,
⟨1889,222033363,14900784⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c9 : List PowerRow := [
⟨1901,219795088,14825488⟩,
⟨1907,218689666,14788160⟩,
⟨1913,217593250,14751043⟩,
⟨1931,214357031,14640937⟩,
⟨1933,214002282,14628817⟩,
⟨1949,211198305,14532664⟩,
⟨1951,210852007,14520745⟩,
⟨1973,207102830,14391068⟩,
⟨1979,206099102,14356153⟩,
⟨1987,204773042,14309894⟩,
⟨1993,203787571,14275419⟩,
⟨1997,203134863,14252539⟩,
⟨1999,202809783,14241130⟩,
⟨2003,202162152,14218374⟩,
⟨2011,200876928,14173106⟩,
⟨2017,199921699,14139367⟩,
⟨2027,198345966,14083536⟩,
⟨2029,198033241,14072429⟩,
⟨2039,196481565,14017189⟩,
⟨2053,194342172,13940667⟩,
⟨2063,192837106,13886581⟩,
⟨2069,191943136,13854355⟩,
⟨2081,190175270,13790405⟩,
⟨2083,189883198,13779812⟩,
⟨2087,189301237,13758679⟩,
⟨2089,189011342,13748140⟩,
⟨2099,187572630,13695716⟩,
⟨2111,185869528,13633398⟩,
⟨2113,185588121,13623074⟩,
⟨2129,183361567,13541107⟩,
⟨2131,183086301,13530939⟩,
⟨2137,182264519,13500538⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c10 : List PowerRow := [
⟨2141,181719989,13480356⟩,
⟨2143,181448715,13470291⟩,
⟨2153,180102161,13420215⟩,
⟨2161,179036568,13380455⟩,
⟨2179,176676099,13291957⟩,
⟨2203,173606577,13175985⟩,
⟨2207,173103416,13156878⟩,
⟨2213,172353104,13128333⟩,
⟨2221,171360877,13090489⟩,
⟨2237,169404053,13015532⟩,
⟨2239,169162004,13006230⟩,
⟨2243,168679588,12987671⟩,
⟨2251,167721438,12950732⟩,
⟨2267,165831465,12877557⟩,
⟨2269,165597653,12868476⟩,
⟨2273,165131632,12850356⟩,
⟨2281,164205959,12814288⟩,
⟨2287,163517225,12787386⟩,
⟨2293,162833172,12760611⟩,
⟨2297,162379716,12742830⟩,
⟨2309,161031589,12689823⟩,
⟨2311,160808669,12681036⟩,
⟨2333,158389281,12585281⟩,
⟨2339,157739702,12559447⟩,
⟨2341,157524137,12550862⟩,
⟨2347,156880306,12525187⟩,
⟨2351,156453457,12508136⟩,
⟨2357,155816713,12482657⟩,
⟨2371,154347246,12423657⟩,
⟨2377,153724355,12398563⟩,
⟨2381,153311361,12381897⟩,
⟨2383,153105539,12373583⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c11 : List PowerRow := [
⟨2389,152490761,12348715⟩,
⟨2393,152083134,12332200⟩,
⟨2399,151475004,12307519⟩,
⟨2411,150270536,12258489⟩,
⟨2417,149674126,12234138⟩,
⟨2423,149081553,12209896⟩,
⟨2437,147713614,12153749⟩,
⟨2441,147326518,12137814⟩,
⟨2447,146748956,12113999⟩,
⟨2459,145604811,12066682⟩,
⟨2467,144850077,12035368⟩,
⟨2473,144288190,12012002⟩,
⟨2477,143915563,11996482⟩,
⟨2503,141531142,11896687⟩,
⟨2521,139917752,11828684⟩,
⟨2531,139034295,11791281⟩,
⟨2539,138334036,11761550⟩,
⟨2543,137986054,11746747⟩,
⟨2549,137466740,11724622⟩,
⟨2551,137294341,11717267⟩,
⟨2557,136779246,11695266⟩,
⟨2579,134917170,11615386⟩,
⟨2591,133918788,11572329⟩,
⟨2593,133753558,11565188⟩,
⟨2609,132443560,11508413⟩,
⟨2617,131796360,11480260⟩,
⟨2621,131474685,11466242⟩,
⟨2633,130517275,11424416⟩,
⟨2647,129414538,11376052⟩,
⟨2657,128636106,11341786⟩,
⟨2659,128481332,11334961⟩,
⟨2663,128172692,11321338⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c12 : List PowerRow := [
⟨2671,127559013,11294203⟩,
⟨2677,127101881,11273947⟩,
⟨2683,126647405,11253773⟩,
⟨2687,126345886,11240369⟩,
⟨2689,126195564,11233680⟩,
⟨2693,125895789,11220330⟩,
⟨2699,125448293,11200371⟩,
⟨2707,124855639,11173882⟩,
⟨2711,124561016,11160691⟩,
⟨2713,124414128,11154109⟩,
⟨2719,123975149,11134413⟩,
⟨2729,123249088,11101761⟩,
⟨2731,123104705,11095256⟩,
⟨2741,122386894,11062862⟩,
⟨2749,121817529,11037098⟩,
⟨2753,121534459,11024267⟩,
⟨2767,120552082,10979622⟩,
⟨2777,119858259,10947980⟩,
⟨2789,119034197,10910280⟩,
⟨2791,118897749,10904025⟩,
⟨2797,118489925,10885308⟩,
⟨2801,118219304,10872871⟩,
⟨2803,118084369,10866664⟩,
⟨2819,117013845,10817294⟩,
⟨2833,116090011,10774508⟩,
⟨2837,115828234,10762353⟩,
⟨2843,115437363,10744179⟩,
⟨2851,114919525,10720053⟩,
⟨2857,114533620,10702039⟩,
⟨2861,114277518,10690067⟩,
⟨2879,113136492,10636564⟩,
⟨2887,112635299,10612978⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c13 : List PowerRow := [
⟨2897,112013864,10583661⟩,
⟨2903,111643672,10566157⟩,
⟨2909,111275465,10548719⟩,
⟨2917,110787582,10525569⟩,
⟨2927,110182600,10496790⟩,
⟨2939,109463677,10462490⟩,
⟨2953,108634522,10422789⟩,
⟨2957,108399493,10411508⟩,
⟨2963,108048497,10394638⟩,
⟨2969,107699343,10377830⟩,
⟨2971,107583366,10372241⟩,
⟨2999,105980759,10294696⟩,
⟨3001,105867773,10289207⟩,
⟨3011,105305769,10261860⟩,
⟨3019,104859647,10240100⟩,
⟨3023,104637736,10229259⟩,
⟨3037,103867028,10191518⟩,
⟨3041,103648519,10180792⟩,
⟨3049,103213735,10159417⟩,
⟨3061,102567092,10127542⟩,
⟨3067,102246236,10111689⟩,
⟨3079,101609396,10080149⟩,
⟨3083,101398547,10069685⟩,
⟨3089,101083604,10054035⟩,
⟨3109,100045191,10002260⟩,
⟨3119,99532468,9976596⟩,
⟨3121,99430435,9971482⟩,
⟨3137,98620260,9930774⟩,
⟨3163,97326401,9865415⟩,
⟨3167,97129795,9855445⟩,
⟨3169,97031733,9850469⟩,
⟨3181,96446729,9820730⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c14 : List PowerRow := [
⟨3187,96156372,9805936⟩,
⟨3191,95963590,9796101⟩,
⟨3203,95388994,9766729⟩,
⟨3209,95103790,9752118⟩,
⟨3217,94725667,9732712⟩,
⟨3221,94537521,9723041⟩,
⟨3229,94163046,9703765⟩,
⟨3251,93145573,9651196⟩,
⟨3253,93053962,9646449⟩,
⟨3257,92871179,9636970⟩,
⟨3259,92780006,9632238⟩,
⟨3271,92236009,9603958⟩,
⟨3299,90986648,9538693⟩,
⟨3301,90898462,9534069⟩,
⟨3307,90634733,9520228⟩,
⟨3313,90372246,9506432⟩,
⟨3319,90110991,9492681⟩,
⟨3323,89937503,9483539⟩,
⟨3329,89678286,9469862⟩,
⟨3331,89592150,9465313⟩,
⟨3343,89078146,9438122⟩,
⟨3347,88907875,9429098⟩,
⟨3359,88400224,9402140⟩,
⟨3361,88316073,9397664⟩,
⟨3371,87897266,9375355⟩,
⟨3373,87813892,9370907⟩,
⟨3389,87151499,9335497⟩,
⟨3391,87069271,9331092⟩,
⟨3407,86415960,9296019⟩,
⟨3413,86173019,9282943⟩,
⟨3433,85371180,9239653⟩,
⟨3449,84738400,9205347⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c15 : List PowerRow := [
⟨3457,84424863,9188301⟩,
⟨3461,84268801,9179804⟩,
⟨3463,84190945,9175563⟩,
⟨3467,84035585,9167093⟩,
⟨3469,83958079,9162865⟩,
⟨3491,83113125,9116640⟩,
⟨3499,82809291,9099961⟩,
⟨3511,82356910,9075071⟩,
⟨3517,82132224,9062684⟩,
⟨3527,81759954,9042122⟩,
⟨3529,81685829,9038022⟩,
⟨3533,81537906,9029835⟩,
⟨3539,81316836,9017585⟩,
⟨3541,81243362,9013510⟩,
⟨3547,81023588,9001311⟩,
⟨3557,80659437,8981060⟩,
⟨3559,80586926,8977023⟩,
⟨3571,80154076,8952881⟩,
⟨3581,79796246,8932875⟩,
⟨3583,79724991,8928886⟩,
⟨3593,79370264,8909000⟩,
⟨3607,78877937,8881326⟩,
⟨3613,78668457,8869525⟩,
⟨3617,78529306,8861677⟩,
⟨3623,78321327,8849934⟩,
⟨3631,78045411,8834332⟩,
⟨3637,77839509,8822671⟩,
⟨3643,77634489,8811044⟩,
⟨3659,77092036,8780208⟩,
⟨3671,76689226,8757239⟩,
⟨3673,76622424,8753424⟩,
⟨3677,76489102,8745805⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c16 : List PowerRow := [
⟨3691,76025433,8719257⟩,
⟨3697,75828113,8707934⟩,
⟨3701,75697029,8700404⟩,
⟨3709,75435963,8685388⟩,
⟨3719,75111682,8666700⟩,
⟨3727,74853885,8651814⟩,
⟨3733,74661479,8640688⟩,
⟨3739,74469876,8629593⟩,
⟨3761,73774120,8589187⟩,
⟨3767,73586201,8578240⟩,
⟨3769,73523734,8574599⟩,
⟨3779,73212687,8556442⟩,
⟨3793,72780800,8531167⟩,
⟨3797,72658164,8523976⟩,
⟨3803,72474838,8513216⟩,
⟨3821,71929346,8481117⟩,
⟨3823,71869148,8477568⟩,
⟨3833,71569381,8459869⟩,
⟨3847,71153108,8435231⟩,
⟨3851,71034895,8428221⟩,
⟨3853,70975908,8424721⟩,
⟨3863,70682164,8407269⟩,
⟨3877,70274229,8382973⟩,
⟨3881,70158379,8376060⟩,
⟨3889,69927606,8362273⟩,
⟨3907,69412856,8331438⟩,
⟨3911,69299303,8324621⟩,
⟨3917,69129539,8314418⟩,
⟨3919,69073101,8311023⟩,
⟨3923,68960449,8304243⟩,
⟨3929,68792030,8294097⟩,
⟨3931,68736039,8290721⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16c17 : List PowerRow := [
⟨3943,68401642,8270529⟩,
⟨3947,68290764,8263823⟩,
⟨3967,67740727,8230476⟩,
⟨3989,67143954,8194142⟩,
⟨4001,66822034,8174475⟩,
⟨4003,66768624,8171207⟩,
⟨4007,66662013,8164681⟩,
⟨4013,66502614,8154914⟩,
⟨4019,66343834,8145173⟩,
⟨4021,66291044,8141932⟩,
⟨4027,66133082,8132225⟩,
⟨4049,65559092,8096857⟩,
⟨4051,65507313,8093659⟩,
⟨4057,65352373,8084082⟩,
⟨4073,64942098,8058667⟩,
⟨4079,64789323,8049182⟩,
⟨4091,64485520,8030288⟩,
⟨4093,64435111,8027149⟩,
⟨4099,64284268,8017748⟩,
⟨4111,63984298,7999019⟩,
⟨4127,63587862,7974200⟩,
⟨4129,63538588,7971110⟩,
⟨4133,63440226,7964938⟩,
⟨4139,63293147,7955700⟩,
⟨4153,62952109,7934237⟩,
⟨4157,62855217,7928129⟩,
⟨4159,62806863,7925079⟩,
⟨4177,62374376,7897745⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample16 : WindowData := ⟨36700160000,73400320000,4186,3323196225,191572858202,93343992606304,9661469485,sample16c0 ++ sample16c1 ++ sample16c2 ++ sample16c3 ++ sample16c4 ++ sample16c5 ++ sample16c6 ++ sample16c7 ++ sample16c8 ++ sample16c9 ++ sample16c10 ++ sample16c11 ++ sample16c12 ++ sample16c13 ++ sample16c14 ++ sample16c15 ++ sample16c16 ++ sample16c17⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r0 : sample16c0.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t0 : (sample16c0.map (rowRat sample16)).sum=(666670771:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r1 : sample16c1.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t1 : (sample16c1.map (rowRat sample16)).sum=(8770708:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r2 : sample16c2.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t2 : (sample16c2.map (rowRat sample16)).sum=(2758319:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r3 : sample16c3.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t3 : (sample16c3.map (rowRat sample16)).sum=(1397318:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r4 : sample16c4.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t4 : (sample16c4.map (rowRat sample16)).sum=(746814:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r5 : sample16c5.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t5 : (sample16c5.map (rowRat sample16)).sum=(489410:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r6 : sample16c6.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t6 : (sample16c6.map (rowRat sample16)).sum=(307667:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r7 : sample16c7.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t7 : (sample16c7.map (rowRat sample16)).sum=(221046:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r8 : sample16c8.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t8 : (sample16c8.map (rowRat sample16)).sum=(187924:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r9 : sample16c9.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t9 : (sample16c9.map (rowRat sample16)).sum=(121935:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r10 : sample16c10.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t10 : (sample16c10.map (rowRat sample16)).sum=(107007:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r11 : sample16c11.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t11 : (sample16c11.map (rowRat sample16)).sum=(76035:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r12 : sample16c12.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t12 : (sample16c12.map (rowRat sample16)).sum=(72403:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r13 : sample16c13.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t13 : (sample16c13.map (rowRat sample16)).sum=(56064:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r14 : sample16c14.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t14 : (sample16c14.map (rowRat sample16)).sum=(49051:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r15 : sample16c15.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t15 : (sample16c15.map (rowRat sample16)).sum=(44984:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r16 : sample16c16.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t16 : (sample16c16.map (rowRat sample16)).sum=(36982:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16r17 : sample16c17.all (fun r => decide (rowPass sample16 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16t17 : (sample16c17.map (rowRat sample16)).sum=(28426:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16_seq : sample16.rows.map PowerRow.q=primeSeq sample16.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16_ok : ValidWindow sample16 := by
  refine ⟨by decide,by decide,by decide,by decide,sample16_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample16c0 ++ sample16c1 ++ sample16c2 ++ sample16c3 ++ sample16c4 ++ sample16c5 ++ sample16c6 ++ sample16c7 ++ sample16c8 ++ sample16c9 ++ sample16c10 ++ sample16c11 ++ sample16c12 ++ sample16c13 ++ sample16c14 ++ sample16c15 ++ sample16c16 ++ sample16c17).all (fun r => decide (rowPass sample16 r))=true
    simp only [List.all_append,sample16r0,sample16r1,sample16r2,sample16r3,sample16r4,sample16r5,sample16r6,sample16r7,sample16r8,sample16r9,sample16r10,sample16r11,sample16r12,sample16r13,sample16r14,sample16r15,sample16r16,sample16r17,Bool.and_self]
  · have H : (682142864:ℚ)/1000000000+farRat sample16+(38:ℚ)/10000+quotaRat sample16< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample16c0 ++ sample16c1 ++ sample16c2 ++ sample16c3 ++ sample16c4 ++ sample16c5 ++ sample16c6 ++ sample16c7 ++ sample16c8 ++ sample16c9 ++ sample16c10 ++ sample16c11 ++ sample16c12 ++ sample16c13 ++ sample16c14 ++ sample16c15 ++ sample16c16 ++ sample16c17).map (rowRat sample16)).sum
      +farRat sample16+(38:ℚ)/10000+quotaRat sample16< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample16t0,sample16t1,sample16t2,sample16t3,sample16t4,sample16t5,sample16t6,sample16t7,sample16t8,sample16t9,sample16t10,sample16t11,sample16t12,sample16t13,sample16t14,sample16t15,sample16t16,sample16t17]
    have hs : ((666670771:ℚ)/1000000000+(8770708:ℚ)/1000000000+(2758319:ℚ)/1000000000+(1397318:ℚ)/1000000000+(746814:ℚ)/1000000000+(489410:ℚ)/1000000000+(307667:ℚ)/1000000000+(221046:ℚ)/1000000000+(187924:ℚ)/1000000000+(121935:ℚ)/1000000000+(107007:ℚ)/1000000000+(76035:ℚ)/1000000000+(72403:ℚ)/1000000000+(56064:ℚ)/1000000000+(49051:ℚ)/1000000000+(44984:ℚ)/1000000000+(36982:ℚ)/1000000000+(28426:ℚ)/1000000000)=(682142864:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c0 : List PowerRow := [
⟨5,5138795780635,2266891215⟩,
⟨7,2999552735844,1731921689⟩,
⟨11,1455409044730,1206403351⟩,
⟨13,1114048253450,1055484843⟩,
⟨17,725262281111,851623322⟩,
⟨19,607026434968,779119013⟩,
⟨23,447145462655,668689362⟩,
⟨29,308586248802,555505400⟩,
⟨31,277354141781,526644227⟩,
⟨37,208973206826,457135874⟩,
⟨41,177320601182,421094528⟩,
⟨43,164309939929,405351626⟩,
⟨47,142513758260,377509945⟩,
⟨53,117590428905,342914609⟩,
⟨59,99049011841,314720530⟩,
⟨61,93904332466,306438139⟩,
⟨67,80815317126,284280350⟩,
⟨71,73654622478,271393852⟩,
⟨73,70452561806,265429015⟩,
⟨79,62088335865,249175312⟩,
⟨83,57370471348,239521338⟩,
⟨89,51308504359,226513807⟩,
⟨97,44707315296,211441045⟩,
⟨101,41908215431,204714962⟩,
⟨103,40613816874,201528700⟩,
⟨107,38211960620,195478799⟩,
⟨109,37096331949,192604081⟩,
⟨113,35017719228,187130220⟩,
⟨127,29048747547,170436932⟩,
⟨131,27642625675,166260716⟩,
⟨137,25731224761,160409554⟩,
⟨139,25141413180,158560441⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c1 : List PowerRow := [
⟨149,22496519705,149988399⟩,
⟨151,22021669990,148397002⟩,
⟨157,20690639883,143842414⟩,
⟨163,19485573782,139590737⟩,
⟨167,18744204422,136909476⟩,
⟨173,17714936536,133097471⟩,
⟨179,16774458760,129516250⟩,
⟨181,16478878286,128370084⟩,
⟨191,15120285036,122964569⟩,
⟨193,14870366465,121944113⟩,
⟨197,14390219019,119959239⟩,
⟨199,14159517141,118993770⟩,
⟨211,12893221311,113548322⟩,
⟨223,11801184086,108633255⟩,
⟨227,11470226511,107099144⟩,
⟨229,11310364315,106350197⟩,
⟨233,11001297070,104887069⟩,
⟨239,10562743270,102775208⟩,
⟨241,10422840641,102092315⟩,
⟨251,9766420326,98825201⟩,
⟨257,9404167774,96975089⟩,
⟨263,9063254352,95201126⟩,
⟨269,8741978173,93498547⟩,
⟨271,8638980634,92946117⟩,
⟨277,8341530370,91331979⟩,
⟨281,8152358208,90290411⟩,
⟨283,8060371690,89779573⟩,
⟨293,7624742356,87319771⟩,
⟨307,7076067467,84119365⟩,
⟨311,6931013478,83252709⟩,
⟨313,6860289227,82826863⟩,
⟨317,6722310157,81989696⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c2 : List PowerRow := [
⟨331,6273191940,79203485⟩,
⟨337,6095446509,78073341⟩,
⟨347,5816827786,76268131⟩,
⟨349,5763584738,75918277⟩,
⟨353,5659444916,75229283⟩,
⟨359,5508866502,74221739⟩,
⟨367,5317991796,72924563⟩,
⟨373,5181783156,71984604⟩,
⟨379,5051154237,71071473⟩,
⟨383,4967013353,70477042⟩,
⟨389,4845002480,69606053⟩,
⟨397,4689737722,68481660⟩,
⟨401,4615113325,67934626⟩,
⟨409,4471529220,66869494⟩,
⟨419,4302005181,65589673⟩,
⟨421,4269352486,65340283⟩,
⟨431,4111968070,64124630⟩,
⟨433,4081621526,63887570⟩,
⟨439,3992731752,63188067⟩,
⟨443,3935205385,62731216⟩,
⟨449,3851405269,62059692⟩,
⟨457,3744100052,61189052⟩,
⟨461,3692256683,60763943⟩,
⟨463,3666770935,60553869⟩,
⟨467,3616648958,60138582⟩,
⟨479,3472774184,58930249⟩,
⟨487,3381948796,58154526⟩,
⟨491,3337974222,57775205⟩,
⟨499,3252763536,57033004⟩,
⟨503,3211475327,56669881⟩,
⟨509,3151119797,56134836⟩,
⟨521,3035798965,55098085⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c3 : List PowerRow := [
⟨523,3017245607,54929461⟩,
⟨541,2858233741,53462452⟩,
⟨547,2808236267,52992795⟩,
⟨557,2728004319,52230301⟩,
⟨563,2681636660,51784522⟩,
⟨569,2636536206,51347213⟩,
⟨571,2621776055,51203282⟩,
⟨577,2578291785,50776883⟩,
⟨587,2508374655,50083677⟩,
⟨593,2467890331,49677866⟩,
⟨599,2428457180,49279379⟩,
⟨601,2415539873,49148143⟩,
⟨607,2377450373,48759106⟩,
⟨613,2340327343,48376930⟩,
⟨617,2316098917,48125866⟩,
⟨619,2304137157,48001429⟩,
⟨631,2234428135,47269739⟩,
⟨641,2178916154,46678862⟩,
⟨643,2168082526,46562674⟩,
⟨647,2146676079,46332236⟩,
⟨653,2115204082,45991348⟩,
⟨659,2084475056,45656052⟩,
⟨661,2074392964,45545505⟩,
⟨673,2015529983,44894655⟩,
⟨677,1996510029,44682324⟩,
⟨683,1968521851,44368028⟩,
⟨691,1932184038,43956616⟩,
⟨701,1888271930,43454251⟩,
⟨709,1854297401,43061554⟩,
⟨719,1813205974,42581757⟩,
⟨727,1781387123,42206482⟩,
⟨733,1758113896,41929869⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c4 : List PowerRow := [
⟨739,1735330758,41657302⟩,
⟨743,1720407249,41477793⟩,
⟨751,1691178570,41123942⟩,
⟨757,1669782706,40862975⟩,
⟨761,1655762015,40691056⟩,
⟨769,1628288000,40352051⟩,
⟨773,1614827645,40184919⟩,
⟨787,1569111460,39612012⟩,
⟨797,1537729874,39213899⟩,
⟨809,1501397649,38747873⟩,
⟨811,1495477899,38671410⟩,
⟨821,1466440055,38294126⟩,
⟨823,1460742380,38219660⟩,
⟨827,1449454379,38071701⟩,
⟨829,1443863431,37998203⟩,
⟨839,1416427104,37635451⟩,
⟨853,1379414910,37140476⟩,
⟨857,1369127996,37001730⟩,
⟨859,1364031199,36932793⟩,
⟨863,1353929631,36795783⟩,
⟨877,1319514043,36325116⟩,
⟨881,1309941534,36193115⟩,
⟨883,1305197521,36127518⟩,
⟨887,1295792835,35997123⟩,
⟨907,1250379102,35360700⟩,
⟨911,1241606458,35236437⟩,
⟨919,1224358351,34990833⟩,
⟨929,1203339641,34689187⟩,
⟨937,1186943429,34452046⟩,
⟨941,1178881001,34334837⟩,
⟨947,1166953093,34160696⟩,
⟨953,1155220069,33988529⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c5 : List PowerRow := [
⟨967,1128576512,33594293⟩,
⟨971,1121147101,33483535⟩,
⟨977,1110151024,33318929⟩,
⟨983,1099329134,33156133⟩,
⟨991,1085164353,32941833⟩,
⟨997,1074734308,32783141⟩,
⟨1009,1054356549,32470857⟩,
⟨1013,1047703159,32368244⟩,
⟨1019,1037850196,32215683⟩,
⟨1021,1034599296,32165188⟩,
⟨1031,1018590219,31915361⟩,
⟨1033,1015436690,31865918⟩,
⟨1039,1006070674,31718618⟩,
⟨1049,990769400,31476490⟩,
⟨1051,987754508,31428562⟩,
⟨1061,972901228,31191365⟩,
⟨1063,969974111,31144408⟩,
⟨1069,961278077,31004485⟩,
⟨1087,935935877,30593070⟩,
⟨1091,930451553,30503304⟩,
⟨1093,927728945,30458644⟩,
⟨1097,922322412,30369762⟩,
⟨1103,914308055,30237528⟩,
⟨1109,906406251,30106582⟩,
⟨1117,896041840,29933958⟩,
⟨1123,888394285,29805944⟩,
⟨1129,880852232,29679155⟩,
⟨1151,854068783,29224456⟩,
⟨1153,851699661,29183894⟩,
⟨1163,840012643,28982972⟩,
⟨1171,830849445,28824460⟩,
⟨1181,819621854,28629039⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c6 : List PowerRow := [
⟨1187,813003127,28513210⟩,
⟨1193,806470816,28398430⟩,
⟨1201,797892815,28246997⟩,
⟨1213,785300881,28023221⟩,
⟨1217,781175189,27949512⟩,
⟨1223,775052345,27839762⟩,
⟨1229,769007107,27730978⟩,
⟨1231,767009038,27694929⟩,
⟨1237,761065169,27587410⟩,
⟨1249,749399613,27375165⟩,
⟨1259,739898587,27201077⟩,
⟨1277,723282455,26893912⟩,
⟨1279,721473684,26860263⟩,
⟨1283,717878119,26793248⟩,
⟨1289,712539096,26693428⟩,
⟨1291,710773747,26660341⟩,
⟨1297,705520121,26561629⟩,
⟨1301,702052664,26496277⟩,
⟨1303,700329307,26463736⟩,
⟨1307,696903148,26398924⟩,
⟨1319,686786411,26206611⟩,
⟨1321,685123490,26174864⟩,
⟨1327,680173785,26080142⟩,
⟨1361,653191261,25557607⟩,
⟨1367,648610153,25467826⟩,
⟨1373,644081028,25378752⟩,
⟨1381,638121651,25261070⟩,
⟨1399,625035987,25000720⟩,
⟨1409,617953473,24858670⟩,
⟨1423,608254774,24662822⟩,
⟨1427,605529086,24607501⟩,
⟨1429,604173677,24579945⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c7 : List PowerRow := [
⟨1433,601477605,24525041⟩,
⟨1439,597469990,24443200⟩,
⟨1447,592193609,24335029⟩,
⟨1451,589583752,24281346⟩,
⟨1453,588285824,24254605⟩,
⟨1459,584419770,24174776⟩,
⟨1471,576810410,24016878⟩,
⟨1481,570591467,23887057⟩,
⟨1483,569360750,23861282⟩,
⟨1487,566912217,23809919⟩,
⟨1489,565694361,23784331⟩,
⟨1493,563271365,23733339⟩,
⟨1499,559668358,23657311⟩,
⟨1511,552573716,23506887⟩,
⟨1523,545624070,23358598⟩,
⟨1531,541069509,23260901⟩,
⟨1543,534352548,23116067⟩,
⟨1549,531044723,23044408⟩,
⟨1553,528857950,22996912⟩,
⟨1559,525605114,22926080⟩,
⟨1567,521318302,22832396⟩,
⟨1571,519196158,22785877⟩,
⟨1579,514993750,22693474⟩,
⟨1583,512913231,22647588⟩,
⟨1597,505737899,22488618⟩,
⟨1601,503717727,22443657⟩,
⟨1607,500711958,22376594⟩,
⟨1609,499716507,22354340⟩,
⟨1613,497735227,22309981⟩,
⟨1619,494787146,22243812⟩,
⟨1621,493810753,22221854⟩,
⟨1627,490900282,22156270⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c8 : List PowerRow := [
⟨1637,486111034,22047926⟩,
⟨1657,476757301,21834773⟩,
⟨1663,474008105,21771728⟩,
⟨1667,472189588,21729924⟩,
⟨1669,471284577,21709090⟩,
⟨1693,460640621,21462540⟩,
⟨1697,458904608,21422059⟩,
⟨1699,458040584,21401883⟩,
⟨1709,453759850,21301640⟩,
⟨1721,448708166,21182733⟩,
⟨1723,447875104,21163060⟩,
⟨1733,443747241,21065309⟩,
⟨1741,440489269,20987837⟩,
⟨1747,438071216,20930151⟩,
⟨1753,435674660,20872822⟩,
⟨1759,433299336,20815844⟩,
⟨1777,426298183,20646990⟩,
⟨1783,424005234,20591388⟩,
⟨1787,422487712,20554506⟩,
⟨1789,421732258,20536121⟩,
⟨1801,417245274,20426583⟩,
⟨1811,413565065,20336300⟩,
⟨1823,409217970,20229137⟩,
⟨1831,406360995,20158398⟩,
⟨1847,400743359,20018576⟩,
⟨1861,395930692,19898008⟩,
⟨1867,393896805,19846834⟩,
⟨1871,392550293,19812882⟩,
⟨1873,391879840,19795956⟩,
⟨1877,390544504,19762199⟩,
⟨1879,389879606,19745370⟩,
⟨1889,386582539,19661703⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c9 : List PowerRow := [
⟨1901,382685476,19562349⟩,
⟨1907,380760824,19513094⟩,
⟨1913,378851852,19464118⟩,
⟨1931,373217267,19318832⟩,
⟨1933,372599613,19302840⟩,
⟨1949,367717606,19175965⟩,
⟨1951,367114667,19160237⟩,
⟨1973,360586971,18989128⟩,
⟨1979,358839378,18943057⟩,
⟨1987,356530575,18882018⟩,
⟨1993,354814769,18836528⟩,
⟨1997,353678339,18806338⟩,
⟨1999,353112341,18791284⟩,
⟨2003,351984750,18761257⟩,
⟨2011,349747045,18701526⟩,
⟨2017,348083894,18657007⟩,
⟨2027,345340385,18583337⟩,
⟨2029,344795899,18568681⟩,
⟨2039,342094274,18495791⟩,
⟨2053,338369374,18394820⟩,
⟨2063,335748902,18323453⟩,
⟨2069,334192409,18280931⟩,
⟨2081,331114377,18196549⟩,
⟨2083,330605850,18182570⟩,
⟨2087,329592597,18154686⟩,
⟨2089,329087861,18140779⟩,
⟨2099,326582918,18071606⟩,
⟨2111,323617645,17989376⟩,
⟨2113,323127686,17975753⟩,
⟨2129,319251031,17867598⟩,
⟨2131,318771765,17854181⟩,
⟨2137,317340960,17814067⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c10 : List PowerRow := [
⟨2141,316392878,17787436⟩,
⟨2143,315920562,17774155⟩,
⟨2153,313576074,17708080⟩,
⟨2161,311720769,17655616⟩,
⟨2179,307610955,17538842⟩,
⟨2203,302266607,17385817⟩,
⟨2207,301390552,17360604⟩,
⟨2213,300084182,17322939⟩,
⟨2221,298356616,17273003⟩,
⟨2237,294949587,17174097⟩,
⟨2239,294528155,17161823⟩,
⟨2243,293688221,17137335⟩,
⟨2251,292019985,17088593⟩,
⟨2267,288729351,16992038⟩,
⟨2269,288322260,16980055⟩,
⟨2273,287510870,16956146⟩,
⟨2281,285899180,16908554⟩,
⟨2287,284700024,16873057⟩,
⟨2293,283509019,16837727⟩,
⟨2297,282719507,16814265⟩,
⟨2309,280372280,16744321⟩,
⟨2311,279984155,16732728⟩,
⟨2333,275771756,16606377⟩,
⟨2339,274640772,16572290⟩,
⟨2341,274265452,16560962⟩,
⟨2347,273144477,16527084⟩,
⟨2351,272401290,16504584⟩,
⟨2357,271292654,16470964⟩,
⟨2371,268734163,16393114⟩,
⟨2377,267649648,16360002⟩,
⟨2381,266930582,16338011⟩,
⟨2383,266572226,16327040⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c11 : List PowerRow := [
⟨2389,265501835,16294228⟩,
⟨2393,264792115,16272435⟩,
⟨2399,263733301,16239868⟩,
⟨2411,261636198,16175173⟩,
⟨2417,260597789,16143042⟩,
⟨2423,259566059,16111054⟩,
⟨2437,257184340,16036968⟩,
⟨2441,256510366,16015941⟩,
⟨2447,255504772,15984517⟩,
⟨2459,253512700,15922083⟩,
⟨2467,252198633,15880763⟩,
⟨2473,251220329,15849932⟩,
⟨2477,250571548,15829452⟩,
⟨2503,246420031,15697772⟩,
⟨2521,243610955,15608042⟩,
⟨2531,242072767,15558688⟩,
⟨2539,240853546,15519458⟩,
⟨2543,240247673,15499925⟩,
⟨2549,239343496,15470731⟩,
⟨2551,239043332,15461027⟩,
⟨2557,238146499,15431996⟩,
⟨2579,234904437,15326593⟩,
⟨2591,233166152,15269780⟩,
⟨2593,232878470,15260357⟩,
⟨2609,230597630,15185442⟩,
⟨2617,229470790,15148294⟩,
⟨2621,228910721,15129796⟩,
⟨2633,227243773,15074607⟩,
⟨2647,225323797,15010790⟩,
⟨2657,223968468,14965577⟩,
⟨2659,223698992,14956571⟩,
⟨2663,223161617,14938595⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c12 : List PowerRow := [
⟨2671,222093141,14902790⟩,
⟨2677,221297227,14876063⟩,
⟨2683,220505939,14849443⟩,
⟨2687,219980964,14831756⟩,
⟨2689,219719238,14822930⟩,
⟨2693,219197300,14805314⟩,
⟨2699,218418164,14778978⟩,
⟨2707,217386293,14744026⟩,
⟨2711,216873325,14726620⟩,
⟨2713,216617579,14717934⟩,
⟨2719,215853271,14691946⟩,
⟨2729,214589125,14648861⟩,
⟨2731,214337740,14640278⟩,
⟨2741,213087959,14597533⟩,
⟨2749,212096637,14563538⟩,
⟨2753,211603783,14546608⟩,
⟨2767,209893366,14487698⟩,
⟨2777,208685349,14445946⟩,
⟨2789,207250575,14396201⟩,
⟨2791,207013004,14387947⟩,
⟨2797,206302942,14363250⟩,
⟨2801,205831762,14346839⟩,
⟨2803,205596828,14338649⟩,
⟨2819,203732937,14273505⟩,
⟨2833,202124448,14217048⟩,
⟨2837,201668668,14201010⟩,
⟨2843,200988122,14177028⟩,
⟨2851,200086515,14145195⟩,
⟨2857,199414614,14121424⟩,
⟨2861,198968715,14105628⟩,
⟨2879,196982073,14035031⟩,
⟨2887,196109446,14003909⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c13 : List PowerRow := [
⟨2897,195027464,13965224⟩,
⟨2903,194382923,13942128⟩,
⟨2909,193741837,13919118⟩,
⟨2917,192892384,13888571⟩,
⟨2927,191839048,13850598⟩,
⟨2939,190587331,13805338⟩,
⟨2953,189143688,13752952⟩,
⟨2957,188734479,13738067⟩,
⟨2963,188123359,13715807⟩,
⟨2969,187515448,13693628⟩,
⟨2971,187313520,13686253⟩,
⟨2999,184523219,13583933⟩,
⟨3001,184326499,13576690⟩,
⟨3011,183347992,13540606⟩,
⟨3019,182571249,13511893⟩,
⟨3023,182184880,13497588⟩,
⟨3037,180842999,13447788⟩,
⟨3041,180462552,13433636⟩,
⟨3049,179705549,13405430⟩,
⟨3061,178579680,13363371⟩,
⟨3067,178021037,13342453⟩,
⟨3079,176912233,13300836⟩,
⟨3083,176545124,13287029⟩,
⟨3089,175996777,13266378⟩,
⟨3109,174188794,13198061⟩,
⟨3119,173296091,13164198⟩,
⟨3121,173118443,13157449⟩,
⟨3137,171707845,13103734⟩,
⟨3163,169455106,13017493⟩,
⟨3167,169112794,13004338⟩,
⟨3169,168942060,12997772⟩,
⟨3181,167923507,12958531⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c14 : List PowerRow := [
⟨3187,167417968,12939010⟩,
⟨3191,167082314,12926033⟩,
⟨3203,166081885,12887277⟩,
⟨3209,165585315,12867996⟩,
⟨3217,164926966,12842390⟩,
⟨3221,164599385,12829630⟩,
⟨3229,163947385,12804195⟩,
⟨3251,162175862,12734829⟩,
⟨3253,162016358,12728565⟩,
⟨3257,161698114,12716058⟩,
⟨3259,161539372,12709814⟩,
⟨3271,160592218,12672499⟩,
⟨3299,158416955,12586380⟩,
⟨3301,158263413,12580279⟩,
⟨3307,157804235,12562016⟩,
⟨3313,157347218,12543812⟩,
⟨3319,156892348,12525668⟩,
⟨3323,156590287,12513605⟩,
⟨3329,156138965,12495558⟩,
⟨3331,155988993,12489556⟩,
⟨3343,155094060,12453677⟩,
⟨3347,154797602,12441769⟩,
⟨3359,153913729,12406198⟩,
⟨3361,153767215,12400291⟩,
⟨3371,153038029,12370854⟩,
⟨3373,152892866,12364986⟩,
⟨3389,151739573,12318262⟩,
⟨3391,151596405,12312450⟩,
⟨3407,150458925,12266170⟩,
⟨3413,150035941,12248916⟩,
⟨3433,148639858,12191795⟩,
⟨3449,147538124,12146528⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c15 : List PowerRow := [
⟨3457,146992224,12124035⟩,
⟨3461,146720503,12112824⟩,
⟨3463,146584949,12107228⟩,
⟨3467,146314451,12096052⟩,
⟨3469,146179505,12090472⟩,
⟨3491,144708356,12029479⟩,
⟨3499,144179349,12007471⟩,
⟨3511,143391709,11974628⟩,
⟨3517,143000507,11958282⟩,
⟨3527,142352347,11931151⟩,
⟨3529,142223288,11925741⟩,
⟨3533,141965739,11914938⟩,
⟨3539,141580834,11898775⟩,
⟨3541,141452909,11893398⟩,
⟨3547,141070260,11877301⟩,
⟨3557,140436237,11850580⟩,
⟨3559,140309988,11845252⟩,
⟨3571,139556352,11813398⟩,
⟨3581,138933333,11786999⟩,
⟨3583,138809271,11781735⟩,
⟨3593,138191656,11755495⟩,
⟨3607,137334465,11718979⟩,
⟨3613,136969739,11703408⟩,
⟨3617,136727462,11693052⟩,
⟨3623,136365350,11677558⟩,
⟨3631,135884953,11656971⟩,
⟨3637,135526457,11641584⟩,
⟨3643,135169496,11626242⟩,
⟨3659,134225031,11585553⟩,
⟨3671,133523698,11555246⟩,
⟨3673,133407388,11550212⟩,
⟨3677,133175262,11540159⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c16 : List PowerRow := [
⟨3691,132367966,11505128⟩,
⟨3697,132024413,11490188⟩,
⟨3701,131796183,11480252⟩,
⟨3709,131341640,11460439⟩,
⟨3719,130777034,11435779⟩,
⟨3727,130328183,11416137⟩,
⟨3733,129993185,11401456⟩,
⟨3739,129659584,11386817⟩,
⟨3761,128448203,11333500⟩,
⟨3767,128121016,11319056⟩,
⟨3769,128012255,11314251⟩,
⟨3779,127470691,11290292⟩,
⟨3793,126718732,11256942⟩,
⟨3797,126505210,11247454⟩,
⟨3803,126186021,11233256⟩,
⟨3821,125236265,11190901⟩,
⟨3823,125131454,11186218⟩,
⟨3833,124609530,11162864⟩,
⟨3847,123884756,11130353⟩,
⟨3851,123678935,11121104⟩,
⟨3853,123576233,11116485⟩,
⟨3863,123064796,11093458⟩,
⟨3877,122354539,11061399⟩,
⟨3881,122152832,11052278⟩,
⟨3889,121751034,11034086⟩,
⟨3907,120854802,10993399⟩,
⟨3911,120657094,10984403⟩,
⟨3917,120361517,10970940⟩,
⟨3919,120263253,10966461⟩,
⟨3923,120067115,10957515⟩,
⟨3929,119773881,10944126⟩,
⟨3931,119676395,10939671⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c17 : List PowerRow := [
⟨3943,119094176,10913028⟩,
⟨3947,118901125,10904180⟩,
⟨3967,117943455,10860178⟩,
⟨3989,116904414,10812235⟩,
⟨4001,116343918,10786284⟩,
⟨4003,116250927,10781973⟩,
⟨4007,116065306,10773361⟩,
⟨4013,115787776,10760473⟩,
⟨4019,115511323,10747620⟩,
⟨4021,115419410,10743343⟩,
⟨4027,115144384,10730536⟩,
⟨4049,114145009,10683867⟩,
⟨4051,114054855,10679647⟩,
⟨4057,113785089,10667010⟩,
⟨4073,113070760,10633474⟩,
⟨4079,112804763,10620959⟩,
⟨4091,112275811,10596029⟩,
⟨4093,112188044,10591886⟩,
⟨4099,111925411,10579481⟩,
⟨4111,111403133,10554769⟩,
⟨4127,110712898,10522020⟩,
⟨4129,110627107,10517943⟩,
⟨4133,110455849,10509798⟩,
⟨4139,110199769,10497608⟩,
⟨4153,109605987,10469288⟩,
⟨4157,109437290,10461228⟩,
⟨4159,109353099,10457204⟩,
⟨4177,108600096,10421137⟩,
⟨4201,107609119,10373482⟩,
⟨4211,107200542,10353770⟩,
⟨4217,106956604,10341983⟩,
⟨4219,106875492,10338061⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c18 : List PowerRow := [
⟨4229,106471426,10318500⟩,
⟨4231,106390911,10314597⟩,
⟨4241,105989814,10295136⟩,
⟨4243,105909890,10291254⟩,
⟨4253,105511733,10271891⟩,
⟨4259,105274005,10260313⟩,
⟨4261,105194955,10256460⟩,
⟨4271,104801151,10237244⟩,
⟨4273,104722678,10233410⟩,
⟨4283,104331740,10214291⟩,
⟨4289,104098314,10202859⟩,
⟨4297,103788396,10187660⟩,
⟨4327,102639455,10131114⟩,
⟨4337,102261061,10112422⟩,
⟨4339,102185654,10108692⟩,
⟨4349,101809971,10090093⟩,
⟨4357,101511039,10075269⟩,
⟨4363,101287774,10064183⟩,
⟨4373,100917435,10045768⟩,
⟨4391,100256345,10012810⟩,
⟨4397,100037544,10001878⟩,
⟨4409,99602264,9980094⟩,
⟨4421,99170053,9958417⟩,
⟨4423,99098314,9954814⟩,
⟨4441,98456441,9922522⟩,
⟨4447,98243983,9911811⟩,
⟨4451,98102758,9904684⟩,
⟨4457,97891538,9894016⟩,
⟨4463,97681057,9883373⟩,
⟨4481,97054004,9851600⟩,
⟨4483,96984736,9848083⟩,
⟨4493,96639594,9830544⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17c19 : List PowerRow := [
⟨4507,96159739,9806108⟩,
⟨4513,95955271,9795677⟩,
⟨4517,95819351,9788736⟩,
⟨4519,95751508,9785270⟩,
⟨4523,95616056,9778347⟩,
⟨4547,94809846,9737035⟩,
⟨4549,94743161,9733610⟩,
⟨4561,94344645,9713118⟩,
⟨4567,94146407,9702908⟩,
⟨4583,93621069,9675799⟩,
⟨4591,93360184,9662308⟩,
⟨4597,93165295,9652218⟩,
⟨4603,92971066,9642151⟩,
⟨4621,92392309,9612092⟩,
⟨4637,91882756,9585550⟩,
⟨4639,91819383,9582244⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample17 : WindowData := ⟨73400320000,100000000000,4641,4186964877,270924934253,162521330687453,12748385415,sample17c0 ++ sample17c1 ++ sample17c2 ++ sample17c3 ++ sample17c4 ++ sample17c5 ++ sample17c6 ++ sample17c7 ++ sample17c8 ++ sample17c9 ++ sample17c10 ++ sample17c11 ++ sample17c12 ++ sample17c13 ++ sample17c14 ++ sample17c15 ++ sample17c16 ++ sample17c17 ++ sample17c18 ++ sample17c19⟩
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r0 : sample17c0.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t0 : (sample17c0.map (rowRat sample17)).sum=(655386923:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r1 : sample17c1.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t1 : (sample17c1.map (rowRat sample17)).sum=(8403606:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r2 : sample17c2.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t2 : (sample17c2.map (rowRat sample17)).sum=(2620144:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r3 : sample17c3.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t3 : (sample17c3.map (rowRat sample17)).sum=(1322152:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r4 : sample17c4.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t4 : (sample17c4.map (rowRat sample17)).sum=(739698:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r5 : sample17c5.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t5 : (sample17c5.map (rowRat sample17)).sum=(495385:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r6 : sample17c6.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t6 : (sample17c6.map (rowRat sample17)).sum=(311389:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r7 : sample17c7.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t7 : (sample17c7.map (rowRat sample17)).sum=(223694:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r8 : sample17c8.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t8 : (sample17c8.map (rowRat sample17)).sum=(190160:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r9 : sample17c9.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t9 : (sample17c9.map (rowRat sample17)).sum=(123368:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r10 : sample17c10.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t10 : (sample17c10.map (rowRat sample17)).sum=(108239:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r11 : sample17c11.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t11 : (sample17c11.map (rowRat sample17)).sum=(76896:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r12 : sample17c12.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t12 : (sample17c12.map (rowRat sample17)).sum=(73212:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r13 : sample17c13.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t13 : (sample17c13.map (rowRat sample17)).sum=(56672:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r14 : sample17c14.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t14 : (sample17c14.map (rowRat sample17)).sum=(49581:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r15 : sample17c15.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t15 : (sample17c15.map (rowRat sample17)).sum=(45445:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r16 : sample17c16.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t16 : (sample17c16.map (rowRat sample17)).sum=(37362:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r17 : sample17c17.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t17 : (sample17c17.map (rowRat sample17)).sum=(32521:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r18 : sample17c18.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t18 : (sample17c18.map (rowRat sample17)).sum=(26012:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17r19 : sample17c19.all (fun r => decide (rowPass sample17 r))=true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17t19 : (sample17c19.map (rowRat sample17)).sum=(15441:ℚ)/1000000000 := by
  decide +kernel
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17_seq : sample17.rows.map PowerRow.q=primeSeq sample17.edge := by
  rw [←fastPrimeSeq_eq]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17_ok : ValidWindow sample17 := by
  refine ⟨by decide,by decide,by decide,by decide,sample17_seq,?_,by decide,by decide +kernel,?_⟩
  · change (sample17c0 ++ sample17c1 ++ sample17c2 ++ sample17c3 ++ sample17c4 ++ sample17c5 ++ sample17c6 ++ sample17c7 ++ sample17c8 ++ sample17c9 ++ sample17c10 ++ sample17c11 ++ sample17c12 ++ sample17c13 ++ sample17c14 ++ sample17c15 ++ sample17c16 ++ sample17c17 ++ sample17c18 ++ sample17c19).all (fun r => decide (rowPass sample17 r))=true
    simp only [List.all_append,sample17r0,sample17r1,sample17r2,sample17r3,sample17r4,sample17r5,sample17r6,sample17r7,sample17r8,sample17r9,sample17r10,sample17r11,sample17r12,sample17r13,sample17r14,sample17r15,sample17r16,sample17r17,sample17r18,sample17r19,Bool.and_self]
  · have H : (670337900:ℚ)/1000000000+farRat sample17+(38:ℚ)/10000+quotaRat sample17< (99:ℚ)/100 := by decide +kernel
    unfold totalRat
    change ((sample17c0 ++ sample17c1 ++ sample17c2 ++ sample17c3 ++ sample17c4 ++ sample17c5 ++ sample17c6 ++ sample17c7 ++ sample17c8 ++ sample17c9 ++ sample17c10 ++ sample17c11 ++ sample17c12 ++ sample17c13 ++ sample17c14 ++ sample17c15 ++ sample17c16 ++ sample17c17 ++ sample17c18 ++ sample17c19).map (rowRat sample17)).sum
      +farRat sample17+(38:ℚ)/10000+quotaRat sample17< (99:ℚ)/100
    simp only [List.map_append,List.sum_append,sample17t0,sample17t1,sample17t2,sample17t3,sample17t4,sample17t5,sample17t6,sample17t7,sample17t8,sample17t9,sample17t10,sample17t11,sample17t12,sample17t13,sample17t14,sample17t15,sample17t16,sample17t17,sample17t18,sample17t19]
    have hs : ((655386923:ℚ)/1000000000+(8403606:ℚ)/1000000000+(2620144:ℚ)/1000000000+(1322152:ℚ)/1000000000+(739698:ℚ)/1000000000+(495385:ℚ)/1000000000+(311389:ℚ)/1000000000+(223694:ℚ)/1000000000+(190160:ℚ)/1000000000+(123368:ℚ)/1000000000+(108239:ℚ)/1000000000+(76896:ℚ)/1000000000+(73212:ℚ)/1000000000+(56672:ℚ)/1000000000+(49581:ℚ)/1000000000+(45445:ℚ)/1000000000+(37362:ℚ)/1000000000+(32521:ℚ)/1000000000+(26012:ℚ)/1000000000+(15441:ℚ)/1000000000)=(670337900:ℚ)/1000000000 := by norm_num
    rw [hs]
    exact H
end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def taggedClean (n : ℕ) : Finset ℕ :=
  (clean n).filter fun r => r%12=tag n

set_option maxHeartbeats 0 in
theorem mem_lane_tag {n x r : ℕ} (h : r∈lane n x) : r%12=tag n :=
  (Finset.mem_filter.mp (show r∈ap x 12 (tag n) from h)).2.2

set_option maxHeartbeats 0 in
theorem lane_cover_sums_exact_tag {n x : ℕ} (hx : 10^6≤ x) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    (lane n x).card ≤ (taggedClean n).card + (∑ q∈taggedQ n x,(laneFiber n x q).card)
      + (∑ q∈farQ n x,(laneFiber n x q).card) + (killed n (·∣n)).card := by
  classical
  let V := (taggedQ n x).biUnion (laneFiber n x)
  let A := taggedClean n
  let B := (farQ n x).biUnion (laneFiber n x)
  let C := killed n (·∣n)
  have hc : lane n x ⊆ (((A∪V)∪B)∪C) := by
    intro p hp
    have hB := lane_sub_bases hl hu hp
    by_cases h : p∈A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))))
    · have h' : ¬ ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬ q^2∣(n-p^3)/2 :=
        fun hp' => h (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB,hp'⟩,mem_lane_tag hp⟩)
      push Not at h'
      obtain ⟨q,hq,hprime,hsmall,hdiv⟩ := h'
      have hq2 : q≠2 := fun he => q2_never hm hB (he ▸ hdiv)
      have hq3 : q≠3 := fun he => lane_q3_never hm hl hu hp (he ▸ hdiv)
      have hq5 : 5≤ q := by
        have h := hprime.two_le
        by_contra! h'
        interval_cases q <;> contradiction
      have good (t : ℕ→Prop) (ht : t q) : p∈killed n t :=
        Finset.mem_filter.mpr ⟨hB,q,hq,hprime,hq2,hsmall,hdiv,ht⟩
      simp only [Finset.mem_union]
      by_cases hD : q∣n
      · exact Or.inr (good _ hD)
      · by_cases hX : q^3≤ x
        · have hqX := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans hX
          have hQ : q∈taggedQ n x := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),hprime,hq5,hD,hX⟩
          exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨q,hQ,Finset.mem_filter.mpr ⟨hp,hdiv⟩⟩)))
        · have h43 : 43< q := by
            by_contra! H
            have H' := Nat.pow_le_pow_left H 3
            norm_num at H'
            omega
          have hQ : q∈farQ n x :=
            Finset.mem_filter.mpr ⟨hq,hprime,hq2,hsmall,hD,h43,by omega⟩
          exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨q,hQ,Finset.mem_filter.mpr ⟨hp,hdiv⟩⟩))
  have hC := Finset.card_le_card hc
  have H := Finset.card_union_le ((A∪V)∪B) C
  have J := Finset.card_union_le (A∪V) B
  have K := Finset.card_union_le A V
  have hV : V.card≤∑ q∈taggedQ n x,(laneFiber n x q).card := Finset.card_biUnion_le
  have hW : B.card≤∑ q∈farQ n x,(laneFiber n x q).card := Finset.card_biUnion_le
  change _≤ A.card+_+_+C.card
  omega

set_option maxHeartbeats 0 in
theorem exact_filter_form {n a : ℕ} (h : tag n=a) :
    taggedClean n = (bases n).filter fun p => p%12=a ∧
      ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬ q^2∣(n-p^3)/2 := by
  classical
  ext p
  simp only [taggedClean,clean,Finset.mem_filter,h]
  tauto

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem farCoeff_le_002 {x : ℕ} (hx : 10^11≤ x) :
    farCoeffPow x≤ ((2:ℝ)/1000) := by
  have hA : sample17.a≤ x := by change 73400320000≤ x; omega
  have h := farCoeff_monotone sample17_ok.ha hA
  have hR : farRat sample17≤ ((2:ℚ)/1000) := by decide +kernel
  have hR' := Rat.cast_le (K:=ℝ).mpr hR
  norm_num at hR' ⊢
  exact h.trans ((farRat_bound sample17_ok).trans hR')

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exact_tagged_far_813 {n x : ℕ}
    (hLane : ((813:ℝ)/1000)*scale12 x≤ ((lane n x).card:ℝ)) (hm : n%4=1)
    (hx : 10^11≤ x) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    1+(bases n).card/Nat.log 2 n< (taggedClean n).card := by
  have h1 : 10^6≤ x := by omega
  have hc := lane_cover_sums_exact_tag h1 hm hl hu
  have hc' : ((lane n x).card:ℝ)≤ ((taggedClean n).card:ℝ)+
      (∑ q∈taggedQ n x, ((laneFiber n x q).card:ℝ))+
      (∑ q∈farQ n x, ((laneFiber n x q).card:ℝ))+((killed n (·∣n)).card:ℝ) := by exact_mod_cast hc
  let y := (x:ℝ)^((1:ℝ)/3)
  have hy : 0< y := Real.rpow_pos_of_pos (by exact_mod_cast (show 0< x by omega)) _
  have hxy : (x:ℝ)=y^3 := by
    unfold y
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hF := lane_far_bound h1 hy hxy hm hl hu
  have hsc := farCoeff_scaled (x:=x) h1
  change scale12 x*farCoeffPow x =
    ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+(4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) at hsc
  have hpos : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hf : (∑ q∈farQ n x, ((laneFiber n x q).card:ℝ))≤ ((2:ℝ)/1000)*scale12 x := by
    rw [←hsc] at hF
    calc
      _ ≤ _ := hF
      _ ≤ _ := by
        rw [mul_comm ((2:ℝ)/1000)]
        exact mul_le_mul_of_nonneg_left (farCoeff_le_002 hx) hpos
  have hU' : n≤ (2*x)^3 := by
    have H := Nat.pow_le_pow_left (show x+2≤ 2*x by omega) 3
    nlinarith
  have hd := A287299AnalyticDivScreen.loss_coefficient (by omega : 0< n) hm h1 hU'
  change ((killed n (·∣n)).card:ℝ)≤ ((19:ℝ)/10000)*scale x at hd
  have hM := mid_lane_loss hx hm hl hu
  have hS := scale11_ge1000 hx
  have hB := tagged_total_base hx hl hu
  have hCount : ((286:ℝ)/10000)*scale x≤ ((taggedClean n).card:ℝ) := by
    unfold scale12 at hM hLane hf
    linarith
  have hn : 10^33≤ n := by have H := Nat.pow_le_pow_left hx 3; norm_num at H ⊢; omega
  have hL : 109≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    ((show 2^109≤ 10^33 by decide).trans hn)
  let k := (bases n).card/Nat.log 2 n
  have hK : k*109≤ (bases n).card :=
    (Nat.mul_le_mul_left _ hL).trans (Nat.div_mul_le_self _ _)
  have hKR : (k:ℝ)*109≤ ((bases n).card:ℝ) := by exact_mod_cast hK
  change 1+k< (taggedClean n).card
  by_contra! hh
  have hCR : ((taggedClean n).card:ℝ)≤ 1+(k:ℝ) := by exact_mod_cast hh
  linarith

end A287299TaggedTwelve
end

section
section
open Finset
namespace A287299Wheel
noncomputable section
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def residues (L m a : ℕ) : Finset ℕ :=
  (range L).filter (fun i => i ≡ a [MOD m])
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem residues_card_near (L m a : ℕ) (hm : 0< m) :
    |((residues L m a).card:ℝ)-(L:ℝ)/m|≤1 := by
  classical
  let r := a%m
  have hr : r< m := Nat.mod_lt _ hm
  have lo : L/m≤ (residues L m a).card := by
    rw [←card_range (L/m)]
    apply card_le_card_of_injOn (fun k : ℕ => k*m+r)
    · intro k hk
      have hk' : k< L/m := mem_range.mp hk
      have A : (k+1)*m≤ L := (Nat.mul_le_mul_right m (by omega : k+1≤ L/m)).trans (Nat.div_mul_le_self L m)
      have B : k*m+r< L := by rw [Nat.add_mul,one_mul] at A; omega
      refine mem_filter.mpr ⟨mem_range.mpr B,?_⟩
      change (k*m+r)%m=a%m
      simp [Nat.add_mod,r]
    · intro i hi j hj E
      change i*m+r=j*m+r at E
      have K : i*m=j*m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm K
  have hi : (residues L m a).card≤ L/m+1 := by
    rw [←card_range (L/m+1)]
    apply card_le_card_of_injOn (fun k : ℕ => k/m)
    · intro i hi
      have E : i< L := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right E.le))
    · intro i hi j hj E
      change i/m=j/m at E
      have X : i%m=a%m := (mem_filter.mp hi).2
      have Y : j%m=a%m := (mem_filter.mp hj).2
      have I := Nat.mod_add_div i m
      have J := Nat.mod_add_div j m
      rw [E,X] at I
      rw [Y] at J
      exact I.symm.trans J
  have m0 : (0:ℝ)< m := by exact_mod_cast hm
  have A : ((L/m:ℕ):ℝ) ≤ (L:ℝ)/m := by
    apply (le_div_iff₀ m0).mpr
    exact_mod_cast (Nat.div_mul_le_self L m)
  have B : (L:ℝ)/m < (L/m:ℕ)+(1:ℝ) := by
    apply (div_lt_iff₀ m0).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (L/m)))
  have C : ((L/m:ℕ):ℝ)≤ (residues L m a).card := by exact_mod_cast lo
  have D : ((residues L m a).card:ℝ)≤ ((L/m:ℕ):ℝ)+1 := by exact_mod_cast hi
  exact abs_le.mpr ⟨by linarith only [B,C],by linarith only [A,D]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def goodResidues (L m a : ℕ) (ps : List ℕ) : Finset ℕ :=
  (residues L m a).filter (fun i => ∀ p∈ps, ¬p∣i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def wheelDensity (ps : List ℕ) : ℝ :=
  (ps.map (fun p => (1:ℝ)-1/(p:ℝ))).prod
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
@[simp] theorem wheelDensity_cons (p : ℕ) (ps : List ℕ) :
    wheelDensity (p::ps) = ((1:ℝ)-1/(p:ℝ))*wheelDensity ps := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheel_density_nonneg {ps : List ℕ} (H : ∀ p∈ps, 1< p) : 0≤ wheelDensity ps := by
  induction ps with
  | nil => simp [wheelDensity]
  | cons p ps ih =>
    have P : (1:ℝ)< p := by exact_mod_cast H p (by simp)
    have D : 1/(p:ℝ)≤ 1 := (div_le_one (by linarith : (0:ℝ)< p)).mpr P.le
    have I := ih (fun q hq => H q (by simp [hq]))
    simpa [wheelDensity] using mul_nonneg (sub_nonneg.mpr D) I
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem goodResidues_partition (L m a p : ℕ) (ps : List ℕ) (co : m.Coprime p) :
    (goodResidues L m a (p::ps)).card+
      (goodResidues L (m*p) (Nat.chineseRemainder co a 0) ps).card =
      (goodResidues L m a ps).card := by
  classical
  let U := goodResidues L m a ps
  let b := Nat.chineseRemainder co a 0
  have G : goodResidues L m a (p::ps) = U.filter (fun i => ¬p∣i) := by
    ext i
    simp only [U,goodResidues,mem_filter,List.mem_cons,forall_eq_or_imp]
    constructor
    · rintro ⟨M,N,R⟩
      exact ⟨⟨M,R⟩,N⟩
    · rintro ⟨⟨M,R⟩,N⟩
      exact ⟨M,N,R⟩
  have F : goodResidues L (m*p) b ps = U.filter (fun i => p∣i) := by
    ext i
    simp only [U,goodResidues,residues,mem_filter]
    constructor
    · rintro ⟨⟨hL,hB⟩,hps⟩
      obtain ⟨J,K⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr hB
      exact ⟨⟨⟨hL,J.trans b.prop.1⟩,hps⟩,Nat.modEq_zero_iff_dvd.mp (K.trans b.prop.2)⟩
    · rintro ⟨⟨⟨hL,hA⟩,hps⟩,hp⟩
      have J := Nat.chineseRemainder_modEq_unique co hA (Nat.modEq_zero_iff_dvd.mpr hp)
      exact ⟨⟨hL,J⟩,hps⟩
  rw [G,F,add_comm]
  exact card_filter_add_card_filter_not (s:=U) (fun i => p∣i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheel_error {ps : List ℕ} (hpair : ps.Pairwise Nat.Coprime)
    (hp : ∀ p∈ps,1< p) (L m a : ℕ) (hm : 0< m) (hc : ∀ p∈ps, m.Coprime p) :
    |((goodResidues L m a ps).card:ℝ)-(L:ℝ)/m*wheelDensity ps|≤(2:ℝ)^ps.length := by
  induction ps generalizing m a with
  | nil => simpa [goodResidues,wheelDensity] using residues_card_near L m a hm
  | cons p ps ih =>
    have cp : m.Coprime p := hc p (by simp)
    have hp0 : 0< p := lt_trans (by decide : (0:ℕ)< 1) (hp p (by simp))
    have hpt : ∀ q∈ps,1< q := fun q hq => hp q (by simp [hq])
    obtain ⟨hpq,hrest⟩ := List.pairwise_cons.mp hpair
    have cm : ∀ q∈ps, m.Coprime q := fun q hq => hc q (by simp [hq])
    let b := Nat.chineseRemainder cp a 0
    have A := ih hrest hpt m a hm cm
    have B := ih hrest hpt (m*p) b (Nat.mul_pos hm hp0) (fun q hq =>
      (cm q hq).mul_left (hpq q hq))
    have EC := goodResidues_partition L m a p ps cp
    have C : ((goodResidues L m a (p::ps)).card:ℝ)=
        ((goodResidues L m a ps).card:ℝ)-((goodResidues L (m*p) b ps).card:ℝ) := by
      have E : ((goodResidues L m a (p::ps)).card:ℝ)+
        ((goodResidues L (m*p) b ps).card:ℝ)=((goodResidues L m a ps).card:ℝ) := by
        exact_mod_cast EC
      linarith only [E]
    have D : (L:ℝ)/m*wheelDensity (p::ps)=
        (L:ℝ)/m*wheelDensity ps-(L:ℝ)/((m*p:ℕ):ℝ)*wheelDensity ps := by
      simp only [wheelDensity_cons,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
      ring
    rw [C,D,show (p::ps).length=ps.length+1 by rfl,pow_succ]
    have E :
        ((goodResidues L m a ps).card:ℝ)-((goodResidues L (m*p) b ps).card:ℝ)-
          ((L:ℝ)/m*wheelDensity ps-(L:ℝ)/((m*p:ℕ):ℝ)*wheelDensity ps) =
        (((goodResidues L m a ps).card:ℝ)-(L:ℝ)/m*wheelDensity ps)-
          (((goodResidues L (m*p) b ps).card:ℝ)-(L:ℝ)/((m*p:ℕ):ℝ)*wheelDensity ps) := by ring
    rw [E]
    apply abs_le.mpr
    obtain ⟨A₁,A₂⟩ := abs_le.mp A
    obtain ⟨B₁,B₂⟩ := abs_le.mp B
    exact ⟨by linarith only [A₁,B₂],by linarith only [A₂,B₁]⟩
end
end A287299Wheel
end
section
open Finset
open scoped BigOperators
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge A287299Wheel
noncomputable section
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def wheelFor819 (q : ℕ) : List ℕ :=
  if q=5 then [7,11,13,17,19,23,29,31] else [5,11,13,17,19,23,29,31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheelFor819_good {q : ℕ} (H : q=5 ∨ q=7) :
    (wheelFor819 q).Pairwise Nat.Coprime ∧ (∀ p∈wheelFor819 q,1< p) ∧
    ∀ p∈wheelFor819 q, (12*q^2:ℕ).Coprime p := by
  rcases H with rfl|rfl <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem finite_AP_wheel819 {ps : List ℕ} (hp : ∀ p∈ps,1< p)
    (hpair : ps.Pairwise Nat.Coprime) {x m a : ℕ} (hm : 0< m)
    (hc : ∀ p∈ps,m.Coprime p) :
    ((ap x m a).card:ℝ)≤ (x:ℝ)/m*wheelDensity ps+(wheelDensity ps+(2:ℝ)^ps.length+ps.length) := by
  classical
  have K := wheel_density_nonneg hp
  by_cases ha : a< m
  · have H : ap x m a ⊆ goodResidues (x+1) m a ps ∪ ps.toFinset := by
      intro i hi
      have ⟨hl,hip,hmod⟩ := mem_filter.mp hi
      by_cases hw : ∀ p∈ps, ¬p∣i
      · apply mem_union.mpr
        left
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,?_⟩,hw⟩
        show i%m=a%m
        rwa [Nat.mod_eq_of_lt ha]
      · push_neg at hw
        obtain ⟨p,hp',hd⟩ := hw
        have E : p=i := ((Nat.dvd_prime hip).mp hd).resolve_left (ne_of_gt (hp p hp'))
        exact mem_union.mpr (.inr (List.mem_toFinset.mpr (E ▸ hp')))
    have L := (card_le_card H).trans (card_union_le _ _)
    have Lr : ((ap x m a).card:ℝ)≤ ((goodResidues (x+1) m a ps).card:ℝ)+ps.toFinset.card := by
      exact_mod_cast L
    have B : (ps.toFinset.card:ℝ)≤ ps.length := by exact_mod_cast (List.toFinset_card_le ps)
    have F := (abs_le.mp (wheel_error hpair hp (x+1) m a hm hc)).2
    have D : ((x+1:ℕ):ℝ)/(m:ℝ)≤ (x:ℝ)/m+1 := by
      push_cast
      rw [add_div]
      have M : (1:ℝ)≤ m := by exact_mod_cast hm
      linarith [(div_le_one (by positivity : (0:ℝ)< m)).mpr M]
    have E := mul_le_mul_of_nonneg_right D K
    rw [add_mul,one_mul] at E
    linarith only [Lr,F,B,E]
  · have F : ap x m a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have E := (mem_filter.mp hi).2.2
      have M := Nat.mod_lt i hm
      omega
    rw [F,card_empty,Nat.cast_zero]
    exact add_nonneg (mul_nonneg (by positivity) K) (add_nonneg (add_nonneg K (by positivity)) (by positivity))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def wheelRatDensity819 (ps : List ℕ) : ℚ := (ps.map (fun p => (1:ℚ)-1/(p:ℚ))).prod
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheelRatDensity819_cast (ps : List ℕ) :
    (wheelRatDensity819 ps:ℝ)=wheelDensity ps := by
  induction ps with
  | nil => simp [wheelRatDensity819,wheelDensity]
  | cons p ps ih =>
    have H : wheelRatDensity819 (p::ps) =
        ((1:ℚ)-1/(p:ℚ))*wheelRatDensity819 ps := rfl
    rw [H,wheelDensity_cons,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,ih]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def wheelCoeffRat819 (A U m : ℕ) (ps : List ℕ) : ℚ :=
  (4*logUpper U/(m:ℚ))*wheelRatDensity819 ps+
    (4*logUpper A/(A:ℚ))*(wheelRatDensity819 ps+(2:ℚ)^ps.length+ps.length)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheel_AP_window819 {A U x m a : ℕ} (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U)
    (hm : 0< m) {ps : List ℕ} (hpair : ps.Pairwise Nat.Coprime)
    (hp : ∀ p∈ps,1< p) (hc : ∀ p∈ps,m.Coprime p) :
    ((ap x m a).card:ℝ)≤ scale12 x*(wheelCoeffRat819 A U m ps:ℝ) := by
  have hX : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hs : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hmon := (Real.log_le_log hX (show (x:ℝ)≤ U by exact_mod_cast hU)).trans
    (log_enclosure (show 0< U by omega)).2
  have hM := div_le_div_of_nonneg_right (show 4*Real.log x≤ 4*(logUpper U:ℝ) by linarith)
    (show 0≤ (m:ℝ) by positivity)
  have hLM := log_over_monotone hA hx
  have hA0 : 0< A := by omega
  have U₁ : Real.log A/(A:ℝ)≤ (logUpper A:ℝ)/(A:ℝ) :=
    div_le_div_of_nonneg_right (log_enclosure hA0).2 (by positivity)
  have hE := mul_le_mul_of_nonneg_left (hLM.trans U₁) (by norm_num : (0:ℝ)≤ 4)
  have hQ : 4*Real.log x/(x:ℝ)≤ 4*(logUpper A:ℝ)/(A:ℝ) := by
    simpa only [mul_div_assoc] using hE
  have h₀ := wheel_density_nonneg hp
  let W := wheelDensity ps+(2:ℝ)^ps.length+ps.length
  have hW : 0≤ W := add_nonneg (add_nonneg h₀ (by positivity)) (by positivity)
  calc
    _ ≤ (x:ℝ)/m*wheelDensity ps+W := finite_AP_wheel819 hp hpair hm hc
    _ = scale12 x*((4*Real.log x/(m:ℝ))*wheelDensity ps+4*Real.log x/(x:ℝ)*W) := by
      rw [scale12_formula]
      field_simp [hX.ne',hL.ne'] <;> ring
    _ ≤ _ := by
      unfold wheelCoeffRat819
      push_cast
      simp only [wheelRatDensity819_cast]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hM h₀) (mul_le_mul_of_nonneg_right hQ hW)) hs
end
end A287299TaggedTwelve
end
section
open Finset
open scoped BigOperators
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge A287299Wheel
noncomputable section
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def wheelRow819 (w : WindowData) (r : PowerRow) : ℚ :=
  if r.q=5 ∨ r.q=7 then
    (roots r.q:ℚ)*roundUp (wheelCoeffRat819 w.a w.u (12*r.q^2) (wheelFor819 r.q))
  else rowRat w r
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def wheelTotal819 (w : WindowData) : ℚ :=
  (w.rows.map (wheelRow819 w)).sum+farRat w+(38:ℚ)/10000+quotaRat w
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheel_row_nonneg819 {w : WindowData} (h : ValidWindow w) {r : PowerRow}
    (hr : r∈w.rows) : 0≤ (wheelRow819 w r:ℝ) := by
  have H := h.ha
  have A : 0< w.a := by omega
  have U : 0< w.u := A.trans_le h.hu
  have LA : 0≤ (logUpper w.a:ℝ) :=
    (Real.log_nonneg (by exact_mod_cast (show 1≤ w.a by omega))).trans (log_enclosure A).2
  have LU : 0≤ (logUpper w.u:ℝ) :=
    (Real.log_nonneg (by exact_mod_cast (show 1≤ w.u by omega))).trans (log_enclosure U).2
  unfold wheelRow819
  split_ifs with Q
  · have H0 := wheel_density_nonneg (wheelFor819_good Q).2.1
    have H1 : 0≤ (wheelCoeffRat819 w.a w.u (12*r.q^2) (wheelFor819 r.q):ℝ) := by
      unfold wheelCoeffRat819
      push_cast
      rw [wheelRatDensity819_cast]
      positivity
    have H2 : (wheelCoeffRat819 w.a w.u (12*r.q^2) (wheelFor819 r.q):ℝ)≤
        (roundUp (wheelCoeffRat819 w.a w.u (12*r.q^2) (wheelFor819 r.q)):ℝ) :=
      Rat.cast_le.mpr roundUp_le
    push_cast
    exact mul_nonneg (by positivity) (H1.trans H2)
  · have hz := of_decide_eq_true ((List.all_eq_true.mp h.row) r hr)
    have S : 0≤ min (rawRat w.a w.u (12*r.q^2)) (sieveRatFast w.a (12*r.q^2) (4*(r.q*(r.q-1))) r.p4 r.p2) := by
      have LA' : 0≤ logUpper w.a := by exact_mod_cast LA
      have LU' : 0≤ logUpper w.u := by exact_mod_cast LU
      have J : 0< logLower w.a - logUpper (12*r.q^2) := sub_pos.mpr hz.1
      unfold rawRat sieveRatFast
      exact le_min (by positivity) (by positivity)
    have S' := S.trans (roundUp_le (v := min (rawRat w.a w.u (12*r.q^2))
      (sieveRatFast w.a (12*r.q^2) (4*(r.q*(r.q-1))) r.p4 r.p2)))
    have T : 0≤ rowRat w r := by
      unfold rowRat
      exact mul_nonneg (by positivity) S'
    exact_mod_cast T
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheel_mid_bound819 {w : WindowData} (h : ValidWindow w) {n x : ℕ}
    (hx : w.a≤ x) (hU : x≤ w.u) (hm : n%4=1) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ∑ q∈taggedQ n x, ((laneFiber n x q).card:ℝ)≤ scale12 x*((w.rows.map (wheelRow819 w)).sum:ℝ) := by
  classical
  have hA := h.ha
  have hS : 0< scale12 x := by
    have X : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
    have L : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
    rw [scale12_formula]
    exact div_pos X (by positivity)
  have hQA := tagQ_subset_poss (n:=n) hU
  have he := possQ_eq_seq h.edgeL h.edgeU
  have hN : (w.rows.map PowerRow.q).Nodup := h.seq ▸ primeSeq_nodup w.edge
  let F (q : ℕ) := if q∈taggedQ n x then ((laneFiber n x q).card:ℝ)/scale12 x else 0
  have H (r : PowerRow) (hr : r∈w.rows) : F r.q≤ (wheelRow819 w r:ℝ) := by
    unfold F
    split_ifs with J
    · obtain ⟨hP,h5,hD,_⟩ := mem_taggedQ J
      have hm0 : 0< 12*r.q^2 := by have _ := hP.pos; positivity
      have hR : 0≤ (wheelRow819 w r:ℝ) := wheel_row_nonneg819 h hr
      apply (div_le_iff₀ hS).mpr
      rw [mul_comm]
      unfold wheelRow819
      split_ifs with Q
      · obtain ⟨hpq,hpp,hcm⟩ := wheelFor819_good Q
        let W := wheelCoeffRat819 w.a w.u (12*r.q^2) (wheelFor819 r.q)
        have hW : ∀ a, ((ap x (12*r.q^2) a).card:ℝ)≤ scale12 x*(W:ℝ) :=
          fun _ => wheel_AP_window819 hA hx hU hm0 hpq hpp hcm
        have K := lane_fiber_bound hP h5 hD hm hl hu ((by positivity : 0≤ ((ap x (12*r.q^2) 0).card:ℝ)).trans (hW 0)) hW
        have Wup : (W:ℝ)≤ (roundUp W:ℝ) := Rat.cast_le.mpr roundUp_le
        rw [show (roots r.q:ℝ)*(scale12 x*(W:ℝ))=scale12 x*((roots r.q:ℝ)*(W:ℝ)) by ring] at K
        push_cast
        exact K.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Wup (by positivity)) hS.le)
      · have row := of_decide_eq_true ((List.all_eq_true.mp h.row) r hr)
        have hAP (a : ℕ) : ((ap x (12*r.q^2) a).card:ℝ)≤ scale12 x*
            min (rawCoeff w.a w.u (12*r.q^2)) (sieveCoeff w.a (12*r.q^2)) := by
          have hF := raw_AP_window (b:=a) hA hx hU hm0
          have hV := sieve_AP_window (b:=a) hA hx (by omega : 1≤ 12*r.q^2) row.2.1
            (fun z hz => A287299SieveAP.normalization_coprime_log12 hz hP h5)
          by_cases C : rawCoeff w.a w.u (12*r.q^2)≤ sieveCoeff w.a (12*r.q^2)
          · rwa [min_eq_left C]
          · rwa [min_eq_right (le_of_not_ge C)]
        have L := lane_fiber_bound hP h5 hD hm hl hu
          ((by positivity : 0≤ ((ap x (12*r.q^2) 0).card:ℝ)).trans (hAP 0)) hAP
        refine L.trans ?_
        rw [show (roots r.q:ℝ)*(scale12 x*min (rawCoeff w.a w.u (12*r.q^2)) (sieveCoeff w.a (12*r.q^2)))=
          scale12 x*((roots r.q:ℝ)*min (rawCoeff w.a w.u (12*r.q^2)) (sieveCoeff w.a (12*r.q^2))) by ring]
        exact mul_le_mul_of_nonneg_left (row_rat_bound hA h.hu hP h5 row) hS.le
    · exact wheel_row_nonneg819 h hr
  have J := sum_row_lifts F (wheelRow819 w) hN H
  rw [h.seq,←he] at J
  have E : ∑ q∈possQ w.u,F q = (∑ q∈taggedQ n x, ((laneFiber n x q).card:ℝ))/scale12 x := by
    simp only [F,←sum_filter,sum_div]
    have C : (possQ w.u).filter (fun q => q∈taggedQ n x)=taggedQ n x := by
      ext q
      simp only [mem_filter]
      exact ⟨And.right,fun hh => ⟨hQA hh,hh⟩⟩
    rw [C]
  rw [E] at J
  exact ((div_le_iff₀ hS).mp J).trans_eq (mul_comm _ _)
end
end A287299TaggedTwelve
end
section
namespace A287299TaggedTwelve
open A287299AnalyticAP
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem wheelTotal_patch819 (w : WindowData) (h : ValidWindow w)
    (H : (w.rows.take 2).map PowerRow.q=[5,7]) :
    wheelTotal819 w=totalRat w+
      ((w.rows.take 2).map (wheelRow819 w)).sum-((w.rows.take 2).map (rowRat w)).sum := by
  have ND : (w.rows.map PowerRow.q).Nodup := h.seq ▸ primeSeq_nodup w.edge
  cases E : w.rows with
  | nil => simp [E] at H
  | cons r rs =>
    cases rs with
    | nil => simp [E] at H
    | cons s xs =>
      simp only [E,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
        List.cons.injEq,and_true] at H
      obtain ⟨A,B⟩ := H
      simp only [E,List.map_cons,List.nodup_cons,A,B] at ND
      have N (t : PowerRow) (ht : t∈xs) : ¬(t.q=5 ∨ t.q=7) := by
        have J : t.q ∈ xs.map PowerRow.q := List.mem_map.mpr ⟨t,ht,rfl⟩
        rintro (E'|E')
        · exact ND.1 (List.mem_cons.mpr (.inr (E' ▸ J)))
        · exact ND.2.1 (E' ▸ J)
      have V : xs.map (wheelRow819 w)=xs.map (rowRat w) :=
        List.map_congr_left (fun t ht => if_neg (N t ht))
      unfold wheelTotal819 totalRat
      simp only [E,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,V]
      ring
end A287299TaggedTwelve
end
section
open scoped BigOperators
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exact_tagged_wheelWindow813 {w : WindowData} (hv : ValidWindow w) (hr : wheelTotal819 w< (813:ℚ)/1000)
    {n x : ℕ} (hLane : ((813:ℝ)/1000)*scale12 x≤ ((lane n x).card:ℝ))
    (hL : w.a≤ x) (hU : x≤ w.u) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (taggedClean n).card := by
  have hx0 : 10^6≤ x := hv.ha.trans hL
  have X : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have Lx : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hS : 0< scale12 x := by
    rw [scale12_formula]
    exact div_pos X (by positivity)
  have hMid := wheel_mid_bound819 hv hL hU hm hl hu
  let y := (x:ℝ)^((1:ℝ)/3)
  have hy : 0< y := Real.rpow_pos_of_pos X _
  have hxy : (x:ℝ)=y^3 := by
    dsimp [y]
    rw [←Real.rpow_mul_natCast X.le]
    norm_num
  have hFar := lane_far_bound hx0 hy hxy hm hl hu
  have HFar : ∑ q∈farQ n x, ((laneFiber n x q).card:ℝ)≤ scale12 x*(farRat w:ℝ) := by
    refine hFar.trans ?_
    have hsc := farCoeff_scaled (x:=x) hx0
    change scale12 x*farCoeffPow x =
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+(4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) at hsc
    rw [←hsc]
    exact mul_le_mul_of_nonneg_left ((farCoeff_monotone hv.ha hL).trans (farRat_bound hv)) hS.le
  have hN : n≤ (2*x)^3 := by
    have H := Nat.pow_le_pow_left (show x+2≤ 2*x by omega) 3
    nlinarith
  have hD := A287299AnalyticDivScreen.loss_coefficient (by omega : 0< n) hm hx0 hN
  change ((killed n (·∣n)).card:ℝ)≤ ((19:ℝ)/10000)*scale x at hD
  have hDiv : ((killed n (·∣n)).card:ℝ)≤ scale12 x*((38:ℝ)/10000) := by
    unfold scale12
    linarith
  have q₀ := quota_window hv.ha hL hl hu
  have q₁ := mul_le_mul_of_nonneg_left (quotaRat_bound hv) hS.le
  have hB := lane_cover_sums_exact_tag hx0 hm hl hu
  have hBC : ((lane n x).card:ℝ)≤ ((taggedClean n).card:ℝ)+
      (∑ q∈taggedQ n x,((laneFiber n x q).card:ℝ))+
      (∑ q∈farQ n x,((laneFiber n x q).card:ℝ))+
      ((killed n (·∣n)).card:ℝ) := by exact_mod_cast hB
  have D : (wheelTotal819 w:ℝ)< (813:ℝ)/1000 := by
    have R := Rat.cast_lt (K:=ℝ).mpr hr
    norm_num at R ⊢
    exact R
  unfold wheelTotal819 at D
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add] at D
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at D
  have E := mul_lt_mul_of_pos_left D hS
  rw [mul_add,mul_add,mul_add] at E
  change (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (taggedClean n).card
  by_contra! h
  have hF : ((taggedClean n).card:ℝ)≤ ((if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n : ℕ):ℝ) :=
    by exact_mod_cast h
  linarith only [hBC,hMid,HFar,hDiv,q₀,q₁,E,hF,hLane]
end A287299TaggedTwelve
end
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exact_at_window_ratio {n x A U : ℕ} {m : ℝ}
    (hLC : m * scale12 x ≤ ((lane n x).card:ℝ))
    (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U) (hMod : ∀ q∈possQ U,12*q^2< A)
    (hW : windowTotal A U < m) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (taggedClean n).card := by
  have hx0 : 10^6≤ x := hA.trans hx
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hS : 0< scale12 x := by rw [scale12_formula]; positivity
  have hMid := window_mid_bound hA hx hU hMod hm hl hu
  let y := (x:ℝ)^((1:ℝ)/3)
  have hy : 0< y := Real.rpow_pos_of_pos (by exact_mod_cast (show 0< x by omega)) _
  have hxy : (x:ℝ)=y^3 := by
    unfold y
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hFar := lane_far_bound hx0 hy hxy hm hl hu
  have HFar : ∑ q∈farQ n x, ((laneFiber n x q).card:ℝ)≤ scale12 x*farCoeffPow A := by
    refine hFar.trans ?_
    have hsc := farCoeff_scaled (x:=x) hx0
    change scale12 x*farCoeffPow x =
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+(4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) at hsc
    rw [←hsc]
    exact mul_le_mul_of_nonneg_left (farCoeff_monotone hA hx) hS.le
  have hN : n≤ (2*x)^3 := by
    have H := Nat.pow_le_pow_left (show x+2≤ 2*x by omega) 3
    nlinarith
  have hD := A287299AnalyticDivScreen.loss_coefficient (by omega : 0< n) hm hx0 hN
  change ((killed n (·∣n)).card:ℝ)≤ ((19:ℝ)/10000)*scale x at hD
  have hDiv : ((killed n (·∣n)).card:ℝ)≤ scale12 x*((38:ℝ)/10000) := by
    unfold scale12
    linarith
  have hQ := quota_window hA hx hl hu
  have hB := lane_cover_sums_exact_tag hx0 hm hl hu
  have hBC : ((lane n x).card:ℝ)≤ ((taggedClean n).card:ℝ)+
      (∑ q∈taggedQ n x,((laneFiber n x q).card:ℝ))+
      (∑ q∈farQ n x,((laneFiber n x q).card:ℝ))+
      ((killed n (·∣n)).card:ℝ) := by exact_mod_cast hB
  by_contra! h
  have hf : ((taggedClean n).card:ℝ)≤ ((if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n : ℕ):ℝ) :=
    by exact_mod_cast h
  have H := mul_lt_mul_of_pos_left hW hS
  unfold windowTotal at H
  rw [mul_add,mul_add,mul_add] at H
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem windowTotal_le_totalRat {w : WindowData} (h : ValidWindow w) :
    windowTotal w.a w.u ≤ (totalRat w:ℝ) := by
  unfold windowTotal totalRat
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add]
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  exact add_le_add (add_le_add (add_le_add (midRat_bound h) (farRat_bound h)) le_rfl) (quotaRat_bound h)

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample07_wheel_pass_813 :
    wheelTotal819 sample07 < (813:ℚ)/1000 := by
  rw [wheelTotal_patch819 sample07 sample07_ok (by decide +kernel)]
  decide +kernel

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample08_wheel_pass_813 :
    wheelTotal819 sample08 < (813:ℚ)/1000 := by
  rw [wheelTotal_patch819 sample08 sample08_ok (by decide +kernel)]
  decide +kernel

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09_old_mid_813 :
    ((sample09.rows.map (rowRat sample09)).sum:ℚ)=(795278332:ℚ)/1000000000 := by
  change ((sample09c0 ++ sample09c1 ++ sample09c2 ++ sample09c3 ++ sample09c4).map (rowRat sample09)).sum=(795278332:ℚ)/1000000000
  simp only [List.map_append,List.sum_append,sample09t0,sample09t1,sample09t2,sample09t3,sample09t4]
  have hs : ((781862616:ℚ)/1000000000+(9350366:ℚ)/1000000000+(2543353:ℚ)/1000000000+(1173543:ℚ)/1000000000+(348454:ℚ)/1000000000)=(795278332:ℚ)/1000000000 := by norm_num
  exact hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample09_wheel_pass_813 :
    wheelTotal819 sample09 < (813:ℚ)/1000 := by
  rw [wheelTotal_patch819 sample09 sample09_ok (by decide +kernel)]
  unfold totalRat
  rw [sample09_old_mid_813]
  decide +kernel

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10_old_mid_813 :
    ((sample10.rows.map (rowRat sample10)).sum:ℚ)=(775787917:ℚ)/1000000000 := by
  change ((sample10c0 ++ sample10c1 ++ sample10c2 ++ sample10c3 ++ sample10c4 ++ sample10c5).map (rowRat sample10)).sum=(775787917:ℚ)/1000000000
  simp only [List.map_append,List.sum_append,sample10t0,sample10t1,sample10t2,sample10t3,sample10t4,sample10t5]
  have hs : ((761477336:ℚ)/1000000000+(9663034:ℚ)/1000000000+(2622074:ℚ)/1000000000+(1204617:ℚ)/1000000000+(631268:ℚ)/1000000000+(189588:ℚ)/1000000000)=(775787917:ℚ)/1000000000 := by norm_num
  exact hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample10_wheel_pass_813 :
    wheelTotal819 sample10 < (813:ℚ)/1000 := by
  rw [wheelTotal_patch819 sample10 sample10_ok (by decide +kernel)]
  unfold totalRat
  rw [sample10_old_mid_813]
  decide +kernel

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11_old_mid_813 :
    ((sample11.rows.map (rowRat sample11)).sum:ℚ)=(757238941:ℚ)/1000000000 := by
  change ((sample11c0 ++ sample11c1 ++ sample11c2 ++ sample11c3 ++ sample11c4 ++ sample11c5 ++ sample11c6).map (rowRat sample11)).sum=(757238941:ℚ)/1000000000
  simp only [List.map_append,List.sum_append,sample11t0,sample11t1,sample11t2,sample11t3,sample11t4,sample11t5,sample11t6]
  have hs : ((742064026:ℚ)/1000000000+(9979616:ℚ)/1000000000+(2704682:ℚ)/1000000000+(1239860:ℚ)/1000000000+(647740:ℚ)/1000000000+(426269:ℚ)/1000000000+(176748:ℚ)/1000000000)=(757238941:ℚ)/1000000000 := by norm_num
  exact hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample11_wheel_pass_813 :
    wheelTotal819 sample11 < (813:ℚ)/1000 := by
  rw [wheelTotal_patch819 sample11 sample11_ok (by decide +kernel)]
  unfold totalRat
  rw [sample11_old_mid_813]
  decide +kernel

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12_total_rat_813 : totalRat sample12 < (813:ℚ)/1000 := by
  have H : (739858585:ℚ)/1000000000+farRat sample12+(38:ℚ)/10000+quotaRat sample12< (813:ℚ)/1000 := by decide +kernel
  unfold totalRat
  change ((sample12c0 ++ sample12c1 ++ sample12c2 ++ sample12c3 ++ sample12c4 ++ sample12c5 ++ sample12c6 ++ sample12c7 ++ sample12c8).map (rowRat sample12)).sum
    +farRat sample12+(38:ℚ)/10000+quotaRat sample12< (813:ℚ)/1000
  simp only [List.map_append,List.sum_append,sample12t0,sample12t1,sample12t2,sample12t3,sample12t4,sample12t5,sample12t6,sample12t7,sample12t8]
  have hs : ((723963867:ℚ)/1000000000+(10238861:ℚ)/1000000000+(2789342:ℚ)/1000000000+(1277253:ℚ)/1000000000+(666244:ℚ)/1000000000+(437501:ℚ)/1000000000+(275758:ℚ)/1000000000+(198737:ℚ)/1000000000+(11022:ℚ)/1000000000)=(739858585:ℚ)/1000000000 := by norm_num
  rw [hs]
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample12_plain_pass_813 :
    windowTotal sample12.a sample12.u < (813:ℝ)/1000 := by
  apply lt_of_le_of_lt (windowTotal_le_totalRat sample12_ok)
  have J := Rat.cast_lt (K:=ℝ).mpr sample12_total_rat_813
  norm_num at J ⊢
  exact J

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13_total_rat_813 : totalRat sample13 < (813:ℚ)/1000 := by
  have H : (723681508:ℚ)/1000000000+farRat sample13+(38:ℚ)/10000+quotaRat sample13< (813:ℚ)/1000 := by decide +kernel
  unfold totalRat
  change ((sample13c0 ++ sample13c1 ++ sample13c2 ++ sample13c3 ++ sample13c4 ++ sample13c5 ++ sample13c6 ++ sample13c7 ++ sample13c8 ++ sample13c9).map (rowRat sample13)).sum
    +farRat sample13+(38:ℚ)/10000+quotaRat sample13< (813:ℚ)/1000
  simp only [List.map_append,List.sum_append,sample13t0,sample13t1,sample13t2,sample13t3,sample13t4,sample13t5,sample13t6,sample13t7,sample13t8,sample13t9]
  have hs : ((707511250:ℚ)/1000000000+(10091165:ℚ)/1000000000+(2875050:ℚ)/1000000000+(1315772:ℚ)/1000000000+(685803:ℚ)/1000000000+(449855:ℚ)/1000000000+(283151:ℚ)/1000000000+(203734:ℚ)/1000000000+(173498:ℚ)/1000000000+(92230:ℚ)/1000000000)=(723681508:ℚ)/1000000000 := by norm_num
  rw [hs]
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample13_plain_pass_813 :
    windowTotal sample13.a sample13.u < (813:ℝ)/1000 := by
  apply lt_of_le_of_lt (windowTotal_le_totalRat sample13_ok)
  have J := Rat.cast_lt (K:=ℝ).mpr sample13_total_rat_813
  norm_num at J ⊢
  exact J

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14_total_rat_813 : totalRat sample14 < (813:ℚ)/1000 := by
  have H : (708689958:ℚ)/1000000000+farRat sample14+(38:ℚ)/10000+quotaRat sample14< (813:ℚ)/1000 := by decide +kernel
  unfold totalRat
  change ((sample14c0 ++ sample14c1 ++ sample14c2 ++ sample14c3 ++ sample14c4 ++ sample14c5 ++ sample14c6 ++ sample14c7 ++ sample14c8 ++ sample14c9 ++ sample14c10 ++ sample14c11).map (rowRat sample14)).sum
    +farRat sample14+(38:ℚ)/10000+quotaRat sample14< (813:ℚ)/1000
  simp only [List.map_append,List.sum_append,sample14t0,sample14t1,sample14t2,sample14t3,sample14t4,sample14t5,sample14t6,sample14t7,sample14t8,sample14t9,sample14t10,sample14t11]
  have hs : ((692592073:ℚ)/1000000000+(9655291:ℚ)/1000000000+(2960212:ℚ)/1000000000+(1354864:ℚ)/1000000000+(705902:ℚ)/1000000000+(462793:ℚ)/1000000000+(291081:ℚ)/1000000000+(209258:ℚ)/1000000000+(178038:ℚ)/1000000000+(115633:ℚ)/1000000000+(101579:ℚ)/1000000000+(63234:ℚ)/1000000000)=(708689958:ℚ)/1000000000 := by norm_num
  rw [hs]
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample14_plain_pass_813 :
    windowTotal sample14.a sample14.u < (813:ℝ)/1000 := by
  apply lt_of_le_of_lt (windowTotal_le_totalRat sample14_ok)
  have J := Rat.cast_lt (K:=ℝ).mpr sample14_total_rat_813
  norm_num at J ⊢
  exact J

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15_total_rat_813 : totalRat sample15 < (813:ℚ)/1000 := by
  have H : (694871974:ℚ)/1000000000+farRat sample15+(38:ℚ)/10000+quotaRat sample15< (813:ℚ)/1000 := by decide +kernel
  unfold totalRat
  change ((sample15c0 ++ sample15c1 ++ sample15c2 ++ sample15c3 ++ sample15c4 ++ sample15c5 ++ sample15c6 ++ sample15c7 ++ sample15c8 ++ sample15c9 ++ sample15c10 ++ sample15c11 ++ sample15c12 ++ sample15c13 ++ sample15c14).map (rowRat sample15)).sum
    +farRat sample15+(38:ℚ)/10000+quotaRat sample15< (813:ℚ)/1000
  simp only [List.map_append,List.sum_append,sample15t0,sample15t1,sample15t2,sample15t3,sample15t4,sample15t5,sample15t6,sample15t7,sample15t8,sample15t9,sample15t10,sample15t11,sample15t12,sample15t13,sample15t14]
  have hs : ((679029010:ℚ)/1000000000+(9184933:ℚ)/1000000000+(2912724:ℚ)/1000000000+(1394259:ℚ)/1000000000+(726287:ℚ)/1000000000+(476019:ℚ)/1000000000+(299310:ℚ)/1000000000+(215080:ℚ)/1000000000+(182900:ℚ)/1000000000+(118713:ℚ)/1000000000+(104205:ℚ)/1000000000+(74089:ℚ)/1000000000+(70568:ℚ)/1000000000+(54673:ℚ)/1000000000+(29204:ℚ)/1000000000)=(694871974:ℚ)/1000000000 := by norm_num
  rw [hs]
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample15_plain_pass_813 :
    windowTotal sample15.a sample15.u < (813:ℝ)/1000 := by
  apply lt_of_le_of_lt (windowTotal_le_totalRat sample15_ok)
  have J := Rat.cast_lt (K:=ℝ).mpr sample15_total_rat_813
  norm_num at J ⊢
  exact J

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16_total_rat_813 : totalRat sample16 < (813:ℚ)/1000 := by
  have H : (682142864:ℚ)/1000000000+farRat sample16+(38:ℚ)/10000+quotaRat sample16< (813:ℚ)/1000 := by decide +kernel
  unfold totalRat
  change ((sample16c0 ++ sample16c1 ++ sample16c2 ++ sample16c3 ++ sample16c4 ++ sample16c5 ++ sample16c6 ++ sample16c7 ++ sample16c8 ++ sample16c9 ++ sample16c10 ++ sample16c11 ++ sample16c12 ++ sample16c13 ++ sample16c14 ++ sample16c15 ++ sample16c16 ++ sample16c17).map (rowRat sample16)).sum
    +farRat sample16+(38:ℚ)/10000+quotaRat sample16< (813:ℚ)/1000
  simp only [List.map_append,List.sum_append,sample16t0,sample16t1,sample16t2,sample16t3,sample16t4,sample16t5,sample16t6,sample16t7,sample16t8,sample16t9,sample16t10,sample16t11,sample16t12,sample16t13,sample16t14,sample16t15,sample16t16,sample16t17]
  have hs : ((666670771:ℚ)/1000000000+(8770708:ℚ)/1000000000+(2758319:ℚ)/1000000000+(1397318:ℚ)/1000000000+(746814:ℚ)/1000000000+(489410:ℚ)/1000000000+(307667:ℚ)/1000000000+(221046:ℚ)/1000000000+(187924:ℚ)/1000000000+(121935:ℚ)/1000000000+(107007:ℚ)/1000000000+(76035:ℚ)/1000000000+(72403:ℚ)/1000000000+(56064:ℚ)/1000000000+(49051:ℚ)/1000000000+(44984:ℚ)/1000000000+(36982:ℚ)/1000000000+(28426:ℚ)/1000000000)=(682142864:ℚ)/1000000000 := by norm_num
  rw [hs]
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample16_plain_pass_813 :
    windowTotal sample16.a sample16.u < (813:ℝ)/1000 := by
  apply lt_of_le_of_lt (windowTotal_le_totalRat sample16_ok)
  have J := Rat.cast_lt (K:=ℝ).mpr sample16_total_rat_813
  norm_num at J ⊢
  exact J

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17_total_rat_813 : totalRat sample17 < (813:ℚ)/1000 := by
  have H : (670337900:ℚ)/1000000000+farRat sample17+(38:ℚ)/10000+quotaRat sample17< (813:ℚ)/1000 := by decide +kernel
  unfold totalRat
  change ((sample17c0 ++ sample17c1 ++ sample17c2 ++ sample17c3 ++ sample17c4 ++ sample17c5 ++ sample17c6 ++ sample17c7 ++ sample17c8 ++ sample17c9 ++ sample17c10 ++ sample17c11 ++ sample17c12 ++ sample17c13 ++ sample17c14 ++ sample17c15 ++ sample17c16 ++ sample17c17 ++ sample17c18 ++ sample17c19).map (rowRat sample17)).sum
    +farRat sample17+(38:ℚ)/10000+quotaRat sample17< (813:ℚ)/1000
  simp only [List.map_append,List.sum_append,sample17t0,sample17t1,sample17t2,sample17t3,sample17t4,sample17t5,sample17t6,sample17t7,sample17t8,sample17t9,sample17t10,sample17t11,sample17t12,sample17t13,sample17t14,sample17t15,sample17t16,sample17t17,sample17t18,sample17t19]
  have hs : ((655386923:ℚ)/1000000000+(8403606:ℚ)/1000000000+(2620144:ℚ)/1000000000+(1322152:ℚ)/1000000000+(739698:ℚ)/1000000000+(495385:ℚ)/1000000000+(311389:ℚ)/1000000000+(223694:ℚ)/1000000000+(190160:ℚ)/1000000000+(123368:ℚ)/1000000000+(108239:ℚ)/1000000000+(76896:ℚ)/1000000000+(73212:ℚ)/1000000000+(56672:ℚ)/1000000000+(49581:ℚ)/1000000000+(45445:ℚ)/1000000000+(37362:ℚ)/1000000000+(32521:ℚ)/1000000000+(26012:ℚ)/1000000000+(15441:ℚ)/1000000000)=(670337900:ℚ)/1000000000 := by norm_num
  rw [hs]
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample17_plain_pass_813 :
    windowTotal sample17.a sample17.u < (813:ℝ)/1000 := by
  apply lt_of_le_of_lt (windowTotal_le_totalRat sample17_ok)
  have J := Rat.cast_lt (K:=ℝ).mpr sample17_total_rat_813
  norm_num at J ⊢
  exact J

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def EffectiveMod12Lower813 : Prop :=
  ∀ x a : ℕ, 71680000≤ x → (a=7 ∨ a=11) →
    ((813:ℝ)/1000)*scale12 x≤ ((ap x 12 a).card:ℝ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exact_tagged_813 (lower : EffectiveMod12Lower813)
    {n : ℕ} (hn : (71680001:ℕ)^3+2< n) (hm : n%4=1) :
    1+(bases n).card/Nat.log 2 n < (taggedClean n).card := by
  obtain ⟨x,_,hl,hu⟩ := cube_bracket (n:=n) (by omega)
  have hL : 71680000≤ x := by
    by_contra! h
    have H := Nat.pow_le_pow_left (show x+1≤ 71680001 by omega) 3
    omega
  have H := lower x (tag n) hL (tag_choices n)
  have hLane : ((813:ℝ)/1000)*scale12 x≤ ((lane n x).card:ℝ) := H
  suffices hh : (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (taggedClean n).card by
    rwa [if_neg (by omega)] at hh
  by_cases h7 : x≤ 143360000
  · exact exact_tagged_wheelWindow813 sample07_ok sample07_wheel_pass_813 hLane
      (by change 71680000≤ x; omega) (by exact h7) hm hl hu
  by_cases h8 : x≤ 286720000
  · exact exact_tagged_wheelWindow813 sample08_ok sample08_wheel_pass_813 hLane
      (by change 143360000≤ x; omega) (by exact h8) hm hl hu
  by_cases h9 : x≤ 573440000
  · exact exact_tagged_wheelWindow813 sample09_ok sample09_wheel_pass_813 hLane
      (by change 286720000≤ x; omega) (by exact h9) hm hl hu
  by_cases h10 : x≤ 1146880000
  · exact exact_tagged_wheelWindow813 sample10_ok sample10_wheel_pass_813 hLane
      (by change 573440000≤ x; omega) (by exact h10) hm hl hu
  by_cases h11 : x≤ 2293760000
  · exact exact_tagged_wheelWindow813 sample11_ok sample11_wheel_pass_813 hLane
      (by change 1146880000≤ x; omega) (by exact h11) hm hl hu
  by_cases h12 : x≤ 4587520000
  · refine exact_at_window_ratio (A:=sample12.a) (U:=sample12.u) hLane sample12_ok.ha ?_ ?_
      (mod_valid sample12_ok) sample12_plain_pass_813 hm hl hu
    · change 2293760000≤ x; omega
    · exact h12
  by_cases h13 : x≤ 9175040000
  · refine exact_at_window_ratio (A:=sample13.a) (U:=sample13.u) hLane sample13_ok.ha ?_ ?_
      (mod_valid sample13_ok) sample13_plain_pass_813 hm hl hu
    · change 4587520000≤ x; omega
    · exact h13
  by_cases h14 : x≤ 18350080000
  · refine exact_at_window_ratio (A:=sample14.a) (U:=sample14.u) hLane sample14_ok.ha ?_ ?_
      (mod_valid sample14_ok) sample14_plain_pass_813 hm hl hu
    · change 9175040000≤ x; omega
    · exact h14
  by_cases h15 : x≤ 36700160000
  · refine exact_at_window_ratio (A:=sample15.a) (U:=sample15.u) hLane sample15_ok.ha ?_ ?_
      (mod_valid sample15_ok) sample15_plain_pass_813 hm hl hu
    · change 18350080000≤ x; omega
    · exact h15
  by_cases h16 : x≤ 73400320000
  · refine exact_at_window_ratio (A:=sample16.a) (U:=sample16.u) hLane sample16_ok.ha ?_ ?_
      (mod_valid sample16_ok) sample16_plain_pass_813 hm hl hu
    · change 36700160000≤ x; omega
    · exact h16
  by_cases h17 : x≤ 100000000000
  · refine exact_at_window_ratio (A:=sample17.a) (U:=sample17.u) hLane sample17_ok.ha ?_ ?_
      (mod_valid sample17_ok) sample17_plain_pass_813 hm hl hu
    · change 73400320000≤ x; omega
    · exact h17

  rw [if_neg (by omega)]
  exact exact_tagged_far_813 hLane hm (by omega) hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem h3_from_813 (h : EffectiveMod12Lower813) : OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H3 := by
  intro n hn hN h9
  have H := exact_tagged_813 h hN hn
  rwa [exact_filter_form (n:=n) (a:=7) (by simp [tag,h9])] at H

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem h4_from_813 (h : EffectiveMod12Lower813) : OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H4 := by
  intro n hn hN h9
  have H := exact_tagged_813 h hN hn
  rwa [exact_filter_form (n:=n) (a:=11) (by simp [tag,h9])] at H

end A287299TaggedTwelve
end

section
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def psiAP12 (x a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x+1)).filter (fun p => p%12=a), ArithmeticFunction.vonMangoldt p

set_option maxHeartbeats 0 in
theorem psiAP12_sub_thetaAP_le_total (x a : ℕ) :
    psiAP12 x a-thetaAP x a ≤ Chebyshev.psi x-Chebyshev.theta x := by
  classical
  have E : psiAP12 x a-thetaAP x a =
      ∑ p ∈ Finset.range (x+1), (if p%12=a ∧ ¬p.Prime then ArithmeticFunction.vonMangoldt p else 0) := by
    rw [psiAP12,thetaAP,ap,Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.Prime
    · simp [h,ArithmeticFunction.vonMangoldt_apply_prime h]
    · by_cases hr : p%12=a <;> simp [h,hr]
  rw [E,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  have F : Finset.Ioc 0 x = (Finset.range (x+1)).filter (fun p => p≠0) := by
    ext p
    simp only [Finset.mem_Ioc,Finset.mem_filter,Finset.mem_range]
    omega
  rw [F,Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  by_cases h : p=0
  · subst p
    simp
  · by_cases hP : p.Prime
    · simp [h,hP]
    · by_cases hr : p%12=a <;> simp [h,hP,hr,ArithmeticFunction.vonMangoldt_nonneg]

end A287299TaggedTwelve
end

section
namespace A287299ChebyReflection
open A287299TaggedTwelve
open scoped BigOperators

set_option maxHeartbeats 0 in
def unitRange (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun p => p%12∈units12)

set_option maxHeartbeats 0 in
theorem fold_scaled_nat {d s m X : ℕ} (hd : 0< d) (hs : 0< s ∧ s< 12) :
    foldCount d s (X/m:ℕ)=foldCount 1 s (X/d/m:ℕ) := by
  rw [←component_count hd hs,←component_count (by decide : 0< 1) hs]
  have E : X/m/d=X/d/m := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm m d]
  unfold component
  simp [E]

set_option maxHeartbeats 0 in
theorem laneLog_mangoldt_scaled {X d b : ℕ} (hd : 0< d) (hb : b∈units12) :
    laneLog (X/d) b =
      ∑ p∈unitRange X, ArithmeticFunction.vonMangoldt p *
        (foldCount d ((b*(p%12))%12) (X/p:ℕ):ℝ) := by
  let f (p : ℕ) := ArithmeticFunction.vonMangoldt p *
        (foldCount d ((b*(p%12))%12) (X/p:ℕ):ℝ)
  rw [laneLog_mangoldt hb]
  have hsub : unitRange (X/d)⊆unitRange X := by
    intro p hp
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_succ (Nat.div_le_self _ _))),hr⟩
  have E : (∑ p∈unitRange (X/d), f p)=(∑ p∈unitRange X,f p) := by
    apply Finset.sum_subset hsub
    intro p hp hp'
    obtain ⟨_,hr⟩ := Finset.mem_filter.mp hp
    have H : X/d< p := by
      by_contra! h
      exact hp' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩)
    have H0 : (X/d)/p=0 := Nat.div_eq_of_lt H
    unfold f
    rw [fold_scaled_nat hd (unit_pos_lt12 (residue_product_units hb hr)),H0]
    have hR := unit_pos_lt12 (residue_product_units hb hr)
    have HH : foldCount 1 ((b*(p%12))%12) 0=0 := by unfold foldCount; omega
    simp only [Int.ofNat_zero,HH,Int.cast_zero,mul_zero]
  rw [←E]
  apply Finset.sum_congr rfl
  intro p hp
  have hr := (Finset.mem_filter.mp hp).2
  unfold f
  rw [fold_scaled_nat hd (unit_pos_lt12 (residue_product_units hb hr))]

set_option maxHeartbeats 0 in
theorem weighted_log_identity {X a : ℕ} (ha : a∈units12) :
    weightedLog X a = ∑ p∈unitRange X, ArithmeticFunction.vonMangoldt p *
      (kernelInt ((a*(p%12))%12) (X/p:ℕ):ℝ) := by
  unfold weightedLog
  have E : (∑ d∈rowSet, ∑ b∈units12, (d.atUnit b:ℝ)*laneLog (X/d.d) ((b*a)%12)) =
      ∑ d∈rowSet, ∑ b∈units12, (d.atUnit b:ℝ)*
        (∑ p∈unitRange X, ArithmeticFunction.vonMangoldt p *
          (foldCount d.d ((((b*a)%12)*(p%12))%12) (X/p:ℕ):ℝ)) := by
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro b hb
    rw [laneLog_mangoldt_scaled (row_mem hd).1 (residue_product_units hb ha)]
  rw [E]
  simp_rw [Finset.mul_sum, Finset.sum_comm (s:=units12) (t:=unitRange X),
    Finset.sum_comm (s:=rowSet) (t:=unitRange X)]
  apply Finset.sum_congr rfl
  intro p hp
  unfold kernelInt
  push_cast
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro b hb
  have T : (((b*a)%12)*(p%12))%12=(b*((a*(p%12))%12))%12 := by
    rw [Nat.mul_comm b a]
    exact residue_product_assoc a b _
  rw [T]
  ring

set_option maxHeartbeats 0 in
theorem unitMangoldt_le_psi (N : ℕ) : (∑ p∈unitRange N, ArithmeticFunction.vonMangoldt p)≤ Chebyshev.psi N := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hLim,hTag⟩ := Finset.mem_filter.mp hp
    have p0 := (unit_pos_lt12 hTag).1
    have hP := Finset.mem_range.mp hLim
    exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro p _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

set_option maxHeartbeats 0 in
theorem unitMangoldt_small_le_psi (X T : ℕ) :
    (∑ p∈(unitRange X).filter (fun p => T< X/p), ArithmeticFunction.vonMangoldt p) ≤
      Chebyshev.psi (X/(T+1):ℕ) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans (unitMangoldt_le_psi _)
  intro p hp
  obtain ⟨hp,hT⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hU⟩ := Finset.mem_filter.mp hp
  have hp0 : 0< p := by have H := unit_pos_lt12 hU; omega
  have H := (Nat.le_div_iff_mul_le hp0).mp (show T+1≤ X/p by omega)
  have H1 := (Nat.le_div_iff_mul_le (show 0< T+1 by omega)).mpr
    (show p*(T+1)≤ X from by rw [mul_comm]; exact H)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hU⟩

set_option maxHeartbeats 0 in
theorem weighted_log_upper_of_kernel {X a : ℕ} (ha : a∈units12)
    (H : ∀ r∈units12, ∀ k : ℕ, kernelInt r k ≤
      (if r=1 then den else 0)+6048+(if 260< k then 181150200000 else 0)) :
    weightedLog X a≤ (den:ℝ)*psiAP12 X a+6048*Chebyshev.psi X+
      181150200000*Chebyshev.psi (X/261:ℕ) := by
  rw [weighted_log_identity ha]
  have E : (∑ p∈unitRange X, (if p%12=a then den else 0:ℝ)*ArithmeticFunction.vonMangoldt p)
      =(den:ℝ)*psiAP12 X a := by
    unfold psiAP12
    rw [Finset.mul_sum]
    simp_rw [ite_mul,zero_mul,←Finset.sum_filter]
    congr 1
    ext p
    have T : p%12=a → p%12∈units12 := by intro hh; rwa [hh]
    simp only [unitRange,Finset.mem_filter]
    tauto
  have K : (∑ p∈unitRange X, (if 260< X/p then (181150200000:ℝ) else 0)*
      ArithmeticFunction.vonMangoldt p) ≤ 181150200000*Chebyshev.psi (X/261:ℕ) := by
    simp_rw [ite_mul,zero_mul,←Finset.sum_filter,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (unitMangoldt_small_le_psi X 260) (by norm_num)
  have L := mul_le_mul_of_nonneg_left (unitMangoldt_le_psi X)
    (show 0≤ (6048:ℝ) by norm_num)
  have Core : (∑ p∈unitRange X, ArithmeticFunction.vonMangoldt p *
        (kernelInt ((a*(p%12))%12) (X/p:ℕ):ℝ)) ≤
      ∑ p∈unitRange X, ArithmeticFunction.vonMangoldt p *
        ((if p%12=a then (den:ℝ) else 0)+6048+(if 260< X/p then 181150200000 else 0)) :=
    Finset.sum_le_sum (fun p hp => by
    have pr := (Finset.mem_filter.mp hp).2
    have J := H ((a*(p%12))%12) (residue_product_units ha pr) (X/p)
    rw [if_congr (residue_product_one ha pr) rfl rfl] at J
    have J' : (kernelInt ((a*(p%12))%12) (X/p:ℕ):ℝ) ≤
        (if p%12=a then (den:ℝ) else 0)+6048+(if 260< X/p then 181150200000 else 0) := by
      simpa only [Int.cast_add,Int.cast_ite,Int.cast_zero,Int.cast_ofNat] using
        (Int.cast_le (R:=ℝ)).mpr J
    exact mul_le_mul_of_nonneg_left J' ArithmeticFunction.vonMangoldt_nonneg)
  simp_rw [mul_add, Finset.sum_add_distrib] at Core
  simp_rw [mul_comm (ArithmeticFunction.vonMangoldt _) (ite _ _ _),mul_comm (ArithmeticFunction.vonMangoldt _) (6048:ℝ)] at Core
  rw [E,←Finset.mul_sum] at Core
  linarith

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_00 : checkTiles 1 50400006048 0 [12,24,36,48,60,69,72,79,84,96,104,111,120,132,144,168,192,204,216,240,260] 261=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_00 (k : ℕ) (hl : 0≤ k) (hu : k< 261) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_00 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (50400006048:ℤ) := by
    have Hk : k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_01 : checkTiles 1 231550200000 261 [300,360,384,408,432,444,468,492,528,564,600,636,684,720,744,783,804,840,900,972,1020,1080,1128,1152,1176,1224,1260,1284,1296,1320,1368,1416,1464,1524,1596,1644,1704,1740,1764,1788,1800,1819,1860,1908,1956,1980,2028,2064,2100,2120,2124,2136,2148,2172,2208,2244,2280,2328,2400,2460,2508,2568,2609,2652,2700,2736,2796,2856,2916,2976,3024,3084,3120,3156,3204,3240,3264,3288,3312,3324,3372,3408,3444,3468,3492,3528,3564,3600,3636,3672,3696,3732,3756,3792,3816,3852,3900,3936,3984,4032,4080,4140,4176,4224,4260,4284,4332,4392,4440,4500,4560,4619,4656,4680,4716,4752,4776,4824,4850,4908,4968,5016,5064,5112,5160,5208,5268,5316,5352,5400,5424,5472,5496,5532,5592] 5593=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_01 (k : ℕ) (hl : 261≤ k) (hu : k< 5593) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_01 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_02 : checkTiles 1 231550200000 5593 [5628,5664,5700,5736,5748,5760,5784,5820,5844,5880,5916,5940,5964,5999,6036,6084,6120,6156,6180,6216,6264,6324,6348,6389,6432,6468,6504,6540,6588,6635,6708,6780,6831,6900,6960,7032,7080,7139,7176,7200,7248,7284,7332,7356,7416,7464,7500,7524,7560,7584,7608,7644,7668,7692,7728,7764,7788,7824,7872,7908,7944,7992,8016,8052,8100,8147,8208,8256,8292,8328,8364,8448,8496,8532,8568,8628,8664,8700,8736,8784,8832,8856,8892,8940,8988,9036,9096,9132,9180,9204,9240,9288,9312,9336,9360,9384,9444,9480,9539,9588,9636,9679,9708,9744,9780,9792,9804,9828,9852,9876,9924,9960,10020,10068,10149,10212,10260,10319,10380,10440,10464,10500,10536,10572,10620,10656,10704,10740,10764,10788,10800,10824,10860,10884,10920] 10921=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_02 (k : ℕ) (hl : 5593≤ k) (hu : k< 10921) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_02 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_03 : checkTiles 1 231550200000 10921 [10968,11028,11076,11124,11148,11172,11184,11208,11220,11244,11292,11304,11340,11364,11388,11460,11520,11580,11664,11724,11772,11808,11844,11892,11928,11976,12012,12048,12074,12108,12144,12180,12204,12228,12264,12312,12348,12372,12408,12468,12516,12564,12612,12648,12684,12732,12792,12828,12876,12924,12984,13056,13104,13176,13248,13284,13308,13332,13356,13392,13416,13464,13500,13536,13584,13644,13680,13716,13752,13776,13800,13824,13848,13872,13884,13896,13920,13967,14004,14052,14064,14100,14148,14184,14244,14280,14340,14388,14448,14520,14580,14628,14676,14724,14748,14772,14808,14832,14868,14916,14976,15012,15048,15084,15132,15180,15216,15252,15312,15372,15432,15480,15516,15564,15600,15648,15696,15756,15816,15852,15888,15924,15972,16015,16056,16092,16128,16164,16188,16212,16224,16236,16239,16248,16260] 16261=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_03 (k : ℕ) (hl : 10921≤ k) (hu : k< 16261) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_03 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_04 : checkTiles 1 231550200000 16261 [16272,16284,16308,16332,16344,16368,16392,16399,16404,16416,16440,16488,16524,16560,16608,16680,16752,16800,16869,16932,16992,17052,17114,17160,17189,17232,17256,17268,17292,17328,17352,17376,17412,17448,17508,17532,17580,17628,17676,17712,17736,17760,17796,17844,17868,17904,17940,17976,18024,18060,18084,18108,18144,18204,18264,18300,18360,18420,18456,18516,18564,18600,18636,18684,18720,18768,18816,18852,18864,18900,18936,18960,19019,19056,19092,19128,19188,19236,19272,19284,19320,19356,19380,19404,19440,19464,19524,19572,19644,19716,19764,19788,19824,19860,19884,19920,19956,20004,20040,20100,20148,20208,20256,20299,20352,20388,20429,20472,20520,20544,20568,20592,20604,20628,20664,20724,20760,20796,20832,20856,20880,20916,20964,21012,21072,21120,21168,21216,21264,21300,21336,21384,21420,21444,21456] 21457=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_04 (k : ℕ) (hl : 16261≤ k) (hu : k< 21457) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_04 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_05 : checkTiles 1 231550200000 21457 [21480,21516,21540,21564,21612,21648,21708,21756,21816,21888,21912,21936,21948,21972,22008,22056,22116,22152,22188,22248,22296,22320,22356,22416,22464,22500,22560,22619,22668,22716,22752,22776,22812,22872,22896,22944,22994,23052,23100,23136,23160,23196,23232,23256,23292,23316,23352,23376,23388,23400,23436,23460,23484,23556,23604,23652,23688,23736,23772,23808,23820,23844,23868,23892,23928,23988,24048,24096,24144,24192,24228,24275,24324,24372,24432,24492,24564,24624,24672,24719,24756,24780,24804,24816,24828,24852,24876,24888,24900,24912,24924,24948,24972,24996,25032,25068,25116,25164,25224,25284,25344,25404,25452,25500,25560,25596,25644,25692,25752,25788,25824,25848,25896,25908,25920,25934,25956,25980,25992,26004,26040,26076,26112,26136,26160,26196,26244,26268,26304,26328,26352,26376,26424,26472,26484] 26485=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_05 (k : ℕ) (hl : 21457≤ k) (hu : k< 26485) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_05 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_06 : checkTiles 1 231550200000 26485 [26508,26568,26616,26664,26712,26772,26832,26892,26940,27000,27048,27108,27168,27204,27252,27288,27324,27348,27396,27449,27492,27516,27576,27612,27659,27684,27720,27756,27792,27828,27864,27924,27960,28008,28032,28068,28104,28152,28176,28212,28272,28332,28379,28416,28440,28488,28524,28596,28632,28656,28704,28776,28824,28872,28920,28956,29004,29028,29064,29100,29148,29184,29208,29244,29280,29328,29352,29364,29388,29424,29455,29484,29520,29556,29628,29679,29760,29820,29868,29904,29940,29964,30000,30024,30048,30096,30132,30156,30192,30228,30288,30336,30384,30468,30539,30588,30624,30660,30684,30720,30756,30792,30816,30864,30912,30936,30960,30984,31023,31056,31104,31152,31200,31248,31296,31332,31356,31380,31404,31452,31476,31500,31512,31524,31536,31560,31608,31668,31716,31788,31836,31884,31932,31979,32016] 32017=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_06 (k : ℕ) (hl : 26485≤ k) (hu : k< 32017) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_06 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_07 : checkTiles 1 231550200000 32017 [32040,32064,32112,32148,32208,32244,32280,32309,32340,32360,32364,32376,32388,32400,32424,32460,32472,32496,32532,32580,32652,32700,32748,32820,32856,32892,32940,32988,33060,33132,33204,33264,33324,33372,33396,33432,33456,33468,33480,33492,33504,33528,33540,33552,33564,33600,33624,33648,33672,33684,33708,33732,33768,33804,33828,33852,33888,33924,33960,33984,34008,34032,34044,34068,34116,34152,34200,34248,34308,34368,34404,34440,34488,34548,34596,34668,34728,34788,34836,34884,34908,34956,34980,34992,35009,35052,35076,35124,35160,35220,35256,35292,35328,35364,35388,35414,35460,35508,35556,35599,35664,35712,35736,35772,35844,35892,35940,35976,36000,36048,36084,36132,36168,36204,36240,36276,36312,36336,36360,36396,36420,36456,36504,36540,36564,36588,36629,36672,36696,36720,36744,36768,36816,36864,36924] 36925=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_07 (k : ℕ) (hl : 32017≤ k) (hu : k< 36925) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_07 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_08 : checkTiles 1 231550200000 36925 [36996,37044,37092,37152,37200,37272,37320,37380,37428,37464,37512,37548,37584,37620,37656,37692,37728,37764,37812,37836,37860,37883,37896,37908,37932,37968,38004,38016,38040,38076,38100,38136,38172,38208,38244,38256,38292,38352,38400,38459,38508,38556,38604,38688,38748,38789,38844,38880,38916,38952,38988,39012,39036,39087,39120,39180,39216,39252,39276,39324,39372,39408,39444,39492,39540,39576,39612,39672,39732,39792,39852,39899,39936,39960,39996,40020,40032,40044,40080,40104,40128,40164,40200,40248,40296,40356,40416,40452,40488,40536,40584,40632,40680,40704,40728,40752,40776,40812,40872,40908,40944,40980,41016,41040,41064,41103,41124,41160,41220,41292,41340,41388,41436,41472,41496,41544,41580,41604,41628,41688,41748,41808,41892,41952,41999,42036,42060,42084,42108,42120,42132,42156,42180,42204,42228] 42229=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_08 (k : ℕ) (hl : 36925≤ k) (hu : k< 42229) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_08 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_09 : checkTiles 1 231550200000 42229 [42252,42288,42312,42336,42384,42420,42444,42468,42504,42564,42612,42648,42708,42756,42804,42852,42888,42924,42984,43056,43104,43152,43212,43260,43296,43344,43406,43452,43499,43536,43560,43596,43632,43656,43704,43749,43776,43812,43860,43896,43932,43968,43980,44016,44040,44064,44100,44136,44172,44208,44256,44304,44340,44376,44412,44460,44484,44520,44580,44628,44688,44772,44832,44880,44939,44976,45000,45036,45072,45108,45156,45204,45252,45300,45336,45384,45432,45468,45504,45576,45636,45672,45708,45744,45780,45807,45840,45888,45924,45960,46008,46068,46092,46116,46152,46164,46212,46248,46296,46332,46368,46416,46452,46476,46488,46500,46512,46524,46560,46596,46632,46644,46656,46680,46728,46776,46812,46860,46927,46992,47052,47109,47160,47208,47268,47328,47364,47400,47429,47460,47472,47484,47496,47508,47532] 47533=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_09 (k : ℕ) (hl : 42229≤ k) (hu : k< 47533) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_09 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_10 : checkTiles 1 231550200000 47533 [47568,47592,47616,47652,47688,47759,47808,47844,47892,47940,47976,48012,48048,48096,48156,48204,48264,48312,48348,48396,48456,48516,48564,48612,48648,48684,48744,48789,48804,48828,48852,48888,48936,48972,49008,49044,49092,49104,49128,49164,49188,49224,49272,49332,49368,49428,49488,49524,49560,49596,49620,49644,49680,49704,49764,49800,49860,49944,50004,50040,50088,50112,50124,50160,50184,50208,50256,50304,50364,50436,50496,50544,50616,50676,50712,50748,50772,50784,50808,50832,50844,50868,50892,50940,50966,51000,51036,51084,51108,51132,51180,51216,51264,51312,51348,51396,51456,51492,51516,51552,51588,51624,51660,51684,51696,51720,51756,51792,51828,51864,51900,51960,52032,52068,52116,52152,52188,52224,52272,52303,52356,52392,52428,52464,52512,52524,52548,52560,52584,52620,52644,52668,52694,52728,52788] 52789=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_10 (k : ℕ) (hl : 47533≤ k) (hu : k< 52789) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_10 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_11 : checkTiles 1 231550200000 52789 [52829,52872,52908,52968,53004,53040,53088,53148,53208,53256,53316,53388,53436,53496,53556,53592,53616,53628,53640,53664,53700,53736,53796,53829,53868,53904,53952,53976,54011,54036,54060,54084,54108,54120,54144,54168,54204,54216,54240,54288,54324,54360,54384,54420,54479,54528,54564,54612,54684,54746,54828,54888,54936,54989,55032,55056,55080,55116,55140,55152,55164,55200,55224,55248,55296,55332,55380,55428,55488,55536,55572,55620,55668,55728,55776,55824,55872,55896,55932,55992,56040,56076,56112,56136,56148,56160,56184,56220,56244,56280,56328,56376,56412,56459,56484,56508,56532,56556,56568,56592,56616,56664,56700,56724,56760,56832,56880,56928,57000,57072,57132,57180,57240,57276,57348,57408,57444,57492,57528,57576,57600,57648,57679,57708,57732,57744,57768,57804,57839,57864,57900,57924,57960,57996,58020] 58021=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_11 (k : ℕ) (hl : 52789≤ k) (hu : k< 58021) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_11 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile01_12 : checkTiles 1 231550200000 58021 [58056,58092,58140,58176,58212,58236,58260,58296,58332,58356,58404,58428,58476,58548,58620,58680,58752,58788,58848,58908,58956,59016,59064,59112,59160,59196,59232,59256,59280,59316,59340,59364,59400,59412,59424,59436,59460,59484,59508,59520,59544,59568,59580,59599,59604,59628,59664,59700,59724,59760,59808,59880,59952,60024,60096,60132,60168,60192,60228,60276,60324,60360,60396,60444,60479] 60480=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile01_12 (k : ℕ) (hl : 58021≤ k) (hu : k< 60480) : checkAt 1 k := by
  have H := checkTiles_sound (by decide : 1∈units12) raw_ChebyTile01_12 hl hu
  unfold checkAt
  have C : (if 1=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (231550200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_00 : checkTiles 5 6048 0 [4,16,20,28,40,52,59,62,64,76,89,112,124,136,148,160,172,179,184,196,208,244,256,260] 261=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_00 (k : ℕ) (hl : 0≤ k) (hu : k< 261) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_00 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (6048:ℤ) := by
    have Hk : k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_01 : checkTiles 5 181150200000 261 [304,340,376,424,484,532,592,629,676,736,779,796,832,856,892,904,923,964,976,1000,1024,1048,1084,1144,1168,1199,1216,1240,1264,1288,1312,1324,1348,1372,1408,1444,1492,1504,1552,1612,1660,1709,1756,1816,1888,1924,1948,1984,2032,2068,2104,2152,2200,2248,2284,2308,2320,2344,2368,2416,2452,2476,2500,2536,2596,2639,2656,2680,2716,2764,2789,2800,2824,2836,2848,2860,2884,2896,2908,2920,2932,2944,2968,3004,3040,3076,3124,3184,3232,3292,3352,3400,3460,3520,3604,3659,3700,3748,3784,3820,3856,3892,3919,3952,4000,4024,4048,4072,4084,4108,4144,4180,4192,4204,4240,4264,4288,4312,4348,4372,4396,4444,4504,4540,4591,4600,4612,4624,4648,4660,4684,4732,4768,4804,4840] 4841=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_01 (k : ℕ) (hl : 261≤ k) (hu : k< 4841) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_01 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_02 : checkTiles 5 181150200000 4841 [4876,4924,4955,5008,5068,5116,5188,5236,5308,5344,5368,5404,5476,5519,5536,5584,5632,5668,5704,5752,5788,5836,5908,5956,6004,6040,6076,6124,6160,6184,6196,6220,6232,6244,6256,6280,6292,6304,6316,6328,6352,6364,6388,6424,6472,6539,6568,6616,6640,6659,6664,6676,6688,6724,6748,6772,6796,6832,6880,6916,6964,7012,7036,7084,7120,7168,7216,7264,7312,7360,7408,7456,7492,7504,7528,7564,7624,7648,7672,7684,7696,7732,7780,7828,7876,7924,7972,7984,8020,8032,8054,8068,8092,8128,8176,8212,8236,8284,8356,8404,8440,8476,8548,8596,8644,8692,8716,8752,8776,8812,8824,8836,8848,8884,8896,8920,8944,8968,8992,9028,9064,9112,9136,9172,9208,9256,9304,9352,9400,9424,9472,9496,9532,9544,9580] 9581=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_02 (k : ℕ) (hl : 4841≤ k) (hu : k< 9581) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_02 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_03 : checkTiles 5 181150200000 9581 [9616,9640,9652,9664,9688,9712,9760,9808,9844,9892,9928,9976,10012,10060,10096,10132,10144,10180,10228,10276,10324,10360,10384,10408,10432,10480,10528,10564,10588,10646,10708,10744,10792,10852,10888,10924,10960,10984,11008,11068,11104,11152,11212,11260,11308,11344,11380,11392,11402,11404,11416,11440,11464,11488,11512,11536,11560,11579,11596,11644,11680,11704,11740,11776,11800,11824,11848,11872,11920,11968,12004,12028,12052,12064,12088,12148,12196,12256,12316,12388,12424,12460,12509,12568,12628,12676,12712,12736,12784,12832,12856,12880,12904,12928,12952,12988,13000,13012,13024,13048,13072,13096,13132,13168,13228,13264,13300,13360,13420,13468,13528,13589,13648,13696,13739,13768,13816,13852,13888,13943,13984,14008,14044,14104,14152,14164,14176,14188,14212,14224,14248,14272,14296,14332,14344] 14345=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_03 (k : ℕ) (hl : 9581≤ k) (hu : k< 14345) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_03 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_04 : checkTiles 5 181150200000 14345 [14356,14380,14392,14416,14440,14464,14512,14560,14596,14636,14669,14692,14704,14728,14740,14752,14764,14788,14812,14836,14860,14872,14884,14896,14920,14944,14968,15004,15052,15112,15184,15256,15304,15364,15412,15448,15496,15556,15599,15640,15700,15748,15772,15808,15844,15880,15916,15964,16015,16036,16084,16108,16120,16144,16168,16192,16240,16276,16300,16324,16336,16360,16384,16408,16444,16468,16504,16547,16612,16636,16694,16720,16744,16768,16804,16840,16876,16912,16972,17008,17039,17044,17056,17080,17104,17140,17176,17212,17260,17296,17356,17428,17464,17500,17555,17584,17620,17656,17704,17740,17776,17812,17848,17896,17944,17992,18031,18052,18064,18100,18112,18124,18136,18172,18208,18244,18269,18292,18304,18328,18364,18424,18472,18496,18544,18604,18664,18724,18772,18779,18796,18832,18868,18916,18952] 18953=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_04 (k : ℕ) (hl : 14345≤ k) (hu : k< 18953) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_04 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_05 : checkTiles 5 181150200000 18953 [18976,19000,19024,19060,19120,19156,19192,19216,19264,19324,19384,19420,19468,19504,19552,19576,19600,19612,19619,19636,19672,19708,19720,19732,19744,19756,19768,19792,19828,19888,19934,19984,20032,20056,20080,20116,20140,20164,20200,20224,20260,20308,20356,20404,20452,20464,20488,20512,20548,20572,20609,20644,20668,20716,20764,20824,20884,20932,20956,21004,21052,21076,21112,21148,21172,21208,21256,21316,21352,21376,21424,21460,21472,21484,21508,21532,21580,21628,21659,21688,21736,21772,21796,21832,21880,21904,21940,21988,22048,22084,22120,22156,22204,22240,22276,22312,22336,22384,22420,22444,22468,22480,22504,22528,22564,22600,22636,22672,22744,22780,22799,22804,22816,22828,22864,22912,22936,22972,22996,23020,23056,23080,23099,23140,23183,23236,23296,23344,23392,23452,23500,23536,23584,23632,23680] 23681=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_05 (k : ℕ) (hl : 18953≤ k) (hu : k< 23681) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_05 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_06 : checkTiles 5 181150200000 23681 [23740,23788,23819,23836,23872,23896,23920,23932,23944,23956,23968,23992,24004,24016,24052,24076,24107,24160,24196,24239,24268,24304,24340,24364,24400,24436,24472,24508,24532,24544,24580,24616,24688,24751,24772,24784,24808,24820,24844,24892,24940,24975,25000,25024,25060,25108,25156,25204,25259,25312,25360,25408,25468,25492,25516,25540,25576,25624,25672,25696,25756,25804,25852,25888,25924,25972,26032,26092,26116,26152,26188,26224,26260,26284,26332,26356,26392,26416,26452,26476,26500,26512,26524,26548,26572,26620,26680,26704,26752,26776,26800,26824,26848,26872,26896,26909,26932,26944,26956,26980,27004,27052,27088,27119,27136,27172,27196,27244,27292,27352,27400,27448,27508,27568,27628,27664,27700,27760,27796,27832,27856,27904,27964,28024,28072,28120,28144,28169,28180,28192,28204,28216,28239,28252,28276] 28277=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_06 (k : ℕ) (hl : 23681≤ k) (hu : k< 28277) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_06 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_07 : checkTiles 5 181150200000 28277 [28312,28348,28372,28384,28408,28444,28516,28564,28612,28648,28708,28744,28792,28804,28828,28840,28852,28859,28876,28912,28936,28972,28996,29020,29044,29056,29080,29092,29104,29116,29128,29140,29164,29212,29236,29272,29284,29296,29320,29368,29416,29476,29546,29584,29644,29692,29716,29752,29789,29824,29860,29896,29956,29992,30028,30064,30112,30136,30172,30220,30268,30304,30340,30376,30412,30448,30496,30532,30544,30568,30592,30628,30664,30724,30760,30820,30869,30904,30940,30988,31024,31060,31084,31120,31144,31168,31216,31252,31276,31324,31408,31444,31468,31492,31516,31540,31564,31588,31612,31648,31684,31720,31744,31804,31852,31876,31912,31960,31996,32044,32104,32143,32164,32188,32212,32224,32248,32296,32332,32380,32428,32488,32536,32572,32584,32608,32644,32668,32704,32752,32812,32836,32879,32908,32956] 32957=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_07 (k : ℕ) (hl : 28277≤ k) (hu : k< 32957) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_07 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_08 : checkTiles 5 181150200000 32957 [33004,33029,33040,33064,33088,33112,33136,33148,33160,33172,33179,33184,33196,33220,33244,33280,33326,33388,33424,33460,33520,33592,33628,33688,33772,33832,33880,33914,33964,34012,34048,34096,34132,34159,34192,34252,34276,34312,34319,34324,34336,34360,34372,34383,34396,34420,34432,34444,34480,34492,34504,34516,34540,34552,34588,34612,34636,34684,34744,34780,34838,34852,34864,34888,34900,34912,34936,34984,35032,35068,35104,35140,35188,35236,35296,35344,35404,35464,35524,35572,35594,35620,35656,35704,35740,35752,35764,35788,35836,35884,35932,35968,36004,36040,36076,36124,36184,36232,36268,36292,36316,36364,36424,36448,36484,36508,36544,36580,36616,36652,36700,36779,36820,36868,36892,36904,36928,36976,37012,37036,37072,37120,37156,37204,37228,37240,37264,37288,37324,37349,37372,37408,37432,37444,37468] 37469=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_08 (k : ℕ) (hl : 32957≤ k) (hu : k< 37469) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_08 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_09 : checkTiles 5 181150200000 37469 [37504,37552,37588,37624,37660,37708,37744,37768,37804,37862,37876,37924,37948,37996,38044,38128,38188,38212,38224,38272,38308,38344,38392,38429,38464,38500,38560,38608,38644,38680,38728,38788,38824,38884,38932,38944,38968,39004,39040,39052,39064,39076,39088,39112,39124,39136,39160,39172,39184,39208,39232,39280,39328,39374,39424,39472,39509,39556,39604,39659,39700,39724,39760,39784,39808,39868,39880,39892,39904,39916,39928,39952,40000,40049,40084,40120,40156,40204,40240,40276,40312,40348,40379,40420,40480,40540,40589,40624,40648,40672,40708,40732,40768,40804,40828,40876,40924,40984,41044,41099,41128,41164,41200,41212,41219,41224,41236,41260,41284,41308,41332,41368,41404,41476,41519,41572,41608,41632,41642,41656,41680,41716,41752,41788,41812,41824,41860,41908,41956,42004,42040,42064,42100,42148,42208] 42209=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_09 (k : ℕ) (hl : 37469≤ k) (hu : k< 42209) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_09 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_10 : checkTiles 5 181150200000 42209 [42244,42268,42304,42340,42388,42424,42460,42496,42544,42592,42628,42652,42676,42712,42748,42784,42820,42868,42928,42959,42964,42976,43000,43036,43084,43132,43156,43180,43216,43252,43276,43312,43348,43384,43432,43504,43552,43600,43660,43708,43763,43829,43889,43948,43972,43979,43996,44044,44080,44104,44140,44164,44176,44212,44236,44260,44296,44344,44379,44399,44404,44416,44440,44464,44500,44524,44572,44596,44632,44668,44692,44704,44752,44812,44848,44909,44932,44944,44968,44992,45028,45076,45112,45124,45136,45172,45196,45244,45280,45328,45388,45436,45508,45544,45604,45664,45700,45736,45796,45844,45880,45928,45964,46000,46036,46072,46108,46144,46192,46240,46276,46324,46349,46372,46384,46408,46432,46468,46492,46504,46516,46540,46552,46564,46576,46588,46600,46612,46624,46636,46648,46672,46696,46732,46780] 46781=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_10 (k : ℕ) (hl : 42209≤ k) (hu : k< 46781) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_10 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_11 : checkTiles 5 181150200000 46781 [46852,46876,46936,46972,46996,47020,47068,47092,47116,47164,47224,47272,47284,47320,47356,47404,47452,47512,47560,47620,47680,47716,47752,47788,47823,47836,47860,47896,47944,47980,48004,48040,48100,48136,48172,48196,48232,48268,48292,48304,48328,48340,48352,48364,48376,48404,48436,48484,48532,48544,48580,48640,48712,48748,48796,48868,48928,48964,49000,49024,49072,49120,49144,49168,49204,49228,49252,49265,49288,49312,49348,49372,49384,49408,49420,49432,49444,49456,49480,49516,49552,49588,49634,49684,49739,49769,49816,49852,49864,49888,49948,49972,49996,50020,50056,50128,50188,50236,50287,50315,50356,50404,50452,50464,50500,50548,50608,50656,50692,50704,50728,50752,50800,50848,50872,50896,50944,50992,51040,51076,51112,51148,51179,51208,51244,51280,51304,51328,51376,51412,51448,51496,51568,51604,51631] 51632=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_11 (k : ℕ) (hl : 46781≤ k) (hu : k< 51632) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_11 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_12 : checkTiles 5 181150200000 51632 [51664,51700,51724,51748,51772,51820,51868,51899,51940,51988,52024,52060,52108,52156,52204,52264,52324,52360,52384,52408,52456,52480,52528,52576,52624,52672,52696,52732,52744,52779,52816,52852,52888,52936,52984,53008,53039,53056,53080,53128,53176,53212,53236,53260,53296,53308,53320,53332,53339,53356,53380,53404,53452,53512,53572,53596,53656,53728,53776,53836,53908,53956,54016,54064,54100,54124,54160,54184,54208,54256,54304,54328,54364,54424,54472,54496,54520,54543,54556,54580,54592,54604,54629,54640,54664,54676,54700,54712,54736,54760,54779,54808,54844,54892,54916,54964,55012,55024,55036,55048,55060,55072,55096,55144,55180,55204,55228,55252,55264,55288,55336,55384,55456,55504,55576,55636,55696,55744,55780,55828,55876,55912,55936,55996,56044,56080,56116,56164,56212,56248,56308,56344,56368,56416,56440] 56441=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_12 (k : ℕ) (hl : 51632≤ k) (hu : k< 56441) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_12 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile05_13 : checkTiles 5 181150200000 56441 [56464,56500,56536,56584,56620,56656,56704,56740,56764,56788,56812,56848,56908,56944,56992,57016,57040,57064,57088,57124,57160,57184,57196,57220,57244,57304,57352,57364,57388,57412,57424,57460,57496,57532,57580,57616,57664,57736,57784,57832,57869,57916,57952,58012,58036,58072,58096,58132,58168,58216,58274,58336,58379,58408,58432,58444,58456,58480,58492,58516,58540,58576,58612,58624,58648,58684,58744,58799,58852,58900,58949,58996,59044,59080,59092,59099,59104,59116,59152,59188,59224,59260,59284,59296,59320,59344,59368,59392,59452,59488,59524,59548,59596,59644,59704,59752,59800,59836,59884,59920,59932,59944,59968,60016,60040,60052,60064,60088,60112,60148,60196,60232,60256,60292,60304,60340,60376,60412,60448,60479] 60480=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile05_13 (k : ℕ) (hl : 56441≤ k) (hu : k< 60480) : checkAt 5 k := by
  have H := checkTiles_sound (by decide : 5∈units12) raw_ChebyTile05_13 hl hu
  unfold checkAt
  have C : (if 5=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_00 : checkTiles 7 6048 0 [6,18,30,42,44,54,66,78,83,90,102,104,114,126,150,162,167,174,198,210,222,230,234,246,258,260] 261=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_00 (k : ℕ) (hl : 0≤ k) (hu : k< 261) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_00 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (6048:ℤ) := by
    have Hk : k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_01 : checkTiles 7 181150200000 261 [318,366,414,486,534,594,654,690,738,774,822,846,882,918,954,1014,1062,1086,1110,1170,1230,1278,1329,1379,1446,1482,1506,1529,1566,1614,1650,1674,1710,1746,1794,1842,1890,1950,1998,2070,2118,2166,2190,2226,2250,2274,2310,2334,2382,2430,2490,2538,2586,2634,2682,2706,2742,2766,2790,2802,2814,2826,2850,2874,2934,2982,3018,3066,3119,3186,3234,3270,3318,3378,3426,3486,3534,3582,3606,3630,3654,3702,3762,3810,3858,3894,3954,3990,4050,4110,4139,4206,4254,4290,4326,4362,4386,4422,4470,4518,4554,4602,4650,4686,4722,4769,4806,4830,4842,4854,4890,4914,4938,4950,4962,4974,4986,5034,5058,5082,5106,5130,5154,5190,5214,5286,5358,5406,5466,5550,5574,5634,5682,5706,5766] 5767=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_01 (k : ℕ) (hl : 261≤ k) (hu : k< 5767) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_01 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_02 : checkTiles 7 181150200000 5767 [5838,5898,5970,6030,6066,6114,6138,6186,6246,6299,6366,6419,6474,6509,6522,6534,6558,6594,6630,6642,6666,6702,6726,6786,6810,6834,6858,6870,6894,6930,6966,6978,7002,7026,7050,7074,7122,7170,7242,7302,7338,7374,7422,7470,7518,7554,7578,7614,7674,7734,7806,7859,7926,7974,8010,8049,8106,8166,8214,8250,8286,8322,8370,8418,8454,8514,8562,8579,8622,8658,8706,8754,8826,8886,8922,8958,8994,9018,9042,9066,9102,9138,9174,9246,9306,9366,9414,9474,9510,9534,9582,9630,9678,9714,9750,9822,9870,9894,9930,9966,10002,10038,10086,10134,10170,10218,10254,10302,10314,10338,10362,10386,10422,10458,10506,10578,10614,10674,10734,10770,10818,10854,10902,10950,10998,11046,11118,11166,11214,11274,11346,11409,11442,11466,11514] 11515=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_02 (k : ℕ) (hl : 5767≤ k) (hu : k< 11515) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_02 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_03 : checkTiles 7 181150200000 11515 [11562,11586,11610,11634,11670,11682,11706,11754,11802,11814,11838,11862,11874,11898,11924,11958,12018,12066,12114,12186,12258,12294,12342,12366,12402,12426,12464,12510,12558,12606,12654,12719,12774,12822,12858,12894,12918,12930,12942,12966,13002,13026,13062,13110,13158,13194,13242,13278,13338,13386,13434,13494,13554,13602,13614,13638,13674,13698,13722,13746,13782,13842,13914,13998,14046,14094,14166,14214,14274,14310,14334,14370,14418,14454,14502,14538,14594,14634,14682,14706,14754,14778,14826,14874,14910,14922,14939,14982,15030,15054,15078,15102,15126,15150,15174,15210,15258,15294,15354,15426,15474,15534,15582,15618,15630,15654,15702,15714,15738,15774,15812,15870,15930,15990,16050,16109,16158,16206,16242,16302,16362,16410,16470,16506,16566,16602,16614,16638,16650,16674,16710,16722,16746,16782,16806] 16807=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_03 (k : ℕ) (hl : 11515≤ k) (hu : k< 16807) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_03 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_04 : checkTiles 7 181150200000 16807 [16854,16879,16911,16926,16950,16986,17034,17058,17082,17118,17166,17214,17262,17310,17382,17430,17478,17526,17586,17634,17658,17694,17742,17778,17814,17886,17939,17982,18030,18078,18126,18174,18234,18294,18330,18354,18378,18414,18474,18522,18558,18606,18642,18666,18726,18774,18822,18882,18930,18959,18990,19026,19074,19098,19134,19182,19230,19278,19350,19379,19434,19470,19494,19530,19566,19602,19638,19674,19746,19806,19854,19914,19962,19986,20022,20058,20082,20106,20154,20214,20274,20322,20358,20399,20442,20478,20514,20550,20610,20682,20718,20766,20814,20862,20898,20934,20982,21006,21054,21102,21126,21174,21222,21246,21282,21342,21414,21498,21546,21606,21642,21666,21690,21738,21774,21810,21839,21894,21942,21978,22002,22038,22074,22110,22146,22184,22230,22266,22326,22350,22386,22410,22422,22434,22458] 22459=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_04 (k : ℕ) (hl : 16807≤ k) (hu : k< 22459) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_04 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_05 : checkTiles 7 181150200000 22459 [22482,22506,22554,22626,22686,22722,22770,22830,22854,22914,22962,22986,23034,23106,23166,23238,23279,23334,23370,23406,23430,23478,23526,23579,23646,23694,23718,23730,23754,23766,23778,23802,23838,23886,23946,24006,24066,24126,24150,24186,24234,24282,24318,24354,24390,24419,24462,24510,24546,24594,24642,24690,24726,24786,24846,24882,24942,24975,25002,25014,25038,25074,25122,25139,25182,25206,25230,25254,25283,25302,25338,25374,25434,25494,25542,25590,25662,25698,25722,25758,25806,25842,25866,25914,25986,26058,26130,26190,26238,26274,26310,26346,26382,26430,26466,26526,26574,26622,26646,26670,26694,26718,26742,26754,26790,26802,26826,26862,26898,26946,26970,26994,27018,27042,27066,27126,27152,27174,27210,27246,27299,27378,27438,27474,27534,27582,27618,27663,27714,27738,27774,27822,27859,27906,27966] 27967=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_05 (k : ℕ) (hl : 22459≤ k) (hu : k< 27967) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_05 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_06 : checkTiles 7 181150200000 27967 [28014,28038,28062,28086,28122,28146,28194,28242,28290,28338,28398,28446,28470,28518,28554,28590,28626,28674,28710,28734,28770,28818,28866,28914,28986,29046,29094,29142,29154,29178,29214,29274,29334,29406,29466,29526,29562,29598,29634,29670,29694,29730,29754,29814,29850,29898,29946,30018,30054,30102,30138,30176,30222,30258,30294,30342,30390,30426,30474,30522,30570,30606,30654,30714,30762,30810,30846,30882,30894,30918,30966,30990,31023,31050,31074,31098,31134,31194,31266,31314,31362,31434,31518,31578,31619,31686,31734,31769,31806,31854,31890,31919,31962,31986,32022,32046,32070,32106,32166,32214,32286,32346,32406,32430,32466,32502,32526,32550,32562,32574,32610,32646,32706,32766,32802,32838,32874,32910,32934,32970,32994,33018,33042,33059,33090,33114,33162,33186,33222,33258,33294,33354,33414,33474,33522] 33523=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_06 (k : ℕ) (hl : 27967≤ k) (hu : k< 33523) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_06 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_07 : checkTiles 7 181150200000 33523 [33594,33678,33738,33774,33822,33858,33894,33930,33978,34050,34110,34159,34206,34254,34314,34374,34434,34470,34482,34494,34506,34518,34542,34566,34602,34626,34662,34698,34746,34794,34854,34902,34938,34986,35034,35070,35082,35106,35142,35190,35214,35250,35286,35334,35382,35430,35454,35514,35586,35622,35658,35718,35778,35802,35826,35874,35910,35939,36006,36054,36114,36162,36210,36258,36294,36354,36390,36438,36498,36558,36630,36666,36714,36750,36774,36798,36834,36882,36918,36954,37014,37062,37086,37098,37122,37134,37170,37194,37206,37218,37230,37242,37278,37314,37362,37386,37446,37506,37554,37602,37638,37686,37746,37794,37818,37854,37914,37974,38046,38106,38166,38226,38274,38322,38358,38394,38442,38466,38502,38514,38538,38574,38634,38682,38730,38778,38814,38850,38898,38946,38982,39054,39114,39162,39210] 39211=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_07 (k : ℕ) (hl : 33523≤ k) (hu : k< 39211) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_07 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_08 : checkTiles 7 181150200000 39211 [39234,39270,39294,39330,39378,39414,39486,39539,39582,39618,39642,39654,39690,39714,39750,39774,39822,39870,39918,39954,40002,40062,40098,40122,40146,40182,40218,40254,40314,40386,40434,40494,40554,40590,40614,40650,40674,40722,40794,40854,40914,40974,41010,41046,41070,41103,41142,41178,41214,41262,41298,41346,41394,41430,41478,41519,41586,41646,41682,41718,41766,41802,41826,41850,41886,41922,41946,41994,42042,42078,42114,42162,42210,42272,42318,42378,42438,42498,42522,42558,42570,42594,42630,42654,42702,42750,42798,42846,42894,42954,43002,43038,43074,43110,43122,43134,43146,43158,43170,43182,43206,43254,43302,43350,43410,43458,43518,43567,43602,43650,43698,43734,43794,43842,43854,43890,43926,43950,43974,44034,44106,44178,44238,44274,44322,44370,44435,44478,44526,44574,44622,44658,44694,44730,44778] 44779=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_08 (k : ℕ) (hl : 39211≤ k) (hu : k< 44779) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_08 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_09 : checkTiles 7 181150200000 44779 [44826,44862,44879,44922,44958,45006,45042,45090,45126,45162,45186,45222,45258,45282,45294,45306,45342,45354,45378,45402,45414,45438,45462,45510,45546,45618,45702,45762,45810,45870,45906,45954,45990,46014,46050,46110,46182,46230,46278,46326,46374,46422,46446,46458,46494,46554,46614,46674,46734,46794,46830,46854,46889,46914,46950,46962,46986,47022,47046,47094,47130,47154,47178,47202,47238,47298,47334,47394,47459,47529,47574,47634,47694,47742,47778,47826,47874,47898,47922,47958,47982,48006,48042,48078,48114,48150,48174,48198,48222,48258,48294,48330,48366,48402,48450,48498,48546,48594,48642,48702,48762,48810,48870,48899,48966,49026,49074,49158,49206,49230,49266,49302,49314,49326,49338,49374,49422,49470,49494,49566,49626,49674,49710,49734,49782,49830,49854,49890,49914,49986,50034,50070,50130,50178,50202] 50203=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_09 (k : ℕ) (hl : 44779≤ k) (hu : k< 50203) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_09 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_10 : checkTiles 7 181150200000 50203 [50226,50262,50298,50334,50382,50430,50478,50511,50550,50574,50622,50646,50694,50742,50778,50838,50910,50958,51006,51054,51102,51138,51174,51210,51234,51270,51306,51354,51414,51462,51498,51558,51630,51678,51750,51786,51834,51882,51906,51930,51966,52002,52026,52079,52122,52146,52182,52194,52218,52242,52278,52314,52350,52386,52434,52506,52578,52614,52662,52674,52710,52722,52746,52794,52866,52926,52962,53010,53059,53094,53142,53166,53199,53219,53262,53298,53334,53369,53418,53466,53514,53550,53586,53634,53670,53718,53778,53838,53898,53934,53958,53982,54006,54018,54042,54078,54126,54198,54270,54342,54378,54426,54474,54522,54558,54594,54618,54642,54654,54678,54714,54774,54834,54882,54918,54959,55019,55062,55086,55110,55158,55206,55230,55242,55254,55279,55326,55362,55386,55434,55470,55506,55542,55590,55614] 55615=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_10 (k : ℕ) (hl : 50203≤ k) (hu : k< 55615) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_10 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile07_11 : checkTiles 7 181150200000 55615 [55674,55734,55782,55818,55878,55938,55962,55998,56034,56070,56099,56154,56214,56286,56370,56430,56478,56526,56562,56609,56658,56706,56766,56802,56819,56874,56910,56930,56934,56946,56958,56970,56982,56994,57018,57042,57078,57114,57162,57186,57210,57234,57258,57282,57306,57354,57390,57402,57438,57486,57539,57606,57678,57726,57798,57846,57894,57954,57978,58026,58086,58134,58206,58259,58302,58326,58362,58398,58446,58494,58542,58566,58614,58650,58674,58694,58710,58734,58770,58806,58842,58878,58914,58950,58974,59010,59058,59106,59154,59238,59286,59346,59394,59430,59478,59550,59598,59660,59706,59766,59802,59814,59849,59874,59910,59934,59970,59994,60042,60066,60114,60150,60210,60246,60282,60306,60342,60378,60414,60450,60479] 60480=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile07_11 (k : ℕ) (hl : 55615≤ k) (hu : k< 60480) : checkAt 7 k := by
  have H := checkTiles_sound (by decide : 7∈units12) raw_ChebyTile07_11 hl hu
  unfold checkAt
  have C : (if 7=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_00 : checkTiles 11 6048 0 [10,22,34,46,58,70,82,89,94,106,111,118,130,142,154,190,202,214,239,250,260] 261=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_00 (k : ℕ) (hl : 0≤ k) (hu : k< 261) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_00 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (6048:ℤ) := by
    have Hk : k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_01 : checkTiles 11 181150200000 261 [310,382,430,454,478,490,502,514,538,574,610,646,682,694,718,766,838,886,982,1054,1150,1198,1231,1294,1366,1414,1462,1522,1546,1594,1642,1678,1714,1750,1798,1834,1870,1903,1931,1942,1952,1966,2002,2026,2050,2110,2170,2230,2302,2374,2422,2482,2554,2614,2662,2722,2782,2842,2890,2962,3010,3058,3118,3154,3190,3226,3274,3310,3346,3370,3382,3394,3430,3454,3478,3502,3538,3550,3574,3634,3694,3742,3802,3862,3910,3982,4066,4126,4174,4234,4306,4378,4438,4486,4546,4582,4642,4690,4739,4786,4822,4870,4906,4954,5014,5062,5098,5134,5182,5242,5302,5362,5446,5494,5530,5566,5602,5638,5662,5698,5722,5734,5758,5806,5830,5854,5890,5914,5974,6010,6058,6094,6166,6238,6286] 6287=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_01 (k : ℕ) (hl : 261≤ k) (hu : k< 6287) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_01 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_02 : checkTiles 11 181150200000 6287 [6358,6430,6502,6569,6598,6646,6706,6754,6802,6862,6934,6994,7042,7090,7150,7174,7210,7234,7270,7318,7342,7402,7426,7474,7534,7594,7630,7666,7714,7774,7846,7930,8014,8074,8134,8189,8242,8290,8339,8398,8422,8446,8494,8530,8566,8602,8650,8710,8746,8794,8878,8926,8986,9058,9094,9130,9178,9226,9274,9334,9382,9466,9519,9586,9634,9718,9790,9838,9850,9874,9922,9946,9994,10042,10078,10114,10162,10210,10258,10318,10390,10462,10510,10546,10570,10582,10594,10618,10642,10666,10690,10738,10798,10863,10930,10978,11026,11062,11098,11134,11206,11254,11290,11350,11410,11482,11542,11614,11674,11758,11794,11842,11890,11950,11974,12022,12046,12106,12142,12202,12238,12286,12334,12382,12430,12478,12529,12586,12634,12694,12719,12754,12802,12838,12898] 12899=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_02 (k : ℕ) (hl : 6287≤ k) (hu : k< 12899) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_02 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_03 : checkTiles 11 181150200000 12899 [12982,13054,13126,13186,13234,13270,13306,13342,13378,13402,13438,13462,13474,13498,13523,13558,13594,13642,13678,13726,13798,13846,13918,13978,14062,14122,14134,14170,14230,14290,14338,14398,14482,14530,14578,14650,14722,14770,14819,14878,14902,14950,14979,15022,15082,15130,15178,15214,15250,15286,15334,15406,15478,15538,15574,15610,15634,15658,15706,15742,15778,15802,15814,15826,15850,15886,15922,15982,16018,16078,16150,16210,16259,16294,16342,16402,16450,16534,16606,16666,16726,16798,16834,16882,16942,17014,17072,17110,17146,17170,17230,17266,17314,17359,17398,17434,17506,17542,17583,17626,17674,17722,17758,17806,17866,17926,17986,18031,18094,18166,18238,18310,18370,18449,18502,18526,18563,18598,18622,18646,18670,18694,18742,18778,18826,18862,18922,18970,19030,19102,19150,19186,19234,19282,19306] 19307=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_03 (k : ℕ) (hl : 12899≤ k) (hu : k< 19307) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_03 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_04 : checkTiles 11 181150200000 19307 [19340,19378,19450,19529,19582,19642,19690,19750,19822,19870,19919,19954,20014,20062,20110,20158,20194,20242,20278,20326,20398,20470,20554,20609,20626,20650,20662,20674,20710,20746,20782,20830,20866,20914,20986,21034,21106,21166,21226,21298,21346,21370,21406,21454,21526,21586,21634,21689,21718,21766,21826,21874,21910,21958,22006,22042,22090,22126,22186,22222,22282,22330,22378,22450,22522,22582,22654,22726,22769,22810,22870,22918,22966,23038,23086,23134,23170,23194,23242,23278,23302,23326,23362,23386,23434,23482,23518,23542,23554,23590,23626,23662,23722,23782,23849,23902,23974,24046,24106,24178,24238,24286,24346,24394,24454,24502,24574,24634,24694,24742,24802,24838,24886,24910,24934,24982,25018,25054,25090,25150,25222,25270,25330,25388,25438,25498,25582,25642,25666,25690,25714,25738,25786,25810,25846] 25847=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_04 (k : ℕ) (hl : 19307≤ k) (hu : k< 25847) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_04 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_05 : checkTiles 11 181150200000 25847 [25894,25930,25978,26014,26062,26098,26146,26170,26194,26218,26242,26278,26338,26386,26434,26518,26578,26638,26698,26767,26818,26890,26950,27034,27094,27154,27202,27238,27274,27334,27370,27394,27418,27454,27490,27514,27574,27610,27656,27706,27754,27790,27826,27862,27898,27922,27958,28018,28102,28174,28246,28306,28354,28402,28450,28510,28559,28594,28642,28678,28714,28750,28774,28822,28870,28906,28954,29039,29098,29182,29242,29254,29290,29326,29374,29434,29494,29554,29626,29674,29734,29794,29866,29926,29962,29998,29999,30010,30022,30034,30070,30082,30094,30118,30166,30202,30238,30274,30322,30370,30430,30490,30562,30634,30682,30706,30730,30742,30754,30766,30790,30814,30850,30886,30946,30994,31066,31126,31210,31270,31330,31390,31414,31450,31498,31546,31606,31666,31714,31774,31810,31858,31919,31954,31990] 31991=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_05 (k : ℕ) (hl : 25847≤ k) (hu : k< 31991) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_05 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_06 : checkTiles 11 181150200000 31991 [32050,32099,32146,32182,32206,32254,32302,32362,32398,32458,32518,32554,32626,32686,32746,32794,32854,32902,32950,32998,33058,33118,33164,33226,33286,33346,33382,33430,33466,33502,33538,33562,33586,33622,33634,33670,33694,33718,33742,33778,33802,33850,33910,33970,34030,34078,34126,34198,34258,34306,34366,34438,34486,34570,34654,34726,34798,34831,34870,34918,34978,35014,35062,35110,35146,35194,35242,35254,35290,35314,35362,35398,35434,35494,35578,35674,35734,35782,35806,35842,35878,35914,35962,35974,35998,36046,36082,36130,36154,36214,36262,36310,36358,36406,36454,36490,36538,36574,36646,36728,36778,36819,36874,36934,36994,37030,37102,37174,37246,37330,37402,37438,37474,37519,37570,37618,37678,37726,37786,37834,37882,37906,37942,37978,38014,38074,38134,38191,38254,38302,38326,38386,38446,38506,38569] 38570=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_06 (k : ℕ) (hl : 31991≤ k) (hu : k< 38570) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_06 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_07 : checkTiles 11 181150200000 38570 [38626,38662,38674,38710,38746,38782,38830,38866,38914,38969,39034,39118,39166,39226,39286,39334,39370,39409,39454,39502,39538,39598,39670,39730,39790,39850,39922,39994,40042,40066,40090,40126,40174,40210,40258,40294,40354,40402,40438,40486,40558,40618,40690,40750,40786,40810,40822,40834,40858,40894,40930,40978,41026,41086,41146,41194,41266,41314,41362,41422,41470,41518,41551,41614,41698,41746,41782,41842,41890,41950,42010,42046,42106,42154,42179,42209,42250,42274,42310,42334,42382,42442,42490,42550,42634,42718,42776,42838,42874,42922,42946,42982,43030,43066,43126,43210,43289,43330,43378,43438,43450,43474,43498,43522,43546,43594,43630,43678,43702,43714,43750,43786,43822,43858,43882,43918,43966,44050,44110,44170,44242,44326,44386,44434,44494,44554,44614,44674,44746,44794,44842,44878,44926,44998,45044] 45045=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_07 (k : ℕ) (hl : 38570≤ k) (hu : k< 45045) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_07 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_08 : checkTiles 11 181150200000 45045 [45082,45130,45154,45202,45226,45262,45322,45382,45430,45478,45526,45583,45634,45694,45778,45814,45850,45874,45910,45958,45994,46042,46054,46078,46126,46162,46210,46255,46318,46378,46426,46499,46546,46594,46678,46738,46810,46882,46918,46954,47014,47074,47122,47182,47254,47302,47314,47338,47362,47374,47398,47434,47494,47530,47566,47602,47638,47669,47734,47770,47818,47866,47914,47962,48010,48068,48106,48166,48239,48286,48358,48418,48490,48538,48598,48659,48706,48742,48766,48803,48826,48838,48862,48886,48910,48934,48982,49006,49042,49078,49114,49198,49258,49342,49414,49462,49510,49558,49594,49666,49738,49798,49839,49906,49954,50014,50086,50134,50170,50194,50230,50266,50314,50350,50374,50398,50410,50422,50446,50482,50530,50590,50650,50722,50794,50849,50878,50902,50914,50950,50986,51022,51082,51118,51183] 51184=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_08 (k : ℕ) (hl : 45045≤ k) (hu : k< 51184) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_08 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_09 : checkTiles 11 181150200000 51184 [51250,51298,51358,51406,51466,51526,51574,51610,51658,51706,51766,51826,51886,51934,51982,52042,52090,52114,52138,52174,52222,52270,52306,52342,52378,52438,52486,52546,52594,52654,52719,52810,52882,52954,53014,53062,53099,53146,53218,53278,53326,53374,53422,53446,53494,53530,53554,53590,53614,53638,53674,53699,53734,53770,53794,53818,53842,53866,53878,53914,53974,54046,54116,54154,54226,54274,54322,54394,54466,54526,54610,54670,54742,54826,54874,54946,54982,55042,55090,55150,55186,55222,55258,55294,55330,55378,55414,55474,55522,55546,55570,55606,55663,55738,55810,55870,55918,55930,55942,55954,55978,56014,56050,56098,56146,56194,56249,56314,56386,56422,56458,56494,56554,56590,56626,56662,56722,56782,56846,56902,56974,57034,57118,57166,57238,57310,57346,57394,57454,57502,57550,57586,57622,57646,57670] 57671=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_09 (k : ℕ) (hl : 51184≤ k) (hu : k< 57671) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_09 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem raw_ChebyTile11_10 : checkTiles 11 181150200000 57671 [57694,57730,57754,57826,57875,57934,57994,58042,58078,58114,58174,58234,58306,58366,58438,58486,58546,58606,58659,58726,58786,58834,58870,58918,58954,58990,59002,59026,59050,59084,59134,59194,59278,59338,59422,59459,59489,59506,59554,59602,59638,59674,59746,59806,59878,59926,60010,60094,60178,60214,60250,60286,60334,60370,60418,60466,60479] 60480=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_ChebyTile11_10 (k : ℕ) (hl : 57671≤ k) (hu : k< 60480) : checkAt 11 k := by
  have H := checkTiles_sound (by decide : 11∈units12) raw_ChebyTile11_10 hl hu
  unfold checkAt
  have C : (if 11=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) = (181150200000:ℤ) := by
    have Hk : ¬k≤ 260 := by omega
    norm_num [Hk,den]
  rwa [C]

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_certified_lane_1 (k : ℕ) (hk : k< 60480) : checkAt 1 k := by
  by_cases h : k< 26485
  · by_cases h : k< 10921
    · by_cases h : k< 261
      · exact ok_ChebyTile01_00 k (by omega) (by omega)
      · by_cases h : k< 5593
        · exact ok_ChebyTile01_01 k (by omega) (by omega)
        · exact ok_ChebyTile01_02 k (by omega) (by omega)
    · by_cases h : k< 16261
      · exact ok_ChebyTile01_03 k (by omega) (by omega)
      · by_cases h : k< 21457
        · exact ok_ChebyTile01_04 k (by omega) (by omega)
        · exact ok_ChebyTile01_05 k (by omega) (by omega)
  · by_cases h : k< 42229
    · by_cases h : k< 32017
      · exact ok_ChebyTile01_06 k (by omega) (by omega)
      · by_cases h : k< 36925
        · exact ok_ChebyTile01_07 k (by omega) (by omega)
        · exact ok_ChebyTile01_08 k (by omega) (by omega)
    · by_cases h : k< 52789
      · by_cases h : k< 47533
        · exact ok_ChebyTile01_09 k (by omega) (by omega)
        · exact ok_ChebyTile01_10 k (by omega) (by omega)
      · by_cases h : k< 58021
        · exact ok_ChebyTile01_11 k (by omega) (by omega)
        · exact ok_ChebyTile01_12 k (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_certified_lane_5 (k : ℕ) (hk : k< 60480) : checkAt 5 k := by
  by_cases h : k< 28277
  · by_cases h : k< 9581
    · by_cases h : k< 261
      · exact ok_ChebyTile05_00 k (by omega) (by omega)
      · by_cases h : k< 4841
        · exact ok_ChebyTile05_01 k (by omega) (by omega)
        · exact ok_ChebyTile05_02 k (by omega) (by omega)
    · by_cases h : k< 18953
      · by_cases h : k< 14345
        · exact ok_ChebyTile05_03 k (by omega) (by omega)
        · exact ok_ChebyTile05_04 k (by omega) (by omega)
      · by_cases h : k< 23681
        · exact ok_ChebyTile05_05 k (by omega) (by omega)
        · exact ok_ChebyTile05_06 k (by omega) (by omega)
  · by_cases h : k< 42209
    · by_cases h : k< 32957
      · exact ok_ChebyTile05_07 k (by omega) (by omega)
      · by_cases h : k< 37469
        · exact ok_ChebyTile05_08 k (by omega) (by omega)
        · exact ok_ChebyTile05_09 k (by omega) (by omega)
    · by_cases h : k< 51632
      · by_cases h : k< 46781
        · exact ok_ChebyTile05_10 k (by omega) (by omega)
        · exact ok_ChebyTile05_11 k (by omega) (by omega)
      · by_cases h : k< 56441
        · exact ok_ChebyTile05_12 k (by omega) (by omega)
        · exact ok_ChebyTile05_13 k (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_certified_lane_7 (k : ℕ) (hk : k< 60480) : checkAt 7 k := by
  by_cases h : k< 27967
  · by_cases h : k< 11515
    · by_cases h : k< 261
      · exact ok_ChebyTile07_00 k (by omega) (by omega)
      · by_cases h : k< 5767
        · exact ok_ChebyTile07_01 k (by omega) (by omega)
        · exact ok_ChebyTile07_02 k (by omega) (by omega)
    · by_cases h : k< 16807
      · exact ok_ChebyTile07_03 k (by omega) (by omega)
      · by_cases h : k< 22459
        · exact ok_ChebyTile07_04 k (by omega) (by omega)
        · exact ok_ChebyTile07_05 k (by omega) (by omega)
  · by_cases h : k< 44779
    · by_cases h : k< 33523
      · exact ok_ChebyTile07_06 k (by omega) (by omega)
      · by_cases h : k< 39211
        · exact ok_ChebyTile07_07 k (by omega) (by omega)
        · exact ok_ChebyTile07_08 k (by omega) (by omega)
    · by_cases h : k< 50203
      · exact ok_ChebyTile07_09 k (by omega) (by omega)
      · by_cases h : k< 55615
        · exact ok_ChebyTile07_10 k (by omega) (by omega)
        · exact ok_ChebyTile07_11 k (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ok_certified_lane_11 (k : ℕ) (hk : k< 60480) : checkAt 11 k := by
  by_cases h : k< 25847
  · by_cases h : k< 6287
    · by_cases h : k< 261
      · exact ok_ChebyTile11_00 k (by omega) (by omega)
      · exact ok_ChebyTile11_01 k (by omega) (by omega)
    · by_cases h : k< 12899
      · exact ok_ChebyTile11_02 k (by omega) (by omega)
      · by_cases h : k< 19307
        · exact ok_ChebyTile11_03 k (by omega) (by omega)
        · exact ok_ChebyTile11_04 k (by omega) (by omega)
  · by_cases h : k< 45045
    · by_cases h : k< 31991
      · exact ok_ChebyTile11_05 k (by omega) (by omega)
      · by_cases h : k< 38570
        · exact ok_ChebyTile11_06 k (by omega) (by omega)
        · exact ok_ChebyTile11_07 k (by omega) (by omega)
    · by_cases h : k< 51184
      · exact ok_ChebyTile11_08 k (by omega) (by omega)
      · by_cases h : k< 57671
        · exact ok_ChebyTile11_09 k (by omega) (by omega)
        · exact ok_ChebyTile11_10 k (by omega) (by omega)


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem certified_weight {r k : ℕ} (hr : r∈units12) (hk : k< 60480) :
    checkWeight r k ≤ (if r=1 then den else 0)+(if k≤ 260 then 6048 else 181150200000) := by
  rcases unit_cases hr with rfl|rfl|rfl|rfl
  · exact ok_certified_lane_1 k hk
  · exact ok_certified_lane_5 k hk
  · exact ok_certified_lane_7 k hk
  · exact ok_certified_lane_11 k hk

end A287299ChebyReflection
end

section
namespace A287299ChebyReflection
open A287299TaggedTwelve
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kernel_global_certificate {r : ℕ} (hr : r∈units12) (k : ℕ) :
    kernelInt r k ≤ (if r=1 then den else 0)+6048+(if 260< k then 181150200000 else 0) := by
  rw [kernelInt_period_residue,kernelInt_cast_nat hr]
  have C := certified_weight hr (Nat.mod_lt k (by decide : 0< 60480))
  by_cases hk : k≤ 260
  · have H : k< 60480 := by omega
    rw [Nat.mod_eq_of_lt H,if_pos hk] at C
    rw [Nat.mod_eq_of_lt H,if_neg (by omega : ¬260< k),add_zero]
    exact C
  · rw [if_pos (by omega : 260< k)]
    exact C.trans (by split_ifs <;> omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem log_274k_lt : Real.log (274000:ℝ)< (63:ℝ)/5 := by
  have H := (log_enclosure (n:=274000) (by decide)).2
  have R : logUpper 274000< (63:ℚ)/5 := by decide +kernel
  have R' := Rat.cast_lt (K:=ℝ).mpr R
  norm_num at R' ⊢
  exact H.trans_lt R'

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem log_71m_lt : Real.log (71680000:ℝ)< 20 := by
  have H := (log_enclosure (n:=71680000) (by decide)).2
  have R : logUpper 71680000< (20:ℚ) := by decide +kernel
  have R' := Rat.cast_lt (K:=ℝ).mpr R
  norm_num at R' ⊢
  exact H.trans_lt R'

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exp_two_lt_274k : Real.exp 2< (274000:ℝ) := by
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  have H : Real.exp 1< 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have J := mul_pos (show 0< 3-Real.exp 1 by linarith) (show 0< 3+Real.exp 1 by positivity)
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem psi_le_1435 {y : ℝ} (hy : (274000:ℝ)≤ y) :
    Chebyshev.psi y≤ ((287:ℝ)/200)*y := by
  have hy0 : 0< y := by linarith
  have H := Real.log_div_sqrt_antitoneOn exp_two_lt_274k.le (exp_two_lt_274k.le.trans hy) hy
  change Real.log y/Real.sqrt y≤ Real.log (274000:ℝ)/Real.sqrt (274000:ℝ) at H
  have hS : 523≤ Real.sqrt (274000:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have J : Real.log y/Real.sqrt y≤ ((63:ℝ)/5)/523 := by
    refine H.trans ?_
    have P := div_le_div_of_nonneg_right log_274k_lt.le (by positivity : 0≤ Real.sqrt (274000:ℝ))
    exact P.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hS)
  have yS := Real.sqrt_pos_of_pos hy0
  have yE := (div_le_iff₀ yS).mp J
  have yF := mul_le_mul_of_nonneg_left yE (show 0≤ 2*Real.sqrt y by positivity)
  have ySq := Real.sq_sqrt hy0.le
  have hPow : 2*Real.sqrt y*Real.log y≤ ((126:ℝ)/(5*523))*y := by nlinarith
  have h4 : Real.log 4 < (13863:ℝ)/10000 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hMain := mul_le_mul_of_nonneg_right h4.le hy0.le
  have hpsi := Chebyshev.psi_le (x:=y) (by linarith)
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem approximation_error_envelope {X : ℕ} (hx : 71680000≤ X) :
    3*Real.log ((X:ℝ)+1)+1≤ (64/(71680000:ℝ))*(X:ℝ) := by
  have hxR : (71680000:ℝ)≤ X := by exact_mod_cast hx
  have X1 : (1:ℝ)≤ X := by linarith
  have X0 : (0:ℝ)< X := by linarith
  have e1 : Real.exp 1≤ (71680000:ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have J := Real.log_div_self_antitoneOn e1 (e1.trans hxR) hxR
  change Real.log X/(X:ℝ)≤ Real.log (71680000:ℝ)/(71680000:ℝ) at J
  have H := (div_le_iff₀ X0).mp
    (J.trans (div_le_div_of_nonneg_right log_71m_lt.le (by norm_num : (0:ℝ)≤ 71680000)))
  have F := Real.log_le_sub_one_of_pos (show 0< ((X:ℝ)+1)/(X:ℝ) by positivity)
  rw [Real.log_div (by positivity) X0.ne',add_div,div_self X0.ne'] at F
  have P : (1:ℝ)/(X:ℝ)≤ 1 := (div_le_iff₀ X0).mpr (by simpa using X1)
  have K : (1:ℝ)≤ (X:ℝ)/71680000 := (le_div_iff₀ (by norm_num : (0:ℝ)< 71680000)).mpr (by simpa using hxR)
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem psi_lane8305_unconditional {X a : ℕ} (hx : 71680000≤ X) (ha : a∈units12) :
    ((1661:ℝ)/2000)*(X:ℝ)/4≤ psiAP12 X a := by
  have X0 : (0:ℝ)≤ X := by positivity
  have hL := weightedLog_lower_of_approx (X:=X) (by omega) ha
  have hU := weighted_log_upper_of_kernel (X:=X) ha (fun _ hr k => kernel_global_certificate hr k)
  have main := mul_le_mul_of_nonneg_left logLead_lower X0
  have D0 : (0:ℝ)≤ 43*(den:ℝ) := by norm_num [den]
  have err := mul_le_mul_of_nonneg_left (approximation_error_envelope hx) D0
  have xSmall : 274000≤ X/261 := (Nat.le_div_iff_mul_le (by decide : 0< 261)).mpr (by omega)
  have p1 := psi_le_1435 (y:=(X:ℝ)) (by exact_mod_cast (show 274000≤ X by omega))
  have p2 := psi_le_1435 (y:=((X/261:ℕ):ℝ)) (by exact_mod_cast xSmall)
  have p2scale : ((X/261:ℕ):ℝ)≤ (X:ℝ)/261 := by
    have H := Nat.div_mul_le_self X 261
    have HR : ((X/261:ℕ):ℝ)*261≤ (X:ℝ) := by exact_mod_cast H
    exact (le_div_iff₀ (by norm_num : (0:ℝ)< 261)).mpr HR
  have P := p2.trans (mul_le_mul_of_nonneg_left p2scale (by norm_num : (0:ℝ)≤ 287/200))
  norm_num [den] at hL hU main err p1 P
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem prime_power_loss_0043 {x : ℕ} (hx : 71680000≤ x) :
    2*Real.sqrt x*Real.log x ≤ ((43:ℝ)/10000)*(x:ℝ) := by
  have hxR : (71680000:ℝ)≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ)< x := by linarith
  have hE : Real.exp 2 ≤ (71680000:ℝ) := exp_two_lt_274k.le.trans (by norm_num)
  have H := Real.log_div_sqrt_antitoneOn hE (hE.trans hxR) hxR
  change Real.log x/Real.sqrt x≤ Real.log (71680000:ℝ)/Real.sqrt (71680000:ℝ) at H
  have hS : 8466≤ Real.sqrt (71680000:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hLog : Real.log (71680000:ℝ)< (91:ℝ)/5 := by
    have H := (log_enclosure (n:=71680000) (by decide)).2
    have R : logUpper 71680000< (91:ℚ)/5 := by decide +kernel
    have R' := Rat.cast_lt (K:=ℝ).mpr R
    norm_num at R' ⊢
    exact H.trans_lt R'
  have J : Real.log x/Real.sqrt x≤ ((91:ℝ)/5)/8466 := by
    refine H.trans ?_
    have P := div_le_div_of_nonneg_right hLog.le (by positivity : 0≤ Real.sqrt (71680000:ℝ))
    exact P.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hS)
  have xS := Real.sqrt_pos_of_pos hx0
  have xE := (div_le_iff₀ xS).mp J
  have xF := mul_le_mul_of_nonneg_left xE (show 0≤ 2*Real.sqrt x by positivity)
  have xSq := Real.sq_sqrt hx0.le
  nlinarith only [xF,xSq,hxR]

open A287299AnalyticAP in
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem elementary_effective_813 : EffectiveMod12Lower813 := by
  intro x a hx ha
  have haU : a∈units12 := by rcases ha with rfl|rfl <;> decide
  have hM := psi_lane8305_unconditional hx haU
  have hxR : (71680000:ℝ)≤ x := by exact_mod_cast hx
  have X : (1:ℝ)< x := by linarith
  have H := (psiAP12_sub_thetaAP_le_total x a).trans
    ((Chebyshev.psi_sub_theta_le (x:=(x:ℝ)) X.le).trans (prime_power_loss_0043 hx))
  have hT := thetaAP_le_log_count (x:=x) (a:=a)
  have hl : 0< Real.log x := Real.log_pos X
  rw [scale12_formula,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem elementary_tagged_leaf_3_and_4_low :
    OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H3 ∧ OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H4 :=
  ⟨h3_from_813 elementary_effective_813,h4_from_813 elementary_effective_813⟩

end A287299ChebyReflection
end

theorem OMA.solution : OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H3 :=
  A287299ChebyReflection.elementary_tagged_leaf_3_and_4_low.1
