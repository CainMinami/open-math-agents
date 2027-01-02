import OMAStatements.S_oeis_a356508
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination
open OMA.S_oeis_a356508 PowerSeries PowerSeries.WithPiTopology Finset Filter
open scoped PowerSeries.WithPiTopology
noncomputable section

abbrev R := PowerSeries ℤ
abbrev S := PowerSeries (ZMod 2)
def red := PowerSeries.map (Int.castRingHom (ZMod 2))
def P (f : R) := ∏' n : ℕ, (1+X^(n+1)*f)
lemma prodP (f : R) : HasProd (fun n : ℕ => 1+X^(n+1)*f) (P f) := by
  apply Multipliable.hasProd
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => eventually_atTop.mpr ⟨n,?_⟩
  intro m hm
  apply lt_of_lt_of_le _ (le_order_mul _ _)
  rw [order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hm) le_self_add

lemma unitP (f : R) : IsUnit (P f) := by
  apply isUnit_iff_constantCoeff.mpr
  have p := (prodP f).map constantCoeff (continuous_constantCoeff ℤ)
  rw [show constantCoeff (P f) = 1 from p.unique (hasProd_one.congr_fun (by intro i; simp))]
  exact isUnit_one

-- Past the coefficient being read each additional factor acts as 1.
lemma keep (u v : R) {r n : ℕ} (h : r<n) :
    coeff r (u*(1+X^n*v)) = coeff r u := by
  rw [mul_add,mul_one,mul_left_comm,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]

lemma full (A : R) (h : ∀ r : ℕ, (if r=0 then (2:ℤ) else 0) =
    coeff r (∏ n ∈ Icc 1 (r+1), (1+X^n*A)*(1+X^(n-1)*Ring.inverse A))) :
    P A * ((1+Ring.inverse A)*P (Ring.inverse A)) = 2 := by
  let B := Ring.inverse A
  have b : HasProd (fun n : ℕ => 1+X^n*B) ((1+B)*P B) := by
    simpa only [pow_zero,one_mul] using
      (HasProd.zero_mul (f:=fun n : ℕ => 1+X^n*B) (prodP B))
  apply tendsto_nhds_unique ((prodP A).mul b).tendsto_prod_nat
  rw [tendsto_iff_coeff_tendsto]
  intro r
  apply tendsto_atTop_of_eventually_const (i₀:=r+1)
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    have e := h r
    rw [← Ico_add_one_right_eq_Icc,prod_Ico_eq_prod_range] at e
    simp only [Nat.add_comm 1,Nat.add_sub_cancel] at e
    rw [show (2:R)=C 2 from rfl,coeff_C]
    exact e.symm
  | succ m hm ih =>
    rw [prod_range_succ,← mul_assoc,keep _ _ (by omega),keep _ _ (by omega),ih]

def G := Nat.Partition.genFun (fun _ _ => (1:ZMod 2))
lemma two : (2:S)=0 := by
  rw [show (2:S)=C 2 from rfl,show (2:ZMod 2)=0 by decide,map_zero]

-- Each reduced factor cancels one of the geometric series in
-- the partition generating function.
lemma cancel (A : R) (h : red A=1) : red (P A)*G=1 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have cr : Continuous red := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt,tendsto_iff_coeff_tendsto]
    intro i
    exact ((continuous_of_discreteTopology (f:=Int.castRingHom (ZMod 2))).comp
      (continuous_coeff ℤ i)).tendsto _
  have p := ((prodP A).map red cr).mul (Nat.Partition.hasProd_genFun (fun _ _ => (1:ZMod 2)))
  refine p.unique (hasProd_one.congr_fun fun i => ?_)
  have s := summable_pow_of_constantCoeff_eq_zero (by simp : constantCoeff ((X:S)^(i+1))=0)
  have e := s.one_sub_mul_tsum_pow
  rw [s.tsum_eq_zero_add,pow_zero] at e
  have a : (1:S)+X^(i+1) = 1-X^(i+1) := by linear_combination X^(i+1)*two
  have hx : red X = X := map_X _
  simp only [Function.comp_apply,map_add,map_one,map_mul,map_pow,hx,h,mul_one,a,one_smul,pow_mul]
  exact e

theorem OMA.solution : type_of% @OMA.S_oeis_a356508.main := by
  intro A z h
  let B := Ring.inverse A
  have u : A*B=1 := Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by simp [z]))
  let Y := P A * P B
  have i : Y*Ring.inverse Y=1 := Ring.mul_inverse_cancel _ ((unitP A).mul (unitP B))
  let T := A*Ring.inverse Y
  -- Multiplication by A removes the exceptional constant factor.
  have t : A+1 = 2*T := by
    have e : (A+1)*Y=2*A := by
      unfold Y
      linear_combination A*(full A h) - (P A*P B)*u
    unfold T
    linear_combination Ring.inverse Y*e - (A+1)*i
  have a : red A=1 := by
    have v := congrArg red t
    rw [map_add,map_one,map_mul,map_ofNat,two,zero_mul] at v
    linear_combination v-two
  have b : red B=1 := by simpa [a] using congrArg red u
  have q : red T = expand 2 (by decide) G := by
    have p : red Y*G^2=1 := by
      rw [show red Y=red (P A)*red (P B) from map_mul _ _ _,pow_two,mul_mul_mul_comm,
        cancel A a,cancel B b,one_mul]
    have d : red Y*red (Ring.inverse Y)=1 := by rw [← map_mul,i,map_one]
    have f := MvPowerSeries.map_frobenius_expand (R:=ZMod 2) (f:=G) 2 (by decide)
    rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at f
    unfold T
    rw [map_mul,a,one_mul,left_inv_eq_right_inv ((mul_comm _ _).trans d) p]
    exact f.symm
  have e (r) (hr : 0<r) : coeff r A=2*coeff r T := by
    have s := congrArg (coeff r) t
    rwa [map_add,coeff_one,if_neg (by omega),add_zero,show (2:R)=C 2 from rfl,coeff_C_mul] at s
  constructor
  · intro k hk
    have v : (↑(coeff (2*k) T):ZMod 2)=↑(Fintype.card (Nat.Partition k)) := by
      change coeff (2*k) (red T) = _
      rw [q,coeff_expand_mul]
      simp [G,Finsupp.prod]
    have m := (ZMod.intCast_eq_intCast_iff' (coeff (2*k) T) (Fintype.card (Nat.Partition k)) 2).mp
      (by simpa only [Int.cast_natCast] using v)
    rw [e _ (by omega)]
    simp only [Nat.odd_iff]
    split <;> omega
  intro k
  have v : (↑(coeff (2*k+1) T):ZMod 2)=0 := by
    change coeff (2*k+1) (red T)=0
    rw [q,coeff_expand_of_not_dvd (h:=by omega)]
  have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp v
  rw [e _ (by omega)]
  omega
