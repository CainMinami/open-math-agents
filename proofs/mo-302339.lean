import OMAStatements.S_mo_302339
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order

/-!
# Analytic and algebraic part of the SO(5) torus integral certificate
A finite recurrence of order 198 is proved for the exact coefficients
above degree 198. The first 199 coefficients are checked by projection
onto all 420 directions over the field with 419 elements. The 108
direction packets are checked separately by the Lean kernel.
 No assumption of rationality, degree, symmetry of the
numerator, or prior agreement of the Hilbert series prefix is used.
-/

namespace OMA.S_mo_302339

section
-- SO5Array
namespace SO5Array
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem dg (w : Pt) (f : Tab) : diff w (geo w f) = f := by
 funext n x; cases n <;> simp [diff, geo]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem gd (w : Pt) (f : Tab) : geo w (diff w f) = f := by
 funext n x
 induction n generalizing x with
 | zero => rfl
 | succ n ih => rw [geo, ih, diff]; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem dc (u v : Pt) (f : Tab) : diff u (diff v f) = diff v (diff u f) := by
 funext n x
 have e : minus (minus x u) v = minus (minus x v) u := by
   unfold minus; apply Prod.ext <;> simp only <;> omega
 match n with
 | 0 => rfl
 | 1 => simp only [diff]; omega
 | k+2 => simp only [diff, e]; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem gc (u v : Pt) (f : Tab) : geo u (geo v f) = geo v (geo u f) := by
 have inj (w : Pt) : Function.Injective (diff w) := by
   intro a b h
   simpa only [gd] using congrArg (geo w) h
 apply inj v
 apply inj u
 rw [dg, dg, dc, dg, dg]
def series : List Pt → Tab
 | [] => one
 | w::ws => geo w (series ws)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem exactForward (l : List Pt) (f : Tab) :
    den l f = one ↔ f = series l := by
 induction l generalizing f with
 | nil => rfl
 | cons w l ih =>
   rw [den, ih, series]
   constructor
   · intro h; simpa only [gd] using congrArg (geo w) h
   · intro h; rw [h,dg]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem permute {l r : List Pt} (h : l.Perm r) : series l = series r := by
 induction h with
 | nil => rfl
 | cons x h ih => simp only [series,ih]
 | swap u v l => simp only [series]; apply gc
 | trans h k ih ik => exact ih.trans ik
def pull (s : Pt → Pt) (f : Tab) : Tab := fun n x => f n (s x)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem symmetry (s : Pt → Pt)
    (lin : ∀ x w, s (minus x (s w)) = minus (s x) w)
    (fix : ∀ x, s x = (0,0) ↔ x = (0,0))
    (sym : (weights.map s).Perm weights) :
    pull s (series weights) = series weights := by
 have aux (w : Pt) (f : Tab) : pull s (geo w f) = geo (s w) (pull s f) := by
   funext n x; unfold pull
   induction n generalizing x with
   | zero => rfl
   | succ n ih =>
     rw [geo,geo,← ih,lin]
 have all (l : List Pt) : pull s (series l) = series (l.map s) := by
   induction l with
   | nil =>
     funext n x; cases n <;> simp [pull,series,one,fix]
   | cons w l ih => simp only [List.map, series, aux, ih]
 exact (all weights).trans (permute sym)
def P := series weights
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem signs (n : Nat) (p : Pt) :
    P n (X p) = P n p ∧ P n (Y p) = P n p ∧ P n (S p) = P n p := by
 have aux (s : Pt → Pt) (a : ∀ x w, s (minus x (s w)) = minus (s x) w)
     (b : ∀ x, s x = (0,0) ↔ x = (0,0)) (c : (weights.map s).Perm weights) :
     P n (s p) = P n p := congrFun (congrFun (symmetry s a b c) n) p
 refine ⟨aux X ?_ ?_ ?_, aux Y ?_ ?_ ?_, aux S ?_ ?_ ?_⟩
 all_goals first
   | apply List.isPerm_iff.mp; decide
   | intro x w; simp [X,Y,S,minus] <;> omega
   | intro x; simp [X,Y,S, Prod.ext_iff, and_comm]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chamber (n : Nat) (p : Pt) : P n (canonical p) = P n p := by
 have aux (a b : Int) : P n (a.natAbs, b.natAbs) = P n (a,b) := by
   have h₁ : P n (a.natAbs, b) = P n (a,b) := by
     by_cases e : 0 ≤ a
     · rw [Int.natAbs_of_nonneg e]
     · have e' : (a.natAbs:Int) = -a := by omega
       rw [e']; exact (signs n (a,b)).1
   by_cases e : 0 ≤ b
   · rw [Int.natAbs_of_nonneg e,h₁]
   · have e' : (b.natAbs:Int) = -b := by omega
     rw [e']; exact ((signs n (a.natAbs,b)).2.1).trans h₁
 unfold canonical; dsimp only
 split
 · exact aux _ _
 · exact ((signs n (p.1.natAbs,p.2.natAbs)).2.2).trans (aux _ _)
def weyl (F : Pt → Int) :=
  timesRoot (1,0) (timesRoot (0,1) (timesRoot (1,1) (timesRoot (1,-1) F))) (0,0)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem seven (n : Nat) : weyl (P n) = folded (P n) := by
 have e : P n = fun p => P n (canonical p) := funext fun p => (chamber n p).symm
 conv => lhs; rw [e]
 simp only [weyl,timesRoot,folded,plus]
 have h0 : ((0:Int).natAbs:Int)=0 := rfl
 have h1 : ((1:Int).natAbs:Int)=1 := rfl
 have h2 : ((2:Int).natAbs:Int)=2 := rfl
 have h3 : ((3:Int).natAbs:Int)=3 := rfl
 simp +decide only [canonical, Int.reduceAdd, Int.reduceNeg, Int.natAbs_neg, h0,h1,h2,h3, ite_true, ite_false]
 omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem start : folded (P 0) = 1 := by decide
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem linear : folded (P 1) = 0 := by decide
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem quadratic : folded (P 2) = 1 := by decide
end SO5Array
end


section
-- SO5Haar
open MeasureTheory
open scoped Real
noncomputable section
namespace SO5Haar
open SO5Array
instance : IsProbabilityMeasure μ :=
  ⟨Measure.haarMeasure_self (K₀ := allT)⟩
instance : μ.IsHaarMeasure := by unfold μ; infer_instance
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem contχ (p : Weight) : Continuous (χ p) := by
  unfold χ
  have h : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact (h.comp ((continuous_zpow p.1).comp continuous_fst)).mul
    (h.comp ((continuous_zpow p.2).comp continuous_snd))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem intχ (p : Weight) : Integrable (χ p) μ :=
  (contχ p).integrable_of_hasCompactSupport (.of_compactSpace _)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem χmul (p : Weight) (x y : T2) : χ p (x*y) = χ p x * χ p y := by
  simp only [χ, Prod.fst_mul, Prod.snd_mul, mul_zpow, Circle.coe_mul]; ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem χadd (p q : Weight) (z : T2) : χ (p+q) z = χ p z * χ q z := by
  simp only [χ, Prod.fst_add, Prod.snd_add, zpow_add, Circle.coe_mul]
  ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
@[simp] theorem χzero (z : T2) : χ (0 : Weight) z = 1 := by
  change χ (0,0) z = 1
  simp [χ]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem anti {m : ℤ} (hm : m ≠ 0) :
    (↑(Circle.exp (π / m) ^ m) : ℂ) = -1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hm', Circle.coe_exp, Complex.exp_pi_mul_I]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem character_average (p : Weight) :
    ∫ z, χ p z ∂μ = if p = 0 then 1 else 0 := by
  rcases p with ⟨x,y⟩
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst x y
      simp [χ]
    · have h : (0,y) ≠ (0 : Weight) := fun he => hy (congrArg Prod.snd he)
      subst x
      rw [if_neg h]
      apply integral_eq_zero_of_mul_left_eq_neg (g := ((1,Circle.exp (π / y)) : T2))
      intro z
      rw [χmul]
      have hχ : χ (0,y) (1,Circle.exp (π / y)) = -1 := by
        simp only [χ, zpow_zero, Circle.coe_one, one_mul, anti hy]
      rw [hχ, neg_one_mul]
  · have h : (x,y) ≠ (0 : Weight) := fun he => hx (congrArg Prod.fst he)
    rw [if_neg h]
    apply integral_eq_zero_of_mul_left_eq_neg (g := ((Circle.exp (π / x),1) : T2))
    intro z
    rw [χmul]
    have hχ : χ (x,y) (Circle.exp (π / x),1) = -1 := by
      simp only [χ, one_zpow, Circle.coe_one, mul_one, anti hx]
    rw [hχ, neg_one_mul]
def fourier (f : T2 → ℂ) (p : Pt) : ℂ := ∫ z, χ (-p) z * f z ∂μ
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem integ {f : T2 → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fourier_plus {f g : T2 → ℂ} (hf : Continuous f) (hg : Continuous g) (p : Pt) :
    fourier (fun z => f z + g z) p = fourier f p + fourier g p := by
  simp only [fourier, mul_add]
  exact integral_add (integ ((contχ _).mul hf)) (integ ((contχ _).mul hg))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fourier_minus {f g : T2 → ℂ} (hf : Continuous f) (hg : Continuous g) (p : Pt) :
    fourier (fun z => f z - g z) p = fourier f p - fourier g p := by
  simp only [fourier, mul_sub]
  exact integral_sub (integ ((contχ _).mul hf)) (integ ((contχ _).mul hg))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem shifted (w : Pt) (f : T2 → ℂ) (p : Pt) :
    fourier (fun z => χ w z * f z) p = fourier f (minus p w) := by
  have e : -minus p w = -p + w := by
    ext <;> simp [minus] <;> omega
  simp only [fourier, e, χadd, mul_assoc]
def root (w : Pt) (f : T2 → ℂ) (z : T2) : ℂ := (1 - χ (-w) z) * f z
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem contRoot (w : Pt) {f : T2 → ℂ} (hf : Continuous f) : Continuous (root w f) :=
  (continuous_const.sub (contχ _)).mul hf
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rooted (w : Pt) {f : T2 → ℂ} {F : Pt → ℤ} (hf : Continuous f)
    (he : ∀ p, fourier f p = (F p : ℂ)) (p : Pt) :
    fourier (root w f) p = (timesRoot w F p : ℂ) := by
  have e : minus p (-w) = plus p w := by ext <;> simp [minus, plus]
  have hr : root w f = fun z => f z - χ (-w) z * f z := by
    funext z; simp only [root, sub_mul, one_mul]
  rw [hr]
  rw [fourier_minus (g := fun z => χ (-w) z * f z) hf ((contχ (-w)).mul hf), shifted, he, he, e, timesRoot, Int.cast_sub]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem gen_step (w : Pt) (l : List Pt) (z : T2) :
    (1 - PowerSeries.X * PowerSeries.C (χ w z)) * gen (w::l) z = gen l z := by
  unfold gen
  rw [List.map_cons, List.prod_cons, ← mul_assoc, PowerSeries.mul_inv_cancel, one_mul]
  simp
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem slice_zero (w : Pt) (l : List Pt) : slice (w::l) 0 = slice l 0 := by
  funext z
  have h := congrArg (PowerSeries.coeff 0) (gen_step w l z)
  simpa only [slice, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_zero_X_mul,
    sub_zero] using h
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem slice_succ (w : Pt) (l : List Pt) (n : ℕ) :
    slice (w::l) (n+1) = fun z => slice l (n+1) z + χ w z * slice (w::l) n z := by
  funext z
  have h := congrArg (PowerSeries.coeff (n+1)) (gen_step w l z)
  simpa only [slice, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, sub_eq_iff_eq_add] using h
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem slice_continuous (l : List Pt) (n : ℕ) : Continuous (slice l n) := by
  induction l generalizing n with
  | nil =>
    change Continuous (fun _ : T2 => PowerSeries.coeff n (1 : PowerSeries ℂ))
    exact continuous_const
  | cons w l ih =>
    induction n with
    | zero => rw [slice_zero]; exact ih _
    | succ n i => rw [slice_succ]; exact (ih _).add ((contχ _).mul i)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem slice_coeff (l : List Pt) (n : ℕ) (p : Pt) :
    fourier (slice l n) p = (series l n p : ℂ) := by
  induction l generalizing n p with
  | nil =>
    cases n with
    | zero =>
      simp only [fourier, slice, gen, List.map_nil, List.prod_nil,
        PowerSeries.coeff_zero_one, mul_one, character_average, series, SO5Array.one]
      rw [show ((0,0) : Pt) = 0 from rfl]
      simp
    | succ n =>
      simp [fourier, slice, gen, PowerSeries.coeff_one, series, SO5Array.one]
  | cons w l ih =>
    induction n generalizing p with
    | zero => rw [slice_zero, ih, series, geo]
    | succ n i =>
      rw [slice_succ, fourier_plus (g := fun z => χ w z * slice (w::l) n z) (slice_continuous _ _) ((contχ w).mul (slice_continuous _ _)),
        shifted, ih, i, series, geo, Int.cast_add]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem torus_all (l : List Pt) (n : ℕ) :
    ∫ z, D z * slice l n z ∂μ = (weyl (series l n) : ℂ) := by
  have c := slice_continuous l n
  have a := rooted (1,-1) c (slice_coeff l n)
  have b := rooted (1,1) (contRoot _ c) a
  have d := rooted (0,1) (contRoot _ (contRoot _ c)) b
  have e := rooted (1,0) (contRoot _ (contRoot _ (contRoot _ c))) d (0,0)
  change fourier _ 0 = _ at e
  simpa only [fourier, neg_zero, χzero, one_mul, root, D, mul_assoc, weyl] using e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem b2_all_degrees (n : ℕ) :
    ∫ z, D z * PowerSeries.coeff n (gen weights z) ∂μ = (folded (P n) : ℂ) := by
  rw [← seven]
  exact torus_all weights n
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem integrable_slices (l : List Pt) (n : ℕ) :
    Integrable (fun z => D z * slice l n z) μ := by
  apply integ
  have hf (p : Pt) : Continuous (fun z => 1 - χ (-p) z) :=
    continuous_const.sub (contχ _)
  exact ((((hf (1,0)).mul (hf (0,1))).mul (hf (1,1))).mul (hf (1,-1))).mul
    (slice_continuous l n)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem integral_checks :
    (∫ z, D z * slice weights 0 z ∂μ) = 1 ∧
    (∫ z, D z * slice weights 1 z ∂μ) = 0 ∧
    (∫ z, D z * slice weights 2 z ∂μ) = 1 := by
  simp only [slice, b2_all_degrees, start, linear, quadratic, Int.cast_one, Int.cast_zero,
    and_self]
end SO5Haar
end
end


section
-- SO5Bound
open SO5Array
namespace SO5Bound
local instance (priority := high) : BEq Pt := @instBEqOfDecidableEq Pt inferInstance
abbrev Seq := Nat → Int
def row (A : List Pt) (p : Pt) : Seq := fun n => series A n p
def wt : List Pt → Pt
  | [] => (0,0)
  | w::v => plus w (wt v)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem wt_perm {l r : List Pt} (h : l.Perm r) : wt l = wt r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [wt,ih]
  | swap => apply Prod.ext <;> simp only [wt,plus] <;> omega
  | trans _ _ e f => exact e.trans f
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem wt_append (l r : List Pt) : wt (l++r) = plus (wt l) (wt r) := by
  induction l with
  | nil => simp [wt,plus]
  | cons w l ih =>
    apply Prod.ext <;> simp only [List.cons_append,wt,ih,plus] <;> omega
def Circuit (A r : List Pt) : Prop :=
  r ⊆ A ∧ 0 < r.length ∧ wt r = (0,0)
def Van (a : Seq) : Prop := ∃ N, ∀ n > N, a n = 0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem witness (A : List Pt) (n : Nat) (p : Pt) (h : row A p n ≠ 0) :
    ∃ r : List Pt, r ⊆ A ∧ r.length = n ∧ wt r = p := by
  induction A generalizing n p with
  | nil =>
    cases n with
    | zero =>
      change (if p = (0,0) then (1:Int) else 0) ≠ 0 at h
      split at h
      · rename_i he; exact ⟨[],fun _ hh => hh,rfl,he.symm⟩
      · contradiction
    | succ => exact False.elim (h rfl)
  | cons w A ih =>
    induction n generalizing p with
    | zero =>
      obtain ⟨v,hv,hl,hw⟩ := ih 0 p h
      exact ⟨v,List.subset_cons_of_subset w hv,hl,hw⟩
    | succ n ih' =>
      by_cases h₁ : row A p (n+1) ≠ 0
      · obtain ⟨v,hv,hl,hw⟩ := ih _ _ h₁
        exact ⟨v,List.subset_cons_of_subset w hv,hl,hw⟩
      · push Not at h₁
        change row A p (n+1) + row (w::A) (minus p w) n ≠ 0 at h
        rw [h₁,Int.zero_add] at h
        obtain ⟨v,hv,hl,hw⟩ := ih' _ h
        refine ⟨w::v,?_,by simp [hl],?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|hs
          · exact List.mem_cons_self
          · exact hv hs
        · apply Prod.ext <;> simp only [wt,hw,plus,minus] <;> omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem noCircuit {A : List Pt} (hc : ¬ ∃ r, Circuit A r) (p : Pt) :
    Van (row A p) := by
  let S := {n : Nat | row A p n ≠ 0}
  by_cases hs : S.Finite
  · obtain ⟨N,hN⟩ := hs.bddAbove
    exact ⟨N,fun n hn => Classical.byContradiction (fun h => hn.not_ge (hN (show n ∈ S from h)))⟩
  let g := Set.Infinite.natEmbedding S hs
  choose v va vl vw using fun n : Nat => witness A _ p (g n).property
  obtain ⟨i,j,ij,hc'⟩ := wellQuasiOrdered_le (fun n (w : {w : Pt // w ∈ A}) => (v n).count w.val)
  have hsub : (v i).Subperm (v j) := by
    apply List.subperm_iff_count.mpr
    intro w
    by_cases hw : w ∈ A
    · exact hc' ⟨w,hw⟩
    · rw [List.count_eq_zero.mpr (fun h => hw (va i h))]
      exact Nat.zero_le _
  obtain ⟨u,hu,hi⟩ := List.subperm_iff.mp hsub
  obtain ⟨r,hr⟩ := hi.exists_perm_append
  have q := hu.symm.trans hr
  have neq : (g i).val ≠ (g j).val := fun h => ij.ne (g.injective (Subtype.ext h))
  have le := q.length_eq
  rw [List.length_append,vl,vl] at le
  have he := wt_perm q
  rw [wt_append,vw,vw] at he
  exact False.elim (hc ⟨r, fun w hw => va j (q.mem_iff.mpr (List.mem_append.mpr (Or.inr hw))),
    by omega,by simp only [Prod.ext_iff,plus] at he ⊢; omega⟩)
def delta (k : Nat) (a : Seq) : Seq := fun n => a (n+k) - a n
def sh (k : Nat) (a : Seq) : Seq := fun n => a (n+k)
def chain : List Nat → Seq → Seq
  | [], f => f
  | k::q, f => delta k (chain q f)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem vanAdd {a b : Seq} (ha : Van a) (hb : Van b) : Van (fun n => a n + b n) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨max u v,fun n hn => by dsimp only; rw [hu n (by omega),hv n (by omega),Int.zero_add]⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem vanDelta {f : Seq} (h : Van f) (k : Nat) : Van (delta k f) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun n hn => by rw [delta,hu _ (by omega),hu _ hn,Int.sub_self]⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem vanChain {f : Seq} (h : Van f) (q : List Nat) : Van (chain q f) := by
  induction q with
  | nil => exact h
  | cons k q ih => exact vanDelta ih k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_append (q r : List Nat) (f : Seq) :
    chain (q++r) f = chain q (chain r f) := by
  induction q with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,chain,chain,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem delta_comm (k m : Nat) (f : Seq) : delta k (delta m f) = delta m (delta k f) := by
  funext n
  simp only [delta, Nat.add_right_comm n k m]
  omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem delta_chain (k : Nat) (q : List Nat) (f : Seq) :
    delta k (chain q f) = chain q (delta k f) := by
  induction q with
  | nil => rfl
  | cons m q ih => rw [chain,chain,delta_comm,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_comm (q r : List Nat) (f : Seq) : chain q (chain r f) = chain r (chain q f) := by
  induction q with
  | nil => rfl
  | cons m q ih => rw [chain,chain,ih,delta_chain]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_add (q : List Nat) (a b : Seq) :
    chain q (fun n => a n + b n) = fun n => chain q a n + chain q b n := by
  induction q with
  | nil => rfl
  | cons k q ih =>
    funext n
    simp only [chain,ih,delta]; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_neg (q : List Nat) (a : Seq) :
    chain q (fun n => - a n) = fun n => - chain q a n := by
  induction q with
  | nil => rfl
  | cons k q ih =>
    funext n
    simp only [chain,ih,delta]; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_sh (q : List Nat) (k : Nat) (a : Seq) :
    chain q (sh k a) = sh k (chain q a) := by
  induction q with
  | nil => rfl
  | cons m q ih =>
    funext n
    simp only [chain,ih,delta,sh,Nat.add_right_comm n m k]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem vanMultiple {f : Seq} {k : Nat} (h : Van (delta k f)) (m : Nat) :
    Van (delta (k*m) f) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun n hn => ?_⟩
  induction m with
  | zero => simp [delta]
  | succ m ih =>
    have h' := hu (n+k*m) (by omega)
    simp only [delta,Nat.mul_succ,← Nat.add_assoc] at h' ih ⊢
    omega
def reps (k e : Nat) := List.replicate e k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rep_succ (k e : Nat) : reps k (e+1) = k::reps k e := List.replicate_succ
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem vanReps {e k : Nat} {f : Seq} (h : Van (chain (reps k e) f)) (m : Nat) :
    Van (chain (reps (k*m) e) f) := by
  induction e generalizing f with
  | zero => exact h
  | succ e ih =>
    rw [rep_succ,chain,delta_chain] at h
    rw [rep_succ,chain]
    apply vanMultiple
    rw [delta_chain]
    exact ih h
def Good (d e : Nat) (f : Seq) : Prop :=
  ∃ L : Nat, 0 < L ∧ ∃ q : List Nat, (∀ j ∈ q, 0 < j ∧ ¬ d ∣ j) ∧
    Van (chain (reps L e) (chain q f))
variable {d e : Nat} {a b : Seq}
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem vanGood (ha : Van a) : Good d e a :=
  ⟨1,by decide,[],by simp,vanChain ha _⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem addGood (ha : Good d e a) (hb : Good d e b) : Good d e (fun n => a n + b n) := by
  obtain ⟨L,l,q,hq,pa⟩ := ha
  obtain ⟨M,m,r,hr,pb⟩ := hb
  refine ⟨L*M,Nat.mul_pos l m,q++r,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hq j h
    · exact hr j h
  · rw [chain_add,chain_add]
    apply vanAdd
    · rw [chain_append,chain_comm q r,chain_comm _ r]
      exact vanChain (vanReps pa M) r
    · rw [chain_append,chain_comm _ q,Nat.mul_comm]
      exact vanChain (vanReps pb L) q
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem negGood (ha : Good d e a) : Good d e (fun n => -a n) := by
  obtain ⟨L,l,q,hq,pa⟩ := ha
  refine ⟨L,l,q,hq,?_⟩
  rw [chain_neg,chain_neg]
  obtain ⟨N,hN⟩ := pa
  exact ⟨N,fun n hn => by dsimp only; rw [hN _ hn,Int.neg_zero]⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem subGood (ha : Good d e a) (hb : Good d e b) : Good d e (fun n => a n - b n) := by
  simpa only [Int.sub_eq_add_neg] using addGood ha (negGood hb)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem shiftGood (ha : Good d e a) (k : Nat) : Good d e (sh k a) := by
  obtain ⟨L,l,q,hq,pa⟩ := ha
  refine ⟨L,l,q,hq,?_⟩
  rw [chain_sh,chain_sh]
  obtain ⟨N,hN⟩ := pa
  exact ⟨N,fun n hn => hN _ (by omega)⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem regular {k : Nat} (pos : 0 < k) (free : ¬ d ∣ k) (ha : Good d e (delta k a)) :
    Good d e a := by
  obtain ⟨L,l,q,hq,pa⟩ := ha
  refine ⟨L,l,k::q,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨pos,free⟩
    · exact hq j h
  · rwa [chain,delta_chain]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem charge {k : Nat} (pos : 0 < k) (ha : Good d e (delta k a)) :
    Good d (e+1) a := by
  obtain ⟨L,l,q,hq,pa⟩ := ha
  refine ⟨L*k,Nat.mul_pos l pos,q,hq,?_⟩
  rw [rep_succ,chain,show L*k=k*L from Nat.mul_comm _ _]
  apply vanMultiple
  rw [delta_chain,delta_chain,Nat.mul_comm]
  exact vanReps pa k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem peel {A : List Pt} {w : Pt} (h : w ∈ A) (p : Pt) (n : Nat) :
    row A p (n+1) = row (A.erase w) p (n+1) + row A (minus p w) n := by
  unfold row
  rw [permute (List.perm_cons_erase h)]
  rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem telescope {A r : List Pt} (h : r ⊆ A)
    (ih : ∀ w ∈ r, ∀ x, Good d e (row (A.erase w) x)) (p : Pt) :
    Good d e (fun n => row A p (n+r.length) - row A (minus p (wt r)) n) := by
  induction r generalizing p with
  | nil =>
    apply vanGood
    exact ⟨0,fun n _ => by simp [wt,minus]⟩
  | cons w r step =>
    have rest := step (fun _ hw => h (List.mem_cons_of_mem _ hw))
        (fun v hv => ih v (List.mem_cons_of_mem _ hv)) (minus p w)
    have piece := shiftGood (ih w List.mem_cons_self p) (r.length+1)
    have g : minus (minus p w) (wt r) = minus p (wt (w::r)) := by
      apply Prod.ext <;> simp only [wt,minus,plus] <;> omega
    rw [g] at rest
    convert addGood piece rest using 1
    funext n
    simp only [List.length_cons,sh,← Nat.add_assoc]
    rw [peel (h List.mem_cons_self)]
    omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem around {A r : List Pt} (h : Circuit A r)
    (ih : ∀ w ∈ r, ∀ x, Good d e (row (A.erase w) x)) (p : Pt) :
    Good d e (delta r.length (row A p)) := by
  have he : minus p (wt r) = p := by simp [h.2.2,minus]
  have hv := telescope h.1 ih p
  rwa [he] at hv
def Compatible (d : Nat) (A : List Pt) : Prop := ∀ r, Circuit A r → d ∣ r.length
def Active (A : List Pt) (w : Pt) : Prop := ∃ r, Circuit A r ∧ w ∈ r
def offset (d : Nat) : Nat := if d = 1 then 0 else if d = 2 ∨ d = 3 then 1 else 2
def Cap (d e : Nat) (A : List Pt) : Prop :=
  ∀ B : List Pt, B.Sublist A → Compatible d B → (∀ w ∈ B, Active B w) →
    0 < B.length → offset d < B.length ∧ B.length ≤ e + offset d
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem capOne (A : List Pt) : Cap 1 A.length A := by
  intro B hs _ _ hb
  exact ⟨hb,hs.length_le⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem active_mono {A B : List Pt} {w : Pt} (s : B ⊆ A) (h : Active B w) : Active A w := by
  obtain ⟨r,hr,hw⟩ := h
  exact ⟨r,⟨fun _ hu => s (hr.1 hu),hr.2⟩,hw⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem dropCap {A : List Pt} (cap : Cap d e A) (c : Compatible d A)
    {w : Pt} (h : Active A w) : 0 < e ∧ Cap d (e-1) (A.erase w) := by
  classical
  let f := fun x => decide (Active A x)
  have sub : (A.filter f).Sublist A := List.filter_sublist
  have ok : Compatible d (A.filter f) :=
    fun r hr => c r ⟨fun _ hu => sub.subset (hr.1 hu),hr.2⟩
  have act : ∀ v ∈ A.filter f, Active (A.filter f) v := by
    intro v hv
    have av : Active A v := of_decide_eq_true (List.mem_filter.mp hv).2
    obtain ⟨r,hr,rv⟩ := av
    exact ⟨r,⟨fun u hu => List.mem_filter.mpr ⟨hr.1 hu,decide_eq_true (show Active A u from ⟨r,hr,hu⟩)⟩,hr.2⟩,rv⟩
  have hw : w ∈ A := by obtain ⟨r,hr,hwr⟩ := h; exact hr.1 hwr
  have len := ((List.perm_cons_erase hw).filter f).length_eq
  rw [List.filter_cons_of_pos (show f w = true from decide_eq_true h),List.length_cons] at len
  have bound := cap _ sub ok act (by omega)
  refine ⟨by omega,?_⟩
  intro B hb cb ab nz
  refine ⟨(cap B (hb.trans List.erase_sublist) cb ab nz).1,?_⟩
  have b := (hb.filter f).length_le
  have bs : B ⊆ A := fun _ hv => List.erase_subset (hb.subset hv)
  have fi : B.filter f = B :=
    List.filter_eq_self.mpr fun v hv => decide_eq_true (active_mono bs (ab v hv))
  rw [fi] at b
  omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem local_bound (A : List Pt) (cap : Cap d e A) (p : Pt) : Good d e (row A p) := by
  suffices aux : ∀ N, ∀ B : List Pt, B.length = N → ∀ m, Cap d m B → ∀ x, Good d m (row B x) from
    aux A.length A rfl e cap p
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro B hb m cm x
    have sub {w : Pt} (hw : w ∈ B) : (B.erase w).length < N := by
      rw [List.length_erase_of_mem hw]
      have := List.length_pos_of_mem hw
      omega
    by_cases c : Compatible d B
    · by_cases existsC : ∃ r, Circuit B r
      · obtain ⟨r,hr⟩ := existsC
        obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos hr.2.1
        have pos := (dropCap cm c (show Active B v from ⟨r,hr,hv⟩)).1
        have loop : Good d (m-1) (delta r.length (row B x)) := by
          apply around hr
          intro w hw
          exact ih _ (sub (hr.1 hw)) _ rfl _ (dropCap cm c ⟨r,hr,hw⟩).2
        have g := charge hr.2.1 loop
        rwa [Nat.sub_add_cancel pos] at g
      · exact vanGood (noCircuit existsC _)
    · unfold Compatible at c
      push Not at c
      obtain ⟨r,hr,bad⟩ := c
      apply regular hr.2.1 bad
      apply around hr
      intro w hw
      exact ih _ (sub (hr.1 hw)) _ rfl _ (fun C hC => cm C (hC.trans List.erase_sublist))
def H (n : Nat) := weyl (P n)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem weyl_local (hc : Cap d e weights) : Good d e H := by
  have rr (p : Pt) := local_bound weights hc p
  have root (F : Tab) (w : Pt) (h : ∀ p, Good d e (fun n => F n p)) (p : Pt) :
      Good d e (fun n => timesRoot w (F n) p) := subGood (h p) (h (plus p w))
  exact root _ (1,0) (root _ (0,1) (root _ (1,1) (root P (1,-1) rr))) (0,0)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem unconditional : ∃ L > 0, Van (chain (reps L 35) H) := by
  obtain ⟨L,pos,q,hq,h⟩ := weyl_local (d:=1) (e:=35) (capOne weights)
  have nil : q = [] := by
    by_contra hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil q hn
    exact (hq i hi).2 (Nat.one_dvd i)
  subst q
  exact ⟨L,pos,h⟩
end SO5Bound
end


section
-- SO5Numbers
namespace SO5Audit
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
def rList : List Int := [
  1, 15, 115, 610, 2556, 9115, 28913, 83770, 225485, 570670,
  1370212, 3142704, 6922364, 14706298, 30239639, 60358895, 117236331, 222047225, 410836679, 743717865,
  1319018359, 2294636911, 3919712105, 6580768387, 10867818113, 17667469735, 28291907232, 44654614195, 69505817730, 106742655078,
  161810766385, 242215038374, 358157100692, 523315317111, 755778701502, 1079138603922, 1523730258387, 2127999437080, 2939946653043, 4018571905503,
  5435206488857, 7274574985900, 9635381010568, 12630156213527, 16384056261501, 21032233955526, 26715373774722, 33572940800199, 41733688461624, 51302993306697,
  62346651278896, 74870889266400, 88798527780722, 103941483676687, 119970131045292, 136380444654037, 152460328567015, 167257070488150, 179548438908122, 187820524612648,
  190255979652708, 184736774597578, 168865918991371, 140012703804355, 95385858090201, 32138495649472, -52492201655327, -161009009087107, -295442721947680, -457106963519224,
  -646325283895045, -862139319348310, -1102010269087535, -1361529526009958, -1634157751137383, -1911014744665338, -2180744841858069, -2429483929741200, -2640954217562935, -2796711296095107,
  -2876564528500107, -2859186241715945, -2722917446064008, -2446767943900745, -2011596888374689, -1401446481041721, -604987088018654, 382982683333003, 1560051606919719, 2914810494074404,
  4425659292383911, 6059906413128669, 7773261700190563, 9509820401329381, 11202625049281071, 12774874870691663, 14141828144430747, 15213412182120048, 15897519126119721, 16103924862955781,
  15748724815392079, 14759136412367324, 13078476195215504, 10671082580835593, 7526926127538015, 3665630504429521, -860378263565439, -5963867305032912, -11522184422818617, -17378242215098452,
  -23343244261476724, -29201224741251153, -34715386331298469, -39636125867757315, -43710537542494173, -46693084568008092, -48357037991960084, -48506201562633208, -46986379960578371, -43696009507309183,
  -38595359927158111, -31713735919728201, -23154159710549969, -13095100146224561, -1788928167152242, 10443081392756347, 23219221581539768, 36109145798074677, 48648651296104311, 60356952750998529,
  70755788819876671, 79389573237056991, 85845703953069824, 89774086386474157, 90904915339642702, 89063797529466976, 84183383375859531, 76310810279840829, 65610434960201300, 52361541786046946,
  36950947505683551, 19860668672425939, 1651063645721988, -17059906851208527, -35620450800279688, -53370729876233276, -69669520556545117, -83920548692441503, -95597289746522476, -104265082776847227,
  -109599521049597506, -111400250529206304, -109599521049597506, -104265082776847227, -95597289746522476, -83920548692441503, -69669520556545117, -53370729876233276, -35620450800279688, -17059906851208527,
  1651063645721988, 19860668672425939, 36950947505683551, 52361541786046946, 65610434960201300, 76310810279840829, 84183383375859531, 89063797529466976, 90904915339642702, 89774086386474157,
  85845703953069824, 79389573237056991, 70755788819876671, 60356952750998529, 48648651296104311, 36109145798074677, 23219221581539768, 10443081392756347, -1788928167152242, -13095100146224561,
  -23154159710549969, -31713735919728201, -38595359927158111, -43696009507309183, -46986379960578371, -48506201562633208, -48357037991960084, -46693084568008092, -43710537542494173, -39636125867757315,
  -34715386331298469, -29201224741251153, -23343244261476724, -17378242215098452, -11522184422818617, -5963867305032912, -860378263565439, 3665630504429521, 7526926127538015, 10671082580835593,
  13078476195215504, 14759136412367324, 15748724815392079, 16103924862955781, 15897519126119721, 15213412182120048, 14141828144430747, 12774874870691663, 11202625049281071, 9509820401329381,
  7773261700190563, 6059906413128669, 4425659292383911, 2914810494074404, 1560051606919719, 382982683333003, -604987088018654, -1401446481041721, -2011596888374689, -2446767943900745,
  -2722917446064008, -2859186241715945, -2876564528500107, -2796711296095107, -2640954217562935, -2429483929741200, -2180744841858069, -1911014744665338, -1634157751137383, -1361529526009958,
  -1102010269087535, -862139319348310, -646325283895045, -457106963519224, -295442721947680, -161009009087107, -52492201655327, 32138495649472, 95385858090201, 140012703804355,
  168865918991371, 184736774597578, 190255979652708, 187820524612648, 179548438908122, 167257070488150, 152460328567015, 136380444654037, 119970131045292, 103941483676687,
  88798527780722, 74870889266400, 62346651278896, 51302993306697, 41733688461624, 33572940800199, 26715373774722, 21032233955526, 16384056261501, 12630156213527,
  9635381010568, 7274574985900, 5435206488857, 4018571905503, 2939946653043, 2127999437080, 1523730258387, 1079138603922, 755778701502, 523315317111,
  358157100692, 242215038374, 161810766385, 106742655078, 69505817730, 44654614195, 28291907232, 17667469735, 10867818113, 6580768387,
  3919712105, 2294636911, 1319018359, 743717865, 410836679, 222047225, 117236331, 60358895, 30239639, 14706298,
  6922364, 3142704, 1370212, 570670, 225485, 83770, 28913, 9115, 2556, 610,
  115, 15, 1]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
def bList : List Int := [
  1, 18, 163, 999, 4707, 18343, 61953, 187067, 515689, 1317065,
  3150029, 7112765, 15258276, 31250103, 61343542, 115772530, 210586028, 369890186, 628288632, 1033044208,
  1645087898, 2537465884, 3789159482, 5471495022, 7623709679, 10213865996, 13081517165, 15859722901, 17876687165, 18041937777,
  14729026239, 5676418021, -12059610950, -42052466915, -88291753308, -154736451912, -244558142743, -359005179562, -495844062575, -647383573405,
  -798165997282, -922521164173, -982322257780, -925450371800, -685652352617, -184638255174, 662625480003, 1938459926261, 3708029568308, 5999437627637,
  8778502787838, 11919270764958, 15172526817261, 18136047321564, 20231957028193, 20698167138091, 18602201805957, 12886444788369, 2453562240273, -13700835079647,
  -36304727649754, -65577461807513, -100958622883176, -140817739580112, -182175951768723, -220482732169406, -249501822455581, -261368813629117, -246885978151361, -196115552413065,
  -99318244295183, 51742696759975, 262151090039584, 531912859808559, 853891627398110, 1211810002776838, 1578591669910327, 1915380135081064, 2171610426597247, 2286517602421881,
  2192428011215517, 1820084702559875, 1106099445574489, 2398294925061, -1512758987036046, -3422938125420681, -5661973933528184, -8104141486834276, -10557773295815399, -12764200844219294,
  -14403887697721825, -15111386827668337, -14500255498555573, -12198274983677829, -7892255126485827, -1380396096404197, 7371287256395122, 18173475819991343, 30565364343098332, 43781214053127676,
  56739587035348401, 68062987913575502, 76134493699495045, 79195760919751307, 75487522182876295, 63429397150323369, 41830754207592679, 10118822190735015, -31435239511860810, -81516434643592607,
  -137619783878779024, -195986934262305116, -251653177334564320, -298627916904906272, -330223448285363296, -339535184751229456, -320061603661688630, -266435027861628156, -175216192385053698, -45688057060410898,
  119430496057571110, 313440445092844030, 525380328744734766, 740092607585236670, 938709654871711964, 1099603961160517994, 1199810609687823508, 1216885030263335008, 1131108307215883480, 927899904863174004,
  600248561205559112, 150931913750521496, -405730025569255222, -1042847703269819180, -1720902004717544814, -2388845557503597930, -2986485019072207686, -3448163860909709678, -3707644576124682890, -3703956400350796014,
  -3387840415084270568, -2728301214381336702, -1718677173655889900, -381583647703020356, 1227922517415433403, 3021553648435501266, 4879852550168621749, 6657393836351025509, 8191170873511912471, 9311926549189809917,
  9857875715813748577, 9689959834475850267, 8707499751357730634, 6862901710429510755, 4173954148850861724, 732253425866927180, -3293567418703479659, -7660854790461341162, -12062829322110494843, -16145462445659946673,
  -19530824169832489003, -21845740468167358427, -22753965810571932775, -21989522640881128591, -19388446489985213534, -14915959057857536345, -8686116792027048808, -971277028677352532, 7800706260662627206, 17062818440744168316,
  26138974756639003898, 34286907660020611882, 40751661109397872972, 44826324448812672990, 45915627883674738308, 43597287548596667896, 37675626716281813848, 28222082938408571244, 15597777865850034252, 454376117197941776,
  -16289053197923856944, -33493623070274883468, -49871059524029500492, -64073261284752726920, -74795285405014173437, -80884381031497274646, -81446506918938501667, -75941218275899381587, -64255998979670170445, -46752092634862670243,
  -24275630466481556207, 1869724317044246327, 29989454743547371481, 58101784986234851193, 84072497091885773689, 105772224700469476189, 121244950741649413816, 128874686698694561051, 127536546848446807926, 116718785765756166526,
  96603885750616483353, 68099407872882641620, 32812900498270646091, -7030556216098931453, -48724927652469696265, -89266016574943035041, -125568295210846442999, -154700121724664428097, -174119329043566972408, -181890203396169789961,
  -176863438309728096514, -158802784882441083090, -128445714426288041181, -87490227475077634880, -38505629903538870445, 15228791505800492821, 69947224460545935547, 121667497952663047891, 166488160573536957207, 200889768476404087927,
  222016554006024824772, 227915448630484428093, 217712161068560757702, 191708493811962951566, 151390994249938168621, 99347924916193889604, 39098850433821270259, -25151723992776331913, -88818865988300032003, -147277045882741877373,
  -196209177924267737821, -231937572255341020551, -251710510773899322563, -253921333112461443561, -238242018610794770003, -205659877758698381315, -158413590034967526668, -99832822884853722209, -34093380299083514226, 34093380299083514226,
  99832822884853722209, 158413590034967526668, 205659877758698381315, 238242018610794770003, 253921333112461443561, 251710510773899322563, 231937572255341020551, 196209177924267737821, 147277045882741877373, 88818865988300032003,
  25151723992776331913, -39098850433821270259, -99347924916193889604, -151390994249938168621, -191708493811962951566, -217712161068560757702, -227915448630484428093, -222016554006024824772, -200889768476404087927, -166488160573536957207,
  -121667497952663047891, -69947224460545935547, -15228791505800492821, 38505629903538870445, 87490227475077634880, 128445714426288041181, 158802784882441083090, 176863438309728096514, 181890203396169789961, 174119329043566972408,
  154700121724664428097, 125568295210846442999, 89266016574943035041, 48724927652469696265, 7030556216098931453, -32812900498270646091, -68099407872882641620, -96603885750616483353, -116718785765756166526, -127536546848446807926,
  -128874686698694561051, -121244950741649413816, -105772224700469476189, -84072497091885773689, -58101784986234851193, -29989454743547371481, -1869724317044246327, 24275630466481556207, 46752092634862670243, 64255998979670170445,
  75941218275899381587, 81446506918938501667, 80884381031497274646, 74795285405014173437, 64073261284752726920, 49871059524029500492, 33493623070274883468, 16289053197923856944, -454376117197941776, -15597777865850034252,
  -28222082938408571244, -37675626716281813848, -43597287548596667896, -45915627883674738308, -44826324448812672990, -40751661109397872972, -34286907660020611882, -26138974756639003898, -17062818440744168316, -7800706260662627206,
  971277028677352532, 8686116792027048808, 14915959057857536345, 19388446489985213534, 21989522640881128591, 22753965810571932775, 21845740468167358427, 19530824169832489003, 16145462445659946673, 12062829322110494843,
  7660854790461341162, 3293567418703479659, -732253425866927180, -4173954148850861724, -6862901710429510755, -8707499751357730634, -9689959834475850267, -9857875715813748577, -9311926549189809917, -8191170873511912471,
  -6657393836351025509, -4879852550168621749, -3021553648435501266, -1227922517415433403, 381583647703020356, 1718677173655889900, 2728301214381336702, 3387840415084270568, 3703956400350796014, 3707644576124682890,
  3448163860909709678, 2986485019072207686, 2388845557503597930, 1720902004717544814, 1042847703269819180, 405730025569255222, -150931913750521496, -600248561205559112, -927899904863174004, -1131108307215883480,
  -1216885030263335008, -1199810609687823508, -1099603961160517994, -938709654871711964, -740092607585236670, -525380328744734766, -313440445092844030, -119430496057571110, 45688057060410898, 175216192385053698,
  266435027861628156, 320061603661688630, 339535184751229456, 330223448285363296, 298627916904906272, 251653177334564320, 195986934262305116, 137619783878779024, 81516434643592607, 31435239511860810,
  -10118822190735015, -41830754207592679, -63429397150323369, -75487522182876295, -79195760919751307, -76134493699495045, -68062987913575502, -56739587035348401, -43781214053127676, -30565364343098332,
  -18173475819991343, -7371287256395122, 1380396096404197, 7892255126485827, 12198274983677829, 14500255498555573, 15111386827668337, 14403887697721825, 12764200844219294, 10557773295815399,
  8104141486834276, 5661973933528184, 3422938125420681, 1512758987036046, -2398294925061, -1106099445574489, -1820084702559875, -2192428011215517, -2286517602421881, -2171610426597247,
  -1915380135081064, -1578591669910327, -1211810002776838, -853891627398110, -531912859808559, -262151090039584, -51742696759975, 99318244295183, 196115552413065, 246885978151361,
  261368813629117, 249501822455581, 220482732169406, 182175951768723, 140817739580112, 100958622883176, 65577461807513, 36304727649754, 13700835079647, -2453562240273,
  -12886444788369, -18602201805957, -20698167138091, -20231957028193, -18136047321564, -15172526817261, -11919270764958, -8778502787838, -5999437627637, -3708029568308,
  -1938459926261, -662625480003, 184638255174, 685652352617, 925450371800, 982322257780, 922521164173, 798165997282, 647383573405, 495844062575,
  359005179562, 244558142743, 154736451912, 88291753308, 42052466915, 12059610950, -5676418021, -14729026239, -18041937777, -17876687165,
  -15859722901, -13081517165, -10213865996, -7623709679, -5471495022, -3789159482, -2537465884, -1645087898, -1033044208, -628288632,
  -369890186, -210586028, -115772530, -61343542, -31250103, -15258276, -7112765, -3150029, -1317065, -515689,
  -187067, -61953, -18343, -4707, -999, -163, -18, -1]
end SO5Audit
end


section
-- SO5Checks
namespace SO5Audit
def H (n : Nat) : Int := SO5Array.weyl (SO5Array.P n)
def conv : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | a :: _, f, 0 => a * f 0
  | a :: q, f, n+1 => a * f (n+1) + conv q f n
def checks (q h a : List Int) : Nat → Bool
  | 0 => decide (conv q (coeff h) 0 = coeff a 0)
  | n+1 => decide (conv q (coeff h) (n+1) = coeff a (n+1)) && checks q h a n
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem lowChecks : checks qList hList aList 493 = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem factorChecks : checks rList qList bList 477 = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem sizes : hList.length = 494 ∧ aList.length = 141 ∧ qList.length = 176 ∧
    rList.length = 303 ∧ bList.length = 478 := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem units : qList = 1 :: qList.tail ∧ rList = 1 :: rList.tail := by decide +kernel
end SO5Audit
end


section
-- SO5Reconstruct
namespace SO5Audit
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem checks_spec (q h a : List Int) (m : Nat) (ok : checks q h a m = true) :
    ∀ n ≤ m, conv q (coeff h) n = coeff a n := by
  induction m with
  | zero =>
    intro n hn
    have e : n = 0 := by omega
    subst n
    simpa [checks] using ok
  | succ m ih =>
    rw [checks, Bool.and_eq_true] at ok
    intro n hn
    by_cases he : n = m+1
    · subst n
      exact of_decide_eq_true ok.1
    · exact ih ok.2 n (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem coeff_vanish (q : List Int) (n : Nat) (h : q.length ≤ n) : coeff q n = 0 := by
  induction q generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n => exact ih n (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_vanish (p q : List Int) (n : Nat) (h : p.length + q.length ≤ n+1) :
    conv p (coeff q) n = 0 := by
  induction p generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    have z := coeff_vanish q n (by omega)
    cases n with
    | zero => rw [conv, z, Int.mul_zero]
    | succ n => rw [conv, z, Int.mul_zero, Int.zero_add, ih n (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_congr (p : List Int) {f g : Nat → Int} {n : Nat}
    (h : ∀ k ≤ n, f k = g k) : conv p f n = conv p g n := by
  induction p generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rw [conv, conv, h 0 (by omega)]
    | succ n => rw [conv,conv,h (n+1) (by omega), ih (n:=n) (fun k hk => h k (by omega))]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_cancel (p : List Int) {f g : Nat → Int}
    (h : ∀ n, conv (1::p) f n = conv (1::p) g n) (n : Nat) : f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := h n
    cases n with
    | zero => simpa [conv] using e
    | succ n =>
      have e' : conv p f n = conv p g n := conv_congr p (fun k hk => ih k (by omega))
      rw [conv,conv,Int.one_mul, Int.one_mul,e'] at e
      omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_zero (p : List Int) (f : Nat → Int) :
    conv p f 0 = coeff p 0 * f 0 := by
  cases p <;> simp [conv, coeff]
def tailF (f : Nat → Int) (n : Nat) : Int := f (n+1)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_shift (p : List Int) (f : Nat → Int) (n : Nat) :
    conv p f (n+1) = coeff p (n+1) * f 0 + conv p (tailF f) n := by
  induction p generalizing n with
  | nil => simp [conv,coeff]
  | cons x xs ih =>
    cases n with
    | zero =>
      change x * f 1 + conv xs f 0 = coeff xs 0 * f 0 + x * f 1
      rw [conv_zero, Int.add_comm]
    | succ n =>
      rw [conv,coeff,ih n,conv,tailF,Int.add_left_comm]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_linear (p : List Int) (f g : Nat → Int) (c : Int) (n : Nat) :
    conv p (fun i => f i*c+g i) n = conv p f n * c + conv p g n := by
  induction p generalizing n with
  | nil => simp [conv]
  | cons x xs ih =>
    cases n with
    | zero => simp only [conv,Int.mul_add,Int.mul_assoc]
    | succ n =>
      rw [conv,conv,conv,ih n,Int.mul_add,Int.add_mul,Int.mul_assoc]
      ac_rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_comp {p q b : List Int}
    (hb : ∀ n, conv p (coeff q) n = coeff b n)
    (f : Nat → Int) (n : Nat) : conv p (conv q f) n = conv b f n := by
  induction n generalizing f with
  | zero =>
    rw [conv_zero,conv_zero,conv_zero,← hb 0,conv_zero,Int.mul_assoc]
  | succ n ih =>
    have shift : tailF (conv q f) =
        fun i => tailF (coeff q) i * f 0 + conv q (tailF f) i :=
      funext fun i => conv_shift q f i
    rw [conv_shift,conv_zero,shift,conv_linear,ih (tailF f),conv_shift b,← hb (n+1),
        conv_shift p (coeff q), Int.add_mul, Int.mul_assoc, Int.add_assoc]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem b_factor (n : Nat) : conv rList (coeff qList) n = coeff bList n := by
  by_cases hn : n ≤ 477
  · exact checks_spec _ _ _ _ factorChecks n hn
  · obtain ⟨_,_,eq,er,eb⟩ := sizes
    rw [conv_vanish _ _ _ (by omega),coeff_vanish _ _ (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem prefix_exact (n : Nat) (hn : n ≤ 493) :
    conv qList (coeff hList) n = coeff aList n :=
  checks_spec _ _ _ _ lowChecks n hn
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reconstruct (f : Nat → Int)
    (prefixH : ∀ n ≤ 493, f n = coeff hList n)
    (cutoff : ∀ n > 493, conv bList f n = 0)
    (n : Nat) : conv qList f n = coeff aList n := by
  have h : ∀ j, conv rList (conv qList f) j = conv rList (coeff aList) j := by
    intro j
    by_cases hj : j ≤ 493
    · apply conv_congr
      intro i hi
      rw [conv_congr qList (fun k hk => prefixH k (by omega))]
      exact prefix_exact i (by omega)
    · obtain ⟨_,ea,_,er,_⟩ := sizes
      rw [conv_comp b_factor,cutoff j (by omega),conv_vanish _ _ _ (by omega)]
  rw [units.2] at h
  exact conv_cancel _ h n
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem array_reconstruction
    (prefixH : ∀ n ≤ 493, H n = coeff hList n)
    (cutoff : ∀ n > 493, conv bList H n = 0)
    (n : Nat) : conv qList H n = coeff aList n :=
  reconstruct H prefixH cutoff n
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem unique {f g : Nat → Int}
    (hf : ∀ n, conv qList f n = coeff aList n)
    (hg : ∀ n, conv qList g n = coeff aList n) (n : Nat) : f n = g n := by
  have h : ∀ j, conv qList f j = conv qList g j := fun j => (hf j).trans (hg j).symm
  rw [units.1] at h
  exact conv_cancel _ h n
end SO5Audit
end


section
-- SO5Existence
namespace SO5Audit
def inner : List Int → List Int → Int
  | [], _ => 0
  | _::_, [] => 0
  | u::us, v::vs => u*v + inner us vs
def history (q : List Int) (a : Nat → Int) : Nat → List Int
  | 0 => []
  | n+1 => (a n - inner q (history q a n)) :: history q a n
def solution (q : List Int) (a : Nat → Int) (n : Nat) :=
  a n - inner q (history q a n)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem history_eq (p q : List Int) (a : Nat → Int) (n : Nat) :
    inner p (history q a (n+1)) = conv p (solution q a) n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons x xs =>
      have e : inner xs [] = 0 := by cases xs <;> rfl
      change x * solution q a 0 + inner xs [] = x * solution q a 0
      rw [e,Int.add_zero]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons x xs =>
      change x * solution q a (n+1) + inner xs (history q a (n+1)) =
          x * solution q a (n+1) + conv xs (solution q a) n
      rw [ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem solution_exact (q : List Int) (a : Nat → Int) (n : Nat) :
    conv (1::q) (solution q a) n = a n := by
  cases n with
  | zero =>
    have e : inner q [] = 0 := by cases q <;> rfl
    rw [conv,Int.one_mul,solution,history,e,Int.sub_zero]
  | succ n =>
    rw [conv,Int.one_mul,← history_eq,solution,Int.sub_add_cancel]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cancel_up_to (p : List Int) {f g : Nat → Int} (m : Nat)
    (h : ∀ n ≤ m, conv (1::p) f n = conv (1::p) g n) :
    ∀ n ≤ m, f n = g n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have e := h n hn
    cases n with
    | zero => simpa [conv] using e
    | succ n =>
      have e' : conv p f n = conv p g n :=
        conv_congr p (fun k hk => ih k (by omega) (by omega))
      rw [conv,conv,Int.one_mul, Int.one_mul,e'] at e
      omega
def valid (f : Nat → Int) : Prop :=
  (∀ n ≤ 493, f n = coeff hList n) ∧ (∀ n > 493, conv bList f n = 0)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem valid_iff (f : Nat → Int) : valid f ↔ (∀ n, conv qList f n = coeff aList n) := by
  constructor
  · intro h
    exact reconstruct f h.1 h.2
  · intro hf
    constructor
    · have h : ∀ n ≤ 493, conv qList f n = conv qList (coeff hList) n :=
        fun n hn => (hf n).trans (prefix_exact n hn).symm
      rw [units.1] at h
      exact cancel_up_to _ _ h
    · intro n hn
      obtain ⟨_,ea,_,er,_⟩ := sizes
      have e : conv qList f = coeff aList := funext hf
      rw [← conv_comp b_factor,e,conv_vanish _ _ _ (by omega)]
def candidate := solution qList.tail (coeff aList)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem candidate_exact (n : Nat) : conv qList candidate n = coeff aList n := by
  rw [units.1]
  exact solution_exact _ _ _
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem candidate_valid : valid candidate :=
  (valid_iff _).2 candidate_exact
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem nonvacuous : ∃ f : Nat → Int, valid f ∧ ∀ g, valid g → g = f := by
  refine ⟨candidate,candidate_valid,?_⟩
  intro g hg
  exact funext (unique ((valid_iff g).1 hg) candidate_exact)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem closed_iff : H = candidate ↔ valid H := by
  constructor
  · intro e; rw [e]; exact candidate_valid
  · intro h; exact funext (unique ((valid_iff H).1 h) candidate_exact)
end SO5Audit
end


section
-- SO5Factors
namespace SO5Audit
def pAdd : List Int → List Int → List Int
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::pAdd xs ys
def pScale (c : Int) : List Int → List Int
  | [] => []
  | x::xs => (c*x)::pScale c xs
def pMul : List Int → List Int → List Int
  | [], _ => []
  | x::xs, q => pAdd (pScale x q) (0::pMul xs q)
def pPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n+1 => pMul p (pPow p n)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem pAdd_ok (p q : List Int) (f : Nat → Int) (n : Nat) :
    conv (pAdd p q) f n = conv p f n + conv q f n := by
  induction p generalizing q n with
  | nil => simp [pAdd,conv]
  | cons x xs ih =>
    cases q with
    | nil => simp [pAdd,conv]
    | cons y ys =>
      cases n with
      | zero => simp [pAdd,conv,Int.add_mul]
      | succ n =>
        rw [pAdd,conv,conv,conv,Int.add_mul,ih]
        ac_rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem pScale_ok (c : Int) (p : List Int) (f : Nat → Int) (n : Nat) :
    conv (pScale c p) f n = c * conv p f n := by
  induction p generalizing n with
  | nil => simp [pScale,conv]
  | cons x xs ih =>
    cases n with
    | zero => simp [pScale,conv,Int.mul_assoc]
    | succ n => rw [pScale,conv,conv,ih,Int.mul_add,Int.mul_assoc]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem pMul_ok (p q : List Int) (f : Nat → Int) (n : Nat) :
    conv (pMul p q) f n = conv p (conv q f) n := by
  induction p generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [pMul,pAdd_ok,pScale_ok]
    cases n with
    | zero => simp [conv]
    | succ n =>
      simp only [conv,Int.zero_mul,Int.zero_add,ih]
def psi1 : List Int := [1,-1]
def psi2 : List Int := [1,1]
def psi3 : List Int := [1,1,1]
def psi4 : List Int := [1,0,1]
def psi5 : List Int := [1,1,1,1,1]
def psi6 : List Int := [1,-1,1]
def psi7 : List Int := [1,1,1,1,1,1,1]
def psi8 : List Int := [1,0,0,0,1]
def psi9 : List Int := [1,0,0,1,0,0,1]
def psi11 : List Int := [1,1,1,1,1,1,1,1,1,1,1]
def psi12 : List Int := [1,0,-1,0,1]
def psi13 : List Int := [1,1,1,1,1,1,1,1,1,1,1,1,1]
def factors : List (List Int × Nat) → List Int
  | [] => [1]
  | (p,e) :: xs => pMul (pPow p e) (factors xs)
def Qfact := factors
  [(psi1,25), (psi2,12), (psi3,9), (psi4,6), (psi5,5), (psi6,4),
   (psi7,3), (psi8,2), (psi9,3), (psi11,2), (psi12,1), (psi13,1)]
def Bfact := factors
  [(psi1,35), (psi2,16), (psi3,13), (psi4,8), (psi5,8), (psi6,8),
   (psi7,8), (psi8,8), (psi9,8), (psi11,8), (psi12,8), (psi13,8)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem q_factors : Qfact = qList := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem b_factors : Bfact = bList := by decide +kernel
end SO5Audit
end


section
-- WeylIdentity
namespace SO5Array
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem degree_zero (l : List Pt) (p : Pt) : series l 0 p = one 0 p := by
 induction l with
 | nil => rfl
 | cons w l ih => simp only [series,geo,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem degree_one (l : List Pt) (p : Pt) : series l 1 p = char l p := by
 induction l with
 | nil => simp [series,one,char]
 | cons w l ih =>
   have z : minus p w = (0,0) ↔ w = p := by
     simp only [minus,Prod.ext_iff]; omega
   change geo w (series l) (0+1) p = _
   simp only [geo,Nat.zero_add,degree_zero, ih]
   simp only [one,z]
   by_cases h : w = p <;> simp [h,char]
def square (p : Pt) : Prop :=
  -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2
def box (p : Pt) : Prop :=
  -5 ≤ p.1 ∧ p.1 ≤ 2 ∧ -4 ≤ p.2 ∧ p.2 ≤ 3
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem char_support (p : Pt) (h : ¬ square p) : char weights p = 0 := by
 have good : weights.all (fun z =>
   decide (-2 ≤ z.1 ∧ z.1 ≤ 2 ∧ -2 ≤ z.2 ∧ z.2 ≤ 2)) = true := by decide
 have nz : p ∉ weights := by
   intro hp; apply h; unfold square; exact of_decide_eq_true (List.all_eq_true.mp good p hp)
 simp [char,List.count_eq_zero.mpr nz]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem D_support (f : Laur) (h : ∀ p, ¬ square p → f p = 0)
    (p : Pt) (hp : ¬ box p) : D f p = 0 := by
 unfold box at hp
 simp only [D,timesRoot,plus]
 have hp' : f p = 0 := h p (by unfold square; omega)
 simp (disch := (unfold square; dsimp only; omega)) [hp',h]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem alt_support (a b : Int) (ha : -7 ≤ a ∧ a ≤ 7)
    (hb : -7 ≤ b ∧ b ≤ 7) (p : Pt) (hp : ¬ box p) : alt a b p = 0 := by
 unfold box at hp
 have z (u v : Int) (hu : -7 ≤ u ∧ u ≤ 7)
     (hv : -7 ≤ v ∧ v ≤ 7) : mon u v p = 0 := by
   unfold mon; split <;> omega
 simp (disch := omega) [alt,z]
def checkBox (a b : Laur) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j =>
    let p : Pt := ((i:Int)-5,(j:Int)-4)
    decide (a p = b p)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem onBox {a b : Laur} (h : checkBox a b = true)
    (p : Pt) (hp : box p) : a p = b p := by
 unfold box at hp
 have hi : (p.1+5).toNat ∈ List.range 8 := List.mem_range.mpr (by omega)
 have hj : (p.2+4).toNat ∈ List.range 8 := List.mem_range.mpr (by omega)
 have e : (((p.1+5).toNat:Int)-5,((p.2+4).toNat:Int)-4) = p := by
   apply Prod.ext <;> simp only <;> omega
 have k := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ hi) _ hj)
 rw [e] at k
 exact k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem denominatorB2 : D (one 0) = alt 3 1 := by
 funext p
 by_cases hp : box p
 · exact onBox (by decide) p hp
 · have ho (x : Pt) (hx : ¬ square x) : one 0 x = 0 := by
     unfold square at hx
     rw [one]; split
     · subst x; simp at hx
     · rfl
   rw [D_support _ ho _ hp,alt_support _ _ (by decide) (by decide) _ hp]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem characterB2 : D (char weights) = alt 7 5 := by
 funext p
 by_cases hp : box p
 · exact onBox (by decide) p hp
 · rw [D_support _ char_support _ hp,alt_support _ _ (by decide) (by decide) _ hp]
def ht (p : Pt) : Int := 2*p.1 + p.2
def capped (f : Laur) : Prop := ∃ a : Int, ∀ p, a ≤ ht p → f p = 0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem capchar (l : List Pt) : capped (char l) := by
 induction l with
 | nil => exact ⟨0,fun _ _ => rfl⟩
 | cons w l ih =>
   obtain ⟨n,hn⟩ := ih
   refine ⟨max n (ht w + 1), fun p hp => ?_⟩
   have ne : w ≠ p := by intro e; rw [e] at hp; omega
   unfold char
   rw [List.count_cons_of_ne ne]
   exact hn p (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem caproot {f : Laur} (hf : capped f) {w : Pt} (hw : 0 < ht w) :
    capped (timesRoot w f) := by
 obtain ⟨n,hn⟩ := hf
 refine ⟨n,fun p hp => ?_⟩
 have e : ht (plus p w) = ht p + ht w := by
   simp only [plus,ht]; omega
 rw [timesRoot, hn _ hp, hn _ (by omega),Int.sub_self]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem root_cancel {f g : Laur} (hf : capped f) (hg : capped g)
    {w : Pt} (hw : 0 < ht w) (eq : timesRoot w f = timesRoot w g) : f = g := by
 obtain ⟨a,ha⟩ := hf
 obtain ⟨b,hb⟩ := hg
 have aux (n : Nat) (p : Pt) (h : max a b ≤ ht p + (n:Int)) : f p = g p := by
   induction n generalizing p with
   | zero => rw [ha _ (by omega),hb _ (by omega)]
   | succ n ih =>
     have t : ht (plus p w) = ht p + ht w := by simp only [ht,plus]; omega
     have u := ih (plus p w) (by omega)
     have z := congrFun eq p
     simp only [timesRoot] at z
     omega
 funext p; exact aux (max a b - ht p).toNat p (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem D_cancel {f g : Laur} (hf : capped f) (hg : capped g) (eq : D f = D g) : f = g := by
 have a : 0 < ht (1,-1) := by decide
 have b : 0 < ht (1,1) := by decide
 have c : 0 < ht (0,1) := by decide
 have d : 0 < ht (1,0) := by decide
 have h := root_cancel (caproot (caproot (caproot hf a) b) c)
   (caproot (caproot (caproot hg a) b) c) d eq
 have k := root_cancel (caproot (caproot hf a) b) (caproot (caproot hg a) b) c h
 exact root_cancel hf hg a (root_cancel (caproot hf a) (caproot hg a) b k)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem character_iff (l : List Pt) : D (char l) = alt 7 5 ↔ l.Perm weights := by
 rw [← characterB2,List.perm_iff_count]
 constructor
 · intro h p
   exact Int.natCast_inj.mp (congrFun (D_cancel (capchar l) (capchar weights) h) p)
 · intro h
   have e : char l = char weights := funext fun p => Int.natCast_inj.mpr (h p)
   rw [e]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem character_and_series (l : List Pt) (f : Tab) :
    D (char l) = alt 7 5 ∧ den l f = one ↔ l.Perm weights ∧ f = P := by
 rw [character_iff,exactForward]
 constructor
 · rintro ⟨h,hf⟩; exact ⟨h,hf.trans (permute h)⟩
 · rintro ⟨h,hf⟩; exact ⟨h,hf.trans (permute h).symm⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem torus_algorithm :
    (∃ l f, D (char l) = alt 7 5 ∧ den l f = one) ∧
    (∀ l f, D (char l) = alt 7 5 → den l f = one → ∀ n,
      D (f n) (0,0) = folded (P n)) := by
 constructor
 · exact ⟨weights,P,characterB2,(exactForward _ _).mpr rfl⟩
 · intro l f h e n
   rw [((character_and_series l f).mp ⟨h,e⟩).2]
   exact seven n
end SO5Array
end


section
-- OrbitAlgorithm
namespace SO5Array
def Stable (l : List Pt) : Prop :=
  (l.map X).Perm l ∧ (l.map Y).Perm l ∧ (l.map S).Perm l
def Bounded (l : List Pt) : Prop := ∀ w ∈ l, square w
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem symL (l : List Pt) (s : Pt → Pt)
    (lin : ∀ x w, s (minus x (s w)) = minus (s x) w)
    (fix : ∀ x, s x = (0,0) ↔ x = (0,0))
    (sym : (l.map s).Perm l) :
    pull s (series l) = series l := by
 have aux (w : Pt) (f : Tab) : pull s (geo w f) = geo (s w) (pull s f) := by
   funext n x; unfold pull
   induction n generalizing x with
   | zero => rfl
   | succ n ih =>
     rw [geo,geo,← ih,lin]
 have all (l : List Pt) : pull s (series l) = series (l.map s) := by
   induction l with
   | nil =>
     funext n x; cases n <;> simp [pull,series,one,fix]
   | cons w l ih => simp only [List.map, series, aux, ih]
 exact (all l).trans (permute sym)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem signsL {l : List Pt} (hl : Stable l) (n : Nat) (p : Pt) :
    series l n (X p) = series l n p ∧ series l n (Y p) = series l n p ∧ series l n (S p) = series l n p := by
 have aux (s : Pt → Pt) (a : ∀ x w, s (minus x (s w)) = minus (s x) w)
     (b : ∀ x, s x = (0,0) ↔ x = (0,0)) (c : (l.map s).Perm l) :
     series l n (s p) = series l n p := congrFun (congrFun (symL l s a b c) n) p
 refine ⟨aux X ?_ ?_ ?_, aux Y ?_ ?_ ?_, aux S ?_ ?_ ?_⟩
 all_goals first
   | exact hl.1
   | exact hl.2.1
   | exact hl.2.2
   | intro x w; simp [X,Y,S,minus] <;> omega
   | intro x; simp [X,Y,S, Prod.ext_iff, and_comm]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chamberL {l : List Pt} (hl : Stable l) (n : Nat) (p : Pt) : series l n (canonical p) = series l n p := by
 have aux (a b : Int) : series l n (a.natAbs, b.natAbs) = series l n (a,b) := by
   have h₁ : series l n (a.natAbs, b) = series l n (a,b) := by
     by_cases e : 0 ≤ a
     · rw [Int.natAbs_of_nonneg e]
     · have e' : (a.natAbs:Int) = -a := by omega
       rw [e']; exact (signsL hl n (a,b)).1
   by_cases e : 0 ≤ b
   · rw [Int.natAbs_of_nonneg e,h₁]
   · have e' : (b.natAbs:Int) = -b := by omega
     rw [e']; exact ((signsL hl n (a.natAbs,b)).2.1).trans h₁
 unfold canonical; dsimp only
 split
 · exact aux _ _
 · exact ((signsL hl n (p.1.natAbs,p.2.natAbs)).2.2).trans (aux _ _)
def rangeOK (n : Nat) (p : Pt) : Prop :=
  -2*(n:Int) ≤ p.1 ∧ p.1 ≤ 2*(n:Int) ∧ -2*(n:Int) ≤ p.2 ∧ p.2 ≤ 2*(n:Int)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem support {l : List Pt} (hb : Bounded l) (n : Nat) (p : Pt)
    (hp : ¬ rangeOK n p) : series l n p = 0 := by
 induction l generalizing n p with
 | nil =>
   cases n with
   | zero =>
     have z : p ≠ (0,0) := by intro h; subst p; apply hp; unfold rangeOK; decide
     simp [series,one,z]
   | succ n => rfl
 | cons w l ih =>
   have hw : square w := hb _ (by simp)
   have bl : Bounded l := fun x hx => hb x (List.mem_cons_of_mem _ hx)
   rw [series]
   induction n generalizing p with
   | zero => rw [geo,ih bl _ _ hp]
   | succ n iu =>
     have less : ¬ rangeOK n (minus p w) := by
       unfold square at hw
       unfold rangeOK at hp
       simp only [rangeOK,minus]
       omega
     rw [geo, ih bl _ _ hp,iu _ less,Int.add_zero]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem canonicalOK (p : Pt) : 0 ≤ (canonical p).1 ∧ (canonical p).1 ≤ (canonical p).2 := by
 unfold canonical; dsimp only; split <;> simp only <;> omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem earlier_spec {l : List Pt} (hs : Stable l) (hb : Bounded l)
    {n k : Nat} (hk : k < n) (p : Pt) : earlier n (series l) k p = series l k p := by
 unfold earlier
 split
 · exact chamberL hs k p
 · rename_i h
   rw [← chamberL hs k p, support hb k (canonical p) (by unfold rangeOK; omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem den_change (l : List Pt) (f g : Tab) (n : Nat)
    (he : ∀ k, k < n → ∀ p, f k p = g k p) (p : Pt) :
    den l f n p - den l g n p = f n p - g n p := by
 induction l generalizing f g n p with
 | nil => rfl
 | cons w l ih =>
   have hl : ∀ k, k < n → ∀ p, diff w f k p = diff w g k p := by
     intro k hk x
     cases k with
     | zero => exact he _ hk x
     | succ k => rw [diff,diff,he _ hk,he k (by omega)]
   rw [den,den,ih _ _ n hl]
   cases n with
   | zero => rfl
   | succ n => rw [diff,diff,he n (by omega)]; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem den_block (b s : List Pt) : den b (series (b ++ s)) = series s := by
 induction b with
 | nil => rfl
 | cons w l ih => rw [List.cons_append,series,den,dg,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem block_recurrence (b s : List Pt)
    (hs : Stable (b ++ s)) (hb : Bounded (b ++ s)) (n : Nat) (p : Pt) :
    series (b ++ s) n p =
      series s n p - den b (earlier n (series (b ++ s))) n p := by
 have h := den_change b (series (b ++ s)) (earlier n (series (b ++ s))) n
   (fun _ hk x => (earlier_spec hs hb hk x).symm) p
 rw [den_block] at h
 have h0 : earlier n (series (b ++ s)) n p = 0 := by simp [earlier]
 rw [h0,Int.sub_zero] at h
 exact h.symm
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rows_correct (b s : List Pt) (hs : Stable (b ++ s)) (hb : Bounded (b ++ s))
    (g : Tab) (n : Nat) (hg : ∀ k, k < n → ∀ p, g k p = series s k p)
    (k : Nat) (hk : k < n) (p : Pt) :
    rows b g n k p = series (b ++ s) k p := by
 induction n generalizing k p with
 | zero => omega
 | succ n ih =>
   have prev : ∀ j, j < n → ∀ p, rows b g n j p = series (b ++ s) j p :=
     ih (fun j hj => hg j (by omega))
   rw [rows]; dsimp only
   split
   · rename_i e
     subst k
     rw [← chamberL hs n p]
     split
     · have old : earlier n (rows b g n) = earlier n (series (b ++ s)) := by
         funext j x
         unfold earlier
         split
         · rename_i h; exact prev _ h.1 _
         · rfl
       rw [old,hg n (by omega)]
       exact (block_recurrence b s hs hb n _).symm
     · rename_i h; exact (support hb n _ (by unfold rangeOK; omega)).symm
   · rename_i e; exact prev _ (by omega) _
def Good (b : List Pt) : Bool :=
  (b.map X).isPerm b && (b.map Y).isPerm b && (b.map S).isPerm b &&
  b.all (fun z => decide (-2 ≤ z.1 ∧ z.1 ≤ 2 ∧ -2 ≤ z.2 ∧ z.2 ≤ 2)) &&
  decide (b.length ≤ 8)
def goodPlan : List (List Pt) → Bool
 | [] => true
 | b::bs => Good b && goodPlan bs
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem plan_ok (bs : List (List Pt)) (h : goodPlan bs = true) :
    Stable bs.flatten ∧ Bounded bs.flatten := by
 induction bs with
 | nil => exact ⟨⟨.nil,.nil,.nil⟩, by intro _ h; simp at h⟩
 | cons b bs ih =>
   simp only [goodPlan,Good,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,
     decide_eq_true_eq] at h
   obtain ⟨⟨x,y,z⟩,w⟩ := ih h.2
   obtain ⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,_⟩,_⟩ := h
   rw [List.flatten_cons]
   refine ⟨?_,?_⟩
   · simp only [Stable,List.map_append]
     exact ⟨a.append x,c.append y,d.append z⟩
   · intro v hv
     rcases List.mem_append.mp hv with k|k
     · exact e v k
     · exact w v k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem runs_correct (bs : List (List Pt)) (h : goodPlan bs = true)
    (N k : Nat) (hk : k < N) (p : Pt) : runs N bs k p = series bs.flatten k p := by
 induction bs generalizing k p with
 | nil => rfl
 | cons b bs ih =>
   obtain ⟨hs,hb⟩ := plan_ok _ h
   rw [List.flatten_cons] at hs hb ⊢
   rw [runs]
   exact rows_correct b bs.flatten hs hb _ N
     (fun j hj x => ih (Bool.and_eq_true_iff.mp h).2 j hj x) k hk p
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem plan_cert : goodPlan plan = true ∧ plan.flatten.Perm weights := by decide
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem exact_run (N k : Nat) (hk : k < N) : runs N plan k = P k := by
 funext p; rw [runs_correct _ plan_cert.1 _ _ hk,permute plan_cert.2]; rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chamber_algorithm (l : List Pt) (f : Tab)
    (hl : D (char l) = alt 7 5) (hf : den l f = one)
    (N k : Nat) (hk : k < N) :
    D (f k) (0,0) = folded (runs N plan k) := by
 rw [exact_run N k hk]; exact torus_algorithm.2 l f hl hf k
end SO5Array
end


section
-- SO5Bridge
namespace SO5Audit
open SO5Array
def torus (f : Tab) (k : Nat) : Int := D (f k) (0,0)
def orbitPrefix : Prop :=
    ∀ k ≤ 493, folded (runs 494 plan k) = coeff hList k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem orbit_identity (l : List Pt) (f : Tab)
    (hl : D (char l) = alt 7 5) (hf : den l f = one) :
    orbitPrefix ↔ ∀ k ≤ 493, torus f k = coeff hList k := by
  have e (k : Nat) (hk : k ≤ 493) :
      torus f k = folded (runs 494 plan k) :=
    chamber_algorithm l f hl hf 494 k (by omega)
  constructor
  · intro h k hk; exact (e k hk).trans (h k hk)
  · intro h k hk; exact (e k hk).symm.trans (h k hk)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem torus_reduction (l : List Pt) (f : Tab)
    (hl : D (char l) = alt 7 5) (hf : den l f = one) :
    (∀ n, conv Qfact (torus f) n = coeff aList n) ↔
    (orbitPrefix ∧ ∀ n > 493, conv Bfact (torus f) n = 0) := by
  rw [q_factors,b_factors,orbit_identity l f hl hf]
  exact (valid_iff (torus f)).symm
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem exact_target :
    (∀ n, conv Qfact H n = coeff aList n) ↔
    (orbitPrefix ∧ ∀ n > 493, conv Bfact H n = 0) :=
  torus_reduction weights P characterB2 ((exactForward _ _).mpr rfl)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem algebraic_witness :
    ∃ f : Nat → Int,
      (∀ k ≤ 493, f k = coeff hList k) ∧
      (∀ n > 493, conv Bfact f n = 0) ∧
      (∀ n, conv Qfact f n = coeff aList n) ∧
      (∀ g : Nat → Int, (∀ n, conv Qfact g n = coeff aList n) → g = f) := by
  rw [b_factors,q_factors]
  exact ⟨candidate, candidate_valid.1, candidate_valid.2, candidate_exact,
    fun g hg => funext (unique hg candidate_exact)⟩
end SO5Audit
end


section
-- SO5Normalization
namespace SO5Audit
open SO5Array
def oneMinus (n : Nat) : List Int :=
  1 :: List.replicate (n-1) 0 ++ [-1]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cyclotomic_checks :
    factors [(psi1,1)] = oneMinus 1 ∧
    factors [(psi1,1),(psi2,1)] = oneMinus 2 ∧
    factors [(psi1,1),(psi3,1)] = oneMinus 3 ∧
    factors [(psi1,1),(psi2,1),(psi4,1)] = oneMinus 4 ∧
    factors [(psi1,1),(psi5,1)] = oneMinus 5 ∧
    factors [(psi1,1),(psi2,1),(psi3,1),(psi6,1)] = oneMinus 6 ∧
    factors [(psi1,1),(psi7,1)] = oneMinus 7 ∧
    factors [(psi1,1),(psi2,1),(psi4,1),(psi8,1)] = oneMinus 8 ∧
    factors [(psi1,1),(psi3,1),(psi9,1)] = oneMinus 9 ∧
    factors [(psi1,1),(psi11,1)] = oneMinus 11 ∧
    factors [(psi1,1),(psi2,1),(psi3,1),(psi4,1),(psi6,1),(psi12,1)] = oneMinus 12 ∧
    factors [(psi1,1),(psi13,1)] = oneMinus 13 := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem normalizations :
    coeff qList 0 = 1 ∧ coeff qList 175 = -1 ∧ coeff bList 0 = 1 ∧
    coeff aList 0 = 1 ∧ coeff aList 140 = 1 ∧ aList.reverse = aList := by
  decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem initial_orbit (k : Nat) (hk : k ≤ 2) :
    folded (runs 494 plan k) = coeff hList k := by
  rw [exact_run 494 k (by omega)]
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases h with rfl|rfl|rfl
  · rw [start]; rfl
  · rw [linear]; rfl
  · rw [quadratic]; rfl
end SO5Audit
end


section
-- SO5Rec
namespace SO5Rec
open SO5Bound SO5Audit SO5Array
def binomials : List Nat → List Int
  | [] => [1]
  | k::q => pMul (oneMinus k) (binomials q)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem trailing (k : Nat) (f : Seq) (n : Nat) :
    conv (List.replicate k 0 ++ [-1]) f (n+k) = -f n := by
  induction k with
  | zero =>
    change conv [-1] f n = -f n
    cases n <;> simp [conv]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,Nat.add_succ,conv,Int.zero_mul,Int.zero_add,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem binomial (k : Nat) (hk : 0 < k) (f : Seq) (n : Nat) :
    conv (oneMinus k) f (n+k) = delta k f n := by
  cases k with
  | zero => omega
  | succ k =>
    change conv (1 :: (List.replicate k 0 ++ [-1])) f (n+k+1) = f (n+k+1) - f n
    rw [conv,Int.one_mul,trailing,Int.sub_eq_add_neg]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_conv (q : List Nat) (hq : ∀ k ∈ q, 0 < k) (f : Seq) (n : Nat) :
    conv (binomials q) f (n + q.sum) = chain q f n := by
  induction q generalizing n with
  | nil => cases n <;> simp [binomials,conv,chain]
  | cons k q ih =>
    have hk := hq k List.mem_cons_self
    have hh := ih (fun j hj => hq j (List.mem_cons_of_mem _ hj))
    rw [List.sum_cons,binomials,pMul_ok,show n+(k+q.sum)=n+q.sum+k by omega,
      binomial k hk,delta,show n+q.sum+k=n+k+q.sum by omega,hh,hh,chain]
    rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem from_cutoff (q : List Nat) (hq : ∀ k ∈ q, 0 < k) (f : Seq)
    (N : Nat) (h : ∀ n > N, chain q f n = 0) :
    ∀ n > N + q.sum, conv (binomials q) f n = 0 := by
  intro n hn
  rw [show n=n-q.sum+q.sum by omega, chain_conv q hq,h _ (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem van_iff (q : List Nat) (hq : ∀ k ∈ q, 0 < k) (f : Seq) :
    Van (chain q f) ↔ Van (conv (binomials q) f) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+q.sum,from_cutoff q hq f N h⟩
  · rintro ⟨N,h⟩
    exact ⟨N,fun n hn => by rw [← chain_conv q hq,h _ (by omega)]⟩
def truncation (f : Seq) : Nat → List Int
  | 0 => []
  | m+1 => f 0 :: truncation (tailF f) m
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem truncation_spec (f : Seq) (m n : Nat) :
    coeff (truncation f m) n = if n<m then f n else 0 := by
  induction m generalizing f n with
  | zero => simp [truncation,coeff]
  | succ m ih =>
    cases n with
    | zero => simp [truncation,coeff]
    | succ n => rw [truncation,coeff,ih]; simp [tailF]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem polynomial_iff (f : Seq) : Van f ↔ ∃ a : List Int, ∀ n, f n = coeff a n := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨truncation f (N+1),fun n => ?_⟩
    rw [truncation_spec]
    split
    · rfl
    · exact h n (by omega)
  · rintro ⟨a,h⟩
    exact ⟨a.length,fun n hn => (h n).trans (coeff_vanish _ _ (by omega))⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem poly_reps (L e : Nat) : binomials (reps L e) = pPow (oneMinus L) e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [rep_succ,binomials,ih,pPow]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reps_pos (L e : Nat) (pos : 0 < L) : ∀ k ∈ reps L e, 0 < k := by
  intro k hk
  obtain ⟨_,eq⟩ := List.mem_replicate.mp hk
  omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem const_one (q : List Nat) : coeff (binomials q) 0 = 1 := by
  induction q with
  | nil => rfl
  | cons k q ih =>
    have z := pMul_ok (oneMinus k) (binomials q) (fun _ => 1) 0
    rw [conv_zero,conv_zero,conv_zero,ih] at z
    change coeff (pMul (oneMinus k) (binomials q)) 0 * 1 = 1 * (1 * 1) at z
    rw [Int.mul_one,Int.mul_one,Int.mul_one] at z
    exact z
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rational_H :
    ∃ L > 0, ∃ a : List Int, coeff (pPow (oneMinus L) 35) 0 = 1 ∧
      ∀ n, conv (pPow (oneMinus L) 35) SO5Audit.H n = coeff a n := by
  obtain ⟨L,hl,h⟩ := SO5Bound.unconditional
  have v := (van_iff (reps L 35) (reps_pos L 35 hl) SO5Audit.H).1 h
  obtain ⟨a,ha⟩ := (polynomial_iff _).1 v
  refine ⟨L,hl,a,?_,?_⟩
  · rw [← poly_reps]; exact const_one _
  · rw [← poly_reps]; exact ha
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rational_torus (l : List Pt) (f : Tab)
    (hl : D (char l) = alt 7 5) (hf : den l f = one) :
    ∃ L > 0, ∃ a : List Int, coeff (pPow (oneMinus L) 35) 0 = 1 ∧
      ∀ n, conv (pPow (oneMinus L) 35) (torus f) n = coeff a n := by
  rw [((character_and_series _ _).mp ⟨hl,hf⟩).2]
  exact rational_H
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem local_den (d e : Nat) (hc : Cap d e weights) :
    ∃ L > 0, ∃ q : List Nat, (∀ k ∈ q, 0 < k ∧ ¬ d ∣ k) ∧
    ∃ a : List Int, ∀ n, conv (binomials (reps L e ++ q)) SO5Audit.H n = coeff a n := by
  obtain ⟨L,hl,q,hq,h⟩ := weyl_local hc
  have pos : ∀ k ∈ reps L e ++ q, 0 < k := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact reps_pos L e hl k hk
    · exact (hq k hk).1
  rw [← chain_append] at h
  exact ⟨L,hl,q,hq,(polynomial_iff _).mp ((van_iff _ pos _).mp h)⟩
end SO5Rec
end


section
-- SO5Cover
namespace SO5Rec
open SO5Audit SO5Bound
def steps : List Nat := [1,2,2,2,2,2,2,2,3,3,3,3,3,4,4,5,5,5,5,5,6,6,7,7,7,8,8,9,9,9,11,11,12,12,13]
def reserve := factors [(psi1,10),(psi2,3),(psi3,3),(psi12,1)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem steps_pos : ∀ i ∈ steps, 0 < i := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem sum_steps : steps.sum = 198 := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cover_factor : binomials steps = pMul reserve qList := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem degrees : (binomials steps).length = 199 ∧ reserve.length = 24 := by decide +kernel
end SO5Rec
end


section
-- SO5Effective
namespace SO5Rec
open SO5Bound SO5Audit
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem shift_conv (b : List Int) (f : Seq) (k n : Nat) (hn : b.length ≤ n+1) :
    conv b (sh k f) n = conv b f (n+k) := by
  induction b generalizing n with
  | nil => rfl
  | cons a b ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero =>
      have he : b = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst b
      cases k <;> simp [conv,sh]
    | succ n =>
      rw [Nat.succ_add,conv,conv,ih n (by omega)]
      rw [sh,Nat.succ_add]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_minus (b : List Int) (f g : Seq) (n : Nat) :
    conv b (fun j => f j - g j) n = conv b f n - conv b g n := by
  induction b generalizing n with
  | nil => simp [conv]
  | cons a b ih =>
    cases n with
    | zero => simp only [conv,Int.mul_sub]
    | succ n => rw [conv,conv,conv,ih,Int.mul_sub]; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem delta_conv (b : List Int) (f : Seq) (k n : Nat) (hn : b.length ≤ n+1) :
    delta k (conv b f) n = conv b (delta k f) n := by
  change conv b f (n+k) - conv b f n = conv b (fun j => sh k f j - f j) n
  rw [conv_minus,shift_conv _ _ _ _ hn]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_late (b : List Int) (f : Seq) (q : List Nat) (n : Nat)
    (hn : b.length ≤ n+1) : chain q (conv b f) n = conv b (chain q f) n := by
  induction q generalizing n with
  | nil => rfl
  | cons k q ih =>
    rw [chain,chain,← delta_conv _ _ _ _ hn]
    change chain q (conv b f) (n+k) - chain q (conv b f) n =
       conv b (chain q f) (n+k) - conv b (chain q f) n
    rw [ih n hn,ih (n+k) (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_upper (b : List Int) (f : Seq) (N : Nat)
    (h : ∀ n > N, f n = 0) (n : Nat) (hn : N + b.length ≤ n) : conv b f n = 0 := by
  induction b generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n => rw [conv,h _ (by omega),Int.mul_zero,Int.zero_add,ih n (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem chain_back (f : Seq) (q : List Nat) (hq : ∀ k ∈ q, 0 < k)
    (hf : Van f) (M : Nat) (h : ∀ n ≥ M, chain q f n = 0) :
    ∀ n ≥ M, f n = 0 := by
  induction q with
  | nil => exact h
  | cons k q ih =>
    apply ih (fun j hj => hq j (List.mem_cons_of_mem _ hj))
    obtain ⟨N,late⟩ := vanChain hf q
    have pos := hq k List.mem_cons_self
    intro n hn
    have step (j : Nat) (hj : M ≤ j) : chain q f (j+k) = chain q f j := by
      have e := h j hj
      change chain q f (j+k) - chain q f j = 0 at e
      omega
    have loop (t : Nat) : chain q f (n+k*t) = chain q f n := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]
    have ge : N+1 ≤ k*(N+1) := Nat.le_mul_of_pos_left _ pos
    exact (loop (N+1)).symm.trans (late _ (by omega))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem effective (b : List Int) (f : Seq) (N : Nat)
    (growth : ∃ q : List Nat, (∀ k ∈ q, 0 < k) ∧ ∀ n > N, chain q f n = 0)
    (eventual : Van (conv b f)) : ∀ n ≥ N + b.length, conv b f n = 0 := by
  obtain ⟨q,hq,h⟩ := growth
  apply chain_back _ _ hq eventual
  intro n hn
  rw [chain_late _ _ _ _ (by omega),conv_upper _ _ _ h n hn]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem alternative (b r : List Int) (N : Nat)
    (head : b = 1::b.tail) (size : N + b.length ≤ 494)
    (long : r.length + 141 ≤ N + b.length + 1)
    (factor : ∀ n, conv r (coeff qList) n = coeff b n)
    (growth : ∃ q : List Nat, (∀ k ∈ q, 0 < k) ∧ ∀ n > N, chain q SO5Audit.H n = 0)
    (eventual : Van (conv b SO5Audit.H)) (initial : orbitPrefix) :
    ∀ n, conv Qfact SO5Audit.H n = coeff aList n := by
  have low : ∀ k ≤ 493, SO5Audit.H k = coeff hList k :=
    (orbit_identity SO5Array.weights SO5Array.P SO5Array.characterB2
      ((SO5Array.exactForward _ _).mpr rfl)).mp initial
  have eq (n : Nat) : conv b SO5Audit.H n = conv b candidate n := by
    by_cases hn : n ≤ 493
    · exact conv_congr b (fun k hk => (low k (by omega)).trans (candidate_valid.1 k (by omega)).symm)
    · have z : conv qList candidate = coeff aList := funext candidate_exact
      have al := sizes.2.1
      rw [effective b _ N growth eventual n (by omega),← conv_comp factor,z,conv_vanish _ _ _ (by omega)]
  rw [head] at eq
  have e : SO5Audit.H = candidate := funext (conv_cancel _ eq)
  rw [q_factors,e]
  exact candidate_exact
end SO5Rec
end


section
-- SO5Torsion
namespace SO5Rec
open SO5Bound
def multiples (k : Nat) : List Nat → Nat
  | [] => 0
  | j::q => if k ∣ j then multiples k q + 1 else multiples k q
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem affine_period (z : Seq) (j L : Nat) (pos : 0 < L)
    (a : Van (delta j (delta j z))) (b : Van (delta (L*j) z)) :
    Van (delta j z) := by
  obtain ⟨N,h⟩ := a
  obtain ⟨M,g⟩ := b
  refine ⟨N+M,fun n hn => ?_⟩
  have linear (m : Nat) :
      delta j z (n+m*j) = delta j z n ∧
      z (n+m*j) = z n + (m:Int) * delta j z n := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e := h (n+m*j) (by omega)
      change delta j z (n+m*j+j) - delta j z (n+m*j) = 0 at e
      have eq : z (n+m*j+j) = z (n+m*j) + delta j z (n+m*j) := by
        unfold delta; omega
      rw [Nat.succ_mul,← Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
      constructor
      · omega
      · rw [eq,ih.1,ih.2]; omega
  have hL := g n (by omega)
  change z (n+L*j) - z n = 0 at hL
  have mul : (L:Int) * delta j z n = 0 := by rw [(linear L).2] at hL; omega
  exact (Int.mul_eq_zero.mp mul).resolve_left (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cancel_multiples (k : Nat) (q : List Nat)
    (hq : ∀ j ∈ q, 0 < j) (e : Nat) (he : e ≤ multiples k q)
    (f : Seq) (L : Nat) (pos : 0 < L)
    (h : Van (chain (reps L e) f)) (per : Van (delta k (chain q f))) :
    Van (chain q f) := by
  induction q generalizing e f L with
  | nil =>
    have he0 : e = 0 := Nat.eq_zero_of_le_zero he
    subst e
    exact h
  | cons j q ih =>
    have hj : 0 < j := hq j List.mem_cons_self
    have hq' : ∀ i ∈ q, 0 < i := fun i hi => hq i (List.mem_cons_of_mem _ hi)
    rw [chain] at per ⊢
    by_cases hk : k ∣ j
    · rw [multiples,if_pos hk] at he
      cases e with
      | zero => exact vanDelta (vanChain h q) j
      | succ e =>
        have h₂ : Van (delta j (delta j (chain q f))) := by
          obtain ⟨c,hc⟩ := hk
          have result := vanMultiple per c
          rw [← hc] at result
          exact result
        apply affine_period (chain q f) j L pos h₂
        rw [delta_chain]
        apply ih hq' e (by omega) _ (L*j) (Nat.mul_pos pos hj)
        · have x := vanReps h j
          rw [rep_succ,chain,delta_chain] at x
          exact x
        · rw [← delta_chain,delta_comm k,Nat.mul_comm L j]
          rw [delta_comm k] at per
          exact vanMultiple per L
    · rw [multiples,if_neg hk] at he
      rw [delta_chain] at per ⊢
      apply ih hq' e he _ L pos _ per
      rw [← delta_chain]
      exact vanDelta h j
end SO5Rec
end


section
-- SO5Gcd
namespace SO5Rec
open SO5Bound
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem van_gcd (f : SO5Bound.Seq) (j k : Nat)
    (hj : SO5Bound.Van (SO5Bound.delta j f)) (hk : SO5Bound.Van (SO5Bound.delta k f)) :
    SO5Bound.Van (SO5Bound.delta (Nat.gcd j k) f) := by
  induction j, k using Nat.gcd.induction with
  | H0 k => rwa [Nat.gcd_zero_left]
  | H1 j k _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ hj
    obtain ⟨M,hm⟩ := vanMultiple hj (k / j)
    obtain ⟨N,hn⟩ := hk
    refine ⟨max M N, ?_⟩
    intro n h
    have u := hm (n + k % j) (by omega)
    have v := hn n (by omega)
    rw [delta,Nat.add_assoc,Nat.mod_add_div] at u
    rw [delta] at v ⊢
    omega
end SO5Rec
end


section
-- SO5Descent
namespace SO5Rec
open SO5Bound SO5Audit
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem period_descent (f : Seq) (b : List Nat) (hb : ∀ i ∈ b, 0 < i)
    (localH : ∀ k > 0, ∃ e ≤ multiples k b, Good k e f)
    (k : Nat) (hk : 0 < k) (r : List Nat)
    (per : Van (delta k (chain r (chain b f)))) :
    Van (chain r (chain b f)) := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k lower =>
    obtain ⟨e,he,L,hL,q,free,h⟩ := localH k hk
    have z : Van (chain q (chain r (chain b f))) := by
      rw [chain_comm r b,chain_comm q b,chain_comm q r]
      apply cancel_multiples k _ hb e he _ L hL
      · rw [chain_comm (reps L e) r]
        exact vanChain h r
      · have p := vanChain per q
        rw [← delta_chain,chain_comm r b,chain_comm q b,chain_comm q r] at p
        exact p
    clear h
    induction q with
    | nil => exact z
    | cons j q ih =>
      apply ih (fun i hi => free i (List.mem_cons_of_mem _ hi))
      have hh := free j List.mem_cons_self
      have pos : 0 < Nat.gcd j k := Nat.gcd_pos_of_pos_right j hk
      have lt : Nat.gcd j k < k := by
        have le := Nat.le_of_dvd hk (Nat.gcd_dvd_right j k)
        have ne : Nat.gcd j k ≠ k := by
          intro eq
          exact hh.2 (eq ▸ Nat.gcd_dvd_left j k)
        omega
      rw [← chain_append]
      apply lower _ lt pos
      rw [chain_append]
      apply van_gcd _ _ _ z
      rw [delta_chain]
      exact vanChain per q
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem assemble (f : Seq) (b : List Nat) (hb : ∀ i ∈ b, 0 < i)
    (localH : ∀ k > 0, ∃ e ≤ multiples k b, Good k e f) :
    Van (conv (binomials b) f) := by
  obtain ⟨e,he,L,hL,q,hq,h⟩ := localH 1 (by decide)
  have nil : q = [] := by
    by_contra hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil q hn
    exact (hq i hi).2 (Nat.one_dvd i)
  subst q
  have vv : Van (chain (reps L e) (chain b f)) := by
    rw [chain_comm]
    exact vanChain h b
  apply (van_iff b hb f).mp
  clear hq h he
  induction e with
  | zero => exact vv
  | succ e ih =>
    apply ih
    rw [rep_succ,chain] at vv
    exact period_descent f b hb localH L hL (reps L e) vv
end SO5Rec
end


section
-- SO5CapData
open SO5Array SO5Bound
namespace SO5Cap
local instance (priority := high) : BEq Pt := @instBEqOfDecidableEq Pt inferInstance
def points : List Pt := [(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(1,2),(2,-2),(2,-1),(2,0),(2,1),(2,2)]
def det (u v : Pt) : Int := u.1*v.2-u.2*v.1
def g (a b c : Int) := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
def idx (a b c : Int) := (a+b+c).natAbs / g a b c
def fits (d : Nat) (u v w : Pt) : Bool :=
  let a := det u v
  let b := det v w
  let c := det w u
  decide ((b = 0 ∨ a.natAbs ≤ b.natAbs) ∧ (c = 0 ∨ a.natAbs ≤ c.natAbs) ∧
    d ∣ idx a b c)
def possible (d e : Nat) (u v : Pt) : Bool :=
  if det u v ≤ 0 then true else
  let A := weights.filter (fits d u v)
  decide (A.length ≤ e) || A.all (fun w => decide (det u v + det v w + det w u = 0))
def check (d e : Nat) : Bool := points.all (fun u => points.all (possible d e u))
def line (u v : Pt) : Bool := decide (v ≠ (0,0) ∧ det u v = 0)
def dot (u v : Pt) := u.1*v.1 + u.2*v.2
def opp (u v : Pt) : List Pt :=
  if plus u v = (0,0) then [u,v] else
  if plus u (plus u v) = (0,0) then [u,u,v] else [u,v,v]
def first : List Pt := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
def turn (u : Pt) : Pt := (-u.2,u.1)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_mem : ∀ u ∈ points, turn u ∈ points := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_cover : ∀ u ∈ points,
    u ∈ first ∨ turn u ∈ first ∨ turn (turn u) ∈ first ∨ turn (turn (turn u)) ∈ first :=
  by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem det_turn (x y : Pt) : det (turn x) (turn y) = det x y := by
  simp only [det,turn]; ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_perm : (weights.map turn).Perm weights := by
  apply List.isPerm_iff.mp; decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_fits (d : Nat) (u v : Pt) :
    ((weights.filter (fits d u v)).map turn).Perm
      (weights.filter (fits d (turn u) (turn v))) := by
  have eq (l : List Pt) : ((l.filter (fits d u v)).map turn) =
      ((l.map turn).filter (fits d (turn u) (turn v))) := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      have he : fits d (turn u) (turn v) (turn w) = fits d u v w := by
        simp only [fits,det_turn]
      rw [List.filter_cons,List.map_cons,List.filter_cons,he]
      split <;> simp [ih]
  rw [eq]
  exact turn_perm.filter _
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_possible {d e : Nat} {u v : Pt}
    (h : possible d e (turn u) (turn v) = true) : possible d e u v = true := by
  unfold possible at *
  rw [det_turn] at h
  split
  · rfl
  rename_i hz
  rw [if_neg hz] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  have he := turn_fits d u v
  rcases h with cnt|aff
  · left; rw [← he.length_eq,List.length_map] at cnt; exact cnt
  · right; apply List.all_eq_true.mpr
    intro w hw
    have hh := List.all_eq_true.mp aff (turn w)
      (he.mem_iff.mp (List.mem_map.mpr ⟨w,hw,rfl⟩))
    simpa only [det_turn] using hh
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_check {d e : Nat}
    (h : first.all (fun u => points.all (possible d e u)) = true) :
    check d e = true := by
  have base (u v : Pt) (hu : u ∈ first) (hv : v ∈ points) :=
    List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  unfold check
  refine List.all_eq_true.mpr (fun u hu => List.all_eq_true.mpr (fun v hv => ?_))
  have h1 := turn_mem v hv
  have h2 := turn_mem _ h1
  have h3 := turn_mem _ h2
  rcases turn_cover u hu with a|a|a|a
  · exact base _ _ a hv
  · exact turn_possible (base _ _ a h1)
  · exact turn_possible (turn_possible (base _ _ a h2))
  · exact turn_possible (turn_possible (turn_possible (base _ _ a h3)))
def boundedIndex (u v : Pt) : Bool :=
    if det u v ≤ 0 then true else weights.all (fun w =>
      decide (idx (det u v) (det v w) (det w u) ≤ 13))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem turn_idx {u v : Pt} (h : boundedIndex (turn u) (turn v) = true) :
    boundedIndex u v = true := by
  unfold boundedIndex at *
  rw [det_turn] at h
  split
  · rfl
  rename_i hz
  rw [if_neg hz] at h
  apply List.all_eq_true.mpr
  intro w hw
  have hh := List.all_eq_true.mp h (turn w)
    (turn_perm.mem_iff.mp (List.mem_map.mpr ⟨w,hw,rfl⟩))
  simpa only [det_turn] using hh
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem maxIdx : points.all (fun u => points.all (fun v =>
    if det u v ≤ 0 then true else weights.all (fun w =>
      decide (idx (det u v) (det v w) (det w u) ≤ 13)))) = true := by
  have h : first.all (fun u => points.all (boundedIndex u)) = true := by decide +kernel
  have base (u v : Pt) (hu : u ∈ first) (hv : v ∈ points) :=
    List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  change points.all (fun u => points.all (boundedIndex u)) = true
  refine List.all_eq_true.mpr (fun u hu => List.all_eq_true.mpr (fun v hv => ?_))
  have h1 := turn_mem v hv
  have h2 := turn_mem _ h1
  have h3 := turn_mem _ h2
  rcases turn_cover u hu with a|a|a|a
  · exact base _ _ a hv
  · exact turn_idx (base _ _ a h1)
  · exact turn_idx (turn_idx (base _ _ a h2))
  · exact turn_idx (turn_idx (turn_idx (base _ _ a h3)))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cover : weights.all (fun u => decide (u = (0,0) ∨ u ∈ points)) = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem smallLines : points.all (fun u => decide ((weights.filter (line u)).length ≤ 6)) = true := by
 decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem opposite : points.all (fun u => points.all (fun v =>
    decide (det u v = 0 → dot u v ≤ 0 → wt (opp u v) = (0,0)))) = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check0 : check 0 0 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check2 : check 2 16 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check3 : check 3 13 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check4 : check 4 8 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check5 : check 5 7 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check6 : check 6 6 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check7 : check 7 5 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check8 : check 8 4 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check9 : check 9 5 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check10 : check 10 0 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check11 : check 11 4 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check12 : check 12 4 = true := turn_check (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem check13 : check 13 3 = true := turn_check (by decide +kernel)
end SO5Cap
end


section
-- SO5Cap
open SO5Array SO5Bound
namespace SO5Cap
local instance (priority := high) : BEq Pt := @instBEqOfDecidableEq Pt inferInstance
def Signed (B : List Pt) (d : Nat) (p : Pt) (n : Int) : Prop :=
  ∃ r : List Pt, r ⊆ B ∧ wt r = p ∧ (d:Int) ∣ ((r.length:Int) - n)
def scale (k : Int) (u : Pt) : Pt := (k*u.1,k*u.2)
variable {B : List Pt} {d e : Nat} {u v w : Pt}
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem zeroW (hc : Compatible d B) (r : List Pt) (hs : r ⊆ B) (hw : wt r = (0,0)) :
    d ∣ r.length := by
 cases r with
 | nil => exact Nat.dvd_zero _
 | cons a r => exact hc _ ⟨hs,by simp,hw⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem Signed.add {i j : Int} (p : Signed B d u i) (q : Signed B d v j) :
    Signed B d (plus u v) (i+j) := by
 obtain ⟨r,hr,wr,dr⟩ := p
 obtain ⟨s,hs,ws,ds⟩ := q
 refine ⟨r++s,List.append_subset.mpr ⟨hr,hs⟩,by rw [wt_append,wr,ws],?_⟩
 rw [List.length_append]
 convert Int.dvd_add dr ds using 1
 omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem Signed.single (hu : u ∈ B) : Signed B d u 1 := by
 refine ⟨[u],?_,?_,?_⟩
 · intro a ha; simp at ha; rwa [ha]
 · simp [wt,plus]
 · simp
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem Signed.negSingle (hc : Compatible d B) (ha : Active B u) :
    Signed B d (-u.1,-u.2) (-1) := by
 obtain ⟨r,hr,hu⟩ := ha
 have perm := List.perm_cons_erase hu
 have eq := (wt_perm perm).symm.trans hr.2.2
 simp only [wt,plus,Prod.mk.injEq] at eq
 refine ⟨r.erase u,fun _ h => hr.1 (List.erase_subset h),?_,?_⟩
 · apply Prod.ext <;> simp only <;> omega
 · have len := perm.length_eq
   rw [List.length_cons] at len
   have h := Int.ofNat_dvd.mpr (hc r hr)
   convert h using 1; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem Signed.int (i : Int) (hc : Compatible d B) (hu : u ∈ B) (ha : Active B u) :
    Signed B d (scale i u) i := by
 have nat (k : Int) (h : Signed B d (scale k u) k) (n : Nat) :
     Signed B d (scale ((n:Int)*k) u) ((n:Int)*k) := by
   induction n with
   | zero => exact ⟨[],List.nil_subset _,by simp [scale,wt],by simp⟩
   | succ n ih =>
     have eq : (((n+1:Nat):Int)*k) = n*k+k := by simp only [Int.natCast_succ]; ring
     rw [eq]
     have he : scale ((n:Int)*k+k) u = plus (scale ((n:Int)*k) u) (scale k u) := by
       simp only [plus,scale,Prod.mk.injEq]; constructor <;> ring
     rw [he]
     exact ih.add h
 by_cases h : 0 ≤ i
 · have b : Signed B d (scale 1 u) 1 := by simpa [scale] using Signed.single (d:=d) hu
   simpa only [Int.toNat_of_nonneg h,Int.mul_one] using nat 1 b i.toNat
 · have b : Signed B d (scale (-1) u) (-1) := by
     simpa [scale] using Signed.negSingle hc ha
   have hb : ((-i).toNat:Int)*(-1) = i := by omega
   simpa only [hb] using nat (-1) b (-i).toNat
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem Signed.zero {i : Int} (hc : Compatible d B) (h : Signed B d (0,0) i) :
    (d:Int) ∣ i := by
 obtain ⟨r,hr,wr,dr⟩ := h
 have h' := Int.ofNat_dvd.mpr (zeroW hc r hr wr)
 convert Int.dvd_sub h' dr using 1; omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fit_idx (hc : Compatible d B) (ha : ∀ x ∈ B, Active B x)
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) (hz : 0 < det u v) :
    d ∣ idx (det u v) (det v w) (det w u) := by
 let a := det u v
 let b := det v w
 let c := det w u
 let G := g a b c
 have ga : (G:Int) ∣ a := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
 have gb : (G:Int) ∣ b := Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
 have gc : (G:Int) ∣ c := Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
 obtain ⟨i,hi⟩ := ga
 obtain ⟨j,hj⟩ := gb
 obtain ⟨k,hk⟩ := gc
 have gz : (G:Int) ≠ 0 := by
   intro h; rw [h,Int.zero_mul] at hi; exact (ne_of_gt hz) hi
 have rel : plus (plus (scale i w) (scale j u)) (scale k v) = (0,0) := by
   have component (x y z : Int) (hh : a*x+b*y+c*z = 0) : i*x+j*y+k*z = 0 := by
     apply mul_left_cancel₀ gz
     rw [Int.mul_zero,Int.mul_add,Int.mul_add,← Int.mul_assoc,← Int.mul_assoc,
         ← Int.mul_assoc,← hi,← hj,← hk]
     exact hh
   simp only [plus,scale,Prod.mk.injEq]
   constructor <;> apply component <;> unfold a b c det <;> ring
 have h := ((Signed.int i hc hw (ha w hw)).add (Signed.int j hc hu (ha u hu))).add
   (Signed.int k hc hv (ha v hv))
 rw [rel] at h
 have ds := Int.ofNat_dvd_left.mp (Signed.zero hc h)
 have eq : (a+b+c).natAbs = G*(i+j+k).natAbs := by
   have s : a+b+c = (G:Int)*(i+j+k) := by rw [hi,hj,hk]; ring
   rw [s,Int.natAbs_mul,Int.natAbs_natCast]
 change d ∣ (a+b+c).natAbs / G
 rw [eq,Nat.mul_div_cancel_left _ (by omega)]
 exact ds
def limit : Nat → Nat
  | 0 => 0
  | 1 => 35
  | 2 => 16
  | 3 => 13
  | 4 => 8
  | 5 => 7
  | 6 => 6
  | 7 => 5
  | 8 => 4
  | 9 => 5
  | 10 => 0
  | 11 => 4
  | 12 => 4
  | 13 => 3
  | _ => 0
def normD (d : Nat) : Nat := if d ≤ 13 then d else 0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem all_checks (d : Nat) (h : d ≠ 1) : check (normD d) (limit d) = true := by
 cases d with
 | zero => exact check0
 | succ d =>
   cases d with
   | zero => contradiction
   | succ d =>
     cases d with
     | zero => exact check2
     | succ d =>
       cases d with
       | zero => exact check3
       | succ d =>
         cases d with
         | zero => exact check4
         | succ d =>
           cases d with
           | zero => exact check5
           | succ d =>
             cases d with
             | zero => exact check6
             | succ d =>
               cases d with
               | zero => exact check7
               | succ d =>
                 cases d with
                 | zero => exact check8
                 | succ d =>
                   cases d with
                   | zero => exact check9
                   | succ d =>
                     cases d with
                     | zero => exact check10
                     | succ d =>
                       cases d with
                       | zero => exact check11
                       | succ d =>
                         cases d with
                         | zero => exact check12
                         | succ d =>
                           cases d with
                           | zero => exact check13
                           | succ d =>
                             exact check0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem nz_points (hs : B.Sublist weights) (hc : Compatible d B) (h : d ≠ 1)
    (hu : u ∈ B) : u ∈ points := by
 have h' := List.all_eq_true.mp cover u (hs.subset hu)
 rw [decide_eq_true_eq] at h'
 rcases h' with eq|k
 · subst u
   have f := hc [(0,0)] ⟨by intro w hw; simp at hw; rwa [hw],by simp,rfl⟩
   change d ∣ 1 at f
   exact (h (Nat.eq_one_of_dvd_one f)).elim
 · exact k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem nz (hp : u ∈ points) : u ≠ (0,0) := by
 intro e; subst u
 exact (by decide : ((0,0):Pt) ∉ points) hp
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem minPair (hex : ∃ u ∈ B, ∃ v ∈ B, 0 < det u v) :
    ∃ u ∈ B, ∃ v ∈ B, 0 < det u v ∧
    ∀ x ∈ B, ∀ y ∈ B, det x y ≠ 0 → (det u v).natAbs ≤ (det x y).natAbs := by
 classical
 let R (n : Nat) := ∃ u ∈ B, ∃ v ∈ B, 0 < det u v ∧ (det u v).natAbs = n
 have H : ∃ n, R n := by
   obtain ⟨u,hu,v,hv,t⟩ := hex
   exact ⟨_,u,hu,v,hv,t,rfl⟩
 obtain ⟨u,hu,v,hv,t,r⟩ := Nat.find_spec H
 refine ⟨u,hu,v,hv,t,?_⟩
 intro x hx y hy dxy
 rw [r]
 apply Nat.find_min' H
 by_cases q : 0 < det x y
 · exact ⟨x,hx,y,hy,q,rfl⟩
 · have e : det y x = -det x y := by unfold det; ring
   exact ⟨y,hy,x,hx,by omega,by rw [e,Int.natAbs_neg]⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem affine_false (_hu : u ∈ B) (ha : Active B u) (pos : 0 < det u v)
    (all : ∀ w ∈ B, det u v + det v w + det w u = 0) : False := by
 obtain ⟨r,⟨sub,len,wz⟩,_⟩ := ha
 have aux (s : List Pt) (hs : s ⊆ B) :
     det v (wt s) + det (wt s) u = -det u v * (s.length:Int) := by
   induction s with
   | nil => simp [det,wt]
   | cons w s ih =>
     have x := all w (hs List.mem_cons_self)
     have y := ih (fun z hz => hs (List.mem_cons_of_mem _ hz))
     have e : det v (wt (w::s)) + det (wt (w::s)) u =
           (det v w + det w u) + (det v (wt s) + det (wt s) u) := by
       simp only [det,wt,plus]; ring
     rw [e,y,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
     omega
 have k := aux r sub
 rw [wz] at k
 have z : det v (0,0) + det (0,0) u = 0 := by simp [det]
 rw [z] at k
 rcases Int.mul_eq_zero.mp k.symm with t|t <;> omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rank2 (hs : B.Sublist weights) (hc : Compatible d B) (ha : ∀ x ∈ B, Active B x)
    (h : d ≠ 1) (hex : ∃ u ∈ B, ∃ v ∈ B, 0 < det u v) : B.length ≤ limit d := by
 obtain ⟨u,hu,v,hv,hz,hm⟩ := minPair hex
 have up := nz_points hs hc h hu
 have vp := nz_points hs hc h hv
 have uvm := List.all_eq_true.mp (List.all_eq_true.mp maxIdx u up) v vp
 rw [if_neg (not_le.mpr hz)] at uvm
 let F := fits (normD d) u v
 have sub : B.Sublist (weights.filter F) := by
   have good : B.filter F = B := by
     apply List.filter_eq_self.mpr
     intro w hw
     unfold F fits
     simp only [decide_eq_true_eq]
     refine ⟨or_iff_not_imp_left.mpr (hm v hv w hw),or_iff_not_imp_left.mpr (hm w hw u hu),?_⟩
     have b := fit_idx hc ha hu hv hw hz
     unfold normD
     split
     · exact b
     · have bd := of_decide_eq_true (List.all_eq_true.mp uvm w (hs.subset hw))
       apply zero_dvd_iff.mpr
       by_contra x
       have c := Nat.le_of_dvd (Nat.pos_of_ne_zero x) b
       omega
   have hh := List.Sublist.filter F hs
   rwa [good] at hh
 have ck := List.all_eq_true.mp (List.all_eq_true.mp (all_checks d h) u up) v vp
 unfold possible at ck
 rw [if_neg (not_le.mpr hz)] at ck
 simp only [Bool.or_eq_true,decide_eq_true_eq] at ck
 rcases ck with cnt|aff
 · exact sub.length_le.trans cnt
 · exact (affine_false hu (ha u hu) hz
      (fun w hw => of_decide_eq_true (List.all_eq_true.mp aff w (sub.subset hw)))).elim
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem positive_dot (u : Pt) (s : List Pt) (hp : ∀ w ∈ s, 0 < dot u w) :
    (s.length:Int) ≤ dot u (wt s) := by
 induction s with
 | nil => simp [dot,wt]
 | cons w s ih =>
   have a := hp w List.mem_cons_self
   have b := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
   have e : dot u (wt (w::s)) = dot u w + dot u (wt s) := by
     simp only [dot,wt,plus]; ring
   rw [e,List.length_cons,Int.natCast_succ]
   omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rank1 (hs : B.Sublist weights) (hc : Compatible d B) (ha : ∀ x ∈ B, Active B x)
    (h : d ≠ 1) (hex : ¬∃ u ∈ B, ∃ v ∈ B, 0 < det u v) (hu : u ∈ B) :
    1 < B.length ∧ (d = 2 ∨ d = 3) ∧ B.length ≤ limit d := by
 have hp := nz_points hs hc h hu
 have col (v : Pt) (hv : v ∈ B) : det u v = 0 := by
   have p : ¬ 0 < det u v := fun a => hex ⟨u,hu,v,hv,a⟩
   have q : ¬ 0 < det v u := fun a => hex ⟨v,hv,u,hu,a⟩
   have e : det v u = -det u v := by unfold det; ring
   omega
 have exists_v : ∃ v ∈ B, dot u v ≤ 0 := by
   by_contra hh
   obtain ⟨r,⟨sub,lr,zr⟩,_⟩ := ha u hu
   have k := positive_dot u r (fun w hw => lt_of_not_ge (fun e => hh ⟨w,sub hw,e⟩))
   have hz : dot u (0,0) = 0 := by simp [dot]
   rw [zr,hz] at k
   omega
 obtain ⟨v,hv,q⟩ := exists_v
 have vp := nz_points hs hc h hv
 have ne : u ≠ v := by
   intro he
   rw [← he] at q
   have dp : ∀ x ∈ points, 0 < dot x x := by decide +kernel
   exact (dp u hp).not_ge q
 have nd : [u,v].Nodup := by simp [ne]
 have sb : [u,v] ⊆ B := by
   intro x hx
   rcases List.mem_cons.mp hx with rfl|hh
   · exact hu
   · rw [List.mem_singleton.mp hh]; exact hv
 have cnt : 2 ≤ B.length := (nd.subperm sb).length_le
 have chk := List.all_eq_true.mp (List.all_eq_true.mp opposite u hp) v vp
 rw [decide_eq_true_eq] at chk
 have sub : opp u v ⊆ B := by
   intro x hx; unfold opp at hx
   split at hx
   · simp at hx; rcases hx with rfl|rfl <;> assumption
   · split at hx <;> simp at hx <;> rcases hx with rfl|rfl <;> assumption
 have bounds : (opp u v).length = 2 ∨ (opp u v).length = 3 := by
   unfold opp; split
   · exact .inl rfl
   · split <;> exact .inr rfl
 have dv := hc _ ⟨sub,by omega,chk (col v hv) q⟩
 have dp : 0 < d := Nat.pos_of_ne_zero (by intro de; rw [de,zero_dvd_iff] at dv;omega)
 have du := Nat.le_of_dvd (by omega) dv
 have low : 6 ≤ limit d := by
   have dd : d = 2 ∨ d = 3 := by omega
   rcases dd with rfl|rfl <;> decide
 have all : B.filter (line u) = B := by
   apply List.filter_eq_self.mpr
   intro w hw
   exact decide_eq_true (show w ≠ (0,0) ∧ det u w = 0 from
     ⟨nz (nz_points hs hc h hw),col w hw⟩)
 have subl := List.Sublist.filter (line u) hs
 rw [all] at subl
 exact ⟨cnt,by omega,subl.length_le.trans
    ((of_decide_eq_true (List.all_eq_true.mp smallLines u hp)).trans low)⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem triple (ha : ∀ x ∈ B, Active B x)
    (hx : ∃ u ∈ B, ∃ v ∈ B, 0 < det u v) : 2 < B.length := by
  obtain ⟨u,hu,v,hv,pos⟩ := hx
  have ex : ∃ w ∈ B, det u v + det v w + det w u ≠ 0 := by
    by_contra! no
    exact affine_false hu (ha u hu) pos no
  obtain ⟨w,hw,hn⟩ := ex
  have uv : u ≠ v := by
    intro e
    rw [e,show det v v = 0 from by unfold det; ring] at pos
    omega
  have wu : w ≠ u := by
    intro e; apply hn; rw [e]; unfold det; ring
  have wv : w ≠ v := by
    intro e; apply hn; rw [e]; unfold det; ring
  have nd : [w,u,v].Nodup := by simp [wu,wv,uv]
  have sb : [w,u,v] ⊆ B := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  exact (nd.subperm sb).length_le
def exactCap (d : Nat) : Nat := limit d - offset d
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem bound (d : Nat) : Cap d (exactCap d) weights := by
 intro B hs hc ha ne
 by_cases h : d = 1
 · subst d; exact ⟨ne,hs.length_le⟩
 unfold exactCap
 by_cases hx : ∃ u ∈ B, ∃ v ∈ B, 0 < det u v
 · have hi := rank2 hs hc ha h hx
   have lo := triple ha hx
   have off : offset d ≤ 2 := by unfold offset; split_ifs <;> omega
   omega
 obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp ne
 obtain ⟨lo,dd,hi⟩ := rank1 hs hc ha h hx hu
 have off : offset d = 1 := by simp [offset,h,dd]
 omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem local_cap (d : Nat) : Good d (exactCap d) SO5Bound.H := weyl_local (bound d)
end SO5Cap
end


section
-- SO5Growth
open SO5Array
namespace SO5Bound
local instance (priority := high) : BEq Pt := @instBEqOfDecidableEq Pt inferInstance
def Box (A : List Pt) (p : Pt) : Prop :=
  ∃ (d : Nat) (r : List Pt), 0 < d ∧ r ⊆ A ∧ (∀ w, r.count w ≤ d) ∧
    wt r = (-(d:Int)*p.1,-(d:Int)*p.2)
def copies (d : Nat) (r : List Pt) := (List.replicate d r).flatten
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem copies_count (d : Nat) (r : List Pt) (w : Pt) :
    (copies d r).count w = d * r.count w := by
  induction d with
  | zero => simp [copies]
  | succ d ih =>
    rw [show copies (d+1) r = r ++ copies d r from by simp [copies,List.replicate_succ],
      List.count_append,ih,Nat.succ_mul,Nat.add_comm]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem copies_wt (d : Nat) (r : List Pt) :
    wt (copies d r) = ((d:Int)*(wt r).1,(d:Int)*(wt r).2) := by
  induction d with
  | zero => simp [copies,wt]
  | succ d ih =>
    rw [show copies (d+1) r = r ++ copies d r from by simp [copies,List.replicate_succ],
      wt_append,ih]
    apply Prod.ext <;> simp [plus] <;> ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem copies_sub (d : Nat) (r : List Pt) : copies d r ⊆ r := by
  intro w hw
  by_contra no
  have z := List.count_pos_iff.mpr hw
  rw [copies_count,List.count_eq_zero.mpr no,Nat.mul_zero] at z
  omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem box_move {A c : List Pt} {p : Pt} (h : Box A p) (hc : Circuit A c) :
    ∃ w ∈ A, Box (A.erase w) (plus p w) := by
  obtain ⟨d,r,hd,sub,cap,atp⟩ := h
  have pos (w : Pt) (hw : w ∈ c.toFinset) : (0:ℚ) < (c.count w:ℚ) := by
    exact_mod_cast (List.count_pos_iff.mpr (List.mem_toFinset.mp hw))
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp hc.2.1
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image c.toFinset
    (fun u => ((d - r.count u : Nat):ℚ) / (c.count u:ℚ))
    ⟨a,List.mem_toFinset.mpr ha⟩
  let b := c.count w
  have hb : 0 < b := List.count_pos_iff.mpr (List.mem_toFinset.mp hw)
  let u := d - r.count w
  let z := copies b r ++ copies u c
  have zsub : z ⊆ A := by
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact sub (copies_sub _ _ hv)
    · exact hc.1 (copies_sub _ _ hv)
  have eqcnt (v : Pt) : z.count v = b * r.count v + u * c.count v := by
    rw [show z = _ from rfl,List.count_append,copies_count,copies_count]
  have zcap (v : Pt) : z.count v ≤ b*d := by
    have aux : u * c.count v ≤ (d - r.count v) * b := by
      by_cases hv : v ∈ c.toFinset
      · have h := (div_le_div_iff₀ (pos w hw) (pos v hv)).mp (hmin v hv)
        exact_mod_cast h
      · rw [List.count_eq_zero.mpr (fun h => hv (List.mem_toFinset.mpr h)),Nat.mul_zero]
        exact Nat.zero_le _
    rw [eqcnt]
    apply (Nat.add_le_add_left aux _).trans
    rw [Nat.mul_comm _ b,← Nat.mul_add,Nat.add_sub_of_le (cap v)]
  have weq : z.count w = b*d := by
    rw [eqcnt,Nat.mul_comm u,← Nat.mul_add,Nat.add_sub_of_le (cap w)]
  have subz : (List.replicate (b*d) w).Subperm z := by
    apply List.subperm_iff_count.mpr
    intro v
    rw [List.count_replicate]
    split
    · rename_i he; rw [← beq_iff_eq.mp he,weq]
    · exact Nat.zero_le _
  obtain ⟨t,ht,hh⟩ := List.subperm_iff.mp subz
  obtain ⟨q,hq⟩ := hh.exists_perm_append
  have eq := ht.symm.trans hq
  have qcount (v : Pt) : (List.replicate (b*d) w).count v + q.count v = z.count v :=
    (List.count_append.symm.trans (eq.count_eq v).symm)
  refine ⟨w,hc.1 (List.mem_toFinset.mp hw),b*d,q,Nat.mul_pos hb hd,?_,?_,?_⟩
  · intro v hv
    have ne : v ≠ w := by
      rintro rfl
      have h := qcount v
      rw [List.count_replicate,if_pos (beq_self_eq_true v),weq] at h
      have h' := List.count_pos_iff.mpr hv
      omega
    exact (List.mem_erase_of_ne ne).mpr
      (zsub (eq.mem_iff.mpr (List.mem_append.mpr (Or.inr hv))))
  · intro v; have := qcount v; have := zcap v; omega
  · have e := wt_perm eq
    have one : List.replicate (b*d) w = copies (b*d) [w] := by
      simp [copies]
    unfold z at e
    rw [wt_append,wt_append,one,copies_wt,copies_wt,copies_wt,atp,hc.2.2] at e
    simp only [Prod.ext_iff,plus,wt,Int.add_zero,Int.mul_zero] at e
    apply Prod.ext
    · simp only [plus,Int.natCast_mul]
      rw [show (wt q).1 = b * (-(d:Int)*p.1) - b*d*w.1 from by
        push_cast at e; omega]
      ring
    · simp only [plus,Int.natCast_mul]
      rw [show (wt q).2 = b * (-(d:Int)*p.2) - b*d*w.2 from by
        push_cast at e; omega]
      ring
def Small (c : Int) (a : Seq) : Prop :=
  ∃ q : List Nat, (∀ j ∈ q, 0 < j) ∧ ∀ n : Nat, c < n → chain q a n = 0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem prop_delta {q : List Nat} {c : Int} {a : Seq} (h : ∀ n : Nat, c < n → a n = 0) :
    ∀ n : Nat, c < n → chain q a n = 0 := by
  induction q with
  | nil => exact h
  | cons k q ih =>
    intro n hn
    rw [chain,delta,ih _ (by omega),ih _ hn,Int.sub_self]
variable {a b : Seq} {c m : Int}
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_mono (h : Small m a) (le : m ≤ c) : Small c a := by
  obtain ⟨q,hq,ok⟩ := h
  exact ⟨q,hq,fun n hn => ok n (le.trans_lt hn)⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_add (ha : Small c a) (hb : Small c b) :
    Small c (fun n => a n + b n) := by
  obtain ⟨q,hq,pa⟩ := ha
  obtain ⟨r,hr,pb⟩ := hb
  refine ⟨q++r,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hq j h
    · exact hr j h
  · intro n hn
    rw [chain_add,chain_append,chain_comm q r,chain_append]
    dsimp only
    rw [prop_delta pa n hn,prop_delta pb n hn,Int.zero_add]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_sub (ha : Small c a) (hb : Small c b) :
    Small c (fun n => a n - b n) := by
  have h : Small c (fun n => -b n) := by
    obtain ⟨r,hr,pb⟩ := hb
    refine ⟨r,hr,?_⟩
    intro n hn
    rw [chain_neg]; dsimp only; rw [pb n hn,Int.neg_zero]
  simpa only [Int.sub_eq_add_neg] using small_add ha h
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_shift (h : Small m a) (k : Nat) (le : m ≤ c + k) : Small c (sh k a) := by
  obtain ⟨q,hq,ok⟩ := h
  refine ⟨q,hq,?_⟩
  intro n hn
  rw [chain_sh,sh,ok _ (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem box_finite (A : List Pt) (sub : A ⊆ weights) : {p : Pt | Box A p}.Finite := by
  let v := 2 * (A.length:Int)
  apply (Set.finite_Icc ((-v,-v):Pt) ((v,v):Pt)).subset
  rintro p ⟨d,r,hd,hr,cap,atp⟩
  have le : r.Subperm (copies d A) := by
    apply List.subperm_iff_count.mpr
    intro w
    rw [copies_count]
    by_cases hw : w ∈ r
    · exact (cap w).trans (Nat.le_mul_of_pos_right d (List.count_pos_iff.mpr (hr hw)))
    · rw [List.count_eq_zero.mpr hw]; exact Nat.zero_le _
  have el : (copies d A).length = d * A.length := by
    suffices g : ∀ k, (copies k A).length = k * A.length from g d
    intro k
    induction k with
    | zero => simp [copies]
    | succ k hi =>
      rw [show copies (k+1) A = A ++ copies k A from by simp [copies,List.replicate_succ],
        List.length_append,hi,Nat.succ_mul,Nat.add_comm]
  have e := le.length_le
  rw [el] at e
  have l : (r.length:Int) ≤ d * (A.length:Int) := by exact_mod_cast e
  have hwt : ∀ s : List Pt, s ⊆ weights → ∀ f ∈ ([Prod.fst, Prod.snd] : List (Pt → Int)),
      -(2 * (s.length:Int)) ≤ f (wt s) ∧ f (wt s) ≤ 2 * (s.length:Int) := by
    intro s hs f hf
    have aux : ∀ w ∈ weights, ∀ g ∈ ([Prod.fst,Prod.snd] : List (Pt → Int)),
        -2 ≤ g w ∧ g w ≤ 2 := by decide +kernel
    induction s with
    | nil =>
      simp at hf
      rcases hf with rfl|rfl <;> simp [wt]
    | cons w s ih =>
      have h := ih (fun _ hu => hs (List.mem_cons_of_mem _ hu))
      have g := aux w (hs List.mem_cons_self) f hf
      simp at hf
      rcases hf with rfl|rfl <;> simp only [wt,plus,List.length_cons,Int.natCast_add,
        Int.natCast_one] <;> omega
  have hr' : r ⊆ weights := fun _ h => sub (hr h)
  have x := hwt r hr' Prod.fst (by simp)
  have y := hwt r hr' Prod.snd (by simp)
  rw [atp] at x y
  have pos : 0 < (d:Int) := by omega
  change ((-v ≤ p.1 ∧ -v ≤ p.2) ∧ (p.1 ≤ v ∧ p.2 ≤ v))
  simp only [Int.neg_mul] at x y
  have ev : d * v = 2 * (d * (A.length:Int)) := by unfold v; ring
  constructor <;> constructor <;> apply Int.le_of_mul_le_mul_left _ pos <;>
    simp only [Int.mul_neg,ev] <;> omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_any (A : List Pt) (p : Pt) : ∃ n : Nat, Small n (row A p) := by
  obtain ⟨l,hl,q,hq,h⟩ := local_bound A (d:=1) (e:=A.length)
    (capOne A) p
  have nil : q = [] := by
    by_contra hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil q hn
    exact (hq i hi).2 (Nat.one_dvd i)
  subst q
  obtain ⟨n,hn⟩ := h
  refine ⟨n,reps l A.length,?_,fun k hk => hn k (by omega)⟩
  intro i hi
  have eq := (List.mem_replicate.mp hi).2
  exact eq.symm ▸ hl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem box_row (A : List Pt) (sub : A ⊆ weights) : ∀ p, Box A p → Small 0 (row A p) := by
  suffices aux : ∀ N, ∀ B : List Pt, B.length = N → B ⊆ weights →
      ∀ p, Box B p → Small 0 (row B p) from aux _ A rfl sub
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro A hlen sub
    by_cases hc : ∃ c, Circuit A c
    · obtain ⟨c,hc⟩ := hc
      choose f hf using small_any A
      obtain ⟨n,hn⟩ := ((box_finite A sub).image f).bddAbove
      have init (p) (hp : Box A p) : Small n (row A p) := by
        have l : f p ≤ n := hn (Set.mem_image_of_mem _ hp)
        exact small_mono (hf p) (by omega)
      clear hn
      induction n with
      | zero => exact init
      | succ n hi =>
        apply hi
        intro p hp
        obtain ⟨w,hw,hb⟩ := box_move hp hc
        have lt : (A.erase w).length < A.length := by
          rw [List.length_erase_of_mem hw]
          have := List.length_pos_of_mem hw
          omega
        have hu := ih _ (lt.trans_eq hlen) (A.erase w) rfl (fun _ h => sub (List.erase_subset h)) _ hb
        have hv := init (plus p w) (by
          obtain ⟨d,s,hd,hs,cap,atp⟩ := hb
          exact ⟨d,s,hd,fun _ h => List.erase_subset (hs h),cap,atp⟩)
        have hi' := small_sub (small_shift (c:=n) hv 1 (by omega))
          (small_shift (c:=n) hu 1 (by omega))
        convert hi' using 1
        funext k
        rw [sh,sh,peel hw]
        rw [show minus (plus p w) w = p from by simp [plus,minus]]
        omega
    · rintro p ⟨d,r,hd,hr,_,eq⟩
      refine ⟨[],by simp,?_⟩
      intro k hk
      change row A p k = 0
      by_contra bad
      obtain ⟨v,hv,hl,hp⟩ := witness A k p bad
      apply hc
      refine ⟨r ++ copies d v,?_,?_,?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with h|h
        · exact hr h
        · exact hv (copies_sub _ _ h)
      · obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp
          (show 0 < v.length from by omega)
        have cm : 0 < (copies d v).count w := by
          rw [copies_count]; exact Nat.mul_pos hd (List.count_pos_iff.mpr hw)
        exact List.length_pos_iff_exists_mem.mpr
          ⟨w,List.mem_append.mpr (Or.inr (List.count_pos_iff.mp cm))⟩
      · rw [wt_append,eq,copies_wt,hp]; simp [plus]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem listed_box (p : Pt) (r : List Pt) (hs : r ⊆ weights) (nd : r.Nodup)
    (he : wt r = (-p.1,-p.2)) : Box weights p := by
  exact ⟨1,r,by decide,hs,fun w => List.nodup_iff_count_le_one.mp nd w,by simpa using he⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_H : Small 0 H := by
  have base (p : Pt) (r : List Pt) (hs : r ⊆ weights) (nd : r.Nodup)
      (he : wt r = (-p.1,-p.2)) : Small 0 (fun n => P n p) :=
    box_row weights (fun _ h => h) p (listed_box p r hs nd he)
  have a := base (0,0) [] (by decide) (by decide) (by decide)
  have b := base (0,1) [(0,-1)] (by decide) (by decide) (by decide)
  have c := base (1,1) [(-1,-1)] (by decide) (by decide) (by decide)
  have d := base (1,2) [(-1,-2)] (by decide) (by decide) (by decide)
  have e := base (2,2) [(-2,-2)] (by decide) (by decide) (by decide)
  have f := base (0,3) [(0,-1),(0,-2)] (by decide) (by decide) (by decide)
  have g := base (1,3) [(-1,-1),(0,-2)] (by decide) (by decide) (by decide)
  have hd : Small 0 (fun n => 2 * P n (1,2)) := by
    simpa only [two_mul] using small_add d d
  have eq : H = fun n => folded (P n) := funext seven
  rw [eq]
  exact small_add (small_sub (small_sub (small_add (small_sub (small_sub a b) c) hd) e) f) g
end SO5Bound
end


section
-- SO5Control
namespace SO5Bound
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reduce_tail {a : Seq} {c : Int} (ha : Van a) (b : Small c a) :
    ∀ n : Nat, c < n → a n = 0 := by
  obtain ⟨q,hq,hd⟩ := b
  induction q with
  | nil => exact hd
  | cons k q ih =>
    have pk := hq k List.mem_cons_self
    apply ih (fun j hj => hq j (List.mem_cons_of_mem _ hj))
    obtain ⟨N,hN⟩ := vanChain ha q
    intro n hn
    have eq : ∀ t : Nat, chain q a (n + k*t) = chain q a n := by
      intro t
      induction t with
      | zero => simp
      | succ t ht =>
        have u := hd (n+k*t) (by omega)
        rw [chain,delta] at u
        rw [Nat.mul_succ,← Nat.add_assoc]
        omega
    have hi := Nat.le_mul_of_pos_left (N+1) pk
    exact (eq (N+1)).symm.trans (hN _ (by omega))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem control (r : List Nat) (h : Van (chain r H)) :
    ∀ n > 0, chain r H n = 0 := by
  have sm : Small 0 (chain r H) := by
    obtain ⟨q,hq,hd⟩ := small_H
    exact ⟨q,hq,by rw [chain_comm]; exact prop_delta hd⟩
  exact fun n hn => reduce_tail h sm n (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rational_bound : ∃ L : Nat, 0 < L ∧ ∀ n > 0, chain (reps L 35) H n = 0 := by
  obtain ⟨L,hL,h⟩ := unconditional
  exact ⟨L,hL,control _ h⟩
end SO5Bound
end


section
-- SO5Finite
namespace SO5Rec
open SO5Audit SO5Bound SO5Array
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem adequate (k : Nat) : SO5Cap.exactCap k ≤ multiples k steps := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    cases k with
    | zero => decide +kernel
    | succ k =>
      cases k with
      | zero => decide +kernel
      | succ k =>
        cases k with
        | zero => decide +kernel
        | succ k =>
          cases k with
          | zero => decide +kernel
          | succ k =>
            cases k with
            | zero => decide +kernel
            | succ k =>
              cases k with
              | zero => decide +kernel
              | succ k =>
                cases k with
                | zero => decide +kernel
                | succ k =>
                  cases k with
                  | zero => decide +kernel
                  | succ k =>
                    cases k with
                    | zero => decide +kernel
                    | succ k =>
                      cases k with
                      | zero => decide +kernel
                      | succ k =>
                        cases k with
                        | zero => decide +kernel
                        | succ k =>
                          cases k with
                          | zero => decide +kernel
                          | succ k =>
                            cases k with
                            | zero => decide +kernel
                            | succ k =>
                                                          simp [SO5Cap.exactCap, SO5Cap.limit]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem step_tail : Van (conv (binomials steps) SO5Audit.H) :=
  assemble _ _ steps_pos (fun k _ => ⟨SO5Cap.exactCap k,adequate k,SO5Cap.local_cap k⟩)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cutoff477 : ∀ n > 477, conv (binomials steps) SO5Audit.H n = 0 := by
  have ev := (van_iff _ steps_pos SO5Audit.H).mpr step_tail
  have hd := from_cutoff _ steps_pos SO5Audit.H 0 (control _ ev)
  rw [sum_steps] at hd
  exact fun n hn => hd n (by omega)
def computed (k : Nat) : Int := folded (runs 478 plan k)
def numerator : List Int := truncation (conv (binomials steps) computed) 478
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem computed_eq (k : Nat) (hk : k < 478) : computed k = SO5Audit.H k := by
  unfold computed SO5Audit.H
  rw [exact_run _ _ hk,seven]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem numerator_length : numerator.length = 478 := by
  have tr (m : Nat) (f : Seq) : (truncation f m).length = m := by
    induction m generalizing f with
    | zero => rfl
    | succ m ih => rw [truncation,List.length_cons,ih]
  exact tr _ _
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem finite_rational (n : Nat) :
    conv (binomials steps) SO5Audit.H n = coeff numerator n := by
  rw [numerator,truncation_spec]
  split
  · rename_i hn
    exact conv_congr _ (fun k hk => (computed_eq k (by omega)).symm)
  · rename_i hn; exact cutoff477 n (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem finite_torus (l : List Pt) (f : Tab)
    (hl : D (char l) = alt 7 5) (hf : den l f = one) (n : Nat) :
    conv (binomials steps) (torus f) n = coeff numerator n := by
  rw [((character_and_series _ _).mp ⟨hl,hf⟩).2]
  exact finite_rational n
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem denominator_head : binomials steps = 1 :: (binomials steps).tail := by
  have hh := const_one steps
  cases h : binomials steps with
  | nil => rw [h,coeff] at hh; contradiction
  | cons x xs =>
    rw [h,coeff] at hh
    rw [hh,List.tail_cons]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem finite_unique (f : Seq) (hf : ∀ n, conv (binomials steps) f n = coeff numerator n) :
    f = SO5Audit.H := by
  have e (n : Nat) :
      conv (binomials steps) f n = conv (binomials steps) SO5Audit.H n :=
    (hf n).trans (finite_rational n).symm
  rw [denominator_head] at e
  exact funext (conv_cancel _ e)
def prefix478 : Prop := ∀ k < 478, computed k = coeff hList k
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem candidate_short (n : Nat) (hn : 477 < n) :
    conv (binomials steps) candidate n = 0 := by
  have eq : conv qList candidate = coeff aList := funext candidate_exact
  have ar := sizes.2.1
  have rr := degrees.2
  rw [cover_factor,pMul_ok,eq,conv_vanish _ _ _ (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem printed_iff :
    (∀ n, conv Qfact SO5Audit.H n = coeff aList n) ↔ prefix478 := by
  rw [q_factors]
  constructor
  · intro h k hk
    exact (computed_eq k hk).trans ((unique h candidate_exact k).trans (candidate_valid.1 k (by omega)))
  · intro h
    have eq : candidate = SO5Audit.H := by
      apply finite_unique
      intro n
      rw [← finite_rational]
      by_cases hn : 477 < n
      · rw [candidate_short n hn,cutoff477 _ hn]
      · apply conv_congr
        intro i hi
        exact (candidate_valid.1 i (by omega)).trans
          ((h i (by omega)).symm.trans (computed_eq _ (by omega)))
    rw [← eq]
    exact candidate_exact
end SO5Rec
end


section
-- SO5Orbit199
namespace SO5Rec
open SO5Audit SO5Bound SO5Array
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cutoff198 : ∀ n > 198, conv (binomials steps) SO5Audit.H n = 0 := by
  have ev := (van_iff _ steps_pos SO5Audit.H).mpr step_tail
  have hd := from_cutoff _ steps_pos SO5Audit.H 0 (control _ ev)
  rw [sum_steps] at hd
  exact hd
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem candidate198 (n : Nat) (hn : 198 < n) :
    conv (binomials steps) candidate n = 0 := by
  have eq : conv qList candidate = coeff aList := funext candidate_exact
  have ar := sizes.2.1
  have rr := degrees.2
  rw [cover_factor,pMul_ok,eq,conv_vanish _ _ _ (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem orbit_of_199 (h : ∀ k ≤ 198, folded (P k) = coeff hList k) : orbitPrefix := by
  have eq : candidate = SO5Audit.H := by
    apply finite_unique
    intro n
    rw [← finite_rational]
    by_cases hn : 198 < n
    · rw [candidate198 n hn,cutoff198 _ hn]
    · apply conv_congr
      intro i hi
      exact (candidate_valid.1 i (by omega)).trans
        ((h i (by omega)).symm.trans (seven i).symm)
  intro k hk
  rw [exact_run 494 k (by omega),←seven]
  change SO5Audit.H k = _
  rw [← eq]
  exact candidate_valid.1 k hk
end SO5Rec
end


section
-- SO5Closed
namespace SO5Rec
open SO5Audit SO5Array
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem numerator_unit : coeff numerator 0 = 1 := by
  have h : SO5Audit.H 0 = 1 := (seven 0).trans start
  rw [← finite_rational,conv_zero,const_one,h,Int.one_mul]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem closed_torus :
    (∃ l f, D (char l) = alt 7 5 ∧ den l f = one) ∧
    (binomials steps).length = 199 ∧ coeff (binomials steps) 0 = 1 ∧
    numerator.length = 478 ∧ coeff numerator 0 = 1 ∧
    ∀ l f, D (char l) = alt 7 5 → den l f = one →
      ∀ g : Nat → Int, (∀ n, conv (binomials steps) g n = coeff numerator n) ↔
          g = torus f := by
  refine ⟨torus_algorithm.1,degrees.1,const_one _,numerator_length,numerator_unit,?_⟩
  intro l f hl hf g
  constructor
  · intro eq
    exact (finite_unique g eq).trans (finite_unique _ (finite_torus _ _ hl hf)).symm
  · intro eq; rw [eq]
    exact finite_torus _ _ hl hf
end SO5Rec
end


section
-- TorusSeries
open MeasureTheory SO5Array SO5Audit SO5Rec
open scoped SO5Haar
noncomputable section
namespace TorusSeries
def poly : List Int → PowerSeries ℂ
  | [] => 0
  | a::r => PowerSeries.C (a:ℂ) + PowerSeries.X * poly r
def toPS (f : Nat → Int) : PowerSeries ℂ := PowerSeries.mk fun n => (f n:ℂ)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem poly_coeff (l : List Int) (n : Nat) :
    PowerSeries.coeff n (poly l) = (coeff l n : ℂ) := by
 induction l generalizing n with
 | nil => simp [poly,coeff]
 | cons a r ih =>
   cases n with
   | zero => simp only [poly, map_add,PowerSeries.coeff_zero_X_mul,add_zero,
       PowerSeries.coeff_zero_C, coeff]
   | succ n => simp only [poly, map_add, coeff, PowerSeries.coeff_succ_X_mul,
       PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false, zero_add, ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conv_mul (l : List Int) (f : Nat → Int) (n : Nat) :
    PowerSeries.coeff n (poly l * toPS f) = (conv l f n : ℂ) := by
 induction l generalizing n with
 | nil => simp [poly,conv]
 | cons a r ih =>
   have hf (j : Nat) : PowerSeries.coeff j (toPS f) = (f j:ℂ) := PowerSeries.coeff_mk _ _
   rw [poly,add_mul,mul_assoc, map_add,PowerSeries.coeff_C_mul,hf]
   cases n with
   | zero => simp only [PowerSeries.coeff_zero_X_mul, add_zero, conv,Int.cast_mul]
   | succ n => simp only [PowerSeries.coeff_succ_X_mul,ih,conv,Int.cast_add,Int.cast_mul]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rational {q a : List Int} {f : Nat → Int}
    (hq : coeff q 0 = 1) (e : ∀ n, conv q f n = coeff a n) :
    toPS f = poly a * (poly q)⁻¹ := by
 have unit : PowerSeries.constantCoeff (poly q) ≠ 0 := by
   rw [← PowerSeries.coeff_zero_eq_constantCoeff,poly_coeff,hq,Int.cast_one]
   exact one_ne_zero
 have eq : poly q * toPS f = poly a :=
   PowerSeries.ext fun n => by rw [conv_mul,e,poly_coeff]
 rw [← eq,mul_comm (poly q),mul_assoc,PowerSeries.mul_inv_cancel _ unit,mul_one]
def integralPS (l : List Pt) : PowerSeries ℂ := PowerSeries.mk fun n =>
  ∫ z, SO5Haar.D z * PowerSeries.coeff n (SO5Haar.gen l z) ∂SO5Haar.μ
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem integral_eq (l : List Pt) (hl : D (char l) = alt 7 5) :
    integralPS l = toPS H := by
 apply PowerSeries.ext
 intro n
 rw [integralPS,toPS,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
 change (∫ z, SO5Haar.D z * SO5Haar.slice l n z ∂SO5Haar.μ) = _
 rw [SO5Haar.torus_all,permute ((character_iff l).mp hl)]
 rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem finite_fraction (l : List Pt) (hl : D (char l) = alt 7 5) :
    integralPS l = poly numerator * (poly (binomials steps))⁻¹ := by
 rw [integral_eq l hl]
 exact rational (const_one _) finite_rational
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem concrete_integral :
    integralPS weights = poly numerator * (poly (binomials steps))⁻¹ :=
  finite_fraction weights characterB2
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem from_prefix (h : orbitPrefix) :
    integralPS weights = poly aList * (poly Qfact)⁻¹ := by
 rw [integral_eq weights characterB2]
 apply rational
 · rw [q_factors]; exact normalizations.1
 · apply printed_iff.mpr
   intro k hk
   rw [computed_eq k hk]
   have h0 := h k (by omega)
   rw [exact_run 494 k (by omega)] at h0
   exact (seven k).trans h0
end TorusSeries
end
end


section
-- SO5BezoutData
namespace SO5Reduced
open SO5Audit
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem nonzero_scalar : resultantFactor ≠ 0 := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem bezout_data :
    pAdd (pMul left aList) (pMul right qList) = resultantFactor :: List.replicate 314 0 := by
  decide +kernel
end SO5Reduced
end


section
-- SO5Reduced


noncomputable section
namespace SO5Reduced
open SO5Audit SO5Array TorusSeries
open scoped Polynomial
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem form_coeff (l : List Int) (n : Nat) :
    (form l).coeff n = (SO5Audit.coeff l n:ℂ) := by
 induction l generalizing n with
 | nil => simp [form,SO5Audit.coeff]
 | cons a p ih =>
   cases n with
   | zero => simp only [form,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero, 
       Polynomial.coeff_C,ite_true, add_zero, SO5Audit.coeff]
   | succ n => simp only [form,Polynomial.coeff_add,Polynomial.coeff_X_mul,
       Polynomial.coeff_C,Nat.succ_ne_zero,ite_false,zero_add,SO5Audit.coeff,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem form_cast (l : List Int) : (form l : PowerSeries ℂ) = poly l := by
 apply PowerSeries.ext
 intro n
 rw [Polynomial.coeff_coe,form_coeff,poly_coeff]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem form_add (l r : List Int) : form (pAdd l r) = form l + form r := by
 induction l generalizing r with
 | nil => simp [pAdd,form]
 | cons a l ih =>
   cases r with
   | nil => simp [pAdd,form]
   | cons b r =>
     rw [pAdd,form,ih,form,form,Int.cast_add,map_add]
     ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem form_scale (c : Int) (l : List Int) :
    form (pScale c l) = Polynomial.C (c:ℂ) * form l := by
 induction l with
 | nil => simp [pScale,form]
 | cons a l ih =>
   rw [pScale,form,ih,form,Int.cast_mul,map_mul]
   ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem form_mul (l r : List Int) : form (pMul l r) = form l * form r := by
 induction l with
 | nil => simp [pMul,form]
 | cons a l ih =>
   rw [pMul,form_add,form_scale,form,form,ih,Int.cast_zero,map_zero]
   ring
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem empty_tail (k : Nat) : form (List.replicate k 0) = 0 := by
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [List.replicate_succ,form,ih,Int.cast_zero,map_zero,mul_zero,add_zero]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reduced : IsCoprime (form aList) (form Qfact) := by
 rw [q_factors]
 let c : ℂ := (resultantFactor:ℂ)
 have nz : c ≠ 0 := Int.cast_ne_zero.mpr nonzero_scalar
 have eq := congrArg form bezout_data
 rw [form_add,form_mul,form_mul,form,empty_tail,mul_zero,add_zero] at eq
 refine ⟨Polynomial.C (c⁻¹) * form left,Polynomial.C (c⁻¹) * form right,?_⟩
 rw [mul_assoc,mul_assoc,← mul_add,eq,← map_mul,inv_mul_cancel₀ nz,map_one]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem degrees : (form aList).natDegree = 140 ∧ (form Qfact).natDegree = 175 := by
 rw [q_factors]
 have lenA : aList.length = 141 := by decide +kernel
 have lenQ : qList.length = 176 := by decide +kernel
 constructor
 · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
   · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
     intro n hn; rw [form_coeff,coeff_vanish aList n (by omega),Int.cast_zero]
   · rw [form_coeff,normalizations.2.2.2.2.1,Int.cast_one]; exact one_ne_zero
 · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
   · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
     intro n hn; rw [form_coeff,coeff_vanish qList n (by omega),Int.cast_zero]
   · rw [form_coeff,normalizations.2.1,Int.cast_neg,Int.cast_one]; simp
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem from_data (h : orbitPrefix) :
    IsCoprime (form aList) (form Qfact) ∧
    (form aList).natDegree = 140 ∧ (form Qfact).natDegree = 175 ∧
    integralPS weights = (form aList:PowerSeries ℂ) * (form Qfact:PowerSeries ℂ)⁻¹ := by
 rw [form_cast,form_cast]
 exact ⟨reduced,degrees.1,degrees.2,from_prefix h⟩
end SO5Reduced
end
end


section
-- AnswerAssembly
open SO5Array SO5Audit SO5Reduced TorusSeries MeasureTheory
open scoped SO5Haar
noncomputable section
namespace MO302339
def answer : Prop :=
  (∃ l, D (char l) = alt 7 5) ∧
  IsCoprime (form aList) (form Qfact) ∧
  (form aList).natDegree = 140 ∧
  (form Qfact).natDegree = 175 ∧
  (form Qfact).coeff 0 = 1 ∧
  (form aList).coeff 0 = 1 ∧
  ∀ l, D (char l) = alt 7 5 →
    (PowerSeries.mk (fun n =>
       ∫ z, SO5Haar.D z * PowerSeries.coeff n (SO5Haar.gen l z) ∂SO5Haar.μ)) =
      (form aList : PowerSeries ℂ) * (form Qfact : PowerSeries ℂ)⁻¹
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem answer_of_prefix (h : orbitPrefix) : answer := by
 obtain ⟨hc,ha,hq,main⟩ := from_data h
 refine ⟨⟨weights,characterB2⟩,hc,ha,hq,?_,?_,?_⟩
 · rw [form_coeff,q_factors,normalizations.1,Int.cast_one]
 · rw [form_coeff,normalizations.2.2.2.1,Int.cast_one]
 · intro l hl
   change integralPS l = _
   rw [integral_eq l hl, ← integral_eq weights characterB2]
   exact main
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem integral_shape (n : Nat) :
    ∫ z, SO5Haar.D z * PowerSeries.coeff n (SO5Haar.gen weights z) ∂SO5Haar.μ =
      (folded (runs (n+1) plan n) : ℂ) := by
 rw [exact_run _ _ (by omega)]
 exact SO5Haar.b2_all_degrees n
end MO302339
end
end


section
-- Direction
namespace Line
open SO5Array SO5Audit
def plane (p a : Nat) (w : Pt) : Nat :=
  ((if a=p then w.2 else w.1+(a:Int)*w.2) % p).toNat
def initial (p a : Nat) : Tab
| 0, w => if plane p a w = 0 then 1 else 0
| _+1, _ => 0
def ray (p a : Nat) : List Pt → Tab
| [] => initial p a
| w::l => geo w (ray p a l)
def grow (g : Nat → Nat) : Nat → Nat
| 0 => g 0
| n+1 => g (n+1) + grow g n
def cap : List Pt → Nat → Nat
| [] => fun n => if n = 0 then 1 else 0
| _::l => grow (cap l)
def packet (p a k : Nat) : Int :=
  let W := ray p a weights k
  if a=0 ∨ a=p ∨ a=1 ∨ a+1=p then folded W else
  folded W + folded (fun z => W (Y z)) + folded (fun z => W (S z)) +
    folded (fun z => W (Y (S z)))
def total (p k : Nat) : List Nat → Int
| [] => 0
| a::l => packet p a k + total p k l
end Line
end


section
-- DirectionReps
namespace Line
def reps : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23,24,25,26,27,29,32,33,34,36,39,40,41,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,66,68,69,73,75,76,77,78,79,80,81,83,86,87,88,89,90,91,94,95,97,98,99,101,102,103,104,109,111,114,116,117,118,119,120,121,125,126,134,138,139,142,148,153,155,159,161,165,168,170,184,186,418,419]
end Line
end


section
-- RadonData
open SO5Array Line
namespace Radon
def pairs : List (Nat × Nat) := [(0,0),(1,1),(2,210),(3,140),(4,105),(5,84),(6,70),(7,60),(8,262),(9,326),(10,42),(11,381),(12,35),(13,129),(14,30),(15,28),(16,131),(17,74),(18,163),(19,397),(20,21),(23,164),(24,227),(25,352),(26,274),(27,388),(29,289),(32,275),(33,127),(34,37),(36,291),(39,43),(40,220),(41,92),(44,200),(45,149),(46,82),(47,107),(48,323),(49,248),(50,176),(51,304),(52,137),(53,253),(54,194),(55,160),(56,217),(57,272),(58,354),(59,348),(61,158),(62,196),(63,286),(64,347),(66,273),(68,228),(69,334),(73,287),(75,257),(76,204),(77,234),(78,231),(79,122),(80,110),(81,269),(83,313),(86,229),(87,236),(88,100),(89,113),(90,284),(91,198),(94,263),(95,247),(97,108),(98,124),(99,182),(101,307),(102,152),(103,179),(104,278),(109,296),(111,151),(114,136),(116,177),(117,154),(118,174),(119,250),(120,213),(121,187),(125,238),(126,143),(134,197),(138,167),(139,208),(142,180),(148,218),(153,241),(155,246),(159,224),(161,203),(165,193),(168,212),(170,175),(184,230),(186,205),(418,418),(419,0)]
def singletonD (a : Nat) : Prop := a=0 ∨ a=419 ∨ a=1 ∨ a+1=419
def orbit (z : Nat × Nat) : List Nat :=
  let a := z.1
  if a=0 ∨ a=419 ∨ a=1 ∨ a+1=419 then [a] else [a,419-a,z.2,419-z.2]
def valid (z : Nat × Nat) : Bool :=
  let a := z.1
  let b := z.2
  decide ((a=0 ∨ a=419 ∨ a=1 ∨ a+1=419) ∨ (0<a ∧ a<419 ∧ 0<b ∧ b<419 ∧ (a*b)%419=1))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reps_cert : pairs.map Prod.fst = reps := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reciprocals : pairs.all valid = true := by decide +kernel
def radix (l : List Nat) : Nat → List Nat
 | 0 => l
 | n+1 =>
   let a := radix l n
   let p := fun i : Nat => !(i.testBit n)
   a.filter p ++ a.filter (fun x => !p x)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem radix_perm (l : List Nat) (n : Nat) : (radix l n).Perm l := by
 induction n with
 | zero => exact .refl _
 | succ n ih =>
   rw [radix]
   exact (List.filter_append_perm _ _).trans ih
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem coverage : (pairs.flatMap orbit).Perm (List.range 420) := by
 apply (radix_perm (pairs.flatMap orbit) 10).symm.trans
 apply List.Perm.of_eq
 decide +kernel
end Radon
end


section
-- Radon
open SO5Array Line
namespace Radon
abbrev R := ZMod 419
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem plane_zero (a : Nat) (ha : a < 419) (w : Pt) :
    plane 419 a w = 0 ↔ (w.1:R) + (a:R)*w.2 = 0 := by
 have k : (((w.1+(a:Int)*w.2):Int):R) = (w.1:R)+(a:R)*w.2 := by simp
 rw [← k,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
 unfold plane; rw [if_neg (ne_of_lt ha)]
 change ((w.1+(a:Int)*w.2)%419).toNat = 0 ↔ (w.1+(a:Int)*w.2)%419=0
 omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small (x : Int) (h : x.natAbs < 419) : (x:R)=0 ↔ x=0 := by
 rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
 constructor
 · intro hd; by_contra hx; exact (not_le.mpr h) (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd)
 · intro hx; simp [hx]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem unique_slope (w : Pt) (hy : (w.2:R) ≠ 0) :
    ∃ b : Nat, b < 419 ∧ ∀ a : Nat, a < 419 → (plane 419 a w = 0 ↔ a=b) := by
 have pr : Nat.Prime 419 := by decide +kernel
 let y := (w.2:R)
 have unit : IsUnit y := by
   have c := (ZMod.isUnit_iff_coprime y.val 419).mpr
     (Nat.Coprime.symm (pr.coprime_iff_not_dvd.mpr (fun hd =>
      hy ((ZMod.natCast_zmod_val y).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)))))
   rwa [ZMod.natCast_zmod_val] at c
 let x := (w.1:R)
 let b := -x*y⁻¹
 have bi : b*y = -x := by
   change (-x*y⁻¹)*y = -x
   rw [mul_assoc,mul_comm y⁻¹,ZMod.mul_inv_of_unit y unit,mul_one]
 refine ⟨b.val,ZMod.val_lt b,?_⟩
 intro a ha
 rw [plane_zero a ha]
 change x+(a:R)*y=0 ↔ a=b.val
 constructor
 · intro h
   have av : (a:R) = b := by
     have m : (a:R)*y = b*y := by rw [bi]; exact eq_neg_of_add_eq_zero_right h
     have eq := congrArg (fun i : R => i*y⁻¹) m
     simpa only [mul_assoc,ZMod.mul_inv_of_unit y unit,mul_one] using eq
   exact (ZMod.val_natCast_of_lt ha).symm.trans (congrArg ZMod.val av)
 · intro h; rw [h,ZMod.natCast_zmod_val,bi,add_neg_cancel]
def allLines (w : Pt) : Int := ((List.range 420).map (fun a => initial 419 a 0 w)).sum
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem base (w : Pt) (hx : w.1.natAbs < 419) (hy : w.2.natAbs < 419) :
    allLines w = 419 * one 0 w + 1 := by
 unfold allLines
 rw [show 420 = Nat.succ 419 from rfl,List.range_succ,List.map_append,List.sum_append]
 have inf : initial 419 419 0 w = (if w.2=0 then 1 else 0) := by
   simp only [initial,plane,ite_true]
   change (if (w.2 % 419).toNat = 0 then (1:Int) else 0) = _
   have h : (w.2 % 419).toNat = 0 ↔ w.2 = 0 := by omega
   simp only [h]
 rw [List.map_singleton,List.sum_singleton,inf]
 by_cases h : w.2 = 0
 · have e : (List.range 419).map (fun a => initial 419 a 0 w) =
       (List.range 419).map (fun _ => if w.1=0 then (1:Int) else 0) := by
     apply List.map_congr_left
     intro a ha
     simp only [initial,plane_zero a (List.mem_range.mp ha),h,Int.cast_zero,mul_zero,add_zero,small _ hx]
   rw [e, List.map_const',List.sum_replicate,List.length_range]
   by_cases f : w.1=0
   · simp [one,Prod.ext_iff,f,h]
   · simp [one,Prod.ext_iff,f,h]
 · obtain ⟨b,bh,eq⟩ := unique_slope w (mt (small _ hy).mp h)
   have e : (List.range 419).map (fun a => initial 419 a 0 w) =
       (List.range 419).map (fun a => if a=b then (1:Int) else 0) := by
     apply List.map_congr_left
     intro a ha; simp only [initial,eq a (List.mem_range.mp ha)]
   rw [e,List.sum_map_ite_eq (List.range 419) (fun _ => (1:Int)) (fun _ => 0) b,
       List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr bh)]
   simp [one,Prod.ext_iff,h,List.map_const']
def allRows (l : List Pt) (k : Nat) (w : Pt) : Int :=
  ((List.range 420).map (fun a => ray 419 a l k w)).sum
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem recover (l : List Pt) (hl : Bounded l) (k : Nat) (p : Pt)
    (hx : p.1.natAbs + 2*k < 419) (hy : p.2.natAbs + 2*k < 419) :
    allRows l k p = 419 * series l k p + (cap l k:Int) := by
 induction l generalizing k p with
 | nil =>
   cases k with
   | zero => exact base p hx hy
   | succ k => simp [allRows,ray,initial,one,series,cap,List.map_const']
 | cons w l ih =>
   have hw := hl w List.mem_cons_self
   unfold square at hw
   have hs : Bounded l := fun x h => hl x (List.mem_cons_of_mem _ h)
   induction k generalizing p with
   | zero => exact ih hs _ p hx hy
   | succ k iu =>
     have m : allRows (w::l) (k+1) p =
       allRows l (k+1) p + allRows (w::l) k (minus p w) := by
       unfold allRows
       simp only [ray,geo,List.sum_map_add]
     rw [m,ih hs _ p hx hy,iu _ (by simp only [minus]; omega) (by simp only [minus]; omega)]
     simp only [series,geo,cap,grow,Int.natCast_add]
     omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem sumFold (z : List Nat) (F : Nat → Pt → Int) :
    (z.map (fun i => folded (F i))).sum =
      folded (fun x => (z.map (fun i => F i x)).sum) := by
 induction z with
 | nil => simp [folded]
 | cons a z ih =>
   rw [List.map_cons,List.sum_cons,ih]
   simp only [folded,List.map_cons,List.sum_cons]
   omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem recoverFold (k : Nat) (hk : k ≤ 198) :
    ((List.range 420).map (fun i => folded (ray 419 i weights k))).sum =
    419 * folded (P k) := by
 have hb : Bounded weights := by
   intro w hw
   by_contra h
   have e := char_support w h
   have eq : weights.count w = 0 := by unfold char at e; omega
   exact List.count_eq_zero.mp eq hw
 rw [sumFold (List.range 420) (fun i => ray 419 i weights k)]
 change folded (allRows weights k) = _
 unfold folded
 simp (disch := (simp only [Int.natAbs_zero] <;> omega)) only [recover weights hb]
 unfold P
 omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem permuted {l r : List Pt} (h : l.Perm r) (a : Nat) :
    ray 419 a l = ray 419 a r := by
 induction h with
 | nil => rfl
 | cons w h ih => simp only [ray,ih]
 | swap u v t => simp only [ray]; apply gc
 | trans h e ih ie => exact ih.trans ie
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem lift_transform (a b : Nat) (s : Pt → Pt)
    (lin : ∀ p w, minus (s p) (s w) = s (minus p w))
    (fixed : ∀ p, plane 419 a (s p) = 0 ↔ plane 419 b p = 0)
    (h : (weights.map s).Perm weights) (k : Nat) :
    (fun x => ray 419 a weights k (s x)) = ray 419 b weights k := by
 have aux (l : List Pt) (n : Nat) (x : Pt) :
    ray 419 a (l.map s) n (s x) = ray 419 b l n x := by
   induction l generalizing n x with
   | nil =>
     cases n with
     | zero => simp only [List.map_nil,ray,initial,fixed]
     | succ n => rfl
   | cons w l ih =>
     induction n generalizing x with
     | zero => exact ih 0 x
     | succ n iu =>
       rw [List.map_cons,ray,ray,geo,geo,ih,lin]
       exact congrArg (fun i : Int => ray 419 b l (n+1) x + i) (iu (minus x w))
 funext x
 rw [← permuted h a]
 exact aux weights k x
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem y_symm {a : Nat} (ha : 0 < a) (ha' : a < 419) (k : Nat) :
    (fun x => ray 419 a weights k (Y x)) = ray 419 (419-a) weights k := by
 apply lift_transform
 · intro p w; simp [minus,Y]; omega
 · intro p
   rw [plane_zero a ha',plane_zero (419-a) (by omega)]
   simp only [Y,Int.cast_neg,Nat.cast_sub ha'.le,ZMod.natCast_self,zero_sub,
     neg_mul,mul_neg]
 · decide
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem s_symm {a b : Nat} (ha : a < 419) (hb : b < 419) (ab : (a:R)*b=1) (k : Nat) :
    (fun x => ray 419 a weights k (S x)) = ray 419 b weights k := by
 apply lift_transform
 · intro p w; rfl
 · intro p
   rw [plane_zero a ha,plane_zero b hb]
   have E : ((S p).1:R)+a*(S p).2 = (a:R)*(p.1+(b:R)*p.2) := by
     simp only [S,mul_add,← mul_assoc,ab,one_mul,add_comm]
   rw [E]
   constructor
   · intro h
     have r := congrArg (fun i : R => (b:R)*i) h
     have ba : (b:R)*a = 1 := (mul_comm _ _).trans ab
     simpa only [← mul_assoc,ba,one_mul,mul_zero] using r
   · intro h; rw [h,mul_zero]
 · decide
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem onePacket (z : Nat × Nat) (hz : valid z = true) (k : Nat) :
    packet 419 z.1 k =
     ((orbit z).map fun a => folded (ray 419 a weights k)).sum := by
 rcases z with ⟨a,b⟩
 simp only [packet,orbit]
 split
 · simp
 · rename_i h
   simp only [valid,decide_eq_true_eq] at hz
   obtain ⟨ha,ha',hb,hb',hc⟩ := hz.resolve_left h
   have ab : (a:R)*b = 1 := by
     rw [← Nat.cast_mul,← ZMod.natCast_mod (a*b) 419,hc,Nat.cast_one]
   have negab : ((419-a:Nat):R)*((419-b:Nat):R) = 1 := by
     rw [Nat.cast_sub ha'.le,Nat.cast_sub hb'.le,ZMod.natCast_self,zero_sub,zero_sub,
       neg_mul_neg,ab]
   have ys : (fun x => ray 419 a weights k (Y (S x))) = ray 419 (419-b) weights k := by
     funext x
     exact (congrFun (y_symm ha ha' k) (S x)).trans
       (congrFun (s_symm (by omega) (by omega) negab k) x)
   rw [y_symm ha ha' k,s_symm ha' hb' ab k,ys]
   simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
   omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem blockTotal (L : List (Nat × Nat)) (h : L.all valid = true) (k : Nat) :
    total 419 k (L.map Prod.fst) =
      ((L.flatMap orbit).map fun i => folded (ray 419 i weights k)).sum := by
 induction L with
 | nil => simp [total]
 | cons z L ih =>
   rw [List.all_cons,Bool.and_eq_true] at h
   rw [List.map_cons,total,onePacket z h.1,ih h.2,List.flatMap_cons,List.map_append,List.sum_append]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem reconstruct (k : Nat) (hk : k ≤ 198) :
    Line.total 419 k Line.reps = (419:Int) * SO5Array.folded (SO5Array.P k) := by
 rw [← reps_cert,blockTotal pairs reciprocals]
 exact ((coverage.map (fun i => folded (ray 419 i weights k))).sum_eq).trans (recoverFold k hk)
end Radon
end


section
-- LineCompute
namespace Line
open SO5Array SO5Audit
def rot (p b s v : Nat) : Nat := ((v <<< (b*s)) &&& ((1 <<< (b*p))-1)) + (v >>> (b*(p-s)))
def cut (p a b : Nat) (w : Pt) (g : Nat → Nat) : Nat → Nat
| 0 => g 0
| n+1 => g (n+1) + rot p b (plane p a w) (cut p a b w g n)
def sweep (p a b : Nat) : List Pt → Nat → Nat
| [] => fun n => if n = 0 then 1 else 0
| w::l => cut p a b w (sweep p a b l)
def readAt (p a b v : Nat) (w : Pt) : Int := ((v >>> (b * plane p a w)) % (1 <<< b) : Nat)
def test (p a b k : Nat) : Int :=
  let W := readAt p a b (sweep p a b weights k)
  if a=0 ∨ a=p ∨ a=1 ∨ a+1=p then folded W else
  folded W + folded (fun z => W (Y z)) + folded (fun z => W (S z)) +
    folded (fun z => W (Y (S z)))
def packetDigit (a k : Nat) : Int := test 419 a 179 k + (2^184:Int)
def word (a : Nat) : Nat → Nat
| 0 => (packetDigit a 0).toNat
| n+1 => ((word a n) <<< 193) + (packetDigit a (n+1)).toNat
def ok (a : Nat) : Nat → Bool
| 0 => decide (0 ≤ packetDigit a 0 ∧ packetDigit a 0 < 2^185)
| n+1 => decide (0 ≤ packetDigit a (n+1) ∧ packetDigit a (n+1) < 2^185) && ok a n
def passed (a value : Nat) : Prop := ok a 198 = true ∧ word a 198 = value
instance (a value : Nat) : Decidable (passed a value) := by unfold passed; infer_instance
end Line
end


section
-- LineProof
namespace Line
open SO5Array SO5Audit
def digit (b v i : Nat) := v / (2^b)^i % (2^b)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem base_pos (b i : Nat) : 0 < ((2:Nat)^b)^i := Nat.pow_pos (Nat.pow_pos (by decide))
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem add_no_carry {b u v : Nat}
    (h : ∀ i, digit b u i + digit b v i < 2^b) (i : Nat) :
    digit b (u+v) i = digit b u i + digit b v i := by
  unfold digit at h
  have aux (k : Nat) : (u+v)/(2^b)^k = u/(2^b)^k + v/(2^b)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, Nat.add_div (Nat.pow_pos (by decide)),
        if_neg (Nat.not_le.mpr (h k)), Nat.add_zero, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul]
  unfold digit
  rw [aux, Nat.add_mod, Nat.mod_eq_of_lt (h i)]
def peek (b v : Nat) (j : Int) : Nat :=
  if j < 0 then 0 else digit b v j.toNat
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem shift_digit (b v i s : Nat) : digit b (v <<< (b*s)) i =
    peek b v ((i:Int) - s) := by
  unfold digit peek
  rw [Nat.shiftLeft_eq, Nat.pow_mul]
  split
  · have he : s = 1+(s-i-1)+i := by omega
    have hm : v * (2^b)^s = v * (2^b)^(1+(s-i-1)) * (2^b)^i := by
      rw [Nat.mul_assoc,← Nat.pow_add,← he]
    rw [hm, Nat.mul_div_cancel _ (base_pos _ _), Nat.add_comm 1, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_mod_left]
  · have he : i = ((i:Int)-s).toNat+s := by omega
    have hm : (2^b)^i = (2^b)^((i:Int)-s).toNat * (2^b)^s := by
      rw [← Nat.pow_add, ← he]
    rw [hm,Nat.mul_div_mul_right _ _ (base_pos _ _)]
    rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem mask_digit (b v i p : Nat) :
    digit b (v &&& ((1 <<< (b*p))-1)) i = if i < p then digit b v i else 0 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  unfold digit
  split
  · have hp : (2^b)^p = (2^b)^i * (2^b)^(p-i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [hp, Nat.mod_mul_right_div_self]
    apply Nat.mod_mod_of_dvd
    have he : p-i = (p-i-1)+1 := by omega
    rw [he,Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  · have hs := Nat.mod_lt v (base_pos b p)
    have ht := Nat.pow_le_pow_right (base_pos b 1) (show p ≤ i by omega)
    simp only [Nat.pow_one] at ht
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hs ht),Nat.zero_mod]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem right_digit (b v i s : Nat) :
    digit b (v >>> (b*s)) i = digit b v (s+i) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.div_div_eq_div_mul,← Nat.pow_add]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rot_digit {p s b v : Nat} (hs : s < p)
    (hi : ∀ i, p ≤ i → digit b v i = 0) (i : Nat) :
    digit b (rot p b s v) i = if i < p then digit b v ((i+p-s)%p) else 0 := by
  have hu (j : Nat) : digit b ((v <<< (b*s)) &&& ((1 <<< (b*p))-1)) j +
      digit b (v >>> (b*(p-s))) j =
      if j < p then digit b v ((j+p-s)%p) else 0 := by
    rw [mask_digit,shift_digit,right_digit]
    split
    · unfold peek
      split
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : j+p-s<p)]
        congr 1; omega
      · rw [hi (p-s+j) (by omega),Nat.add_zero,Nat.mod_eq_sub_mod (by omega : p ≤ j+p-s),
          Nat.mod_eq_of_lt (by omega : j+p-s-p<p)]
        congr 1; omega
    · rw [hi _ (by omega),Nat.zero_add]
  unfold rot
  rw [add_no_carry,hu]
  intro j; rw [hu]
  split
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · exact Nat.pow_pos (by decide)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem plane_lt {p : Nat} (hp : 0 < p) (a : Nat) (w : Pt) :
    plane p a w < p := by
  unfold plane
  have h := Int.emod_lt (if a=p then w.2 else w.1+(a:Int)*w.2) (show (p:Int) ≠ 0 by omega)
  omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem plane_sub {p : Nat} (hp : 0 < p) (a : Nat) (x w : Pt) :
    plane p a (minus x w) = (plane p a x + p - plane p a w) % p := by
  let f : Pt → Int := fun r => if a=p then r.2 else r.1+(a:Int)*r.2
  have he : f (minus x w) = f x - f w := by
    unfold f minus
    split <;> simp only [Int.mul_sub] <;> omega
  have hh (r : Pt) : (plane p a r : Int) = f r % (p:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (p:Int) ≠ 0))
  have hn : plane p a w ≤ plane p a x + p := by have ht := plane_lt hp a w; omega
  apply Int.ofNat_inj.mp
  rw [hh,he,Int.sub_emod,Int.natCast_emod,Int.natCast_sub hn,
    Int.natCast_add,hh,hh]
  rw [show f x % p + (p:Int) - f w % p = f x % p - f w % p + p by omega]
  simpa only [Int.one_mul] using (Int.add_mul_emod_self_right (f x % p - f w % p) 1 (p:Int)).symm
def Small (p b v m : Nat) : Prop :=
  (∀ i, digit b v i ≤ m) ∧ ∀ i, p ≤ i → digit b v i = 0
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem bound_zero (d a b : Nat) (l : List Pt) : sweep d a b l 0 = 1 ∧ cap l 0 = 1 := by
  induction l with
  | nil => constructor <;> rfl
  | cons w l ih => simp only [sweep,cap,cut,grow]; exact ih
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small_one {p b : Nat} (hp : 0 < p) (hb : 1 < 2^b) : Small p b 1 1 := by
  constructor
  · intro i; exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
  · intro i hi
    have hh := Nat.pow_le_pow_right (show 0 < 2^b by omega) (show 1 ≤ i by omega)
    rw [Nat.pow_one] at hh
    unfold digit
    rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem rot_small {p b s v m : Nat} (hs : s < p) (h : Small p b v m) :
    Small p b (rot p b s v) m := by
  constructor
  · intro i;rw [rot_digit hs h.2]
    split
    · exact h.1 _
    · omega
  · intro i hi;rw [rot_digit hs h.2, if_neg (by omega)]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem addBound {p b u v r s : Nat} (hu : Small p b u r) (hv : Small p b v s)
    (hc : r+s < 2^b) (i : Nat) : digit b u i + digit b v i < 2^b :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (hu.1 i) (hv.1 i)) hc
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem small {p b : Nat} (hp : 0 < p) (a : Nat) (l : List Pt) (n : Nat)
    (hs : cap l n < 2^b) : Small p b (sweep p a b l n) (cap l n) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => exact small_one hp hs
    | succ n => simp [sweep,Small,cap,digit]
  | cons w l ih =>
    induction n with
    | zero =>
      rw [(bound_zero p a b _).2] at hs
      rw [(bound_zero p a b _).1,(bound_zero p a b _).2]
      exact small_one hp hs
    | succ n hl =>
      change cap l (n+1) + cap (w::l) n < 2^b at hs
      have hu := ih (n+1) (by omega)
      have hv := rot_small (plane_lt hp a w) (hl (by omega))
      change Small p b (sweep p a b l (n+1) + rot p b (plane p a w) (sweep p a b (w::l) n)) _
      constructor
      · intro i; rw [add_no_carry (addBound hu hv hs)]
        exact Nat.add_le_add (hu.1 i) (hv.1 i)
      · intro i hi; rw [add_no_carry (addBound hu hv hs),hu.2 i hi,hv.2 i hi]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem digit_spec {p b : Nat} (hp : 0 < p) (a : Nat) (l : List Pt) (n : Nat)
    (hs : cap l n < 2^b) (x : Pt) :
    (digit b (sweep p a b l n) (plane p a x) : Int) = ray p a l n x := by
  induction l generalizing n x with
  | nil =>
    cases n with
    | zero =>
      have hb : 1 < 2^b := hs
      rw [(bound_zero _ _ _ _).1, ray, initial]
      split
      · rename_i h
        rw [h]
        simp [digit,Nat.mod_eq_of_lt hb]
      · rename_i h
        have hh := Nat.pow_le_pow_right (show 0 < 2^b by omega) (show 1 ≤ plane p a x by omega)
        rw [Nat.pow_one] at hh
        unfold digit; rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]; rfl
    | succ n => simp [sweep, ray, initial, digit]
  | cons w l ih =>
    induction n generalizing x with
    | zero => exact ih 0 hs x
    | succ n hl =>
      change cap l (n+1) + cap (w::l) n < 2^b at hs
      have h1 : cap l (n+1) < 2^b := by omega
      have h2 : cap (w::l) n < 2^b := by omega
      have hu := small hp a _ _ h1
      have hv := small hp a _ _ h2
      have hw := rot_small (plane_lt hp a w) hv
      change (digit b (sweep p a b l (n+1) + rot p b (plane p a w) (sweep p a b (w::l) n))
        (plane p a x) : Int) = _
      rw [add_no_carry (addBound hu hw hs),rot_digit (plane_lt hp a w) hv.2, if_pos (plane_lt hp a x),
        ← plane_sub hp,Int.natCast_add,ih _ h1,hl h2]
      rfl
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem read_correct {p b : Nat} (hp : 0 < p) (a : Nat) (l : List Pt) (n : Nat)
    (hs : cap l n < 2^b) :
    readAt p a b (sweep p a b l n) = ray p a l n := by
  funext x
  unfold readAt
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.shiftLeft_eq,Nat.one_mul]
  exact digit_spec hp a l n hs x
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem cap_check : (List.range 199).all (fun k => decide (cap weights k < 2^179)) = true := by
  decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem packet_spec (a k : Nat) (hk : k ≤ 198) :
    packetDigit a k = packet 419 a k + (2^184:Int) := by
  have h := List.all_eq_true.mp cap_check k (List.mem_range.mpr (by omega))
  rw [packetDigit,test,read_correct (by decide) _ _ _ (of_decide_eq_true h)]
  rfl
end Line
end


section
-- LineCertified
namespace Line
open SO5Array SO5Audit
def foldWord (n : Nat) : List Nat → Nat
| [] => 0
| a::l => word a n + foldWord n l
def foldDigit (n : Nat) : List Nat → Nat
| [] => 0
| a::l => (packetDigit a n).toNat + foldDigit n l
def safe (l : List Nat) : Prop := ∀ a ∈ l, ok a 198 = true
structure Batch (l : List Nat) (v : Nat) : Prop where
  checked : safe l
  value : foldWord 198 l = v
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem nilBatch : Batch [] 0 := ⟨by simp [safe],rfl⟩
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem consBatch {l : List Nat} {a v w : Nat} (h : passed a v) (H : Batch l w) :
    Batch (a::l) (v+w) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact h.1
    · exact H.checked _ hm
  · rw [foldWord,h.2,H.value]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fold_append (l m : List Nat) (n : Nat) :
    foldWord n (l++m) = foldWord n l + foldWord n m := by
  induction l with
  | nil => simp [foldWord]
  | cons a l ih => simp only [List.cons_append,foldWord,ih,Nat.add_assoc]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem concat {l m : List Nat} {v w : Nat} (h : Batch l v) (H : Batch m w) :
    Batch (l++m) (v+w) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hm|hm
    · exact h.checked _ hm
    · exact H.checked _ hm
  · rw [fold_append,h.value,H.value]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem bounds {a n : Nat} (h : ok a n = true) (k : Nat) (hk : k ≤ n) :
    0 ≤ packetDigit a k ∧ packetDigit a k < 2^185 := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    subst k; rw [ok] at h; exact of_decide_eq_true h
  | succ n ih =>
    rw [ok,Bool.and_eq_true] at h
    by_cases he : k = n+1
    · subst k; exact of_decide_eq_true h.1
    · exact ih h.2 (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fold_info (l : List Nat) (hs : safe l) (k : Nat) (hk : k ≤ 198) :
    foldDigit k l ≤ l.length * 2^185 ∧
    (foldDigit k l : Int) = total 419 k l + (l.length : Int)*2^184 := by
  induction l with
  | nil => simp [foldDigit,total]
  | cons a l ih =>
    have hl : safe l := fun x hx => hs _ (List.mem_cons_of_mem _ hx)
    obtain ⟨h1,h2⟩ := ih hl
    obtain ⟨h3,h4⟩ := bounds (hs a (by simp)) k hk
    rw [foldDigit, List.length_cons, Nat.add_mul,Nat.one_mul,Int.natCast_add,Int.toNat_of_nonneg h3,
      h2,total,packet_spec a k hk,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    have hm := packet_spec a k hk
    constructor <;> omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fold_start (l : List Nat) : foldWord 0 l = foldDigit 0 l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [foldWord,word,foldDigit,ih]
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem fold_step (l : List Nat) (n : Nat) :
    foldWord (n+1) l = foldWord n l * 2^193 + foldDigit (n+1) l := by
  induction l with
  | nil => simp [foldWord,foldDigit]
  | cons a l ih =>
    rw [foldWord, word, Nat.shiftLeft_eq, foldDigit,ih,foldWord, Nat.add_mul]
    omega
def entry (n : Nat) : Int := 419 * coeff hList n + 108 * 2^184
def target : Nat → Nat
| 0 => (entry 0).toNat
| n+1 => (target n <<< 193) + (entry (n+1)).toNat
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem target_ok : (List.range 199).all (fun i =>
    decide (0 ≤ entry i ∧ entry i < 2^193)) = true := by decide +kernel
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem splitWord (n : Nat) (hn : n ≤ 198) (hs : safe reps)
    (h : foldWord n reps = target n) (k : Nat) (hk : k ≤ n) :
    foldDigit k reps = (entry k).toNat := by
  induction n with
  | zero =>
    have h0 : k = 0 := by omega
    subst k; rw [fold_start] at h; exact h
  | succ n ih =>
    have le1 := (fold_info reps hs (n+1) hn).1
    rw [show reps.length = 108 by decide +kernel] at le1
    have le2 : 0 ≤ entry (n+1) ∧ entry (n+1) < 2^193 :=
      of_decide_eq_true (List.all_eq_true.mp target_ok (n+1) (List.mem_range.mpr (by omega)))
    rw [fold_step, target, Nat.shiftLeft_eq] at h
    by_cases he : k = n+1
    · subst k; omega
    · exact ih (by omega) (by omega) (by omega)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem certified {v : Nat} (hb : Batch reps v) (hv : v = target 198) (k : Nat) (hk : k ≤ 198) :
    total 419 k reps = 419 * coeff hList k := by
  have h := splitWord 198 (by decide) hb.checked (hb.value.trans hv) k hk
  have h1 := (fold_info reps hb.checked k hk).2
  have he : 0 ≤ entry k ∧ entry k < 2^193 :=
    of_decide_eq_true (List.all_eq_true.mp target_ok k (List.mem_range.mpr (by omega)))
  rw [h, Int.toNat_of_nonneg he.1, entry,show reps.length = 108 by decide +kernel] at h1
  omega
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem conditional_orbit (h : ∀ k ≤ 198, total 419 k reps = 419 * folded (P k))
    {v : Nat} (hb : Batch reps v) (hv : v = target 198) :
    orbitPrefix := by
  apply SO5Rec.orbit_of_199
  intro k hk
  have he := (h k hk).symm.trans (certified hb hv k hk)
  omega
end Line
end


namespace Line

/- The compact literal is a signed, finite-difference packing used only
   to name a natural number. The kernel independently proves the original
   199-layer calculation for EACH direction agrees with that number.
   Correctness of the compression procedure is not an assumption. -/
def stretch (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => ((stretch b n (x >>> b)) <<< 193) + (x &&& ((1 <<< b)-1))

def expDen : List Nat → Nat
  | [] => 1
  | d::ds => ((1 <<< (193*d))-1) * expDen ds

def expand (b : Nat) (ds : List Nat) (x : Nat) : Nat :=
  let B := (1:Nat) <<< 193
  let R := ((1 <<< (193*199))-1) / (B-1)
  let T := expDen ds
  let m := 193*ds.sum
  (((stretch b 199 x <<< m) + ((R*T) <<< 184) -
    (R <<< (b-1+m))) + T/2) / T

def v0 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,6,6,6,6,6,6,6,6,6,6,2,6,6,11,3] 0x7fffff8000117fff878002517ff89d8012297fe36080256f7fde7d807fc77e811f843f8f792d9a899547789ed589857d72bc96a5f22e47f9cccf1c6f44603eb5a7405fb59cc42aa22e68a6e95319321170b3497666a6ee67446eb32f92007682d790b120e6d57f33714cde8ba9c4d109c6fddc124922e72ddd18d323edb7f63903563b2fb3217580cc8fdf192b286f4fff897e4cd06e98bb929959124cb68acdee9016ace7d1975a3bd55ea04a644a58c0bb9fc230e391b806345a0dd28d436a767a8387612b766ab986d2667bc071817ee17f80398021837fda91801ca07fedd78007637ffdaf8000797fffef800001800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000
def v1 : Nat := expand 33 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,6,6,6,6,6,6,5,4,15,12,3,20,4,5] 0x400000005ffffffdf000000797ffffef6400001705ffffeb370000083a8000041b3ffff6b1200003f7100002ece7fff91fb40004a415fffed410fffeba5f8000d9fbc0004e325ffee53dd000d58957ffbc58b3ffddd8ca00273ddcfff7c5917ff0e8af400fa17c1ff945336fffd5630801ad21abff786d55ff7f2d19009a30827fc2f103bff76e28a0156e51aff8e9f807fbeedecc057c0bddfd8fef670017a24c80830c883fc0fd9c9ff829e51017f7f977f4fde80bff8a7b8202c4922eff2daa8c7f627f18c0aa18571fc582ab4ff5b3fcd813c9fd8bf8136dcdff16f0b302957f0d7ed21da4bffed49ee03b347daff1232437f21973ac0b33e399fea051f2fd6733ce81e273fd3f974d101fb9e42c304ac7ef07e3cca56bfdcecf220776b1e6fd28c99a7fae71f6c09107191ff506df2fdbe111781270da4401402575f905011304d646d77ebe8be4bf4deeeee0d1b457cfb560cb77f89a9f3c108fdd79fa924f510021e63680377495c01a92d01fd7582e5018e0e5980122689beefbebd60d52759afd4367457da59e16c1f115e2df7903eb6ff702158814cc25f3f3bcc76a058af6e6ff30faed7f9dd4d6bfc04ee5205bbfbc500d564307c5ba8f6c1e3fe3bdfee9eb94fa620f3e83346a833ec850e1205198c69024ddbce7cde1f3f410c8911a02605c3affb4b49e7e35d7cb40c8098360b1b2742f8534ede82eb1dcfc03a5b695fde0af85084e69827bdb0784c167431c60e4cfed6f962098e8175c454c00cbef6e077a82a4fcf8f47e7d8ead9440ff88591f7ae338b0014670e7b8550e1bf62210860c74f1c2f05643557fc377b4bfb7f283df1851a07037b709e78851c813ff14e24206856bf4f07643917a96221b3df4ab7b9e71ebebce74c7b0d713845083cbecd109acefee22f73e9c8e6cc95226bea51adaa062d50f510fd6df87f86aa42543c2488e3d7694215dc8e1e79b3accce5f3d729ea80b63aad7e2463829f36e1d4d8d73fc36858b851747bd69cb7cb638f94ef8f23a9c2db7534e50b750062698883ae95d9dcd3e36b9b294e26b173ecbb1b01d413bf3d1c3068c26b970d563b5bc34ea305f3e1967679be07b42864774803a552c8b4c2ca22f5654eebec6daa98917ed9c4927cb6afb3cd28d28907cc4
def v2 : Nat := expand 26 [1,1,1,1,1,1,1,1,1,2,1,2,2,2,2,2,12,3,8,12,15,1,20,3,10,4,6,5,4,21,2,15,25] 0x20000067fffefa0001277fff67a0000d18001a85fff34380008960014a77ff9f2200013b800208a000b027ffe1d1ffd2c38014a2dffdd037ff18fe005d827fea98a00915a7fd71e9ff856c8075549fee3427fd08d200a24b800c87e014dde7f672f1fff9cb805dcaa009c1e8011c2dfa35df818e81a028e837d667a207b1eb804d181fb8237802cc55fe8f5c821179dfa1ed57eadd42048f1f81009de03c1b47bd3a3a06c03f82d3c0df46e5981df521f6b0847f69bce1513487c6c8a5f64e618358bee03c0c97d5840dfa16ba86258e1f2bffb7accc9a1b3202800c925fcc6267a911ee06ede98a66d55d6ed577e356c217b8d97f91fc1fb2b667e004820ed48a7b8bb9a0d8e6683026fddc8dd1851afaa1128f7798e0f5f8c3cd8775fa6016c3977258b5fd592b8e4d225f1d2546da2f8233d1be8b63dadd25ba173f1472400dcd87bab09a555ae89815ca23b8207720ff1f4281985b69f6124583727301229b45c8192831dd54e681fdf662d6bb67b001f9b271e29a1534a16463c650ff8a06b95a9ee2465d6682a58f9832a109978763e5175cbfb7f2d6a66dce377bb01e165005b99c98122082146fbf871e0afda87ba3ce434e18625d14a35a5b7923e275b6b6c47a2b92299009e7b4f3ad474005c3d6b2a21c09851e7daa4ddf46c17e1795ec46066106f6edfcb5835bcd93556c78e5a1fa281ea2743fbb90d034d934e619f88ae02d4a3ce05e81f933b7e93073ba2f080dba85fd24d5c8155100a8ab44f264efd29a48e5c50a2028f91329e457b3c7d3a1c2b11b20ce68c4ec67a953aa283ffd16519f845fd91b88e8059c2f9578342e831657837becedb2dcb4a1bc360ada9b9a5c57317a349241931885c1e0ac7ef37574748fec0a5c657e9c9efba3f8366087f65b
def v3 : Nat := expand 26 [1,1,1,1,1,1,1,1,1,1,1,1,6,6,2,3,6,2,15,12,5,6,2,15,3,7,20,2,3,23,22,3,5] 0x20000057ffff0e0001437fff11a0006847ffe5c20003cd7fff4fa00013a8002fe9ffe1578006d65fffa8c8001811ffeb837ffc866004f227fedb69fff838800f4a1ffbcdd80127fdffd4b67feda7600d3907fb7ece00fd4a7fee139ff6a538040af5fe88d580976c5fdb64e800e0fa0218ab7f3ecb20310587f69a6e0076068059685fd7c7280e2375fd4c327f9341e05b8ca7e92bc604be557ee210e00cdcf817e751f5c42782a15f9f8255f80789d2038e657eca75e06ed087d2a4a2096c967f95f69ffd7197ef183a06705e7e440aa060f3c8020929f912138266521eb12c6893a70de0fa6881427920987167c86e2e1d2c8f7478e422c1c5477f0f8a1292a880f50b9eade1a8632609e36d2b8bf32cdd1080d86a0f75f43a8a858c57ded13bd7bd149e2ccf5f7430ad612a18476309f232473072624c9f810bd8afc8b9c9d31f8d264d9d5e58197b69f1ad1c5d91ed6662df1d2759047a2d25f87c889f637c02872c08ae1149fb766d50e01f03365dc6763efcab62f17f9d20785836e97dfd8a3a8990689addbc5880f59aa600466ee1731baf8eb95dbed6628fb26090ca2a35c96542279f1473e0502aeb2cfbb8663dbbf1c2ffd9af51eedfa3e80768c0ad636d7edac9dc53a468f6f4ae89ef238c5719922b8dc410efb27eefce984a4d0f9c474d29ad73298b752a84e50d8e63c68f27e2e8d1d670c2eb7812eec8cf14a3da6f0d174e8d69788fbff69711a6426597a2ad17d6a9f06aa2ca4d130ba9e1468cca1a8d276b9eb56b5104ce2e0e06629a14fd9df736f3fb58ef5dd8075f367ae15dc920b68f594c81668fdd3f34313fb66c5f1df2f21a57b8976d3ec484e14e1c96fe8aa3c8e03fae7a48d58e2ceb71a63329ac00059b7c45f9f8a2833d7406e95beaddd9ea
def v4 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,2,2,2,2,1,2,2,3,6,4,6,3,4,2,21,2,3,7,5,1] 0x2000047fff56000b57ffb21fff7880168dff8c37ff28e00f747fe1f1ff8217ff4f60127d802599fd20c804d4e020bc7f9931ff8047fe33a023d27fbbb9ff186805615fe92d800cd202c627f90fdfb5e78167460378c7db44e0223a8149edff7707e94ba0027b822eb5fac1d7e4de6091b7808e49f70eb7fc2c60abb07fcda5f23c78129ba113377bc8edfe32b821ebdf954c831cb9f697e7c850a13e2d80c1f9f8d7f7b04c21bf528114c9fce9c7921761cfea826ca5e76617a55ae223df7a2319e72ac81a2a2270617280961afeb9560f9dce5484186a33fcf812455cba497e42e1a71e982baa98fd697f6d460f93b7e8ea2232e7a752de13551801de2788f78fd4397a58c794c1de2a3265ea29c28865fc08226ddd892691f5ee19b155284a517f61264452b9ed5917062b7479fdf61e46e885d8669485fe219b6d998264a279be7a8b1a592af891b0e3d2f689357dbcd8474161a4b7807ebba936981875b069407b517a6a20a559667799eade8e2ac20e14c891d3da73048b822a5b81e7bb739bca20832a9a61f038421cdb0bd3821ab28f10e78851e05fa07c22a1d64ab66f2ba33c4f4dcb353188396ffe65801e54d97aa44f2866fd71891163d62e8f0a0790ba5c65118a4e660e5d92dfdfaa6ca762a3f28d97768f36a41cdb9de29f6484a5d74c64cd5d921849dafe74af9c1c446c3560e4ee654bfc01d768cf43d29ed5d23d40ce1c432d6bceaafad416e208a237208ea278d65dea0e64e325474ce41ab373b
def v5 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,1,1,2,2,1,6,2,3,2,6,3,2,10] 0x1000011fffe84000f97ffa7f0010cdfff133ffaed8014daffd9f6004adbff1ab800f27005911fe93c4020097feb8d004071ff965bfd8cc80a40eff4739ffb493ffc72804b8cfff729fdfe940477c7fb3a3006e4dff257c00798801bceff737e024f93fa2858077baff91da00bbbc02ac57e94190350a5fea0a3f9b3b80281501f7e1fe165bf4561828250fbff6e037abbfd01d7fbd0f034a79f4f85416cc07e4e67044619f88f33ff0f7853ef6ef8e5618db33f77d07bb5850746cdf8a8abfac6b7bf7950ea5a5e5f3e4032b584604af8ad4e115b33f0ee48133ed03ae460e1423bb79086c3f50c0079b666547ffc27a986efc1b91e98bec5aac77cf45edb04967d373b2dffd8a4e83050cbdcb92649e1de68f7a51d089ddc3ecc3f768762992f28a4a81c9f2d10fd8d97812943e1bb07540683f933fc101f855d21a94dd03377632b03fd22386233da2f77f1ef51364add9e3f3ab4379c96f29d99522055f4b13834721c9130ce9fe889ba384456980b35e8e5f51039f6224c8c0fa8ba4de2be73cec58a4db32567e9b5d9f1340561886b5093faa6a0104db2e10bd6b270849efe52bc15f227a3f38ab22454ec57ae2f18af6febd34016ba0edb8b70bf98ce046f520a2540b2cac9ff5b9b9929cb6b5d8d513bd32ad02498dd4290f987dbec247a2fdf343089fdd01401ead9ae2688d75af13df5229fcd644d9d290338e8673cf77ac0fcf04cd30ea6845b074a063dfa5cc9a721c96550fc6fc1f9b7f20803949ffb2016c31e2fbf52196a18ab38596a192b8ed751d253c43e567189
def v6 : Nat := expand 24 [1,1,1,1,1,1,1,1,2,2,1,2,3,2,6,3,2,3,4,6,4,3,4,6,2,3,4] 0x8000047fffdc80007f7fff3b80002c8001057ffea08001d47ffc0b80031b80041f7ff6cc8007ac7ff7cb800a217ffbbf7ff95880116c7fe6bc8019197fead68008ed801eea7fbc09802789800ffe7ffcf67fe1577ff9b18014418035097fd7207f9243809a097ff4297fd7c47fa9e280603980645b7f2255806b8d7f7f568110807f7f937f3fef81639680ea277eddc27fbdc080b9f07eb72c7e76077ea2367f38e08143c6810a907efe3486d6a482b00f815b887fc36781e0fb7d451879881278df6179ff317e41fa7a9b227f3ce08a064d8958538af3348a80688196428e06fb6e8c07764bd774ffc56e112f7e73507256d78d5eae8c03a98ba1998b45d98be76086639a76634a78680574a02575b06f77a00b6d4eaa87606e88df9676383890586b86ceac8c953089623d7c313f8748978b43b1759e8b79a38b8284487bd5eb7b742b7995767a5ba8847fdb7c1ba77862dc822e07840110744bbb859e55815c6370eb8a91df65701b1b7c8b6996346462f3378d6c3586c9197b48118a0b358854f89a75e778b524b8bf536c340984934e9bcce24459d77f77835ab97750045c86cf4c5d7ad689d6a879016c9b7201a1280e646b6eb6e5a471968e9900db951a8a60f4a5b909cf76f0ae8c976f81e6c9699fa49e10ef5311b0742dd474495d7095ff80776a60bfa497aaac701bcf7ab7d48b678161698195f22470c6375fb31c97c85c8c3a90577481943a819124687d00e694790b7247bf9841d193402594fb0d64f052843ef7d6f7203047efa5d4d2ab6c8c5ba235e931435b0b94971163c5c2954bfbd7878c421f069a92c60011308f33157e
def v7 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,6,3,10,2,15,3,2] 0x8000047fffd08000f97ffd418004237ffe4e7ffb0e8008b17ffb7480011a7ffae88001a78012017fe8337ff8968025417fe7948001d07ff21a8015ca8023367f8c338073cb7fde607ff0238008d37fb2a780eb207ef3f1806235804a317f50618148cc7e50ff8102528055387e78aa8265327db59380bc4e8111c67dd0968352f07c6097815475822ad47b8f0f85aa257aa0a081676b8421cc7892f7887ba77869f382989a849d1e76b14e8b71cb74cfc985c00c8363e674d3b090f1a06d9e9889ddc984670c7252fe9115656e5d9d8a28f283daf171c9129176546ecea28a672e824f707277539585ef694c8989d3728dd34062dbfda19c4564dae88725809507c15bcb91a77b655aaeb693f0938d995c54ecc7b79f5a45fd0ca4b9a8834fe55367a0bf12903fbfb1a35ed2845dcb5f7794a8af4e50e87ba589bc7c3fc464f696ab2beb55f3219886be936d0352538cb2ba4d601e2e8173e1b2833030aa4fcf07734ba08f8c8fbbaa416c2f2d77e3c4d421e5b6adf2d4a62c941f0fececcade189df2cb05607116814d711acc56c0290c93b9dda2736c5556e094aae14749a32d9e51827a440f5741bba56cc058d6697d02c9ae9c12368d96b86f2053c674945784c42d570878b1ec799e6486738f1ee7a7f96a4c30f4e63f703e9cd3bf65a697a35050131be0d67e2fccdecbee0972956d70b17e89b03669cee7960d3566939373a3204e38ea861c269ae0321a61438c3dd76b1ccf83c41c3a104894c0717c5c0b44d9fa9a6081787a4076c2bb98487333334bcd7e248fabbb4ea35bad893361dd9cb09eb3a097be3d08b2cce1c04b4933e0cf0a
def v8 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,1,2,2,2,2,3,2,2,3,10,3,4,5,3,2,16] 0x1000011fffee4000747fff44fffb0a0016640006f7ff4950004f6003d9c000b47fe56efff44a009d2c002797fdbd4fff13e0051d4005bd7febcf004b95ff9dbbfe0e18023f300b17e002b5bfab4d7fe03901b691ffd523fed9a7f4d50ffecde03d57c012697fbc4efecd81fb72dc13c89801376fe77edf607040641982eb48fff231f90fcbf4b767fe81d095e4dfb6b6bf42907e4518fac14e1969ac027157e7fa6f4013a066b54391bb7ff16cf6e221f396f3efba08c6722fa5fe9f3ce4bd85747eadf51877a20d812bb81ca77c378ff9882475283ca2db7da67aed1de5f10c5482a7d807a82eef305e87003c017598c6cd09d995c87cd382a7f836a05418f91e1cdebeb57770fd2b0326ca878794204fe620448f3e029cc381d55aec724f48dfa33976fb3493dc591986d0894a5df9d9399c0e6fcaa56a7999e9e81bc91ab5e69d8ebed56bd89cc18b4773caa6b16c921981cd4163589bd06dd47318e350ba19c8cf4612e95dfde0c0f26a0cf92fc797d64325438bacbf627879b2ee6126e7b2bc0dd397123b87f9a3e2e74545542597930eb0e4b4cae39b6da56b8a638c4be85b8fb69d3e2686568b55e96e66dbe3716c05e0eb15b07db0f82ed0f56e9afdeac14b0670e8878b56f5fb27f46d091aef0eb1ebec90a9034453d0d0cb9c15b662db7c8fe9ac5fa5523803e2310981092a29ae2fdd91dd0661d73329c21ee232460e05c82edd167491af2b5e2bb03517c7b6c990634ff09417599d4b34a0940140f3e5094171c56ae9aa8b18380fad1fecadf92ad20b951928551573f
def v9 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,1,2,3,3,2,3,2,2,3,6,2,9,3,2] 0x1000011fffec4000a07ffdb3000242000873fff8f7ffb6cfffd4e003ab4000277fe1a7000faa0090d4001767fc210fff762018e53fe9897fd16affdb5601d243ff7157f50d5010faa01986bfdaa17f13b10181ee03beebf76ce7f762501577202ee6bfeb107e39ab015d46090333f22807e9f09022d82067b23f70a67efe6b01f202001c2c030eb7ebb93018b26029c2bf80ba7f9115018bc601229bf967d807fd9004dd1fc210c056c98144aafe9151ffa5f3fecd87f499b0650edf0c9d408cd182d162fbf611ee616c0ffd983b438f9bec2044a83d409d8388cd067511ec929c15f837ebd0f06e2edf1aa0c0021487e99b07100de7680bdba348bcceaefa3aa0d0d13fd96c761e43062cb60ee36b9b90d8acdf50dfac9cb3b3c236ec83b218faf85207f63c3a0cb6ac1a100cd2238fbab3fa28920c5ef1699e0743fbcaae486f111102045e6988c96816706daf1900d1e64ccc72a838ad42ce3703625042bf6424886d5cf719f207d7d3e09ae882d8ad0ebedad235cc98396d7828d3c731c90ee44fc925a28eb54ce4186b67c08eefaa4650d64632185954cf95ca9bd02b85f7648d38c39c86761f993e880d2cef8ca914b8209b0dbb99d76ef0d2f5a0857970c7fae638a8abcf9bca4229ae6016e51c0d3cb85ca62e9ae323a20c308c794bf7f41af354224dc445cc032a78c160b480d59a667b3b9a07c5ec457f66e81529275c298e1206f65db58982dd744f0961f00f7bd5ea3f67dd508387a72712da76d20adc8a41f9fd55b11c0897b8a1cbdaf3aa050c73cfb253e573b407d
def v10 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,2,1,2,2,2,1,6,4,2,3,4,3] 0x1000011fffec4000a07ffdc900006e001873ffb558000e30015edffd35c003527ff51b001366003523fed88801f2efffc11ffbff4002847ffe25005b4dfe9f7c025ea7fce090014f601c633f900b80579501a12dfba06c04d7f7f44ad0222ddffd76bf32f1811df50278a9f6f6540a4bd7f2fbb02350e01e39beac7a80e51706298df6e53bebed582ce5f02b4a1fb196be74b48156e5095f59f69a0bcc5938696ad036061fdec63c0e4085b48d0c46e5eaf143cbd8f8656c305d00e0bdfe36d77989ebad170f01de27436f04191e35b0dc00dca0b4bd35cc870da317f621ef3d1b68c4e8e8cef2bc3f997aa63ffc8a83bf47238091c6e883b02ae824ed53c80b5b4634b819068642834a6df57ba3ab6a167963af723490571d8ec02e2582ea011e9e9daf1e4bbc57c8001e9307fb1c10e6b5983f9944b10d5745fcd0a365d74970c7f3041a5c22d7bdb243a65ad8e635464a3afb608549223bef28f19f89bb325c6f95d3d4b8bbb62d2c634be84872a6ade7a9a2c260b3a0759da0fadefa55f023541164e9e10c6b82e31c3cfd53781976793c93f1924413958506347b01107610689bba3bb02b9b8710f0857dd0465e5e3ca841e6ef22b7e658d5e3bf3b7de46d11a1856862ce9cb0054dd6a8a27597f9865b4b1431760e94c07143a0d5cf6662659388c9e75c5ad95116065071d501ea459a3e96642458d9bf8a5666e02da06cc9c654c364e08b4e32dffe7b70e89d114e1bbd7060e8d4e92db40782b8da26d0adcd45118df359c901e9f4e6386ac940879ec88fba330042a8f9c63
def v11 : Nat := expand 21 [1,1,1,1,1,1,1,1,1,1,2,1,2,2,3,2,3,2,2,3,22] 0x400011fffa9000c87ff204005a6003ccffb4b80069c014e1ffc90ffca17fb9bc05339fff7efe70d80221c07141ff8a6fd0808136f403fb1fd6eefe3fe80afac0a55dfeccaf8c7382c68c1b03def378fd83280362435d09f0f1ef1772864f5c30cb5de5befe79682b50c19761fe716ed852874d9c1ebbdf0e2cf103d88f51c160e1e4eacfabf2861cb41e679d396f11ddb7a7d2c22e29fcf54fb4bf7f911417e79fc376f96e68712d38cc36485c6eec87758fb48d9adf0772e695b8f12cbf211dd64db19acc76a8c42ebd5f4c38ff54d82596c2c21de979cef43991242bea6e1df5c6f3e2a923ee3770664505cd83187d234c80fb5eeb76e516c7bf9e4c0ecdb009502d53877883f441dea58104ce7938dd3f24f98a0673e8cf9a2892e8e2dc61ff4c9327388cc10de1aded716e8890284b7a7a9fc8150dfca7616f3fb1261e92508d6a473aee139a56f88ec2099a198eb2efa1d80e91051b8ba7e29964ed1208cd0afa852cb823d1cb73f758e68ada23ac755bea81945725e33f4207a2c8e1a6a954a2f5b4c1a558fa72a6a959839739167a153329987b899a3423321ca38ab11a9917933704dce7eb54e04c8420494ba4a31daf68fed68236c8273dbb7ab6cc87cabf3264753592992ccd895f6b61a79290442fb30686104f42fa91ca3edfd0f889d7c1c704bc8a33a78309a6fcf47894b16e839165e5aab3fc844019961ae42450e0fd8d22abd9172ea
def v12 : Nat := expand 25 [1,1,1,1,1,1,1,2,1,2,1,6,2,2,3,6,1,6,2,3,10,2,3] 0x4000011ffffb10000a07fff704000122000476fffd337fffad40003c6000a66fffe937ff7024004c060016f0ffef867ff332c006c72005b62ffbc327ff7aa400e4d20018d6ffede97fcc30c01dbc600a1e8ff52f27fd6cfc0503b1feede8ff95b47facb9c081f71fe4accff51b07fd151402e2fa051608fc18947faada40f79cdfea682fe16e67fc3ca404cf06057f9afbbb6d80a6cc3fb91420a78b2fb67717dbfaec2ad3a1f8f358f8d3fd83ae1abea74d61699bef43ce57f016a41a0462091060fda712785885c377aca0cc6fef72f698056933e5c85e162fbd0aa8f56fa20e46d0861e427430c413c7b79a2bcffd2e333e14fc55b7710f54c5d9f720665af071acb6ebffb442f73616401efc86a5865830306663e73fbb918e84b607cfdc7dd459f7510cfe40f194515730b030e3ef2d8fb2b968b351636c7be212350f1786fd6e9bf33f1616e2ebf76e305c397666d2a1211e65bcc3280e00685964c541c55aedc4331fd1f976bec2dbc30dd8e585363d0483d63fbb61629b69bf31a3ece75089fd6083d14d758af58199b32f25b2f1bf9d57cd54082076613774799b19c4313ef4b1e68307c1c8a495119d6810e94e39e849a3877ca9aa697efd6a1c867445d9001f180c364eb5de795cf05510277a14962eb6a7c6971df74051c8e6f95349d735c7ccf93d1911bd8662a8e0893ba56b4fadc0d26f38e608267879922c85084345e796ee9e1f137893cecbce751f0c9d46d28d59dbc2f1beff777a83d4b8a0f63f4e90e958fb1e48a3d31c738923394b78c3bed0ef930cf2c7967ca4c251d7dc8db7b8a3fb9199a167070ae958aa7ca862bb8ab9c136b7f91eb717b2b435627845c60a86b97b25c7754b81
def v13 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,1,2,1,2,2,3,4,23,2,3,5,26,3,2] 0x1000011fffea4000cc7ffc290008c200016bffcab8004f9000625ffedfc001767fefd50047b1ff7964007147ff43900444dff512c003d78027eeffcd4dff459c028ff7fcb52ffecb20265fbf52618167fefeebfa00302bfb17980ff26ff0971ffafe40142f7ff45700482dfe859c04fa37ee58903f211f31524203ac7b90f909cb71f3852bf674683fc9af9e342040e3402ce77e9e88ff02061448ebc554086ae0cf18a4e1f9503cd8d2840ac8fe1cb5f166143edca7713b9131585da64743369b7b497b064972026e640435476ae2b1de6e9d4281422252862bd8d215de789fb33cac9908a1aeb5bc2049b8c1d8178077acfdd4a1ff9fcbeac8d82fab504c749f64bc4289647234ed25d281af1aacd644d615b131a57da1180237e80b9da796c9447612734c7641971852318aac5d728bbbbefa98b1c0c3ba16752973765ea78cdf7238dddc580f483992694dc1296aedcebd1c3e8c99089d8de2eb611d4bc3e2de783ec7244609575bfce8ca37555fecb9c52d8c6aa2769097871d1e4ec5ca8f73e8fbd927b4ae554f5f5eafc319328ed5d8bb741231590c4688a72706ae44eae77ccb3d901d4d1cc7d22275419b1306edae4c5867abf0642159484d676856b7075a255a6d3d731145a994a947d737dd9d1e360b683867b5309106ea640af50a0a4c5253100f6501dae0c882f4ec97b192818163d325d74031ce228d283367d1e812332cf5c9814a51dae9f91abd6a7d8fc6f75257d6d4b4435faa0708e4acbcef953efae72b8004d91331e27fb096a674c6f8c33823beadd96bac1
def v14 : Nat := expand 23 [1,1,1,1,1,1,1,2,1,2,2,1,2,2,2,3,1,20,25,23,4,3] 0x1000011fffec4000a07ffdc9000072001803ffba07fff550019a9ffd554000eb7ffc3100096200259bff92d7ff4dd0040a5ffd8cbfec02802d6b004881fe060c03d117fd05aff7e8e03704bf933a7f3c49057671f711b3fb4ad824354fe089df9ec5c199a57c7c8b02b9da0c30c3d8e478017070d4265e76a0bfa55a8411a6fd228a024bc3e2b33830ac503ebc1f82ebbe52d6841278fccdaa1803ab9f66984c153109f39ec4f2ba30568f52ccfabfddf0f3c3f35e080fce10dedbdf47adbbc0c98590450e050df1513bc18bc7e484f2b8645bf6913ab0818e63430fca39b1f39c416147d8e390cbc81ff722bb94d27c9887312749aee6ac0522e8384ad13bce5ca9f5c1e3487e373f1428bde410b3cd2808ab9bd08bacdbe467463b99816dc0e6697e3f1113924cc8466e4fb697a0bb18b5ef349bb9d0d99e2dedcfcc3c75b8f0084cb1a163b110c2d3368d155cc729a25beabbff6c47fde26f0c81a21530bad513967ce8e2f471c7a9e487415961cc6a4535e4c45fc5a0fb78f288d6fe65edc9e4b07cd62266cfb0ac9ea627c388dd6c57d14e2fa909ef261e7427ef462f9ac69a1dd271be932cd43961bd1dd571948d2456eeb970f899db4195cac38d7158fcf1c6162f636b7b2ac9954a8a7015e0b1e3c0ff0c7c0506603f32cb4ababf9885f7c74f90af2700d7335b1ba3f03330c19263ee6cd4392b3c530e2bebf26e66348d76a30b0ca4c62ed4d73a12eba9a910e84202365b660e533ba3e5aae548ea56460114fffa65706a32068d296f3b45bf1747071ce88cbc5e160b5ca
def v15 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,2,3,1,2,3,2,26,25,26,6,2,25,15,3,15,4,3,2,19] 0x2000047fff62000a47ffad2001108001d1ffee67fffe5fff03801031fffaa7fdaaa00a8b7feac200b5d7fa39e013d87fe745fff24800751ffd428001720156e7f1b2e0281280c7c5f994980cdd9fe9e0818949f807681020dfb579820749ffe177cce4204eac8313c5f94e87d17920ea387de526105b17aea560524580772a0c926791eb2038108981bdd47e784b301fe8b77ff9720b7027e5c71df4168cc5d5ea72a7a4ada22d307b659e21063782a29dfaa08fc70e107c062c80e56e7d7ef479bb0a59b0f49c6a747b52c237a88797e5dd674a954309d3d7f707d2a71fd470de5a0b12d89933dbf07892de6dec6eb5a4cca9ee8289d3c54f13e982775dbdd486f81a3d9df6e4b05b028ea35261b5e9d6d0e9ac8cd2509a1286e9683de6d998b79f334a14d415a5f1e983fa7db1d114322b642a9ffd12638d8a1dc827a3c11ed174bee05cf86736a8ab2b0c365a309215dd77d81a2194678a3a02636dc5fd4d2484a0a4a5a56fcbaa2c8cd9319c5fb3a7004747fc9fe04c4889dda54e2e9a1243e1ad843e181183d0b916f76321347ad9ae4772580ce2a8bc0b5c6544b9b86a11cadbf86489bf9e1e6098a266e79e29ab9007617136467b58f4b97675edeed0e84e7ca070ee5d25ae6593fb86959ffd481fe152422286b9b74bd6b55fe3cd8a4bee81f0e18ec36c4771d546e7a6ea9a925f7eab9176ab655d21abf976dbe226bac13ef1cb27eb498d4b93f92fe08c3dd6a3e34c0d55e5d7d9828d085b05877ad2d8957
def v16 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,2,1,2,25,3,23,25,26,19,23,2,16,3,19,3,2] 0x2000047fff720007c7ffd71fffa4800771fff347ff72e000d0800dfa000d57fd9ce003cb80211dfff9e7fc036008bb802b99ff9117faea6022da7fb35a008f57f8b1202233800ec2001277e9dae06c4d7fbb81ffc5d7e849e082067f003605e657d733203e6d80f6de04b407afc76101d77fb1ae00edc7d8b0e04309832a8dfaf9d7bacfa06ae4861179eb6cf7e208dfa7fe88b5e9e8ae4811419e2aff8bed41f52ba7d2211ea2b78b4f45fe0037cd021de6188c0c5e123a674079de6ce489aa0613ef274fbe9e4d418a458617ba27d2179cffbc8e005a132177db9f9bfa3089e06a1e8347fc899a5a6e88e6ae494597a52d1c65b17fd2da82b6f6a93f201ed277f346625b76a42a62ae126036ae75aaf6fcf55f2b686e9bb655016831fd5f7c0176634a55b1f91a8fdb7cd187aa5e12fc18c62519701e861bd624d16726515d7fb48f61b5eba6b7d38d1fa8077b9b62359f6757e45d8ef78d49e9cf04c8684e1aad3e7298d2497798bad00fe791a6806a40e829ea6ed71f4fa5d5cad560a89c56d6054dac89f5b6e3f83353553d196250ba34e356ac719b8f286176562ff26a58189dcb033f225b721d171e049ca60760a0ee7e48980cd35a7e98410c435dca9743d15ea393a5840aaf1b8c6918e35a8876be1ad784972ba11a295b44418475342b123d4e5a3206d2f67aff1a6f6b9ca9a56801e9f9567fd3cd1771b44b842ef78c169c5761e4d29af7b4f450dbdcfaed51788952e67a536a2735b67d2abc5b34aa87d
def v17 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,2,2,1,23,25,2,3,17,2,6] 0x1000011fffec4000a87ffd31000512000683ffd008003bb000611ffee54001367ff64f002bb1ffb43c002bb7ff45b005141ff327c00a2480075f00323dfe706c048977f6d2500e7ee000ac3faa6a80a4b90103c1faa54c0435080ef74fd32d202c1bc0080f7f49b50070a6097d6bd7f8b83a8010505a9e6d344173c1844808f2ad860ac58c0a7577c974f062045fd3c63e576181962f0da119d9353c0d59d87cf8ef433a9f8894c267317e7cdefc0106048b3c0af347d8e0702480610bff3a5ac18d5dbcfb3435d760c43cf1f84850cee3b9200ff84261c37c0ca4fbdd7e107d4bf44d279d7551518c5dd60643fb4c7d4b3902ad71fab694467ae7dfefcf87e41fd22b46c47c6f4fa507c95613f2a395d06823645085919d5bd43f6b1d894ad4cf64ae75164b99e1073fc112913f21f5bbb27a25a9de26ddeb6df4501cdb05e75c7a8f18fd65002bb9776169c4315c072d2318441f3338a06c4dd10b5ceac1c49b1b6ae32f1d51f9f4c7b38f1bda511e0bae8d6a90af3b4ed396a28af48106a7e342d6a33b66c1cfb44e164c9bd66f6e6b4f98c7eca1f8b5bc3eb77226943952330b609c44346f700f790937a18e3d85695eb70011f038fe6f63e3b79434b700730047ead62a5bbf170b1b92ce1a29e8aa23ac454f874462f26d44f4bf0c5ad8b29820cfd6701307ba3929772e0cbf781b9d2f38e3ec98bb67b7af1e856bd54bd5b855bca95d131537eb894262fa8f7b158e2433e85721ae002a9b00d695e955539742686573234b4c3519835461ba66b82b0334d0487da2f3044fe46
def v18 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,2,21,23,3,25,23,22,3,2,4,15,3] 0x2000047fff82000647ffde20001c8001a1fffe47fff51fff71800106002337ff1e6002df7ff27e006067fdc5a00b4b7fd3aa00a7e7fbaae01e8d7f37ca048c07ea27a042d37f3f52055f37dbfbe0b4267d6d220a64d7dac260a6fc7ba73616b967a1b020baa67e96ee082c87a0f5a23b7d793a7614bea7efbe2064957dc4b21fa46782665f7a10861279e01837e3e41ff4e07d8d65f0d378b8125cbd0f920c61ea40e8cb841e5ed9920259d53d487748dbd10a86df4dd3081745795cb83b88ed65bb2438e35d6024087ec54e614fc8ae07de419a96ef8e1792f6bc59a243eb7c68c19bae17de28de032a6b180a60d5d74aece06c1a930e465449f7892be49d83763fe60afd86a1f69d3c8c643b0df15e95d566a39b867bcb7a5281e9ebafa4b16caac35aaefd290e4ddf345ba0a65d52a126522a571f8b4a791d192d86b681d28c6175169273890750bdaab96ab99662a4faba7e70ed98459a591636d6693a3b16e117870dcd31d116fa9e511e377f11a550e11789ab5b4f4185a40a69aad65669a820bf7f0f9a0f7887a45a64dd8e58cf2e97d6e6ba2422b3379e851269f3a8cef5e823cbb26c7deefe69cabe6048b469f245ec3ae4f9469494294af60d878862981ddf458a4d1f2208780789c4a64b12a4dfb2edc969709af6fc22a6d1a6feb39bc064dfba4fbd58958a23e8a01b9092156a35a8cd78b2f4ad50537144f8fcbe99d73878d5222c844756c044987196b232d2bf907edaa9ec7d84e8f7afc710b9fab71
def v19 : Nat := expand 20 [1,1,1,1,1,1,1,22,2,23,1,2,2,2,24,17,3,2,1,19,15,21,20,19,3] 0x800047ffdc800807ff3c80000801947fe947fedc801d6800a3800307fa9780555801297ff517f5f7810507f65a801767f841818607de3a827c87cabe82b87809d27e7117be6788de87b4c47f0957e810846b88042e7df667b5488385c8b0fb72953796e39093183b656a58887aab87a218632b6d8637e9958d4c68c4546933b76a2b91e6899b99590d67a6bf94a23971f55f7f46fe119bac79106d649157329b8b817a086f6ef304e3d3a8a9aa08b75ee5b56738a242caa5855ee095aa8b9ebe5a566a7852747ed19c673af725627ae565539b566902c483663481bb918ba9f5767064561bd48a0e397d3b85df860eff9319f8a5b58992c806e8733d293bf38e9dd5e0c694ed6702bf7b40476f267bb0a88ca3628f0873319fd24677716f6d59321886d838ccfe47bf1b4d5d983036fd6a766e291645a2c8068c6940aa8bf9727cc8b60f567a1a3900d597bfa724094b15ca95c27383675f5c566d490760a89394d2758beb3a0fa1869ef865dd766fe99af0b813a4e04c94bc09ae7b6e6a77857155cd19eb3e739be36fee8b8f881dcc68ab64292c85d1bbd0d7685b1675c9e5177a1a34a32c56e184932a2d7ea140f844d16e9b435921ac632941d1c896a3b997291f49a43d2e9accc8fa8788cc94b964ed59ac918c60bc4a143b959a7cdb9459fbe44494c7d5089ab829aa174aad6c86c
def v20 : Nat := expand 20 [1,1,1,1,1,1,22,2,23,1,2,21,18,23,1,3,19,20,2,25,21,6,3,17,16,2] 0x800047ffe0800647ff7c80000800ac7ffc07ff6c7ffd4800ff8012a7fc518021d7ff9d804b27f5ab809667fb91805f07eed981d787d8a7833567c4e282f4d7e4048321178ea4888b17a190831b57c00685edd7897e89a6678c7c7dd348b7fe791277b1fa8852882eef6d6b4984076acd089c8d7b2a8870f068309a329c658fa850cf89a848427075ac18cf347c9f985c2a7ff92709fb933536a3228795c75e1d7c52780a288824b67c4f917f797fa35869b9b6269101b6d81a85fe893d075e39fa1a5b721f5695b6915e086d8c63e627c34daaad14b22c9ee0f71bfd91857711358d46a66d04a463a6c03489858654afa32c17edfd6e499874ed86b678756a655bc9750c703517325f97caf6f7c9810908f81f71dce877ba9be9e678107304c842eb95786627e27c7c58347e8d9228be2d5fcb09a64a6671daa8695ed1d8af3f88abf910c764aada9cb45c570830bd5e4ca8a2e763487843b77588890f2eb2e496b409937e78860e8a3fe7c3b56f4197fecfa486c543fa94e3b83d2a6bf385f9ee73042620da6947f993265aba6b6875b57c6830967fb50b76576e6a37318a998436a0b587f5784ca38852b5e4c47db5b34d7d781524ee77750b75e4eca6859c0733a79318d9a9a640bb68dd66b13940f873e5371c2ea49157cd583ef2985e6f5dec8222547219b4707f5296faa1bcb0e51
def v23 : Nat := expand 23 [1,1,1,1,1,1,1,2,2,18,3,2,1,6,1,23,19,6,16,6,4,20,3,2,5] 0x1000011fffee4000847ffe31000202000663ffeac8000b0ffff26000d23ffffd7ff383002571ffd9c4002507feb4d004695ffba0bffb317ffe31006721fe91a4039277f7035010999ff7d6bfe7d47fc0cf018ef9fdd1abfd0fa80742d000ae200a4abff5a97ff0cb0030820cf073d62c3833e2b00c20dfe229bdc4ba84054ef8d14609a4ebcd359830088ffaea60da373d6ad18441991617c1eb1f4448c087a747d1cef7dd5a38bee776739ec50d70fd93de14356fc67d9511c5f49ee45bc4f06d803c053a6c8e4db6abc4f18a0065ae291e63e165b238ae7a9d82b33c3643c5c26eb1890e3e2d17c06a49f73b41289ff0511399a65194cc7d46367e9e3070b8162812c36e254b1da2f25ae5aedb953542763ce9980cb5de0b5de637ca87789f31b5c5e392f410e3e85f3a45f69f9c4c73aa268188e9528578be3579943362dc02a7add0dee9bc8cc06980bf3cbaa7cf5165bd9c5e5ab5dad46fb1c9cdaa9cdb538d68ab9baa5331792876357dfad61376858816c8134990c855b362f39ac4e6df09258fc92ae7e9390d668595a79c7bd7eb6afa1f9f927c732ccb5aec58d32bc1e6eadc9ae09e8621f86d520607707a9ca5e29494351b59249b6652d7a97dd57980147efe28e5be9a75a0040fffaae8e7ae3ef6de2db58ce4bf9da4a474d791e382e5a9e44c238967df09784219ccf6cb5ab079a5d6d946fd920f63bf9f0f43e68b76648762b386964d25c3efcb393240840417210155b6872b67af350ad78da1f4fc253ddeafd4d12562e5a2a9dc21ffb0a26d870e413899e46c967
def v24 : Nat := expand 23 [1,1,1,1,1,1,1,2,2,1,15,18,6,2,3,2,3,20,2,12] 0x1000011ffff04000607fff38fffe72000983fffc07ffd8300004e000bf4001c17ff5530003da0026c3fffed7feecf001b2a001df3ffb337ff2bb00545dff3cd4014277fe448ffd612011ba4000ad7f3f77014d5e016493f85d580177500cfc9ff2b6c0251b801ae8fd2a260b4e63fed097e086102be82089dc3ed69e80325cfee82a05ae13ef62e7dd9650249f1fa43e3f983d800b74fabbde04330c35ca27866a90487de23fb73f36147d4c9b138b1df2183419fd382339ef62106031d9c08e5179ac72f4cbda017993ea6dc78fe60f0296a29ecabc10b2785cbb1271e61310b3b65998e09a703dd61f5a8c48ddb97e5cfcff255a3a67641368677ad891cff79f8d6c3bb6027b7591105c69d95bdb7523381d513050141ac87e3c4ea0870282ca125a2bfeebc12fa7128c725039e26e7db466cba4a4db269f61f3504436553a1e8bd1b7231c9f584502a6869a1af3ad49d6993bcf6fb628af31f0e65d7121b1e2bd6c03394d85ed6602d388d4b918acd1e005d747fdd6c0ce7d45e8e97046b639cb3a0bd6fba01439541c9218acb1f1a84f10b7a302a3e002d27d6b82fa8eaaca9ed265520472aaf80e4b4aae80c0a4a265b32bb9b2a5ed90be15bd49aba195e7234c146bc0d7bb87a9349571663814e3d1edacd4a9187a9c313a73dfd41440e6ff6fac020859734c08cfcda7b70c6b2a113d2772bfa7ac874a6d5fd22223c174e4bf9ac9ad6c012fb6b2b4a55f940ca7bae2661aef03887611616ece87410db6a3eb7cb9e602ebac813facb3cbf3e1dd7011a2c0b6aff31c9776d7b
def v25 : Nat := expand 22 [1,1,1,1,1,1,1,2,2,1,25,2,3,19,2,3,18,2,16,3,5,4,2] 0x2000047fff820005c7ffee1fff58800552000307ff87e0000b80076e001547ff079fffd3800e4dfffd67fef4a0020c801959ff9c87fdeda012da7fe4bdffc227fda89ffb1080818a0011c7f04c20278280bb95fd2fb7f34ae00daa80c1ba0087b7f259a01fe9834591fc4c67ddbbe095df80e795f21ee7d6681fb0cb833e71ef0067a4eda0bc6a860d15fa0977c48821914d8c6191fe5c27d91ca2080e892371e880374d47df9b767c9589d373a6a1b59ec48d89b125dde2e709c0a4e94894660a11dc07ead0e68d9f8f602e1904e79dcc5fa2db87e3bdf64a561b7b5edbef855061a9e6e7077520a73a7fa685c9e9d8bac89c50958b5e8215e768695e9d125e93c5d227de584e7ade7f2698a5fded0c896c99e2684f60d3ae1d92595b8e19a3f94983c28bead7ab96d86dce75faf21e3d488be428ff27542bc691deeaccff1d07f94cdf6a717f59392b5118f86706ae2558e83a13a09fd162f6520e307c711ce645806a975e0eb2ae0c1a1817ea51f00e4ba4968296530028763eb98bbef642cea34fb393be79995e3cd732a8e98669ae7f23941922a0dd0863875d8ddd5864736a54da367ef6fcaed3f685bc69901f59049691d4e90ec4610053c7de86ace1b816579a29bdd68e418f65023ada6b6f6945f705538a0891f55ebea88d4f123d0c1a3b9da3191fbbbe16f2e5a26c23b493b291cd30920f45b161d98e2e5a73306dc31841349e1199567b22bfafe74b8d777204e8478d5580ccaf4433a6f79bb3d889f63
def v26 : Nat := expand 23 [1,1,1,1,1,1,1,2,1,2,23,26,6,2,3,2,17,26,2,3,15,2] 0x1000011ffff040005c7fff78fffcf2000ca4000247ffb290000ea001824001737ff14f00040200439bffd937fee9d000c1a00422bfffbc7fddab0041d2001f33ff92c7fe53d002b3600d75bfee707f912900eb5e00ccdbfe47c7f621500b35e0264fbfc20e7f3e2f007c9202146402d9d7ebd0300e392077873fddd97f4be301e7520a9863f3dfa7df7bb032c8a08abcbe3a757bf922ffacaa0c58cbd3ddb7b26c6fe6e720f250bfd52a7c4e4d067b1e29424c13e8f83a8b70f50b6263da4135587e1d8d09ff7604e393c2b2b6f6758f537b5fbff9b60ca666410ef79425f5f813e60fa6c83b50eddbe622b04604c587cbbb361e9677f684bd29687979d2fb256370c5be12187310c8f279f5ef8ba2d6cb3559ab0daaa2dc25eab0856154be44de287a6dd69bc2b9275d91f2573eec463449c39f9425b73da94288d894ab71c8cdbdd06b6f287472b0e92162734914c665d6a7eaa16b350f0fce5d146630cfb07bad5731af21422e8a132cbf446730ef11f798a960c3d13b757169c6f419d64231033ef2c4430572643695e28c1edf595b690b1939ba39bfd3bf7eb62303985ffef91d41d2b23d77031196dbbf577bc502dc37adbb0c0da2e588d232bad92d04ecb98ab0f81f195b422702eb2a5aef9f81e22d07f256e27f665e0f45de0a808f35afc3796819b64d78b3b1627a0b96ffc6d357bac5ddeb04d444d2e2e472c0f7bd1c9698ae8d1fc709a5f722d19bc5cfdecf3e11d506190748be226e7b5aa2165952e9e163f70c9fb7bdd33c6c22eeaa232787af657db3d38aaaf7d36
def v27 : Nat := expand 22 [1,1,1,1,1,2,1,2,1,6,1,2,15,2,3,14,4,25,3,1] 0x2000047fff72000847ffc6200080800341ffe90800251fffe38001e2001537feb6e006287ff1ce0028d7feb92006f57ff069fff617ff1c2014417f52e2046027e97e604a847fa5fe005be7ea14a0c98e7c28fa0ca2c7dec0a057627e330a0f4407ad5820bf28821a81edc3c81782a0f9ec7b5742003098537c5dbbab8af1d5d724e8574f9ebebc8a3445ca79e89387de6f518b661dc41878c49e5e428a88bfd1db7508392ee0be917fb139f5bae7adf1a2e99a77cc020ae29738f8e4ae9473799612c9c7232225b7af6e6a8e24aab72c53e4705679381e07bc072c99a7524971211df63ae853a121a7d07991fe0bb4c73321e3dc477853a9e735d7a7ee626e288813e5818c99629de1a0a46ee0c222dc2829e0dbd83ca1a0696e6f8912049f30538d5861855c9a27481ccd0f8fe37da608e9f531dc6f678e30699f6e798a5a9a33ea878585ec07b71ca36027188aceed9e50b83385a755cc5f057a202da94f431fd399636e5ab1ae564779620312856ba2073a95f6dbedd07e46b5ee792bb7a007220bd77e0c9a2e8ba74325ec9e82455296d11506c1a1de122b7255d6174095b0189e41aa75514dd978373adb6a753469ba9210a28d07ce55034db50de5d9f7b93cebd7543390df2d1ba21978f2cbe237ba0275170f6b26c821a2f6acbe2dd243fd4afc5c844883b37d9b19695a2287ebd06a7931947b12f09b9f60da99b8d99612ba9dceb7a1bd8d7002aa2f6b42a6ee7c6f2220b3357c52bcdcd4416e53cc09e8ee6
def v29 : Nat := expand 22 [1,1,1,1,1,2,1,2,1,2,1,3,25,6,2,13,3,4,15,26,13,2] 0x2000047fff82000607ffe71fff98800541fff617ffc720008c80013e0019e7ff1e6001188008edfff0f7ff49e002ed800ba1ff9447ff056012dd7fb6ce010197fa7c600b8680439dff7bb7f46a60368e7fdf6dffc7b7f7d1e033ee7f5dee021aa7fe0d5fbb3b8211b5fd9f97d2b6610fcf7f1419f3eed820abdfff39809f1dff9e97ead25f74238923a5e65407a6f6229c737b12b9ef117880e31d495c8bd855f108176da8e3346b835db9cbc12832a6e250e27c29c5f7b917c67f5f348c968e21a204f7550127efac6c6d4a0181e80d7c1f9ceb90b775d25606e9e967b8847e7d1598ac48301626e6a96851c214bdb76853a1b963a07e2555d517947b2e54e56134b1d0c098807822af31886b59841a37480429a8038019e91bfd99dfdaa6e9b267db19e9dcb7e35be63e099216a8ddbd4a74f3a726f2605d29866fe95826e9615e68e835799cea47e8e7b14d7e5c490c669bcf77a7a463517931bc4ab8dea92854d05345995772dac26ae5738e550c2564dd6c05982588af3644264ca888b88329bfff37f1518b530cb4fa9c50b75e97b1f3ec4adab17302220ebc5aee86acb50f1b3f766d416dc9317b8f991dc8ce1b407a7b4de9f47d177db042744280a699982a1c76fd51df798f4caff22887303832dfe723101669d5d9176f5908ca7eb5bd71e7523bceadc426b9bede6faa5add3f7b2b437324f92facce680168e80a164b99316c43ea436d5bbee827973f3e08fa8fac55526937247022e525b31a4aa236305
def v32 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,2,3,2,3,2,3,26,2,3,2,26] 0x2000047fff72000807ffcd2000488002560001b7ffaf1fff43800a3e0027c7fe1c60037d7ff8a600b7c7fc4fa0044c7ffdae0095d7fc7a20088c7ffc0e007767fa7e200a2e80848dfddbe7fe61dfe6d981a549fb94d7f9db1fe0058242b9fc77a7ecff9fc24382bf55ff8027d08a600bd380ff620908a7b299a0aa9e80b6aa093997c112e0c3c5847faa02ead7b411e0b252856561fa5a07a3039f3e8c8651e1eb50c774735e2772855329ede1374e919e7b13846f1a139517d4ef20aec78ed1b234ba68766b2427ed9404e22c1368245d218c288c32dde954770759da2956771665981ae5c07217e99369ed05b32a76790cdb150888ce1a605758bd17247f29a7083eaecf2ab126a9d89e9c6b5e8bdfb91476a1ebbc8483e9fcd906092f9768835950c19801d5d88b55aba65dbaadd254b6efa5dd7d2f8c41fa3cab1882b4a1ee3d81403a7c7c49251c1dda226f320a3634567d9de0ef427e4fadbdeb98081e60c83985408a6e08eb1fdb9f938ab2225a47e17b519b29f2dab174b9e7a779073a1d8d3a7a3d31e040044192d0846a3c88209be463de3a1784aa31968d0563a6064a1b6d5b9ae25ebe7d378569342894c48ac669f8fda13cbbf91aa70c967daa7a26eee44677d5a8f5f7fe3458515f3834690ed9259f6683615998b1399ec95bde22f386e4bf2fa6ced161d8b5a85de96beb6a9f3e403779c4c95766597f659dc2a9c2be3a6ceb94c4d9bc7dc0885ad81fefd08256bef7f58b6dde554a22d0f5ce6b49d
def v33 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,2,1,2,3,4,23,3] 0x2000047fff82000647ffdf1ffffc80032dfff687ffed2000687ffe9a0018d7ff606001b37ffea6000ec7ff28a005517ff5c1ffed57ff7260084d7fc3720180f7f8136015048004d2013447f2ace0667b7ea82205f727eac760659f7dbc460af9d7bca460b8617ca1b60a50f7a7c3e14a697a92ea14b837974a21d0e37a55361d3e678e59a24e4b79b2c62cb3e7742be2d5f87de3ca22ebc79d22e2f2937cb45e0d9187b3ad1f262c7dead9d375376f8c9bad06817f99a0a6e8054c9a9a4c91cda9b051c929041d7bf0a4e24dd3806a6dea1e320cabc2e1faa7f9cbc11d00f4a98939af03390b835ab08493a16595ad78551b587d908ca899975447e4ea98711b843cc5ad7e970016d851da7b6e71af7aa6255a5c5602725c35ea01a752bde133f3811d7abda1980994ec0459a04e63098a49395f707b008fc9cf2e4bd771d2ad39316aaefab9833515d3e388ff37df363acd71e7dedadb5427ed0ddef0624d001f22f644f48a09a596f59d1f658b6d01ba6a45774b085de34188ff5601cdf9cfc4dc8734b6f98653a51b7341672410cc0f1a3b31cda828e06308ba3432319fac929718b332acd639f03fc8950111263671b88cc6f3d45bf9c1f0d1349d488f65b2ee17d86f1c53360631a2abd43c67f914aad0839f799a19cf665f2c73b6ea4350751443d7a8725bc9824af2b75a7c6eed46a357cb7a739c20fc7985fa71bbe31131c86a8258ec26423ece3c49c3fa1c9aed143071ddf62dd4766b0c59fc386698bc8f3
def v34 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,2,3,2,3,2,3,2,1] 0x2000047fff820005c7ffee1fff5c8004e6000637ff941ffefc800922003987fe925ffcc88017ea004dd7fe355ffbcc801b12001a17fda8e00d667fd6c6003117fe3860038d80660e0044c7ecc7603e108058adff7277ecb22025d47f3c8e08f4c7ecc89f8c1881749e0bc5d7bb4220fc057e6b01f4f5f837fbe02ec07a8cd60f1a87edf65ef8f887a1da0655974b22e1c1c687c069cbf008bceb5ebde97576b22f7f185b0ddb066c8b0759ff0607b08b60c7a48fc0d987cd78fc4aa2fb5470a8961d560865855a34af95e4320f45f72bcd1ec79c8612760ccf37714d243d3e67e61e073859283d9fdf9a748a120febd79ddda46b0a6f3a066d72556471a129c1a2debda177e7752a64a5f162d51a729ca8e3a4dbaf7f655146a3b6d7fc2a1a0cefa22a895f3a4735f7b11fd758c709bf943933249c5aac941f66196b572872555328aa42de3442363afaa0be5c7a0ce9dcaf3bba47570cad75bf61b0d019def32028e07dce75aa30b70e28a65237b9d54d8a5f17f3885b2b92a741be07f997404e95b41b6759aa7dbc496bfed95c748a3381e5a20a86e6e7b1e76755156a99f618822c62e253d85a2060f4ccff5f5d42c19e56b8f703f99ee7754454b7f2de7356ef1b1f7d6927fac698a16c83fb1ea365955dee25f50551fbbbc9bc69fcf89cc8f5de545e5f718cd5c6240e17edb213c0eabd2ca3dfa5f563b11bac6e739eed18d3eb6df010853d48b338f226fbd12d660f64873615bc05ca016c9cadb0f80f1538557
def v36 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,1,6,2,6,2,3,23,2,3,17] 0x2000047fff82000607ffe71fff9c8004c1fffbb7ffb9dfff9b80085a001e97fe6560016b8017b1ffff87fda5a001c080347dff8d77fcba200dbf7ff756007b47f830a00779809591ff60f7f004e0497180b1b5ff0f97e760a06dd2804425fbf977df8d9fef8a81d041fb4927b8b820e753858ea1f24827f6cbe1ae33847c69efd1b7b471a03077856bedd5ec2703712205af899c39c36457d53ca436fc8e4a91e04537e7d823d06c8ae805ae0e172c10e23d61862601831f472dd8a599338d07bda4bff7f4cca914408913f5c42327ae7a654b6480b8a5a5fd66f5526588d480b16d96fcd7b251e8eb8c7ccb5177d2787935e464dc754a05a2e707a65466943c88bb75eb118880ea2a95f6838589d1d42844b022b64b56804dc4b01704a65f6f397a42fdb8c8697f8167a8d09094c9d3bbb9147aa3a145790c6d58db585ddbdc298173c9c5f142e7af06a416347f97f9c83668d335e13a8a6ed59d927609c07d679e5877e7be0c25fcbf98e2534b98a639da6cc8cef01c6cf25c5a0d94d4066cead8fe4e655405dd51c8ffa9605be0526702f60917105de2251c74887dfea48a860ad9e85e741e06be4865b68818d017932d55f926e683a69a0c5cb3d63eee18073ceaf4186092707f3899a87ea65a5f5f76193e44a9a341ae151d8b79b25a0657a2e4411467ccc88eb8077814c8435581fe6a11c54da578b72d636354d57ad35cec0e2493e74809b98d2333cf9085f01a4289831e447c5097dd5e690676f54542f8c15
def v39 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,1,2,2,3,2,4,3,4,10,23,2,3] 0x400011fffc10005c7ffdc3ffd52002eefffbb7ff56c00221fffbb002667ff0d3ff7d600487000647ff29c0039e00940ff8b77fe4bc031c5ff25100a707fa1d3fa26a051ff004227e365c0957a0239eff8007fab5400572001db033d57d335bf36ee0e56f008c27c29bc0f79a0e0cefbf557f3e0bf0bea16537003fe78c2a3f64ae24dbef98c97c9a3beefba1bff90876974ca3bf7b76364c0f47fc75d1bc105d20c9eb092c977b1c3bf74651edb0dcf76673c458d2e44d24f1d6975787c198ea0a3291a32e72d3c376e4e6e523045b2567b246671e4445ce5f797820d3f0c4e37203263c86875d3d5bee5823502f6373742390afa4fca1286ba5e6a9c32a2679ba4bdf7f8fe1fb77cb5d8e1349f7166c8737e8de8f12cfcd578811c3b19edc58e3453946b2603b60ee45e32cf6fc99444bd263d3797158fb1720c4217dbea04f0d280e89be84a648d7630f4aed4a58f631aa1a456b909f1a8c404c98bdd7827b1882e9be153152c1e50c2fbabf7f330cd6af91d37f128f8ae0e8af8079d64a90fac66b860dbcdd581bccce01bbe524bd296d0225d233f46887eb975dd98596a1a10a17495a1e0da676ae58a8989984809e1aaa808bfc9ba3ce604b3a1715d5fdf7d7410d6d46dd875c6a27e3f3d7c165011b0b07a4aeb93c166386a75298ffcc086db322818cdb4aa0fce7715afcca18327377562d5b5bf07803c59d47a033c00e2bb079718c4f713fb33
def v40 : Nat := expand 22 [1,1,1,1,1,1,1,2,21,2,2,19,3,23,2,1,3,19,17,16,2,3,13,20,4,13] 0x2000047fff82000607ffe61fffb88003c1fffc87ffdb1fff878002660025e7ff2760006680025e002097ff26e0024980105dff65f800bae0096b7fca06012097f9b09ff07580e059fe6cc7eec0205b8e7fa489ff10a8108e5fe42a7f13760e44d7d4e19f6bb985ffd1ee8487b689220b5f7acaa1ef14787a989e29418254a62911372e33e0957892fbf1c28597e237e4f34c6d1be9f9ed5945b3198052885c1e2811562c532519198aa5c97426392cf52308c0673d7a38bac8b37e993bd6931e8221e0566c27e7236e7337edc31d3a849a9a46597c4382523587411322813882f9f9cb3eb8a1c6a069626cff5a326e081cb51625288f26c21e6b657a42280cf36726f5bbe4db4f6d1847d676d3dac34fe68a331ee7b2ab06d9f9f47622b7ad54237cfc05939aeb96dadaede16106df08d6b433142037a4930c4d1f8d8672a0263a715b4698f33b2b812d9b42a661489b015a57a5dea23102c2ae41a0d57a83c622932368468a082a5838751a93fb7363b2245297d452dc09c0b0614587cbc972f35bf87280aab227a33570172030a68b5d014681095357e3ec065d0ea68dddd93d5ce56e906b5b5f3ced2611495c4195a718dcc2794703bb161d43310c1e1af918f005d046deb3b85fabe2077276e50b1fec62995d389617f2305cf01663fa28bac9ddced1d35ab1c8d6b09616d95ba3f815a836612607a7fe8a23ffc124068e291109d7c5ceb5355f55328f4841ebe46b30e7565a26f26678d539b21c03c3ab1f16a97
def v41 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,1,6,2,2,3,4,3,2,3,20,4,9] 0x2000047fff82000607ffe61fffb580041dfff827fff21fff7a8000de002f57fee0e001dd800331ffe98800355ffeb2801151ffcd77fe84600c4d7fe0d600c797fadbdffb65807471ff1a97f87de032097f84f2031f37f372a0329a7f10fa042807e6749ff1b980be2a046b57c09921577c7ef29dfbdcd80d07dfd9bb7ef49e05b1f7cf149f79fd85ad11ff1367c1a26164bb842feddba358b02a5e1f4b827d5600e777e3c45d0970930a31c07088032960410185ea89cff5e8a3abdce91a8cf8d5e18e77fbca5f7af889fd39f58ba7d3cda267aa81443a391ce78a746354a28667820cc496a8f967b5c151f52e6070063309a10b4f66829e798514f215668a5479cbd9ea3b96e9a4ea1cab4f2bfe84c4a8441d1bec938e66ea6d0467917aa4535d9f18358233cb1ed59a927c872d419e6a8a3e08d2aed09f0c093effca027d95f7779af9c944aa5b713c9860cb945025e4aa59f1c296973aa86270f5ff1b630cd9d5ae58f52e6eed16bfdd22abab69465e1b65f5b1dea852fe53cdb5726c3984362228fa59840f1074d835706e62da8e5f270be0b62f3ab8d5ea51849e67a8eafef5db88517e574a659b6605151b4a92731448f51ff563049c6051500f4da078377e2d9ed2ae6094f28c0803570927048a6914d1bcd6a9d37c1ffd26a31c96b931087efce384845105e6eedfa02c972c7a1836d3aee750e8d1fc27b6bdd8845e767b8ba5755a989cdd4035b3611aae9366e50cb95edb4b1d3bcbd8544dc2b967e462d7f
def v44 : Nat := expand 23 [1,1,1,1,1,1,23,1,2,21,2,2,3,2,19,24] 0x1000011ffff24000487fff90fffea20005c3ffffc7ffe510001b600017c000af7ffd0700027200062c000ed7ffb03000bee00195bffee37ffe3d002f5dffda1c00b767ff85affcd0600857bffe6e7f632d00490dffb923fa3707fcacb00af69fcbc2406820809ae0fe778a097cd40da187daa9d06645a08dd03df41f81aa5b0203bdebf2940e6077fb2c4f18682184c6c0c1ee7693250f037e12d65ba713985e2c4ffcbb9d71d941e9607ae09ae8ccd227db0bf748e78f91720457a2e668c2a37792f639148ec62e6c746f83277da70fd47a5e969732ebd26f0c2aca95c58337e3b593465c92edc91c23acfe4066ba833bcd4e1c5e38520cc0899ae5bbd0e67d64244054eae575944705fc3a33f4233ce5778c872e5d5f1547c635915e6ea9889172dd9a05cb8fb6663f0b2f1d9ce29dc0433abab527f74d0dde99fc8603414c0bf0d3b45b655afb4bf43375a33cb1ccb9735fa1dfadb40f3c8aba4d0ad5bd2d462e7918a4e218fdc21fadae28699d41948a2b6d55175185e99b42db7e426df782b4a346d971d610748fe26197364678829634f5ea2165438b68e7e6df4fe89b29a0c749aed2ed538a39190caea98f29e64b7c6398b525119c7f4fd8c4849c9ea07d010af76ebaa37f721960512a04199ee0974a5e82e2bd3bdb0983619e8b33f978aed4723cb42b295f660e6568c19b9c21f947b438cd0577797176d251707ec0d13759c8f2c185e9b3d9a494c8956cb0f00319600d9e3a0b6f857510cef22275bdc3932fbbe4922d6b106c82c3c04e05b8eac27ee449e35a3a9244b
def v45 : Nat := expand 23 [1,1,1,1,1,1,1,2,2,2,1,6,3,4,3,2,25] 0x1000011ffff04000647ffef8fffff2000663fff5e7fffcaffffba000134001d97ff817000d95fff1ec001fb7ff9dd00075200070c000827fef750048c9ff634c01d847fb685008fddffc36c00f487fac4500fba1fe74bc044327f2a7f0184b5fd016c06ffe7e38d501d6c5fb9ecc009f47d985b03ea35f4fdb40d1bc7ecd2d03791204706c17e878065c707685a17e76c00038845a4304309e0eda4bd76018324aae7e87e00683385a5678ec54dc10e9fa08f3692877cbceef5f1aa15bdc3f71ca8efed919cefe525594ae6ab9389033298d255a9c49538983d1e3185431f28f8ba6ddc67585ee3fc8d7455e301e6d5d2c76c9cee582711b7a5336da986f5920e33e4a447d5e8e3c3b53a876718c9cabc57a2f02d35d79a1d2fe43032c7dfa1eeb9779db7a0b682cb6a6fdb1351fdd2817c0e5278a031f3ba91e21af6c9ab6a91f931361addcd24fc17bf96ea2fae734f9571113018614e7536ec5b7953583adfdfa8009eb1095259d743471d5b9135e51a891e4e7a841338ba53d2d409b1a4347e46879fbab84909fcc28b01fbd7acda434d2f8415a00d57aa2f54a090f08a10319038e30804468f244ce8de5c0ed1abd1a8a353e6fb66116f589525366887678eecf8e31e3fc22f6391d2e15a1dfd6f6efd6cab1c2ae62c20c4e9bfe153aa9c825cb723b65dc95b8a24483a29958215820a5d5fb18b8d3e6654644b8dfc1f5276a2bc2c7452c80317650a7dec6dbf9beaf793ff7668f638d58879ac1dbb2f491cabd98ca1993a7c1a3d0d3af916da0f300073180a34e106fa3a7955
def v46 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,1,3,2,3,2,3,2,3,2,6,2] 0x1000011fffec4000a47ffd6b00043200032bfff697ffd5d00010a002213ffedc7feced00205e001fa40025b7fd643002f660081c3feec47fffeaffd5fe01179bfee617fceb700287e01b9dbfc8347fc15300d9de0130b3fc11a7fe3b1009d86004a1404e097e4e5701056a067473f4ada7f2a9302edcdfd577c0164080c1e6fc247a03c50c0f4cb7d174300d1e208fd0be714880cdef04847dee8eb40f63c8327ecf5a64608a81420de17b3f8d05a106156dc3d00fa83c63109bcade596dc1555885b61ceb06ce04c62c32914740bf50129c20cc5fbb30bd7d17930ee909c697bc1998b846b90e87d92130d9c1c2b07fce0af4b6763d4a94066f180a3c115a6260f4a6c70fb38427290798fa254f943c1f08a235cf506e5dee96ca544c6f90ced5013e3451133bc906d39e6fc5569a8d87afbdf189ab3cd7f28966bbcc9dbb56f3716c3a7eeaee1eb4d84d743663704469f4cc1bb03d4c213a92e567dd647ae350af8d45992d3716aa66cc4bddd7f8a134f3d861c9baa4e41caabb26e3884102e5d470aae4febd2b5fd397df8f2c9ab15b50a4a62cbda58dd31cf645788db12b20553b013aab4eae6c34a60c56a3186cbcbebaba4e71a165e836876b89f36b3dbd9cdca6bf5bcbd6973c0c3a35dd41d74ef25a62fa878a168c2f12cdb8eaf480654f628cfa23a75b319a8657387b9573ff680eec1429a4c7a180c5763b289c07ccc88722ca47648542bff7b227f5aa3b7bb19acf34bc39a50c27ddadf2ea888de92d6726a2e0b3013541abe5f969a3eadb84a9f6e81341c731a26a280
def v47 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,1,2,6,2,3,2,3,2,3,2,6,3,2,4,3,17,1] 0x1000011fffec40009c7ffe00ffffc6001323ffdf97ffdc4fff8b20041e4002757fd5ab00206200852c006387fbe24ffc61a01eb3bfee217fd2e2ffc98e00991c0369a7f3e3100c46600e64bfc3618009f3008a620306f3f56fd7fa63702fe0dfe3dc4017ae7e12e101a4460a1d6bf528b7e150903b7d600f6ac00fe17e9a59020d71f8e97c026eb829380fade4a04fc0bf7dd180b55306ce25f33543ed98281881b08f4d1f319e3dd94e859ad8fc67c60dd34bd8fcb7aa255109dd5f25b93fb03c7e9db7001442225dabd2f3f895f0ce950ce2fceabbb93184506af62ff5ea9db4311cb7c4793087df5f5dc7bfdcf18553310d0fbdc04ba403cd18c382ce7775dfbde63ca7fa8e6caef1bf3a113323b24be80e3ab38017157c4bcdfc33786c7d1789fdb92be530bb76fe7aceefd2a4faf4bcee277479b90d5515c883dc51d08817720e49561de706cb7a606dd1b0fcb75dad10f52e6f253db152d01e1aa4814208e38c391ccb224ea4745ab075ad0b94a8c64a653a62cf388c8b3698c862b214f6c580e6267bb28f25802b4da19b5758b69c589480762c7ec2f35a09c758c6923db61736afa92c5abc60e20936d1d00275a3b55d67154ca92011094b320a8173feca5407283bd379d1f6d573502ccf2792a8dfb9424161519ed82d4fd43de250339af3b247139bd37fb97fb27763478c83308ed30e34efd0ba22f9fe970d75643e20d941d259e53b01d8909aadfe15909cda21820b3a4a469ab83bb39f7a9173a9f08b1894e7f43d5670a323024ca2867e7143af3877923a83a585455
def v48 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,2,3,2,2,3,26,2,20,15,2,9,23,22,3,4,5] 0x2000047fff72000807ffce2000208004d5ffef67ffcc2000e0800366000c57feb56005ba7ff722000ea7fecd6009267fe772000ae7fd79e01b877f9436015137f896a01f9b7fe59e002a37f7a4602214801e71fceba80232a014d37fffe9fe293816711f621483e3a1f5aa07ea32e09cc28174d5e5b65852e46027e27efe12033af828529f02e68575d1f87d07801be1a8a47b7799dfe048467f6023b178fede2ab937937de1e0f48370e2169db76fe064741577b045fee5a83f762074717c688209eaa76da3a1253d7d21a5ce3f8878bf9c52c57c345debe1a7fc10df4c4b8f297da197c95d49e24218788c36220f5994b3d9112688c012341d3743c26198ea9213058ddf1935f0244e146e701e1db42972fc989ccf7da6662e1f36ec055f30e97ac1a5c760a641e026eff35683a614b047dfb09fc4e04e75ae9499f7f31d6206d76f0bc6c3f26877521f6e75bae51a282af8b0861f8b5b8db669e73e68a78c5eb94f7a05b1aee509262bd931c982e396493bd65d261b8b307ec339bb2f9716685e977d58d40d89a10a5566cca8aca471ee51f5166158983d9eaa900d8a659a5efb1d384ea2c87ad3ad874443ee1191bf5b46612dc5d3c0f34a6941b97ee190f63684e1fee946c0ce4b2a5592ee9158dfbbb5254f5674fcf26897ab60b2d11ffe29c2a84cfde97c0039c22676c721e7accf969aaa8e8485d830e8065a70d39ecdd64695fae81444e2ce65069d0ca0f62be91688c2adccbeda20fdd8826ec343ad01605
def v49 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,2,3,2,1,3,4] 0x2000047fff72000847ffc6200080800341ffe948001c6000657ffe2e002097fec5a005d27fedf2004657fe3ae00b687fcd22009977fd9e60148b7f6aaa036b17f026e02ca08009cdfe87f7fa896056ec7e682e02d9180467dfab1280d1fe01ae27ed0edfc64784ad39e7d2d84370e043477e2f56014b68612b9e457987d905f112c7e8c1e057ed7c608ded8537c272df1e5d7a312609c35796af21ce5b857ae6110f98c4da2475f77a47865c23083600dd5bd38bc40db46576beb45ff93961b8ad9afda8185cd9805d7a9c92387b47a58be513579e600a36b009ddc2ab935470e562bad8e82d1f9b531c813029bba5745448a1158d489e79448388d5e294008681cde25cf3c88dea636867cf0a3daaed1cfb332566fb77d7628e46287fc70df009a68e791b7bd3adb8a86d3e31c16199786af50d1375fd8624bb844bf4e0d2ef9486c131c17704ec17c0228c7e4d7f7e7e9bb64d800b82c8a04da10ee3c456c9ea0c15557689cf782cbb8956dffaa1675fcf8b94020bf6693899cdc19c514a0a63dd4b1330ed127d1ff25f18d483e8709db956cb23555af003e2629b99fd9feffb0fd69383e75ef7a9d976061734bea0b236910734d8fb9a9628a1422ef8d7e2953f5045894b6a2579712903f20eafd84886069a6f244f1e39de6733fa8e426a931a7f19aaa2b18fb22dc08a15c75f1bffba4863106734d8284d41e111ab307cf722b7a557b40fd553092b924088dd732b4d11cea995a6db1e06ea144a5e90a9c9a3b7f
def v50 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,2,3,1,2,22,3,2] 0x400011fffc1000607ffce3ffe7200260fffc47ff504001c60027d000ef7fe37c0024a0069afffc77fdaa400d8a0077affaee7fe6cc036cdfe6e900c127f783401b42015390022b7e28640e71dfb3a100db37eae04096f9f96c705cda7e35540b21e08f47036de7eaf44366cdfa01cfaa4982a43bd746decda0f25477bc21b9213a1df7ef159b8094bc37f7a509e2f65ed9fa2cc134fa2bb19078848aca9b48a1ded0fee0a6464754b7ca81de26acffbc7b0204a2939e292748e0883073d33a2a1178d47c977621dc515b19b66d1d4cb5195f3e79a57f074f2b286da0e474b79e0e8502812abe36bde1025df752d04c813fab87e82a4dd48fe408f6cdac4656206dcc184b964513248265a64d04411a0f83bdbb8a3255b03d8882b94bd2b2582274fde725be9f435b81a4d031d1427c262d0778e295778289b62ce15b7b5db171f0a2aa7e2dd2ab04d55f810695e5347c3d955dbda6f176c9999e8508d4a936ed0a93eba4afb5d8366d0dcc52fb4c7a43c00bd6c596a8c6a9307a20b20e768972787694c26cdbecaea3dae01bfc0a724285597e434d8ddb716e1b1e3c164a08fc51d57f59cce792762c2dc9deab1f6c33372899dd7af1d4e0edec43fcccbe2d0f458b3009b5f4574e2ed576586b42b8700e0b52b29a3b68a1d675cf6111fef1cf8dbce428281b27390b5ddc771f09c9f8ddc26ae75c4677174a16a1ef8af58d2260e4cd98382268a89a727
def v51 : Nat := expand 22 [1,1,1,1,1,1,1,2,2,1,2,2,1,2,6,5,4,3,22] 0x2000047fff72000807ffd01fffd78008f5ffd517ffd82004207ff459fff4f8003b20013d7ffda9ffe1f7fffe60054d7ff3e9ff5c3803aca00ac97f44da0304680068dfbf148159f9fee777e24620cbf97e5561fa1a382f7b9fd5fd7cc10e139f47d5929f838483b90dfcc1a7a13722725278cc99f9c54862d49ee99a7cd8de1b74f7738721f81c7de271f61b2880d21f99167f8cea2518c7e1359f10678ffb15d593f8190421a75b7c5835b99b195ee798c50a82f0ddd9e4377c2b1c44d38cd185748b7936b55cdae685a2c5fc4a393d099d7811a3ae461c21c8f65f276f2c8b68964018e9cace6094f97dff1a78f9c5307ea78e9558aff5d8922558565f897a3fff46113fc2fe9de3ad4840bd2e328f0578476271836f907a8c5ba71d95acae3a82eda2e7b268fa7b70209d9bfe5a980b7b0605241cb2b73749dba40a48061b526498341d7796b8f42e88a5bcbf30b82fad98c0de90b6d65e0b7d390bc70bbf510ea2821f0ce903baa2f751f6ca867a9e4b0c46af4ee3317ebb3af9886a2c2e1722eaa4a02536d03e985930a9d7358591f3344ac5c09bf11bd36662c678ad081afe2208c45fcc3a6109d65332e2944a75774546ae599bf8ce6c35924951c478451c3d64ab1d462da2cc43d43de318b8817a7141f8eb96c743a5fdb044849ac871a574bd211d8c902c2525f42b17146348487af05f396d82cbd176283f65655b22d5959ca9361c9687ee5a8dc129cffd69e8c342f1f273b4bc3a66940479b310d875b09
def v52 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,1,2,2,2,3,3,2,6,2,3,2,3,6,3,4,2,14,1,16] 0x1000011fffec4000987ffe54fffd22001ba3ffe597ff6c500040a005714001dc7fc3cd001d8a01411bffc1a7f977effacb602e6f40125b7f2b70ffcee602015c0513b7f35b2ff08de031403fefd7801f74ff8c75ffc314002f47f94f5032829fc5eabf91c980448501b78e00f813f4ab57efe4b051fedffa3d3ff2447fe4dafd7b0209c2a3f44bf7f18fefbf46e0720e409dce808e4efd4eb2063483f671d84cd56f65939ede85409fb884f56b06ca8dd47e441b13e89950d034c0dd343abdc8418cfcc4f7e141d305540d0da87750707876dd893a41cef9876d00f5e1b620624bd97147b7405121d21e960dc5ab0a6b5bc50a88ba0be4341d63570877101e2223332243ec2e69d95b06a96630aa1bd45b58064bed9434652c074671d8775914e5f4f657aeec1dddb77b012c1f7ea47f86c462e9712694fb82aa4e292ba5cd284d61f0ffa161f7dcbd6c5269b25546172e5ea8e1faa9598c90120cf19f2f55aa496b8844571cf6d59f7483de5358649fadccde2157aac7c0f47d3a5127f491264b75a8a288dc1e4faaef177a85db440da70fc6de8b2dac163c3c3ce78dbf91af3f53e375ca935976bebd2e641a14c4c282e51ae7a6888c305af8886a0ebc4577bae1f7d61e1f7d353d766f1287b192d9df13d77568d8f61c26608996efaf4efe275595a9ede467eddd327acfbdcf9f794f0a7c01085fb1bd34bb14be8223b7ee1dfc72703dcfc7b5b2593c68702043396a52bea22cba6b9532776ae709b2878585a59aa0421882c4852e9d20ca88dce6d7857362f85fb2edd42c3bcf0
def v53 : Nat := expand 22 [1,1,1,1,1,1,1,1,2,2,2,1,2,2,1,6,2,3,2,25,3,8,10,3,8,4,5] 0x2000047fff620009c7ffc25fff9b800e75ffc637ff3520073d800401ff8607ff46a00c2b7ffd75ff57d80001e00cd57ff425fe848807c520096f7f28a201e5b806705fea5b7f8c8202ab97fd709fef7780169a018847fb879febe080672a02d687e5bd6049f77f335a0405f7e4f46042977fe04601f0f7fa82dfb7f38404adf1c42825d7df8c1782b949edef68299a5fb5727fa639f8525820fce001cc7f958e02bf9824ff6000e07f4342131d17ed849eef1a824f360594a7afe55e671f869045d681a81c641f0cf0837115f934881c77e3d69d74bb263be008619ca2b38f6f248a52436775f32029456e896a206be6bdaa6036db73f9d20b1e677635df1d1598da51aca6e9000320457493d785bdc5a80b3463253968adb21aa766e758e0784a79cd19e61908c41921c8248b46ea2d05e9fd7ca24ede94138a0fb1ca184fd727df9206b17f9bb9280bcd0f1f95cd2d760ef5bfe55da52f7526da2906a4f05b28ea317e7d7600040874409fb3438f6031f2a2e81b59a469c07912e2111c69e5591fc78a9dac9a41e08a63ad6318f39c7336b3cd158372739f913fce5290b4744bb42c13981bb08de5ada7d5d99276b851d6e5fd7c570b1b14b2476bc9aa070e56c2ec19c0c7730f86197d67b1ab9a983fac5ae617e6f76661b0a09fac6a72db0af8aeb3769f3cc06e25f70eacffecd69affeddc8c4d808c1453d2c68f895aa89621d7cf36d996be6f66246591aa8a0c20f8dc07f982400738e388497fc75b802a43de6
def v54 : Nat := expand 21 [1,1,1,1,1,1,1,2,2,1,2,2,3,2,2,3,15,26,3,4,2] 0x400011fffc1000587ffec3ffbf200341000b77fe95bffe7e00583002f57fd9bbfecee00d710039e7fdc9bff5aa0029f0001c7ff0dc026cdffd9cff7f17feb13fff3603322ffacb7e4ad4065e204b02ffa8f7ee363fb81e06dd1012b37cdc63fef120614f020ef7f20b3f3c520ba0d04b257de5ec03226119dcfc9ab7e5b5416119f74dafe63a83c063aa351f104f08091796373d8c2df47c8f10f78a103404f2defc1b161d88d9b144cd920f2d90f5da9a177c16f6dd33f516d977a622bc803deae7cb82a86bc8540a55d65e88cdda173e063ca185ef9eafe70b81d1e4e32767be273844d97095d3054acbec94564c7cc3d4e0e1250290cc0d96a2c0280add7f3d8e54b136a00a51c061ed3ea38bd7e9933b46a1f52c54e30b8b526bdad4ea6539453c2aad894b3671f3dc9573f4a6ae72f470dae25ce4c1e70c67b3aabd49000b5c7198ef3c02d114317f40153b43005759868304b21c24a4bb558e7b99b554cf65a513083ac90197e324ee52369fec5a96d7307aa45b1672c8c5baa294853234f76d57b43d3f3ce2753a53f8f35cebcb337856f4c4ba87fc4b5e1461f3a31748e4aeb218a711264b2dd021334298ba3e1dac492c05a8fb81589f65c6a7949b82dd2f2aa30211b01d788b0adef12a8491a9aec5cbb5be10837387d1cb0542960c0e94567d162b8f290bfb7d8faf67f7d2e01183c05b4bcb60ffdad320e46e6a24218d15bd1b03de5334e
def v55 : Nat := expand 21 [1,1,1,1,1,1,1,1,2,3,2,2,3,2,3,2] 0x400011fffc1000607ffcc3ffef2001a1000297ff7ebffd5e00297002827fe00bffc7e004bf004057fcdec0009e00a30ffe177fd69401da1ff30f00a8a7f6a7bfd1ba048770006f7e131c0cec603ee0fe39e8038f40a42df6195071427efa53d69920f466ffa76794f141fef608c2cee40289c7fc08a31fe10b07b8c86fb2ba2f16374e0f7b6a75f11bf0a2204b52e77d781f4cbf2a09e1223156b27fa6d460671e6b4123ffa7e4514527edcfb29247f16992c43d459e0dfcf6b026c85b466b19cf75eef7069640bb56aa219dd925de485218b4e21aa79d4c5c1b9a314b94762205d6ccffb9e3d934afe5fe508ef96384237bff1922118cf25bb7c942cdde39a2e1f4d36e59349c5ab41d2fdf0f75c5f45e4a6079563952caa58535cc7c7c1cf5292e2c7975063f231a507dac6917875cb3a8949df360c3c55795353b60eaa8748c6ed3a4a13c4bf3a30dd32d3598a36db1648da0bed1190960cbfa3a7be0419cda84a7673363fc4d715d32d803ba93bcab4523f66d000e57d6d73d943db8821185602b06ebcd52ac5ad4c8e61a8aa63b1c5e0253f71b216390f431bb9479269c245b7da9970fc9b26511093e5f168e6250add1cee1b9eb7be3d262229ce00997865f94a3f70451e23b17fc05bd589f3ab6997873e9369559add8529c636d9e9b293d4a33911d7f544373365ea1f645d2412678b54b5bcc23ace25f1bf275f29a58f7171bcdee13ed08adc
def v56 : Nat := expand 24 [1,1,1,1,1,1,1,2,2,1,2,3,2,2,3,1,23,25,12,23,6,4,3] 0x8000047fffdc8000807fff388000208001387ffed27fffd17fff918001c98001ce7ff93b8003d880022b7ffff07ffaae80024f8007337ff2768009668005057fec548021b27fdcc67ffa79804f1c7fabf27fdee28066b47fe9167fb3e580521b7fbc8a802f08808b3b7ee33f8026bc81505b7ec6817f666181800e7f5b7e8008978017ac800412809b4680bdd47d92518047c9838bdc7c74cb7d79938411a77f900b7c8119830ec97cc3bf82dd89820d367b2dce80ceda8872377bdcad7cc8fc8727c07f9df87feabc7b1f2a8281dc8184907bbd067b5a8880f6f27d8718833434780c2d79d731900f727a1d337830648c463b8627cd7a637b8c2e447e0a567d4309911f6777337876529b8a91fb829ec46d3d7b86c4c67c149a7b807a7c9b4983c8966f6ffd87b98e87c39a6ce8687e5c198ecc0d7bef2e6ed1aa93bbfd756be491aaae7c470388e74478c4baaf09cd6e7ee67ced6792cd3f92b80f70457d6d8c8e9671956e31677cb9735db83a858d3e6c369c914e5b47b55d836547a1ed4464b8696a78b78fb3eea1a6a35cb1d89fc7b86f24369f748b9e17686afebe9153daa08037ac70614b73fcb78c8b74375aa5c7744e9f3899192f5796b5945d795d96a046d72e844e73609eb977c430342905a8076052794b9ed567521b339bc3ad86964dab3ec17695de934a41ab8a81bb86af732faa9966ecb2255faff7cb6ed19b9c01a76a2c0cbd86b4552179539dc76ca3a19c515d34615a3331d67c921f53e2a3699e2124260080c7397a7218995ee01e4e5fb88823a9e858a9b7935c54f3d74cb0bc52aacc6c5c66d68cce74d3a7eef2e69dad
def v57 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,3,2,17,3,2,17,1,23,6,16,2,26,3,4] 0x400011fffc1000607ffcc3ffee2001e0fffc47ffc6bffc8600227002847fdd640047e0002f0034a7fe12c0037600263003237f9bf404369fe36f00f4e7f0ddc05ae20090eff6b97f3a54051fa020f9002357fac0c000860960cffdc3808cd3e117e122d6f5e337f6c4bdd09602d4cf8bee82145402aa21991106d5d8406e446b2e0dc31087c3733304303d5d5216ecdfd6dd2b3f27f9dfa58fe2f9803e4c40e563d0351f8c690d264459723e530f450a7d9e3b99159ac0b4d2c2e7074fba6ac5d7a0b1b24d87f9b4b792a608df310a783324c33b5203f82d15cd73645b0ace5df314d47a5840a0bbf7d6229d12bce986ae545a2d62ca3d2bfd177a1446e461cca3d04f7082edbb78999d35f1053d8860302fb64e87656d1e559167ab8db6651a0ae4237782e63df905a7bc32fb695ff08c77299c1d9b48e397bed74583a239cbd30c788581449e5de351d087075a2333290a09b8af2bc3fd70ab0bdd159cc737699875e22d70d91e1e547881d88cbefccb25105fd8fcb83519e71dcc5129fce57ca9993cd1a92ba77ad8fe863e935c601a1735dd17092da2f8e5c95a52b40d223a1730fa9307b5adeead6694089c0af68b6a0866b276eb7b9a2d03bf01c38d1af8b0dd635f52ef9b476e96f6f811599c84dc790caa31664b6c79ea211662d164646da260266c962e0b3e0cc9a5349821ac5f894caae6aa65266b526d17b1bf9cb94ac6fbd3563b3958d16
def v58 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,1,2,1,2,4,26,2,3,13,2,6,19,2,3,7] 0x2000047fff52000cc7ff862002048003f5ffa958015aa000047fef260064c7fcc16012337fe579ff328803262007bf7fb3be007ec8021d5ff86a7fce8e0255d7f1b6e02fed80b009f3c49837fddfe2ba7d33820b9ac7e6362034e78190f1eb7df84758a02a7c7c942a04cf580d8d200142801c05fa2c1805fae138537ac3cdf0d788aa471ec01a794ed229b7a734cf23876c7ad899c9ba7942cc1cf7e1847e1e0264e7851523419b7b0579fcc1286401df1d228401fdf297984e9b5efb0f7be07e18b206dc9964e935714355dab438d8649bcfdd93a1e5b7a857fb666511766fc2ce50981799c49fd8229f2f0d94b5d96e4e5eba7d8596a1e075379ea023152b6aaf75f3a127a18e9e79177e6355de33e6d93b672fbf58a94ebdb43513af66784aa3fb8530862b5f6b5f214a7cd49250ee87b9cf614bcd8d5ebd83c36a5b92545fea9d74e9ec3804d492aba70c6398ea17c0b68c669f8e05a870fd02987bceee937f389d05627422a3b13e33824543fcb2825d7858ffcff323d0d6013355257b3f79fa1a0b9aff584f2691e49a042fd23ab0f4baddea7f8dc1afc7a6c27c840402eb741d033b580eccd37646ac103749b429549b7cf8ee0e57c64b3c17d2f278227c54e4f0a88af76d89a61bd7f053fd6fd74fa200e908e9eab68b385b8c1ecc2cda6e589f13b58bd8bdb3baab2f7c0fdad58a37659aa485d5cb5efbc95d74015ab389030fd4ade463f296c22dc2b09733edf446717f1dd524ffe0e5bec09103be2e4c4
def v59 : Nat := expand 24 [1,1,1,1,1,1,1,2,1,2,2,3,2,3,2,12,3,4,20,6,2,5,3,4] 0x8000047fffe080005c7fffb37fff7c8000ff8000357fff4e7ffe818000ee80045b7ffb807ffe1e8002ce8001547fff5b7ffc5f8006a27ffc8f7ff4fd8011f17ffe558002647fe7807ff7a3803e5b7ff2e67fbc9f8015a1801ce9803db47fa4947fe9028019908046da7ff8327f8523806be88064287ebb75813c327ff7757f703a7f380f807d308103bc80480d7e3d997f48f481d02282eea27b27937fa46483983b7e2fe881647a7f121a7e7c10816c49801b947f27c281f2817edf087ca24c802fd38c6f047690977b61b4864d5381885a842ce17b391375fa8b8c95877fa3757d21a277a84a8634c67dad377beec6873a9379c2ed7b4ea9844f187bcaf28d959e79460d72fd1d8d544c829f4b866f4273e0fc7f5c068f2ab07e9b5f81e8f4834917788bcb90eff57586a996e7f26ee41581c6da8530e276cf088ca935744b6f6134509e15b864de367e1eed795cf5739d1978231381959086a6c26aff978199fb8dac096753baab4cf3789bee5ede26bf06787134618554488f99b28d677d8bd72f92b44e852f008cb03f86629e96ed6e56f68ebca8f86e32eb5806c58b0ab57890aa629ca678f02349f59b9af7925643b565bf626b89516de1987fddbc724c7d83509379eb8c7a6cf787cf2f7a435daeca0b84bdd76bddcbd7686d8a199f85c4e290d2419725dab0a163cf6fb9496a8a8b6804ac73e97af4155b8fbca2b28652f2406986d17b2c755b2eb82871c47718074a4aaa954d8c7e5be818f8d6643fc5a8194b4c85cf9bb186924eb372e44ab4bf798d7e4b84223395d6a0bb90d5b49aebcc02bec27a4a57839095fe8cc8b1256a1077
def v61 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,2,2,3,2,2,3,2,3,3] 0x2000047fff82000587fff55fff178005160011c7ff721ffdae800cfe005fe7fe5f9ff7b6801b3a00c647fe751ff0b180143600e3c7febd5ff9a68001b60094a7fc3fa0011a80512a005cb7f59fe002c08048b203f057eb6a5ff1098050360607c7e9136000f47f08020a2437e53c60360a7d9f320c2777df8f6090de7d054a0b2c97c3f0610b107cea2a0d0ec7a461a14ec27d75b20ef93787a02138f17fdfb20c63f7857ae1561281fe6e05d6978e2be0dcdc84ac7e00ec17d1c49f87bc86c5ede601683adb1ef762872705c35f88cb5dde3e20894315951949265b1d90e98f5f75831a2959be5d171892f6017ad429d07e1cb43e97bf95898f39db4d5c75a0985a1daba4c9a73d5cf7638cd011df2ed911271ec66c77aef1ecfec8fe2a605f5c635341fee4083e2b6300344ff52e3a9a9763b0661bc641839a9d70964f97294658439622d1aea676d869dbbd4fc987072a651fd02b577c5ab66f09d3d59fc2e8680a55070b1b28650eb86499715640dae84c172e971a3bb75c8cd693d3b6e0639cdfd17b0daa4684c7c008958c55a44e4e2a1027205fdeff3cbd2c597cbba90530d7ce5fda25f136ecc872e51f8ff0bec184d9cf88cc08901414db88d933c5a67757146117a3e315029128c2e14e259bdfd190edcda5d78723a1fbaabded345afaa172a2ad23dcada4bbba189856b8ec908db1ad7f63addb6b9fed34a3f39cb057b9b436376a6069abf15ddc18b0338d9290bc3590b2d7c671a570ec954a2c51584c7
def v62 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,2,26,6,2,24,2,3,21,2,6,17,25,26,15,3,2] 0x8000047fffdc8000807fff3c8000008001947ffe8e7fff178000fb8002018000137ff8338006e380044b7ffbc77ff4b8800cc180095f7fec858000d880113d7ff4f1800bfa7fe3828001888050ef7fa3e57fccef80a2d07feab87f3f298070ab8070fa7f63b1800a5b7fbb798006f48143ac7ea43d7f164d827fb9808a277d578d8127978262fa7ee8637f29a2805d7280962280c2237dae1f7d3a1d83a1417ec01f79ad2b8155848318e97c8d957d61b48360b784335280c2717e293086309d878afe7e86137f7b7483ab3c85525c7bfe6a7589848417c882e7a56b513a7b61408991c270e7c577623288b0127da5de8324df8302327cf63495a5a0871cdf6e69548f51699860616b770d757161938380812d496cf25a796b718cde327e4b7776629d7dd8b78c97f589d70e78eedf7d1ae992696f8f1f8f5a49aa8634a89c3aee5ab0ba617137903de47bf72050ba608190457561ed86d5d27e74426adbcd9b1dcfb0372b8101cd6fbec5dcd87191212c72e7879400eeb020fd715e5b4f5d119bb5346082bb6765c1472d887529227749e76ad543585bab7ea252ce2a645523d77cc58db530bbb3154150963180f856a411db5cbd3177a0713f1beaa213d65f0e6763d41f80e750a8f469a0b7755b86bdecc04da82a29b0ac05670842d00535a16fc3513bd66268b95ae0158fd6fd00e56d667c652b020390ffdf3bc8ea52fd279de47d7825dea8f8b0661776eedd5284f676b53e50963345d231b1a81be2496f23cb8a4285777f818a4931be679c52245978945fc22a76f1a00a3cedb52bfc727bdf6ac5bc3ffa7ef3cf4c82d05d5a4ee2dca618
def v63 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,19,22,2,3,13,2,1,25] 0x2000047fff82000647ffe01fffe0800441fff447ffcb2001497ffee6000767ff816002067ffcca002837fe47e009997feb5a0037b7fd2f601f2e7f5eb602afb7f595a022067f70a2036c67df21e08e817e00a2039d67e94f2094d57ce40e0f8307d59ee0a835805b0a063bd7d982e174317c8e45fe91f8141d1f3dba7f0575f76a47cf0e5f1ff284726dd92bf84c00201902827161ef3178e5afddd3968ecea9ef61286474606bac8a50e5caf9a8c8cd1e8c027f82a9e0b737cf41dd05457f7351bd9e2734286184af70e88e009a885c736222ca899252689df80d4d69823c8aac422b2fb807fda3b59263e801e0be65df5c997cca620349b3982561282262d282fa2e0d86898b9e6b081ca2fa2280da9a5ae8e4c9a2967bddcfe07736c3d756856de215433b154c1497417e8379998db937182ce97f4094f1aa0b006af67824b0a98f2dc68dada70c581e1a279d1875888736318923977b6c14f5d5e4a7d7ab1b57ab87cb12401015fc4c20ab3ba33935d989c77c94e5ddab9a82b1faecd8d60ea212f6891191db2b680bb59599ae64714e182f551a4f0f81949cd1665e63b3f7bb6a1b26d37efdd2a3b93cd676bd696501b61af56bb9a80a36de5e8d9ac29cc38953cddab0b8e36e2a1685f9876cd4f3ab316a5fc0aa18c05f1733795946098d24f8e90ff24954d00d7a5945ea75d87ac97a3242c0f48a8a34287b8e99b8ff5f1dba847499573469762ecc54e4a442052a9d98cebdfc90f23eb46dc6dcad4335181cc
def v64 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,1,2,3,2,6,2,3,2,3,4,20,25,3,4,5,26,2] 0x1000011fffee40007c7ffeb0ffff02000d1bfff077ffe1cfffe9e00122c0026b7ff059000dfa001993ffde97fff06fff50e004c5bff5e47ff359005b41ffad64003bf7fc2c900489201b75bfc0cd7fb85b00b98e014d540019b7f0a2f018e2e0108c3fd7487fd3acfee4a204670bfd1eb7e5b9904f962011b43fb7aa7f1b9302c0ce09533be10b47df64efeeb8e0d2d0bf0d5d7b5ebd07b32e142873de696823e24fe070a16ffe3e45ac7bf3930d509e17ffa3cae107ba4710cc50a1b1c439fd9e761a95030c321b090bbb14d6c953f1f6c9a0c6ef3f47e27ac9072699461808e42aed475485f2979ae10f503e3f556aebcd3806d1f3656b52c2c7d809ceaa8fe13471b46c0d7355cafee066268ff35648b972ef515d0d21e8ab43aaa39e25a8f41f82260ccb9438087e95af5dd2dcff97b48218a00aced9ce99cd7e64108159182ccd035921b1f3bb305893899d14daf589c7ad5a4ae932314d078f99b74edbf608482b1b06f3890cbaf5281f87be47d1848f128e52615331a230d4b85a61e206f4f0e057277b0d67fc99ed41c7703ab30a986c946297961df1a6a91856cd78a3254bfbc529c58f9800e381b169a80c3155b9dfc34177d7a09d06c972a23d93e27d025275bb5b123ca90013cc1f3c6ded74e2b01ea564d7206a0b36b31545e3955d63b4d67f57490e3a0ca667a694a1ed81fe19a575cb427cebd26e1a706152b192fe53a8854bc465fdde6a437e6a2d32ac86852898c6384f6c3cf217587c7a15791a911c86660d13527b9a85d8470e3f9b60d5513a5edb23dadad26
def v66 : Nat := expand 21 [1,1,1,1,1,1,1,2,2,23,3,20,2,26,19,3,2,3,2,16,17,15,25] 0x400011fffc9000447ffee3ffe62000d1000907ffca3ffb6a00069002c47ff3e3ff92dffebb004d17fefa3ff92dfff5f008797fb1f400e1e0004500c8d7f4c53fe886006f5011667f005bfb95200f2303e4a7f03abfcdee037790474b7fd8b3eee560493f02acb7e7de3ecc2209b81043327ef493e20821b9610259a7c48d3a8746018f6fdb82754f8392b01fabef10281856fac1c6d24dec734e289337ec6d722297d11829a7ad2ab6ea21a86ded31a8676aa2de7f59db9edd0446eba13a3bc9edb070a554902304744c65b4e7413f1b073e55c48681a654aa93a93584fb0f5de54af114d6c61eb1ab0517eac71222410da2caba8d9d16a1d9a5e729c40cae02f3133dc1a481960094afa5cb6d660b65a46315c25872b1a87088a9542472dacf12a4f395b666b03521aa898a15a56ecbcb7137dfebc2f57be81bc2c55b72a7420d017a9e377c24076265391870d8e5682ee14224400f5c2c6d3bd327c9a00c447b40f780f5af430de7d290860d898fac975f31b4797cc09d9c1f5870cac2ea371c4c95defaf5d857168ed4a6e213ee305524ebbb88a80275123b66cb8ebbdd4689b571ab406999c79ab04f7a5c004e6132a081ad657ddb526a5669eebf19bd126e6a4385bedd20a7d6d17575cfc6350524f58bed96c1263d6a32dfe0951abb0b867ec36665462c7c7468cfe871cbc3c2fdba0782ce9655a33464eeb26963345c773071e8694a1a2456b33
def v68 : Nat := expand 24 [1,1,1,1,1,1,1,1,2,2,1,2,3,2,3,4,3,2,6,22,4,3,2] 0x8000047fffdc80007c7fff587fffc08001a67ffeec7fff6b7fff2980021480039f7ff7ae80022f8003398000e07fff147ff881800be87ff95f7ff9fa800e687ff8328007be7fe4978007b18039f87fdecb7fca4e8025fe801a288016e17f902a7ff4f9806c9a8032eb7f5c588024b58090a18005e57f138f80618d8060da7fd92d7f558d7f84b08206da7fe06e7e0fb0810c0b8226877f6e5c7df6bb7ffdf482bea07ee6c07d261a7e91d78455267efada7b16de7f565d8747107e52307ab757819e888829a27f38cc78f99c81c44d8940067f126c76c1a180ba608dd7537e612c71b9b78471668a47f07f595e6b1c448236248b5a8e7ab44f6fd1048027718be1e38585116893808664a994c8467c8b7b6f1cc78e60d18f6a8c8246246f8a8d8cf2bf9456517b94c26fcc3f8105899c467a710d63661ee586f861913e736aaa596f655f78580b92ff006bf65472cb787924079473107625da7416848b10919671747757e57fc74a93b8d392ea436fc16686681999685d7cda8b7f1da487b408826aa99aa9c664111072aba7a19df8588555748bf271860d8798d55c727d7d5a2d812beb920d4558f76b91c7097eeeba9470e569839764c585b2a94d8f6bff64e60c7e8420b6b14e9b4dd764eb29739038abbcf7747d4a6fcd325dcadb8fd9369f539e41bf13867f229e057b8d6466571eb1780f7dbfd95a525ffd78917a769e78af4353790bdc7d83694be197ec60016927f152c81984e90586a8f09b601c1baafd96bad37c2d1f8808b85d960e74e6ed7a03bdbe03f1359b3a924351a9cfe95b81db9f96635f6702e749b161d2e897f5449c43c5
def v69 : Nat := expand 23 [1,1,1,1,1,1,1,2,1,2,2,3,2,3,2,12,3,4,6,2,3,4,3,8,5,4] 0x1000011ffff040005d7fff50fffea20005f40001180001afff8e200041c003337ffb1100003dfff3a40023f7ffc7300043e002e23ff7b57fff01000829fff5ac0104b7fd4cefff60a0064b40146c7fc158ffd7ee00aba3fff21801ff8ff9e01ff025c04fec7fc1b4fef02e01d71405c687e8d010246ba002c33fde847fed0900c099f8c2d40f6df7e8532fd24a60788cc032d97e4b0f0520320181d3ef92c84ae04f875ba05642c0d44e800af2f2d65a1a3adbd88cb7f308d02c5f5f3cd5406d258372a6f93a0dfce6243915a7d657afd19122abac3cd09a81e39309ebfdee4863f5e5f82c978f62ec9df23dc2077b7931f8eef83209521be14687a85df04710e1f675bffb638bac9f187dae0767446d53a81244f14cd61cabfdc8f2f66cecf906ec85daf4b3d58626b3d550cf035d9b2eb665a78e6945075b69c6e9e47c9c18eb68ce3aeee28aa34713d86722b31b018e231fb2f6e458573691a43912d0e2c563778ad5fea41de284a93c3642d868fcb11610b0e86c2dd5c3ae268771ed81a170b4deebca2aa06b059da1d773bb3aed5b53e4bd0ebe048c620dd207d70d0cdcd7a04c292bc200a1f8ced93cf9edd08d31f9e68c65d5ab33191aa0d593f04886f30c006a757c71d39279043e702f9a9cf1b431c30dbf2230da100de9f04f4168764ed71867ec308b425492a16a6eb9f89df0c30a6c89c43999f4e9d3ccd62dfcc31d2a4197e615742f19640118188376c977b3bb8ca70ccbb7f67b9deb4a7ef1006f959823e77f478959b4ad441433a07b69f85917555e3bb18136d38
def v73 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,3,2,3,2,3,17,19,2,3,4,16,25,3] 0x400011fffc9000447ffea3fff31ffff9000988003a3ff9e5ffe4d002458006bbffffdff5f70029f80091c00e0dffb730010e7fbec401779ffad9011ed7f2b73ffcf1feef5028f07f42cbfac09fb56704e457fcddc03b3df846706e13821fe4007adfbcf6ff4d380bd0be3b49f1b7af82cb7c5c83b5e420b5e70124f89fb13ca4ba33d191cead9486341975617e8f097db84bb8b4be8db2a5cc63ec6698d330525a6d1709bf57f85d4aeff678e155a9309ef78ccc47a321a736bfd68139bc360d46c4ef1f1c5f46cb986b9cafcf028117959acdbc460cc251b68b74dca423cde2d342b2c5667d77b3177273db2e9ea7911da44cceb11ca91cd04b8b733f433694e6ea853678fa7b19ab972ff6685b95ed5dc0227e0f1aee6f4b7e6dce05ff6a2f01351f17eaa9ceb355aa8bf0a0236ad67420ee95f0d4f189a8ac56d126e59d9c4bcd1e82adec5e64d32d04d9eff5038dd08295e022924243b6049e1e856a38f9ca53ca545fd0924da7ed6efa4866bab8ac2884e46a2df5a790e39e637d9145718bc3d8bc0506d67706ed014b0bd7dd2efb51f4ffafbf976d7e1962e35b0d7b331efa5295db021ac43b57ef75cbc68c4059df0f9f3938a34c18179388ca28e4b06045daf360db21834f5aea7952ffc30a476fe71a8b7663541b470e151863475d5839ba29fc9913979219eb642eecf463a690a111eea4be6540d79d636c30fe16a5581c0a5d34567171386
def v75 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,1,6,2,3,25,26,3,2,8] 0x2000047fff72000847ffc62000848002b5fff0c7fff1e0003380059e000247feaea006cf7ff272003a47fd7d600d327fe08a001f77fe53e0149c7f82da028f07f1ebe03ad77fa73dffa807f9892032d87fe799fdacb7ff7fe016ea808265fcac8802a01fca74833669ee9178231d9ff84380927df668581a28e025e180d895f7719819efa0252f827735f9e377c27ee19b6f7ccb21fc8e57e9bf9fb42e812c15e963c849b31f17367e513e0b4d87e3582197217e2f8a017b680f8ae1f2077e0f760ebde71a20e5d4db6a8cda423a171a7ae0e6c17f8f09f60c08589f9d4fc3889a01bfdb393e49dcacda8f639977abba8583d8691ba20acd6b36088940a3d78c6c2bb237a9963f0526b6fd6747ee65467670f928f2df5ecbda75edc883b6e179d181a465e44afa53b3d9b8309e23852fe31a40da1b8e1a6e8301e46fb742545e9f966d4ed24f9a05cbd06bd0644127cf1d86c65df2a3ddee6d4fbe555ac846911be1588091117515ebd8dbcd1cfbba477972aaeaba52996171cb25596f4c2bb5211d19ba9144d6a33005c63da00cf573aa89fdd664e4046258112f08329842644016e2fc3a5fc85e84f4649bce313c326e1701f0b299d27c9c87e293eb26531dd461796861039be1d10d267c918b92d552b0418a50c768fee5e1c0fac24ad142774d35da5e27b48206d5b4bdb886b49dce655b8d55a23763873125c9bb37d51d95c636b75d1d177f451ceb2a1f844274e8008fa10e25230a4f0a65591ae672305edb841
def v76 : Nat := expand 24 [1,1,1,1,1,1,1,1,2,2,1,2,2,2,1,8,6,4,3,5,2,8,3,4,25,5,11,24,23,3,2,17] 0x8000047fffd880009c7fff087fff9e8003af7ffbfc7ffd5680081f7ffe347ff9158001c080090c7ff9da7ff8b7800c817ffcfe7ffd0c7ff2a280143d8018477fbe1a801b208024f27fd1ff8033687fcbb17fc643809d257ff3057f49a9801e218109087f466c7f422a817c377f63507f3b5580f7868010cb7f711b7fdbfe8086507f428380f0408117917b976a821dfd852a7c7a981d7e643a84bcda805f277b38cc81f70282e4d678afea84686882335479231e85dc0281f523793ca285456688d33576dfee778ce58fffbc7fdc5d7012d085940181e6b97bff7d80235a7d707e8362a47fd78980433b878f937da46c85a45e788221823e1b881f0b7010bc845861778b268696c081283c7789a1948f237917d87ea88d88f14f8f96c77316a06b278c9318067f65d66638a17cf99a77dd76789de4891b86726ee386ba4e93c4d28a172888035d92c3f19f7738692bee732f08a629bf6075895f237c8238e175254972e1cf80a2ae8015157d65e59863228843996900c1bd1de17a22e05de4e89a2eef7c1ef0743b5856d52c72ab0d6934f990eb3772768c545ec2c14092a3d1c269d2ed8e18b5e7b65f57ce8a6495acc7ef9a64e79b7a003a751da77c7b7a68547d8c883c6f56c66fa7fa6d8cbc8b437a6f5e459c85315e8d616e34657c084d8a332d83177b2968098e1ba682daa396a84e66d838850599c10bcf9a71d4790c699aae0ef327e72907059a186fbd3d9e831e748141351a9868ec9164615ea575a5993e5d82981cc3bb83610cb8318b38b0c7cf2d2c81875173565bc815b661e10f2dc463ff604907257fbac6ca313c1f6ec150ea66
def v77 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,1,6,2,3,2,9,2,3,16,2,22] 0x2000047fff62000a87ffa520016d80007dffe8b80012e0011d800245fff0c7fe92600cc47fd64e005b37fd122015137fc4a5ffdf38000de01b757f39060329f7f355a031f47feb99fc29d80c83602f787e92ce0022a8192c9f994380ba76001aa7f85d9ffa2982e13de679e8665a1f86de7c3082102b0816e91dff6d88e77df20a77c91d218d757fcd3de1b4e89064e0ab5b70baee478677b33add883f8d3766013c96e193e54f3b781251d5fd7897b5e14ead64a0c2618477890f5b77e693929de59db71c4525a7467872f5cf4339ca725d66047bbc324d97a842961b03b3a5aea19b6ec92df29e4e917be8ba37d59732009c2b19918bc9c0e0f68f73a66bc55a70460fbff82dd05c40b77140e29b8264d251652e10a374f13c21e98386289a6e660a8deacc7c8a2cd0fa11900617134a747de79fd1add25e80c1897a145eaa5ee93fb47e6810da549c0edc4d9a51be7da6525ee96ca6f07fc8cd007078bdbfe3f53c34a562ab1df4b0db633a285bb4aa37aa1819455823329b369dd5de4a9119d742bcbb0e8de85779a98da870a48929c281c108dc81e5864c9de34de4e5fabf5e139476b58e1a3dfa61ff7ef42dce605f5caf5a3c898f5793d3025e5bb283f29eff12c0e9a4ec790339c4bdcf2f26bb3d3c8d3397dd2ab0878447bdabc58fceca1012da5df29f7feb4e44c3d348b574baa74865de96fcb8ec6e0bd550a0a74e6bebc3e0d25eebc61c45fa73759190ad273e728ef12503e7547462a873355d7e7cc51
def v78 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,2,2,26,3,2,3,2] 0x2000047fff92000407ffff1fff38800332000f47ff99dfff078006da002447ff479ffd63800e26003377fec59ffeee80152a0016a7fd9be0097180048a005637fe9e9ff8848044b201d5f7ef7c20040280b679fc6dd7f3d2e0336b7ecae1ff20f8172e1f89017fe54a0abdb7e26ddfe89283e39df62f281310e166f77f9fe203214887f71fc83f80a0061275c7a6db5e17e77e2a1dc1f70724845e01dc6fb479da3e9807745edc0f88a9d24e9288d5c2a7497c9f020a5450e9f16665e51383daa22eae171f6d59d9bd6ba4c14915a4cd939891b9498de97442978b90d9bdf28395a28b21b8ec5c6b7e87b5a90261e8dbdeb82b83147ff7668470991d6957f7f5839d91adaad4d6161e022866f37538c4584c5119440162a236671356d0e29b15ab9a08b5e241d7c151658fc16897223d23b9a04a1acf109ee8c6705e9804d2ad84949ededa18075afc8d1ff52c7a709e2f94b51cd49450a3692d410a6e851a9fd4cb944f267dab666879a71ca0429d79dac1a8fb35d230206bc86662a31929174fabcccc69d5d1967c0501bb12bce6660d898842441fb0e0562c91affe18c0a9d04ae64c12b4eb2677b60a51f5ec7c7a63226991a4d7c9648f9397350550f61b722d1b6379196c08814b2e9df9056685d8b6a607adda6a80bf6e592ec426020e287ab5b15e549920f2b1d7e56238810c9f5a2601a8c8e4f5e31aa3516981179ec6288bcb172c369df673e248619c29bbe12227a3e80e687235c450583d7739f4b572dfa
def v79 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,2,1,2,3,2,1,23,3,2,3,24,10,19,21] 0x2000047fff720007c7ffd71fffa4800771fff347ff72e000d8800da2000c07fdc4a002b480256dffef27fc02e009a2802941ff7be7fbf3a01fee7f9eb6016637f50ee0174680ea09fd34e7e05620c7c17f755df9eee8010320383c7f33a209a6f7d6b99f63ed86b8b1fbd1f7a8f2e184e57e9cb1f431f85d33de19a982241607c6e7b1bf5f9b5e844501f8468808ac5ed7f5875e2e121a680b069db8218f1045f25888083ae160086e73aa14546922aad6c5208b577622cca654e1a4996d78a80de928f8d239a0aaef722eba5e1f28881bdcbe48864a5e277f076098a55e305eb98e000ad970f3571f0b95178db9afd6eae92bc79d638ed20717a997a79d5b0685e0de30af06ecef60d13f7411f2016b55635fab5fb742b02a2f9dc95b2f582597a9cd7645f40792e6eba9977ee7824c01a9cdb4d6bc86806479e07c77c2e8d4a7636a23ed8f0f9870c15e8ced7ee301941e9bcd98202ea1b23a6145c91b0a61a75a6a5b8c31dc3bf79f1c9e4bcf6d972955817868d524124d97ff359b15f8563bf3a50baa863d384a0afa5d57d59bbb7b155df5c46652d4fe0096a119784393675322371b91cad1a5236a72c09d33d7bfd95e88a3c725552c5e2267a3ffc87de23f2d9c1d338c4a1e9874e3d2765c996759902b0652c2a8613541901cc3cea3e81b2244cde345adc5b619f8956214b46fb7186bf336e03672761c74c869039216bf080136648590578ef272d237246935baea66ad1271dd49430e2566f6cfab98fade3
def v80 : Nat := expand 21 [1,1,1,1,1,1,2,2,1,2,21,3,2,3,17,2,3,3,4,15] 0x400011fffc9000447ffec3ffec20008100070800123ffaf9ffefb0028c7ffd4bffcfdffb39002fe7ffccc004c5fff7cfff4a7fe43c00ee1ff83d00d1d7fb12bfd83200e5900a617f63a3fa8e1ff73cffdfb8057c400c16016870456b82f3bc0325e09bd1016127ee323ef6e1f0d9af21cd78dd7bc1d15ec9c4fd54580fccc2a5ce2a2ff1d671943ff464cfe31907140b980212bc13cdd9f28cedc264731359a9980886dc702730fa3d56ba10b8931abf975ff5200fe86f414d4539b3b247efaa1300af1ee16cba3b52af57ee38b1e3b70379344991c70850235388ea8bd69da58f7f1302e87fb1c5a7b1ffd1ce2d5a87efe3af1a9fddeaf1eba8d9fa42bf8632bd51d4e79678bc76a721fc252543b666f24e2c51a7c72f6d0f6e5e2bf227975f16efa7d6d2c0b748958dd02e7c586bdadbd9c9a1a26efa5d793851d12c6678c81263efb4f9d48d972b8ceaeef6593672b582d5e0f14d1cd755872a8b24def3a681798817163767ea14e07296ada39a34cf0bea93674182d925a156099d84d611ab252c2d845bd2d15e9c92d8143c50340b99720c72b5f66530b54d5871be8f7fc54c215ad4816370d4d7be46907f3c521fdbcea6ab033827478ba289582446f9d9336971db659a0ad269e2d76152a808ceebb62f9de3a39eae4177714c55dcd6ed0a7650d96f4220786e96749e1c5ddd8ed510fcb102786829b390b44aabe2e4580b7b8f6509928f5a928
def v81 : Nat := expand 23 [1,1,1,1,1,1,1,2,2,1,2,1,2,3,2,20,25,8,3,23,4,25,17] 0x1000011fffee4000807ffe78fffff2000dc3ffe187fff090008a1fff5740016c7ff9cf0009c5fffc5c001a07ff569001d15ffed0bff7b8800c25004565fee134024d17fd131000e5a00cafbffef07f4fed022819fd3764006aa7fd29b016381fb9e5408ee87ece75018a01fdbd24049757df63304154dfc2c43fd60f804f6903cf4dfefa6c06ea481eb0b015e1e092153f3ccd823c34fb0b4e08210bcc31b813598f2c069ffaeebb285580ad64f22cba0115e3d0ea1846727039a5215d0dc345dc8c1e1d1402de330104552ea8ac7b91128ee0f9303e6db67fd478eefbd5c052638c3446dd748d89c11a8a74b714df701a94e742a5dc92e3e54ab887f471287ba1b0314e4dc38eb5bb3e072a2db474e27f590f3e11d86e619dc4c584dd86e942faea65f1cb942acda78d6390624b5a764ec8c0ed62c787073569aa240b69f6d71c224c39ca568dd73b1d914fd0bcdf8cb151588c2228162c21d05468616e1fc2df2ba886370dc90ec64ae5187e2b10b4b433aeacc0095b8c66a1a27965dd927229bd242a4a1874ccddf5eccbce9eebc2884e6e95f614eba74b39ff22c77fc51a839850c68b786d6c8bb4415a2dc5974268803826a9e9a57eea335a4a6b618828b17cfae2c4f23ecf166bd8a3976199ff4fb7cfab9be484871aa3ab4312f43ddd75f6ce549f3acd6e34baa8ab4859e2296092a234d0453da61432711ded0999ce5378cf542cace1ff1e13caac954411fc215b374291b7b144dc3f922a28b6f4e733d8dbf35ff658ea5f743b8eea98f62a5554808779ba8e494853db9bf
def v83 : Nat := expand 21 [1,1,1,1,1,1,1,1,2,2,2,1,2,3,2,6,2,3,2,3,4,10,3,4,25,21,5,2,21] 0x400011fffb9000737ffd4bffab6005ed000297fd3cc0070200da90002e7f98ac002f202430ffaa97f86dc01692017c2ffa937f94e403746012bafea8a7ffebc06905fd436ff332812bd3fd869fc96d0092d8080cc01655fd567001c380432400c09fd9df01a9b802313eeede0654703fba7dbbf3f661608801035027cd5140ab3dfb9450360d7ec2d3e430e03a8f06c907dc04bf7a9a1b818f90ec7f266c1e36e02819004617d2053d2bfe24458fc04c6eef7c2934247b28eb65272e66c6542221aaf0559271640c53c7e1f66eea39b7777741355237a8acaf608eba9c29839d27d102b0388ae5c84189bf2d2ec4f99bff6bcd979ead6ad770180cacc4d9cdc7518fcae56d01c4ac1e62cc08d18ea8fbff4963ce64aa6ec7ff6ac4dc91ede378aee887271c583819e215ffd090c56d7e6bec5da5fba51953f757064815e64d526e2ef079e6ec37b51a817cbb859757114f0829533b4b83ee8c2fcdebb358f5b6ecd8e9d53dd7f905dc72c8253bc44c54de8e87ced333bf26a2d545c819cd5f0e8a9fb040ec05bc6c0ba8c9746b089c6b7e6cb363d8271f66aa730d402797606f9d18f7a7af8219aa3491514f7b456d1f03909a559f9f986acd8a5ccb40d30dae2d55d921a9a991f4bd2fd7d8c20a14607e17d6b428949f315b06306c22a34a805bf6703679d20576cd4762c279a4ee054b13a52da0e8934dd5241f1355665e19f3c9254992e74bcd5ce8c
def v86 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,9,2,3,22] 0x1000011fffea4000cc7ffc39000776000ca3ff9a38009ef001195ffac34005cf7ffc4b001ec1ffc003ff7a5801f65002ba9fed5cc006d58072acff1975fef174071a57f4cd0ffd6ce03d533f3c5e811cfd014a09f7588c0b31180fea2fbb56204aaabfff9a7fbbc5017831f9628c0906b8125c8fab5c604c5ec0af3a7d2a550473f5fcd06bf042c83b480fb261df64f5c2ca587caf76fdf3a20e47fbf71fd809d830065e6033ae419d3c7c9895020c4215424bd224280727f086d21e8e7c3faa32823898f214aa035873ec12f7aa493066239d64c24130e1862424d8df5a35ee9c51e6967ad9732bd5e1587039d6a89d1868f3cd1e195b1cccf4771c71f187eb64dcf2b6fc4a8c96f6f7c851d825e436b9d653fb6e6d0c21a6522ce8ca6f429cf9a92591043b9a97572e25ae663420d092be04b974b5fd3d5282365d93a53d8bdfa190e8c1e378a6654cab6949bd71b28ec7d112d0e4bc381b51cf8d166d77d608ea5e885eef6cbdb5bfa22c81d85a048897314f10bebf96fe44a3f4791d0a2a2dfa1494c66787d15a4418aac1c579f18c3ba3304c3e668ce54f0219b60577702df015a1432380befd93bd15b953bea643140baa6fe846b336e4c8282dde711b4551d300e6004388c737660be9b36959a6c22c771b53e8aaf869a4e01a2399d6e6f447a970f79cbb78bc94b055b220e134c25b93a215f3e9c7bc2e5d37a12149bd6bcda51cdae2e99a91d07e12cb654d075f45cd63576b561985de2de94587d6c9d97f7284686275982df1b02ccbbc3489b9fe18b7ad729933e1750a4
def v87 : Nat := expand 23 [1,1,1,1,1,1,1,2,2,1,2,2,3,1,21,6,6,2,19,25,17] 0x1000011fffee4000807ffe80ffff720010a3ffdcc7ffe07000b62000143ffef87ff4eb0020120018abff5617ffa8d004459ffdb5bfefe3800937007ff1fea0d4019ca7fe71900167e0112e3fcf3f7f9b5702b3bdfc9cbbf92ee8119bf00fe75f7e6dc085cf806fd6fc4c3207781bfa3397e59c108c969f831e3f5f6c8568ccfd0ffdfbd51c0e85880cfa0fc2b75f89423f59eb7f79f8f9a0c9f29ea3f37e781c144f2969e13d8dbf03dc8041d3142ee5ee273c2d9c190d07ef5b21e197e24783b27c650b012bc20234fbcdbf076fa3aea3e29bb68abacba2779df6d9cdde0094040246e811a7111bce625368c68ac8902baf1240120f3fa49240a81ed40f6587e16613c50007709357064a5e1510a3f40f276153b06edf9f30dcbbc18f7b6856ecd221c42ee3fb3ff778c20d76cf5eeaefc582f574d136dd45a66b77243a38b695ab928517e4d545b8f8267e4fe54ba3e9b4e2b436d2ba9a2aecd44d2752cf521b8c600bdb3076767d2c42eb05485d6e6d2dd3e476072ba7df563e493fb1594303bb6fb587ca328e5597a076e92fa621ae1804bbe08e49b1d530f6f67d1d73ddc428c63cbb52b87f8d055a60e9ca011b0a44790531507247d4a52638eb6898cabcc71df209a1447f472945398f45192b4140c8662270e4316a815dadcafcd121e3aabd36b7a899f0f21054f7dadafa759b99a9636cbfe26850bf2b7d3b1e1554e78fa8019877a60bbd9644ba142be9e3b3aead691b757cb18772bcbc8cea72fe8ef772d41ffdf6f80f7fa455cae570911142c3e98e95cd15ac9eb5572
def v88 : Nat := expand 21 [1,1,1,1,1,1,2,2,2,1,21,3,2,17,3,2,19,3,2] 0x400011fffc9000407fffc3ffd5200119000f87ff963ff9160016d003d17ff253fed52003570061c7feafbfebd2008db001e97fcb8401471ffabb007cc7fe27bf9c32034f9018457e25fbfcaa206cf2fe8eb7f2c1c0391dfeb7904d3b82861be400a0c7f70bf097a2f6bf08b20f028f26fb79320bf37b5edafcffb197f5c03d48da2ac3f21ae5803abc0a4ae43d6311c4c7b04b3b8eb6060e0f41ec6f29c3bdd81ec536f858c7f43b3c4209f879d269717655fb75b1240fd90d5c768c79467b7a3fda70218a9b14bc882ae1aecd4611d86b36b5d2aa1ea1ef90d550c44acc9cdbf138dbb2268e11328f6611f992e0128d7e3c3ecf6405a32da819cf9235995a0fbeb39d678127e32ed725d7914332f80d67c5b38e2e4e10b0d891918b013ed278130afb9614fd1dba7d6dc6b0afbd71576b83e89f945b72dfba185cb806d25841377e2582532473145c7a1b166e1c6794bd9d096c3518cf10974afa27909e71d0ec7824649a22d8651a43071fe0951d3b49af586bdb75955d2966ca5f42893b565fbdc5ed9ac49fd4e88507eed80f1720822d67fcd2144e9e683d8e5e1bafdf040cff991e3c8d3c70f4123893686b31fd7cd15a22dbc676569451984e1b51f328e7cdccddbab199c6eb39a727408ebacbd8cbb2686fb4910eb3238493fa9772724c7ea1d1837723c3722fc79a825ea4fb56e9b400c40b45bd29cd0842896e877b81ef0ac5132970bad7ae5
def v89 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,2,2,3,2,4,3] 0x400011fffc9000447fff03ffde2001910002d7ff94c0006dfffcd001607ff8a3ffcda00119001577fed44005820044affe717fd4c402d95fec3b008fa7ff423fbfae025a901b447e4ff408dee03960fe02e7fd69405a71f7cf902a5a7e5d7be71e2068e9015407a7fb413eca0a0e2fc02181084c14fda080bd08c5580a65bfa0822d93903b328033142d2ce23168f686c81985bacf2df24b6e33946780634c031e5742c6a2c71386bf03a60a90f1cf2390d514b9e2eaf767414f09189654dc1e4bf7716de782b663df31de4044f790755ee1bc6015bcb96c2d6f63dceb9e95d7877ef1e576211334f61df2ef4e2e026e83d3fc8c6054db077088bbd7c4534e8a20f3b14badc365109e6dc9e76bd60b530f4b10ceaa3cd2f3f2838b0b9129d76e44e7aab495bf9fd8792d6d89e6f247ed8a0928930a1ad485f6e20ca46ef2387db1a27588932c5810e8927b473c3c2938baf5dae47b18296b944a85427169681569ed8a3f10d3f011bbb81a815b64be7b1efc9f370ea31895053f204d44c1c7693a1a5c1ad94444d95b80ce87a6e780b9b9b9fb70cf6bb1aef5a3d558e1802175e6788a74e1da51e94f798210a1570ec2931c2a7d7458dc94213909c64531ccf6019ac88a3d46d892cc613f5814f4a030e8d8596b1ede8467123e4558fb28e811e83f114b486d2bc7b6252087d8ae3893174e77ac7f7a2ad85e086ab768ce0dfbdae572ffef6897a068b2a
def v90 : Nat := expand 24 [1,1,1,1,1,1,1,2,1,2,2,3,25,2,3,6,4,3,2] 0x8000047fffe08000607fff987fffb88000f07fffc87fff737fff638000c68002b87ffb5c8001e87fff438002e97ffdb37ffe268004377fffad7ff52f8010257ff896800e5b7fe1568015518013497fffb17fca608021667fe9f680604a7f59f18065ae7fdc12806e6b7f7a6b800a767ff8bf80229d7ece9d809d7e7f6c3280a8c87efdda80b553824eca7fe3c780a6508029da830468806fac7e86577f087882adbe7d081d7fbccd7a109482c029791b897c7e827aab707f32a57be6e37b6b3b80fc848a296781029f8851a489d98393191c8e7ef382766e9028b3881923858a6476b25d77c31677b9696b2b645f8ba96c55095faa4969f6855883177b2d8b77cf3a7ce8c989066b978dfcab8636a9acc09b3db4c07ba5aaf4d7a8de9899bfb08d8b46976d40699ad06e872c5f1e0c53d45e4f62ea3bddaa519e114e4a2d44b5646443065cecc18cf656735e35918f5ea9cd90a0ba28b62ee5b02acaa409a9c2ac8da04ed1a727f295dc3a94dc348ccd607fe9287759136bc4836b8fe46fca8d515675685a6e6439525f7b066724235e942f855e745bbabd6b31d97cd0e5740d987d63b267aeee78649e9cd85288afc17a65988d6a2dc8088b819320a6d0f1a3dcffa5c63dae982389087da0a3bba084b98dd15a7452ea7a442d9e3b5a4909565835875f8b9c6abd1a4ad295325c8f7207fd5302a46d3b0764d1cb5a873d9b265b8842526a9b38a0df6baba1a081aa21a301bfb8e9ed97c6c79c58fbaf00108b4e23947e64b44a584d38859de4398af6a76d81cf8746dd5d341b99b33f57f6c28219f67e33b91a4209b55ed73cd59154039662c6dd
def v91 : Nat := expand 21 [1,1,1,1,1,1,1,2,2,21,2,1,17,23,2,3,17,23,15,24,3,16,2,4] 0x400011fffc1000607ffce3ffe62002a0fff647ff81c00389fffa90019f7feb24000ae003c6fffb27ff05c008e600420ffc9b7fe13c0323dfeb590052b7fd383fc95e043eaff2be7e43bc0e929fe9dafee477f893c072ba017ad023a5800813ff8c20b107011b27c9e841100603d76f289b7e891bfeec9fbb74f75c67e01e4027421891d039527b25545a47211437028b9895c9bc99fa0fdbf0b8bf74cca422131eedc6d62c5943eabc0d99b70051b7a978b3f39772a523fed84057372cc9811da448514dcc9acc92ea07a5c5b95399e71fbbcdae6a09432f2b64a99a2b20a49a2aab152a7570abbdcee61c740aefb87bdaacbd365d4f734c6a57c5d8b6eaa6b1bbf19f3551bfecd01a583da4c9e308922f2cc1d9e31e8d30ff8beff4b142e580e52a791825ab5b7e1a85c68f46e37c588cab83deaaf4f82e394a6032fc6df50171dd6c6c26ab73845b5a9ea27338aeba3d22bd108f71fc4c7b2a0b3ea721732ad501a8dac8418111e126738eb2b0a2f302d02353334655a5f23e392f4257092a7ddcd60fac6c1c5d1a09f13c0a4d6e2b125f63ad8ec33f32434d6e6e8b45f898d8e7f1a5132fd8d459f773480cd4b44bc8b0975cced4bd08f3dd70323a0877975976ed1b4878e3c77e2a2d0404eac45fc8cc90ee9f7062ec237a4c7afd82dc9eaa200e76191a79b1b4cbd5de0d537e96a6453ea8375644e861b0901efda61268b69bbb9b87d5b3a94e85a
def v94 : Nat := expand 23 [1,1,1,1,1,1,1,2,1,2,3,2,2,3,2,6,3,10,6,22,2,3,20] 0x1000011ffff040005c7fff68fffdee00071c000977ffe6afff49a001434005c77ff3e2ffe6e200214c00e537feea4ffb6f600718c00f9a7fe5f4ffc3260047f401ed37faff0ffb97601e87400f787f45aeffddf20362f404a627e393effed6203e4940c9f07dd8e8fd2d8e07d37c107da7d5676feabb6019bb415ac87d7fdcfdec62096be4043657d527cfca98a17c10c063d477fc84ff98f623491404ef57aff68edcf2a3c1e3c06cbc7b76e6ed4efa270e241e95879df24f554d22be85bbcfd580662ef412d23af80bc875370c0eb0c28c23ae12bf72d56e5fc6f774aa5cff6c2aeb26b42830f0111fba264cce79685907218f09e8a6b429c21785281240f19d0f2dc31e535a977b572f69ce4ed39d9406888cd1bc6f62aa7db59ee76e7f8d1da27de2feb41d77e720a771af6aa2d97eacefd8af5240f73dd6768a8273f0ab07dad1390266ee3b200fa8b59400ec3d56bcb439d848996a92f21aad5e27002df06480d28f02e0861effaa59730913d70ffa4b9bee9c375b807dc7ed32f359b114cc4c2c378cf0771e2a0fb504567870621249895508ded5dd9f0c66896ef5efd9d23a294755247f2448f99341b8d104457088e5528f68ccd4bc99539a9a97839ed55ce5996cedd326ba0379d3166b194384b9cde5eff12c69598ea5f5aa9b20eb74f74e410a5b68f225d0bcb8695a210a421e53daf3b0c653bfd3012f4169a44eb30f8aedd086b87e09449b702618da88d84c6b5a8baa5029c998565d0d5b87027aad5990036d349f4a045d3141e262bb59846ceeec2a36946e7e38a
def v95 : Nat := expand 22 [1,1,1,1,1,1,1,1,2,2,25,2,3,2,24,16] 0x2000047fff82000647ffe01fffe0800441fff447ffcba0013e7fff42000857ff5ea003087ffad20016e7fee1e007cd7fe8d6006597fcf2601bc27f84ee0242e7f79f601e757fd1ca016af7ed926066427eb61a01da67f603a0159d7f4c3e0172c7e5999fe01581403df1469802b1e021a77fc12df4c5e872735f230288f78605ee486b7260cd168dea51ed8418526660eff67b5bb9c6bd07e96a9b2bd668825de235b65bd41bdbbf791495f362f73f5b6822ea87f1924981baa9ab6aeeee849ae2dfeb89626c20d6b28f87fe08f655fc141d2935655e292465a67b7159b31149ae599c9d98d8ba566e957e5eba5eea78c21c5e6c5bae3736253ac83bd56a90e88b71e9b804cb4fa921c5bf5b52f6ef80082c67d669b19e8c4e589fa41e70254f997e3b45186ef8629c5d0102435c96156de953b54def24a51e9e919a27bb93224dfed37d7e389329b8712c4658981a35fc7349b1a01b76094bcec2545784370a0aac2b7bd1bd744951ab6f5d24147f0af0f66ac80e07e72b515687ceedeaa9bcd11cf7d1cd0407092dc5b259f8116abf3ae5db6449cbee72a95c70166e1cb5b998161181f79b97ed7c431342ba9bf6da801720c4f0e53515ab47154a15823edd4820542c94fc7fd7ef1b0596e35bef4b5ba3c1edaf507742ca24bb32743d6c0530cae3210626967442e02bf45a1622cba9278a3fd1aaf536c9ccf062df8bf2ed7ef3ed20436e7927561a3acfa9dab8a9263c447a78d2d283c88fcb6d9944c60584b68c9
def v97 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,2,2,1,2,25,3,2,23,6,2,25,24,20,3,26,2,5,4] 0x2000047fff72000747ffea1ffe88800e4dfffc07fe022006ad8021c9ff4097fdf7a00ed4803039fe87c7fcfae025378004cdfcdbd80573203b667f0015fdf6d816575fd5ec7ff8fa01d5e7da42e0c41281631de70898351a61217b798556022cb8540cdec3d57f1706161e17bcbf9fb69485624def40d80437a1780b7c2e55ed2378503020f032748da6062988a6529c4f4482ecb236bbc725401f8bd48bfd69fb19e799fc2145e384c4a5f065e878c21f79467b35fe39af071ea39da25a9431c1be2406925565696d81dcf56abd894ea226495250c17a628dfa9bc0d4b5118fb8dec1a245e883df2a05acb639a22e76070be8250f72c53d5522b94c919d22ce56e0a67dd019d1c7522f2f99b5d3053cd636e020048bb31c35a4cdc5b90a2d344e6970789cf2ea9edae1849e1fc50a8166ea4f3211811f8ff0db5b7a26c68b203623f820e98e1fd5872934217583ed94e991057f31a5760a6674fccc9c7a1dc8dcb681478d22c029d99051a345e34cc34732e87aeb68cd3402b09ff6027a25b0d65d47dd593b224aed26247017e3b9b00fedb64499f367a2e8f7af9651b7df19c046f22b773ba25260734cae32d4bee54c0ecedeb5d6ae491620067cb859be2fe64ced9d952074783e896b935d53531b0cdccebd75ba755d365b360ded712d2b87a6a10efc00fc4777529a7efa6afd4766a1d32e9a81adb6506d600b103a356ffb12a534aca4c05f4bd319f7ce1c6fc6dea7c9b7baf87b06b983e1af62e83caa66bc343
def v98 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,2,1,26,21,22,2,3,4,17,3,15] 0x400011fffc1000647ffbe3ffff200198fff607ffe84000edfff73001c07fe8e4007d5ffea7001687fe2ac014c9ffd0effcb480142402521fd655021787f37bbff08604a32ff0887e0bdc182a1f5b5efeefb80c43bf6621f41650b39d7a038c0fdce0f3f3005ea7d8bc45de8decb2f0da6a8085fc1851e02e50fed2d78123c0bd35cfd3ef46407752136f5ea15db4f051d70bc6c4f3ce39f44e11049e922c27be243ef91ec169b3e03c3e92b442ae42bb8f5633a6e9248244b654e775002fd2921ea7a8009e77287b55be1b7698e180f784fcb8467a4ec0f10b406b7caceddfe3c37d18db17ac48da3ed624b83476be8bc8362b04a13f5374746774b6550929fd3632278c3001bcda14534372a20aa256b3c2b2d89bfcee4a853f4ba3c833172b51457484ada3500c1249b833931771fc15ebffea4ef0fe865b74d2507ed2d5caaf7c56c2670be7c4af9a5edfb0ea487399f40767c3a63a2666a54a9797a5c18c5dcc396cb11dfc621e5d4ff57275a5028f5565a7d3084ae5ed2f42d04dd68c9129715b2f4477ebdf1e66f6546846c13f1a91dce29a4e3d639c52d8c374a9493ccc06b4fbbb16d2faded2a0808de1eb076ceb1c5f04d9285deeb18619ec7ccf8821ab3c78f1636992ad2db395ac811c340ebaaf0e2e056c67b980b7ad09a330410774341e570f8be7d2ef3d7120c5d662dc877757435b393d2b3258fc2cd8347220f09adfbbc00ebb88388
def v99 : Nat := expand 21 [1,1,1,1,1,1,1,2,2,1,2,23,15,3,2,21,3,19,2] 0x400011fffc1000607ffce3ffe7200260fffc47ff50c001ce00245001347fe2140018a00627001a47fc1c4012de00a88ff8a97ff0dc03e35fdde900c638016fbf98660416500dc27dbd7c0c1d2035b2fb3e9808ad406065f3e5b034027fb26bde0da0e7f101b377c494c2fe1611216ff79387ed841b72a11fdf082707d11b3e78c5f326ee5fad72d24390181b7eeceb6ae72f9a3c03b21cb4f0aafe8bcf750a9ce5865138996a5b6b49aaee53dff247a178415bb8af1de2c6b8a0c60aeeb3ae4d6673cba5786f784b466adce864ef2f47c620c19752232a4f9ad58a405c481922a4df229f08ef70cb817ab8f533a38ca33e263aeae782533ef6db13a44d12559d0c118c555aa7aa1a3b50e29c5d06b2950515c528a2ae6743135bc5025d726306eb07082a38a3670b9300b176f7baeb6176c36b69e3f190fcfa7f56cd6dae48368dfefe7d35dbfc53118f1ce5f5c780b625cd1d6f346fca963bed4b5ded56d9be732c970e9eacff910452afa9ce8e589ae5d96bb46b78b07a4fe567e61369869641e5d5a325f2a0e4d1ceffc6695233a0f7291806e6c7172c6760f915874e1cba24e30b5e378215908c58e0b68d49bdb609b97e2189a8be9e3a55a2df6c685521c8a6c85af1db248c96f064e0f2a2cd06d0d94c8679678c42425ac2543d7f1e28f9205e11b0f7903ae956844b9fe62bb3ce912cd5f9565e5e525dfcbdc1d9a2e06dd624ee26791f7cf54c5
def v101 : Nat := expand 22 [1,1,1,1,1,1,1,2,2,2,3,2,3,2,22,23,3,2,19,3,2,21,26,4,3,1] 0x2000047fff82000587fff41fff3c8003c20010a7ffc5dffcb480049e0079d7ff6cdff5ef7ffaee00d9c801579ff1f67fea360029380266e009207fc696003a77fe205feb9a809fae014277f3ba1fdf7a80a1fa030407fb2cdfcc617f4392072bb814555f5b837f78920ac577f7271fe0ab7fb0a1fc8c6816b4e007297d9cd2041ed812749e94a2822ca2110ed7bcdf1f86f581b5da00dec890c9a08e907f04520e9b1812869fa2b17f5285eb7f576e085d65f2777a821494d809e85e009b858b461f61b81fb3248426891fb212ddb8c40bdf053f79eeea37baf70df35b6b0c7af401b41b76cc86a14d6f787daa182a08d3ae1e206290f8669c6398686ce4f4e4813311b59d3772111dd6de6d7fa1a42f45c0d496b66e8e49da35f70a63502303329e53d6512ffb78c89fef25a9d2a1a5e8c4839258e54c65f5e97a43f713fad9529b6039a66c6f0807c8ebb800b225ca6f73a76cfa25594d6d109a158ce8841b969e4a535001a0dbe61c29ea61f2a4ee4609b906ef0662da3d9de446e12a0855b81fa9454c4d55bf4f4782f5eabe7054b04636a113ad16e20265a7946a52ad45fec764c1286a2df9273d3be05653ee62adb935673fda66854dc955f0cf0d14c80e960f21630a80cf6ccee4dac4961f00999c5119a323a166b95d5f7c83491ad4c9d78477e61b625fccfe7913e7cfeff5f6678225d4f5cef604cca37d62636ed9de76b5488f9c3cadb6dedde160e584a8b978ca89c56e450a68d4a16a33eb106487ba2d3
def v102 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,2,2,1,2,2,3,2,3,25,2,3,25] 0x1000011fffee4000787fff00fffc9a001483fff617ff83500079a0028d3fff3c7febd10006320073a3ffe177fdc290008ee00ac53ff6a07fe265003989fffae3ffcdd7ff288fffbe2014883fe8897f89c10110ea0115b3fc83b7f7af7010af20267e3fbca87f17d902196e01526bfc5a87f4599008bc602e85c023007e1c6500615e05d6a3fe2b37dcb6502a3520291b3fdea68067b9022e1a0072c4109fa7fb06101930a01c263fb4437f78190071ddfa04bbf46797f6114fb8e11fcf77bf600b7cbb84f8acb6098783df6db7f9beefe2fe60025dc04660882ea2f884ca163d6432a8988c63d040f1e2b2f142b2f286cc5305ebc2218dfbd83827f23acf258bdea923ba5bb9734912e16845e0b9cb7252e7312ccebf295e0b633c97be7a04f6f4153a108624739017d2a4918e93e3faa5ca7c3c8e7ee941d476158884fa8d08e32df37b66e34b1544b28677e3df369fb1afde8c0635a6aa834d27b29a68bab9d8384d4a28e246ad61ae9b34ce3609d26e083e17b679389bd36f4427038b3dbac9e4661a49534731ca39e88bc34cf691b7c13b6965d2914afd01fb1c9b87d132d86d476e4b9cdb8a077af2b012a4047a67940896b80a0cb6968ee2aba717673986350b35ed7d516447d5de56ca3b4dd760a0a5a7258e11949f20dec0663b422ed94a7f786e61eb11d9d0e349bf3e67385fc38d059d28f7d8a545595b2f1b98384ff4a0b01b78ba30a974f2cc9c9e638b4f1525bf86294627173675f32aa8e35088d41d95b831000cb46203d9bcaf37d5248954499aacbcf6db97bc7b1
def v103 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,2,1,2,2,1,2,2,3,2,15,3,10,2,5,21,6,4,14] 0x1000011fffec4000977ffe7afffb060029bbffc2d7ff015003b9a00077bfedf08005fb0043be002b2bfdf2580036b00bcadff0ccbfe37680489b0048c1feb6a3fea8d809798ffaa41fe6ccc0199d7fe299017505fdb443fabdc80e5d2ff7b7a033c83f5b937f7995050ffdf7eb4406d207ff688fd2b0e08f44bf0b71811ad6ff7035f94ebc159cc7d116d087099f9369bdb1d88765acf81402075933fa7757becb50dc70deeaaf416eb37d4676f7110e2adf93c564381d354fd6361f6f3444e8717469cb112801fad593c11968e0a52eba446249123d6a9777f6371f1fa9d9592c28040747b76f7769a56b6db4002985eb5902f921d7dc947c3da750cd315b705e6224bdba5296aa54ef0d1e27d4f39dd85868d333715f587b86497b8e7ffe76deb3a2506d03abaaa834866de018ddbd1ccd2b956b4b40e904f9d319c4401fa8b012ac3388e0457cc501fe6934331a8211fce963b7cd87ee0c4ed8e327bf08434892657fcb2383fa57f6b4e24f0766ce2fa1a76b6053bf34049360d313b7420de5d491f0769bd2540d066153dc21a6729f9250dc1c81912e7c5fd9e342cbadc0d427b44c237f67520692e1ac323ec961ea4998605572a98e0be16cd72a42866f3ec5a07302ada29e3d2a8e1b193943a1600d406bc9c248a9b0d7f570eb7eb0e73cf6a80ab894ae1a24e3b750899d4ad9a721deb9fce71bb99bf8252be3cff9d1cf54ca4604a085e0886132441542a37b29018321a2e3192158ff3901a879e60646974447acb100bb57d8235854de4ec35fce42449c4012887e2769b51
def v104 : Nat := expand 24 [1,1,1,1,1,1,1,1,2,1,2,2,2,3,6,3,2,6,10,3,2,20,20,3,8,10,3,4,2,15,9,25] 0x8000047fffdd80006f7fff957fff4f80019380002f7fff217ffbdf800367800aa57ff4c87ff7188001268019d68003647fd45f800204801a22801ac67ffa727fadbd802b7a8011ca801d40801d8d7f6dc78021378029b8805ce780422f7e97598089f8802a2c80ecf080371f7d3a17815c6680558c81a9387fccb47b82768291d980b4a9829f5f7e6a027a7fad83fa137ff5728446447e13cf783c3884fc6c7fdc9786ea117ca89c7671f5854d8582b1fb86bfa27a530675b47c896fb07e0adc87d389778f2577b1828635e780d120863e79767b167d661c85985486a670861b51789d7c7e450e8b90ef7b7016898cdd71d1c981aaba7787d58301e67c72597b0b0a7f25f57d9a4b7a2b368808ad85053d88e3ef7a556172d97e8f6d2483b7588dce3767a7e681278c80e72b8666de8a17417f225375f0ee866c327fc6f89758627a12fa72994f85d0ec776b1f8a78fe746735713bbf7f706774ce22894c51774cf966eaca818b2b86fe109e4f455f00ea6ed7db883540991efe9c24e36e497577328378d596afa60395b27192c6357496f173adbca739559374857cb63696f59f57e452839eb6503062a15bfb71e1cf5edd4f51c34c5011958cb0617b5ce05f662869b28c590b687a9eea9da0226864ff7fe7397d9f67c311b3714cbf9bf4d4799ab1f1d791ae21149a880674f2fc9ace14d75b88aaf51eab041b51192c38b106cd3c087cc1a08fd1972a5766292f277f8e203de8cc7c99f54e69704cf1053245532d8d1cafa5ea65f9927a419e7352db586dc39279f298ab22d0366cc4a0426b63bd9e2954ab712af4ea849d5d79c76c9382f242
def v109 : Nat := expand 22 [1,1,1,1,1,1,2,1,2,2,2,2,3,1,21,25,3] 0x2000047fff82000607ffe71fff9c8004c1fffc47ffa7a0007b8004b2000ed7ff2a200044800da2000207fea7a002e2801881ff7b87fedce0148e7fae5e00a87800495fe98c80acc6002927ec726045ec809f75fa03a8036ee0271e7ebaa6021217fc9b5f6734825dfe002267ceb061102a80a699fc2dd8379760c5fe81e16a057a67eb9460bf6f7f1c21e1e4779c039ed3f377bfb5df4b6798e09e1b86881a1df7e9c86f4964c9588b87e221f629eb95a1e26889bdb20b2a581a4dde7df773516590086695b1dc4697615cc5a006073c5c1e142a79e13643240891b6a843f98c5c46a200aa16c5e6e819805cca5ba477fe849eb3175e2da9b2e3d5ef37dbfba55b76adb6c557f41d5f396d8ae6368bfce923dc230023ad6c0a1d28e9141c1a2874743d419aade76ee0cdc461778af580ddb8486c5a331eadb291f7476bf024a79053ad967689a3993f3d1f4acd932d1d8c62a59aca193957593a75f6dd646431e068e075769ea04fb6221bab99d27e01667b32872b94a962c850fc765a48361c20a4824962d9622c2b96480b28c2c78973c5f0e8e7a5df63e7309e090dafa917b9879c981c918fa1da95b7b9579ba45ca191b541625cb68c199f708d2a15c0c39afe096231ac6b57e1a80fa93db795d73893fc08cf43870608d5e885838729a45684aaaa6757569322ba34201c800466d542b6daf2cf9aadbe10a937014821deec354692df1355f123e85966872226c3549ee258b0c5bdb5f605952f549bac8acb971ea
def v111 : Nat := expand 22 [1,1,1,1,1,1,1,2,2,3,2,3,2,19,26,3,19,2,8] 0x2000047fff92000447fff71fff988001a2000917ffe41ffed78001760027f7ff999ffecd7ffd8a003ce7ff655fff97800b11fff7e7ff1ba004f77ff84e009587fd525ff4af803ffe0142e7f89c1ffbeb805c02006a97f9299ff7bb7f5c3e02f187f3231f875180dba20370e7e53020133082770e016f482d5ca056088120ee10a2c824e01e94d083a8c20552177b1b1f489b7ea9d1e2dcc7d4bd9f39d27698620f45d7f5e4dd91b6853fea240717a843a160cd8bb20e0dbe0900b561a3c885f26a480c48b8ed5e684d8b88e61b6cd720ef5e244975196dbe58e6df97dabb2c5fe7a9e2f176ea329beea97a1aa22d4678487e21d4a58ec78a563ef8a210a111198496d611ff885b4ba0f3f68c2ea649f38a6958652235ab3a7e9058e95c9fdfb2c98351bd5da3055e9a14bea039e87d36be65c81a5833ea6c574e80608778d7646f58a0ca45f6d13736ae244d8c68b40d8d5d884b3e5e1ef4839c629fb918eccf2672f4c8556a823ca97df4eeb8abb09eedd1082aa2c0df80337fa9fdb6aa65b96a0b6dd670e33d20c291af936102336bd38994a3d8d1aeefe7196b3bf6fc54b6c1dfd6ba1280a5018aa1429e419a59df8fb2ddc415db8b30ae145be5210ef843fba0b7a6e315a9d01566cac581d40e14f864a439584cf56c57a799c08f5285f8ddcb8d8d2f580d4ce1c2ed2db64376170f1e74eb064179c3aa31e88c8c8869fd90bc4a04bf23e3f97d9f094d1419521cd62fda76982d72e606394e91c0e6a72fa8b098d
def v114 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,2,3,2,3,2,3,2,3,20,2,3,24,25] 0x8000047fffd88000a47ffeb080013e7fff978001147ffd1680009c80039b8001ad7ff53280063b7ffddc80146e7fdfa7800d157ffed1800fa37fef797ffa688014597ff2157ff0958013818038d87fa08c8016927fcec180e3387f33ba7fd425801b298093bf8038bd7ec9c8804fde80932a8015097fbb337fabe87fe24880bfe97f12b281b19c7e5a5f7fb51080317e80ae7881c07c7da4cc7f2ece81e8757fe2fd833ab07c41ef7f38468074ea80f2f68392c17af0107cb71e83596480c17f8457e877ad987ed34484feda7f91db83631077a98c8153b881e81a8238368369047b61417af12389229c8091638aeb9e743bd07d1aa48a3144808b398a44c66d0326800b4981344781f7d58200dc73af2677340d845cfe7f635d8261277d55c96ecf58912a407056159a740d6c924282b81583c1558038fe99129074561c809e9785951194eb6a8485d98646b067f1c9a2464576030789c48a742fa166f432a1960554ee3c9490485ad4ef86af8271488375c4af73f1d0800be274bbcd8244f774b9176d9dd7b4905446b1d3ca68fe3c6e63beb8d47c42fa9d210b8d9eea7bed809e782e8df050a026027acc6d8bd06b57708ecb6f6d49bf7ea7fa8d3876d0777ae494f21d58b1a59318201fc1449372435edda88f59d85e05377e74db386a10a70a588b4dc8826f3c995ff72033fcf156826ff115f865c424139a9bf278b8ee85bd54df9d6e2b6813d06552b0b231b8c601a041b7fd9c83c7039198f21a273bf872961dd9422c1c332ba1c3875b26d266a1c62f4e7cc56c57183fe8cfb1a569742e7aa2cb64206697bf305a8f84c0951adacf06b0
def v116 : Nat := expand 23 [1,1,1,1,1,1,2,2,1,3,2,2,3,4] 0x1000011ffff24000487fff88ffff02000463fffec7fff78ffffedfffcfc001977ffcf1000261fffc6c002457ff8290015adfff40c002a47ff871004169ff72c4021107fe06900246a006bf401dd17f787d00da75fe11dbfc4c67f6ae8fef605f8d7b4005a77eee80fd76d605ce740adb9800e990ad62a1194dc11c5b881c450829fe02949c285677e5480eabe31fa1de38d8736c583eeb5de5c0424347a69816d4cee86c9f9c52cab83c924aa525b766c16ff4f95529d81f558fb5a477fd42a7e987f36acc6b6157a7eae11dc3a63828155612563823052b58867ceb72f9e92e65175ffae8de9775d2345dee65e70bc26e1f91811e7a91dc900a1893bc0a4ae6940fc12851f4245d427728dd43ed69b709267d1e30e3691bbf355608b5b9ef3939402efd18e62f1948aed095657764437cb3c7f576a016d7556922ab833aba26c3c5aac51f20186941667886883f17f812842c0442fab8e0dc51297c5f239730b0cf7f4d72bdb2c575d19bd319283e0c4d61116d3cf1cff8cb9ee3d1932cdac6f7bc794f6b4a8330bc511477ac3ca7d23c1dc85e2fad1856b18343e38ae16c9ade169276c09cf0a499a1499e33333b55fbae0cc547baecaeaa8f4e4fbfedb44c90c0b31576d96c38499135a58c1c5f186c919068756c717b299334e9dffcc39ffbe2af8a4f0fac56c560979e39eb67822dea2dd68269af193b3174acbd1153ccd9af15a93dc2f3907305e7955f1077a8651450f2a298b8a177965f21907b049ccddf006be7f4bc18c69d64d2cf29c1ae7999349b509f3b9df43fd2793
def v117 : Nat := expand 22 [1,1,1,1,1,1,2,2,1,6,2,3,2,1,16,3,25,15] 0x2000047fff82000647ffdf2000008002b1fffc07ffdb1fffd980037e001a17fee46002c97fff0a003c17fdbca009007ff3e6003467fda7e013eb7f9b8a026f17f419602068800286005347ec0a2059007eb27201b947e611e03a877eadce07cf17da32206d8382f636028a7805822169c581d94a0328b818865f5ae98198d1dbbc678682dd12c8800929b8d817aeee5f446e8810c60751d8e1a062a42b9de446318da8f1c163eeca8cfb4206be7779691dbbce738fc1a10e05cc4fd8f6306d67f96c0b2696a75e29767e7e663595091bdea684f2b2b54ea1fda9b378e99eac9ee38a2bd53796f5df805462e601df8374ef88587a626352d5bfe0b55ce3a08cc269c0327271f76d8266cdff8dc08ed32ec7e006a4fd1e93f772212776f90e5befb06e177a0cf4c5bde5598e677f8d49fc8a87fff219eb95925d967c8d48a26adf4786aa2f4e7f69d9add9d9d3fdaebb15be62e8f00d154008871149e6e92819b9d8453e77910604023717a60cfc97808ced34e0676b811105ad86e6e233101b072a999abcc79a9279e8ed9fcc5c2dfba91402f7d34b2979dd90a678e6c632d518fe2b8f2cee22b209e382e6b3f30719fd58121e5ec3a5c8fbee77ef2a7dfb4077eb378e21632c6363dbb4db873588f734bd0d3602d8cb1a03c48ff1061f4b263437d6feeda157303b0da230b62d91186cbfd81fdfc7cc0197a11533bf6f496dbdbc97dd124d6781740d608b13b965185f274a7844e9e4097ccf37c4d0f38f2fddb9e60eb
def v118 : Nat := expand 23 [1,1,1,1,1,1,1,2,2,1,2,3,6,2,3,2,1,6,2,12,21,3,23] 0x1000011fffee40007c7ffeb8fffe92000ef3fff1f7ffc5effff6e00234c001d47fe6d700104e006a4bffde07fd47900185e00e53bfefcb7fcf850054c600488c007af7fa1690061860179abfda0d7f6f370197c20077dbfcb7c7f288903009dfd81fc02aec7ed36500529605e00c013e67cdb3503109609c013ef7407efc370194ce074cfbfc17f80ee34f809261bc1a3fb7827beac1010f820fab23e38eb7ea112f877ee0aba13ec28d7dd6a6f99a6a033bf40e8687f9916fb001e0ec2bc31beb811c7efebc722ff20c05daf7fdfe919c985e38fec177af86112ef0239dd7bd3c5c2196c6300e99ef1f678a3cc84e69a18d0d9cc5b7675c146788470d0eef536110aac8c95d8959e30006a25c184c9667f8e6475072b1a5cd4946eb1f7d772d1a7b61f92acbd2c2e84ec2ee39305893ce41792e6f6f189dfc95f8c1835ce795d400ada18b9fa5a630499e831074ffd575cfe82cd83359550b6fa50367f85659b4c69546711f6fa6c93a6c8b961b075d721f58dc40b8cd5e0198e09cfd490ce957c4857dc7e4232b15545250c4aa776886b7168fed8194be59e349586e7d4ed7d8116619be62238d3d90e830dddcbca5897218489f125fef6be7bd56fb7c8bd86f910e5ac541fbb7343d815f3237ba6d9d122b74a4a768974c35a583f77ba6efd298b07ce1da458a811775cf83a0deb2b0f1317be841aaab31c4671f594b51045045f63f5fad31fa096b1575364a67243251ea5e7a538a3783909faf3170ce9798f30e0f3b43b3d31f1ec7bb4ebb32bbeb8bfb7d45fbe335c6a9676fe
def v119 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,3,2,3,2,5,9,21,4,10,7,3,12] 0x2000047fff52000cd7ff81a002867ffc09fff147fffa20017c80064dffd3f7fe81e00ca37ff1d1ff976800262005ba801675fedcd80293200443800f61fe2c9808a19ff20b802209fe385807a55ffa367ff0bdffa097fc662044727e9fea0310f7fd766023f57eb3a6060a57e96d204e7d7f09b5ff86b80f5a1fc01b801f1e0103d80fae1f778d82874df7bd1837821eeb1482d3b1fea9c7fb6bdfc3fe7fd682035ea7f6421fbfdb7eda2a156357a2ec21226f7c31b21ae237ad2720e9407cf436181e37ab441ff5d180e701f97f97f38d9e713d8856f1d53cf85ee61e29ad86347dfe5c47f51020a2b38740b5f99d47f54a22894c7e0f560fae47d3eca04bfd864c89ce1297fcd7e1449f7ab6fdeaed57a1b862b56a757a45f715d7f273201e43855309b95f982bac21dcb1738495d6240907e5db6d0c8a64d9dbfcd87a85a4b22f7331462cbb19f8875b8db4a2e9edc314cab95f9c2c027d13964683d83d4c5be878710bfa7d20a5319ba324245745724b94a755ecd5626b861616090d165edbd8fdf3896441cc02d7ffc258d7a28014ee85d8956ff026e4a288772e731a08874d62c186b11e96493359f42b617406ac01f2cecbc41333349e67614746aac9c3f47765befe86e059391f9626735cbf747ffef54f3aa3133c273502787764870e172d36e75edf45e701e17da3a52d3884704537616b002d15329a1f6ec8a0eceec99f74eeab4f126f26bb35c8f9e8ff356be85b5c36d8f2dc6fb597fe7a9fddc13f0f2
def v120 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,2,2,2,2,1,2,3,4,6,4,3,2,3,4,26,21,4,3,7] 0x1000011fffec40009f7ffdc900012a0011f3ffc5a800424fffd6dfffb14006927fe823001e59ffffa3ffa1c801fc6ffade2006aebffa527fe82b009641fefe3400d597fd70700071e01c173fc312802fdeff65ce018afc022c27ef765023bb5fcb06402ba68057fcfd47de092ba3f3ca48020fb02bfb5f9f95c0d38c7cf6f5006e1e0326c3eab35822616ffe53a0bb01c1f2f27c7ec908403df4ed03ecb7b7c2ea2f712620b469be09138471cb0334a212b7241dd447c5e6704b5fa0c7e93b73ce829ba4f883020327b41bb70746401148fe203130c0c4657f619f01f6461c981bd28a57d97d6f4eab5fcb31bbcc4d74e30b012fe2045bfbf77c685ea57171ea267d7743cbc888e4bb21635e08c823bbaca6e93d6cfcce9e3a452dfb846714b0f123f210b5cc0a32d96fd8d2e1316c08ac4977d38eda3d3319e5b7f3bc4e1253fd04f09412538a0db4706c67b33cdcf6224798eb97ea7954cb33cf82645e6f4dacde88aa393a35c20bf3141df1c78045cea061a2407bad9ce886b40d120899cea8acabf648b29391bdf8a26e5145d503756217152c056e2afb67019644776c14771897d82d46b68807cb14e7a17b0b55e76c17ffc9315c12275dac21dacaac010e8a82d59bbcd332b0795313ce2432246f0ed1da3edf24ab1d15872a4a5459ba4eabf28d52ec654948c5f50e7413810a07bd0f72bb883f5b8e09233691e86b61318fdb9df73eef0fbcca530ceb10b5aeed2a9c4d0ca780208f6c724efe17ea6c9d829af442d71d8ea8553c5707d75d7ccbbb603b5ed336da498f629f8
def v121 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,3,2,6,6,2,2,15,3,2,20,7,15,9,24,3] 0x8000047fffd88000a87ffe9180018b7fffa37fff837fffb77fffcd8002fa7fff487ff6c0800e7a7ff64a800a807feb5180129b8000e87ff4e3800024800a467ff67b80154d7fc65780440a7fffe57fad388053a77fc544806e847f7dc88008538062707fcc1680320b7f88f57fccdb81905f7e166280f2267fdc1f7f6c23817c2b7e41a280ffe17f8f567ff11a8124c47d85b88266037f494e7e083483f6b57babb983e43d7e63977e7d58846ebb7c962c83675e7e0e897f06058637947a109183f0b47d32677f3fc784e94777cddc84805a7a08a07f0ee785d24a724ac2864d7d7eec017557938de08773d9bc84831a843b497922df8d91297faac1857d63815df488be6c8e4c857a0b8f89e80486166a810a9d87ed4876694e822ddb804de6707a897b828771f48472f82977d08c60cd6679d1b3753b86670c007c86866d21a980e1ee84aaf27fbffe837a20912f54a1bdb3915d0c905a51b0b5e896eebeab7d8f9a25379ab9819b02a7a6d8a37b4c2c78ea54a1c3a34fb963858f28472c715adfed71d24125a5ac65c2b327ffb05c6600627b0519c14886e8b343ceee8b51f66de91880fff2a8fd5b921a15b1aca7c935139e8e71e7f83bb67747c04df6eae4ff9a754fd2a5739c049da92f218dd06784b45e816c8e51ec5a56c8cd714a9e2e425c347f325473550f1650719405218eff37dc058f5d430244f2c758cb2df4e7b11abc6846b18b2f42d96e9e5c971cf7cc6a4c4424fa8a987f096aab5ad9a2c3195ccb07d46af9430629b364154115308e2c5b74f4d84f4e628afd0461170a6c07869ba45b63f8d7ad677394e81c811cf2ebd6ea
def v125 : Nat := expand 22 [1,1,1,1,1,1,1,2,2,1,2,2,1,4,3,2,4,3,23,7,4,10,3,2] 0x2000047fff720007c7ffd71fff99800901ffdda7ffe1a0024c7ff302005677ff0edffbf18022f5ff92a800a3e0068b7fcc4600486801521ff94680170a00c417f5e3a0108b80db39fc1a37fd8f60561c7df00a0751a7ff6b1f647d82aa4a00d7d7c327a0f7277f6f39f5cfb839a4df88b87f49660de377bde920029584a451e9c8d81b58203294800a2e0cfe27d65b9f6ea68979c1e72fa7e93960e5217c23adf4b4a83cbf1c6ff3891b2607bc67177de25d7c84f41de51c2881f6df6ac18482222be54774ebe2340084154a146047bdec1f4ad6818e1e2ad886a937a10cd97e7a21d75097ce6c5d80fa6c128234cba6cb181dc73083f0fdf823f882cfa1e33d8347ca5895d8029823126a99e50e0183f9bc62221daa8100be3bac383581597a5c83a9c1e3b077142099ce8d7e1a31660298466a57cea75fd885e83d378f8a5c1bae80c19a025d9991605e61b893f4b2610bf8912ca83c308390ce8c217b042d205feca64d3e25b0293f40dda8c255c7f683c6c5a564e3c5f9424595eb3676aaaf11ca517615bcfe9938c8aaa0ffa73f709f00e455b8822288ee8148ea18593adb901a8756b5984e2a47e9c37f70ea4454e342cd9f8b4dfe146f039cc6dd791e292c70a4ee7355d8c611586630d95b7f495e7e8539c5e9c306d0c564c86fa501d1b8d61367d788284f633d4a556029eb01f37df87dad3c5d4df6547fc59e53058850c8c22530fb4248894e38b258460bdfbdd89da715ea8803d0aff63d36524f4197583
def v126 : Nat := expand 24 [1,1,1,1,1,1,1,2,1,2,2,2,3,3,2,1,3,4,6,3,4,2,3,4,25] 0x8000047fffdc80007c7fff547fffe48001307fff707fffe37ffdc58002388004677ff91080027a7ffbea80059b8004ac7ff4d0800ba77feffd8003ba8010407ff298801a3d7fc7ca80195e8016478003957fea2a7fe8db801058806c5a7f7ea88030e87f8e2e8058957fc99f7fe21c809395803ec47fd6628028e57fbf398003bb7f211d7fad3480ddeb803e817fc6a97f511b8170007f6ef78015f87e9f6e825b748036a480220d8000158167d57f96f27de7197ba53e81f39a7c25a37f2cd67d4fd184158f84802f832df98251c985299980af2b7cb00a7dc4877d60507e9d1279dbed803e887f83ab86bf137cfa6983a3f98122cb8355ed7c236e8544097e05b181351478c2e87ae0087ac6a078f56470b4b1813f297a253b87f4d9864bca8fe18c95cddb8b43a18df57086673f8087c5838b3a6f62fc7eb2e17b457868310a8b58da6a12857ee6c87856d7746d3b8392438189d97e051b8a74d278860e84ade7683cc487d4956e1f62716a80832c16782b6399465493c46889de12ba8d658190ce9b0a9796442788a5fe8f57666dd8478527a771668a6dc92f77883845483a7f72ac635f663d4c7ba82afa5e03978b90638e11ed6ed14a9e89f16818fd5efcb18c392e5fe04f8b8f96683957b7ba5099e3fe913f93c075b77bdbfdbd2b2bb429725adf36e3afd27bdda479999a9cac9f596ee1777381405c1d4037994ba69253322269d56f4adc60a418db75458c43a85bdf59bf3bbc3672d870a31fdd294cd09b8948a4f78d61d344c427039a2d99a700778903fbcd6f85a56d7795ff05d24e8c819971bccda4aea0462ec700d243e329009b
def v134 : Nat := expand 22 [1,1,1,1,1,1,1,1,2,2,25,19,25,2,3,2,15,3,2,19,3,4,1,13] 0x2000047fff72000807ffce2000208004e1ffed87ffe9a0000e8004ae001cc7fe6e6005567ff55a004267fea3e002b0800551ffea17fe48e011097fc4aa008bf7fbf9a00a678056e5fe8877fc292015f48042c5fe6e27f9ab201083808e2dfef8b7f17b20224181f151f9ede7f8c16062377fe681fe2da7f0aadfdeed821e71f733e7d322608ca580e1c9f82147fb9c60030781ed5a0b43d7e44be06d60856f45f7ee58031e60a69b7f431df98437dea01ddea284128df6a3576ace20468a7be809f6ca0889e71f16e07d4aca3c4477dcf4a0b3ab910cf1fb1908438a6269cd78eeaa1d7d08614fdaf4567ae79e0483366f3d20ea9f7595899572689aa5dddd9770b68a78f356eb76221108a36641da2929de52662a6b79b3765c9de914ce98f6019c0c45e26134fcf9a3ee6c6e4aa95840e8f02b18376364b49a953cc54431e0a94c9e082de20cc7ec0fe7853b72e41e8b200981bdd6a807b119a60d4a97a5a826a03a73e0461d83a9974712128a95523dfeb1d67dc0962ab2725465a36ec844a2df2e794269069a5dea2b241c89f5a0a4e280bc48c616e9821772b5ba77baa795e9e22073358311acadf9116654b7144c50ddb651096ca822a8cca6c95a1339dae0d4ef07a0b1a355ce40bbe976d6c2018bb7cccf40477ac8980c1624bfbdc87043133265bace87f2b9a02f36d8fb38c97e81d01f1c69581c066d582b5bc94b87f8047c6fd9d57ead5280bc1c79bba0dd5034a1e6898913aaf6cbd7a8bdc58d2d44245
def v138 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,1,2,3,2,3,6,2,3,2,3,12,2,25,12] 0x8000047fffd58000c17ffe438001e07ffff37ffe8d7fffe68000038006c47ff5c78000c98005a48003f57ff8bd7ff7048010047ffed87ff8b180007880044e7ff7e0800ce57ff96a8002457ff3b0800381801cd87feb827fdfb1802002802a1a7fb51780168a800f848009677fd8b18030de7feaea7fb18b809eb37f8d83801e357fe6e97ffbec80305b8005b87fb9797fc50281304b7ed8838096b28064477f061f8124cb8038e57ed42e7fe2ff81e0e47d7792814aec7f5abc7dffc183c9d87c479c800a3f81fb697edfac7efcff82ad2e7fa3697d02fc867fd57d1da87ee605820fa1817d7d7de160805073801e107e34ce82f4de7bfabc80c8e38070337d698181c1068149787b2aca81028686ec9a79319780574283a3e6816cae7c1bb3845e1d8066ed7fb126827a50818a3f83ab667aee0b877b3082dd2f7daa607dee71884b0d7b4d637bcdc38655487142b889fcf8700df67e93067f25b8709a667f4cb177b4f685feb1610c6593b9867a1f2c6f058a8fda6879663b84128a7cf9b992dd9d73981d92396881c60d8908708b0a9b7e5a4b9ab7da73018ba4062a69716babb5f776f3ec7dca62aa907e6804dc9668ab7e54be90c99f74203e81e25e8e137c751e2369ddd89856cf6b903e69a1e39429fe4bc7c59f82684984608ef5c95fdb9f6c184b7bccaf5414c693aeda37ceff7d2efd86b8a24c13894e4edbb605303102a076526596c5b648865fa917543d0f06de18073b66eaa5fa2badb2c15cc7b7f7e0ca3168d2fedb6d8cd3618fcae6df9b6295818fb63869b244d9bdf43eaf8d07af2d1a915670f967a147b545d6014daa5d2c
def v139 : Nat := expand 25 [1,1,1,1,1,1,1,1,1,1,2,2,2,6,6,6,6,3,4,4,3,4,6,21,4,2,5,19,9,26,3,20,7,2] 0x4000011ffffaf0000ad7fff4b400048a00025cfffc488001fa3fff29a00067b0002317ff7e7c0065d5ffe2cafffa8d800503bffe8b2002fdcffc798801c223ffb7a5ffd7c100497b7fa791c038845ff79a0ff39ed808d2e3fd8f7a007dd6ffdab97fcdcc4037e7dff7dc0ffb0927f85cbc08eff1ff44c4fd1fed81702a3fe9561ffc4aeff36617f67d2c0f4ffdfd20dcfd26d78090b040e9321fc6bb8fbcb4081867ec0e3d4df99b9efcab5381d1a5404484e0308a6f87cdb80e75fc26db55f0d138fcf38b7f9c48c350159ef2c08f54b2a87613e3ed5daa0cc78af39c367ef001c653a05e6b1ccf00d7d87b14d43f2115d1b67f01552480fa1740384a20e6c70de75d080b835c8fb861ba3316f087df9229b8bd6df3623d336fbd3607a115452a9755dee80adcc0839bb7e54263aedd05786e2a0ad7e044d3c74d09e4c4c49710a3816da44bd560d587e7b0a65ce9fe79e485955695273efbb91894d930dc7d29d6458ccce718b7ddc2e3303f2d89f49eac176e7869bedac34f6062b5f0c132ed30d09d87d9fe38fd56ed96a3754011c2851f0d70e6e24236d6dca03bd945747ed3a717f57399a349dd2186ec4370cd844dfe52c3cda253f1928d8adbc5338d620441522b15143b2a6b7a3706f0063178b50e36bcc446f1ceaf47c4f588235e922e1a78db149bbd7894de2b7f185a0387bf0f7ecec429005ae9ebcf6027613a9b38b698e34ae4b6f35996cf5b60fd9c21219debda5c3fefda356be155afdc34af0c009e7d115141e345964dcdae48d83fbffd96f8f9893420d10405a69d136384b6104e6f262b194b096f142940ec701d22f24348e1055ec8c248e89ebd190f20db803046032fc5c3c2ba1742c0
def v142 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,1,2,3,2,3,6,2,3,2,6,2,26,9,9,2,7,12] 0x8000047fffd48000c97ffe368001928001927ffb8c80014f8002e18003bf7ff54e7ff9e4801b267ff9697fe265800bcc801b2a8006557fbce08016d18055b27faf7b7fdf878031328039cd7fcfcb7f761f80b5428043927f1674802e458086508016287f48b37fe8df8106797f91f17f7686803d8f80a2ce7fe7897ef82280d0cc8074b17efe527fcf07807e598045007e92f180fd9480cd3a7dfb928256d67ff99f7ebc59826e647e340a7ff779827b137d08927f5ac780cd277f9b268094ac7c97d87fc43785787d7ca6f47d82d2844e3680ba2a82495b7cd4eb7f9d688964677a99317cc2f38682ea7c4da77fbb337ce8027da3928317cb7743147d36608216917abcda8157b57c35867e496b8fa26d7ba2a77b3f4c9931568177c27b99ce93b4467c97dc80ec24894fbe6b787287d2c47a534d6131d88f33017378d466e78c8c48fe789b67888ea880d640746de0a70ff58759c26743a19ee50d8a38f06d475983a5076e8ca77dd34178ac975b8afd7e36967e5aa36cabae8188c27e146c9042d797b2137acb2ea40d53adcbec774c59b05fb19a96eb75ec11b1c9c270d2a66ece509f8a0b4e257b651af78d217e3c350a67417f7fa1c145713383489360ca80695d52acf00b516094715495bc9a1067a4ad6d23079be2f3640b429013e385a9c52bbb64b4f4f69809cc318b91a61337a86ddf92fa03934975b08f56caa6cab4b4aeb36b20c2740aaf5fe1cf564697e5e1566a5bdeef41751e0c03d61ea96ad443e07c1c0fc249590d202f824c0d4a3195871885346af84262dbc80eff999d78e37c071e55c839993a894518e9e8a0248cf6db
def v148 : Nat := expand 22 [1,1,1,1,1,1,25,1,2,2,23,2,1,23,25,3,2,17,2,3,4,14,3,1,4] 0x2000047fff72000807ffce20001c800571ffe588001a60000c7ffec6003077fec2200282800155fff3a8000e2000d4800841ff7dc800eda009217fc8f6012b87f84d200da8809169fd0ed803f69ffd6480025e00d097f649a00b7580ae91fc2ec809c5dfed89815e2dfdd3e7e76020ab077ec0b5fd6007ed9320087e81a8e1f7fdf7ebede09ca78062f6025f77dfc220863982a771ef44782f37e00dde832ca5ea6557fd2620ce477e8755f00ca7d4ef5fd3f8833521f4c227d8f761c95b7b9be612c227de4f62017079a7b6089ae7f24c62642f7d63e1ff42c854d61e494e8d5db9c876a81427df02c872c5c9f7eac7f63a5d94a67b6241e0a9591599df8dae807322514707c01867c1f07e26322565a97014599f508ba8c1d8c2578a959b02e260b611d988c8b661975e537ebce22614987a9e257dee7e8ada5bd3d905d95fa7d382dfca65a35685402131b95498cadc07d6055a1ba3118ea255a3919a47409f465f6bf2728bb8c60e96610c5ba093b10ff409a87011182c8b3f3a789e25fdcd5e96a39eaa2e2359da832924f44e76e1e24e878682d763dbe38db864e029b76fb9d403fabbcdd55031676aa4a49b457f324ef38c1a0a5d9f1cb6a65c71b7a127c1bff2654e11dbc21607712a00244bc180d1456ea2d2ff4be99700ab70b264814c9564de8b839daa96c081fb7d0be467446e3a58ddd9b68406746e6125af45b1ed7524a44c1c3fff30f9b4ef446386a6cb5a412fe2d687deaddac1766aac57e83fa23
def v153 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,1,2,2,3,3,2,3,23,5,2,19,25,2] 0x1000011fffec4000a47ffd710003b600072bffe7d7ffdb1000a4a00071bfff0b7fefe9003135ffeba3ffe197fe48d0069c9ffa303ff65b7ffc05009815fe8e940142c7fdc73008d02005dbbfab468052ad011975ff3943f7fd280d4b3009b75ff3bdbf810780ff0affe5a600e42bf659c80deff0134adfb1b8c027537f2697046c19fde26be9dcf81ab0b0634b9f5ebe3fa8dc801ff10624c5ff68ebeaa1680ad6700f35e0f17dbccec880d191059031f6d4e3fd5987c60690233de154f63c52ae7b0e5d12cece028dbbe3a80767d592107e9f7e68bef7bf7e1ed50507fe37198bbec557dfa390b683e24dda3ba2f8802f36f8af4a3d838374675805ca6f45d8a145fdc38afe5cd4891f1235f6e4342984e662a990ca37e0b52fc547866d139d03678637e11c289ca81837cd6e38ac42a2b45a749c61f6c136eaa9bebc23e717a10def8f3d60c1715018925f240706b17dabb65584000459bef1e11d186c9e4d4bfe678f2abfc6624459b337d2797253c8edc0276f72b4f45ab22c0c7296caa77a7c245498bb7af0944f9c4e38590d6f7882e55d130ce17fdfa2850497e5f449e91da666c760028984f2e3beae26155abd3efc1cc167a3bde363cda74c12ad2548a9b93d8934e3ea25c814aa2db811db1eccbcfd7379a8db6c59c42deda760efc5a335d07ff3a0fc104db44a8139ef225cba79edba5e798e10b1c86253ae436137049c7d7ea9479a0dcd14ab4a9709b6daf00c7719aa7cc80dd25b81371e4bbe1ed059d25f8baae98f2a844cf69f7230b61240cf803a6df6179a45d35
def v155 : Nat := expand 22 [1,1,1,1,1,1,1,2,1,2,25,1,2,3,2,3,19,2,22] 0x2000047fff72000807ffcf200000800651ffe947ffb6e001d98002edfffb47feec6003e5800a6dffcc17ff01e0067b8006e9ff74f8006e60111d7f8b6201e757f97ba006bf805955ffb7c7e727a0a4f07e62d9fe0b080e2f602e3a7ce1f6132ce7cef01fc5218407e5fd07f7aa30e23fbe7b19c1f3bce8749a9ef2807ca266181d67a9ab5f3a8e892dadd0ca6831fd61234d7ab835fc2908f2b7dade699345aa04ebb7622fa2bc988a620990f569ab9ade93516aacae36ab77ffbbd89c3f99cc55cde0b6bddba801fd7076fde2dbda0e919bbcf77c561a9fccf5864e2540af8d2fa16fee88ad3b67cf9f3ddea6ad61788e379400aea939ce5ef563f83eb0ebce70a3bd5b579b96aed941e84d4dbae755753fc9595b4ab4ed012f4f87d5cdf1582347b5a26bd6bcbf29cc586daf9af6f55982816f69ef5b9b97545f5b7bbfc8dfdffe16489715cbc7e0644abe69e0f7d9ad9d2566edb701716295819cde1e9c5a089a398b173ae9e22305f0e2cfe2aaafa88cce4b612a65ce844a2272c7fbda39274eaa59c598b29a9d626d902c2fd97469390772dab51a528d1f4a51fab5a6e579039e1829bd36dda00c48389337cb92689772875fad22a0838243d1910a4c6ce0d4d9abf69a4cdb08dd8bbb0ab51099317b286aad66c51dff6a561ec03045d9a227eaf13104993fa8fb39c444a646d6c3bea61830c6e6380bf5ab859e3568d2cfb507110eadf969944c6e3e12f91eefd30a1ae3c32536e1a235b22d032e2826594e63e
def v159 : Nat := expand 23 [1,1,1,1,1,1,1,1,2,2,3,2,2,3,2,3,2,26,18] 0x1000011ffff040005c7fff70fffd720009c40006b7ffc76fffc36001374003297ff56afff1da0032d4005417fee0cffeff60058f3ffee17feab9003251ffd084009427ff1d0ff8bbe01943c01bd77f15f50098de03110bfb3127fadc700ee29fce294095967fbb26fb702a07648c0cbe47c512b04b3a6080e5bebf6281e78b03ef5df7796c1923f7f0cfef460d618da23ff0cd758a53031b5a0f9b33be83a82ff96fcbcc9f4fca429d83848104f2e5a624c13c2b8087f30eb07aada25e113dccc2813755094ff5f2bb0bc4dd37fff7cf6ee09c1e8ec15b457a701edfdd99f4d22c556d56dc19515eb460a15d3d9b7f8f5c7d37e0f59ffd549e7ae9edb12ef46ade80accccc7f6e1744fd2c823f3f1312196728169265f45b047a3460b799ef8ccfc689bdbc14b170a816adaa828e2887b1be4a536a46a91a89764f23eaa3a4ea00cfd22fcf5e2e5e42e5dea4ace0d6f116705f2d380235816fd003c82e95ee3334cf549a854d72a98e609bb0f5582b194d94cfd14ad2d8593b5ad89caad841ee5664506b9516963536b1a04515b1399eaa9233802fbdd8a0acb7006ce4440d7ea5a897f351bca770e57ab70f6e83d57a9ac49714ea0ec64311fb222f1212b7d97ccd17a4c3b04d8a931790c52dd9051eea5ab0d5fa631aab6b3c7da428134b5db934ecf2af406e27aac7be95acecd0d7241ba6a42cbc7197a538ac51fd2db8bb2cd48c95d6348d2941490e146e598513a14fc7d11460febe15382644d588ff48e5adfbec69f1bd9e99479f166466d70aa173d5a31dd9673def5722ebf
def v161 : Nat := expand 24 [1,1,1,1,1,1,1,1,2,2,2,2,1,2,1,12,2,4,3,8,25,3,23] 0x8000047fffd88000a07ffee480001c8002fe7ffba97fffb38005dc7ffc387ffee97ffeb98004688002067ff6678006218004437ff8fb7ff9ef8011018002817fdf3d801cf27ffbd67fe8d88053df7f91747fe01f80de447f5f0d7f94d080d64b7fc2087f8e3d809a107faa8d7fc69180ad497f9a917f931380b2368018e97f1cd0800a018187ea7f59887dd12682a63180f5c27ccd04816b2081600d7d7bde81f19e7fdbb07c6bc283e18c80d4337a4bca82c28e8377647c1f767eb908830a8e80cccd7eff2d7ebdc881b60d83929e7d29ef7e497f8532b67e925c7d439082705e7f37777d03a7834fb47c64797b91d783dc017f715078fad982a40b82f5c7783b6089158b7f636c7d8c0383972d8a3f3b78908185a1e682e28880b7428059f580a1867e93d47c32e58852d36f41f987854c7d6fc57e336975cfa285e80381f9e9765d377ed1a1816063835f917290db89eaef7100618fb3d47e21dc7341258b77428cb87c845528708f8ca23a437a3006952a4b6d55a29894d67b02ab90a8136270088331e299d4d14c6b75888dc275d5607dd1125d643492960357a9a896aee369ffe47cbecb809813806eba908cf7672802a373747e217a88f68295f31789610288a348988d00909c2f7d7293a73d3c5d333bbd4a185379d39595366cdf6b7f911f77fd565400167dc433733fd75998775618699c16202e8753af59a33549b495b46f8670d8724f2c8982fc8d6ead9a58bcb16ad252e66ed88143ade39a6bc909b70c529e0b7e86ded2d3ca2318641adfbd4470432e6c9e176d81015a3f1991370a50dffb25c1439a368a4bad1b327c65a37fe0
def v165 : Nat := expand 22 [1,1,1,1,1,1,1,1,1,1,2,2,24,2,3,26,2,15,3,2,5,13,3,25,4,3,2,22] 0x2000047fff62000a07ffb720006c8006f5ffdfb7ffb52001b6800ac9fff397fd97e009dd800b45ffbdb7fd44a0118e7ff4c5ff0528024de010617fc6b9ffa237fdcbe0129d80999dfab7c80237a03cdc8048f9fb3df80517a01095809cb1f9a28800c4a058fb7f969dfcbc98119f600f6a802656020327c3546105208040b1efc628141ba05fa27eb4fa01f257efe89fff8e7feea9ff023813ae5ffd927b444a206a0805a1df262583a1e215af07bb2fdf7c2a82f4ddf39b78283eddd26f81dca1f8cd57f8fcde72a47fdba5ea4c4832719f86607e50d637c5c8327e1f550392712e1474481a1f1febee80439e0e91173265e0b3907929eddf503731826052c277370dd1ee776e9ca0d9728197ca0ffd28a56fe53c87801d522b23e8fcbf6035d27ee8d1d9ab886ea19c3e347f88fde0b147cc509ef660633c9e778b36c88de2f198824bde248489388a23bdba9121d1a5d40a57d7d5ac0485673db3ce2659035f737e607585cf5e682f8b1d529d7e72e21cb9a7a52ba423ddb7db3dc1e70987f46b6db77fd0c6a918e5fc94e5be876ff8019e776751dcd6e3bfa09514af031a3852dc0ffd83a5b2193c66dc7229d37d60668e9e55161fafecb61b470536b3eed6464d5c07cd808ef1b883380946d210598e128ecbaea5a84be79cc3981ea245b90cd69ad69765c2b4c14e4f4c99a0d357549e510d82f796e1fda1428739616214b0058c969c04043fc45eff9d31eccb72300092aba91490de201c556c5899f30eb3591
def v168 : Nat := expand 23 [1,1,1,1,1,1,1,1,1,2,2,2,1,2,2,4,3,2,12,3,4,2,3,8,5,3,8] 0x1000011fffebc000a57ffdccffffa20019d3ffc797ffb9f0013f6001213ffb227ff15500316e0010f3ff52380039300172dfff9abff65f800e3f002c15ffd57bfed097fee8700ad260089a3fc6787fa2f5017e9e01a373f86647f820102a8aa0134bbf36247ff66b034839ff9f7bf29b6803c0b030d5dff1f0bf56a87fc8df030dca01118bf1bfb7f4f9d04efd6039d8beb22d7fca79076eaa03873be224c7f7d4d06aed1f614fbd81c17e582f061c7df046d40214b8214ab0e2de20745bc28f2f80782f10ba25faeb23d382678d4a9022a5dec83437bb5c808448f4d8ce1bc67ba1a4b8de254fc4d12428b73dfa458e254308e6fa25325bdc9c27bbed50638a1de9b7bd1b546a399f1810d1d62263f3cb873ae7338cd31eedc0c0429e86c1cb2095ade9545bf689685c8b0ebb355f58bfbaee0f77de8ce1a3ba1ee6f34628d783be10139263a5c8ba3a7586c04d28291a69802bfa37e9dcf552fbb1e67570c043839b4e45079165fc6c23966be71e752b13211aceed271e8d47baa2d5bd9d5c706b7683758cb13517545a90dc57e3fea2be3f7537a1f91c76ce1d8a0adf55c35e9a94e7e2d1d3770c2ca759bdfaee3bddcf05b5e5070157dd37213cc92151648ec836adf0d13b3f7e69bf5eca7241238ed8c3ba969df6c0e2fefdcee28661b9f8a15e8b8cf5b1e6104df66e8a6b30e6a04ae27084d4e2c6b66335078adc83633c826fb7366c9cf199ce91847d77370ea6ed62f4098583e4aa4330d5e44a3b719722a33b93858153c11721a548094800d5352f834f400f16c25ae8735
def v170 : Nat := expand 23 [1,1,1,1,1,1,1,2,1,2,2,3,2,3,2,3,2,3,2,3,23] 0x1000011ffff04000587fffa0fffd0200069c001537ffdf6fff03a000c5c009797ff8b8ffc905fffc1c0180c8004c6ff8ad9ffc76c01c10801a0cffbb31ff177401d69800f64ffb8ae002bec02ff67f6c04ffc82e014ccc0680b7ecce2ff669dff3a4413be87efb96fcca29fceaec1c7e97ecfaafe1839f7efa410dae8054b70193fdf837d40ff34803f1700610a08e7dc161077b1402facd0a11a23401bac7d71bef1e3e6009714119b183f254e8f3de02e03c0b8bc85d77cf26fbe185053d791d896d4301825e28341be257e8bcab4ff997a2a023bfb11a856ddeec64c5fdc043d91b877fd3ce379b5d0a2f38b75375de6702422daa6403c01e883f5cb16c675e4ef84a4eb681b2f935cb665049b4b36838261554dd5a215363c75d6e82da891b84b5a6aa5c46c646a528ad2c9d19afe238b64d59088edfaa399d4513039b1709c2d06593dbacf63b2b2791352103d74e428fc4bc70d9811672ac08abb5d94991b89b0b534d46525d2db41da53a2a3e1061f599fa4abbe2fa90be74d30f657055ca7f121602047093651a3ed817da235838f3422979837baae00218545e105aab230826491e228b493533142e8dfa0c826099748cf974a09ec46baac398cdd5c54325c21464aa5b099934523003d9a3e4dec19ac3512c00e6391e0869a24c8bbc555c28b2cb994ea3a7473dc4d970e4c87cc161f51086c80f290eefb85ed77518b533c66c30f05f8a3521b1ecb8d8c5d71c41c489f081df19778229531bbe2e98bc5bafe7cb0c66afd1a5eea03ccced105603f9e5bc30408ca676b00
def v184 : Nat := expand 21 [1,1,1,1,1,1,2,1,2,2,2,3,2,3,1,22,2,14,9,3,4] 0x400011fffc10005c7ffdc3ffd62002b1000107ff3f3ffed200287002d47fdddbffa2e00827000837fe7640047a0038b001187f8f0c0460dffeb2ffe397f728c02172015ef0063b7eec5406691fe95d0141a7fddbbfd1d203aacfe744809fc3fe77602df6fe8e37ffdb3f429208c84f3dc083b753e2e3209e12ff63581bc4417b320d9a70305a85dc0bbc605fdb7cff91b72baec280bdd4e00fe04481cb8460f0201dfb222788176ac48375e6ab11796c6c216bc2779c3d48e56f576024be61b6050c6fabf28e6c1ca4c363233f09b8aa8139378c462ed070a9a5734d73186aa3d9e4b9a5576ca7446ad5cc3f4d7f3f991583a5ec1cd0050b14084b1c3e25ea0021b3054780ad6c5826a7be871548570e36524c99e98bad3a13892ecc572c8f43b3302a97e070a866fe484dcf9f2638d07477cf24999eee41f86430d5e50e82183055a2b37c143fad9d723ae40737f2c7303d01ee6990aab44e901addf32341d0cd2bf69b896517e5c302b2abcfd5eaa3f02e195ef35a4e66bcb120ae81d52e70b4e756cb03efd160f27b65ba26e30ed0d5266f71aa0e669d64f1bbd21718b8b4528d262da6017bd84c720620bb0dfaf047a6dcf29e17032c61ea6d645d1034a04983307c410a08fb4ccfe01737583fdb5598c0f9361fc918ec796bf68cd115a65596c2d705b604e90aa9ef8fb48b3cc159457cb06c771acab14ef218e68b8fba28c8f4ace71e66e10ed3f
def v186 : Nat := expand 27 [1,1,1,1,1,1,1,1,2,1,2,3,2,2,6,3,2,12,1,6,12,12,2,20,3,4,5] 0x10000011ffffec40000a07fffdbf000012e0001263fffcd97ffff3300009e20000ecbfffe437ffebdb000330e00042dbffea3f7fffd950005f9e0000d13ffd4978003455000ad1dffdfdcc0008f6800143f0005f4a001a31bff43ff80062f30042f05ff9ed5bff3ed580136630040d39ff944abff60b680158bcffd91f601114a3fdcecd7faf5cf01ae665fe119ebfc71e880dce80ff812e1fe725b40238f47fd2dcd00f0b55ffb25e3f96ca48047455024d539fe3f8d3f28c7881391c5012b861fea69ebf96ad18010fc302fa105fdc8a23f8afbe80d210f012dfe9fe1baf3f41db181c083f02d3c59eff6c940a9511804ded8ff02a4e05e096bded54780e258b082b089f94bb93f2265c80edce5058a0b1fe5732bf4e923841c76cf98792a04a7c0c0885387fb67c8feba379fb54f6bf94d4e7ddefff0c2ac39fc19423a11e9e86b7f77177f3cdb277eb4440d8b8098390f175b3a0dde12c351add72af4b0ff8543e247af8bb5e4728802eeefc53a35dad580474af8790cea56ccf054e3dd9bd47ca0c57bc7fa4eb2e542484a1dc540c656a6908d01a4682384f6f3c39cae70a17def575d71d93d9b457f1806fa3190daef959e966cacabb03e5f4b634f56d28e535c5ab42b30384335072ebfe320050cd3744b30b3a352ad6e0c7e503f754ac931590323f4d633482e15381c30b9ea6e193db3e12af1ab74e4c93e0b36fd9dbeffac8154b00fa51c49795e822baacb8b99dbb2053f1a7764182c9cfef51d6016c05a74c0d086b4db31f5288594a7a9be6e0af92a1e2f15f95b60e7e46d2fc24396044671de1c730c5d363bf42dcac3dc5d2b2484e5ef66d3bb60a4c3496e5136ed551a2c36e3f25225efb386dbd4d654c9c9dd139f0c0ff1bc33cc740604b9318e0a7ff7b25e38c5e43f1d554b98aa4f1bd0ac50407a3a8b16230fb2b05f2
def v418 : Nat := expand 33 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,6,6,6,6,6,6,5,4,15,12,3,20,4,5] 0x3fffffffe00000022ffffff878000010a3ffffe8fe000014cafffff7c67ffffbe54000094f1ffffc090ffffd13280006e053fffb5bee00012bf1000145a17fff2604bfffb1cde0011ac24fff2a76b80043a75400222739ffd8c22500083a6f800f17513ff05e842006baccb0002a9d07fe52de5c008792ae0080d2e8ff65cf7e803d0efcc00891d79fea91ae70071608080411213bfa83f4260270109affe85db47f7cf378403f0263a007d61b0fe80806980b0217fc00758481fd3b6dd300d25574809d80e7bf55e7a9203a7d54d00a4c0337ec36027c07ec923600e90f4efd6a80f3812de25bc0012b615fc4cb82700edcdbd80de68c5bf4cc1c6a015fae0f0298cc327e1d8c034068b2f020461bd3efb53811081c335a9c023130e1f8894e1b02d7366680518e09bf6ef8e7200af920f0241eee97ed8f25c3febfda8e06fafeeefb29b9298141741bc0b211115f2e4ba8504a9f3498076560cbef70228a056db0b0ffde19ca7fc88b6abfe56d302028a7d1cfe71f1a77fedd976c1104142df2ad8a6702bc98bb825a61e9be0eea1d6086fc14b008fdea87eb33da140c433899fa75091b00cf051380622b29c03fb11b1fa44043cff2a9bd083a45709be1c01c460116146d059df0c27ccb957d4137af1f1fae67398fdb224328321e0c13ef376ee9fd9fa3c7004b4b6281ca28353f37f67cdf4e4d8bf07acb1227d14e230bfc5a496e021f507cf7b1967e8424f87bbe98bce3df1b3012b069df6727e8a3babbff341095f8857d5d03070b828271526c3f0077a720851cc76ffeb98f2847aaf1ec09ddef7df38b0e3f0fa9bcab803c884bc0480d7c60e7ae5fafc848f62877ae37f400eb1dc1f97a940d0f89bc6f8569dde5420b5484a18e1414518b384f38ec7baf8434132efa531011df08c163729336add9c15ae5259f9d2af0cef029208807955be2bc3db775c2896be0a2371e1964c5333220c28d6197f49c55481db9c7e60c91e2ba728c03cd7a747aeab84296358349c70731070dc5a3d248acd1af48b009d96777cd16a26236c1c9464f6b1d94e9c1344e5062bec40c6e3cf973f9468f2aac4a43cb1dcfa0c1ea9898642184bd79b98b7fc5ab5374b3d39dd0a9ab314139256676e8126bb6d8349904c32d74d76f833c
def v419 : Nat := expand 24 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,6,6,6,6,6,6,6,6,6,6,2,6,6,11,3] 0x8000017fffef8000797ffdaf8007637fedd7801ca07fda918021837f8039817ee17bc07186d266766ab987612b767a838d436a5a0dd2b8063430e391bb9fc24a58c0a04a643bd55ed1975a16ace7cdee904cb68a99591298bb924cd06eff897e286f4fdf192b80cc8fb32175563b2ff6390323edb7dd18d322e72ddc124909c6fda9c4d14cde8b7f337120e6d5d790b1007682b32f9267446e66a6eeb34976321170e953192e68a6c42aa25fb59cb5a74044603ecf1c6f47f9cca5f22e72bc9689857d789ed5899547792d9a843f8f7e811f807fc77fde7d80256f7fe3608012297ff89d8002517fff878000117fffff800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000800000

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 65000 in
theorem all_directions : Batch reps (target 198) := by
  have p0 : passed 0 v0 := by decide +kernel
  have p1 : passed 1 v1 := by decide +kernel
  have p2 : passed 2 v2 := by decide +kernel
  have p3 : passed 3 v3 := by decide +kernel
  have p4 : passed 4 v4 := by decide +kernel
  have p5 : passed 5 v5 := by decide +kernel
  have p6 : passed 6 v6 := by decide +kernel
  have p7 : passed 7 v7 := by decide +kernel
  have p8 : passed 8 v8 := by decide +kernel
  have p9 : passed 9 v9 := by decide +kernel
  have p10 : passed 10 v10 := by decide +kernel
  have p11 : passed 11 v11 := by decide +kernel
  have p12 : passed 12 v12 := by decide +kernel
  have p13 : passed 13 v13 := by decide +kernel
  have p14 : passed 14 v14 := by decide +kernel
  have p15 : passed 15 v15 := by decide +kernel
  have p16 : passed 16 v16 := by decide +kernel
  have p17 : passed 17 v17 := by decide +kernel
  have p18 : passed 18 v18 := by decide +kernel
  have p19 : passed 19 v19 := by decide +kernel
  have p20 : passed 20 v20 := by decide +kernel
  have p23 : passed 23 v23 := by decide +kernel
  have p24 : passed 24 v24 := by decide +kernel
  have p25 : passed 25 v25 := by decide +kernel
  have p26 : passed 26 v26 := by decide +kernel
  have p27 : passed 27 v27 := by decide +kernel
  have p29 : passed 29 v29 := by decide +kernel
  have p32 : passed 32 v32 := by decide +kernel
  have p33 : passed 33 v33 := by decide +kernel
  have p34 : passed 34 v34 := by decide +kernel
  have p36 : passed 36 v36 := by decide +kernel
  have p39 : passed 39 v39 := by decide +kernel
  have p40 : passed 40 v40 := by decide +kernel
  have p41 : passed 41 v41 := by decide +kernel
  have p44 : passed 44 v44 := by decide +kernel
  have p45 : passed 45 v45 := by decide +kernel
  have p46 : passed 46 v46 := by decide +kernel
  have p47 : passed 47 v47 := by decide +kernel
  have p48 : passed 48 v48 := by decide +kernel
  have p49 : passed 49 v49 := by decide +kernel
  have p50 : passed 50 v50 := by decide +kernel
  have p51 : passed 51 v51 := by decide +kernel
  have p52 : passed 52 v52 := by decide +kernel
  have p53 : passed 53 v53 := by decide +kernel
  have p54 : passed 54 v54 := by decide +kernel
  have p55 : passed 55 v55 := by decide +kernel
  have p56 : passed 56 v56 := by decide +kernel
  have p57 : passed 57 v57 := by decide +kernel
  have p58 : passed 58 v58 := by decide +kernel
  have p59 : passed 59 v59 := by decide +kernel
  have p61 : passed 61 v61 := by decide +kernel
  have p62 : passed 62 v62 := by decide +kernel
  have p63 : passed 63 v63 := by decide +kernel
  have p64 : passed 64 v64 := by decide +kernel
  have p66 : passed 66 v66 := by decide +kernel
  have p68 : passed 68 v68 := by decide +kernel
  have p69 : passed 69 v69 := by decide +kernel
  have p73 : passed 73 v73 := by decide +kernel
  have p75 : passed 75 v75 := by decide +kernel
  have p76 : passed 76 v76 := by decide +kernel
  have p77 : passed 77 v77 := by decide +kernel
  have p78 : passed 78 v78 := by decide +kernel
  have p79 : passed 79 v79 := by decide +kernel
  have p80 : passed 80 v80 := by decide +kernel
  have p81 : passed 81 v81 := by decide +kernel
  have p83 : passed 83 v83 := by decide +kernel
  have p86 : passed 86 v86 := by decide +kernel
  have p87 : passed 87 v87 := by decide +kernel
  have p88 : passed 88 v88 := by decide +kernel
  have p89 : passed 89 v89 := by decide +kernel
  have p90 : passed 90 v90 := by decide +kernel
  have p91 : passed 91 v91 := by decide +kernel
  have p94 : passed 94 v94 := by decide +kernel
  have p95 : passed 95 v95 := by decide +kernel
  have p97 : passed 97 v97 := by decide +kernel
  have p98 : passed 98 v98 := by decide +kernel
  have p99 : passed 99 v99 := by decide +kernel
  have p101 : passed 101 v101 := by decide +kernel
  have p102 : passed 102 v102 := by decide +kernel
  have p103 : passed 103 v103 := by decide +kernel
  have p104 : passed 104 v104 := by decide +kernel
  have p109 : passed 109 v109 := by decide +kernel
  have p111 : passed 111 v111 := by decide +kernel
  have p114 : passed 114 v114 := by decide +kernel
  have p116 : passed 116 v116 := by decide +kernel
  have p117 : passed 117 v117 := by decide +kernel
  have p118 : passed 118 v118 := by decide +kernel
  have p119 : passed 119 v119 := by decide +kernel
  have p120 : passed 120 v120 := by decide +kernel
  have p121 : passed 121 v121 := by decide +kernel
  have p125 : passed 125 v125 := by decide +kernel
  have p126 : passed 126 v126 := by decide +kernel
  have p134 : passed 134 v134 := by decide +kernel
  have p138 : passed 138 v138 := by decide +kernel
  have p139 : passed 139 v139 := by decide +kernel
  have p142 : passed 142 v142 := by decide +kernel
  have p148 : passed 148 v148 := by decide +kernel
  have p153 : passed 153 v153 := by decide +kernel
  have p155 : passed 155 v155 := by decide +kernel
  have p159 : passed 159 v159 := by decide +kernel
  have p161 : passed 161 v161 := by decide +kernel
  have p165 : passed 165 v165 := by decide +kernel
  have p168 : passed 168 v168 := by decide +kernel
  have p170 : passed 170 v170 := by decide +kernel
  have p184 : passed 184 v184 := by decide +kernel
  have p186 : passed 186 v186 := by decide +kernel
  have p418 : passed 418 v418 := by decide +kernel
  have p419 : passed 419 v419 := by decide +kernel
  have h := (consBatch p0 (consBatch p1 (consBatch p2 (consBatch p3 (consBatch p4 (consBatch p5 (consBatch p6 (consBatch p7 (consBatch p8 (consBatch p9 (consBatch p10 (consBatch p11 (consBatch p12 (consBatch p13 (consBatch p14 (consBatch p15 (consBatch p16 (consBatch p17 (consBatch p18 (consBatch p19 (consBatch p20 (consBatch p23 (consBatch p24 (consBatch p25 (consBatch p26 (consBatch p27 (consBatch p29 (consBatch p32 (consBatch p33 (consBatch p34 (consBatch p36 (consBatch p39 (consBatch p40 (consBatch p41 (consBatch p44 (consBatch p45 (consBatch p46 (consBatch p47 (consBatch p48 (consBatch p49 (consBatch p50 (consBatch p51 (consBatch p52 (consBatch p53 (consBatch p54 (consBatch p55 (consBatch p56 (consBatch p57 (consBatch p58 (consBatch p59 (consBatch p61 (consBatch p62 (consBatch p63 (consBatch p64 (consBatch p66 (consBatch p68 (consBatch p69 (consBatch p73 (consBatch p75 (consBatch p76 (consBatch p77 (consBatch p78 (consBatch p79 (consBatch p80 (consBatch p81 (consBatch p83 (consBatch p86 (consBatch p87 (consBatch p88 (consBatch p89 (consBatch p90 (consBatch p91 (consBatch p94 (consBatch p95 (consBatch p97 (consBatch p98 (consBatch p99 (consBatch p101 (consBatch p102 (consBatch p103 (consBatch p104 (consBatch p109 (consBatch p111 (consBatch p114 (consBatch p116 (consBatch p117 (consBatch p118 (consBatch p119 (consBatch p120 (consBatch p121 (consBatch p125 (consBatch p126 (consBatch p134 (consBatch p138 (consBatch p139 (consBatch p142 (consBatch p148 (consBatch p153 (consBatch p155 (consBatch p159 (consBatch p161 (consBatch p165 (consBatch p168 (consBatch p170 (consBatch p184 (consBatch p186 (consBatch p418 (consBatch p419 nilBatch))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hv : (v0+(v1+(v2+(v3+(v4+(v5+(v6+(v7+(v8+(v9+(v10+(v11+(v12+(v13+(v14+(v15+(v16+(v17+(v18+(v19+(v20+(v23+(v24+(v25+(v26+(v27+(v29+(v32+(v33+(v34+(v36+(v39+(v40+(v41+(v44+(v45+(v46+(v47+(v48+(v49+(v50+(v51+(v52+(v53+(v54+(v55+(v56+(v57+(v58+(v59+(v61+(v62+(v63+(v64+(v66+(v68+(v69+(v73+(v75+(v76+(v77+(v78+(v79+(v80+(v81+(v83+(v86+(v87+(v88+(v89+(v90+(v91+(v94+(v95+(v97+(v98+(v99+(v101+(v102+(v103+(v104+(v109+(v111+(v114+(v116+(v117+(v118+(v119+(v120+(v121+(v125+(v126+(v134+(v138+(v139+(v142+(v148+(v153+(v155+(v159+(v161+(v165+(v168+(v170+(v184+(v186+(v418+(v419+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = target 198 := by decide +kernel
  rw [hv] at h
  exact h

end Line
end OMA.S_mo_302339

open OMA.S_mo_302339
open SO5Array SO5Audit SO5Reduced Line MeasureTheory
open scoped OMA.S_mo_302339.SO5Haar
set_option maxRecDepth 65000 in
set_option maxHeartbeats 250000000 in
theorem OMA.solution : type_of% @OMA.S_mo_302339.main := by
  have h := conditional_orbit Radon.reconstruct all_directions rfl
  have eq := congrArg form bezout_data
  rw [form_add,form_mul,form_mul,form,empty_tail,mul_zero,add_zero] at eq
  rw [← q_factors] at eq ⊢
  refine ⟨inferInstance,inferInstance,⟨weights,characterB2⟩,character_iff,nonzero_scalar,
    eq,reduced,degrees.1,degrees.2,?_,?_,?_,?_⟩
  · rw [form_coeff, normalizations.2.2.2.1, Int.cast_one]
  · rw [form_coeff, q_factors, normalizations.1, Int.cast_one]
  · intro n hn
    have hn' := h n hn
    rw [exact_run 494 n (by omega)] at hn'
    rw [exact_run (n+1) n (by omega)]
    exact hn'
  intro l hl
  constructor
  · intro n
    refine ⟨SO5Haar.integrable_slices l n,?_⟩
    change (∫ z, SO5Haar.D z * SO5Haar.slice l n z ∂SO5Haar.μ) = _
    rw [SO5Haar.torus_all,permute ((character_iff l).mp hl),exact_run _ _ (by omega)]
    exact congrArg (fun z : Int => (z : ℂ)) (seven n)
  · exact (MO302339.answer_of_prefix h).2.2.2.2.2.2 l hl
