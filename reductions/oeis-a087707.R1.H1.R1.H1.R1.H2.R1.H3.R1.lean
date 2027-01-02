import OMAReductions.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Compress maximal runs of the same nonzero residue. On a run of ones,
2x+1 changes by replacing a factor of three with a factor of five.
On a run of twos, 2x+2 follows the same rule. Strip all threes at once
using T, change coordinates by adding one, strip again and subtract
one. An orbit with no integer hit must satisfy both divisibility tests
at every stage of the resulting two-run map J.
-/

namespace OMA.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1_H3_R1
open OMA.S_oeis_a087707
open OMA.R_oeis_a087707_R1_H1_R1 (iter_f iter_ge)

def H1 : Prop :=
  ∀ m x c u : ℕ, 1 ≤ c → c ≤ 2 → 2*x+c = 3^m*u →
    2*((fun k : ℕ => (5*k+2)/3)^[m] x)+c = 5^m*u

def H2 : Prop :=
  let T := fun a : ℕ => 5^(a.factorization 3) * (a / 3^(a.factorization 3))
  ∀ a : ℕ, 0 < a → ∃ m u : ℕ, a = 3^m*u ∧ T a = 5^m*u ∧ ¬3 ∣ T a

def H3 : Prop :=
  let T := fun a : ℕ => 5^(a.factorization 3) * (a / 3^(a.factorization 3))
  let J := fun a => T (T a + 1) - 1
  ∀ n : ℕ, 2459170 ≤ n % 4782969 → n % 4782969 ≤ 3589849 → n % 3 = 1 →
    ∃ j : ℕ, ¬3 ∣ J^[j] (2*n+1) ∨ ¬3 ∣ (T (J^[j] (2*n+1))+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro run strip escape n hn mem
  let x := fun j : ℕ => (fun k : ℕ => (5*k+2)/3)^[j] n
  by_cases h : ∃ j, 3 ∣ x j
  · obtain ⟨j,t,ht⟩ := h
    have ge : n ≤ x j := iter_ge n j
    have e : f^[j+1] (n:ℚ) = ((5*t:ℕ):ℚ) := by
      rw [iter_f]
      change 5 / 3 * (x j:ℚ) = _
      rw [ht]
      push_cast
      ring
    exact ⟨j+1,by rw [e,Rat.den_natCast],by rw [e];exact_mod_cast (by omega : n < 5*t)⟩
  let T := fun a : ℕ => 5^(a.factorization 3) * (a / 3^(a.factorization 3))
  let J := fun a => T (T a + 1) - 1
  let L := ([
  2459170,2473750,2480383,2482579,2495701,2505178,2511739,2513116,2517562,2526967,2528425,2537974,2545993,2551105,2555470,2556928,
  2565685,2566333,2568592,2570788,2580913,2590390,2591848,2603593,2605051,2609416,2612341,2618902,2620279,2624725,2629756,2636317,
  2656000,2657458,2658268,2662633,2664091,2672848,2675755,2677951,2682325,2690263,2690344,2695366,2697553,2699011,2710756,2712214,
  2716579,2721691,2729710,2736919,2743480,2745739,2747935,2763163,2764621,2785105,2787301,2789488,2797426,2797507,2802529,2806903,
  2814922,2828854,2836873,2852902,2855098,2860930,2870398,2871856,2872513,2892268,2894464,2900296,2906857,2909764,2914066,2922085,
  2924344,2926540,2944684,2963710,2965906,2968093,2977561,2979019,2979676,2985508,3007459,3010294,3014020,3016927,3031507,3033703,
  3036619,3040984,3042442,3051118,3051847,3070873,3073069,3077443,3080350,3086911,3092671,3102229,3106594,3108052,3117457,3121831,
  3140857,3143053,3143782,3145960,3148147,3149605,3158281,3161197,3180880,3184606,3187441,3187513,3194074,3209392,3213757,3215215,
  3215224,3226807,3228994,3248020,3250216,3253123,3257497,3265516,3268360,3272815,3280834,3288043,3294604,3300436,3322387,3323107,
  3333970,3339802,3358027,3364660,3366046,3372679,3379978,3387997,3392371,3395278,3397393,3397474,3405412,3407599,3430270,3430279,
  3431737,3436102,3446965,3451420,3457981,3460888,3465190,3473209,3482686,3484144,3495889,3497347,3499534,3501712,3502441,3504556,
  3504637,3512575,3516949,3522052,3536632,3537442,3538900,3543265,3558583,3565144,3568051,3572425,3574621,3575998,3582559,3589849] : List ℕ)
  have good : L.all (fun u => decide (2459170 ≤ u ∧ u ≤ 3589849 ∧ u%3=1)) = true := by decide
  obtain ⟨lo,hi,start⟩ := of_decide_eq_true (List.all_eq_true.mp good _ mem)
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 4782969)] at start
  have mods (v : ℕ) (nd : ¬3 ∣ v) : 3 ∣ (2*v+1) ∨ 3 ∣ (2*v+2) := by
    rcases (show v%3 = 1 ∨ v%3 = 2 by omega) with eq|eq
    · exact Or.inl ⟨2*(v/3)+1, by omega⟩
    · exact Or.inr ⟨2*(v/3)+2, by omega⟩
  have jump (i c : ℕ) (lc : 1 ≤ c) (hc : c ≤ 2) :
      ∃ j, T (2*x i+c) = 2*x j+c ∧ ¬3 ∣ (2*x j+c) ∧ ¬3 ∣ x j := by
    obtain ⟨m,u,eq,te,nd⟩ := strip (2*x i+c) (by omega)
    have e : T (2*x i+c) = 2*x (m+i)+c := by
      change T (2*x i+c) = 2*((fun k : ℕ => (5*k+2)/3)^[m+i] n)+c
      rw [Function.iterate_add_apply,run m (x i) c u lc hc eq]
      exact te
    refine ⟨m+i,e,?_,fun d => h ⟨m+i,d⟩⟩
    rw [← e]
    exact nd
  have inv (j : ℕ) : ∃ i, J^[j] (2*n+1) = 2*x i+1 ∧ 3 ∣ (2*x i+1) := by
    induction j with
    | zero =>
      refine ⟨0,rfl,?_⟩
      change 3 ∣ (2*n+1)
      omega
    | succ j ih =>
      obtain ⟨i,eq,_⟩ := ih
      obtain ⟨a,ea,_,_⟩ := jump i 1 le_rfl (by decide)
      obtain ⟨b,eb,nb,xb⟩ := jump a 2 (by decide) le_rfl
      refine ⟨b,?_,(mods (x b) xb).resolve_right nb⟩
      rw [Function.iterate_succ_apply',eq]
      unfold J
      rw [ea, show 2*x a+1+1=2*x a+2 by omega,eb]
      omega
  obtain ⟨j,fail⟩ := escape n lo hi start
  obtain ⟨i,eq,dv⟩ := inv j
  change ¬3 ∣ J^[j] (2*n+1) ∨ ¬3 ∣ (T (J^[j] (2*n+1))+1) at fail
  rw [eq] at fail
  obtain ⟨a,ea,na,xa⟩ := jump i 1 le_rfl (by decide)
  rw [ea] at fail
  exact ((fail.resolve_left (not_not.mpr dv)) ((mods (x a) xa).resolve_left na)).elim

end OMA.R_oeis_a087707_R1_H1_R1_H1_R1_H2_R1_H3_R1
