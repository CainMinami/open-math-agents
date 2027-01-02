import OMAReductions.R_Erdos25_erdos_25_R2

-- Reduction Erdos25.erdos_25.R2.H2.R1 of step Erdos25.erdos_25.R2.H2
-- Credit: @Cameron-Lyons

/-
Source: https://www.erdosproblems.com/25
Source: https://www.ulam.ai/research/erdos25.pdf
Source: https://erdosproblems.ai/wiki/research/erdos_25/irrational_slope_endpoints

The earlier first-hit decomposition and the gcd-fiber cost argument
motivate this reduction. We prove the logarithmic result for all
irrational slopes by a finite prime compression and a second moment
on the remaining factors. The two open estimates concern general
private endpoints and first hits with large quotients.
-/

namespace OMA.R_Erdos25_erdos_25_R2_H2_R1

open Finset Filter
open scoped Topology

/-- Bounded quotients, after removing the case of concentration along any
irrational line. Here the witness lies in one specified quotient band. -/
def H1 : Prop :=
  ∀ (D : Set ℕ) (x : ℕ → ℕ) (j : ℕ), 0 < j →
    (∀ q ∈ D, 0 < q ∧ j*q ≤ x q ∧ x q < (j+1)*q) →
    (∀ p ∈ D, ∀ q ∈ D, p < q → ¬ x q ≡ x p [MOD p]) →
    (∀ α c : ℝ, Irrational α →
      Set.HasLogDensity {q ∈ D | |α * (q:ℝ) + c - (x q:ℝ)| ≤ 1} 0) →
    Set.HasLogDensity D 0

/-- First hits with both the modulus and quotient large. -/
def H2 : Prop := by
  classical
  exact ∀ (D : Set ℕ) (a : ℕ → ℕ), (∀ q ∈ D, 0 < q ∧ a q < q) →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Icc 1 X with (∃ q ∈ D, K < q ∧ K*q ≤ n ∧ n ≡ a q [MOD q] ∧
           ∀ p ∈ D, p < q → ¬ n ≡ a p [MOD p]), (n:ℝ)⁻¹) ≤
        ε * (∑ n ∈ Icc 1 X, (n:ℝ)⁻¹)


/- A harmonic comparison for arbitrary residue classes on moduli coprime to M. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma restricted_comparison :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r
    let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
      ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)
    let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))
    let covers (U : ℕ → Prop) (r : ℕ) := ∃ a, ∀ n, n ≡ a [MOD r] → U n
    ∀ {L : ℕ} (_hL : 0 < L) (M X : ℕ) (U : ℕ → Prop)
        (_hU : cyclic L U) (D : Finset ℕ) (_hs : D ⊆ rough M X)
        (_hd : ∀ d ∈ D, d ∣ L) (_hc : ∀ d ∈ D, covers U d),
        ∑ d ∈ D, wt d ≤ vol L U * Rmass M X := by
  intro wt rough Rmass avg oneIf cyclic vol covers
  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have wt_mul (i j : ℕ) : wt (i*j) = wt i * wt j := by
    simp [wt,mul_comm]

  have mass_nn (M X : ℕ) : 0 ≤ Rmass M X :=
    sum_nonneg fun _ _ => wt_nn _

  have mem_rough {M X r : ℕ} : r ∈ rough M X ↔
      (1 ≤ r ∧ r ≤ X) ∧ r.Coprime M := by
    simp only [rough,mem_filter,mem_Icc]

  have split_weight (D : Finset ℕ) {p : ℕ} (_hp : 0 < p) :
      ∑ r ∈ D, wt r = (∑ r ∈ D.filter (fun n => ¬p ∣ n), wt r) +
        wt p * ∑ t ∈ (D.filter (fun n => p ∣ n)).image (fun n => n / p), wt t := by
    rw [mul_sum, sum_image]
    · have he : ∑ r ∈ D.filter (fun n => p ∣ n), wt p * wt (r/p) =
          ∑ r ∈ D.filter (fun n => p ∣ n), wt r := by
        apply sum_congr rfl
        intro r hr
        rw [← wt_mul,Nat.mul_div_cancel' (mem_filter.mp hr).2]
      rw [he,add_comm, sum_filter_add_sum_filter_not]
    · intro i hi j hj h
      change i / p = j / p at h
      rw [← Nat.mul_div_cancel' (mem_filter.mp hi).2, ← Nat.mul_div_cancel' (mem_filter.mp hj).2, h]

  have rough_split (M X : ℕ) {p : ℕ} (hp : p.Prime) (hc : p.Coprime M) :
      Rmass M X = Rmass (M*p) X + wt p * Rmass M (X/p) := by
    have h1 : (rough M X).filter (fun n => ¬p ∣ n) = rough (M*p) X := by
      ext n
      rw [mem_filter,mem_rough,mem_rough,Nat.coprime_mul_iff_right,
        Nat.coprime_comm (n := n) (m := p),hp.coprime_iff_not_dvd,and_assoc]
    have h2 : ((rough M X).filter (fun n => p ∣ n)).image (fun n => n/p) =
        rough M (X/p) := by
      ext n
      constructor
      · intro hn
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
        obtain ⟨hm,hd⟩ := mem_filter.mp hm
        obtain ⟨⟨hm1,hm2⟩,hcop⟩ := mem_rough.mp hm
        exact mem_rough.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd hm1 hd) hp.pos,Nat.div_le_div_right hm2⟩,
          hcop.of_dvd_left (Nat.div_dvd_of_dvd hd)⟩
      · intro hn
        obtain ⟨⟨hn1,hn2⟩,hcop⟩ := mem_rough.mp hn
        exact mem_image.mpr ⟨p*n,mem_filter.mpr ⟨mem_rough.mpr ⟨⟨Nat.mul_pos hp.pos hn1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hn2⟩,
          hc.mul_left hcop⟩,dvd_mul_right _ _⟩, Nat.mul_div_cancel_left n hp.pos⟩
    unfold Rmass
    rw [split_weight _ hp.pos,h1,h2]

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have oneIf_mono {P Q : Prop} (h : P → Q) : oneIf P ≤ oneIf Q := by
    by_cases hp : P
    · rw [oneIf_true hp,oneIf_true (h hp)]
    · rw [oneIf_false hp]
      exact oneIf_nonneg _

  have avg_mono {L : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ range L, f n ≤ g n) :
      avg L f ≤ avg L g :=
    div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

  have avg_const (L : ℕ) (hL : 0 < L) (c : ℝ) : avg L (fun _ => c) = c := by
    simp [avg,nsmul_eq_mul, mul_comm, hL.ne']

  have vol_nonneg (L : ℕ) (U : ℕ → Prop) : 0 ≤ vol L U :=
    div_nonneg (sum_nonneg fun _ _ => oneIf_nonneg _) (by positivity)

  have vol_mono {L : ℕ} {U V : ℕ → Prop} (h : ∀ x, U x → V x) :
      vol L U ≤ vol L V :=
    avg_mono fun i _ => oneIf_mono (h i)

  have sum_blocks (p m : ℕ) (f : ℕ → ℝ) :
      (∑ x ∈ range (p*m), f x) = ∑ k ∈ range m, ∑ c ∈ range p, f (p*k+c) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

  have sum_translate (m : ℕ) {g : ℕ → ℝ} (hg : ∀ i, g (i+m) = g i) (j : ℕ) :
      (∑ i ∈ range m, g (i+j)) = ∑ i ∈ range m, g i := by
    have he := sum_range_add g j m
    rw [add_comm j m,sum_range_add] at he
    simp only [add_comm m, hg] at he
    simp_rw [add_comm _ j]
    linarith

  have sum_lift {p m : ℕ} (_hp : 0 < p) (u : ℕ → ℕ)
      (hu : ∀ c < p, u c ≡ c [MOD p]) {U : ℕ → Prop} (h : cyclic (p*m) U) :
      (∑ x ∈ range (p*m), oneIf (U x)) =
        ∑ z ∈ range m, ∑ c ∈ range p, oneIf (U (p*z+u c)) := by
    rw [sum_blocks, sum_comm, sum_comm (s := range m)]
    apply sum_congr rfl
    intro c hc
    let g (i : ℕ) := oneIf (U (p*i+c))
    have hg (i : ℕ) : g (i+m) = g i := by
      unfold g
      rw [mul_add,add_assoc,add_comm (p*m),← add_assoc]
      apply congrArg oneIf
      apply propext
      apply h
      simp [Nat.ModEq]
    have he : u c % p = c := Eq.trans (hu c (mem_range.mp hc)) (Nat.mod_eq_of_lt (mem_range.mp hc))
    have hh (z : ℕ) : oneIf (U (p*z+u c)) = g (z + u c / p) := by
      unfold g
      rw [mul_add,add_assoc,show p * (u c / p) + c = u c from by
        simpa only [he] using Nat.div_add_mod (u c) p]
    simp_rw [hh]
    exact (sum_translate m hg _).symm

  have project_volume {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
      {U : ℕ → Prop} (hU : cyclic (p*m) U) (u : ℕ → ℕ)
      (hu : ∀ c < p, u c ≡ c [MOD p]) :
      let A := fun z => ∀ c < p, U (p*z+u c)
      let B := fun z => ∃ c < p, U (p*z+u c)
      cyclic m A ∧ cyclic m B ∧ vol m A ≤ vol m B ∧
      vol m A + wt p * (vol m B-vol m A) ≤ vol (p*m) U := by
    intro A B
    have hc {x y : ℕ} (he : x ≡ y [MOD m]) (c : ℕ) :
        U (p*x+u c) ↔ U (p*y+u c) := hU _ _ ((he.mul_left' p).add_right (u c))
    refine ⟨?_,?_,vol_mono (fun z hz => ⟨0,hp,hz 0 hp⟩),?_⟩
    · intro x y he
      exact forall_congr' fun c => forall_congr' (fun _ => hc he c)
    · intro x y he
      exact exists_congr fun c => and_congr_right (fun _ => hc he c)
    · have hs (z : ℕ) : (p : ℝ)*oneIf (A z) + (oneIf (B z)-oneIf (A z)) ≤
          ∑ c ∈ range p, oneIf (U (p*z+u c)) := by
        by_cases ha : A z
        · have hb : B z := ⟨0,hp,ha 0 hp⟩
          rw [oneIf_true ha,oneIf_true hb]
          have he : ∑ c ∈ range p, oneIf (U (p*z+u c)) = ∑ _c ∈ range p, (1 : ℝ) :=
            sum_congr rfl (fun c hc => oneIf_true (ha c (mem_range.mp hc)))
          simp [he]
        · rw [oneIf_false ha,mul_zero,sub_zero,zero_add]
          by_cases hb : B z
          · rw [oneIf_true hb]
            obtain ⟨c,hc,hw⟩ := hb
            exact le_trans (oneIf_true hw).symm.le
              (single_le_sum (f := fun a => oneIf (U (p*z+u a))) (fun _ _ => oneIf_nonneg _)
                (mem_range.mpr hc))
          · rw [oneIf_false hb]
            exact sum_nonneg fun _ _ => oneIf_nonneg _
      have hsum := sum_le_sum (s := range m) fun z _ => hs z
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at hsum
      dsimp only [vol,avg,wt]
      rw [sum_lift hp u hu hU,Nat.cast_mul]
      field_simp
      linarith

  have covers_zero {p d : ℕ} (hd : d.Coprime p)
      {U : ℕ → Prop} (hw : covers U d)
      {u : ℕ → ℕ} (hu : ∀ c, d ∣ u c) :
      covers (fun z => ∀ c < p, U (p*z+u c)) d := by
    obtain ⟨a,ha⟩ := hw
    obtain ⟨v,hv,h0⟩ := Nat.chineseRemainder hd a 0
    obtain ⟨t,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h0
    refine ⟨t,?_⟩
    intro z hz c _
    apply ha
    exact ((hz.mul_left p).add (Nat.modEq_zero_iff_dvd.mpr (hu c))).trans hv

  have covers_div {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
      {U : ℕ → Prop} (hw : covers U (p*d))
      {u : ℕ → ℕ} (hu : ∀ c < p, u c ≡ c [MOD p]) :
      covers (fun z => ∃ c < p, U (p*z+u c)) d := by
    obtain ⟨a,ha⟩ := hw
    let c := a % p
    have hc := Nat.mod_lt a hp
    have he : u c % p = c := Eq.trans (hu _ hc) (Nat.mod_eq_of_lt hc)
    let b := a/p + (d-1)*(u c/p)
    refine ⟨b,?_⟩
    intro z hz
    refine ⟨c,hc,ha _ (((hz.mul_left' p).add_right (u c)).trans ?_)⟩
    have h1 : p * (u c/p) + c = u c := by simpa only [he] using Nat.div_add_mod (u c) p
    have h2 : p * (a/p) + c = a := Nat.div_add_mod a p
    have h3 : p*b+u c = p*d*(u c/p)+a := by
      unfold b
      rw [mul_add,add_assoc]
      have h4 : p * ((d-1) * (u c / p)) + u c = p*d*(u c/p)+c := by
        calc
          _ = p * ((d-1) * (u c / p)) + (p*(u c/p)+c) := by rw [h1]
          _ = p*((d-1)+1)*(u c/p)+c := by ring
          _ = _ := by rw [Nat.sub_add_cancel hd]
      rw [h4,← add_assoc,add_comm (p*(a/p)),add_assoc,h2]
    rw [h3]
    exact Nat.ModEq.modulus_mul_add

  have compress {L : ℕ} (hL : 0 < L) (M X : ℕ) (U : ℕ → Prop)
      (hU : cyclic L U) (D : Finset ℕ) (hs : D ⊆ rough M X)
      (hd : ∀ d ∈ D, d ∣ L) (hc : ∀ d ∈ D, covers U d) :
      ∑ d ∈ D, wt d ≤ vol L U * Rmass M X := by
    induction L using Nat.strong_induction_on generalizing M X U D with
    | h L ih =>
      by_cases hD : D.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hD,sum_empty]
        exact mul_nonneg (vol_nonneg _ _) (mass_nn _ _)
      by_cases h1 : 1 ∈ D
      · obtain ⟨a,ha⟩ := hc 1 h1
        have hall (x : ℕ) : oneIf (U x) = 1 :=
          oneIf_true (ha x (by unfold Nat.ModEq; rw [Nat.mod_one,Nat.mod_one]))
        dsimp only [vol]
        simp_rw [hall]
        rw [avg_const L hL,one_mul]
        exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt_nn _)
      obtain ⟨b,hb⟩ := hD
      obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by rintro rfl; exact h1 hb)
      have hpm : p.Coprime M := (mem_rough.mp (hs hb)).2.of_dvd_left hpb
      have hpL := dvd_trans hpb (hd b hb)
      obtain ⟨m,rfl⟩ := hpL
      have hm : 0 < m := Nat.pos_of_mul_pos_left hL
      have hlt : m < p*m := by nlinarith [hp.two_le]
      let D₀ := D.filter (fun n => ¬p ∣ n)
      let D₁ := (D.filter (fun n => p ∣ n)).image (fun n => n/p)
      have hcp : p.Coprime (∏ r ∈ D₀, r) :=
        Nat.coprime_prod_right_iff.mpr fun i hi => hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
      let u (c : ℕ) := (Nat.chineseRemainder hcp c 0).val
      have hu (c : ℕ) (_ : c < p) : u c ≡ c [MOD p] := (Nat.chineseRemainder hcp c 0).property.1
      have hu₀ (c : ℕ) : (∏ r ∈ D₀, r) ∣ u c :=
        Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder hcp c 0).property.2
      let A := fun z => ∀ c < p, U (p*z+u c)
      let B := fun z => ∃ c < p, U (p*z+u c)
      obtain ⟨hA,hB,hle,hvol⟩ := project_volume hp.pos hm hU u hu
      have w0 : ∑ r ∈ D₀, wt r ≤ vol m A * Rmass (M*p) X := by
        refine ih m hlt hm (M*p) X A hA D₀ ?_ ?_ ?_
        · intro r hr
          obtain ⟨h,hn⟩ := mem_filter.mp hr
          obtain ⟨ht,hrm⟩ := mem_rough.mp (hs h)
          exact mem_rough.mpr ⟨ht,Nat.coprime_mul_iff_right.mpr
            ⟨hrm,(hp.coprime_iff_not_dvd.mpr hn).symm⟩⟩
        · intro r hr
          obtain ⟨h,hn⟩ := mem_filter.mp hr
          exact (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left (hd r h)
        · intro r hr
          obtain ⟨h,hn⟩ := mem_filter.mp hr
          exact covers_zero (hp.coprime_iff_not_dvd.mpr hn).symm (hc r h)
            (fun c => dvd_trans (dvd_prod_of_mem (fun t => t) hr) (hu₀ c))
      have aux {d : ℕ} (h : d ∈ D₁) : p*d ∈ D ∧ 0 < d := by
        obtain ⟨r,hr,rfl⟩ := mem_image.mp h
        obtain ⟨h,hd⟩ := mem_filter.mp hr
        exact ⟨by rwa [Nat.mul_div_cancel' hd],
          Nat.div_pos (Nat.le_of_dvd (mem_rough.mp (hs h)).1.1 hd) hp.pos⟩
      have w1 : ∑ r ∈ D₁, wt r ≤ vol m B * Rmass M (X/p) := by
        refine ih m hlt hm M (X/p) B hB D₁ ?_ ?_ ?_
        · intro r hr
          obtain ⟨hh,hpos⟩ := aux hr
          obtain ⟨ht,hrm⟩ := mem_rough.mp (hs hh)
          exact mem_rough.mpr ⟨⟨hpos,(Nat.le_div_iff_mul_le hp.pos).mpr
            (by rw [mul_comm]; exact ht.2)⟩,hrm.of_dvd_left (dvd_mul_left _ _)⟩
        · intro r hr
          exact Nat.dvd_of_mul_dvd_mul_left hp.pos (hd _ (aux hr).1)
        · intro r hr
          exact covers_div hp.pos (aux hr).2 (hc _ (aux hr).1) hu
      have hr : Rmass M (X/p) ≤ Rmass M X := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => wt_nn _)
        intro r h
        obtain ⟨⟨h1,h2⟩,h3⟩ := mem_rough.mp h
        exact mem_rough.mpr ⟨⟨h1,h2.trans (Nat.div_le_self X p)⟩,h3⟩
      have hdet : vol m A + wt p * (vol m B - vol m A) ≤ vol (p*m) U := hvol
      rw [split_weight D hp.pos]
      refine (add_le_add w0 (mul_le_mul_of_nonneg_left w1 (wt_nn p))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hdet (mass_nn _ _))
      have hh : 0 ≤ wt p * (vol m B - vol m A) :=
        mul_nonneg (wt_nn p) (sub_nonneg.mpr hle)
      have ht := mul_le_mul_of_nonneg_left hr hh
      rw [rough_split M X hp hpm] at ht ⊢
      linarith
  exact @compress

/- Project away the old prime factors. The projected support is paid for by the increase in density. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma new_classes :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r
    let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let full (D : Finset ℕ) (a : ℕ → ℕ) (x : ℕ) :=
      ∃ q ∈ D, x ≡ a q [MOD q]
    let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))
    let truncD (D : Set ℕ) (N : ℕ) : Finset ℕ := by
      classical
      exact (Icc 1 N).filter (· ∈ D)
    let sieve (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) := full (truncD D N) a
    let density (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :=
      vol N.factorial (sieve D a N)
    let old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) (y : ℕ) := ¬sieve D a N y
    let seen (D : Set ℕ) (a : ℕ → ℕ) (N X B y r : ℕ) : Prop :=
      ∃ d ∈ B.divisors, old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d]
    ∀ (D : Set ℕ) (a : ℕ → ℕ) {N X k : ℕ}
        (_hNX : N ≤ X) (_hk : 0 < k),
        let M := N.factorial
        let B := M^k
        avg B (fun y => ∑ r ∈ rough M X, wt r * oneIf (seen D a N X B y r)) ≤
          (density D a X - density D a N) * Rmass M X := by
  intro wt rough Rmass avg oneIf full vol truncD sieve density old seen
  have mem_rough {M X r : ℕ} : r ∈ rough M X ↔
      (1 ≤ r ∧ r ≤ X) ∧ r.Coprime M := by
    simp only [rough,mem_filter,mem_Icc]

  let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
    ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have avg_mono {L : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ range L, f n ≤ g n) :
      avg L f ≤ avg L g :=
    div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

  have sum_blocks (p m : ℕ) (f : ℕ → ℝ) :
      (∑ x ∈ range (p*m), f x) = ∑ k ∈ range m, ∑ c ∈ range p, f (p*k+c) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

  have vol_extend {L n : ℕ} (hn : 0 < n) (hd : L ∣ n)
      {U : ℕ → Prop} (hu : cyclic L U) : vol n U = vol L U := by
    obtain ⟨v,rfl⟩ := hd
    have hL := Nat.pos_of_mul_pos_left hn
    have hv := Nat.pos_of_mul_pos_right hn
    dsimp only [vol, avg]
    rw [sum_blocks]
    have he (k c : ℕ) : oneIf (U (L*k+c)) = oneIf (U c) :=
      congrArg oneIf (propext (hu _ _ Nat.ModEq.modulus_mul_add))
    simp only [he, sum_const, card_range,nsmul_eq_mul,Nat.cast_mul]
    field_simp

  have cyc_full {D : Finset ℕ} {L : ℕ} (h : ∀ q ∈ D, q ∣ L) (a : ℕ → ℕ) :
      cyclic L (full D a) := by
    intro x y he
    constructor
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).symm.trans ha⟩
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).trans ha⟩

  let covers (U : ℕ → Prop) (r : ℕ) := ∃ a, ∀ n, n ≡ a [MOD r] → U n

  have compress : ∀ {L : ℕ} (_hL : 0 < L) (M X : ℕ) (U : ℕ → Prop)
      (_hU : cyclic L U) (D : Finset ℕ) (_hs : D ⊆ rough M X)
      (_hd : ∀ d ∈ D, d ∣ L) (_hc : ∀ d ∈ D, covers U d),
      ∑ d ∈ D, wt d ≤ vol L U * Rmass M X := @restricted_comparison

  have mem_trunc {q N : ℕ} {D : Set ℕ} :
      q ∈ truncD D N ↔ (1 ≤ q ∧ q ≤ N) ∧ q ∈ D := by
    classical
    simp only [truncD,mem_filter,mem_Icc]

  have sieve_cyc (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (sieve D a N) :=
    cyc_full (fun _ hq => Nat.dvd_factorial (mem_trunc.mp hq).1.1 (mem_trunc.mp hq).1.2) a

  have sieve_mono (D : Set ℕ) (a : ℕ → ℕ) {N X : ℕ} (hNX : N ≤ X) (x : ℕ) :
      sieve D a N x → sieve D a X x := by
    rintro ⟨q,hq,he⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_trunc.mp hq
    exact ⟨q,mem_trunc.mpr ⟨⟨h1,h2.trans hNX⟩,h3⟩,he⟩

  have avg_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      avg L (fun n => c * f n) = c * avg L f := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]

  have avg_blocks (B L : ℕ) (U : ℕ → Prop) :
      avg B (fun y => vol L (fun z => U (B*z+y))) = vol (B*L) U := by
    unfold vol avg
    rw [← sum_div, sum_comm, sum_blocks, Nat.cast_mul]
    rw [div_div, mul_comm (L : ℝ)]

  have vol_diff {L : ℕ} {U V : ℕ → Prop} (h : ∀ x, U x → V x) :
      vol L (fun x => V x ∧ ¬ U x) = vol L V - vol L U := by
    have he (x : ℕ) : oneIf (V x ∧ ¬ U x) = oneIf (V x) - oneIf (U x) := by
      by_cases hu : U x
      · rw [oneIf_false (fun hh => hh.2 hu), oneIf_true (h _ hu), oneIf_true hu, sub_self]
      · rw [oneIf_false hu,sub_zero]; exact congrArg oneIf (propext (and_iff_left hu))
    unfold vol avg
    simp only [he,sum_sub_distrib,sub_div]

  have cyc_old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (old D a N) :=
    fun x y h => not_congr (sieve_cyc D a N x y h)

  let slice (D : Set ℕ) (a : ℕ → ℕ) (N X B y z : ℕ) :=
    sieve D a X (B*z+y) ∧ old D a N (B*z+y)

  have slice_cyclic (D : Set ℕ) (a : ℕ → ℕ) {N X : ℕ} (hNX : N ≤ X) (B y : ℕ) :
      cyclic X.factorial (slice D a N X B y) := by
    intro z z' h
    have hz := (h.mul_left B).add_right y
    exact and_congr (sieve_cyc D a X _ _ hz)
      (cyc_old D a N _ _ (hz.of_dvd (Nat.factorial_dvd_factorial hNX)))

  have slice_cover (D : Set ℕ) (a : ℕ → ℕ) (N X B y r : ℕ)
      (hB : N.factorial ∣ B) (hy : y < B) (hr : r.Coprime B)
      (hs : seen D a N X B y r) : covers (slice D a N X B y) r := by
    obtain ⟨d,hd,ho,hq,hc⟩ := hs
    have hdB := (Nat.mem_divisors.mp hd).1
    obtain ⟨t,ht₁,ht₂⟩ := Nat.chineseRemainder hr.symm y (a (d*r))
    have ht : t % B = y := Eq.trans ht₁ (show y % B = y from Nat.mod_eq_of_lt hy)
    refine ⟨t/B,fun z hz => ?_⟩
    have he : B*z+y ≡ y [MOD B] := Nat.ModEq.modulus_mul_add
    refine ⟨⟨d*r,hq,?_⟩,(cyc_old D a N _ _ (he.of_dvd hB)).mpr ho⟩
    refine (Nat.modEq_and_modEq_iff_modEq_mul (hr.of_dvd_right hdB).symm).mp
      ⟨(he.of_dvd hdB).trans hc,?_⟩
    have hstep := (hz.mul_left B).add_right y
    have ht' : B*(t/B)+y = t := by rw [← ht,Nat.div_add_mod]
    rw [ht'] at hstep
    exact hstep.trans ht₂

  have support_cost (D : Set ℕ) (a : ℕ → ℕ) {N X k : ℕ}
      (hNX : N ≤ X) (hk : 0 < k) :
      let M := N.factorial
      let B := M^k
      avg B (fun y => ∑ r ∈ rough M X, wt r * oneIf (seen D a N X B y r)) ≤
        (density D a X - density D a N) * Rmass M X := by
    classical
    intro M B
    have hM : 0 < M := Nat.factorial_pos _
    have hB : 0 < B := pow_pos hM _
    have hd : M ∣ B := dvd_pow_self M hk.ne'
    let V := fun x => sieve D a X x ∧ old D a N x
    have hj : avg B (fun y => vol X.factorial (slice D a N X B y)) =
        density D a X - density D a N := by
      change avg B (fun y => vol X.factorial (fun z => V (B*z+y))) = _
      rw [avg_blocks B X.factorial V]
      have h1 := Nat.factorial_dvd_factorial hNX
      have h2 := dvd_mul_left X.factorial B
      have h3 := mul_pos hB (Nat.factorial_pos X)
      exact (vol_diff (sieve_mono D a hNX)).trans (congrArg₂ (· - ·)
        (vol_extend h3 h2 (sieve_cyc D a X))
        (vol_extend h3 (dvd_trans h1 h2) (sieve_cyc D a N)))
    rw [← hj,mul_comm,← avg_scale]
    refine avg_mono fun y hy => ?_
    let E := (rough M X).filter (seen D a N X B y)
    have hs : E ⊆ rough M X := filter_subset _ _
    have hL (r : ℕ) (hr : r ∈ E) : r ∣ X.factorial :=
      Nat.dvd_factorial (mem_rough.mp (hs hr)).1.1 (mem_rough.mp (hs hr)).1.2
    have hc (r : ℕ) (hr : r ∈ E) : covers (slice D a N X B y) r :=
      slice_cover D a N X B y r hd (mem_range.mp hy) ((mem_rough.mp (hs hr)).2.pow_right k)
        (mem_filter.mp hr).2
    have h := compress (Nat.factorial_pos X) M X _ (slice_cyclic D a hNX B y) E hs hL hc
    rw [mul_comm (Rmass M X)]
    simpa [E,sum_filter,oneIf] using h
  exact @support_cost

/- The old survivor proportion is a finite gcd-fiber count. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma conditional_volume :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
      ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)
    let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))
    let fiber (M : ℕ) (S : ℕ → Prop) (q a : ℕ) :=
      (M.gcd q : ℝ) * vol M (fun y => S y ∧ y ≡ a [MOD M.gcd q])
    ∀ {B M d : ℕ} (_hB : 0 < B) (_hM : M ∣ B) (_hd : d ∣ B)
        {S : ℕ → Prop} (_hc : cyclic M S) (a : ℕ),
        vol B (fun y => S y ∧ y ≡ a [MOD d]) = fiber M S d a * wt d := by
  intro wt avg oneIf cyclic vol fiber
  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have avg_const (L : ℕ) (hL : 0 < L) (c : ℝ) : avg L (fun _ => c) = c := by
    simp [avg,nsmul_eq_mul, mul_comm, hL.ne']

  have sum_blocks (p m : ℕ) (f : ℕ → ℝ) :
      (∑ x ∈ range (p*m), f x) = ∑ k ∈ range m, ∑ c ∈ range p, f (p*k+c) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

  have vol_extend {L n : ℕ} (hn : 0 < n) (hd : L ∣ n)
      {U : ℕ → Prop} (hu : cyclic L U) : vol n U = vol L U := by
    obtain ⟨v,rfl⟩ := hd
    have hL := Nat.pos_of_mul_pos_left hn
    have hv := Nat.pos_of_mul_pos_right hn
    dsimp only [vol, avg]
    rw [sum_blocks]
    have he (k c : ℕ) : oneIf (U (L*k+c)) = oneIf (U c) :=
      congrArg oneIf (propext (hu _ _ Nat.ModEq.modulus_mul_add))
    simp only [he, sum_const, card_range,nsmul_eq_mul,Nat.cast_mul]
    field_simp

  have avg_sum {ι : Type} (s : Finset ι) (L : ℕ) (f : ι → ℕ → ℝ) :
      avg L (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, avg L (f i) := by
    unfold avg
    rw [sum_comm,sum_div]

  have avg_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      avg L (fun n => c * f n) = c * avg L f := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]

  have sum_residue {m : ℕ} (hm : 0 < m) (x : ℕ) (f : ℕ → ℝ) :
      (∑ a ∈ range m, f a * oneIf (x ≡ a [MOD m])) = f (x % m) := by
    rw [sum_eq_single_of_mem (x % m) (mem_range.mpr (Nat.mod_lt _ hm))]
    · rw [oneIf_true (Nat.mod_modEq x m).symm, mul_one]
    · intro a ha hn
      have hu : ¬ x ≡ a [MOD m] :=
        fun h => hn ((Nat.mod_modEq x m).trans h |>.eq_of_lt_of_lt
          (Nat.mod_lt _ hm) (mem_range.mp ha)).symm
      rw [oneIf_false hu,mul_zero]

  have class_vol {B d : ℕ} (hB : 0 < B) (hd : d ∣ B) (a : ℕ) :
      vol B (fun y => y ≡ a [MOD d]) = wt d := by
    have hc : cyclic d (fun y => y ≡ a [MOD d]) := by
      intro x y h
      exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩
    rw [vol_extend hB hd hc]
    have hp := Nat.pos_of_dvd_of_pos hd hB
    unfold vol avg wt
    rw [sum_eq_single_of_mem (a % d) (mem_range.mpr (Nat.mod_lt _ hp))]
    · rw [oneIf_true (Nat.mod_modEq a d),one_div]
    · intro y hy hn
      exact oneIf_false (fun h => hn ((h.trans (Nat.mod_modEq _ _).symm).eq_of_lt_of_lt
        (mem_range.mp hy) (Nat.mod_lt _ hp)))

  have join_mod {x y d e : ℕ} (hd : x ≡ y [MOD d]) (he : x ≡ y [MOD e]) :
      x ≡ y [MOD d.lcm e] :=
    Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp hd))
        (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp he))))

  have joint_vol {B d e : ℕ} (hB : 0 < B) (hd : d ∣ B) (he : e ∣ B) (a b : ℕ) :
      vol B (fun y => y ≡ a [MOD d] ∧ y ≡ b [MOD e]) =
        oneIf (a ≡ b [MOD d.gcd e]) * (d.gcd e : ℝ) * wt d * wt e := by
    have hd' := Nat.pos_of_dvd_of_pos hd hB
    have he' := Nat.pos_of_dvd_of_pos he hB
    by_cases hab : a ≡ b [MOD d.gcd e]
    · obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder' hab
      have hu : (fun y => y ≡ a [MOD d] ∧ y ≡ b [MOD e]) = (fun y => y ≡ t [MOD d.lcm e]) := by
        ext y
        exact ⟨fun h => join_mod (h.1.trans ht.symm) (h.2.trans ht'.symm),
          fun h => ⟨(h.of_dvd (Nat.dvd_lcm_left d e)).trans ht,
            (h.of_dvd (Nat.dvd_lcm_right d e)).trans ht'⟩⟩
      rw [hu,class_vol hB (Nat.lcm_dvd hd he),oneIf_true hab,one_mul]
      have hl := Nat.lcm_pos hd' he'
      have heq : (d.gcd e : ℝ) * d.lcm e = (d : ℝ) * e := by exact_mod_cast Nat.gcd_mul_lcm d e
      unfold wt
      field_simp
      nlinarith
    · have hz (y : ℕ) : oneIf (y ≡ a [MOD d] ∧ y ≡ b [MOD e]) = 0 := by
        refine oneIf_false (fun h => hab ?_)
        exact (h.1.of_dvd (Nat.gcd_dvd_left d e)).symm.trans
          (h.2.of_dvd (Nat.gcd_dvd_right d e))
      unfold vol
      simp only [hz,avg_const B hB,oneIf_false hab,zero_mul]

  have conditional {B M d : ℕ} (hB : 0 < B) (hM : M ∣ B) (hd : d ∣ B)
      {S : ℕ → Prop} (hc : cyclic M S) (a : ℕ) :
      vol B (fun y => S y ∧ y ≡ a [MOD d]) = fiber M S d a * wt d := by
    have hp := Nat.pos_of_dvd_of_pos hM hB
    have hh (y : ℕ) : oneIf (S y ∧ y ≡ a [MOD d]) =
        ∑ b ∈ range M, oneIf (S b) * oneIf (y ≡ b [MOD M] ∧ y ≡ a [MOD d]) := by
      by_cases hy : y ≡ a [MOD d]
      · simp only [hy,and_true]
        rw [sum_residue hp y (fun b => oneIf (S b))]
        exact congrArg oneIf (propext (hc _ _ (Nat.mod_modEq y M).symm))
      · simp only [hy,and_false,oneIf_false not_false,mul_zero,sum_const_zero]
    have hi (b : ℕ) : oneIf (S b ∧ b ≡ a [MOD M.gcd d]) =
        oneIf (S b) * oneIf (b ≡ a [MOD M.gcd d]) := by
      by_cases hb : S b
      · rw [oneIf_true hb,one_mul,show (S b ∧ b ≡ a [MOD M.gcd d]) =
          (b ≡ a [MOD M.gcd d]) from propext (and_iff_right hb)]
      · rw [oneIf_false (fun h => hb h.1),oneIf_false hb,zero_mul]
    unfold vol
    simp_rw [hh]
    rw [avg_sum (range M) B
      (fun b y => oneIf (S b) * oneIf (y ≡ b [MOD M] ∧ y ≡ a [MOD d]))]
    have hj (b : ℕ) : avg B (fun y => oneIf (S b) * oneIf (y ≡ b [MOD M] ∧ y ≡ a [MOD d])) =
        oneIf (S b) * (oneIf (b ≡ a [MOD M.gcd d]) * (M.gcd d : ℝ) * wt M * wt d) :=
      (avg_scale B _ _).trans (congrArg (oneIf (S b) * ·) (joint_vol hB hM hd b a))
    unfold fiber vol avg
    simp only [hi,div_eq_mul_inv,mul_sum,sum_mul,wt]
    apply sum_congr rfl
    intro b _
    have h := hj b
    unfold avg wt at h
    rw [div_eq_mul_inv] at h
    rw [← sum_mul]
    exact h.trans (by ring)
  exact @conditional

/- Two distribution estimates for endpoints within one unit of an irrational line. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma rotation_bounds :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let harm (X : ℕ) := ∑ x ∈ Icc 1 X, wt x
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let weighted (A : ℕ → Prop) (X : ℕ) := ∑ q ∈ Icc 1 X, wt q * oneIf (A q)
    let linear_tube (D : Set ℕ) (a : ℕ → ℕ) (α c : ℝ) :=
      ∀ q ∈ D, |α*(q:ℝ)+c - (a q : ℝ)| ≤ 1
    let at_pair (D : Set ℕ) (a : ℕ → ℕ) (M t u q : ℕ) :=
      q ∈ D ∧ q % M = t ∧ a q % M = u
    let aligned (D : Set ℕ) (a : ℕ → ℕ) (d e r : ℕ) :=
      d*r ∈ D ∧ e*r ∈ D ∧ a (d*r) ≡ a (e*r) [MOD d.gcd e]
    let regular (D : Set ℕ) (a : ℕ → ℕ) (C : ℝ) : Prop :=
      (∀ M : ℕ, 0 < M → ∀ t u, ∀ᶠ X : ℕ in atTop,
        (M:ℝ)*M * weighted (at_pair D a M t u) X ≤ C * harm X) ∧
      (∀ M : ℕ, 0 < M → ∀ d e : ℕ, 0 < d → 0 < e → d ≠ e → ∀ᶠ X : ℕ in atTop,
        (d.gcd e:ℝ) * (∑ r ∈ rough M X, wt r * oneIf (aligned D a d e r)) ≤ C * Rmass M X)
    ∀ {α c : ℝ} (_ha : Irrational α) {D : Set ℕ} {a : ℕ → ℕ}
        (_hd : linear_tube D a α c),
        regular D a 20 := by
  intro wt harm rough Rmass oneIf weighted linear_tube at_pair aligned regular
  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have wt_mul (i j : ℕ) : wt (i*j) = wt i * wt j := by
    simp [wt,mul_comm]

  have wt_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : wt j ≤ wt i := by
    unfold wt
    exact inv_anti₀ (by positivity) (by exact_mod_cast h)

  have mass_nn (M X : ℕ) : 0 ≤ Rmass M X :=
    sum_nonneg fun _ _ => wt_nn _

  have mem_rough {M X r : ℕ} : r ∈ rough M X ↔
      (1 ≤ r ∧ r ≤ X) ∧ r.Coprime M := by
    simp only [rough,mem_filter,mem_Icc]

  let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
    ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_le (P : Prop) : oneIf P ≤ 1 := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have oneIf_mono {P Q : Prop} (h : P → Q) : oneIf P ≤ oneIf Q := by
    by_cases hp : P
    · rw [oneIf_true hp,oneIf_true (h hp)]
    · rw [oneIf_false hp]
      exact oneIf_nonneg _

  have harmonic_id (X : ℕ) : harm X = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [harm,wt]

  have harm_nn (X : ℕ) : 0 ≤ harm X :=
    sum_nonneg fun _ _ => wt_nn _

  have log_harm {X : ℕ} (hX : 0 < X) : Real.log X ≤ harm X := by
    rw [harmonic_id]
    exact (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ X)).trans
      (log_add_one_le_harmonic X)

  have log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

  have harm_top : Tendsto harm atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_gt_atTop 0] using fun _ h => log_harm h)
      log_top

  have transport {ι κ : Type} {s : Finset ι} {t : Finset κ} (f : ι → ℝ) (g : κ → ℝ)
      (j : ι → κ) (hg : ∀ x ∈ t, 0 ≤ g x) (hm : ∀ x ∈ s, j x ∈ t)
      (hi : Set.InjOn j ↑s) (hl : ∀ x ∈ s, f x ≤ g (j x)) :
      ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
    classical
    have hs : s.image j ⊆ t := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hm x hx
    have h := sum_le_sum_of_subset_of_nonneg (f := g) hs (fun y hy _ => hg y hy)
    rw [sum_image hi] at h
    exact (sum_le_sum hl).trans h

  have rough_top {M : ℕ} (hM : 0 < M) :
      Tendsto (Rmass M) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    obtain ⟨K,hK⟩ := (harm_top.eventually (eventually_ge_atTop (b*(M+1 : ℕ)))).exists
    filter_upwards [eventually_ge_atTop (M*K+1)] with X hX
    have hl : wt (M+1) * harm K ≤ Rmass M X := by
      unfold harm Rmass
      rw [mul_sum]
      refine transport _ _ (fun n => M*n+1) (fun _ _ => wt_nn _) ?_ ?_ ?_
      · intro n hn
        have hc : (M*n+1).Coprime (M*n) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
        exact mem_rough.mpr ⟨⟨Nat.succ_pos _,(Nat.succ_le_succ
          (Nat.mul_le_mul_left M (mem_Icc.mp hn).2)).trans hX⟩,hc.of_dvd_right (dvd_mul_right _ _)⟩
      · intro i _ j _ he
        exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel he)
      · intro n hn
        rw [← wt_mul]
        exact wt_anti (Nat.succ_pos _) (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left (mem_Icc.mp hn).1 _)
    apply le_trans _ hl
    have hpos : (0 : ℝ) < ((M+1 : ℕ) : ℝ) := by positivity
    rw [show wt (M+1) * harm K = harm K / ((M+1 : ℕ) : ℝ) by rw [div_eq_inv_mul]]
    exact (le_div_iff₀ hpos).mpr hK

  have weighted_nn (A : ℕ → Prop) (X : ℕ) : 0 ≤ weighted A X :=
    sum_nonneg fun _ _ => mul_nonneg (wt_nn _) (oneIf_nonneg _)

  have weighted_true (X : ℕ) : weighted (fun _ => True) X = harm X := by
    simp only [weighted,harm,oneIf_true trivial,mul_one]

  have weighted_rough (M X : ℕ) (P : ℕ → Prop) :
      weighted (fun r => r.Coprime M ∧ P r) X =
        ∑ r ∈ rough M X, wt r * oneIf (P r) := by
    unfold weighted rough
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    split
    · rename_i h
      exact congrArg (wt r * ·) (congrArg oneIf (propext (and_iff_right h)))
    · rename_i h
      rw [oneIf_false (fun h' => h h'.1),mul_zero]

  have weight_coprime (M : ℕ) : weighted (fun r => r.Coprime M) = Rmass M := by
    funext X
    simpa only [and_true,oneIf_true trivial,mul_one,Rmass] using weighted_rough M X (fun _ => True)

  have shift_weight (A : ℕ → Prop) (X s : ℕ) :
      weighted A X ≤ harm s + weighted (fun n => A (n+s)) X := by
    unfold weighted
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) (fun n => n ≤ s)]
    apply add_le_add
    · have hs : (Icc 1 X).filter (fun n => n ≤ s) ⊆ Icc 1 s := by
        intro n hn
        obtain ⟨h,h'⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,h'⟩
      exact (sum_le_sum (fun n _ => mul_le_of_le_one_right (wt_nn n) (oneIf_le _))).trans
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt_nn _))
    · refine transport _ _ (· - s) (fun _ _ => mul_nonneg (wt_nn _) (oneIf_nonneg _)) ?_ ?_ ?_
      · intro n hn
        obtain ⟨h,h'⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨by omega,(Nat.sub_le n s).trans (mem_Icc.mp h).2⟩
      · intro i hi j hj he
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        change i-s = j-s at he
        omega
      · intro n hn
        have hn' := (mem_filter.mp hn).2
        dsimp only
        rw [Nat.sub_add_cancel (by omega : s ≤ n)]
        exact mul_le_mul_of_nonneg_right (wt_anti (by omega) (Nat.sub_le n s)) (oneIf_nonneg _)

  have spaced_weight (A B : ℕ → Prop) {K : ℕ} (_hK : 0 < K) (s : ℕ)
      (hold : ∀ n j, j < K → A (n+j*s) → B n)
      (hsep : ∀ n i j, i < j → j < K → A (n+i*s) → ¬ A (n+j*s)) (X : ℕ) :
      (K : ℝ) * weighted A X ≤ (K : ℝ) * harm (K*s) + weighted B X := by
    classical
    have hrow (n : ℕ) : (∑ j ∈ range K, oneIf (A (n+j*s))) ≤ oneIf (B n) := by
      by_cases hv : ∃ j < K, A (n+j*s)
      · obtain ⟨j,hj,ha⟩ := hv
        rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
        · exact oneIf_mono (hold n j hj)
        · intro i hi hn
          rcases lt_or_gt_of_ne hn with h|h
          · exact oneIf_false (fun hi' => hsep n i j h hj hi' ha)
          · exact oneIf_false (hsep n j i h (mem_range.mp hi) ha)
      · have hz (j : ℕ) (hj : j ∈ range K) : oneIf (A (n+j*s)) = 0 :=
          oneIf_false (fun ha => hv ⟨j,mem_range.mp hj,ha⟩)
        rw [sum_eq_zero hz]
        exact oneIf_nonneg _
    have hcol (j : ℕ) (hj : j ∈ range K) :
        weighted A X ≤ harm (K*s) + weighted (fun n => A (n+j*s)) X := by
      refine (shift_weight A X (j*s)).trans (add_le_add_left ?_ _)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
        (Nat.mul_le_mul_right s (mem_range.mp hj).le)) (fun _ _ _ => wt_nn _)
    have hh := sum_le_sum hcol
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul] at hh
    refine hh.trans (add_le_add_right ?_ _)
    unfold weighted
    rw [sum_comm]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow n) (wt_nn n)

  have residue_weight {M : ℕ} (hM : 0 < M) (t X : ℕ) :
      (M : ℝ) * weighted (fun q => q % M = t) X ≤ (M : ℝ) * harm M + harm X := by
    have hs := spaced_weight (fun q => q % M = t) (fun _ => True) hM 1
      (fun _ _ _ _ => trivial) (by
        intro n i j hij hj hi hj'
        simp only [mul_one] at hi hj'
        have h : n+i ≡ n+j [MOD M] := Eq.trans hi (Eq.symm hj')
        exact hij.ne ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) h).eq_of_lt_of_lt
          (hij.trans hj) hj)) X
    rwa [mul_one,weighted_true] at hs

  have rot_step {α : ℝ} (ha : Irrational α) {M L : ℕ} (hm : 0 < M) (hl : 0 < L) :
      ∃ s : ℕ, L ∣ s ∧ ∃ b : ℤ, 5 < |α*s - (M:ℝ)*b| ∧ |α*s - (M:ℝ)*b| < 6 := by
    have hd := dense_addSubgroupClosure_pair_iff.mpr ((ha.mul_natCast hl.ne').div_natCast hm.ne')
    obtain ⟨x,hx,hx'⟩ := hd.exists_between (show (5:ℝ) < 6 by norm_num)
    change x ∈ AddSubgroup.closure _ at hx
    rw [Set.insert_eq,AddSubgroup.closure_union,← AddSubgroup.zmultiples_eq_closure,
      ← AddSubgroup.zmultiples_eq_closure,AddSubgroup.mem_sup] at hx
    obtain ⟨y,hy,z,hz,hx⟩ := hx
    obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    rw [zsmul_eq_mul,zsmul_eq_mul] at hx
    obtain ⟨h1,h2⟩ := hx'
    by_cases hi : 0 ≤ i
    · refine ⟨L*i.toNat,dvd_mul_right _ _, -j,?_⟩
      have hh : α * ↑(L*i.toNat) - (M:ℝ)*↑(-j) = x := by
        rw [Nat.cast_mul,show (i.toNat:ℝ) = (i:ℝ) by exact_mod_cast Int.toNat_of_nonneg hi,Int.cast_neg]
        linarith
      rw [hh,abs_of_pos (by linarith : 0 < x)]
      exact ⟨h1,h2⟩
    · refine ⟨L*(-i).toNat,dvd_mul_right _ _, j,?_⟩
      have hh : α * ↑(L*(-i).toNat) - (M:ℝ)*↑j = -x := by
        rw [Nat.cast_mul, show ((-i).toNat:ℝ) = ((-i:ℤ):ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -i),Int.cast_neg]
        linarith
      rw [hh,abs_neg,abs_of_pos (by linarith : 0 < x)]
      exact ⟨h1,h2⟩

  let near_line (α c : ℝ) (M : ℕ) (n : ℕ) :=
    ∃ z : ℤ, |α*n+c - (M : ℝ)*z| ≤ 2

  have rot_separate {α c : ℝ} {M s : ℕ} {b : ℤ}
      (h1 : 5 < |α*s - (M:ℝ)*b|) (h2 : |α*s - (M:ℝ)*b| < 6)
      (n i j : ℕ) (hi : i < j) (hj : j < (M+9)/10)
      (hx : near_line α c M (n+i*s)) (hy : near_line α c M (n+j*s)) : False := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    let u := α*s - (M:ℝ)*b
    let v := j-i
    let w := y-x-(v:ℤ)*b
    have hv : 1 ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v from Nat.sub_pos_of_lt hi)
    have hv' : 10 * (v : ℝ) < M := by exact_mod_cast (show 10*v < M by unfold v; omega)
    have hdiff : |(v:ℝ)*u - (M:ℝ)*w| ≤ 4 := by
      have he : (v:ℝ)*u - (M:ℝ)*w =
          (α*↑(n+j*s)+c - (M:ℝ)*y) - (α*↑(n+i*s)+c - (M:ℝ)*x) := by
        unfold u w v
        push_cast [Nat.cast_sub hi.le]
        ring
      rw [he]
      exact (abs_sub _ _).trans (by linarith)
    have hu : 4 < |(v:ℝ)*u| ∧ |(v:ℝ)*u| + 4 < M := by
      rw [abs_mul,abs_of_pos (by linarith : 0 < (v:ℝ))]
      change 5 < |u| at h1
      change |u| < 6 at h2
      constructor <;> nlinarith
    by_cases hw : w = 0
    · rw [hw,Int.cast_zero,mul_zero,sub_zero] at hdiff
      exact (not_lt.mpr hdiff) hu.1
    · have hb : (1 : ℝ) ≤ |(w:ℝ)| := by
        have : 1 ≤ |w| := Int.add_one_le_iff.mpr (abs_pos.mpr hw)
        exact_mod_cast this
      have hvw : (M:ℝ) ≤ |(M:ℝ)*w| := by
        rw [abs_mul,Nat.abs_cast]
        exact le_mul_of_one_le_right (by positivity) hb
      have htt := abs_sub ((v:ℝ)*u) ((v:ℝ)*u - (M:ℝ)*w)
      rw [sub_sub_cancel] at htt
      linarith [hu.2]

  have rot_cost {α c : ℝ} (ha : Irrational α) {M L : ℕ} (hm : 0 < M) (hl : 0 < L)
      (A P : ℕ → Prop) (hp : cyclic L P)
      (hs : ∀ n, A n → P n ∧ near_line α c M n) :
      ∃ E : ℝ, ∀ X, (M:ℝ) * weighted A X ≤ E + 10 * weighted P X := by
    obtain ⟨s,hsL,b,h1,h2⟩ := rot_step ha hm hl
    let K := (M+9)/10
    have hk : 0 < K := by unfold K; omega
    have hk' : (M : ℝ) ≤ 10 * K := by exact_mod_cast (show M ≤ 10*K by unfold K; omega)
    refine ⟨10 * (K:ℝ) * harm (K*s), fun X => ?_⟩
    have hold (n j : ℕ) (_ : j < K) (hAj : A (n+j*s)) : P n := by
      have hz : j*s ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hsL _)
      have ht := hz.add_left n
      rw [add_zero] at ht
      exact (hp _ _ ht).mp (hs _ hAj).1
    have here := spaced_weight A P hk s hold (fun n i j hi hj hAi hAj =>
      rot_separate h1 h2 n i j hi hj (hs _ hAi).2 (hs _ hAj).2) X
    linarith [mul_le_mul_of_nonneg_right hk' (weighted_nn A X)]

  have rot_joint {α c : ℝ} (ha : Irrational α) {D : Set ℕ} {a : ℕ → ℕ}
      (hd : linear_tube D a α c) {M : ℕ} (hm : 0 < M) (t u : ℕ) :
      ∀ᶠ X : ℕ in atTop, (M:ℝ) * M * weighted (at_pair D a M t u) X ≤ 20 * harm X := by
    let P := fun q : ℕ => q % M = t
    have hp : cyclic M P := by
      intro x y h
      unfold P
      rw [show x % M = y % M from h]
    have hs (n : ℕ) (hn : at_pair D a M t u n) : P n ∧ near_line α (c-u) M n := by
      refine ⟨hn.2.1,↑(a n / M),?_⟩
      have h0 : M * (a n / M) + u = a n := by rw [← hn.2.2,Nat.div_add_mod]
      have h1 : (M:ℝ) * ↑(a n / M) + u = a n := by exact_mod_cast h0
      rw [Int.cast_natCast,show α*n+(c-u) - (M:ℝ)*↑(a n / M) =
          α*n+c - (a n:ℝ) by linarith]
      exact (hd n hn.1).trans (by norm_num)
    obtain ⟨E,hE⟩ := rot_cost ha hm hm _ P hp hs
    filter_upwards [harm_top.eventually (eventually_ge_atTop
      ((M:ℝ)*E + 10*(M:ℝ)*harm M))] with X hX
    have ht : (M:ℝ)*weighted P X ≤ (M:ℝ)*harm M + harm X := residue_weight hm t X
    linarith [mul_le_mul_of_nonneg_left (hE X) (Nat.cast_nonneg M : (0:ℝ) ≤ M),harm_nn X]

  have rot_align {α c : ℝ} (ha : Irrational α) {D : Set ℕ} {a : ℕ → ℕ}
      (hd : linear_tube D a α c) {M d e : ℕ} (hm : 0 < M) (hd' : 0 < d) (hne : d ≠ e) :
      ∀ᶠ X : ℕ in atTop, (d.gcd e:ℝ) *
        (∑ r ∈ rough M X, wt r * oneIf (aligned D a d e r)) ≤ 20 * Rmass M X := by
    let g := d.gcd e
    let β := α * (((d:ℤ) - e : ℤ) : ℝ)
    have hb : Irrational β := ha.mul_intCast (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd'
    let P := fun r : ℕ => r.Coprime M
    have hp : cyclic M P := by
      intro x y h
      unfold P Nat.Coprime
      rw [h.gcd_eq]
    have hs (r : ℕ) (hr : P r ∧ aligned D a d e r) : P r ∧ near_line β 0 g r := by
      obtain ⟨hpr,h₁,h₂,h₃⟩ := hr
      obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h₃.symm
      refine ⟨hpr,k,?_⟩
      have h0 : (a (d*r):ℝ) - a (e*r) = (g:ℝ) * k := by exact_mod_cast hk
      have h1 : β*r + 0 - (g:ℝ) * k =
          (α*↑(d*r)+c - (a (d*r):ℝ)) - (α*↑(e*r)+c - (a (e*r):ℝ)) := by
        unfold β
        rw [← h0]
        push_cast
        ring
      rw [h1]
      exact (abs_sub _ _).trans (by linarith [hd _ h₁,hd _ h₂])
    obtain ⟨E,hE⟩ := rot_cost hb hg hm _ P hp hs
    filter_upwards [(rough_top hm).eventually (eventually_ge_atTop E)] with X hX
    have hh := hE X
    unfold P at hh
    rw [weighted_rough,weight_coprime] at hh
    change (g:ℝ) * _ ≤ _
    linarith [mass_nn M X]

  have rot_regular {α c : ℝ} (ha : Irrational α) {D : Set ℕ} {a : ℕ → ℕ}
      (hd : linear_tube D a α c) : regular D a 20 :=
    ⟨fun _ hm => rot_joint ha hd hm,fun _ hm _ _ hp _ hn => rot_align ha hd hm hp hn⟩
  exact @rot_regular

/- Few surviving labels can lie in fibers with tiny conditional probability. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma small_fibers :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let harm (X : ℕ) := ∑ x ∈ Icc 1 X, wt x
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r
    let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
      ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)
    let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))
    let fiber (M : ℕ) (S : ℕ → Prop) (q a : ℕ) :=
      (M.gcd q : ℝ) * vol M (fun y => S y ∧ y ≡ a [MOD M.gcd q])
    let weighted (A : ℕ → Prop) (X : ℕ) := ∑ q ∈ Icc 1 X, wt q * oneIf (A q)
    let at_pair (D : Set ℕ) (a : ℕ → ℕ) (M t u q : ℕ) :=
      q ∈ D ∧ q % M = t ∧ a q % M = u
    let aligned (D : Set ℕ) (a : ℕ → ℕ) (d e r : ℕ) :=
      d*r ∈ D ∧ e*r ∈ D ∧ a (d*r) ≡ a (e*r) [MOD d.gcd e]
    let regular (D : Set ℕ) (a : ℕ → ℕ) (C : ℝ) : Prop :=
      (∀ M : ℕ, 0 < M → ∀ t u, ∀ᶠ X : ℕ in atTop,
        (M:ℝ)*M * weighted (at_pair D a M t u) X ≤ C * harm X) ∧
      (∀ M : ℕ, 0 < M → ∀ d e : ℕ, 0 < d → 0 < e → d ≠ e → ∀ᶠ X : ℕ in atTop,
        (d.gcd e:ℝ) * (∑ r ∈ rough M X, wt r * oneIf (aligned D a d e r)) ≤ C * Rmass M X)
    let scarce (M : ℕ) (S : ℕ → Prop) (δ : ℝ) (t u : ℕ) :=
      S u ∧ fiber M S t u < δ
    let low (D : Set ℕ) (a : ℕ → ℕ) (M : ℕ) (S : ℕ → Prop) (δ : ℝ) (q : ℕ) :=
      q ∈ D ∧ scarce M S δ q (a q)
    ∀ {M : ℕ} (_hm : 0 < M) {S : ℕ → Prop} (_hc : cyclic M S)
        {δ : ℝ} (_hδ : 0 < δ) {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (_hC : 0 ≤ C)
        (_hd : regular D a C),
        ∀ᶠ X : ℕ in atTop, weighted (low D a M S δ) X ≤ δ * (C * harm X) := by
  intro wt harm rough Rmass avg oneIf cyclic vol fiber weighted at_pair aligned regular scarce low
  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have oneIf_mono {P Q : Prop} (h : P → Q) : oneIf P ≤ oneIf Q := by
    by_cases hp : P
    · rw [oneIf_true hp,oneIf_true (h hp)]
    · rw [oneIf_false hp]
      exact oneIf_nonneg _

  have sum_residue {m : ℕ} (hm : 0 < m) (x : ℕ) (f : ℕ → ℝ) :
      (∑ a ∈ range m, f a * oneIf (x ≡ a [MOD m])) = f (x % m) := by
    rw [sum_eq_single_of_mem (x % m) (mem_range.mpr (Nat.mod_lt _ hm))]
    · rw [oneIf_true (Nat.mod_modEq x m).symm, mul_one]
    · intro a ha hn
      have hu : ¬ x ≡ a [MOD m] :=
        fun h => hn ((Nat.mod_modEq x m).trans h |>.eq_of_lt_of_lt
          (Nat.mod_lt _ hm) (mem_range.mp ha)).symm
      rw [oneIf_false hu,mul_zero]

  have harm_nn (X : ℕ) : 0 ≤ harm X :=
    sum_nonneg fun _ _ => wt_nn _

  have fiber_eq {M t s u v : ℕ} (S : ℕ → Prop)
      (ht : M.gcd t = M.gcd s) (hu : u ≡ v [MOD M.gcd t]) :
      fiber M S t u = fiber M S s v := by
    have hu' : (fun y => S y ∧ y ≡ u [MOD M.gcd t]) =
        (fun y => S y ∧ y ≡ v [MOD M.gcd t]) := by
      ext y
      exact and_congr_right fun _ => ⟨fun h => h.trans hu,fun h => h.trans hu.symm⟩
    unfold fiber
    rw [hu',ht]

  have scarce_row {M : ℕ} (hm : 0 < M) (S : ℕ → Prop) {δ : ℝ} (hδ : 0 < δ)
      (t : ℕ) : (∑ u ∈ range M, oneIf (scarce M S δ t u)) ≤ δ * M := by
    let g := M.gcd t
    have hg : 0 < g := Nat.gcd_pos_of_pos_left t hm
    let f := fun u i => oneIf (scarce M S δ t u) * oneIf (u ≡ i [MOD g])
    have hrow (u : ℕ) : oneIf (scarce M S δ t u) = ∑ i ∈ range g, f u i :=
      (sum_residue hg u (fun _ => oneIf (scarce M S δ t u))).symm
    have hcol (i : ℕ) (_ : i ∈ range g) :
        (∑ u ∈ range M, f u i) ≤ δ * M / g := by
      by_cases h : fiber M S t i < δ
      · have hj : (∑ u ∈ range M, f u i) ≤ ∑ u ∈ range M, oneIf (S u ∧ u ≡ i [MOD g]) := by
          refine sum_le_sum fun u _ => ?_
          unfold f
          by_cases hu : u ≡ i [MOD g]
          · rw [oneIf_true hu,mul_one]
            exact oneIf_mono (fun hu' => ⟨hu'.1,hu⟩)
          · rw [oneIf_false hu,mul_zero]
            exact oneIf_nonneg _
        refine hj.trans ?_
        change (g:ℝ) * ((∑ u ∈ range M, oneIf (S u ∧ u ≡ i [MOD g])) / M) < δ at h
        rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact h.le
      · have hz (u : ℕ) (_ : u ∈ range M) : f u i = 0 := by
          unfold f
          by_cases hu : u ≡ i [MOD g]
          · rw [oneIf_false (fun h' : scarce M S δ t u => h
              ((fiber_eq (t := t) (s := t) S rfl hu).symm.trans_lt h'.2)),zero_mul]
          · rw [oneIf_false hu,mul_zero]
        rw [sum_eq_zero hz]
        positivity
    simp_rw [hrow]
    rw [sum_comm]
    refine (sum_le_sum hcol).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : (g:ℝ) ≠ 0))

  have scarce_cost {M : ℕ} (hm : 0 < M) {S : ℕ → Prop} (hc : cyclic M S)
      {δ : ℝ} (hδ : 0 < δ) {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
      (hd : regular D a C) :
      ∀ᶠ X : ℕ in atTop, weighted (low D a M S δ) X ≤ δ * (C * harm X) := by
    have hall : ∀ᶠ X : ℕ in atTop, ∀ t ∈ range M, ∀ u ∈ range M,
        (M:ℝ)*M * weighted (at_pair D a M t u) X ≤ C * harm X :=
      (eventually_all_finset _).mpr fun t _ => (eventually_all_finset _).mpr fun u _ =>
        hd.1 M hm t u
    filter_upwards [hall] with X hX
    let b := fun t u => oneIf (scarce M S δ t u)
    let f := fun t u q => b t u * (wt q * oneIf (at_pair D a M t u q))
    have hnn (t u q : ℕ) : 0 ≤ f t u q :=
      mul_nonneg (oneIf_nonneg _) (mul_nonneg (wt_nn _) (oneIf_nonneg _))
    have hb (q : ℕ) (_ : q ∈ Icc 1 X) :
        wt q * oneIf (low D a M S δ q) ≤ ∑ t ∈ range M, ∑ u ∈ range M, f t u q := by
      by_cases hl : low D a M S δ q
      · have h1 : scarce M S δ (q%M) (a q%M) := by
          have he : M.gcd (q%M) = M.gcd q := by rw [Nat.gcd_comm,←Nat.gcd_rec]
          exact ⟨(hc _ _ (Nat.mod_modEq _ _)).mpr hl.2.1,
            (fiber_eq S he ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_left _ _))).trans_lt hl.2.2⟩
        have h2 : at_pair D a M (q%M) (a q%M) q := ⟨hl.1,rfl,rfl⟩
        refine le_trans ?_ (single_le_sum (f := fun t => ∑ u ∈ range M, f t u q)
          (fun _ _ => sum_nonneg fun _ _ => hnn _ _ _) (mem_range.mpr (Nat.mod_lt q hm)))
        refine le_trans ?_ (single_le_sum (f := fun u => f (q%M) u q)
          (fun _ _ => hnn _ _ _) (mem_range.mpr (Nat.mod_lt (a q) hm)))
        unfold f b
        rw [oneIf_true hl,oneIf_true h1,oneIf_true h2,one_mul]
      · rw [oneIf_false hl,mul_zero]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _ _ _
    have h₁ := sum_le_sum hb
    rw [sum_comm] at h₁
    let R := (C * harm X) / ((M:ℝ)*M)
    have hR : 0 ≤ R := div_nonneg (mul_nonneg hC (harm_nn X)) (by positivity)
    have h₂ (t : ℕ) (ht : t ∈ range M) :
        (∑ q ∈ Icc 1 X, ∑ u ∈ range M, f t u q) ≤ δ * M * R := by
      rw [sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (scarce_row hm S hδ t) hR)
      rw [sum_mul]
      refine sum_le_sum fun u hu => ?_
      unfold f b
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (oneIf_nonneg _)
      exact (le_div_iff₀' (by positivity)).mpr (hX t ht u hu)
    refine (h₁.trans (sum_le_sum h₂)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    unfold R
    apply le_of_eq
    field_simp
  exact @scarce_cost

/- Bound the diagonal by single-class volumes and off-diagonal terms by compatibility. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma second_moment :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let harm (X : ℕ) := ∑ x ∈ Icc 1 X, wt x
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r
    let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let full (D : Finset ℕ) (a : ℕ → ℕ) (x : ℕ) :=
      ∃ q ∈ D, x ≡ a q [MOD q]
    let truncD (D : Set ℕ) (N : ℕ) : Finset ℕ := by
      classical
      exact (Icc 1 N).filter (· ∈ D)
    let sieve (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) := full (truncD D N) a
    let old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) (y : ℕ) := ¬sieve D a N y
    let counts (D : Set ℕ) (a : ℕ → ℕ) (N X B r y : ℕ) : ℝ :=
      ∑ d ∈ B.divisors, oneIf (old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d])
    let Tmass (B : ℕ) := ∑ d ∈ B.divisors, wt d
    let weighted (A : ℕ → Prop) (X : ℕ) := ∑ q ∈ Icc 1 X, wt q * oneIf (A q)
    let at_pair (D : Set ℕ) (a : ℕ → ℕ) (M t u q : ℕ) :=
      q ∈ D ∧ q % M = t ∧ a q % M = u
    let aligned (D : Set ℕ) (a : ℕ → ℕ) (d e r : ℕ) :=
      d*r ∈ D ∧ e*r ∈ D ∧ a (d*r) ≡ a (e*r) [MOD d.gcd e]
    let regular (D : Set ℕ) (a : ℕ → ℕ) (C : ℝ) : Prop :=
      (∀ M : ℕ, 0 < M → ∀ t u, ∀ᶠ X : ℕ in atTop,
        (M:ℝ)*M * weighted (at_pair D a M t u) X ≤ C * harm X) ∧
      (∀ M : ℕ, 0 < M → ∀ d e : ℕ, 0 < d → 0 < e → d ≠ e → ∀ᶠ X : ℕ in atTop,
        (d.gcd e:ℝ) * (∑ r ∈ rough M X, wt r * oneIf (aligned D a d e r)) ≤ C * Rmass M X)
    let total (B : ℕ) (E : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
      avg B (fun y => ∑ r ∈ E, wt r * f r y)
    ∀ {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (_hC : 0 ≤ C)
        (_hr : regular D a C) {M B : ℕ} (_hM : 0 < M) (_hB : 0 < B) (N : ℕ),
        ∀ᶠ X : ℕ in atTop, total B (rough M X)
          (fun r y => (counts D a N X B r y)^2) ≤
          (C+1) * (Tmass B)^2 * Rmass M X := by
  intro wt harm rough Rmass avg oneIf full truncD sieve old counts Tmass weighted at_pair aligned regular total
  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have mass_nn (M X : ℕ) : 0 ≤ Rmass M X :=
    sum_nonneg fun _ _ => wt_nn _

  let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
    ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)

  let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_le (P : Prop) : oneIf P ≤ 1 := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have oneIf_mono {P Q : Prop} (h : P → Q) : oneIf P ≤ oneIf Q := by
    by_cases hp : P
    · rw [oneIf_true hp,oneIf_true (h hp)]
    · rw [oneIf_false hp]
      exact oneIf_nonneg _

  have avg_mono {L : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ range L, f n ≤ g n) :
      avg L f ≤ avg L g :=
    div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

  have avg_const (L : ℕ) (hL : 0 < L) (c : ℝ) : avg L (fun _ => c) = c := by
    simp [avg,nsmul_eq_mul, mul_comm, hL.ne']

  have sum_blocks (p m : ℕ) (f : ℕ → ℝ) :
      (∑ x ∈ range (p*m), f x) = ∑ k ∈ range m, ∑ c ∈ range p, f (p*k+c) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

  have vol_extend {L n : ℕ} (hn : 0 < n) (hd : L ∣ n)
      {U : ℕ → Prop} (hu : cyclic L U) : vol n U = vol L U := by
    obtain ⟨v,rfl⟩ := hd
    have hL := Nat.pos_of_mul_pos_left hn
    have hv := Nat.pos_of_mul_pos_right hn
    dsimp only [vol, avg]
    rw [sum_blocks]
    have he (k c : ℕ) : oneIf (U (L*k+c)) = oneIf (U c) :=
      congrArg oneIf (propext (hu _ _ Nat.ModEq.modulus_mul_add))
    simp only [he, sum_const, card_range,nsmul_eq_mul,Nat.cast_mul]
    field_simp

  have mem_trunc {q N : ℕ} {D : Set ℕ} :
      q ∈ truncD D N ↔ (1 ≤ q ∧ q ≤ N) ∧ q ∈ D := by
    classical
    simp only [truncD,mem_filter,mem_Icc]

  have avg_sum {ι : Type} (s : Finset ι) (L : ℕ) (f : ι → ℕ → ℝ) :
      avg L (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, avg L (f i) := by
    unfold avg
    rw [sum_comm,sum_div]

  have avg_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      avg L (fun n => c * f n) = c * avg L f := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]

  have class_vol {B d : ℕ} (hB : 0 < B) (hd : d ∣ B) (a : ℕ) :
      vol B (fun y => y ≡ a [MOD d]) = wt d := by
    have hc : cyclic d (fun y => y ≡ a [MOD d]) := by
      intro x y h
      exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩
    rw [vol_extend hB hd hc]
    have hp := Nat.pos_of_dvd_of_pos hd hB
    unfold vol avg wt
    rw [sum_eq_single_of_mem (a % d) (mem_range.mpr (Nat.mod_lt _ hp))]
    · rw [oneIf_true (Nat.mod_modEq a d),one_div]
    · intro y hy hn
      exact oneIf_false (fun h => hn ((h.trans (Nat.mod_modEq _ _).symm).eq_of_lt_of_lt
        (mem_range.mp hy) (Nat.mod_lt _ hp)))

  have join_mod {x y d e : ℕ} (hd : x ≡ y [MOD d]) (he : x ≡ y [MOD e]) :
      x ≡ y [MOD d.lcm e] :=
    Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp hd))
        (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp he))))

  have joint_vol {B d e : ℕ} (hB : 0 < B) (hd : d ∣ B) (he : e ∣ B) (a b : ℕ) :
      vol B (fun y => y ≡ a [MOD d] ∧ y ≡ b [MOD e]) =
        oneIf (a ≡ b [MOD d.gcd e]) * (d.gcd e : ℝ) * wt d * wt e := by
    have hd' := Nat.pos_of_dvd_of_pos hd hB
    have he' := Nat.pos_of_dvd_of_pos he hB
    by_cases hab : a ≡ b [MOD d.gcd e]
    · obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder' hab
      have hu : (fun y => y ≡ a [MOD d] ∧ y ≡ b [MOD e]) = (fun y => y ≡ t [MOD d.lcm e]) := by
        ext y
        exact ⟨fun h => join_mod (h.1.trans ht.symm) (h.2.trans ht'.symm),
          fun h => ⟨(h.of_dvd (Nat.dvd_lcm_left d e)).trans ht,
            (h.of_dvd (Nat.dvd_lcm_right d e)).trans ht'⟩⟩
      rw [hu,class_vol hB (Nat.lcm_dvd hd he),oneIf_true hab,one_mul]
      have hl := Nat.lcm_pos hd' he'
      have heq : (d.gcd e : ℝ) * d.lcm e = (d : ℝ) * e := by exact_mod_cast Nat.gcd_mul_lcm d e
      unfold wt
      field_simp
      nlinarith
    · have hz (y : ℕ) : oneIf (y ≡ a [MOD d] ∧ y ≡ b [MOD e]) = 0 := by
        refine oneIf_false (fun h => hab ?_)
        exact (h.1.of_dvd (Nat.gcd_dvd_left d e)).symm.trans
          (h.2.of_dvd (Nat.gcd_dvd_right d e))
      unfold vol
      simp only [hz,avg_const B hB,oneIf_false hab,zero_mul]

  have Tmass_one {B : ℕ} (hB : 0 < B) : 1 ≤ Tmass B := by
    have h : 1 ∈ B.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hB.ne'⟩
    exact (show (1 : ℝ) = wt 1 by simp [wt]).trans_le
      (single_le_sum (f := wt) (fun _ _ => wt_nn _) h)

  have total_eval (B : ℕ) (E : Finset ℕ) (f : ℕ → ℕ → ℝ) :
      total B E f = ∑ r ∈ E, wt r * avg B (f r) := by
    unfold total
    rw [avg_sum E B (fun r y => wt r * f r y)]
    exact sum_congr rfl fun r _ => avg_scale B (wt r) (f r)

  have total_sum (B : ℕ) (E F : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      total B E (fun r y => ∑ d ∈ F, f d r y) = ∑ d ∈ F, total B E (f d) := by
    simp only [total_eval,avg_sum,mul_sum]
    rw [sum_comm]

  let chosen (D : Set ℕ) (a : ℕ → ℕ) (N X d r y : ℕ) :=
    oneIf (old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d])

  have chosen_joint {D : Set ℕ} {a : ℕ → ℕ} {N X B d e : ℕ} (hB : 0 < B)
      (hd : d ∣ B) (he : e ∣ B) (r : ℕ) :
      avg B (fun y => chosen D a N X d r y * chosen D a N X e r y) ≤
        oneIf (aligned D a d e r) * (d.gcd e:ℝ) * wt d * wt e := by
    have hn (y : ℕ) : chosen D a N X d r y * chosen D a N X e r y ≤
        oneIf (a (d*r) ≡ a (e*r) [MOD d.gcd e] ∧ y ≡ a (d*r) [MOD d] ∧
          y ≡ a (e*r) [MOD e]) := by
      unfold chosen
      by_cases h₁ : old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d]
      · rw [oneIf_true h₁,one_mul]
        exact oneIf_mono fun h₂ =>
          ⟨(h₁.2.2.of_dvd (Nat.gcd_dvd_left d e)).symm.trans
            (h₂.2.2.of_dvd (Nat.gcd_dvd_right d e)),h₁.2.2,h₂.2.2⟩
      · rw [oneIf_false h₁,zero_mul]
        exact oneIf_nonneg _
    by_cases hh : d*r ∈ truncD D X ∧ e*r ∈ truncD D X
    · have ha : aligned D a d e r ↔ a (d*r) ≡ a (e*r) [MOD d.gcd e] :=
        ⟨fun h => h.2.2,fun h => ⟨(mem_trunc.mp hh.1).2,(mem_trunc.mp hh.2).2,h⟩⟩
      rw [propext ha,← joint_vol hB hd he]
      exact avg_mono fun y _ => (hn y).trans (oneIf_mono fun h => h.2)
    · have hz (y : ℕ) : chosen D a N X d r y * chosen D a N X e r y = 0 := by
        unfold chosen
        by_cases h₁ : d*r ∈ truncD D X
        · rw [oneIf_false (P := old D a N y ∧ e*r ∈ truncD D X ∧ y ≡ a (e*r) [MOD e]) (fun h => hh ⟨h₁,h.2.1⟩),mul_zero]
        · rw [oneIf_false (fun h => h₁ h.2.1),zero_mul]
      simp only [hz,avg_const B hB]
      exact mul_nonneg (mul_nonneg (mul_nonneg (oneIf_nonneg _)
        (Nat.cast_nonneg _)) (wt_nn _)) (wt_nn _)

  have pair_cost {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
      (hr : regular D a C) {M B : ℕ} (hM : 0 < M) (hB : 0 < B) (N : ℕ)
      (d : ℕ) (hd : d ∈ B.divisors) (e : ℕ) (he : e ∈ B.divisors) :
      ∀ᶠ X : ℕ in atTop, total B (rough M X)
        (fun r y => chosen D a N X d r y * chosen D a N X e r y) ≤
        ((if e = d then wt d else 0) + C * wt d * wt e) * Rmass M X := by
    have hd' := (Nat.mem_divisors.mp hd).1
    have he' := (Nat.mem_divisors.mp he).1
    by_cases hde : d = e
    · subst e
      filter_upwards with X
      rw [total_eval,if_pos rfl]
      have hj (r : ℕ) : avg B (fun y => chosen D a N X d r y * chosen D a N X d r y) ≤ wt d := by
        rw [← class_vol hB hd' (a (d*r))]
        refine avg_mono fun y _ => ?_
        exact (mul_le_of_le_one_right (oneIf_nonneg _) (oneIf_le _)).trans
          (oneIf_mono (fun h => h.2.2))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC (wt_nn d)) (wt_nn d))) (mass_nn M X))
      unfold Rmass
      rw [mul_comm,sum_mul]
      exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hj r) (wt_nn r)
    · filter_upwards [hr.2 M hM d e (Nat.pos_of_dvd_of_pos hd' hB)
        (Nat.pos_of_dvd_of_pos he' hB) hde] with X hX
      rw [total_eval,if_neg (Ne.symm hde),zero_add]
      have ht := mul_le_mul_of_nonneg_right hX (mul_nonneg (wt_nn d) (wt_nn e))
      have hh : C * Rmass M X * (wt d * wt e) = C * wt d * wt e * Rmass M X := by ring
      rw [hh,mul_sum,sum_mul] at ht
      refine le_trans ?_ ht
      refine sum_le_sum fun r _ => ?_
      exact (mul_le_mul_of_nonneg_left (chosen_joint hB hd' he' r) (wt_nn r)).trans_eq (by ring)

  have square_cost {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
      (hr : regular D a C) {M B : ℕ} (hM : 0 < M) (hB : 0 < B) (N : ℕ) :
      ∀ᶠ X : ℕ in atTop, total B (rough M X)
        (fun r y => (counts D a N X B r y)^2) ≤
        (C+1) * (Tmass B)^2 * Rmass M X := by
    have hall : ∀ᶠ X : ℕ in atTop, ∀ d ∈ B.divisors, ∀ e ∈ B.divisors,
        total B (rough M X) (fun r y => chosen D a N X d r y * chosen D a N X e r y) ≤
          ((if e = d then wt d else 0) + C * wt d * wt e) * Rmass M X :=
      (eventually_all_finset _).mpr fun d hd => (eventually_all_finset _).mpr fun e he =>
        pair_cost hC hr hM hB N d hd e he
    filter_upwards [hall] with X hX
    let F := B.divisors
    have hsq (r y : ℕ) : (counts D a N X B r y)^2 =
        ∑ d ∈ F, ∑ e ∈ F, chosen D a N X d r y * chosen D a N X e r y := by
      unfold counts chosen F
      rw [sq,sum_mul]
      simp_rw [mul_sum]
    simp_rw [hsq]
    rw [total_sum B _ F (fun d r y => ∑ e ∈ F, chosen D a N X d r y * chosen D a N X e r y)]
    simp_rw [total_sum B _ F]
    refine (sum_le_sum (fun d hd => sum_le_sum (hX d hd))).trans ?_
    have hcol (d : ℕ) (hd : d ∈ F) :
        (∑ e ∈ F, ((if e = d then wt d else 0) + C * wt d * wt e) * Rmass M X) =
          (wt d + C * wt d * Tmass B) * Rmass M X := by
      rw [← sum_mul,sum_add_distrib,sum_ite_eq',if_pos hd,←mul_sum]
    rw [sum_congr rfl hcol,← sum_mul,sum_add_distrib,← sum_mul,← mul_sum]
    apply mul_le_mul_of_nonneg_right _ (mass_nn M X)
    change Tmass B + C * Tmass B * Tmass B ≤ _
    nlinarith [Tmass_one hB]
  exact @square_cost

/- Inject the nonexceptional moduli into pairs of smooth and coprime factors. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma first_moment :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let full (D : Finset ℕ) (a : ℕ → ℕ) (x : ℕ) :=
      ∃ q ∈ D, x ≡ a q [MOD q]
    let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))
    let truncD (D : Set ℕ) (N : ℕ) : Finset ℕ := by
      classical
      exact (Icc 1 N).filter (· ∈ D)
    let sieve (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) := full (truncD D N) a
    let old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) (y : ℕ) := ¬sieve D a N y
    let counts (D : Set ℕ) (a : ℕ → ℕ) (N X B r y : ℕ) : ℝ :=
      ∑ d ∈ B.divisors, oneIf (old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d])
    let fiber (M : ℕ) (S : ℕ → Prop) (q a : ℕ) :=
      (M.gcd q : ℝ) * vol M (fun y => S y ∧ y ≡ a [MOD M.gcd q])
    let exceptional (M k q : ℕ) := ∃ p ∈ Icc 2 M, p^k ∣ q
    let total (B : ℕ) (E : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
      avg B (fun y => ∑ r ∈ E, wt r * f r y)
    let good (D : Set ℕ) (a : ℕ → ℕ) (N X k : ℕ) (δ : ℝ) : Finset ℕ := by
      classical
      exact (truncD D X).filter (fun q =>
        ¬ exceptional N.factorial k q ∧ δ ≤ fiber N.factorial (old D a N) q (a q))
    ∀ (D : Set ℕ) (a : ℕ → ℕ) (N X : ℕ) {k : ℕ} (_hk : 0 < k) (δ : ℝ),
        let M := N.factorial
        let B := M^k
        δ * (∑ q ∈ good D a N X k δ, wt q) ≤ total B (rough M X) (counts D a N X B) := by
  intro wt rough avg oneIf full vol truncD sieve old counts fiber exceptional total good
  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have wt_mul (i j : ℕ) : wt (i*j) = wt i * wt j := by
    simp [wt,mul_comm]

  have mem_rough {M X r : ℕ} : r ∈ rough M X ↔
      (1 ≤ r ∧ r ≤ X) ∧ r.Coprime M := by
    simp only [rough,mem_filter,mem_Icc]

  let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
    ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have cyc_full {D : Finset ℕ} {L : ℕ} (h : ∀ q ∈ D, q ∣ L) (a : ℕ → ℕ) :
      cyclic L (full D a) := by
    intro x y he
    constructor
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).symm.trans ha⟩
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).trans ha⟩

  have mem_trunc {q N : ℕ} {D : Set ℕ} :
      q ∈ truncD D N ↔ (1 ≤ q ∧ q ≤ N) ∧ q ∈ D := by
    classical
    simp only [truncD,mem_filter,mem_Icc]

  have sieve_cyc (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (sieve D a N) :=
    cyc_full (fun _ hq => Nat.dvd_factorial (mem_trunc.mp hq).1.1 (mem_trunc.mp hq).1.2) a

  have avg_sum {ι : Type} (s : Finset ι) (L : ℕ) (f : ι → ℕ → ℝ) :
      avg L (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, avg L (f i) := by
    unfold avg
    rw [sum_comm,sum_div]

  have avg_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      avg L (fun n => c * f n) = c * avg L f := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]

  have cyc_old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (old D a N) :=
    fun x y h => not_congr (sieve_cyc D a N x y h)

  have conditional : ∀ {B M d : ℕ} (_hB : 0 < B) (_hM : M ∣ B) (_hd : d ∣ B)
      {S : ℕ → Prop} (_hc : cyclic M S) (a : ℕ),
      vol B (fun y => S y ∧ y ≡ a [MOD d]) = fiber M S d a * wt d := @conditional_volume

  have transport {ι κ : Type} {s : Finset ι} {t : Finset κ} (f : ι → ℝ) (g : κ → ℝ)
      (j : ι → κ) (hg : ∀ x ∈ t, 0 ≤ g x) (hm : ∀ x ∈ s, j x ∈ t)
      (hi : Set.InjOn j ↑s) (hl : ∀ x ∈ s, f x ≤ g (j x)) :
      ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
    classical
    have hs : s.image j ⊆ t := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hm x hx
    have h := sum_le_sum_of_subset_of_nonneg (f := g) hs (fun y hy _ => hg y hy)
    rw [sum_image hi] at h
    exact (sum_le_sum hl).trans h

  have factor_gate {M k q : ℕ} (hM : 0 < M) (hq : 0 < q)
      (hn : ¬ exceptional M k q) :
      q.gcd (M^k) ∈ (M^k).divisors ∧ (q / q.gcd (M^k)).Coprime M := by
    let B := M^k
    let d := q.gcd B
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hq
    have hdB : d ∣ B := Nat.gcd_dvd_right _ _
    refine ⟨Nat.mem_divisors.mpr ⟨hdB,(pow_pos hM _).ne'⟩,?_⟩
    by_contra h
    obtain ⟨p,hp,hpr,hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hc : p.Coprime (B / d) := (Nat.coprime_div_gcd_div_gcd hd).of_dvd_left hpr
    have hpk : p^k ∣ d * (B/d) := by
      rw [Nat.mul_div_cancel' hdB]
      exact pow_dvd_pow_of_dvd hpM k
    exact hn ⟨p,mem_Icc.mpr ⟨hp.two_le,Nat.le_of_dvd hM hpM⟩,
      dvd_trans ((hc.pow_left k).dvd_of_dvd_mul_right hpk) (Nat.gcd_dvd_left q B)⟩

  have fiber_eq {M t s u v : ℕ} (S : ℕ → Prop)
      (ht : M.gcd t = M.gcd s) (hu : u ≡ v [MOD M.gcd t]) :
      fiber M S t u = fiber M S s v := by
    have hu' : (fun y => S y ∧ y ≡ u [MOD M.gcd t]) =
        (fun y => S y ∧ y ≡ v [MOD M.gcd t]) := by
      ext y
      exact and_congr_right fun _ => ⟨fun h => h.trans hu,fun h => h.trans hu.symm⟩
    unfold fiber
    rw [hu',ht]

  have total_eval (B : ℕ) (E : Finset ℕ) (f : ℕ → ℕ → ℝ) :
      total B E f = ∑ r ∈ E, wt r * avg B (f r) := by
    unfold total
    rw [avg_sum E B (fun r y => wt r * f r y)]
    exact sum_congr rfl fun r _ => avg_scale B (wt r) (f r)

  let chosen (D : Set ℕ) (a : ℕ → ℕ) (N X d r y : ℕ) :=
    oneIf (old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d])

  have atom_mass {D : Set ℕ} {a : ℕ → ℕ} {N X B r d : ℕ}
      (hB : 0 < B) (hM : N.factorial ∣ B) (hd : d ∣ B)
      (hr : r.Coprime N.factorial) (hq : d*r ∈ truncD D X) :
      wt r * avg B (chosen D a N X d r) =
        wt (d*r) * fiber N.factorial (old D a N) (d*r) (a (d*r)) := by
    have he : N.factorial.gcd d = N.factorial.gcd (d*r) := by
      rw [Nat.gcd_comm _ d,Nat.gcd_comm _ (d*r),hr.gcd_mul_right_cancel]
    have hh : avg B (chosen D a N X d r) = vol B (fun y => old D a N y ∧
        y ≡ a (d*r) [MOD d]) := by
      unfold chosen vol
      simp only [hq,true_and]
    rw [hh,conditional hB hM hd (cyc_old D a N),
      fiber_eq (s := d*r) (old D a N) he (Nat.ModEq.refl _),wt_mul]
    ring

  have first_lower (D : Set ℕ) (a : ℕ → ℕ) (N X : ℕ) {k : ℕ} (hk : 0 < k) (δ : ℝ) :
      let M := N.factorial
      let B := M^k
      δ * (∑ q ∈ good D a N X k δ, wt q) ≤ total B (rough M X) (counts D a N X B) := by
    classical
    intro M B
    have hM : 0 < M := Nat.factorial_pos _
    have hB : 0 < B := pow_pos hM _
    have hd : M ∣ B := dvd_pow_self _ hk.ne'
    let G := good D a N X k δ
    let p := fun q : ℕ => (q / q.gcd B,q.gcd B)
    let f := fun z : ℕ × ℕ => wt z.1 * avg B (chosen D a N X z.2 z.1)
    have he : total B (rough M X) (counts D a N X B) =
        ∑ z ∈ rough M X ×ˢ B.divisors, f z := by
      rw [total_eval,sum_product]
      refine sum_congr rfl fun r _ => ?_
      change wt r * avg B (fun y => ∑ d ∈ B.divisors, chosen D a N X d r y) = _
      rw [avg_sum B.divisors B (fun d => chosen D a N X d r),mul_sum]
    rw [he,mul_sum]
    have hq (q : ℕ) (h : q ∈ G) : q ∈ truncD D X ∧ ¬exceptional M k q ∧
        δ ≤ fiber M (old D a N) q (a q) := mem_filter.mp h
    have hh (q : ℕ) : (p q).2 * (p q).1 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hp (q : ℕ) (h : q ∈ G) : p q ∈ rough M X ×ˢ B.divisors := by
      obtain ⟨hq',he',_⟩ := hq q h
      obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_trunc.mp hq'
      obtain ⟨hg,hr⟩ := factor_gate hM h₁ he'
      have hpos := Nat.gcd_pos_of_pos_left B h₁
      exact mem_product.mpr ⟨mem_rough.mpr ⟨⟨Nat.div_pos
        (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left q B)) hpos,(Nat.div_le_self _ _).trans h₂⟩,hr⟩,hg⟩
    refine transport _ f p ?_ hp ?_ ?_
    · intro z _
      exact mul_nonneg (wt_nn _) (div_nonneg (sum_nonneg fun _ _ => oneIf_nonneg _) (by positivity))
    · intro i _ j _ hij
      exact (hh i).symm.trans ((congrArg (fun z : ℕ × ℕ => z.2*z.1) hij).trans (hh j))
    · intro q h
      obtain ⟨hq',_,hδ⟩ := hq q h
      obtain ⟨hr,hg⟩ := mem_product.mp (hp q h)
      have hw := atom_mass (D := D) (a := a) (X := X) (N := N) hB hd
        (Nat.mem_divisors.mp hg).1 (mem_rough.mp hr).2 (by rw [hh]; exact hq')
      unfold f
      rw [hw,hh,mul_comm]
      exact mul_le_mul_of_nonneg_left hδ (wt_nn _)
  exact @first_lower

/- A general logarithmic nullity criterion from joint residue frequencies and dilation correlations. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma private_moduli :
    let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹
    let harm (X : ℕ) := ∑ x ∈ Icc 1 X, wt x
    let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)
    let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r
    let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0
    let weighted (A : ℕ → Prop) (X : ℕ) := ∑ q ∈ Icc 1 X, wt q * oneIf (A q)
    let at_pair (D : Set ℕ) (a : ℕ → ℕ) (M t u q : ℕ) :=
      q ∈ D ∧ q % M = t ∧ a q % M = u
    let aligned (D : Set ℕ) (a : ℕ → ℕ) (d e r : ℕ) :=
      d*r ∈ D ∧ e*r ∈ D ∧ a (d*r) ≡ a (e*r) [MOD d.gcd e]
    let regular (D : Set ℕ) (a : ℕ → ℕ) (C : ℝ) : Prop :=
      (∀ M : ℕ, 0 < M → ∀ t u, ∀ᶠ X : ℕ in atTop,
        (M:ℝ)*M * weighted (at_pair D a M t u) X ≤ C * harm X) ∧
      (∀ M : ℕ, 0 < M → ∀ d e : ℕ, 0 < d → 0 < e → d ≠ e → ∀ᶠ X : ℕ in atTop,
        (d.gcd e:ℝ) * (∑ r ∈ rough M X, wt r * oneIf (aligned D a d e r)) ≤ C * Rmass M X)
    let private_points (D : Set ℕ) (a : ℕ → ℕ) :=
      ∀ p ∈ D, ∀ q ∈ D, p < q → ¬ a q ≡ a p [MOD p]
    ∀ {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (_hC : 0 ≤ C)
        (_hr : regular D a C) (_hv : private_points D a) {ε : ℝ} (_he : 0 < ε),
        ∀ᶠ X : ℕ in atTop, weighted (· ∈ D) X ≤ ε * harm X := by
  intro wt harm rough Rmass oneIf weighted at_pair aligned regular private_points
  let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L

  let full (D : Finset ℕ) (a : ℕ → ℕ) (x : ℕ) :=
    ∃ q ∈ D, x ≡ a q [MOD q]

  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have wt_mul (i j : ℕ) : wt (i*j) = wt i * wt j := by
    simp [wt,mul_comm]

  have wt_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : wt j ≤ wt i := by
    unfold wt
    exact inv_anti₀ (by positivity) (by exact_mod_cast h)

  have mass_nn (M X : ℕ) : 0 ≤ Rmass M X :=
    sum_nonneg fun _ _ => wt_nn _

  have mem_rough {M X r : ℕ} : r ∈ rough M X ↔
      (1 ≤ r ∧ r ≤ X) ∧ r.Coprime M := by
    simp only [rough,mem_filter,mem_Icc]

  let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
    ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)

  let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_le (P : Prop) : oneIf P ≤ 1 := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have oneIf_mono {P Q : Prop} (h : P → Q) : oneIf P ≤ oneIf Q := by
    by_cases hp : P
    · rw [oneIf_true hp,oneIf_true (h hp)]
    · rw [oneIf_false hp]
      exact oneIf_nonneg _

  have avg_mono {L : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ range L, f n ≤ g n) :
      avg L f ≤ avg L g :=
    div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

  have avg_const (L : ℕ) (hL : 0 < L) (c : ℝ) : avg L (fun _ => c) = c := by
    simp [avg,nsmul_eq_mul, mul_comm, hL.ne']

  have vol_mono {L : ℕ} {U V : ℕ → Prop} (h : ∀ x, U x → V x) :
      vol L U ≤ vol L V :=
    avg_mono fun i _ => oneIf_mono (h i)

  have vol_bound {L : ℕ} (hL : 0 < L) (U : ℕ → Prop) : vol L U ≤ 1 :=
    (avg_mono (f := fun i => oneIf (U i)) (g := fun _ => 1) (L := L)
      fun _ _ => oneIf_le _).trans_eq (avg_const L hL 1)

  have sum_blocks (p m : ℕ) (f : ℕ → ℝ) :
      (∑ x ∈ range (p*m), f x) = ∑ k ∈ range m, ∑ c ∈ range p, f (p*k+c) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

  have vol_extend {L n : ℕ} (hn : 0 < n) (hd : L ∣ n)
      {U : ℕ → Prop} (hu : cyclic L U) : vol n U = vol L U := by
    obtain ⟨v,rfl⟩ := hd
    have hL := Nat.pos_of_mul_pos_left hn
    have hv := Nat.pos_of_mul_pos_right hn
    dsimp only [vol, avg]
    rw [sum_blocks]
    have he (k c : ℕ) : oneIf (U (L*k+c)) = oneIf (U c) :=
      congrArg oneIf (propext (hu _ _ Nat.ModEq.modulus_mul_add))
    simp only [he, sum_const, card_range,nsmul_eq_mul,Nat.cast_mul]
    field_simp

  have cyc_full {D : Finset ℕ} {L : ℕ} (h : ∀ q ∈ D, q ∣ L) (a : ℕ → ℕ) :
      cyclic L (full D a) := by
    intro x y he
    constructor
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).symm.trans ha⟩
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).trans ha⟩

  let truncD (D : Set ℕ) (N : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 N).filter (· ∈ D)

  have mem_trunc {q N : ℕ} {D : Set ℕ} :
      q ∈ truncD D N ↔ (1 ≤ q ∧ q ≤ N) ∧ q ∈ D := by
    classical
    simp only [truncD,mem_filter,mem_Icc]

  let sieve (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) := full (truncD D N) a

  let density (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :=
    vol N.factorial (sieve D a N)

  have sieve_cyc (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (sieve D a N) :=
    cyc_full (fun _ hq => Nat.dvd_factorial (mem_trunc.mp hq).1.1 (mem_trunc.mp hq).1.2) a

  have sieve_mono (D : Set ℕ) (a : ℕ → ℕ) {N X : ℕ} (hNX : N ≤ X) (x : ℕ) :
      sieve D a N x → sieve D a X x := by
    rintro ⟨q,hq,he⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_trunc.mp hq
    exact ⟨q,mem_trunc.mpr ⟨⟨h1,h2.trans hNX⟩,h3⟩,he⟩

  have density_mono (D : Set ℕ) (a : ℕ → ℕ) : Monotone (density D a) := by
    intro N X hNX
    unfold density
    rw [← vol_extend (Nat.factorial_pos X) (Nat.factorial_dvd_factorial hNX) (sieve_cyc D a N)]
    exact vol_mono (sieve_mono D a hNX)

  have density_bdd (D : Set ℕ) (a : ℕ → ℕ) :
      BddAbove (Set.range (density D a)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨N,rfl⟩
    exact vol_bound (Nat.factorial_pos N) _

  have small_tail (D : Set ℕ) (a : ℕ → ℕ) {τ : ℝ} (ht : 0 < τ) :
      ∃ N, ∀ X, density D a X - density D a N ≤ τ := by
    have h := tendsto_atTop_ciSup (density_mono D a) (density_bdd D a)
    obtain ⟨N,hN⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ ht))).exists
    exact ⟨N,fun X => by linarith [le_ciSup (density_bdd D a) X]⟩

  have avg_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      avg L (fun n => c * f n) = c * avg L f := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]

  have avg_add (L : ℕ) (f g : ℕ → ℝ) :
      avg L (fun n => f n + g n) = avg L f + avg L g := by
    unfold avg
    rw [sum_add_distrib,add_div]

  let old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) (y : ℕ) := ¬sieve D a N y

  have cyc_old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (old D a N) :=
    fun x y h => not_congr (sieve_cyc D a N x y h)

  let counts (D : Set ℕ) (a : ℕ → ℕ) (N X B r y : ℕ) : ℝ :=
    ∑ d ∈ B.divisors, oneIf (old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d])

  let seen (D : Set ℕ) (a : ℕ → ℕ) (N X B y r : ℕ) : Prop :=
    ∃ d ∈ B.divisors, old D a N y ∧ d*r ∈ truncD D X ∧ y ≡ a (d*r) [MOD d]

  have support_cost : ∀ (D : Set ℕ) (a : ℕ → ℕ) {N X k : ℕ}
      (_hNX : N ≤ X) (_hk : 0 < k),
      let M := N.factorial
      let B := M^k
      avg B (fun y => ∑ r ∈ rough M X, wt r * oneIf (seen D a N X B y r)) ≤
        (density D a X - density D a N) * Rmass M X := @new_classes

  let fiber (M : ℕ) (S : ℕ → Prop) (q a : ℕ) :=
    (M.gcd q : ℝ) * vol M (fun y => S y ∧ y ≡ a [MOD M.gcd q])

  have harmonic_id (X : ℕ) : harm X = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [harm,wt]

  have harm_nn (X : ℕ) : 0 ≤ harm X :=
    sum_nonneg fun _ _ => wt_nn _

  have log_harm {X : ℕ} (hX : 0 < X) : Real.log X ≤ harm X := by
    rw [harmonic_id]
    exact (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ X)).trans
      (log_add_one_le_harmonic X)

  have log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

  have harm_top : Tendsto harm atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_gt_atTop 0] using fun _ h => log_harm h)
      log_top

  have fixed_mul_harm {B : ℕ} (hB : 0 < B) :
      ∀ᶠ X : ℕ in atTop, harm (B*X) ≤ 2*harm X := by
    filter_upwards [eventually_gt_atTop 0,harm_top.eventually (eventually_ge_atTop
      (1 + Real.log B))] with X hX hh
    have he := harmonic_le_one_add_log (B*X)
    rw [← harmonic_id,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at he
    linarith [log_harm hX]

  let Tmass (B : ℕ) := ∑ d ∈ B.divisors, wt d

  have Tmass_one {B : ℕ} (hB : 0 < B) : 1 ≤ Tmass B := by
    have h : 1 ∈ B.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hB.ne'⟩
    exact (show (1 : ℝ) = wt 1 by simp [wt]).trans_le
      (single_le_sum (f := wt) (fun _ _ => wt_nn _) h)

  have product_mass {M k : ℕ} (hM : 0 < M) (X : ℕ) :
      Rmass M X * Tmass (M^k) ≤ harm (M^k*X) := by
    let B := M^k
    let P := rough M X ×ˢ B.divisors
    let g := fun p : ℕ × ℕ => p.2 * p.1
    have hB : 0 < B := pow_pos hM _
    have hi (p : ℕ × ℕ) (hp : p ∈ P) : (g p).gcd B = p.2 := by
      have hc := (mem_rough.mp (mem_product.mp hp).1).2.pow_right k
      exact (hc.gcd_mul_right_cancel _).trans
        (Nat.gcd_eq_left (Nat.mem_divisors.mp (mem_product.mp hp).2).1)
    have hinj : Set.InjOn g ↑P := by
      intro p hp q hq he
      have hd : p.2 = q.2 := (hi p hp).symm.trans ((congrArg (Nat.gcd · B) he).trans (hi q hq))
      have hdp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_product.mp hp).2).1 hB
      change p.2 * p.1 = q.2 * q.1 at he
      rw [← hd] at he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hdp he) hd
    have hs : P.image g ⊆ Icc 1 (B*X) := by
      intro u hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      obtain ⟨hr,hd⟩ := mem_product.mp hp
      have hv := (Nat.mem_divisors.mp hd).1
      obtain ⟨⟨hp₁,hp₂⟩,_⟩ := mem_rough.mp hr
      exact mem_Icc.mpr ⟨mul_pos (Nat.pos_of_dvd_of_pos hv hB) hp₁,
        Nat.mul_le_mul (Nat.le_of_dvd hB hv) hp₂⟩
    have hh := sum_le_sum_of_subset_of_nonneg (f := wt) hs (fun _ _ _ => wt_nn _)
    rw [sum_image hinj,sum_product] at hh
    unfold Rmass Tmass
    rw [sum_mul]
    simp_rw [mul_sum]
    apply le_trans _ hh
    refine sum_le_sum fun r _ => sum_le_sum fun d _ => ?_
    exact le_of_eq ((mul_comm _ _).trans (wt_mul d r).symm)

  have transport {ι κ : Type} {s : Finset ι} {t : Finset κ} (f : ι → ℝ) (g : κ → ℝ)
      (j : ι → κ) (hg : ∀ x ∈ t, 0 ≤ g x) (hm : ∀ x ∈ s, j x ∈ t)
      (hi : Set.InjOn j ↑s) (hl : ∀ x ∈ s, f x ≤ g (j x)) :
      ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
    classical
    have hs : s.image j ⊆ t := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hm x hx
    have h := sum_le_sum_of_subset_of_nonneg (f := g) hs (fun y hy _ => hg y hy)
    rw [sum_image hi] at h
    exact (sum_le_sum hl).trans h

  let exceptional (M k q : ℕ) := ∃ p ∈ Icc 2 M, p^k ∣ q

  have mult_cost {p : ℕ} (hp : 0 < p) (X : ℕ) :
      (∑ q ∈ Icc 1 X, wt q * oneIf (p ∣ q)) ≤ wt p * harm X := by
    have he : (∑ q ∈ Icc 1 X, wt q * oneIf (p ∣ q)) =
        ∑ q ∈ (Icc 1 X).filter (p ∣ ·), wt q := by
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      split
      · rename_i h
        rw [oneIf_true h,mul_one]
      · rename_i h
        rw [oneIf_false h,mul_zero]
    unfold harm
    rw [he,mul_sum]
    refine transport _ _ (· / p) (fun _ _ => mul_nonneg (wt_nn _) (wt_nn _)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨h,h'⟩ := mem_filter.mp hq
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 h') hp,(Nat.div_le_self q p).trans h2⟩
    · intro q hq r hr he'
      exact (Nat.mul_div_cancel' (mem_filter.mp hq).2).symm.trans
        ((congrArg (p * ·) he').trans (Nat.mul_div_cancel' (mem_filter.mp hr).2))
    · intro q hq
      rw [← wt_mul,Nat.mul_div_cancel' (mem_filter.mp hq).2]

  have exceptional_cost (M k X : ℕ) :
      (∑ q ∈ Icc 1 X, wt q * oneIf (exceptional M k q)) ≤
        (M : ℝ) * wt (2^k) * harm X := by
    have he (q : ℕ) : oneIf (exceptional M k q) ≤ ∑ p ∈ Icc 2 M, oneIf (p^k ∣ q) := by
      by_cases h : exceptional M k q
      · rw [oneIf_true h]
        obtain ⟨p,hp,hd⟩ := h
        exact (oneIf_true hd).symm.trans_le (single_le_sum (f := fun p => oneIf (p^k ∣ q))
          (fun _ _ => oneIf_nonneg _) hp)
      · rw [oneIf_false h]
        exact sum_nonneg fun _ _ => oneIf_nonneg _
    have hl := sum_le_sum (s := Icc 1 X) (fun q _ =>
      mul_le_mul_of_nonneg_left (he q) (wt_nn q))
    simp_rw [mul_sum] at hl
    rw [sum_comm (s := Icc 1 X) (t := Icc 2 M)] at hl
    apply hl.trans
    have hu : (∑ p ∈ Icc 2 M, ∑ q ∈ Icc 1 X, wt q * oneIf (p^k ∣ q)) ≤
        ∑ _p ∈ Icc 2 M, wt (2^k) * harm X := by
      refine sum_le_sum fun p hp => ?_
      have h2 := (mem_Icc.mp hp).1
      have hpow : 2^k ≤ p^k := Nat.pow_le_pow_left h2 _
      exact (mult_cost ((pow_pos (by decide : 0 < (2:ℕ)) k).trans_le hpow) X).trans
        (mul_le_mul_of_nonneg_right (wt_anti (by positivity) hpow) (harm_nn X))
    refine hu.trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (wt_nn _) (harm_nn X))
    exact_mod_cast (show (Icc 2 M).card ≤ M by rw [Nat.card_Icc]; omega)

  let scarce (M : ℕ) (S : ℕ → Prop) (δ : ℝ) (t u : ℕ) :=
    S u ∧ fiber M S t u < δ

  let low (D : Set ℕ) (a : ℕ → ℕ) (M : ℕ) (S : ℕ → Prop) (δ : ℝ) (q : ℕ) :=
    q ∈ D ∧ scarce M S δ q (a q)

  have scarce_cost : ∀ {M : ℕ} (_hm : 0 < M) {S : ℕ → Prop} (_hc : cyclic M S)
      {δ : ℝ} (_hδ : 0 < δ) {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (_hC : 0 ≤ C)
      (_hd : regular D a C),
      ∀ᶠ X : ℕ in atTop, weighted (low D a M S δ) X ≤ δ * (C * harm X) := @small_fibers

  let total (B : ℕ) (E : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
    avg B (fun y => ∑ r ∈ E, wt r * f r y)

  have square_cost : ∀ {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (_hC : 0 ≤ C)
      (_hr : regular D a C) {M B : ℕ} (_hM : 0 < M) (_hB : 0 < B) (N : ℕ),
      ∀ᶠ X : ℕ in atTop, total B (rough M X)
        (fun r y => (counts D a N X B r y)^2) ≤
        (C+1) * (Tmass B)^2 * Rmass M X := @second_moment

  have split_total {B : ℕ} {E : Finset ℕ} {f g h : ℕ → ℕ → ℝ} (u v : ℝ)
      (hb : ∀ r y, f r y ≤ u * g r y + v * h r y) :
      total B E f ≤ u * total B E g + v * total B E h := by
    unfold total
    rw [← avg_scale,← avg_scale,← avg_add]
    refine avg_mono fun y _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    exact (mul_le_mul_of_nonneg_left (hb r y) (wt_nn r)).trans_eq (by ring)

  have first_bound {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
      (hr : regular D a C) {N k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η)
      (hs : ∀ X, density D a X - density D a N ≤ η^2) :
      let M := N.factorial
      let B := M^k
      ∀ᶠ X : ℕ in atTop, total B (rough M X) (counts D a N X B) ≤
        2 * (C+2) * η * harm X := by
    intro M B
    have hm : 0 < M := Nat.factorial_pos _
    have hB : 0 < B := pow_pos hm _
    let T := Tmass B
    have ht : 0 < T := zero_lt_one.trans_le (Tmass_one hB)
    filter_upwards [eventually_ge_atTop N,square_cost hC hr hm hB N,fixed_mul_harm hB]
      with X hX h₂ hx
    let v := T / η
    have hv : 0 < v := div_pos ht hη
    have hu (r y : ℕ) : counts D a N X B r y ≤
        v * oneIf (seen D a N X B y r) + v⁻¹ * (counts D a N X B r y)^2 := by
      by_cases hh : seen D a N X B y r
      · rw [oneIf_true hh,mul_one,← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ hv]
        nlinarith [sq_nonneg (counts D a N X B r y - v),sq_nonneg (counts D a N X B r y)]
      · have hz : counts D a N X B r y = 0 :=
          sum_eq_zero fun d hd => oneIf_false (fun h => hh ⟨d,hd,h⟩)
        rw [oneIf_false hh,hz]
        ring_nf
        exact le_rfl
    have h₀ := (support_cost D a hX hk).trans
      (mul_le_mul_of_nonneg_right (hs X) (mass_nn M X))
    refine (split_total (B := B) (E := rough M X) v v⁻¹ hu).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left h₀ hv.le)
      (mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hv.le))).trans ?_
    have h₃ : Rmass M X * T ≤ 2 * harm X := (product_mass (k := k) hm X).trans hx
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (C+2)*η by positivity)
    convert h₄ using 1
    · change T / η * (η^2 * Rmass M X) + (T/η)⁻¹ * ((C+1) * T^2 * Rmass M X) = _
      field_simp
      ring
    · ring

  have survive {D : Set ℕ} {a : ℕ → ℕ} (hv : private_points D a) {q N : ℕ}
      (hq : q ∈ D) (hn : N < q) : old D a N (a q) := by
    rintro ⟨p,hp,he⟩
    obtain ⟨⟨_,hpN⟩,hpd⟩ := mem_trunc.mp hp
    exact hv p hpd q hq (hpN.trans_lt hn) he

  let good (D : Set ℕ) (a : ℕ → ℕ) (N X k : ℕ) (δ : ℝ) : Finset ℕ := by
    classical
    exact (truncD D X).filter (fun q =>
      ¬ exceptional N.factorial k q ∧ δ ≤ fiber N.factorial (old D a N) q (a q))

  have first_lower : ∀ (D : Set ℕ) (a : ℕ → ℕ) (N X : ℕ) {k : ℕ} (_hk : 0 < k) (δ : ℝ),
      let M := N.factorial
      let B := M^k
      δ * (∑ q ∈ good D a N X k δ, wt q) ≤ total B (rough M X) (counts D a N X B) := @first_moment

  have weighted_of_set (D : Set ℕ) (X : ℕ) :
      weighted (· ∈ D) X = ∑ q ∈ truncD D X, wt q := by
    classical
    unfold weighted truncD
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split
    · rename_i h
      rw [oneIf_true h,mul_one]
    · rename_i h
      rw [oneIf_false h,mul_zero]

  have weighted_subset (A : ℕ → Prop) (X : ℕ) (s : Finset ℕ)
      (hs : ∀ q ∈ Icc 1 X, A q → q ∈ s) : weighted A X ≤ ∑ q ∈ s, wt q := by
    rw [show weighted A X = ∑ q ∈ truncD {q | A q} X, wt q from weighted_of_set _ _]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => wt_nn _)
    intro q hq
    exact hs q (mem_Icc.mpr (mem_trunc.mp hq).1) (mem_trunc.mp hq).2

  have partition_cost {D : Set ℕ} {a : ℕ → ℕ} (hv : private_points D a)
      (N X k : ℕ) (δ : ℝ) :
      let M := N.factorial
      weighted (· ∈ D) X ≤ harm N + (M:ℝ) * wt (2^k) * harm X +
        weighted (low D a M (old D a N) δ) X + ∑ q ∈ good D a N X k δ, wt q := by
    classical
    intro M
    let G := good D a N X k δ
    let A := low D a M (old D a N) δ
    let E := exceptional M k
    have hn := weighted_subset (· ≤ N) X (Icc 1 N) (fun _ h h' => mem_Icc.mpr ⟨(mem_Icc.mp h).1,h'⟩)
    have hg := weighted_subset (· ∈ G) X G (fun _ _ h => h)
    have he : weighted E X ≤ (M:ℝ) * wt (2^k) * harm X := exceptional_cost M k X
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add hn he) (le_refl _)) hg)
    unfold weighted
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    simp only [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (wt_nn q)
    have h₀ := oneIf_nonneg (q ≤ N)
    have h₁ := oneIf_nonneg (E q)
    have h₂ : 0 ≤ oneIf (low D a M (old D a N) δ q) := oneIf_nonneg _
    have h₃ := oneIf_nonneg (q ∈ G)
    by_cases hD : q ∈ D
    · rw [oneIf_true hD]
      by_cases hs : q ≤ N
      · linarith [oneIf_true hs]
      by_cases hf : E q
      · linarith [oneIf_true hf]
      by_cases hh : δ ≤ fiber M (old D a N) q (a q)
      · have h : q ∈ G := mem_filter.mpr
          ⟨mem_trunc.mpr ⟨mem_Icc.mp hq,hD⟩,hf,hh⟩
        linarith [oneIf_true h]
      · have h : low D a M (old D a N) δ q :=
          ⟨hD,survive hv hD (lt_of_not_ge hs),lt_of_not_ge hh⟩
        linarith [oneIf_true h]
    · rw [oneIf_false hD]
      linarith

  have choose_exponent (M : ℕ) {v : ℝ} (hv : 0 < v) :
      ∃ k : ℕ, 0 < k ∧ (M:ℝ) * wt (2^k) ≤ v := by
    have hh := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
      (hh.eventually (eventually_ge_atTop ((M:ℝ) / v)))).exists
    refine ⟨k,hk,?_⟩
    unfold wt
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_inv_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hv).mp hk'

  have regular_private_null {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
      (hr : regular D a C) (hv : private_points D a) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, weighted (· ∈ D) X ≤ ε * harm X := by
    let δ := ε / (4*(C+1))
    have hδ : 0 < δ := by unfold δ; positivity
    let η := ε * δ / (8*(C+2))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨N,hn⟩ := small_tail D a (pow_pos hη 2)
    let M := N.factorial
    have hm : 0 < M := Nat.factorial_pos _
    have he' : 0 < ε/4 := by positivity
    obtain ⟨k,hk,hk'⟩ := choose_exponent M he'
    have hl := scarce_cost hm (cyc_old D a N) hδ hC hr
    have hu := first_bound hC hr hk hη hn
    have hs := (harm_top.const_mul_atTop he').eventually (eventually_ge_atTop (harm N))
    filter_upwards [hl,hu,hs] with X h₁ h₂ h₃
    have h₄ : (∑ q ∈ good D a N X k δ, wt q) ≤ ε/4 * harm X := by
      apply le_of_mul_le_mul_left _ hδ
      refine ((first_lower D a N X hk δ).trans h₂).trans_eq ?_
      unfold η
      field_simp
      ring
    have h₅ : weighted (low D a M (old D a N) δ) X ≤ ε/4 * harm X := by
      refine h₁.trans ?_
      have hd : δ * (C+1) = ε/4 := by unfold δ; field_simp
      rw [← hd]
      nlinarith [mul_nonneg hδ.le (harm_nn X)]
    have hh := mul_le_mul_of_nonneg_right hk' (harm_nn X)
    apply (partition_cost hv N X k δ).trans
    change harm N ≤ ε/4 * harm X at h₃
    change harm N + (M:ℝ)*wt (2^k)*harm X + weighted (low D a M (old D a N) δ) X +
      (∑ q ∈ good D a N X k δ, wt q) ≤ ε * harm X
    linarith
  exact @regular_private_null

/- Unconditional result for irrational slopes. No bounded-type or Brjuno hypothesis is used. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem irrational_endpoints (D : Set ℕ) (a : ℕ → ℕ) (α c : ℝ) (ha : Irrational α)
    (hl : ∀ q ∈ D, |α*(q:ℝ)+c - (a q : ℝ)| ≤ 1)
    (hv : ∀ p ∈ D, ∀ q ∈ D, p < q → ¬ a q ≡ a p [MOD p]) :
    Set.HasLogDensity D 0 ∧
      ((∀ q ∈ D, 0 < q) → (∀ q ∈ D, q ≤ a q) → Set.HasLogDensity (a '' D) 0) := by
  let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹

  let harm (X : ℕ) := ∑ x ∈ Icc 1 X, wt x

  let rough (m X : ℕ) := (Icc 1 X).filter (fun r => Nat.Coprime r m)

  let Rmass (m X : ℕ) := ∑ r ∈ rough m X, wt r

  let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0

  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have wt_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : wt j ≤ wt i := by
    unfold wt
    exact inv_anti₀ (by positivity) (by exact_mod_cast h)

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  let truncD (D : Set ℕ) (N : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 N).filter (· ∈ D)

  have mem_trunc {q N : ℕ} {D : Set ℕ} :
      q ∈ truncD D N ↔ (1 ≤ q ∧ q ≤ N) ∧ q ∈ D := by
    classical
    simp only [truncD,mem_filter,mem_Icc]

  have harmonic_id (X : ℕ) : harm X = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [harm,wt]

  have log_harm {X : ℕ} (hX : 0 < X) : Real.log X ≤ harm X := by
    rw [harmonic_id]
    exact (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ X)).trans
      (log_add_one_le_harmonic X)

  have log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

  let weighted (A : ℕ → Prop) (X : ℕ) := ∑ q ∈ Icc 1 X, wt q * oneIf (A q)

  have weighted_nn (A : ℕ → Prop) (X : ℕ) : 0 ≤ weighted A X :=
    sum_nonneg fun _ _ => mul_nonneg (wt_nn _) (oneIf_nonneg _)

  let linear_tube (D : Set ℕ) (a : ℕ → ℕ) (α c : ℝ) :=
    ∀ q ∈ D, |α*(q:ℝ)+c - (a q : ℝ)| ≤ 1

  let at_pair (D : Set ℕ) (a : ℕ → ℕ) (M t u q : ℕ) :=
    q ∈ D ∧ q % M = t ∧ a q % M = u

  let aligned (D : Set ℕ) (a : ℕ → ℕ) (d e r : ℕ) :=
    d*r ∈ D ∧ e*r ∈ D ∧ a (d*r) ≡ a (e*r) [MOD d.gcd e]

  let regular (D : Set ℕ) (a : ℕ → ℕ) (C : ℝ) : Prop :=
    (∀ M : ℕ, 0 < M → ∀ t u, ∀ᶠ X : ℕ in atTop,
      (M:ℝ)*M * weighted (at_pair D a M t u) X ≤ C * harm X) ∧
    (∀ M : ℕ, 0 < M → ∀ d e : ℕ, 0 < d → 0 < e → d ≠ e → ∀ᶠ X : ℕ in atTop,
      (d.gcd e:ℝ) * (∑ r ∈ rough M X, wt r * oneIf (aligned D a d e r)) ≤ C * Rmass M X)

  have rot_regular : ∀ {α c : ℝ} (_ha : Irrational α) {D : Set ℕ} {a : ℕ → ℕ}
      (_hd : linear_tube D a α c),
      regular D a 20 := @rotation_bounds

  let private_points (D : Set ℕ) (a : ℕ → ℕ) :=
    ∀ p ∈ D, ∀ q ∈ D, p < q → ¬ a q ≡ a p [MOD p]

  have weighted_of_set (D : Set ℕ) (X : ℕ) :
      weighted (· ∈ D) X = ∑ q ∈ truncD D X, wt q := by
    classical
    unfold weighted truncD
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split
    · rename_i h
      rw [oneIf_true h,mul_one]
    · rename_i h
      rw [oneIf_false h,mul_zero]

  have weighted_subset (A : ℕ → Prop) (X : ℕ) (s : Finset ℕ)
      (hs : ∀ q ∈ Icc 1 X, A q → q ∈ s) : weighted A X ≤ ∑ q ∈ s, wt q := by
    rw [show weighted A X = ∑ q ∈ truncD {q | A q} X, wt q from weighted_of_set _ _]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => wt_nn _)
    intro q hq
    exact hs q (mem_Icc.mpr (mem_trunc.mp hq).1) (mem_trunc.mp hq).2

  have regular_private_null : ∀ {D : Set ℕ} {a : ℕ → ℕ} {C : ℝ} (_hC : 0 ≤ C)
      (_hr : regular D a C) (_hv : private_points D a) {ε : ℝ} (_he : 0 < ε),
      ∀ᶠ X : ℕ in atTop, weighted (· ∈ D) X ≤ ε * harm X := @private_moduli

  have irrational_private_null {D : Set ℕ} {a : ℕ → ℕ} {α c : ℝ} (ha : Irrational α)
      (hl : linear_tube D a α c) (hv : private_points D a) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, weighted (· ∈ D) X ≤ ε * harm X :=
    regular_private_null (by norm_num : (0:ℝ) ≤ 20) (rot_regular ha hl) hv he

  have density_formula (D : Set ℕ) (X : ℕ) :
      letI : DecidablePred (· ∈ D) := fun _ => Classical.propDecidable _
      (∑ q ≤ X with q ∈ D, (q:ℝ)⁻¹ / Real.log X) = weighted (· ∈ D) X / Real.log X := by
    classical
    rw [weighted_of_set,← sum_div]
    unfold truncD wt
    rw [Iic_eq_Icc]
    change (∑ q ∈ (Icc 0 X).filter (· ∈ D), (q:ℝ)⁻¹) / Real.log X = _
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le X),zero_add]
    by_cases h : 0 ∈ D
    · rw [filter_insert,if_pos h,sum_insert]
      · simp
      · simp
    · rw [filter_insert,if_neg h]

  have normalized_density (D : Set ℕ) (d : ℝ)
      (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        |weighted (· ∈ D) X - d * harm X| ≤ ε * harm X) :
      Set.HasLogDensity D d := by
    classical
    unfold Set.HasLogDensity
    rw [Metric.tendsto_nhds]
    intro ε he
    have hbig := (log_top.const_mul_atTop (show 0 < ε/3 by positivity)).eventually
      (eventually_gt_atTop |d|)
    filter_upwards [h (ε/3) (by positivity),hbig,log_top.eventually (eventually_ge_atTop 1),
        eventually_gt_atTop 0] with X hh hb hl hx
    have h₁ := log_harm hx
    have h₂ := harmonic_le_one_add_log X
    rw [← harmonic_id] at h₂
    have hp : 0 < Real.log X := zero_lt_one.trans_le hl
    have h₃ : |d * (harm X - Real.log X)| ≤ |d| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    rw [density_formula,Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    rw [show weighted (· ∈ D) X - Real.log X * d =
        weighted (· ∈ D) X - d * harm X + d * (harm X - Real.log X) by ring]
    apply (abs_add_le _ _).trans_lt
    change |d| < ε/3 * Real.log X at hb
    nlinarith

  have private_log_density {D : Set ℕ} {a : ℕ → ℕ} {α c : ℝ} (ha : Irrational α)
      (hl : linear_tube D a α c) (hv : private_points D a) : Set.HasLogDensity D 0 := by
    refine normalized_density D 0 fun ε he => ?_
    filter_upwards [irrational_private_null ha hl hv he] with X hX
    rwa [zero_mul,sub_zero,abs_of_nonneg (weighted_nn _ _)]

  have weighted_image (D : Set ℕ) (a : ℕ → ℕ) (ha : ∀ q ∈ D, q ≤ a q)
      (hp : ∀ q ∈ D, 0 < q) (hv : private_points D a) (X : ℕ) :
      weighted (· ∈ a '' D) X ≤ weighted (· ∈ D) X := by
    classical
    have hinj : Set.InjOn a ↑(truncD D X) := by
      intro i hi j hj he
      have hi' := (mem_trunc.mp hi).2
      have hj' := (mem_trunc.mp hj).2
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (hv i hi' j hj' h (he ▸ Nat.ModEq.refl _))
      · exact h
      · exact False.elim (hv j hj' i hi' h (he ▸ Nat.ModEq.refl _))
    refine le_trans ?_ (b := ∑ n ∈ (truncD D X).image a, wt n) ?_
    · refine weighted_subset _ _ _ fun x hx h => ?_
      obtain ⟨q,hq,rfl⟩ := h
      exact mem_image.mpr ⟨q,mem_trunc.mpr ⟨⟨hp q hq,(ha q hq).trans (mem_Icc.mp hx).2⟩,hq⟩,rfl⟩
    · rw [sum_image hinj,weighted_of_set]
      exact sum_le_sum fun q hq => wt_anti (mem_trunc.mp hq).1.1 (ha q (mem_trunc.mp hq).2)
  refine ⟨private_log_density ha hl hv,fun hp hq => normalized_density _ 0 fun ε he => ?_⟩
  filter_upwards [irrational_private_null ha (c := c) (a := a) (D := D) hl hv he] with X hX
  rw [zero_mul,sub_zero,abs_of_nonneg (weighted_nn _ _)]
  exact (weighted_image D a hq hp hv X).trans hX

/- Separate bounded quotients from escaping quotients and pass from periodic densities to the limit. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos25_erdos_25_R2.H2 := by
  let wt (x : ℕ) : ℝ := (x : ℝ)⁻¹

  let harm (X : ℕ) := ∑ x ∈ Icc 1 X, wt x

  let avg (L : ℕ) (f : ℕ → ℝ) := (∑ x ∈ range L, f x) / L

  let oneIf (p : Prop) : ℝ := by classical exact if p then 1 else 0

  let full (D : Finset ℕ) (a : ℕ → ℕ) (x : ℕ) :=
    ∃ q ∈ D, x ≡ a q [MOD q]

  have wt_nn (i : ℕ) : 0 ≤ wt i := by
    unfold wt
    positivity

  have wt_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : wt j ≤ wt i := by
    unfold wt
    exact inv_anti₀ (by positivity) (by exact_mod_cast h)

  let cyclic (L : ℕ) (U : ℕ → Prop) : Prop :=
    ∀ x y, x ≡ y [MOD L] → (U x ↔ U y)

  let vol (L : ℕ) (U : ℕ → Prop) : ℝ := avg L (fun x => oneIf (U x))

  have oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_le (P : Prop) : oneIf P ≤ 1 := by
    classical
    unfold oneIf
    split <;> norm_num

  have oneIf_true {P : Prop} (h : P) : oneIf P = 1 := by
    classical
    simp [oneIf,h]

  have oneIf_false {P : Prop} (h : ¬P) : oneIf P = 0 := by
    classical
    simp [oneIf,h]

  have oneIf_mono {P Q : Prop} (h : P → Q) : oneIf P ≤ oneIf Q := by
    by_cases hp : P
    · rw [oneIf_true hp,oneIf_true (h hp)]
    · rw [oneIf_false hp]
      exact oneIf_nonneg _

  have avg_mono {L : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ range L, f n ≤ g n) :
      avg L f ≤ avg L g :=
    div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

  have avg_const (L : ℕ) (hL : 0 < L) (c : ℝ) : avg L (fun _ => c) = c := by
    simp [avg,nsmul_eq_mul, mul_comm, hL.ne']

  have vol_mono {L : ℕ} {U V : ℕ → Prop} (h : ∀ x, U x → V x) :
      vol L U ≤ vol L V :=
    avg_mono fun i _ => oneIf_mono (h i)

  have vol_bound {L : ℕ} (hL : 0 < L) (U : ℕ → Prop) : vol L U ≤ 1 :=
    (avg_mono (f := fun i => oneIf (U i)) (g := fun _ => 1) (L := L)
      fun _ _ => oneIf_le _).trans_eq (avg_const L hL 1)

  have sum_blocks (p m : ℕ) (f : ℕ → ℝ) :
      (∑ x ∈ range (p*m), f x) = ∑ k ∈ range m, ∑ c ∈ range p, f (p*k+c) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

  have vol_extend {L n : ℕ} (hn : 0 < n) (hd : L ∣ n)
      {U : ℕ → Prop} (hu : cyclic L U) : vol n U = vol L U := by
    obtain ⟨v,rfl⟩ := hd
    have hL := Nat.pos_of_mul_pos_left hn
    have hv := Nat.pos_of_mul_pos_right hn
    dsimp only [vol, avg]
    rw [sum_blocks]
    have he (k c : ℕ) : oneIf (U (L*k+c)) = oneIf (U c) :=
      congrArg oneIf (propext (hu _ _ Nat.ModEq.modulus_mul_add))
    simp only [he, sum_const, card_range,nsmul_eq_mul,Nat.cast_mul]
    field_simp

  have cyc_full {D : Finset ℕ} {L : ℕ} (h : ∀ q ∈ D, q ∣ L) (a : ℕ → ℕ) :
      cyclic L (full D a) := by
    intro x y he
    constructor
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).symm.trans ha⟩
    · rintro ⟨q,hq,ha⟩
      exact ⟨q,hq,(he.of_dvd (h q hq)).trans ha⟩

  have sum_translate (m : ℕ) {g : ℕ → ℝ} (hg : ∀ i, g (i+m) = g i) (j : ℕ) :
      (∑ i ∈ range m, g (i+j)) = ∑ i ∈ range m, g i := by
    have he := sum_range_add g j m
    rw [add_comm j m,sum_range_add] at he
    simp only [add_comm m, hg] at he
    simp_rw [add_comm _ j]
    linarith

  let truncD (D : Set ℕ) (N : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 N).filter (· ∈ D)

  have mem_trunc {q N : ℕ} {D : Set ℕ} :
      q ∈ truncD D N ↔ (1 ≤ q ∧ q ≤ N) ∧ q ∈ D := by
    classical
    simp only [truncD,mem_filter,mem_Icc]

  let sieve (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) := full (truncD D N) a

  let density (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :=
    vol N.factorial (sieve D a N)

  have sieve_cyc (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (sieve D a N) :=
    cyc_full (fun _ hq => Nat.dvd_factorial (mem_trunc.mp hq).1.1 (mem_trunc.mp hq).1.2) a

  have sieve_mono (D : Set ℕ) (a : ℕ → ℕ) {N X : ℕ} (hNX : N ≤ X) (x : ℕ) :
      sieve D a N x → sieve D a X x := by
    rintro ⟨q,hq,he⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_trunc.mp hq
    exact ⟨q,mem_trunc.mpr ⟨⟨h1,h2.trans hNX⟩,h3⟩,he⟩

  have density_mono (D : Set ℕ) (a : ℕ → ℕ) : Monotone (density D a) := by
    intro N X hNX
    unfold density
    rw [← vol_extend (Nat.factorial_pos X) (Nat.factorial_dvd_factorial hNX) (sieve_cyc D a N)]
    exact vol_mono (sieve_mono D a hNX)

  have density_bdd (D : Set ℕ) (a : ℕ → ℕ) :
      BddAbove (Set.range (density D a)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨N,rfl⟩
    exact vol_bound (Nat.factorial_pos N) _

  have vol_diff {L : ℕ} {U V : ℕ → Prop} (h : ∀ x, U x → V x) :
      vol L (fun x => V x ∧ ¬ U x) = vol L V - vol L U := by
    have he (x : ℕ) : oneIf (V x ∧ ¬ U x) = oneIf (V x) - oneIf (U x) := by
      by_cases hu : U x
      · rw [oneIf_false (fun hh => hh.2 hu), oneIf_true (h _ hu), oneIf_true hu, sub_self]
      · rw [oneIf_false hu,sub_zero]; exact congrArg oneIf (propext (and_iff_left hu))
    unfold vol avg
    simp only [he,sum_sub_distrib,sub_div]

  let old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) (y : ℕ) := ¬sieve D a N y

  have cyc_old (D : Set ℕ) (a : ℕ → ℕ) (N : ℕ) :
      cyclic N.factorial (old D a N) :=
    fun x y h => not_congr (sieve_cyc D a N x y h)

  have harmonic_id (X : ℕ) : harm X = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [harm,wt]

  have harm_nn (X : ℕ) : 0 ≤ harm X :=
    sum_nonneg fun _ _ => wt_nn _

  have log_harm {X : ℕ} (hX : 0 < X) : Real.log X ≤ harm X := by
    rw [harmonic_id]
    exact (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ X)).trans
      (log_add_one_le_harmonic X)

  have log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

  have harm_top : Tendsto harm atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_gt_atTop 0] using fun _ h => log_harm h)
      log_top

  have transport {ι κ : Type} {s : Finset ι} {t : Finset κ} (f : ι → ℝ) (g : κ → ℝ)
      (j : ι → κ) (hg : ∀ x ∈ t, 0 ≤ g x) (hm : ∀ x ∈ s, j x ∈ t)
      (hi : Set.InjOn j ↑s) (hl : ∀ x ∈ s, f x ≤ g (j x)) :
      ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
    classical
    have hs : s.image j ⊆ t := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hm x hx
    have h := sum_le_sum_of_subset_of_nonneg (f := g) hs (fun y hy _ => hg y hy)
    rw [sum_image hi] at h
    exact (sum_le_sum hl).trans h

  let weighted (A : ℕ → Prop) (X : ℕ) := ∑ q ∈ Icc 1 X, wt q * oneIf (A q)

  have shift_weight (A : ℕ → Prop) (X s : ℕ) :
      weighted A X ≤ harm s + weighted (fun n => A (n+s)) X := by
    unfold weighted
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) (fun n => n ≤ s)]
    apply add_le_add
    · have hs : (Icc 1 X).filter (fun n => n ≤ s) ⊆ Icc 1 s := by
        intro n hn
        obtain ⟨h,h'⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,h'⟩
      exact (sum_le_sum (fun n _ => mul_le_of_le_one_right (wt_nn n) (oneIf_le _))).trans
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt_nn _))
    · refine transport _ _ (· - s) (fun _ _ => mul_nonneg (wt_nn _) (oneIf_nonneg _)) ?_ ?_ ?_
      · intro n hn
        obtain ⟨h,h'⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨by omega,(Nat.sub_le n s).trans (mem_Icc.mp h).2⟩
      · intro i hi j hj he
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        change i-s = j-s at he
        omega
      · intro n hn
        have hn' := (mem_filter.mp hn).2
        dsimp only
        rw [Nat.sub_add_cancel (by omega : s ≤ n)]
        exact mul_le_mul_of_nonneg_right (wt_anti (by omega) (Nat.sub_le n s)) (oneIf_nonneg _)

  let private_points (D : Set ℕ) (a : ℕ → ℕ) :=
    ∀ p ∈ D, ∀ q ∈ D, p < q → ¬ a q ≡ a p [MOD p]

  have weighted_of_set (D : Set ℕ) (X : ℕ) :
      weighted (· ∈ D) X = ∑ q ∈ truncD D X, wt q := by
    classical
    unfold weighted truncD
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split
    · rename_i h
      rw [oneIf_true h,mul_one]
    · rename_i h
      rw [oneIf_false h,mul_zero]

  have weighted_subset (A : ℕ → Prop) (X : ℕ) (s : Finset ℕ)
      (hs : ∀ q ∈ Icc 1 X, A q → q ∈ s) : weighted A X ≤ ∑ q ∈ s, wt q := by
    rw [show weighted A X = ∑ q ∈ truncD {q | A q} X, wt q from weighted_of_set _ _]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => wt_nn _)
    intro q hq
    exact hs q (mem_Icc.mpr (mem_trunc.mp hq).1) (mem_trunc.mp hq).2

  have density_formula (D : Set ℕ) (X : ℕ) :
      letI : DecidablePred (· ∈ D) := fun _ => Classical.propDecidable _
      (∑ q ≤ X with q ∈ D, (q:ℝ)⁻¹ / Real.log X) = weighted (· ∈ D) X / Real.log X := by
    classical
    rw [weighted_of_set,← sum_div]
    unfold truncD wt
    rw [Iic_eq_Icc]
    change (∑ q ∈ (Icc 0 X).filter (· ∈ D), (q:ℝ)⁻¹) / Real.log X = _
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le X),zero_add]
    by_cases h : 0 ∈ D
    · rw [filter_insert,if_pos h,sum_insert]
      · simp
      · simp
    · rw [filter_insert,if_neg h]

  have normalized_density (D : Set ℕ) (d : ℝ)
      (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        |weighted (· ∈ D) X - d * harm X| ≤ ε * harm X) :
      Set.HasLogDensity D d := by
    classical
    unfold Set.HasLogDensity
    rw [Metric.tendsto_nhds]
    intro ε he
    have hbig := (log_top.const_mul_atTop (show 0 < ε/3 by positivity)).eventually
      (eventually_gt_atTop |d|)
    filter_upwards [h (ε/3) (by positivity),hbig,log_top.eventually (eventually_ge_atTop 1),
        eventually_gt_atTop 0] with X hh hb hl hx
    have h₁ := log_harm hx
    have h₂ := harmonic_le_one_add_log X
    rw [← harmonic_id] at h₂
    have hp : 0 < Real.log X := zero_lt_one.trans_le hl
    have h₃ : |d * (harm X - Real.log X)| ≤ |d| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    rw [density_formula,Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    rw [show weighted (· ∈ D) X - Real.log X * d =
        weighted (· ∈ D) X - d * harm X + d * (harm X - Real.log X) by ring]
    apply (abs_add_le _ _).trans_lt
    change |d| < ε/3 * Real.log X at hb
    nlinarith

  have weighted_image (D : Set ℕ) (a : ℕ → ℕ) (ha : ∀ q ∈ D, q ≤ a q)
      (hp : ∀ q ∈ D, 0 < q) (hv : private_points D a) (X : ℕ) :
      weighted (· ∈ a '' D) X ≤ weighted (· ∈ D) X := by
    classical
    have hinj : Set.InjOn a ↑(truncD D X) := by
      intro i hi j hj he
      have hi' := (mem_trunc.mp hi).2
      have hj' := (mem_trunc.mp hj).2
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (hv i hi' j hj' h (he ▸ Nat.ModEq.refl _))
      · exact h
      · exact False.elim (hv j hj' i hi' h (he ▸ Nat.ModEq.refl _))
    refine le_trans ?_ (b := ∑ n ∈ (truncD D X).image a, wt n) ?_
    · refine weighted_subset _ _ _ fun x hx h => ?_
      obtain ⟨q,hq,rfl⟩ := h
      exact mem_image.mpr ⟨q,mem_trunc.mpr ⟨⟨hp q hq,(ha q hq).trans (mem_Icc.mp hx).2⟩,hq⟩,rfl⟩
    · rw [sum_image hinj,weighted_of_set]
      exact sum_le_sum fun q hq => wt_anti (mem_trunc.mp hq).1.1 (ha q (mem_trunc.mp hq).2)

  have vanishing {D : Set ℕ} (h : Set.HasLogDensity D 0) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, weighted (· ∈ D) X ≤ ε * harm X := by
    classical
    unfold Set.HasLogDensity at h
    filter_upwards [h.eventually_le_const he,log_top.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with X hx h₁ h₂
    rw [density_formula,div_le_iff₀ h₁] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (log_harm h₂) he.le)

  have vol_compl {M : ℕ} (hm : 0 < M) (A : ℕ → Prop) :
      vol M (fun n => ¬ A n) = 1 - vol M A := by
    have h := vol_diff (L := M) (U := A) (V := fun _ => True) (fun _ _ => trivial)
    simpa only [true_and,vol,oneIf_true trivial,avg_const M hm] using h

  have weight_compl (A : ℕ → Prop) (X : ℕ) :
      weighted (fun n => ¬ A n) X = harm X - weighted A X := by
    unfold weighted harm
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : A n
    · rw [oneIf_false (not_not.mpr h),oneIf_true h,mul_zero,mul_one,sub_self]
    · rw [oneIf_true h,oneIf_false h,mul_one,mul_zero,sub_zero]

  have periodic_upper {M : ℕ} (hm : 0 < M) {A : ℕ → Prop} (hc : cyclic M A) (X : ℕ) :
      weighted A X ≤ harm M + vol M A * harm X := by
    let f := fun n => oneIf (A n)
    have hf (i : ℕ) : f (i+M) = f i := by
      have h : i+M ≡ i [MOD M] := by
        rw [add_comm]
        simpa only [mul_one] using (Nat.ModEq.modulus_mul_add (m := M) (a := 1) (b := i))
      exact congrArg oneIf (propext (hc _ _ h))
    have hl (s : ℕ) (hs : s ∈ range M) :
        weighted A X ≤ harm M + weighted (fun n => A (n+s)) X := by
      apply (shift_weight _ _ _).trans
      apply add_le_add_left
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (mem_range.mp hs).le)
        (fun _ _ _ => wt_nn _)
    have hh := sum_le_sum hl
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul] at hh
    have htr (n : ℕ) : (∑ s ∈ range M, oneIf (A (n+s))) = (M:ℝ) * vol M A := by
      unfold vol avg
      rw [mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
      simp_rw [add_comm n]
      exact sum_translate M hf n
    have he : (∑ s ∈ range M, weighted (fun n => A (n+s)) X) =
        (M:ℝ) * (vol M A * harm X) := by
      unfold weighted harm
      rw [sum_comm,mul_sum,mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← mul_sum,htr]
      ring
    rw [he,←mul_add] at hh
    exact le_of_mul_le_mul_left hh (by positivity)

  have periodic_lower {M : ℕ} (hm : 0 < M) {A : ℕ → Prop} (hc : cyclic M A) (X : ℕ) :
      vol M A * harm X - harm M ≤ weighted A X := by
    have h := periodic_upper hm (A := fun n => ¬A n) (fun x y h => not_congr (hc x y h)) X
    rw [vol_compl hm,weight_compl] at h
    linarith

  have weight_cover {A B C : ℕ → Prop} (h : ∀ n, A n → B n ∨ C n) (X : ℕ) :
      weighted A X ≤ weighted B X + weighted C X := by
    unfold weighted
    rw [← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nn n)
    by_cases ha : A n
    · rw [oneIf_true ha]
      rcases h n ha with h|h
      · rw [oneIf_true h]
        exact le_add_of_nonneg_right (oneIf_nonneg _)
      · rw [oneIf_true h]
        exact le_add_of_nonneg_left (oneIf_nonneg _)
    · rw [oneIf_false ha]
      exact add_nonneg (oneIf_nonneg _) (oneIf_nonneg _)

  have weight_many {A : ℕ → Prop} (F : Finset ℕ) (f : ℕ → ℕ → Prop)
      (h : ∀ n, A n → ∃ i ∈ F, f i n) (X : ℕ) :
      weighted A X ≤ ∑ i ∈ F, weighted (f i) X := by
    unfold weighted
    rw [sum_comm (s := F)]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nn n)
    by_cases ha : A n
    · obtain ⟨i,hi,hn⟩ := h n ha
      refine le_trans ?_ (single_le_sum (f := fun i => oneIf (f i n)) (fun _ _ => oneIf_nonneg _) hi)
      exact oneIf_mono fun _ => hn
    · rw [oneIf_false ha]
      exact sum_nonneg fun _ _ => oneIf_nonneg _

  let earliest (D : Set ℕ) (a : ℕ → ℕ) (q n : ℕ) :=
    ∀ p ∈ D, p < q → ¬ n ≡ a p [MOD p]

  let residue_system (D : Set ℕ) (a : ℕ → ℕ) :=
    ∀ q ∈ D, 0 < q ∧ a q < q

  let endpoint (a : ℕ → ℕ) (j q : ℕ) := j*q + a q

  let active (D : Set ℕ) (a : ℕ → ℕ) (j : ℕ) : Set ℕ :=
    {q ∈ D | earliest D a q (endpoint a j q)}

  have endpoint_mod (a : ℕ → ℕ) (j q : ℕ) : endpoint a j q ≡ a q [MOD q] := by
    unfold endpoint
    rw [mul_comm]
    exact Nat.ModEq.modulus_mul_add

  have active_private (D : Set ℕ) (a : ℕ → ℕ) (j : ℕ) :
      private_points (active D a j) (endpoint a j) := by
    intro p hp q hq hlt he
    exact hq.2 p hp.1 hlt (he.trans (endpoint_mod a j p))

  let row (D : Set ℕ) (a : ℕ → ℕ) (j n : ℕ) :=
    n ∈ endpoint a j '' active D a j

  have row_small (hb : H1) {D : Set ℕ} {a : ℕ → ℕ} (hs : residue_system D a)
      {j : ℕ} (hj : 0 < j) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, weighted (row D a j) X ≤ ε * harm X := by
    let E := active D a j
    let x := endpoint a j
    have hp : private_points E x := active_private _ _ _
    have h₁ (q : ℕ) (hq : q ∈ E) : 0 < q ∧ j*q ≤ x q ∧ x q < (j+1)*q := by
      obtain ⟨h,h'⟩ := hs q hq.1
      refine ⟨h,Nat.le_add_right _ _,?_⟩
      rw [Nat.add_mul,one_mul]
      exact Nat.add_lt_add_left h' _
    have h₂ (α c : ℝ) (ha : Irrational α) :
        Set.HasLogDensity {q ∈ E | |α*(q:ℝ)+c - (x q:ℝ)| ≤ 1} 0 := by
      let F := {q ∈ E | |α*(q:ℝ)+c - (x q:ℝ)| ≤ 1}
      exact (irrational_endpoints F x α c ha (fun _ h => h.2)
        (fun p h q h' => hp p h.1 q h'.1)).1
    have h₃ := hb E x j hj h₁ hp h₂
    have h₄ (q : ℕ) (hq : q ∈ E) : q ≤ x q :=
      (Nat.le_mul_of_pos_left q hj).trans (h₁ q hq).2.1
    filter_upwards [vanishing h₃ he] with X hh
    exact (weighted_image E x h₄ (fun q hq => (h₁ q hq).1) hp X).trans hh

  let bounded_hits (D : Set ℕ) (a : ℕ → ℕ) (K n : ℕ) :=
    ∃ j ∈ Icc 1 K, row D a j n

  have bounded_small (hb : H1) {D : Set ℕ} {a : ℕ → ℕ} (hs : residue_system D a)
      {K : ℕ} (hk : 0 < K) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, weighted (bounded_hits D a K) X ≤ ε * harm X := by
    have hε : 0 < ε/K := by positivity
    have hall : ∀ᶠ X : ℕ in atTop, ∀ j ∈ Icc 1 K, weighted (row D a j) X ≤ (ε/K) * harm X :=
      (eventually_all_finset _).mpr fun _ hj => row_small hb hs (mem_Icc.mp hj).1 hε
    filter_upwards [hall] with X hX
    refine ((weight_many (Icc 1 K) (row D a) (fun _ h => h) X).trans (sum_le_sum hX)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    field_simp

  let far (D : Set ℕ) (a : ℕ → ℕ) (K n : ℕ) :=
    ∃ q ∈ D, K < q ∧ K*q ≤ n ∧ n ≡ a q [MOD q] ∧ earliest D a q n

  have far_small (hu : H2) {D : Set ℕ} {a : ℕ → ℕ} (hs : residue_system D a)
      {ε : ℝ} (he : 0 < ε) :
      ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, weighted (far D a K) X ≤ ε * harm X := by
    classical
    obtain ⟨K,hk,h⟩ := hu D a hs ε he
    refine ⟨K,hk,?_⟩
    filter_upwards [h] with X hX
    unfold weighted harm wt
    rw [sum_filter] at hX
    refine le_trans ?_ hX
    refine sum_le_sum fun n _ => ?_
    split
    · rename_i hn
      rw [oneIf_true (show far D a K n from hn),mul_one]
    · rename_i hn
      rw [oneIf_false (show ¬far D a K n from hn),mul_zero]

  let survives (D : Set ℕ) (a : ℕ → ℕ) (n : ℕ) :=
    ¬ ∃ q ∈ D, q ≤ n ∧ n ≡ a q [MOD q]

  have all_hits {D : Set ℕ} {a : ℕ → ℕ} (hs : residue_system D a)
      {K N : ℕ} (hk : K ≤ N) (n : ℕ) (hn : old D a N n) :
      survives D a n ∨ bounded_hits D a K n ∨ far D a K n := by
    classical
    by_cases h : ∃ q ∈ D, q ≤ n ∧ n ≡ a q [MOD q]
    swap
    · exact Or.inl h
    let q := Nat.find h
    obtain ⟨hq,hqn,he⟩ := Nat.find_spec h
    have hp := (hs q hq).1
    have hv : earliest D a q n := fun p hd hlt hc =>
      Nat.find_min h hlt ⟨hd,hlt.le.trans hqn,hc⟩
    have hN : N < q := lt_of_not_ge fun hle => hn ⟨q,mem_trunc.mpr ⟨⟨hp,hle⟩,hq⟩,he⟩
    right
    by_cases hu : K*q ≤ n
    · exact Or.inr ⟨q,hq,hk.trans_lt hN,hu,he,hv⟩
    have hj : 1 ≤ n/q := Nat.div_pos hqn hp
    have hj' : n/q ≤ K := le_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr (lt_of_not_ge hu))
    have ht : endpoint a (n/q) q = n := by
      have he' : n%q = a q := Eq.trans he (Nat.mod_eq_of_lt (hs q hq).2)
      unfold endpoint
      rw [mul_comm,←he',Nat.div_add_mod]
    refine Or.inl ⟨n/q,mem_Icc.mpr ⟨hj,hj'⟩,q,⟨hq,?_⟩,ht⟩
    rw [ht]
    exact hv

  have convergence (hb : H1) (hu : H2) {D : Set ℕ} {a : ℕ → ℕ}
      (hs : residue_system D a) :
      Set.HasLogDensity {n | survives D a n} (1 - ⨆ N, density D a N) := by
    classical
    refine normalized_density _ _ fun ε he => ?_
    let δ := ε/4
    let d := ⨆ N, density D a N
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨K,hk,hf⟩ := far_small hu hs hδ
    have hsup : Tendsto (density D a) atTop (𝓝 d) :=
      tendsto_atTop_ciSup (density_mono D a) (density_bdd D a)
    obtain ⟨N,hkN,hN⟩ := ((eventually_ge_atTop K).and
      (hsup.eventually (lt_mem_nhds (sub_lt_self d hδ)))).exists
    have hn : density D a N ≤ d := le_ciSup (density_bdd D a) N
    have hm : 0 < N.factorial := Nat.factorial_pos _
    have hc := cyc_old D a N
    have hvol : vol N.factorial (old D a N) = 1 - density D a N :=
      vol_compl hm (sieve D a N)
    have htop := (harm_top.const_mul_atTop hδ).eventually
      (eventually_ge_atTop (harm N + harm N.factorial))
    filter_upwards [hf,bounded_small hb hs hk hδ,htop] with X h₁ h₂ h₃
    have hlow := periodic_lower hm hc X
    have hupp := periodic_upper hm hc X
    rw [hvol] at hlow hupp
    have hadd : weighted (survives D a) X ≤ weighted (old D a N) X + harm N := by
      have hX := weighted_subset (· ≤ N) X (Icc 1 N) (fun _ h h' =>
        mem_Icc.mpr ⟨(mem_Icc.mp h).1,h'⟩)
      refine le_trans ?_ (add_le_add_right hX _)
      apply weight_cover
      intro n h
      by_cases hn : n ≤ N
      · exact Or.inr hn
      left
      rintro ⟨q,hq,heq⟩
      obtain ⟨⟨_,hqN⟩,hD⟩ := mem_trunc.mp hq
      exact h ⟨q,hD,hqN.trans (by omega),heq⟩
    have hsub : weighted (old D a N) X ≤ weighted (survives D a) X +
        (weighted (bounded_hits D a K) X + weighted (far D a K) X) := by
      have h := weight_cover (A := fun n => bounded_hits D a K n ∨ far D a K n)
        (B := bounded_hits D a K) (C := far D a K) (fun _ h => h) X
      exact (weight_cover (all_hits hs hkN) X).trans (add_le_add_right h _)
    have h₄ := mul_le_mul_of_nonneg_right hn (harm_nn X)
    have h₅ := mul_le_mul_of_nonneg_right hN.le (harm_nn X)
    change harm N + harm N.factorial ≤ δ * harm X at h₃
    change |weighted (survives D a) X - (1-d) * harm X| ≤ ε * harm X
    rw [show ε = 4 * δ from by unfold δ; ring,abs_le]
    have h₆ := mul_nonneg hδ.le (harm_nn X)
    constructor <;> linarith [harm_nn N,harm_nn N.factorial]

  have normalize_residue (n : ℕ → ℕ) (z : ℕ → ℤ) (hn : ∀ i, 0 < n i)
      (hm : StrictMono n) :
      ∃ a : ℕ → ℕ, residue_system (Set.range n) a ∧
        {x : ℕ | ∀ i, (x:ℤ) < n i ∨ ¬ ((x:ℤ) ≡ z i [ZMOD n i])} =
          {x | survives (Set.range n) a x} := by
    let a : ℕ → ℕ := fun q => (z (Function.invFun n q) % q).toNat
    have hi (i : ℕ) : 0 < (n i:ℤ) := by exact_mod_cast hn i
    have ha (i : ℕ) : (a (n i):ℤ) = z i % n i := by
      unfold a
      rw [Function.leftInverse_invFun hm.injective i,Int.toNat_of_nonneg
        (Int.emod_nonneg _ (hi i).ne')]
    have he (i x : ℕ) : x ≡ a (n i) [MOD n i] ↔ (x:ℤ) ≡ z i [ZMOD n i] := by
      rw [← Int.natCast_modEq_iff,ha]
      unfold Int.ModEq
      rw [Int.emod_emod]
    refine ⟨a,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      refine ⟨hn i,?_⟩
      have h := Int.emod_lt_of_pos (z i) (hi i)
      rw [← ha] at h
      exact_mod_cast h
    · ext x
      change (∀ i, (x:ℤ) < n i ∨ ¬ ((x:ℤ) ≡ z i [ZMOD n i])) ↔ survives _ a x
      constructor
      · rintro h ⟨_,⟨i,rfl⟩,hle,hq⟩
        exact ((h i).resolve_left (not_lt.mpr (by exact_mod_cast hle))) ((he i x).mp hq)
      · intro h i
        by_cases ht : (x:ℤ) < n i
        · exact Or.inl ht
        exact Or.inr fun hq => h ⟨n i,⟨i,rfl⟩,by exact_mod_cast le_of_not_gt ht,(he i x).mpr hq⟩
  intro hb hu n z h0 hm
  have hn (i : ℕ) : 0 < n i := (show 0 < n 0 by omega).trans_le (hm.monotone (Nat.zero_le i))
  obtain ⟨a,hs,he⟩ := normalize_residue n z hn hm
  rw [he]
  exact ⟨_,convergence hb hu hs⟩

end OMA.R_Erdos25_erdos_25_R2_H2_R1
