import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib
/-! Universal weighted angular charge inequality, exact finite cost accounting. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
section
namespace Astra2.BenzenoidOneInterior
noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ
lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)
end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior
lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))
lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith
end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFormalFourierCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
noncomputable def invWeight (L:List (ℝ×ℝ)):ℝ := (L.map fun x=> x.1⁻¹).sum
noncomputable def sumAngle (L:List (ℝ×ℝ)):ℝ := (L.map Prod.snd).sum
noncomputable def sumCharge (L:List (ℝ×ℝ)):ℝ := (L.map fun x=> x.1*rgap x.2).sum
lemma invWeight_nonneg (L:List (ℝ×ℝ))(h:∀ x∈L,0< x.1):0≤ invWeight L := by
  induction L with
  | nil=> simp [invWeight]
  | cons x L ih=>
    have H:=inv_nonneg.mpr (h x (by simp)).le
    have I:=ih (fun y hy=> h y (List.mem_cons_of_mem _ hy))
    exact add_nonneg H I
lemma invWeight_pos (L:List (ℝ×ℝ))(h:∀ x∈L,0< x.1)(hne:L≠[]):0< invWeight L := by
  cases L with
  | nil=> contradiction
  | cons x L=>
    have H:=inv_pos.mpr (h x (by simp))
    have I:=invWeight_nonneg L (fun y hy=> h y (List.mem_cons_of_mem _ hy))
    exact add_pos_of_pos_of_nonneg H I
lemma sumCharge_nonneg (L:List (ℝ×ℝ))(h:∀ x∈L,0< x.1):0≤ sumCharge L := by
  induction L with
  | nil=> simp [sumCharge]
  | cons x L ih=>
    exact add_nonneg (mul_nonneg (h x (by simp)).le (rgap_nonneg x.2))
      (ih (fun y hy=> h y (List.mem_cons_of_mem _ hy)))
theorem weighted_gap_list (L:List (ℝ×ℝ))(h:∀ x∈L,0< x.1):
    rgap (sumAngle L)≤ invWeight L*sumCharge L := by
  induction L with
  | nil=> simp [sumAngle,invWeight,sumCharge,rgap]
  | cons x L ih=>
    have hx:0< x.1:=h x (by simp)
    have ht:∀ y∈L,0< y.1:=fun y hy=> h y (List.mem_cons_of_mem _ hy)
    by_cases hL:L=[]
    · subst L
      simp only [sumAngle,invWeight,sumCharge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [←mul_assoc,inv_mul_cancel₀ (ne_of_gt hx),one_mul]
    have hR:0< invWeight L:=invWeight_pos L ht hL
    have I:=ih ht
    have H:=star_gap_two x.1⁻¹ (invWeight L) x.2 (sumAngle L) (inv_pos.mpr hx) hR
    have nonneg:0≤(x.1⁻¹+invWeight L)/invWeight L:=by positivity
    change rgap (x.2+sumAngle L)≤(x.1⁻¹+invWeight L)*(x.1*rgap x.2+sumCharge L)
    calc
      _≤((x.1⁻¹+invWeight L)/x.1⁻¹)*rgap x.2+((x.1⁻¹+invWeight L)/invWeight L)*rgap (sumAngle L):=H
      _≤((x.1⁻¹+invWeight L)/x.1⁻¹)*rgap x.2+((x.1⁻¹+invWeight L)/invWeight L)*(invWeight L*sumCharge L):=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left I nonneg)
      _= _:=by
        have E1:(x.1⁻¹+invWeight L)/x.1⁻¹=(x.1⁻¹+invWeight L)*x.1 := by rw [div_eq_mul_inv,inv_inv]
        have E2:((x.1⁻¹+invWeight L)/invWeight L)*(invWeight L*sumCharge L)=
            (x.1⁻¹+invWeight L)*sumCharge L := by
          rw [←mul_assoc,div_mul_cancel₀ _ (ne_of_gt hR)]
        rw [E1,E2]
        ring
theorem weighted_gap_list_unit (L:List (ℝ×ℝ))(h:∀ x∈L,0< x.1)(hR:invWeight L≤1):
    rgap (sumAngle L)≤ sumCharge L := by
  exact (weighted_gap_list L h).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (sumCharge_nonneg L h))
end Astra2.BenzenoidFormalFourierCertificate
end

section
namespace Astra2.BenzenoidFormalFourierCertificate
open Astra2.BenzenoidOneInterior
abbrev CostBook := List (ℕ×ℚ)
abbrev Subcharge := ℝ×ℝ×CostBook
abbrev Charge := ℝ×ℝ×List Subcharge
noncomputable def costValue (f:ℕ→ℝ)(C:CostBook):ℝ := (C.map fun x=>(x.2:ℝ)*f x.1).sum
def subchargeGood (p a:ℕ→ℝ)(d:ℝ)(y:Subcharge):Prop :=
  0<y.1 ∧ d*y.1≤costValue p y.2.2 ∧
  ∀ z∈y.2.2,0≤z.2 ∧ Real.cos (y.2.1)=Real.cos (a z.1)
def chargeGood (p a:ℕ→ℝ)(x:Charge):Prop :=
  0≤x.1 ∧ x.2.1=(x.2.2.map fun y=>y.2.1).sum ∧
  (x.2.2.map fun y=>y.1⁻¹).sum≤1 ∧
  ∀ y∈x.2.2,subchargeGood p a x.1 y
def chargeCosts (x:Charge):CostBook := x.2.2.flatMap fun y=>y.2.2
def bookCosts (L:List Charge):CostBook := L.flatMap chargeCosts
noncomputable def chargeDebt (x:Charge):ℝ := x.1*rgap x.2.1
noncomputable def bookDebt (L:List Charge):ℝ := (L.map chargeDebt).sum
end Astra2.BenzenoidFormalFourierCertificate
end

section
namespace Astra2.BenzenoidFormalFourierCertificate
open Astra2.BenzenoidOneInterior
lemma costValue_append (f:ℕ→ℝ)(L R:CostBook):costValue f (L++R)=costValue f L+costValue f R := by
  simp [costValue]
lemma costValue_gap_factor (p a:ℕ→ℝ)(C:CostBook)(g:ℝ)
    (h:∀ z∈C,Real.cos g=Real.cos (a z.1)):
    costValue (fun i=> p i*rgap (a i)) C=costValue p C*rgap g := by
  induction C with
  | nil=> simp [costValue]
  | cons z C ih=>
    have H:=h z (by simp)
    have E:rgap (a z.1)=rgap g:=by simp [rgap,H]
    change (z.2:ℝ)*(p z.1*rgap (a z.1))+costValue (fun i=> p i*rgap (a i)) C=
      ((z.2:ℝ)*p z.1+costValue p C)*rgap g
    rw [E,ih (fun u hu=> h u (List.mem_cons_of_mem _ hu))]
    ring
theorem subcharge_sound (p a:ℕ→ℝ)(d:ℝ)(y:Subcharge)(h:subchargeGood p a d y):
    d*(y.1*rgap y.2.1)≤ costValue (fun i=> p i*rgap (a i)) y.2.2 := by
  rw [costValue_gap_factor p a y.2.2 y.2.1 (fun z hz=>(h.2.2 z hz).2),←mul_assoc]
  exact mul_le_mul_of_nonneg_right h.2.1 (rgap_nonneg _)
lemma subcharges_sound (p a:ℕ→ℝ)(d:ℝ)(L:List Subcharge)(h:∀ y∈L,subchargeGood p a d y):
    d*(L.map fun y=> y.1*rgap y.2.1).sum≤ costValue (fun i=> p i*rgap (a i)) (L.flatMap fun y=> y.2.2) := by
  induction L with
  | nil=> simp [costValue]
  | cons y L ih=>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,costValue_append,mul_add]
    exact add_le_add (subcharge_sound p a d y (h y (by simp)))
      (ih (fun z hz=> h z (List.mem_cons_of_mem _ hz)))
theorem charge_sound (p a:ℕ→ℝ)(x:Charge)(h:chargeGood p a x):
    chargeDebt x≤ costValue (fun i=> p i*rgap (a i)) (chargeCosts x) := by
  rcases h with ⟨hd,hangle,hweight,hsub⟩
  let L:=x.2.2.map (fun y=>(y.1,y.2.1))
  have H:∀ y∈L,0< y.1 := by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
    exact (hsub z hz).1
  have E:invWeight L≤1 := by simpa [L,invWeight,List.map_map,Function.comp_def] using hweight
  have G:=weighted_gap_list_unit L H E
  have A:sumAngle L=x.2.1 := by simpa [L,sumAngle,List.map_map,Function.comp_def] using hangle.symm
  have C:sumCharge L=(x.2.2.map fun y=> y.1*rgap y.2.1).sum := by simp [L,sumCharge,List.map_map,Function.comp_def]
  rw [A,C] at G
  exact (mul_le_mul_of_nonneg_left G hd).trans (subcharges_sound p a x.1 x.2.2 hsub)
theorem book_sound (p a:ℕ→ℝ)(L:List Charge)(h:∀ x∈L,chargeGood p a x):
    bookDebt L≤ costValue (fun i=> p i*rgap (a i)) (bookCosts L) := by
  induction L with
  | nil=> simp [bookDebt,bookCosts,costValue]
  | cons x L ih=>
    change chargeDebt x+bookDebt L≤ costValue (fun i=> p i*rgap (a i)) (chargeCosts x++bookCosts L)
    rw [costValue_append]
    exact add_le_add (charge_sound p a x (h x (by simp))) (ih (fun z hz=> h z (List.mem_cons_of_mem _ hz)))
theorem certificate_nonneg (p a:ℕ→ℝ)(P:CostBook)(L:List Charge)
    (hp:∀ i,0≤ p i)(hL:∀ x∈L,chargeGood p a x)
    (hpay:∀ f:ℕ→ℝ,(∀ i,0≤ f i)→costValue f (bookCosts L)≤ costValue f P):
    0≤ costValue (fun i=> p i*rgap (a i)) P-bookDebt L := by
  apply sub_nonneg.mpr
  exact (book_sound p a L hL).trans (hpay _ (fun i=> mul_nonneg (hp i) (rgap_nonneg _)))
end Astra2.BenzenoidFormalFourierCertificate
end

section
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
open Astra2.BenzenoidFormalFourierCertificate Astra2.BenzenoidOneInterior
theorem h2_literal : H2 := by
  intro p a P L
  dsimp only
  intro hp hL hpay
  have G:=certificate_nonneg p a P L hp hL hpay
  change 0 ≤ costValue (fun i=>p i*rgap (a i)) P-bookDebt L
  exact G
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.h2_literal
