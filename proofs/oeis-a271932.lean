import OMAStatements.S_oeis_a271932


open PowerSeries OMA.S_oeis_a271932
namespace Series271932
noncomputable section

-- Put G = X H. The fixed-point equation becomes H^p = F(H).
-- F gains a degree of precision, while taking the p-th power multiplies
-- the next unknown coefficient by p. Reduction modulo p gives integrality.
def V (p : ℕ) (H : ℤ⟦X⟧) := 1 + C (p : ℤ) * X * H^p
def U (p : ℕ) (H : ℤ⟦X⟧) := X^p * V p H
def F (p : ℕ) (H : ℤ⟦X⟧) := V p H * subst (U p H) H

def b (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 =>
    let K : ℤ⟦X⟧ := mk fun j => if j < n+1 then b p j else 0
    coeff (n+1) (F p K - K^p) / p

end
end Series271932

set_option maxHeartbeats 600000 in
open Series271932 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271932.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have u (H : ℤ⟦X⟧) : constantCoeff (U p H) = 0 := by simp [U,hp.ne_zero]
  have s (H : ℤ⟦X⟧) : HasSubst (U p H) := HasSubst.of_constantCoeff_zero' (u H)
  have changeVar (H K : ℤ⟦X⟧) : compSeries K (U p H) = subst (U p H) K := by
    ext n
    rw [compSeries,coeff_mk,coeff_subst' (s H)]
    symm
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
    · simp
    intro i hi
    by_contra h
    have t := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (u H)) i) n
      (by simp at h; lia)
    exact hi (by simp [t])
  have divisible (K : ℤ⟦X⟧) (n : ℕ) : (p : ℤ) ∣ coeff n (F p K - K^p) := by
    let φ := PowerSeries.map (Int.castRingHom (ZMod p))
    have e : φ (F p K - K^p) = 0 := by
      have t : PowerSeries.map (frobenius (ZMod p) p) (expand p hp.ne_zero (φ K)) = (φ K)^p :=
        MvPowerSeries.map_frobenius_expand p hp.ne_zero
      rw [map_sub,map_pow,← t,ZMod.frobenius_zmod,F,map_mul]
      have w : φ (V p K) = 1 := by
        simp only [φ,V,map_add,map_one,map_mul,map_C,Int.coe_castRingHom,Int.cast_natCast,
          ZMod.natCast_self,map_zero,zero_mul,add_zero]
      rw [w,one_mul,show φ (subst (U p K) K) = subst (φ (U p K)) (φ K) from map_subst (s K) K,
          U,map_mul,w,mul_one,expand_apply]
      simp [φ]
    simpa only [φ,coeff_map,Int.coe_castRingHom,map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] using congr(coeff n $e)
  let H : ℤ⟦X⟧ := mk (b p)
  have c : constantCoeff H = 1 := by simp [H,b]
  have fix : H^p = F p H := by
    ext m
    cases m with
    | zero =>
      rw [F,← changeVar]
      simp [coeff_zero_eq_constantCoeff_apply,V,c]
      simp [compSeries,H,b]
    | succ n =>
      let K : ℤ⟦X⟧ := mk fun j => if j < n+1 then b p j else 0
      have k : constantCoeff K = 1 := by simp [K,b]
      have t : X^(n+1) ∣ H-K := X_pow_dvd_iff.mpr fun j hj => by simp only [H,K,map_sub,coeff_mk,if_pos hj,sub_self]
      have v : X^(n+2) ∣ V p H - V p K := by
        rw [V,V,add_sub_add_left_eq_sub,← mul_sub,mul_assoc,pow_succ' _ (n+1)]
        exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (t.trans (sub_dvd_pow_sub_pow _ _ _))) _
      have a : X^(n+2) ∣ U p H - U p K := by
        rw [U,U,← mul_sub]
        exact dvd_mul_of_dvd_right v _
      have w : X^(n+2) ∣ subst (U p H) H - subst (U p K) K := by
        rw [← sub_add_sub_cancel _ (subst (U p H) K)]
        apply dvd_add
        · obtain ⟨f,hf⟩ := t
          rw [← subst_sub (s H),hf,subst_mul (s H),subst_pow (s H),subst_X (s H),U,mul_pow,← pow_mul]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (pow_dvd_pow _ (by nlinarith [hp.two_le])) _) _
        apply X_pow_dvd_iff.mpr
        intro j hj
        rw [map_sub,sub_eq_zero,coeff_subst' (s H),coeff_subst' (s K)]
        apply finsum_congr
        intro i
        have z := X_pow_dvd_iff.mp (a.trans (sub_dvd_pow_sub_pow _ _ i)) j hj
        rw [map_sub,sub_eq_zero] at z
        rw [z]
      have y : X^(n+2) ∣ F p H - F p K := by
        rw [F,F,← sub_add_sub_cancel _ (V p H * subst (U p K) K),← mul_sub,← sub_mul]
        exact dvd_add (dvd_mul_of_dvd_right w _) (dvd_mul_of_dvd_left v _)
      have fy := X_pow_dvd_iff.mp y (n+1) (by lia)
      rw [map_sub,sub_eq_zero] at fy
      rw [fy]
      suffices coeff (n+1) (H^p) - coeff (n+1) (K^p) = coeff (n+1) (F p K) - coeff (n+1) (K^p) from sub_left_inj.mp this
      rw [← map_sub,← map_sub,← (Commute.all H K).mul_geom_sum₂]
      obtain ⟨f,hf⟩ := t
      have r : constantCoeff f = coeff (n+1) (F p K - K^p) / p := by
        have j := congr(coeff (n+1) $hf)
        rw [map_sub,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply] at j
        rw [← j]
        simp [H,K,b]
      rw [hf,mul_assoc]
      simpa [coeff_X_pow_mul',coeff_zero_eq_constantCoeff_apply,c,k,r] using
        Int.ediv_mul_cancel (divisible K (n+1))
  refine ⟨X*H,by simp,by simp [coeff_zero_eq_constantCoeff_apply,c],?_⟩
  rw [mul_pow,show X^p+C (p : ℤ)*X*(X^p*H^p) = U p H by unfold U V;ring,
    changeVar,subst_mul (s H),subst_X (s H),fix]
  simp [U,F,mul_assoc]
