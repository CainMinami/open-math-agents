import OMAReductions.R_oeis_a141833_R1_H2_R2
import Mathlib

/-! Adding one quotient preserves coprimality and the bound. -/

open OMA.S_oeis_a141833

private theorem fuel (f a b : ℕ) (h : b ≤ f) : quotsAux f a b = quots a b := by
  induction b using Nat.strong_induction_on generalizing a f with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      cases f <;> simp [quots, quotsAux]
    · cases f with
      | zero => omega
      | succ f =>
        have hl := Nat.mod_lt a (by omega : 0 < b)
        have eq : quots a b = (a/b) :: quotsAux (b-1) b (a%b) := by
          unfold quots
          cases b with
          | zero => contradiction
          | succ b => rw [quotsAux, if_neg (by omega)]; rfl
        rw [eq, quotsAux, if_neg hb, ih _ hl _ _ (by omega), ih _ hl _ _ (by omega)]

theorem prepend :
    ∀ u v q : ℕ, 1 ≤ v → v < u → Nat.Coprime v u →
    (quots u v).foldr max 0 ≤ 5 → 1 ≤ q → q ≤ 5 →
    1 ≤ u ∧ u < q*u+v ∧ Nat.Coprime u (q*u+v) ∧
      (quots (q*u+v) u).foldr max 0 ≤ 5 := by
  intro u v q hv hu hcop hq h1 h5
  have hlt := Nat.mul_le_mul_right u h1
  have hm : (q*u+v)%u = v := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  have hd : (q*u+v)/u = q := by
    rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hu,zero_add]
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hm]
    exact hcop
  · rw [← fuel (u+1) _ _ (by omega), quotsAux, if_neg (by omega), hm, hd,
        fuel _ _ _ hu.le, List.foldr_cons]
    exact max_le h5 hq

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R2.H2 := prepend
