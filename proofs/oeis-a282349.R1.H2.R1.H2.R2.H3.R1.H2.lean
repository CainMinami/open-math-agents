import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Square-class step in the reduction by @yxchen-leo.

/-!
To change a unit value of the form within its square class, multiply all
three inputs by 1 + px (by 1 + 4x at p = 2). After dividing off the fixed
unit digits the change is a permutation polynomial. This works at the
final precision directly, without a digit-by-digit lifting construction.
Above the tested valuations we take out a square factor first.
-/

namespace OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H2

private def digits (p : ℕ) := if p = 2 then 3 else 1

/-- A quadratic with unit linear term and p-divisible quadratic term permutes
every prime-power ring. Use the divided difference to prove injectivity. -/
private theorem permute {p z a b : ℕ} (hp : p.Prime)
    (hz : ¬p ∣ z) (ha : ¬p ∣ a) (hb : p ∣ b)
    (n c v : ℕ) : ∃ x : ℕ, c + z*(x*(a+b*x)) ≡ v [MOD p^n] := by
  have pos := pow_pos hp.pos n
  let f : Fin (p^n) → Fin (p^n) := fun x =>
    ⟨(c + z*(x.val*(a+b*x.val))) % p^n, Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro x y h
    have e : c + z*(x.val*(a+b*x.val)) ≡ c + z*(y.val*(a+b*y.val)) [MOD p^n] :=
      congrArg Fin.val h
    have e' := Nat.ModEq.cancel_left_of_coprime (hp.coprime_pow_of_not_dvd hz).symm
      (Nat.ModEq.add_left_cancel' c e)
    have e'' : x.val*(a+b*(x.val+y.val)) ≡ y.val*(a+b*(x.val+y.val)) [MOD p^n] := by
      calc
        _ = x.val*(a+b*x.val) + b*x.val*y.val := by ring
        _ ≡ y.val*(a+b*y.val) + b*x.val*y.val [MOD p^n] := e'.add_right _
        _ = _ := by ring
    have nd : ¬p ∣ a + b*(x.val+y.val) := fun h' =>
      ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hb (x.val+y.val))).mpr h')
    have last := Nat.ModEq.cancel_right_of_coprime
      (hp.coprime_pow_of_not_dvd nd).symm e''
    exact Fin.ext ((Nat.mod_eq_of_lt x.isLt).symm.trans
      (Eq.trans last (Nat.mod_eq_of_lt y.isLt)))
  obtain ⟨x,h⟩ := Finite.surjective_of_injective inj ⟨v % p^n, Nat.mod_lt _ pos⟩
  exact ⟨x.val, congrArg Fin.val h⟩

private theorem square {p z v : ℕ} (hp : p.Prime) (hv : ¬p ∣ v)
    (he : z ≡ v [MOD p^digits p]) (n : ℕ) :
    ∃ l : ℕ, z*l^2 ≡ v [MOD p^n] := by
  have he1 := he.of_dvd (show p ∣ p^digits p from
    dvd_pow_self _ (by unfold digits; split <;> decide))
  have hz : ¬p ∣ z := fun h => hv (Nat.modEq_zero_iff_dvd.mp (he1.symm.trans h.modEq_zero_nat))
  obtain ⟨a,b,u,ha,hb,hu⟩ :
      ∃ a b u : ℕ, ¬p ∣ a ∧ p ∣ b ∧
        ∀ x : ℕ, (1+u*x)^2 = 1+p^digits p*(x*(a+b*x)) := by
    by_cases h : p = 2
    · subst p
      refine ⟨1,2,4,by decide,dvd_refl _,fun x => ?_⟩
      simp only [digits, if_true]
      ring
    · refine ⟨2,p,p,fun h' => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'),
        dvd_refl _,fun x => ?_⟩
      simp only [digits, if_neg h]
      ring
  let m := p^digits p
  obtain ⟨x,hx⟩ := permute hp hz ha hb n (z/m) (v/m)
  refine ⟨1+u*x, ?_⟩
  calc
    _ = z%m + m*(z/m + z*(x*(a+b*x))) := by
      rw [hu, mul_add m, ← add_assoc, Nat.mod_add_div]
      dsimp [m]
      ring
    _ ≡ v%m + m*(v/m) [MOD p^n] := by
      rw [show z%m = v%m from he]
      exact (hx.mul_left m).add_left _
    _ = v := Nat.mod_add_div _ _

private def Q (A B C h x y z : ℕ) := h*(A*x^2+B*y^2+C*z^2)

private lemma scale (A B C h x y z l : ℕ) :
    Q A B C h (x*l) (y*l) (z*l) = Q A B C h x y z * l^2 := by
  unfold Q
  ring

private theorem lift {A B C h r p d : ℕ} (hp : p.Prime)
    (check : ∀ k u : ℕ, k ≤ d+1 → u < p^digits p → u%p ≠ 0 →
      p^k*u ≡ r [MOD p^(min d (k+digits p))] →
      ∃ x y z : ℕ, Q A B C h x y z ≡ p^k*u [MOD p^(k+digits p)])
    (n t : ℕ) (hr : t ≡ r [MOD p^d]) :
    ∃ x y z : ℕ, Q A B C h x y z ≡ t [MOD p^n] := by
  by_cases ht : t = 0
  · exact ⟨0,0,0,by simp [Q,ht,Nat.ModEq]⟩
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht p hp.ne_one
  clear ht
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j ≤ d+1
    · let u := v % p^digits p
      have hu : u ≡ v [MOD p^digits p] := Nat.mod_modEq _ _
      have nd : u%p ≠ 0 := by
        have h' := hu.of_dvd (show p ∣ p^digits p from
          dvd_pow_self _ (by unfold digits; split <;> decide))
        exact fun hz => hv (Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm h') hz))
      have l := hu.mul_left' (p^j)
      rw [← pow_add] at l
      have hm := (l.of_dvd (pow_dvd_pow p (min_le_right d (j+digits p)))).trans
        (hr.of_dvd (pow_dvd_pow p (min_le_left d (j+digits p))))
      obtain ⟨x,y,z,eq⟩ := check j u small (Nat.mod_lt _ (pow_pos hp.pos _)) nd hm
      have ef := eq.trans l
      rw [pow_add] at ef
      have div : p^j ∣ Q A B C h x y z := Nat.modEq_zero_iff_dvd.mp
        ((ef.of_mul_right _).trans (dvd_mul_right _ _).modEq_zero_nat)
      obtain ⟨w,hw⟩ := div
      rw [hw] at ef
      obtain ⟨l,hl⟩ := square hp hv (Nat.ModEq.mul_left_cancel' (pow_ne_zero j hp.ne_zero) ef) n
      exact ⟨x*l,y*l,z*l, by rw [scale,hw,mul_assoc]; exact hl.mul_left _⟩
    · have zero (i : ℕ) (hi : d ≤ i) : p^i*v ≡ 0 [MOD p^d] :=
        (dvd_mul_of_dvd_left (pow_dvd_pow p hi) v).modEq_zero_nat
      obtain ⟨x,y,z,hx⟩ := ih (j-2) (by omega)
        ((zero _ (by omega)).trans ((zero j (by omega)).symm.trans hr))
      refine ⟨x*p,y*p,z*p, ?_⟩
      rw [scale]
      have hh := hx.mul_right (p^2)
      rw [mul_right_comm (p^(j-2)) v, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ j)] at hh
      exact hh


private theorem bound {A B C h m t : ℕ} (ht : t < m)
    (ex : ∃ x y z : ℕ, Q A B C h x y z ≡ t [MOD m]) :
    ∃ x y z : ℕ, x < m ∧ y < m ∧ z < m ∧ (h*(A*x^2+B*y^2+C*z^2))%m=t := by
  obtain ⟨x,y,z,e⟩ := ex
  have pos := Nat.zero_lt_of_lt ht
  refine ⟨x%m,y%m,z%m,Nat.mod_lt _ pos,Nat.mod_lt _ pos,Nat.mod_lt _ pos,?_⟩
  have sq (a b : ℕ) := ((Nat.mod_modEq b m).pow 2).mul_left a
  have eq := ((((sq A x).add (sq B y)).add (sq C z)).mul_left h).trans e
  exact Eq.trans eq (Nat.mod_eq_of_lt ht)

theorem main : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro A B C h r check m b hm t ht hr
  apply bound ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lift Nat.prime_two (check 2 8 (by decide)) 12 t hr
  · exact lift Nat.prime_three (check 3 5 (by decide)) 7 t hr
  · exact lift (by decide : Nat.Prime 5) (check 5 1 (by decide)) 3 t hr

end OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H2

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H2 :=
  OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H2.main
