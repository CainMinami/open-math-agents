import OMAStatements.S_mo_437994_c2

open Polynomial OMA.S_mo_437994_c2

namespace SepticProof

noncomputable section

variable {R : Type} [CommRing R]

/- 先在任意整环上证明加权和的七次方程。 -/
def form (D L M N T : R) : R[X] :=
  X^7 - (C (14*D) * X^4 + C (7*L) * X^3 + C (14*M) * X^2 +
    C (7*(N + D^2)) * X + C (T + 7*D*L))

def orbit (a b c : R) : R[X] :=
  form (a*b*c) (a^3*b+b^3*c+c^3*a) (a^3*c^2+b^3*a^2+c^3*b^2)
    (a^5*c+b^5*a+c^5*b) (a^7+b^7+c^7)

lemma at_sum (a b c : R) : (orbit a b c).eval (a+b+c) = 0 := by
  simp only [orbit, form, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

lemma twist (a b c w : R) (hw : w^7 = 1) :
    orbit (w*a) (w^4*b) (w^2*c) = orbit a b c := by
  have h14 : w^14 = 1 := by rw [show 14 = 7 * 2 by decide, pow_mul, hw, one_pow]
  have h21 : w^21 = 1 := by rw [show 21 = 7 * 3 by decide, pow_mul, hw, one_pow]
  have h28 : w^28 = 1 := by rw [show 28 = 7 * 4 by decide, pow_mul, hw, one_pow]
  unfold orbit
  congr 1 <;> ring_nf <;> simp [hw, h14, h21, h28] <;> ring

lemma form_monic [Nontrivial R] (D L M N T : R) : (form D L M N T).Monic := by
  unfold form
  apply monic_of_natDegree_le_of_coeff_eq_one 7
  · compute_degree!
  · simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
    norm_num


lemma split_seven {S : Type} [CommRing S] [IsDomain S] (P : S[X])
    (hm : P.Monic) (hd : P.natDegree ≤ 7) (v : Fin 7 → S) (hv : Function.Injective v)
    (hr : ∀ i, P.eval (v i) = 0) :
    P = ∏ i, (X - C (v i)) := by
  classical
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C v _) hm
  · let l := (Finset.univ : Finset (Fin 7)).val.map v
    have hnd : l.Nodup := Multiset.Nodup.map hv Finset.univ.nodup
    have hsub : l ≤ P.roots := by
      rw [Multiset.le_iff_subset hnd]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_roots hm.ne_zero).mpr (hr i)
    have hdiv := (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero l).mpr hsub
    unfold l at hdiv
    rw [Multiset.map_map] at hdiv
    exact hdiv
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
    simpa using hd

/- 将第一项暂时换成不定元，保证七个根互异。最后代入时允许重根。 -/
lemma orbit_map {S : Type} [CommRing S] (φ : R →+* S) (a b c : R) :
    (orbit a b c).map φ = orbit (φ a) (φ b) (φ c) := by
  simp only [orbit, form, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_C, map_X]
  simp only [_root_.map_mul, _root_.map_add, _root_.map_pow,
    map_ofNat]

set_option maxHeartbeats 300000 in
lemma orbit_split (a b c ζ : ℂ) (hz : IsPrimitiveRoot ζ 7) :
    orbit a b c = ∏ i : Fin 7,
      (X - C (ζ^i.val*a + ζ^(4*i.val)*b + ζ^(2*i.val)*c)) := by
  let v (i : Fin 7) : ℂ[X] :=
    C (ζ^i.val)*X + C (ζ^(4*i.val)*b) + C (ζ^(2*i.val)*c)
  have inj : Function.Injective v := by
    intro i l hil
    apply Fin.ext
    apply hz.pow_inj i.isLt l.isLt
    have h1 := congrArg (fun P : ℂ[X] => P.coeff 1) hil
    simp only [v, coeff_add, coeff_C_mul_X, coeff_C] at h1
    simpa using h1
  have hr (i : Fin 7) : (orbit X (C b) (C c)).eval (v i) = 0 := by
    let w := C (ζ^i.val)
    have hw : w^7 = (1 : ℂ[X]) := by
      dsimp [w]
      rw [← map_pow, pow_right_comm, hz.pow_eq_one, one_pow, map_one]
    have he : v i = w*X + w^4*C b + w^2*C c := by
      simp only [v, w, pow_mul', map_mul, map_pow]
    rw [he, ← twist X (C b) (C c) w hw]
    exact at_sum _ _ _
  have hd : (orbit X (C b) (C c)).natDegree ≤ 7 := by
    unfold orbit form
    compute_degree!
  have H := split_seven (orbit X (C b) (C c)) (form_monic _ _ _ _ _) hd v inj hr
  have H' := congrArg (Polynomial.map (evalRingHom a)) H
  rw [orbit_map, Polynomial.map_prod] at H'
  have ev (P : ℂ[X]) : evalRingHom a P = P.eval a := rfl
  simp only [ev, eval_X, eval_C, Polynomial.map_sub, map_X,
    map_C, v, eval_add, eval_mul] at H'
  exact H'


/- 移位后的循环三次式。 -/
lemma seed (n s : ℂ) :
    ∃ A B G : ℂ, e n s = A+B+G ∧ f n s = A*B+B*G+G*A ∧
      d n s = A*B*G ∧ j n s = A*B^2+B*G^2+G*A^2 := by
  let P : ℂ[X] := X^3 - C n * X^2 + C (n-3) * X + 1
  have hd : P.natDegree = 3 := by unfold P; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have he : x^3 - n*x^2 + (n-3)*x + 1 = 0 := by
    simpa [IsRoot, P] using hx
  let y := x^2 - n*x + n - 2
  let z := n - x - y
  refine ⟨x+s, y+s, z+s, ?_, ?_, ?_, ?_⟩
  · unfold e z
    ring
  · unfold f z y
    linear_combination -(n-x-1) * he
  · unfold d z y
    linear_combination -(n*s-s-x^2+x*(n-s-1)+1) * he
  · unfold j z y
    linear_combination -(4*n+x^3+x^2*(3-2*n)+x*(n^2-3*n-3)-5) * he


lemma cubic_split (a b c D H K : ℂ)
    (h1 : D*H = a^7+b^7+c^7)
    (h2 : D^3*K = a^7*b^7+b^7*c^7+c^7*a^7)
    (h3 : D = a*b*c) :
    (X^3 - C (D*H)*X^2 + C (D^3*K)*X - C (D^7) : ℂ[X]) =
      (X-C (a^7)) * (X-C (b^7)) * (X-C (c^7)) := by
  rw [h1, h2, h3]
  simp only [map_add, map_mul, map_pow]
  ring

set_option maxHeartbeats 1000000 in
lemma construct (n s : ℂ) : ∃ a b c : ℂ,
    cubic n s = (X-C (a^7)) * (X-C (b^7)) * (X-C (c^7)) ∧
    ∀ ζ : ℂ, IsPrimitiveRoot ζ 7 →
      septic n s = ∏ i : Fin 7,
        (X - C (ζ^i.val*a + ζ^(4*i.val)*b + ζ^(2*i.val)*c)) := by
  obtain ⟨A,B,G,he,hf,hd,hj⟩ := seed n s
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq A (show 0 < 7 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq B (show 0 < 7 by decide)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq G (show 0 < 7 by decide)
  subst A B G
  let a := x*y^2*z^4
  let b := y*z^2*x^4
  let c := z*x^2*y^4
  have hD : d n s = a*b*c := by rw [hd]; unfold a b c; ring
  have hL : d n s*e n s = a^3*b+b^3*c+c^3*a := by
    rw [hd, he]; unfold a b c; ring
  have hM : d n s*f n s = a^3*c^2+b^3*a^2+c^3*b^2 := by
    rw [hd, hf]; unfold a b c; ring
  have hN : d n s*j n s = a^5*c+b^5*a+c^5*b := by
    rw [hd, hj]; unfold a b c; ring
  have hT : d n s*h n s = a^7+b^7+c^7 := by
    unfold h
    rw [hd, he, hf, hj]; unfold a b c; ring
  have hK : d n s^3*k n s = a^7*b^7+b^7*c^7+c^7*a^7 := by
    unfold k
    rw [hd, he, hf, hj]; unfold a b c; ring
  refine ⟨a,b,c,cubic_split a b c _ _ _ hT hK hD, ?_⟩
  intro ζ hζ
  rw [← orbit_split a b c ζ hζ]
  unfold orbit
  rw [← hD, ← hL, ← hM, ← hN, ← hT]
  unfold septic form
  rw [mul_assoc 7 (d n s) (e n s), mul_assoc 14 (d n s) (f n s)]


/- 在所选网格上，预解式模 2 为 X³ + X + 1。 -/
lemma no_integer_root (i t : ℕ) (u : ℤ) :
    ¬ (cubic (row i) (col t)).IsRoot u := by
  intro hu
  simp only [IsRoot, cubic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hu
  have hu' := congrArg (fun v : ℤ => (v : ZMod 2)) hu
  unfold h k d e f j row col at hu'
  push_cast at hu'
  simp only [show (50 : ZMod 2) = 0 by decide, zero_mul, add_zero] at hu'
  generalize (u : ZMod 2) = z at hu'
  revert hu'
  fin_cases z <;> decide

lemma cubic_irr (i t : ℕ) :
    Irreducible ((cubic (row i) (col t)).map (Int.castRingHom ℚ)) := by
  have hm : (cubic (row i) (col t)).Monic := by
    unfold cubic
    apply monic_of_natDegree_le_of_coeff_eq_one 3
    · compute_degree!
    · simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
      norm_num
  have hd : (cubic (row i) (col t)).natDegree = 3 := by unfold cubic; compute_degree!
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro u hu
  exact no_integer_root i t u ((mem_roots hm.ne_zero).mp hu)


lemma grid_d (i t : ℕ) : (5 : ℤ) ∣ d (row i) (col t) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  unfold d row col
  push_cast
  simp only [show (50 : ZMod 5) = 0 by decide, zero_mul, add_zero]
  decide

lemma grid_constant (i t : ℕ) :
    ¬ (25 : ℤ) ∣ -(d (row i) (col t)*h (row i) (col t) +
      7*d (row i) (col t)*(d (row i) (col t)*e (row i) (col t))) := by
  intro hh
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr hh
  unfold h d e f j row col at hzero
  push_cast at hzero
  simp only [show (50 : ZMod 25) = 0 by decide, zero_mul, add_zero] at hzero
  revert hzero
  decide

lemma septic_monic (n s : ℤ) : (septic n s).Monic := by
  unfold septic
  apply monic_of_natDegree_le_of_coeff_eq_one 7
  · compute_degree!
  · simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
    norm_num


lemma septic_irr (i t : ℕ) :
    Irreducible ((septic (row i) (col t)).map (Int.castRingHom ℚ)) := by
  have hm := septic_monic (row i) (col t)
  have hd : (septic (row i) (col t)).degree = ↑(7 : ℕ) := by
    unfold septic
    compute_degree!
  have hp : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro l hl
    rw [hd, Nat.cast_lt] at hl
    rw [Ideal.mem_span_singleton]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (grid_d i t)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    simp only [septic, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow,
      coeff_C, if_neg (show l ≠ 7 by omega)]
    push_cast
    simp [hz]
  · rw [hd]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [septic, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
    norm_num
    simpa only [neg_add_rev] using grid_constant i t


/- 从四、三、二次项恢复 d,e,f，继而由 e²-3f 恢复行参数。 -/
lemma distinguish {n s m u : ℤ} (hn : 9 ≤ n) (hm : 9 ≤ m)
    (hd : d n s ≠ 0) (hs : septic n s = septic m u) : n = m ∧ s = u := by
  have h4 := congrArg (fun P : ℤ[X] => P.coeff 4) hs
  have h3 := congrArg (fun P : ℤ[X] => P.coeff 3) hs
  have h2 := congrArg (fun P : ℤ[X] => P.coeff 2) hs
  simp only [septic, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_X_pow, coeff_C] at h4 h3 h2
  norm_num at h4 h3 h2
  have deq : d n s = d m u := by linarith only [h4]
  rw [← deq] at h3 h2
  have he : e n s = e m u := by
    apply mul_left_cancel₀ hd
    linarith only [h3]
  have hf : f n s = f m u := by
    apply mul_left_cancel₀ hd
    linarith only [h2]
  have hquad (r v : ℤ) : e r v ^ 2 - 3*f r v = r^2 - 3*r + 9 := by
    unfold e f
    ring
  have hq := hquad n s
  rw [he, hf, hquad] at hq
  have hmul : (n-m)*(n+m-3) = 0 := by linarith only [hq]
  have hnm := (mul_eq_zero.mp hmul).resolve_right (by omega)
  unfold e at he
  omega

lemma grid_injective :
    Function.Injective (fun it : ℕ × ℕ => septic (row it.1) (col it.2)) := by
  rintro ⟨i,t⟩ ⟨l,v⟩ hs
  have hn (r : ℕ) : 9 ≤ row r := by unfold row; omega
  have hd : d (row i) (col t) ≠ 0 := by
    intro hz
    apply grid_constant i t
    simp [hz]
  obtain ⟨hi,ht⟩ := distinguish (hn i) (hn l) hd hs
  unfold row at hi
  unfold col at ht
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end
end SepticProof

theorem OMA.solution : type_of% @OMA.S_mo_437994_c2.main := by
  exact ⟨SepticProof.construct, SepticProof.grid_injective,
    fun i t => ⟨SepticProof.cubic_irr i t, SepticProof.septic_irr i t⟩⟩

