import OMAStatements.S_mo_90518_c2
open MvPolynomial
namespace OMA.S_mo_90518_c2
noncomputable section
variable {k : Type} [Field k]


set_option maxHeartbeats 1000000 in
private lemma erase_spec (p : R k) :
    family k (erase k p) = Polynomial.C (projected k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [erase, projected, family, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul]
    apply congrArg (_ * ·)
    fin_cases i <;> simp [erase, projected, family]

set_option maxHeartbeats 1000000 in
private lemma below {p : R k} (h : p ∈ fiber k) : projected k p = 0 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
  change family k u = 0 at hu
  simp [projected, hu, show family k (X 5) = Polynomial.X by simp [family]]

set_option maxHeartbeats 1000000 in
private lemma missing (p : R k) :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 2) (projected k p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := by
      intro e
      simpa [Finsupp.single_apply] using DFunLike.congr_fun e 0
    simp [projected, family, Polynomial.algebraMap_apply, algebraMap_eq, coeff_C, h]
  | add p q hp hq => rw [map_add,coeff_add,hp,hq,add_zero]
  | mul_X p i _ =>
    rw [map_mul]
    fin_cases i <;> simp [projected, family, term, coeff_mul_monomial'] <;>
      (intro h; exfalso; first
        | simpa [Finsupp.single_apply] using h 0
        | simpa [Finsupp.single_apply] using h 1)

set_option maxHeartbeats 1000000 in
private lemma survives : x k 2 ≠ 0 := by
  intro h
  have hm : (X 2 : R k) ∈ fiber k := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hm
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
  change family k u = 0 at hu
  have he := congrArg (family k) e
  rw [map_add,hu,zero_add,map_mul,show family k (X 5) = Polynomial.X by simp [family],
    show family k (X 2) = Polynomial.X * Polynomial.C (term k 2 2) by simp [family]] at he
  have eq : projected k q = term k 2 2 := by
    simpa [projected] using congrArg Polynomial.constantCoeff
      (mul_left_cancel₀ Polynomial.X_ne_zero he)
  have hh := missing q
  rw [eq] at hh
  simp [term, coeff_monomial] at hh

set_option maxHeartbeats 1000000 in
private lemma term_mul (a b c d : ℕ) :
    term k a b * term k c d = term k (a+c) (b+d) := by
  simp only [term,monomial_mul,one_mul,Finsupp.single_add]
  rw [add_add_add_comm]

set_option maxHeartbeats 1000000 in
private lemma prod0 :
    family k (X 2 * X 0) = family k (X 5 * (X 1 * X 1)) := by
  simp [family, -Polynomial.X_mul_C]
  simp only [mul_assoc, ← Polynomial.C_mul, term_mul, Nat.reduceAdd]

set_option maxHeartbeats 1000000 in
private lemma prod1 :
    family k (X 2 * X 1) = family k (X 5 * (X 0 * X 3)) := by
  simp [family, -Polynomial.X_mul_C]
  simp only [mul_assoc, ← Polynomial.C_mul, term_mul, Nat.reduceAdd]

set_option maxHeartbeats 1000000 in
private lemma prod2 :
    family k (X 2 * X 2) = family k (X 5 * (X 5 * (X 0 * X 4))) := by
  simp [family, -Polynomial.X_mul_C]
  rw [mul_assoc, mul_left_comm (Polynomial.C _) Polynomial.X]
  simp only [← Polynomial.C_mul, term_mul, Nat.reduceAdd]

set_option maxHeartbeats 1000000 in
private lemma prod3 :
    family k (X 2 * X 3) = family k (X 5 * (X 1 * X 4)) := by
  simp [family, -Polynomial.X_mul_C]
  simp only [mul_assoc, ← Polynomial.C_mul, term_mul, Nat.reduceAdd]

set_option maxHeartbeats 1000000 in
private lemma prod4 :
    family k (X 2 * X 4) = family k (X 5 * (X 3 * X 3)) := by
  simp [family, -Polynomial.X_mul_C]
  simp only [mul_assoc, ← Polynomial.C_mul, term_mul, Nat.reduceAdd]

set_option maxHeartbeats 1000000 in
private lemma products (i : Fin 5) : (X 2 * X i.castSucc : R k) ∈ fiber k := by
  suffices ∃ q : R k, family k (X 2 * X i.castSucc) = family k (X 5 * q) by
    obtain ⟨q,hq⟩ := this
    refine Submodule.mem_sup.mpr ⟨_ - X 5 * q, ?_, X 5 * q,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), sub_add_cancel _ _⟩
    change family k (_ - _) = 0
    rw [map_sub,hq,sub_self]
  fin_cases i
  · exact ⟨X 1 * X 1, prod0⟩
  · exact ⟨X 0 * X 3, prod1⟩
  · exact ⟨X 5 * (X 0 * X 4), prod2⟩
  · exact ⟨X 1 * X 4, prod3⟩
  · exact ⟨X 3 * X 3, prod4⟩

set_option maxHeartbeats 1000000 in
private lemma incl : givenIdeal k ≤ fiber k := by
  refine sup_le (sup_le (Ideal.span_le.mpr ?_) le_sup_right) (Ideal.span_le.mpr ?_)
  · intro p hp
    obtain ⟨he,hp⟩ := hp
    apply (show RingHom.ker (family k).toRingHom ≤ fiber k from le_sup_left)
    change family k p = 0
    rw [← he,erase_spec,hp,map_zero]
  · rintro _ ⟨i,rfl⟩
    exact products i

private abbrev g (k : Type) [Field k] := Ideal.Quotient.mk (givenIdeal k)

set_option maxHeartbeats 1000000 in
private lemma base_zero : g k (X 5) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (le_trans le_sup_right le_sup_left : Ideal.span {(X 5 : R k)} ≤ givenIdeal k)
    (Ideal.subset_span (Set.mem_singleton _))

set_option maxHeartbeats 1000000 in
private lemma vanish (i : Fin 6) : g k (X 2) * g k (X i) = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change g k (X 2) * g k (X 5) = 0
    rw [base_zero,mul_zero]
  · rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show Ideal.span (Set.range fun l : Fin 5 => (X 2 : R k) * X l.castSucc)
        ≤ givenIdeal k from le_sup_right)
    exact Ideal.subset_span ⟨j,rfl⟩

set_option maxHeartbeats 1000000 in
private lemma scalar (p : R k) : ∃ c : k, g k p * g k (X 2) = g k (C c) * g k (X 2) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨c,rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, by rw [map_add,add_mul,ha,hb,map_add,map_add,add_mul]⟩
  | mul_X p i _ =>
    exact ⟨0, by rw [map_mul,mul_assoc,mul_comm (g k (X i)),vanish,mul_zero,
      map_zero,map_zero,zero_mul]⟩

set_option maxHeartbeats 1000000 in
private lemma normal (p : R k) :
    ∃ c : k, g k p = g k (erase k p) + g k (C c) * g k (X 2) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [erase]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b, ?_⟩
    simp only [map_add,ha,hb,add_mul]
    ac_rfl
  | mul_X p i hp =>
    by_cases h : i = 2
    · subst i
      obtain ⟨a,ha⟩ := scalar p
      exact ⟨a, by simp [erase,ha]⟩
    obtain ⟨a,ha⟩ := hp
    refine ⟨0, ?_⟩
    rw [map_mul,ha,add_mul,mul_assoc _ (g k (X 2)),vanish,mul_zero,add_zero,
      map_zero,map_zero,zero_mul,add_zero,map_mul,map_mul]
    by_cases hi : i = 5
    · subst i
      simp [erase,base_zero]
    · simp [erase,h,hi]

set_option maxHeartbeats 1000000 in
private lemma erased_zero {p : R k} (h : projected k p = 0) :
    g k (erase k p) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (show quartic k ≤ givenIdeal k from le_trans le_sup_left le_sup_left)
  apply Ideal.subset_span
  constructor
  · clear h
    induction p using MvPolynomial.induction_on with
    | C c => simp [erase]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp]
      by_cases hi : i = 2 ∨ i = 5 <;> simp [erase,hi]
  · change Polynomial.constantCoeff (family k (erase k p)) = 0
    rw [erase_spec,h,map_zero,map_zero]

set_option maxHeartbeats 1000000 in
private lemma decomp {p : R k} (h : projected k p = 0) :
    ∃ c : k, p - C c * X 2 ∈ givenIdeal k := by
  obtain ⟨c,hc⟩ := normal p
  rw [erased_zero h,zero_add,← map_mul] at hc
  exact ⟨c,Ideal.Quotient.eq.mp hc⟩

set_option maxHeartbeats 1000000 in
private lemma ident : fiber k = givenIdeal k := by
  refine le_antisymm ?_ incl
  intro p hp
  obtain ⟨c,hc⟩ := decomp (below hp)
  have hz : C c * X 2 ∈ fiber k := by
    simpa only [sub_sub_cancel] using (fiber k).sub_mem hp (incl hc)
  have eq : Ideal.Quotient.mk (fiber k) (C c) * x k 2 = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul] at hz
    exact hz
  have h : c = 0 := by
    by_contra hn
    apply survives (k := k)
    have hu := (isUnit_iff_ne_zero.mpr hn).map
      ((Ideal.Quotient.mk (fiber k)).comp C)
    exact hu.mul_left_cancel (eq.trans (mul_zero _).symm)
  simpa [h] using hc

set_option maxHeartbeats 1000000 in
private lemma kills (i : Fin 5) :
    algebraMap (A k) (Chart k i) (x k 2) = 0 := by
  have e : x k 2 * x k i = 0 := by
    unfold x
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (products i)
  apply (IsLocalization.Away.algebraMap_isUnit (S := Chart k i) (x k i)).mul_right_cancel
  rw [← map_mul,e,map_zero,zero_mul]

set_option maxHeartbeats 1000000 in
private lemma chart_ker (i : Fin 5) (p : R k) :
    algebraMap (A k) (Chart k i) (Ideal.Quotient.mk (fiber k) p) = 0 ↔
      projected k p = 0 ∨ i = 2 := by
  constructor
  · intro h
    by_cases hi : i = 2
    · exact Or.inr hi
    left
    have hn : projected k (X i.castSucc) ≠ 0 := by
      clear h
      fin_cases i <;> simp [projected,family,term,monomial_eq_zero] at hi ⊢
    obtain ⟨⟨m,n,hm⟩,he⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (x k i)) (Chart k i) _).mp h
    change m * _ = 0 at he
    rw [← hm] at he
    dsimp only [x] at he
    rw [← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem] at he
    have hh := below he
    rw [map_mul,map_pow] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero n hn)
  · rintro (hp | rfl)
    · obtain ⟨c,hc⟩ := decomp hp
      have e : Ideal.Quotient.mk (fiber k) p = Ideal.Quotient.mk (fiber k) (C c * X 2) :=
        Ideal.Quotient.eq.mpr (incl hc)
      rw [e,map_mul,map_mul]
      exact mul_eq_zero_of_right _ (kills i)
    · apply (IsLocalization.Away.algebraMap_isUnit (S := Chart k 2) (x k 2)).mul_right_cancel
      rw [kills,mul_zero,zero_mul]

set_option maxHeartbeats 1000000 in
private lemma reduced (i : Fin 5) : IsReduced (Chart k i) := by
  rw [isReduced_iff]
  rintro z ⟨n,hn⟩
  obtain ⟨d,a,ha⟩ := IsLocalization.Away.surj (x k i) z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : algebraMap (A k) (Chart k i) (Ideal.Quotient.mk (fiber k) (p ^ n)) = 0 := by
    rw [map_pow,map_pow,← ha,mul_pow,hn,zero_mul]
  have e : algebraMap (A k) (Chart k i) (Ideal.Quotient.mk (fiber k) p) = 0 := by
    apply (chart_ker i p).mpr
    rcases (chart_ker i _).mp h with hp | hi
    · rw [map_pow] at hp
      exact Or.inl (Classical.byContradiction fun h => pow_ne_zero n h hp)
    · exact Or.inr hi
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Chart k i) (x k i)).pow d).mul_right_cancel
  rw [ha,e,zero_mul]

end
end OMA.S_mo_90518_c2

open OMA.S_mo_90518_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_90518_c2.main := by
  intro k inst
  refine ⟨ident, survives, ?_, chart_ker, fun i => ⟨reduced i,kills i⟩⟩
  rw [pow_two]
  unfold x
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (products 2)
