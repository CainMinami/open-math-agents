import OMAStatements.S_mo_293816_c2
open MvPolynomial OMA.S_mo_293816_c2
namespace CongruenceBound
variable {n p k : ℕ}

lemma expandAt (x h : Fin n → ℤ) (d : ℤ) (f : MvPolynomial (Fin n) ℤ) :
    ∃ z : ℤ, eval (fun i => x i + d * h i) f =
      eval x f + d * tangent x h f + d * d * z := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [tangent]⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a+b, ?_⟩
    rw [map_add, ha, hb, map_add]
    simp only [tangent, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X f j hf =>
    obtain ⟨a, ha⟩ := hf
    have ht : tangent x h (f * X j) = eval x f * h j + x j * tangent x h f := by
      simp [tangent, Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul,
        Finset.sum_add_distrib, mul_assoc, Finset.mul_sum, ite_mul, mul_ite,
        apply_ite (eval x)]
    refine ⟨tangent x h f * h j + a * (x j + d * h j), ?_⟩
    rw [map_mul, ha, eval_X, map_mul, eval_X, ht]
    ring

lemma residue (a b : ℤ) (p k : ℕ) :
    (↑a : ZMod (p ^ k)) = ↑b ↔ (p : ℤ)^k ∣ b - a := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

lemma necessary [hp : Fact p.Prime] (G : Fin n → MvPolynomial (Fin n) ℤ)
    (r : ℕ) (hr : 0 < r) (x h : Fin n → ℤ) (hx : ∀ i, ¬ (p : ℤ) ∣ x i)
    (hd : ∀ j, (p : ℤ)^r ∣ tangent x h (system G j))
    (i : Fin n) (hi : ¬ (p : ℤ) ∣ h i) :
    p^r ≤ (fiber G p (r+r) (fun j => ↑(eval x (system G j)))).ncard := by
  classical
  let y (t : ZMod (p^r)) (j : Fin n) := x j + ((p : ℤ)^r * t.val) * h j
  let F (t : ZMod (p^r)) : Fin n → ZMod (p^(r+r)) := fun j => ↑(y t j)
  have hc : (Set.univ : Set (ZMod (p^r))).ncard = p^r := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  rw [← hc]
  apply Set.ncard_le_ncard_of_injOn F
  · intro t _
    refine ⟨y t, ?_, fun _ => rfl, ?_⟩
    · intro j hj
      apply hx j
      exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self _ hr.ne') _) _)).mp (show (p : ℤ) ∣ x j + ((p : ℤ)^r * t.val) * h j from hj)
    · intro j
      rw [map_intCast, eq_comm, residue, pow_add]
      obtain ⟨a, ha⟩ := hd j
      obtain ⟨z, hz⟩ := expandAt x h ((p : ℤ)^r * t.val) (system G j)
      unfold y
      rw [hz, ha]
      exact ⟨t.val * a + (t.val : ℤ)^2 * z, by ring⟩
  · intro t _ s _ he
    have e := (residue _ _ p (r+r)).mp (show (↑(y t i) : ZMod (p^(r+r))) = ↑(y s i)
      from congrFun he i)
    rw [pow_add, show y s i - y t i = (p : ℤ)^r * (((s.val : ℤ) - t.val) * h i) by
      unfold y; ring] at e
    have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
    have d := (mul_dvd_mul_iff_left (pow_ne_zero r hp'.ne_zero)).mp e
    have v := hp'.pow_dvd_of_dvd_mul_right r hi d
    have w := (residue (t.val : ℤ) (s.val : ℤ) p r).mpr v
    simpa using w

lemma combineDigits (x y d : ℤ) (m : ℕ) (lo : d ∣ y - x)
    (hi : (↑(x / d) : ZMod m) = ↑(y / d)) : d * m ∣ y - x := by
  have e : x % d = y % d := by
    symm
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd lo)
  have eq : y - x = d * (y / d - x / d) := by
    rw [mul_sub]
    linarith [Int.emod_add_mul_ediv x d, Int.emod_add_mul_ediv y d]
  rw [eq]
  exact mul_dvd_mul_left _ ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi)

lemma liftDigits (G : Fin n → MvPolynomial (Fin n) ℤ) (a : ℕ) (hp : p.Prime)
    (x y : Fin n → ℤ)
    (test : ∀ h : Fin n → ℤ, (∀ j, (p : ℤ)^(a+1) ∣ tangent x h (system G j)) →
      ∀ i, (p : ℤ) ∣ h i)
    (base : ∀ i, (p : ℤ)^(a+1) ∣ y i - x i)
    (he : ∀ j, (p : ℤ)^k ∣ eval y (system G j) - eval x (system G j)) :
    ∀ t : ℕ, t ≤ k - a → ∀ i, (p : ℤ)^t ∣ y i - x i := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht i
    by_cases small : t < a+1
    · exact (pow_dvd_pow _ small).trans (base i)
    choose h hh using ih (by omega)
    have ey : y = fun j => x j + (p : ℤ)^t * h j := by
      ext j
      linarith [hh j]
    have dh : ∀ j, (p : ℤ)^(a+1) ∣ tangent x h (system G j) := by
      intro j
      have d := (pow_dvd_pow (p : ℤ) (show t + (a+1) ≤ k by omega)).trans (he j)
      obtain ⟨z, hz⟩ := expandAt x h ((p : ℤ)^t) (system G j)
      rw [ey, hz, pow_add, add_sub_right_comm, add_sub_cancel_left] at d
      have aux : (p : ℤ)^t * (p : ℤ)^(a+1) ∣ (p : ℤ)^t * (p : ℤ)^t * z :=
        dvd_mul_of_dvd_left (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))) _
      exact (mul_dvd_mul_iff_left (pow_ne_zero t (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))).mp
        ((dvd_add_left aux).mp d)
    rw [hh, pow_succ]
    exact mul_dvd_mul_left _ (test h dh i)

lemma sufficient [hp : Fact p.Prime] (G : Fin n → MvPolynomial (Fin n) ℤ)
    (u : Fin n → ℤ_[p]) (hk : 0 < k) (a B : ℕ) (ha : p^a ≤ B)
    (first : (fiber G p 1 u).ncard ≤ B)
    (test : ∀ x h : Fin n → ℤ, (∀ i, ¬ (p : ℤ) ∣ x i) →
      (∀ j, (p : ℤ)^(a+1) ∣ tangent x h (system G j)) → ∀ i, (p : ℤ) ∣ h i) :
    (fiber G p k u).ncard ≤ B * (B^n * B^n) := by
  classical
  choose x hx ex fx using
    (fun b : fiber G p k u => show ∃ x : Fin n → ℤ, (∀ i, ¬ (p : ℤ) ∣ x i) ∧
      (∀ i, b.val i = (x i : ZMod (p^k))) ∧
      ∀ j, (↑(eval x (system G j)) : ZMod (p^k)) = PadicInt.toZModPow k (u j) from b.property)
  let low (b : fiber G p k u) : fiber G p 1 u :=
    ⟨fun i => ↑(x b i), x b, hx b, fun _ => rfl, by
      intro j
      have e := congrArg (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^1))) (fx b j)
      rw [map_intCast] at e
      exact e.trans (PadicInt.cast_toZModPow 1 k hk (u j))⟩
  let digits (b : fiber G p k u) (d : ℤ) : Fin n → ZMod (p^a) :=
    fun i => ↑(x b i / d)
  let code (b : fiber G p k u) := (low b, digits b p, digits b ((p : ℤ)^(k-a)))
  have inj : Function.Injective code := by
    intro b c e
    have el : low b = low c := congrArg Prod.fst e
    have em : digits b p = digits c p := congrArg (fun z => z.2.1) e
    have et : digits b ((p : ℤ)^(k-a)) = digits c ((p : ℤ)^(k-a)) :=
      congrArg (fun z => z.2.2) e
    have base : ∀ i, (p : ℤ)^(a+1) ∣ x c i - x b i := by
      intro i
      have d := (residue (x b i) (x c i) p 1).mp (congrFun (congrArg Subtype.val el) i)
      rw [pow_one] at d
      simpa only [Nat.cast_pow, pow_succ'] using
        combineDigits _ _ _ _ d (congrFun em i)
    have he : ∀ j, (p : ℤ)^k ∣ eval (x c) (system G j) - eval (x b) (system G j) :=
      fun j => (residue _ _ _ _).mp ((fx b j).trans (fx c j).symm)
    have mid := liftDigits G a hp.out (x b) (x c) (fun h => test _ h (hx b)) base he
      (k-a) le_rfl
    apply Subtype.ext
    funext i
    rw [ex b, ex c, residue]
    have d := combineDigits _ _ _ _ (mid i) (congrFun et i)
    rw [Nat.cast_pow, ← pow_add] at d
    exact (pow_dvd_pow _ (by omega : k ≤ k-a+a)).trans d
  have bound := Fintype.card_le_of_injective code inj
  rw [← Set.fintypeCard_eq_ncard] at first ⊢
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at bound
  exact bound.trans (Nat.mul_le_mul first (Nat.mul_le_mul (Nat.pow_le_pow_left ha n)
    (Nat.pow_le_pow_left ha n)))

end CongruenceBound

open CongruenceBound

theorem OMA.solution : type_of% @OMA.S_mo_293816_c2.main := by
  intro n G
  constructor
  · rintro ⟨C, hc⟩
    refine ⟨C, ?_⟩
    intro p hp
    refine ⟨hc p 1 (by decide), ?_⟩
    intro r hC hr x h hx hd i
    by_contra hi
    exact (not_le.mpr hC) ((necessary G r hr x h hx hd i hi).trans
      (hc p (r+r) (by omega) _))
  · rintro ⟨B, hb⟩
    refine ⟨(B+1) * ((B+1)^n * (B+1)^n), ?_⟩
    intro p hp k hk u
    have hpow := pow_unbounded_of_one_lt (B+1) hp.out.one_lt
    obtain ⟨a, ha⟩ : ∃ a, Nat.find hpow = a+1 := by
      have h := Nat.find_spec hpow
      cases e : Nat.find hpow with
      | zero => rw [e, pow_zero] at h; omega
      | succ a => exact ⟨a, rfl⟩
    have small : p^a ≤ B+1 := le_of_not_gt (Nat.find_min hpow (by omega))
    have large : B+1 < p^(a+1) := ha ▸ Nat.find_spec hpow
    exact sufficient G u hk a (B+1) small ((hb p).1 u |>.trans (Nat.le_succ B))
      ((hb p).2 (a+1) (by omega) (by omega))
