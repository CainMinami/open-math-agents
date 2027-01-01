import OMAStatements.S_mo_59956_c2
import Mathlib

open Polynomial

namespace ConsecIrred

/-- With a primitive cube root of unity, a cubic takes some value twice. -/
lemma exists_collision {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (w : F)
    (hw : w ^ 2 + w + 1 = 0) (a b c : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ x y : F, x ≠ y ∧ a * (x ^ 2 + x * y + y ^ 2) + b * (x + y) + c = 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by tauto
    subst ha
    by_cases hc : c = 0
    · refine ⟨1, -1, fun h => h2 ?_, by rw [hc]; ring⟩
      linear_combination h
    · refine ⟨-c / b, 0, by simp [hc, hb], ?_⟩
      field_simp
      ring
  · have h12 : (1 + 2 * w) ≠ 0 := by
      intro h
      apply h3
      linear_combination 4 * hw - (1 + 2 * w) * h
    -- shift by `b / (3a)`; then `u² + uv + v² = s * t` with `s = u - w v`, `t = u - w² v = u + (1 + w) v`
    have key : ∀ K : F, ∃ u v : F, u ≠ v ∧ u ^ 2 + u * v + v ^ 2 = K := by
      intro K
      have gen : ∀ s t : F, s * t = K → t ≠ s * (1 + w) →
          ∃ u v : F, u ≠ v ∧ u ^ 2 + u * v + v ^ 2 = K := by
        intro s t hst hne
        refine ⟨s + w * ((t - s) / (1 + 2 * w)), (t - s) / (1 + 2 * w), fun h => hne ?_, ?_⟩
        · have h' : (s + w * ((t - s) / (1 + 2 * w))) * (1 + 2 * w) =
              (t - s) / (1 + 2 * w) * (1 + 2 * w) := by rw [h]
          have e : (t - s) / (1 + 2 * w) * (1 + 2 * w) = t - s := div_mul_cancel₀ _ h12
          have h3' : 3 * (t - s * (1 + w)) = 0 := by
            linear_combination (-(2 + w)) * h' + (w * (2 + w) - (2 + w)) * e + (s + t) * hw
          have := (mul_eq_zero.1 h3').resolve_left h3
          linear_combination this
        · set v := (t - s) / (1 + 2 * w) with hv
          have e : v * (1 + 2 * w) = t - s := div_mul_cancel₀ _ h12
          linear_combination hst + s * e + v ^ 2 * hw
      by_cases h1 : K = 1 + w
      · refine gen 2 (K / 2) (by field_simp) fun h => h3 ?_
        have hw1 : (1 + w) ≠ 0 := by
          intro h0
          have : (1 : F) = 0 := by linear_combination hw - w * h0
          exact one_ne_zero this
        have h4 : K / 2 * 2 = K := div_mul_cancel₀ _ h2
        have : 3 * (1 + w) = 0 := by linear_combination h4 - 2 * h + h1
        exact (mul_eq_zero.1 this).resolve_right hw1
      · exact gen 1 K (one_mul _) (by simpa using h1)
    obtain ⟨u, v, huv, h⟩ := key (b ^ 2 / (3 * a ^ 2) - c / a)
    refine ⟨u - b / (3 * a), v - b / (3 * a), fun h' => huv (by linear_combination h'), ?_⟩
    have : a * ((u - b / (3 * a)) ^ 2 + (u - b / (3 * a)) * (v - b / (3 * a)) + (v - b / (3 * a)) ^ 2)
        + b * (u - b / (3 * a) + (v - b / (3 * a))) + c
        = a * (u ^ 2 + u * v + v ^ 2) - b ^ 2 / (3 * a) + c := by
      field_simp
      ring
    rw [this, h]
    field_simp
    ring

lemma exists_cube_root (p : ℕ) [Fact p.Prime] (h1 : p ≡ 1 [MOD 3]) :
    ∃ w : ZMod p, w ^ 2 + w + 1 = 0 := by
  have hp := (Fact.out : p.Prime)
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).1 h1.symm
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hd
  refine ⟨(g : ZMod p), ?_⟩
  have hne : (g : ZMod p) ≠ 1 := by
    intro h
    have : g = 1 := Units.ext h
    rw [this, orderOf_one] at hg
    omega
  have h3 : (g : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have : ((g : ZMod p) - 1) * ((g : ZMod p) ^ 2 + g + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- A polynomial of degree 2 or 3 over `𝔽_p`, `p ≡ 1 mod 3`, `p > 3`, misses a value. -/
lemma exists_missed (p : ℕ) [Fact p.Prime] (h1 : p ≡ 1 [MOD 3]) (h3 : 3 < p) (f : (ZMod p)[X])
    (hd : 2 ≤ f.natDegree) (hd' : f.natDegree ≤ 3) : ∃ e : ZMod p, ∀ x, f.eval x ≠ e := by
  obtain ⟨w, hw⟩ := exists_cube_root p h1
  have n2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have n3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hab : f.coeff 3 ≠ 0 ∨ f.coeff 2 ≠ 0 := by
    have hlc : f.coeff f.natDegree ≠ 0 :=
      leadingCoeff_ne_zero.2 (by rintro rfl; simp at hd)
    rcases (by omega : f.natDegree = 2 ∨ f.natDegree = 3) with h | h <;> rw [h] at hlc <;> tauto
  obtain ⟨x, y, hxy, h⟩ := exists_collision n2 n3 w hw (f.coeff 3) (f.coeff 2) (f.coeff 1) hab
  have hev : ∀ x, f.eval x = f.coeff 3 * x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
    intro x
    rw [eval_eq_sum_range' (n := 4) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hninj : ¬ Function.Injective (fun x => f.eval x) := fun hi => hxy <| hi <| by
    change f.eval x = f.eval y
    rw [hev, hev]
    linear_combination (x - y) * h
  have hnsurj : ¬ Function.Surjective (fun x => f.eval x) := fun hs =>
    hninj (Finite.injective_iff_surjective.2 hs)
  simpa [Function.Surjective] using hnsurj

/-- No root modulo `p` and leading coefficient prime to `p` give irreducibility over `ℚ` in degree 2 and 3. -/
lemma irreducible_of_mod (p : ℕ) [Fact p.Prime] (Q : ℤ[X]) (hd : 2 ≤ Q.natDegree) (hd' : Q.natDegree ≤ 3)
    (hlc : ((Q.leadingCoeff : ℤ) : ZMod p) ≠ 0)
    (hroot : ∀ x : ZMod p, (Q.map (Int.castRingHom (ZMod p))).eval x ≠ 0) :
    Irreducible (Q.map (Int.castRingHom ℚ)) := by
  have hdeg : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; simp; omega) fun r hr => ?_
  have hr' : aeval r Q = 0 := by
    rw [aeval_def, ← eval_map]; exact hr
  have hden := den_dvd_of_is_root hr'
  have hnum := num_isRoot_scaleRoots_of_aeval_eq_zero hr'
  set s : ℤ := (IsFractionRing.den ℤ r : ℤ) with hs
  set n : ℤ := IsFractionRing.num ℤ r with hn
  have hs0 : ((s : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := hden
    apply hlc
    rw [ht]
    push_cast
    rw [h0, zero_mul]
  apply hroot ((n : ZMod p) / (s : ZMod p))
  have h1 : eval₂ (Int.castRingHom (ZMod p)) (n : ZMod p) (scaleRoots Q s) = 0 := by
    have : eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) n) (scaleRoots Q s) = 0 := by
      rw [eval₂_at_apply, hnum.eq_zero, map_zero]
    simpa using this
  have h2 := scaleRoots_eval₂_mul (p := Q) (Int.castRingHom (ZMod p)) ((n : ZMod p) / (s : ZMod p)) s
  have h3 : (Int.castRingHom (ZMod p)) s * ((n : ZMod p) / (s : ZMod p)) = n := by
    simp only [eq_intCast]
    field_simp
  rw [h3, h1] at h2
  rw [eval_map]
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (by simpa using hs0))

/-- The property over `ℚ` for a fixed nonzero leading coefficient. -/
lemma rational_case (d l : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 3) (A : ℤ) (hA : A ≠ 0) :
    ∃ c : ℕ, ∀ P : ℤ[X], P.natDegree = d → P.leadingCoeff = A → ∀ m : ℤ,
      ∃ j : ℕ, j + l ≤ c ∧ ∀ a : ℤ, m + j + 1 ≤ a → a ≤ m + j + l →
        Irreducible ((P - C a).map (Int.castRingHom ℚ)) := by
  have hinf : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 3] ∧ 3 + A.natAbs < p}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    obtain ⟨p, hp, hlt, hm⟩ := Nat.exists_prime_gt_modEq_one (k := 3) (N + 3 + A.natAbs) (by norm_num)
    have := hN ⟨hp, hm, by omega⟩
    omega
  let q : ℕ → ℕ := fun i => (hinf.natEmbedding _ i : ℕ)
  have hqinj : Function.Injective q := fun i j h => (hinf.natEmbedding _).injective (Subtype.ext h)
  have hq : ∀ i, (q i).Prime ∧ q i ≡ 1 [MOD 3] ∧ 3 + A.natAbs < q i := fun i =>
    (hinf.natEmbedding _ i).2
  have hco : Set.Pairwise (↑(Finset.range l) : Set ℕ) (Function.onFun Nat.Coprime q) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (hq a).1 (hq b).1).2 fun h => hab (hqinj h)
  refine ⟨∏ i ∈ Finset.range l, q i + l, fun P hP hPA m => ?_⟩
  haveI : ∀ i, Fact (q i).Prime := fun i => ⟨(hq i).1⟩
  have hAq : ∀ i, ((A : ℤ) : ZMod (q i)) ≠ 0 := by
    intro i h
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd A (q i)).1 h
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hA) (Int.natCast_dvd.1 h1)
    have := (hq i).2.2
    omega
  have hmiss : ∀ i, ∃ e : ZMod (q i), ∀ x, (P.map (Int.castRingHom (ZMod (q i)))).eval x ≠ e := by
    intro i
    have hnd : (P.map (Int.castRingHom (ZMod (q i)))).natDegree = d := by
      rw [natDegree_map_of_leadingCoeff_ne_zero, hP]
      rw [hPA]; simpa using hAq i
    exact exists_missed (q i) (hq i).2.1 (by have := (hq i).2.2; omega) _ (by omega) (by omega)
  choose e he using hmiss
  have hnz : ∀ i ∈ Finset.range l, q i ≠ 0 := fun i _ => (hq i).1.ne_zero
  let j := Nat.chineseRemainderOfFinset (fun i => (e i - ((m + 1 + i : ℤ) : ZMod (q i))).val) q
    (Finset.range l) hnz hco
  refine ⟨j.1, ?_, fun a ha1 ha2 => ?_⟩
  · have := Nat.chineseRemainderOfFinset_lt_prod (fun i => (e i - ((m + 1 + i : ℤ) : ZMod (q i))).val) q
      hnz hco
    exact Nat.add_le_add_right this.le l
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - (m + j.1 + 1) by omega)
    have hil : i ∈ Finset.range l := Finset.mem_range.2 (by omega)
    have hj := j.2 i hil
    have hj' : ((j.1 : ℕ) : ZMod (q i)) = e i - ((m + 1 + i : ℤ) : ZMod (q i)) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hj, ZMod.natCast_zmod_val]
    have hae : ((a : ℤ) : ZMod (q i)) = e i := by
      have : a = (m + 1 + i) + (j.1 : ℤ) := by omega
      rw [this, Int.cast_add, Int.cast_natCast, hj']
      ring
    have hnd : (P - C a).natDegree = d := by rw [natDegree_sub_C, hP]
    have hlead : (P - C a).leadingCoeff = A := by
      rw [leadingCoeff_sub_of_degree_lt, hPA]
      refine lt_of_le_of_lt degree_C_le ?_
      exact natDegree_pos_iff_degree_pos.1 (by omega)
    refine irreducible_of_mod (q i) _ (by omega) (by omega) (by rw [hlead]; exact hAq i) fun x hx => ?_
    rw [Polynomial.map_sub, eval_sub, map_C, eval_C, sub_eq_zero] at hx
    exact he i x (by rw [hx]; simpa using hae)

end ConsecIrred

open ConsecIrred in
theorem OMA.solution : type_of% @OMA.S_mo_59956_c2.main := by
  refine ⟨fun d l hd hd' _ => ?_, fun d l hd hd' _ A hA => rational_case d l hd hd' A hA⟩
  obtain ⟨c, hc⟩ := rational_case d l hd hd' 1 one_ne_zero
  refine ⟨c, fun P hP hm m => ?_⟩
  obtain ⟨j, hj, h⟩ := hc P hP hm m
  refine ⟨j, hj, fun a h1 h2 => ?_⟩
  have hmon : (P - C a).Monic := by
    rw [Monic, leadingCoeff_sub_of_degree_lt, hm.leadingCoeff]
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 (by omega))
  exact (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).2 (h a h1 h2)
