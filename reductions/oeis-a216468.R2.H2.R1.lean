import OMAReductions.R_oeis_a216468_R2

-- Reduction oeis-a216468.R2.H2.R1 of step oeis-a216468.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a216468_R2_H2_R1

open Finset

/-!
For each difference 210*s, first sieve the six predecessors at level
z = (10000 * p^3)^(1/7). Let A be the surviving values of s. For s in A,
a label (i,q) in B s records a divisor q of the i-th predecessor
with q at most its square root. Each surviving composite has
exactly two prime factors counted with multiplicity. It contributes one label.

Write R for the size of A and Mj for the total number of j-element
subsets of the label sets, with multiplicity over s. The hypotheses
give R > 0, M1 - M2 at most 2R/3, and a bound of 3R/10 on the number
of distinct triples. We show that no triple can occur twice. The
third Bonferroni lower bound R - M1 + M2 - M3 is then at least R/30.
The three estimates remain to be proved separately.
-/

/-- The six forbidden residue classes per small prime leave a gap. -/
def H1 : Prop :=
  ∀ p : ℕ, 198702899 < p → p.Prime →
    let N := (p - 2) / 1260
    let Q := (Nat.primesLE p.sqrt).filter fun q => 7 < q ∧ q^7 ≤ 10000*p^3
    (Q.biUnion fun q => (Icc 1 6).biUnion fun i =>
      (Icc 1 N).filter fun s => p ≡ i * (210*s) [MOD q]).card < N

/-- A bound involving only singles and pairs of large divisor conditions. -/
def H2 : Prop :=
  ∀ p : ℕ, 198702899 < p → p.Prime →
    let A := (Icc 1 ((p - 2) / 1260)).filter fun s =>
      ∀ i ∈ Icc 1 6, 10000 * p^3 < (p - i * (210*s)).minFac^7
    let B := fun s : ℕ => ((Icc 1 6) ×ˢ (Icc 2 p.sqrt)).filter fun x =>
      x.1 * (210*s) + x.2^2 ≤ p ∧ p ≡ x.1 * (210*s) [MOD x.2]
    3 * (∑ s ∈ A, (B s).card) ≤
      2 * A.card + 3 * (∑ s ∈ A, (powersetCard 2 (B s)).card)

/-- An upper bound on the number of distinct triples of such conditions. -/
def H3 : Prop :=
  ∀ p : ℕ, 198702899 < p → p.Prime →
    let A := (Icc 1 ((p - 2) / 1260)).filter fun s =>
      ∀ i ∈ Icc 1 6, 10000 * p^3 < (p - i * (210*s)).minFac^7
    let B := fun s : ℕ => ((Icc 1 6) ×ˢ (Icc 2 p.sqrt)).filter fun x =>
      x.1 * (210*s) + x.2^2 ≤ p ∧ p ≡ x.1 * (210*s) [MOD x.2]
    10 * (A.biUnion fun s => powersetCard 3 (B s)).card ≤ 3 * A.card

lemma small_square {p q : ℕ} (hp : 198702899 < p)
    (h : q^7 ≤ 10000*p^3) : q ≤ p.sqrt := by
  rw [Nat.le_sqrt]
  by_contra! lt
  have big : 10000 < q := by
    by_contra! hq
    have := Nat.mul_le_mul hq hq
    omega
  have hsq : p < q^2 := by simpa [sq] using lt
  have hcube : p^3 < (q^2)^3 :=
    (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mpr hsq
  have absurd : 10000*p^3 < q^7 := by
    calc
      10000*p^3 < 10000*(q^2)^3 := Nat.mul_lt_mul_of_pos_left hcube (by decide)
      _ ≤ q*(q^2)^3 := Nat.mul_le_mul_right _ big.le
      _ = q^7 := by ring
  exact h.not_gt absurd

lemma passes_sieve {p : ℕ} (hp : 198702899 < p) (pr : p.Prime)
    (hcov : let N := (p - 2) / 1260
            let Q := (Nat.primesLE p.sqrt).filter fun q => 7 < q ∧ q^7 ≤ 10000*p^3
            (Q.biUnion fun q => (Icc 1 6).biUnion fun i =>
              (Icc 1 N).filter fun s => p ≡ i * (210*s) [MOD q]).card < N) :
    ((Icc 1 ((p - 2) / 1260)).filter fun s =>
      ∀ i ∈ Icc 1 6, 10000 * p^3 < (p - i * (210*s)).minFac^7).Nonempty := by
  let N := (p - 2) / 1260
  let Q := (Nat.primesLE p.sqrt).filter fun q => 7 < q ∧ q^7 ≤ 10000*p^3
  let U := Q.biUnion fun q => (Icc 1 6).biUnion fun i =>
      (Icc 1 N).filter fun s => p ≡ i * (210*s) [MOD q]
  have lt : U.card < (Icc 1 N).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact hcov
  obtain ⟨s, hs, miss⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨s, mem_filter.mpr ⟨hs, ?_⟩⟩
  intro i hi
  have hi' := Nat.mul_le_mul_right (210*s) (mem_Icc.mp hi).2
  have hs' : s ≤ (p - 2) / 1260 := (mem_Icc.mp hs).2
  let n := p - i*(210*s)
  have hn : 2 ≤ n := by unfold n; omega
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have dv : q ∣ n := Nat.minFac_dvd n
  have modq := ((Nat.modEq_iff_dvd' (by omega : i*(210*s) ≤ p)).mpr dv).symm
  have seven : 7 < q := by
    by_contra! small
    have d : q ∣ 210 := by interval_cases q <;> revert hq <;> decide
    have e : q ∣ i*(210*s) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d s) _
    have dp := dvd_add dv e
    have eq : n + i*(210*s) = p := Nat.sub_add_cancel (by omega)
    rw [eq] at dp
    have := (pr.eq_one_or_self_of_dvd _ dp).resolve_left hq.ne_one
    omega
  by_contra! low
  have mem : q ∈ Q := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨small_square hp low, hq⟩, seven, low⟩
  exact miss (mem_biUnion.mpr ⟨q, mem, mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hs, modq⟩⟩⟩)

/-- If the least factor exceeds the cube root then any divisor in the
    lower half of a factor pair is the least factor, provided it exceeds one. -/
lemma only_hit {n q : ℕ} (hn : 2 ≤ n) (h : n < n.minFac^3)
    (hq : 2 ≤ q) (hs : q^2 ≤ n) (hd : q ∣ n) : q = n.minFac := by
  let a := n.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hac : a ≤ q := Nat.minFac_le_of_dvd hq hd
  obtain ⟨r, he⟩ := hd
  have hqr : q ≤ r := Nat.le_of_mul_le_mul_left
    (by rw [← he, ← sq]; exact hs) (by omega : 0 < q)
  have hr : r < a^2 := by
    by_contra! hh
    have := Nat.mul_le_mul hac hh
    apply h.not_ge
    change a^3 ≤ n
    rw [pow_succ', he]
    exact this
  have pr {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ r) (dv : t ∣ n) : t.Prime := by
    by_contra H
    have le : a ≤ t.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : t ≠ 1)).two_le
        ((Nat.minFac_dvd t).trans dv)
    exact hr.not_ge (((Nat.pow_le_pow_left le 2).trans
      (Nat.minFac_sq_le_self (by omega) H)).trans hi)
  have dv : a ∣ q*r := by rw [← he]; exact Nat.minFac_dvd n
  change q = a
  rcases ha.dvd_mul.mp dv with d|d
  · exact (((pr hq hqr ⟨r, he⟩).eq_one_or_self_of_dvd a d).resolve_left ha.ne_one).symm
  · have rr := ((pr (hq.trans hqr) le_rfl ⟨q, by rw [mul_comm, ← he]⟩).eq_one_or_self_of_dvd a d).resolve_left ha.ne_one
    omega

lemma cube_cut {q p : ℕ} (hq : 1 ≤ q)
    (hz : 10000 * p^3 < q^7) : p < q^3 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    p ^ 3 ≤ 10000 * p^3 := Nat.le_mul_of_pos_left _ (by decide)
    _ < q^7 := hz
    _ ≤ q^(3*3) := Nat.pow_le_pow_right hq (by decide)
    _ = (q^3)^3 := pow_mul _ _ _

lemma label_info {p s : ℕ} (hp : 198702899 < p)
    (hsize : 1260*s + 2 ≤ p)
    (hz : ∀ i ∈ Icc 1 6, 10000*p^3 < (p - i*(210*s)).minFac^7)
    {x : ℕ × ℕ} (hx : x ∈ (((Icc 1 6) ×ˢ (Icc 2 p.sqrt)).filter fun x =>
      x.1 * (210*s) + x.2^2 ≤ p ∧ p ≡ x.1 * (210*s) [MOD x.2])) :
    x.1 ∈ Icc 1 6 ∧ x.2 = (p - x.1*(210*s)).minFac ∧ x.2.Prime ∧
    6 < x.2 ∧ x.2 < p ∧ p < x.2^3 ∧ p ≡ x.1 * (210*s) [MOD x.2] := by
  obtain ⟨hx, hs, he⟩ := mem_filter.mp hx
  obtain ⟨hi, hq⟩ := mem_product.mp hx
  have hi' := Nat.mul_le_mul_right (210*s) (mem_Icc.mp hi).2
  have h2 : 2 ≤ p - x.1*(210*s) := by omega
  have hd := (Nat.modEq_iff_dvd' (by omega : x.1*(210*s) ≤ p)).mp he.symm
  have cut := cube_cut (Nat.minFac_pos _) (hz x.1 hi)
  have eq := only_hit h2 ((Nat.sub_le _ _).trans_lt cut) (mem_Icc.mp hq).1 (by omega) hd
  have hprime : x.2.Prime := by rw [eq]; exact Nat.minFac_prime (by omega)
  have h3 : p < x.2^3 := by rw [eq]; exact cut
  have h6 : 6 < x.2 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have hs' : x.2^2 ≤ p := by omega
  have lt : x.2 < p := by nlinarith
  exact ⟨hi, eq, hprime, h6, lt, h3, he⟩

/-- The product of three distinct surviving moduli exceeds the whole
    interval of steps. A difference divisible by all three must vanish. -/
lemma step_of_triple {p s t : ℕ} {Q : Finset ℕ} (hcard : Q.card = 3)
    (ht : t ≤ p) (hs : s ≤ t)
    (h : ∀ q ∈ Q, q.Prime ∧ p < q^3 ∧ s ≡ t [MOD q]) :
    s = t := by
  by_contra hne
  have pos : 0 < t - s := by omega
  have hsub : Q ⊆ (t-s).primeFactors := by
    intro q hq
    obtain ⟨pr, -, he⟩ := h q hq
    exact Nat.mem_primeFactors.mpr ⟨pr, (Nat.modEq_iff_dvd' hs).mp he, pos.ne'⟩
  have dv : (∏ q ∈ Q, q) ∣ t-s :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have ne : Q.Nonempty := card_pos.mp (by omega)
  have lb : (Q.min' ne)^3 ≤ ∏ q ∈ Q, q := by
    calc
      (Q.min' ne)^3 = ∏ _q ∈ Q, Q.min' ne := by rw [prod_const, hcard]
      _ ≤ ∏ q ∈ Q, q := prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => Q.min'_le q hq)
  have up := lb.trans (Nat.le_of_dvd pos dv)
  have := (h _ (Q.min'_mem ne)).2.1
  omega

lemma cancel_label {p a b u q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (ha : p ≡ a*u [MOD q]) (hb : p ≡ b*u [MOD q]) : a ≡ b [MOD q] := by
  have cop : q.Coprime p := (Nat.coprime_primes hq hp).mpr hlt.ne
  apply Nat.ModEq.cancel_right_of_coprime cop
  calc
    a*p ≡ a*(b*u) [MOD q] := hb.mul_left a
    _ = b*(a*u) := by ring
    _ ≡ b*p [MOD q] := (ha.mul_left b).symm

-- The pointwise third Bonferroni bound when there is at least one hit.
lemma overlap {c : ℕ} (lo : 1 ≤ c) (hi : c ≤ 6) :
    1 + c.choose 2 ≤ c + c.choose 3 := by
  interval_cases c <;> decide

lemma force_zero {S : Finset ℕ} {c : ℕ → ℕ}
    (bound : ∀ s ∈ S, c s ≤ 6)
    (hne : S.Nonempty)
    (h2 : 3 * (∑ s ∈ S, c s) ≤ 2 * S.card + 3 * (∑ s ∈ S, (c s).choose 2))
    (h3 : 10 * (∑ s ∈ S, (c s).choose 3) ≤ 3 * S.card) :
    ∃ s ∈ S, c s = 0 := by
  have pos := card_pos.mpr hne
  by_contra! hn
  have hle := Finset.sum_le_sum (s := S) (fun s hs =>
    overlap (Nat.one_le_iff_ne_zero.mpr (hn s hs)) (bound s hs))
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hle
  omega

/-- Within one step the three labels have distinct second coordinates.
    Across two steps a repeated label forces agreement modulo its divisor. -/
lemma triple_separation {p : ℕ} (hp : p.Prime)
    (A : Finset ℕ) (B : ℕ → Finset (ℕ × ℕ))
    (hsize : ∀ s ∈ A, s ≤ p)
    (info : ∀ s ∈ A, ∀ x ∈ B s, x.1 ∈ Icc 1 6 ∧
      x.2 = (p - x.1*(210*s)).minFac ∧ x.2.Prime ∧
      6 < x.2 ∧ x.2 < p ∧ p < x.2^3 ∧ p ≡ x.1 * (210*s) [MOD x.2]) :
    (A : Set ℕ).PairwiseDisjoint fun s => powersetCard 3 (B s) := by
  intro s hs t ht hne
  apply disjoint_left.mpr
  intro T hTs hTt
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hTs
  have hsub' := (mem_powersetCard.mp hTt).1
  have inj : Set.InjOn Prod.snd (T : Set (ℕ × ℕ)) := by
    rintro ⟨i,q⟩ hx ⟨j,r⟩ hy eq
    change q = r at eq
    subst r
    obtain ⟨hi, -, pr, h6, lt, -, ei⟩ := info s hs _ (hsub hx)
    obtain ⟨hj, -, -, -, -, -, ej⟩ := info s hs _ (hsub hy)
    have e := cancel_label hp pr lt ei ej
    have ij := e.eq_of_lt_of_lt ((mem_Icc.mp hi).2.trans_lt h6) ((mem_Icc.mp hj).2.trans_lt h6)
    exact Prod.ext ij rfl
  have card : (T.image Prod.snd).card = 3 := (card_image_of_injOn inj).trans hc
  have moduli : ∀ q ∈ T.image Prod.snd, q.Prime ∧ p < q^3 ∧ s ≡ t [MOD q] := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨-, -, pr, -, lt, big, es⟩ := info s hs _ (hsub hx)
    obtain ⟨-, -, -, -, -, -, et⟩ := info t ht _ (hsub' hx)
    refine ⟨pr, big, cancel_label (u := x.1*210) hp pr lt ?_ ?_⟩
    · rwa [show s * (x.1*210) = x.1*(210*s) by ring]
    · rwa [show t * (x.1*210) = x.1*(210*t) by ring]
  apply hne
  rcases le_total s t with le|le
  · exact step_of_triple card (hsize t ht) le moduli
  · exact (step_of_triple card (hsize s hs) le (fun q hq =>
      ⟨(moduli q hq).1, (moduli q hq).2.1, (moduli q hq).2.2.symm⟩)).symm

lemma prime_row {p s : ℕ} (hsize : 1260*s + 2 ≤ p)
    (hzero : (((Icc 1 6) ×ˢ (Icc 2 p.sqrt)).filter fun x =>
      x.1 * (210*s) + x.2^2 ≤ p ∧ p ≡ x.1 * (210*s) [MOD x.2]).card = 0) :
    ∀ i ∈ Icc 1 6, (p - i*(210*s)).Prime := by
  intro i hi
  have hi' := Nat.mul_le_mul_right (210*s) (mem_Icc.mp hi).2
  let n := p - i*(210*s)
  have h2 : 2 ≤ n := by unfold n; omega
  by_contra h
  have small : n.minFac^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
  have bound : n.minFac ≤ p.sqrt :=
    Nat.le_sqrt.mpr (by rw [← sq]; exact small.trans (Nat.sub_le _ _))
  have he := ((Nat.modEq_iff_dvd' (by omega : i*(210*s) ≤ p)).mpr (Nat.minFac_dvd _)).symm
  have hm : (i, n.minFac) ∈ (((Icc 1 6) ×ˢ (Icc 2 p.sqrt)).filter fun x =>
      x.1 * (210*s) + x.2^2 ≤ p ∧ p ≡ x.1 * (210*s) [MOD x.2]) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hi,
      mem_Icc.mpr ⟨(Nat.minFac_prime (by omega : n ≠ 1)).two_le, bound⟩⟩,
      by dsimp; unfold n at *; omega, he⟩
  rw [card_eq_zero.mp hzero] at hm
  exact notMem_empty _ hm

theorem main : H1 → H2 → H3 → OMA.R_oeis_a216468_R2.H2 := by
  intro hcov hpair htriple p hpl hp
  let A := (Icc 1 ((p - 2) / 1260)).filter fun s =>
      ∀ i ∈ Icc 1 6, 10000 * p^3 < (p - i * (210*s)).minFac^7
  let B := fun s : ℕ => ((Icc 1 6) ×ˢ (Icc 2 p.sqrt)).filter fun x =>
      x.1 * (210*s) + x.2^2 ≤ p ∧ p ≡ x.1 * (210*s) [MOD x.2]
  have sizes : ∀ s ∈ A, 1260*s + 2 ≤ p := by
    intro s hs
    have := (mem_Icc.mp (mem_filter.mp hs).1).2
    omega
  have info : ∀ s ∈ A, ∀ x ∈ B s, x.1 ∈ Icc 1 6 ∧
      x.2 = (p - x.1*(210*s)).minFac ∧ x.2.Prime ∧
      6 < x.2 ∧ x.2 < p ∧ p < x.2^3 ∧ p ≡ x.1 * (210*s) [MOD x.2] :=
    fun s hs _ hx => label_info hpl (sizes s hs) (mem_filter.mp hs).2 hx
  have six : ∀ s ∈ A, (B s).card ≤ 6 := by
    intro s hs
    let f := fun i : ℕ => (i, (p - i*(210*s)).minFac)
    have sub : B s ⊆ (Icc 1 6).image f := by
      intro x hx
      obtain ⟨hi, eq, -⟩ := info s hs x hx
      exact mem_image.mpr ⟨x.1, hi, Prod.ext rfl eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by decide))
  have sep := triple_separation hp A B (fun s hs => by have := sizes s hs; omega) info
  have nonempty : A.Nonempty := passes_sieve hpl hp (hcov p hpl hp)
  have pairs : 3 * (∑ s ∈ A, (B s).card) ≤
      2 * A.card + 3 * (∑ s ∈ A, (powersetCard 2 (B s)).card) := hpair p hpl hp
  have triples : 10 * (A.biUnion fun s => powersetCard 3 (B s)).card ≤ 3 * A.card :=
    htriple p hpl hp
  rw [card_biUnion sep] at triples
  simp only [card_powersetCard] at pairs triples
  obtain ⟨s, hs, h0⟩ := force_zero (c := fun s => (B s).card) six nonempty pairs triples
  have le := mem_Icc.mp (mem_filter.mp hs).1
  exact Or.inl ⟨s, mem_Icc.mpr ⟨le.1, by omega⟩, prime_row (sizes s hs) h0⟩

end OMA.R_oeis_a216468_R2_H2_R1
