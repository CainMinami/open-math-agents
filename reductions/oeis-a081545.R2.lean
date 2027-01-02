import OMAStatements.S_oeis_a081545

-- Reduction oeis-a081545.R2 of A081545: Smallest prime which is 1 more than the product of n distinct composite numbers.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a081545_R2

open OMA.S_oeis_a081545 Filter Topology
open scoped Classical

/-!
Fix the first n composites and take the two remaining factors from adjacent
intervals of h even numbers each, starting just above the next composite.
We count index pairs throughout, so equal products cause no multiplicity issue.

The choice h = 2π(n) serves two purposes. It is sublinear by Chebyshev,
and each prime through n can remove at most one column per row for large n.
Consequently at least half the box survives the initial sieve.

The three open estimates below concern this surviving set F. The first
permits semiprimes. The others only require upper bounds on fourth-root
sifted products, allowing a composite larger factor. The boundary p^4 = q^3
for v = pq corresponds to p = v^(3/7). With denominator 20n the constants
leave a surplus of 48 − 26 − 21 = 1.
-/

/-- Relative lower bound for sifting from n up to the cube root. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let h := 2 * n.primeCounting
    let m := Nat.nth IsComposite n / 2 + 1
    let box := (Finset.range h) ×ˢ (Finset.range h)
    let v := fun ij : ℕ × ℕ => 1 + compProd n * (2 * (m + ij.1)) * (2 * (m + h + ij.2))
    let F := box.filter fun ij => ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v ij
    12 * F.card ≤ 5 * n * (F.filter fun ij =>
      ∀ p : ℕ, n < p → p ^ 3 ≤ v ij → ¬ p ∣ v ij).card

/-- Fourth-root sieve, smaller factor between the 1/3 and 3/7 powers. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let h := 2 * n.primeCounting
    let m := Nat.nth IsComposite n / 2 + 1
    let box := (Finset.range h) ×ˢ (Finset.range h)
    let v := fun ij : ℕ × ℕ => 1 + compProd n * (2 * (m + ij.1)) * (2 * (m + h + ij.2))
    let F := box.filter fun ij => ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v ij
    10 * n * (F.filter fun ij =>
      (∀ d : ℕ, n < d → d ^ 4 ≤ v ij → ¬ d ∣ v ij) ∧
      ∃ p q : ℕ, p ≤ q ∧ q < p ^ 2 ∧ p ^ 4 < q ^ 3 ∧ v ij = p * q).card ≤ 13 * F.card

/-- Fourth-root sieve, smaller factor between the 3/7 and 1/2 powers. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let h := 2 * n.primeCounting
    let m := Nat.nth IsComposite n / 2 + 1
    let box := (Finset.range h) ×ˢ (Finset.range h)
    let v := fun ij : ℕ × ℕ => 1 + compProd n * (2 * (m + ij.1)) * (2 * (m + h + ij.2))
    let F := box.filter fun ij => ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v ij
    20 * n * (F.filter fun ij =>
      (∀ d : ℕ, n < d → d ^ 4 ≤ v ij → ¬ d ∣ v ij) ∧
      ∃ p q : ℕ, p ≤ q ∧ q ^ 3 ≤ p ^ 4 ∧ v ij = p * q).card ≤
        21 * F.card

lemma evenComp {x : ℕ} (hx : 4 ≤ x) (he : 2 ∣ x) : IsComposite x := by
  refine ⟨hx, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd 2 he with h | h <;> omega

lemma infComp : {x : ℕ | IsComposite x}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 * i + 4) ?_ ?_
  · intro i j hij
    dsimp at hij
    omega
  · exact fun i => evenComp (by omega) ⟨i + 2, by ring⟩

lemma nthComp (i : ℕ) : IsComposite (Nat.nth IsComposite i) :=
  Nat.nth_mem_of_infinite infComp i

lemma nthMono : StrictMono (Nat.nth IsComposite) :=
  Nat.nth_strictMono infComp

lemma nthBound (n : ℕ) : n + 4 ≤ Nat.nth IsComposite n := by
  induction n with
  | zero => exact (nthComp 0).1
  | succ n ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (nthMono (Nat.lt_succ_self n)))

lemma basePos (n : ℕ) : 0 < compProd n := by
  unfold compProd
  exact Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide) (nthComp i).1

lemma baseNext (n : ℕ) : compProd (n + 1) = compProd n * Nat.nth IsComposite n :=
  Finset.prod_range_succ _ n

lemma baseDvd {x n : ℕ} (hx : IsComposite x) (hlt : x < Nat.nth IsComposite n) :
    x ∣ compProd n := by
  have hi : Nat.count IsComposite x < n := by
    rw [← nthMono.lt_iff_lt, Nat.nth_count hx]
    exact hlt
  have hdiv := Finset.dvd_prod_of_mem (Nat.nth IsComposite) (Finset.mem_range.mpr hi)
  rw [Nat.nth_count hx] at hdiv
  exact hdiv

lemma noSmall {n x y d : ℕ} (hd : 2 ≤ d) (h : 2 * d ≤ n) :
    ¬ d ∣ 1 + compProd n * x * y := by
  have hdiv : d ∣ compProd n :=
    dvd_trans (dvd_mul_left d 2) (baseDvd (evenComp (by omega) (dvd_mul_right 2 d))
      (by have := nthBound n; omega))
  intro hbad
  have hone := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv x) y)).mp hbad
  have := Nat.le_of_dvd Nat.one_pos hone
  omega

/-- Two hits in one row would give a positive index difference divisible by p but below p. -/
lemma row_unique {n h m i j l p : ℕ} (hh : 2 * h ≤ n)
    (hp : Nat.Prime p) (hj : j < h) (hl : l < h)
    (hdj : p ∣ 1 + compProd n * (2 * (m + i)) * (2 * (m + h + j)))
    (hdl : p ∣ 1 + compProd n * (2 * (m + i)) * (2 * (m + h + l))) :
    j = l := by
  have hbig : n < 2 * p := lt_of_not_ge fun h => noSmall hp.two_le h hdj
  let v := fun a => 1 + compProd n * (2 * (m + i)) * (2 * (m + h + a))
  have aux (a b : ℕ) (ha : a < b) (hb : b < h) (da : p ∣ v a) (db : p ∣ v b) : False := by
    have heb : v a * (m + h + b) = v b * (m + h + a) + (b - a) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha.le
      rw [Nat.add_sub_cancel_left]
      unfold v
      ring
    have hd : p ∣ b - a := by
      rw [← Nat.dvd_add_right (dvd_mul_of_dvd_left db (m + h + a)), ← heb]
      exact dvd_mul_of_dvd_left da _
    have := Nat.le_of_dvd (by omega : 0 < b - a) hd
    omega
  rcases lt_trichotomy j l with h1 | h1 | h1
  · exact (aux _ _ h1 hl hdj hdl).elim
  · exact h1
  · exact (aux _ _ h1 hj hdl hdj).elim

/-- At least half of the box survives sieving by every prime through n. -/
lemma half_box {n h m : ℕ} (he : h = 2 * n.primeCounting) (hh : 2 * h ≤ n)
    (v : ℕ × ℕ → ℕ)
    (hv : ∀ ij, v ij = 1 + compProd n * (2 * (m + ij.1)) * (2 * (m + h + ij.2))) :
    h ^ 2 ≤ 2 * (((Finset.range h) ×ˢ (Finset.range h)).filter fun ij =>
      ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v ij).card := by
  let box := (Finset.range h) ×ˢ (Finset.range h)
  let P := (Finset.range (n + 1)).filter Nat.Prime
  let survives := fun ij => ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v ij
  let hit := fun p : ℕ => box.filter fun ij => p ∣ v ij
  have hpcount : P.card = n.primeCounting := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (n + 1)).symm
  have hcol (p : ℕ) (hp : p ∈ P) : (hit p).card ≤ h := by
    have hm : ∀ z ∈ hit p, z.1 < h ∧ z.2 < h ∧
        p ∣ 1 + compProd n * (2 * (m + z.1)) * (2 * (m + h + z.2)) := by
      intro z hz
      simp only [hit, box, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hv] at hz
      exact ⟨hz.1.1, hz.1.2, hz.2⟩
    rw [← Finset.card_range h]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · exact fun z hz => Finset.mem_range.mpr (hm z hz).1
    · rintro ⟨i, j⟩ hij ⟨i', l⟩ hil heq
      change i = i' at heq
      subst i'
      have h1 := (hm _ hij).2
      have h2 := (hm _ hil).2
      exact Prod.ext rfl (row_unique hh (Finset.mem_filter.mp hp).2 h1.1 h2.1 h1.2 h2.2)
  have bad : (box.filter fun ij => ¬ survives ij).card ≤ n.primeCounting * h := by
    calc
      _ ≤ (P.biUnion hit).card := by
        apply Finset.card_le_card
        intro ij hij
        obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hij
        unfold survives at hn
        push Not at hn
        obtain ⟨p, hp, hpn, hd⟩ := hn
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpn), hp⟩, Finset.mem_filter.mpr ⟨hb, hd⟩⟩
      _ ≤ ∑ p ∈ P, (hit p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, h := Finset.sum_le_sum hcol
      _ = _ := by simp [hpcount]
  have tot := Finset.card_filter_add_card_filter_not (s := box) survives
  have hb : box.card = h ^ 2 := by simp [box, pow_two]
  have hd : 2 * (n.primeCounting * h) = h ^ 2 := by rw [← mul_assoc, ← he, pow_two]
  change h ^ 2 ≤ 2 * (box.filter survives).card
  omega

/-- This form of sublinear growth avoids introducing real error terms into the product bounds. -/
lemma narrow (t : ℕ) : ∀ᶠ n : ℕ in atTop, (2 * n.primeCounting) * t ≤ n := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    (Real.tendsto_log_atTop.comp hn).eventually
      (eventually_ge_atTop (2 * (Real.log 4 + 1) * (t : ℝ))),
    hn.eventually (eventually_gt_atTop 1)] with n hp hl hn1
  rw [Nat.floor_natCast] at hp
  change 2 * (Real.log 4 + 1) * (t : ℝ) ≤ Real.log (n : ℝ) at hl
  have hlog := Real.log_pos hn1
  have hreal : 2 * (n.primeCounting : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    have he := (le_div_iff₀ hlog).mp hp
    nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (t : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (n : ℝ) by positivity)]
  exact_mod_cast hreal

lemma rough_or_pair (v : ℕ) (hv : 1 < v)
    (hs : ∀ p : ℕ, Nat.Prime p → p ^ 3 ≤ v → ¬ p ∣ v) :
    Nat.Prime v ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ q < p ^ 2 ∧ v = p * q := by
  by_cases hpv : Nat.Prime v
  · exact Or.inl hpv
  right
  let p := v.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd v
  change v = p * q at hq
  have hle : p ≤ q := by
    have hsq : p * p ≤ v := by simpa [p, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < v) hpv
    rw [hq] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp.pos
  have hgt : v < p ^ 3 := lt_of_not_ge fun hl => hs p hp hl (Nat.minFac_dvd v)
  have hlt : q < p ^ 2 := by
    rw [hq, pow_succ', pow_two] at hgt
    rw [pow_two]
    exact Nat.lt_of_mul_lt_mul_left hgt
  refine ⟨p, q, hp, ?_, hle, hlt, hq⟩
  by_contra hn
  have hq2 := hp.two_le.trans hle
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd q) (show q ∣ v from ⟨p, by rw [hq, mul_comm]⟩))
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  nlinarith

lemma admissible {n x y : ℕ}
    (hcx : Nat.nth IsComposite n < x) (hxy : x < y)
    (hx : IsComposite x) (hy : IsComposite y) :
    ∃ S : Finset ℕ, S.card = n + 2 ∧ (∀ z ∈ S, IsComposite z) ∧
      ∏ z ∈ S, z = compProd n * x * y := by
  let T := (Finset.range n).image (Nat.nth IsComposite)
  have hT : ∀ z ∈ T, IsComposite z ∧ z < Nat.nth IsComposite n := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨nthComp i, nthMono (Finset.mem_range.mp hi)⟩
  have hxt : x ∉ T := fun h => (hT x h).2.not_ge hcx.le
  have hyt : y ∉ insert x T := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | hyT
    · exact (lt_irrefl _ hxy)
    · exact (hT y hyT).2.not_ge (hcx.trans hxy).le
  refine ⟨insert y (insert x T), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hyt, Finset.card_insert_of_notMem hxt]
    simp [T, Finset.card_image_of_injective _ nthMono.injective]
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hy
    · exact hx
    · exact (hT z hz).1
  · have ht : ∏ z ∈ T, z = compProd n := by
      unfold T compProd
      rw [Finset.prod_image nthMono.injective.injOn]
    rw [Finset.prod_insert hyt, Finset.prod_insert hxt, ht]
    ac_rfl

-- Order bound adapted from the proved oeis-a081545.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/proofs/oeis-a081545.R1.H1.lean#L11-L29 (via LTS Wiki)
lemma leastProduct (k : ℕ) (S : Finset ℕ) (hs : S.card = k)
    (hc : ∀ x ∈ S, IsComposite x) : compProd k ≤ ∏ x ∈ S, x := by
  have lower (i : ℕ) (hi : i < k) :
      Nat.nth IsComposite i ≤ S.orderEmbOfFin hs ⟨i, hi⟩ := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [Nat.nth_eq_sInf]
      refine Nat.sInf_le ⟨hc _ (S.orderEmbOfFin_mem hs _), ?_⟩
      intro j hj
      exact (ih j hj (hj.trans hi)).trans_lt
        ((S.orderEmbOfFin hs).strictMono (Fin.mk_lt_mk.mpr hj))
  calc
    compProd k = ∏ i : Fin k, Nat.nth IsComposite i.val :=
      (Fin.prod_univ_eq_prod_range (Nat.nth IsComposite) k).symm
    _ ≤ ∏ i : Fin k, S.orderEmbOfFin hs i :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => lower i.val i.isLt)
    _ = ∏ x ∈ S, x := by
      conv_rhs => rw [← S.image_orderEmbOfFin_univ hs, Finset.prod_image
        (S.orderEmbOfFin hs).injective.injOn]

lemma squeezeMinimum {k v : ℕ} (hp : Nat.Prime v)
    (hs : ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, IsComposite x) ∧ v = 1 + ∏ x ∈ S, x) :
    compProd k < a k ∧ a k ≤ v := by
  have hm : a k ∈ {p : ℕ | Nat.Prime p ∧ ∃ S : Finset ℕ, S.card = k ∧
        (∀ x ∈ S, IsComposite x) ∧ p = 1 + ∏ x ∈ S, x} :=
    Nat.sInf_mem ⟨v, hp, hs⟩
  refine ⟨?_, Nat.sInf_le ⟨hp, hs⟩⟩
  obtain ⟨_, S, hc, ht, he⟩ := hm
  have hl := leastProduct k S hc ht
  omega

/-- If h is at most c/t then the relative excess is at most 9/t + 16/t². -/
lemma scaledCandidate {h t c d Q x y : ℕ}
    (ht : 0 < t) (hQ : 0 < Q) (htc : t ≤ c) (hcd : c ≤ d)
    (hht : h * t ≤ c) (hx : x ≤ c + 4 * h) (hy : y ≤ c + 4 * h) :
    (1 + Q * x * y) * t ^ 2 ≤ (Q * c * d) * (t ^ 2 + 9 * t + 16) := by
  have hc : 1 ≤ c := ht.trans_le htc
  have hd : t ≤ d := htc.trans hcd
  have h1 : t ^ 2 ≤ Q * c * d * t := by
    have hle : t ≤ Q * c * d := by
      simpa only [one_mul] using Nat.mul_le_mul (show 1 ≤ Q * c from Nat.mul_pos hQ hc) hd
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hle
  have h2 : x * t ≤ c * (t + 4) := by nlinarith [Nat.mul_le_mul_right t hx]
  have h3 : y * t ≤ d * (t + 4) := by
    have : y * t ≤ c * (t + 4) := by nlinarith [Nat.mul_le_mul_right t hy]
    exact this.trans (Nat.mul_le_mul_right _ hcd)
  calc
    _ = t ^ 2 + Q * ((x * t) * (y * t)) := by ring
    _ ≤ Q * c * d * t + Q * ((c * (t + 4)) * (d * (t + 4))) :=
      Nat.add_le_add h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))
    _ = _ := by ring

/-- Charging composites to the two multiplication ranges leaves
at least one prime index per 20n indices of the initial sieve. -/
lemma box_count (n : ℕ) (F : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℕ)
    (hv : ∀ z ∈ F, 1 < v z)
    (hsmall : ∀ z ∈ F, ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v z)
    (hR : 12 * F.card ≤ 5 * n * (F.filter fun z =>
      ∀ p : ℕ, n < p → p ^ 3 ≤ v z → ¬ p ∣ v z).card)
    (hA : 10 * n * (F.filter fun z =>
      (∀ d : ℕ, n < d → d ^ 4 ≤ v z → ¬ d ∣ v z) ∧
      ∃ p q : ℕ, p ≤ q ∧ q < p ^ 2 ∧ p ^ 4 < q ^ 3 ∧ v z = p * q).card ≤ 13 * F.card)
    (hB : 20 * n * (F.filter fun z =>
      (∀ d : ℕ, n < d → d ^ 4 ≤ v z → ¬ d ∣ v z) ∧
      ∃ p q : ℕ, p ≤ q ∧ q ^ 3 ≤ p ^ 4 ∧ v z = p * q).card ≤
        21 * F.card) :
    F.card ≤ 20 * n * (F.filter fun z => Nat.Prime (v z)).card := by
  let R := F.filter fun z =>
    ∀ p : ℕ, n < p → p ^ 3 ≤ v z → ¬ p ∣ v z
  let A := F.filter fun z =>
    (∀ d : ℕ, n < d → d ^ 4 ≤ v z → ¬ d ∣ v z) ∧
      ∃ p q : ℕ, p ≤ q ∧ q < p ^ 2 ∧ p ^ 4 < q ^ 3 ∧ v z = p * q
  let B := F.filter fun z =>
    (∀ d : ℕ, n < d → d ^ 4 ≤ v z → ¬ d ∣ v z) ∧
      ∃ p q : ℕ, p ≤ q ∧ q ^ 3 ≤ p ^ 4 ∧ v z = p * q
  let P := F.filter fun z => Nat.Prime (v z)
  have hsub : R ⊆ P ∪ (A ∪ B) := by
    intro z hz
    obtain ⟨hzF, ht⟩ := Finset.mem_filter.mp hz
    have hr : ∀ p : ℕ, Nat.Prime p → p ^ 3 ≤ v z → ¬ p ∣ v z := by
      intro p hp hcube
      rcases le_or_gt p n with h | h
      · exact hsmall z hzF p hp h
      · exact ht p h hcube
    have hs : ∀ d : ℕ, n < d → d ^ 4 ≤ v z → ¬ d ∣ v z := by
      intro d hd hd4
      exact ht d hd ((Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 3 ≤ 4)).trans hd4)
    rcases rough_or_pair _ (hv z hzF) hr with h | ⟨p, q, _, _, hl, hu, he⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzF, h⟩)
    apply Finset.mem_union_right
    rcases lt_or_ge (p ^ 4) (q ^ 3) with hc | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hzF, hs, p, q, hl, hu, hc, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hzF, hs, p, q, hl, hc, he⟩)
  have hcount : R.card ≤ P.card + (A.card + B.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  change 12 * F.card ≤ 5 * n * R.card at hR
  change 10 * n * A.card ≤ 13 * F.card at hA
  change 20 * n * B.card ≤ 21 * F.card at hB
  change F.card ≤ 20 * n * P.card
  linarith only [hR, hA, hB, Nat.mul_le_mul_left (20 * n) hcount]

lemma find_indices (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ᶠ n : ℕ in atTop,
      let h := 2 * n.primeCounting
      let m := Nat.nth IsComposite n / 2 + 1
      ∃ i j : ℕ, i < h ∧ j < h ∧
        Nat.Prime (1 + compProd n * (2 * (m + i)) * (2 * (m + h + j))) := by
  filter_upwards [h1, h2, h3, narrow 2, Nat.tendsto_primeCounting.eventually
    (eventually_ge_atTop 1)] with n hR hA hB hn hp
  let h := 2 * n.primeCounting
  let m := Nat.nth IsComposite n / 2 + 1
  let box := (Finset.range h) ×ˢ (Finset.range h)
  let v := fun ij : ℕ × ℕ => 1 + compProd n * (2 * (m + ij.1)) * (2 * (m + h + ij.2))
  let F := box.filter fun ij => ∀ p : ℕ, Nat.Prime p → p ≤ n → ¬ p ∣ v ij
  have hh : 2 * h ≤ n := by rw [mul_comm]; exact hn
  have hpos : 0 < h := by unfold h; omega
  have hhalf : h ^ 2 ≤ 2 * F.card := half_box (m := m) rfl hh v (fun _ => rfl)
  have hgt : ∀ ij ∈ F, 1 < v ij := by
    intro z _
    have := basePos n
    have hm : 0 < m := Nat.succ_pos _
    unfold v
    exact Nat.lt_add_of_pos_right (by positivity)
  have hcnt := box_count n F v hgt (fun _ hz => (Finset.mem_filter.mp hz).2) hR hA hB
  have hpr : 0 < (F.filter fun z => Nat.Prime (v z)).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hcnt
    have : 0 < h ^ 2 := by positivity
    omega
  obtain ⟨⟨i, j⟩, hmem⟩ := Finset.card_pos.mp hpr
  obtain ⟨hf, hprime⟩ := Finset.mem_filter.mp hmem
  have hb : (i, j) ∈ box := (Finset.mem_filter.mp hf).1
  simp only [box, Finset.mem_product, Finset.mem_range] at hb
  exact ⟨i, j, hb.1, hb.2, hprime⟩

lemma scaledBounds (h1 : H1) (h2 : H2) (h3 : H3) (t : ℕ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, compProd (n + 2) < a (n + 2) ∧
      a (n + 2) * t ^ 2 ≤ compProd (n + 2) * (t ^ 2 + 9 * t + 16) := by
  filter_upwards [find_indices h1 h2 h3, narrow t, eventually_ge_atTop t] with n hz hw hn
  let c := Nat.nth IsComposite n
  let h := 2 * n.primeCounting
  let m := c / 2 + 1
  obtain ⟨i, j, hi, hj, hp⟩ := hz
  change i < h at hi
  change j < h at hj
  let x := 2 * (m + i)
  let y := 2 * (m + h + j)
  have hc : n + 4 ≤ c := nthBound n
  have hx : c < x := by unfold x m; omega
  have hy : x < y := by unfold x y; omega
  have hu : y ≤ c + 4 * h := by unfold y m; omega
  have hxc : IsComposite x := evenComp (by omega) (dvd_mul_right _ _)
  have hyc : IsComposite y := evenComp (by omega) (dvd_mul_right _ _)
  obtain ⟨S, hs, hcs, he⟩ := admissible hx hy hxc hyc
  have hv : Nat.Prime (1 + compProd n * x * y) := hp
  have hb := squeezeMinimum (k := n + 2) hv ⟨S, hs, hcs, by rw [he]⟩
  refine ⟨hb.1, (Nat.mul_le_mul_right _ hb.2).trans ?_⟩
  rw [baseNext (n + 1), baseNext n]
  have htn : h * t ≤ n := hw
  exact scaledCandidate (c := c) (h := h) ht (basePos n) (by omega)
    (nthMono (Nat.lt_succ_self n)).le (by omega) (by omega) hu

lemma squeezeLimit (hb : ∀ t : ℕ, 0 < t → ∀ᶠ n : ℕ in atTop,
    compProd (n + 2) < a (n + 2) ∧ a (n + 2) * t ^ 2 ≤ compProd (n + 2) * (t ^ 2 + 9 * t + 16)) :
    Tendsto (fun k : ℕ => (a k : ℝ) / (compProd k : ℝ)) atTop (nhds 1) := by
  rw [← tendsto_add_atTop_iff_nat 2, tendsto_order]
  constructor
  · intro b h
    filter_upwards [hb 1 Nat.one_pos] with n hn
    have hpos : 0 < (compProd (n + 2) : ℝ) := Nat.cast_pos.mpr (basePos _)
    apply h.trans
    rw [lt_div_iff₀ hpos, one_mul]
    exact Nat.cast_lt.mpr hn.1
  · intro b h
    obtain ⟨t, ht⟩ := exists_nat_gt (25 / (b - 1))
    have hb1 : 0 < b - 1 := by linarith
    have ht0 : 0 < (t : ℝ) := lt_trans (by positivity) ht
    have htN : 0 < t := Nat.cast_pos.mp ht0
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from htN)
    have hmul := (div_lt_iff₀ hb1).mp ht
    have ht2 : (t : ℝ) ^ 2 + 9 * t + 16 < b * t ^ 2 := by
      nlinarith only [mul_lt_mul_of_pos_right hmul ht0, ht1]
    filter_upwards [hb t htN] with n hn
    have hp : 0 < (compProd (n + 2) : ℝ) := Nat.cast_pos.mpr (basePos _)
    have hr : (a (n + 2) : ℝ) * (t : ℝ) ^ 2 ≤
        (compProd (n + 2) : ℝ) * ((t : ℝ) ^ 2 + 9 * t + 16) := by exact_mod_cast hn.2
    rw [div_lt_iff₀ hp]
    apply (mul_lt_mul_iff_left₀ (pow_pos ht0 2)).mp
    exact hr.trans_lt ((mul_lt_mul_of_pos_left ht2 hp).trans_eq (by ring))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a081545.main := by
  intro h1 h2 h3
  exact squeezeLimit (scaledBounds h1 h2 h3)

end OMA.R_oeis_a081545_R2
