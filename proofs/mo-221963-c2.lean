import OMAStatements.S_mo_221963_c2
open Finset Filter OMA.S_mo_221963_c2

namespace CoprimePacking

variable {c n d : ℕ} {a : Finset (Finset ℕ)} {s t : Finset ℕ}

lemma block : s ∈ blocks c n ↔
    (s ⊆ window n ∧ s.card = c) ∧ (s : Set ℕ).Pairwise Nat.Coprime := by
  simp only [blocks, mem_filter, mem_powersetCard]

lemma fam : a ∈ families c n d ↔ a ⊆ blocks c n ∧
    (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d := by
  simp only [families, mem_filter, mem_powerset]

lemma best (c n d : ℕ) : ∃ a ∈ families c n d, extremum c n d = a.card :=
  exists_mem_eq_sup _ ⟨∅, fam.mpr ⟨empty_subset _, by simp⟩⟩ _

lemma lower (ha : a ∈ families c n d) : a.card ≤ extremum c n d :=
  le_sup (f := Finset.card) ha

lemma loose (h : c ≤ d + 1) : extremum c n d = (blocks c n).card := by
  obtain ⟨a,ha,e⟩ := best c n d
  refine le_antisymm (e.le.trans (card_le_card (fam.mp ha).1)) (lower (fam.mpr ⟨Subset.rfl, ?_⟩))
  intro s hs t ht ne
  have es := (block.mp hs).1.2
  have et := (block.mp ht).1.2
  by_contra! bad
  exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega : s.card ≤ (s ∩ t).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega)))

lemma packing (h : d + 1 ≤ c) :
    extremum c n d * c.choose (d+1) ≤ (window n).card.choose (d+1) ∧
    (blocks c n).card ≤ extremum c n d * c.choose (d+1) *
      ((window n).card - (d+1)).choose (c - (d+1)) := by
  classical
  obtain ⟨a,ha,e⟩ := best c n d
  obtain ⟨sub,pw⟩ := fam.mp ha
  let r := d+1
  let b := a.biUnion (powersetCard r)
  have dis : (a : Set (Finset ℕ)).PairwiseDisjoint (powersetCard r) := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨us,eu⟩ := mem_powersetCard.mp hu
    have le := card_le_card (subset_inter us (mem_powersetCard.mp hv).1)
    have := pw hs ht ne
    omega
  have eb : b.card = extremum c n d * c.choose r := by
    rw [e, show b = _ from rfl, card_biUnion dis, sum_congr rfl
      (g := fun _ => c.choose r) (fun s hs => by rw [card_powersetCard, (block.mp (sub hs)).1.2])]
    simp
  have sb : b ⊆ (window n).powersetCard r := by
    intro u hu
    obtain ⟨s,hs,hu⟩ := mem_biUnion.mp hu
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hu).1.trans (block.mp (sub hs)).1.1,
      (mem_powersetCard.mp hu).2⟩
  change extremum c n d * c.choose r ≤ _ ∧ _ ≤ extremum c n d * c.choose r * _
  rw [← eb]
  refine ⟨(card_le_card sb).trans (card_powersetCard _ _).le, ?_⟩
  let extn := fun u : Finset ℕ =>
    (((window n) \ u).powersetCard (c-r)).image (fun v => u ∪ v)
  have cover : blocks c n ⊆ b.biUnion extn := by
    intro t ht
    obtain ⟨tw,tc⟩ := (block.mp ht).1
    have hit : ∃ s ∈ a, r ≤ (s ∩ t).card := by
      by_contra! miss
      have nt : t ∉ a := fun ht' => by simpa [tc, r, h.not_gt] using miss t ht'
      have hi : insert t a ∈ families c n d := by
        refine fam.mpr ⟨insert_subset ht sub, ?_⟩
        rw [coe_insert, Set.pairwise_insert]
        exact ⟨pw, fun s hs _ => ⟨by rw [inter_comm]; exact Nat.le_of_lt_succ (miss s hs),
          Nat.le_of_lt_succ (miss s hs)⟩⟩
      have := lower hi
      rw [card_insert_of_notMem nt, e] at this
      omega
    obtain ⟨s,hs,le⟩ := hit
    obtain ⟨u,hu,eu⟩ := exists_subset_card_eq le
    have ut := hu.trans inter_subset_right
    refine mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨s,hs,
      mem_powersetCard.mpr ⟨hu.trans inter_subset_left,eu⟩⟩, ?_⟩
    refine mem_image.mpr ⟨t \ u, mem_powersetCard.mpr ⟨sdiff_subset_sdiff tw Subset.rfl, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset ut, tc, eu]
    · exact union_sdiff_of_subset ut
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => ((window n).card-r).choose (c-r)) ?_).trans (by simp [r])
  intro u hu
  obtain ⟨uw,eu⟩ := mem_powersetCard.mp (sb hu)
  unfold extn
  exact card_image_le.trans (by rw [card_powersetCard, card_sdiff_of_subset uw, eu])

lemma cross {x y : ℕ} (hx : x ∈ primes n) (hy : y ∈ window n) (hne : x ≠ y) :
    Nat.Coprime x y := by
  obtain ⟨hw,hp⟩ := mem_filter.mp hx
  obtain ⟨_,ly⟩ := mem_Ioo.mp hy
  have lx := (mem_Ioo.mp hw).1
  have py := (mem_Ioo.mp hy).1
  exact hp.coprime_iff_not_dvd.mpr fun dv =>
    hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) dv (by omega)).symm

lemma primeBlock (hs : s ⊆ primes n) : s ∈ blocks s.card n := by
  have sw : s ⊆ window n := hs.trans (filter_subset _ _)
  exact block.mpr ⟨⟨sw,rfl⟩,fun _ hx _ hy ne => cross (hs hx) (sw hy) ne⟩

lemma few (hs : s ∈ blocks c n) : (s \ primes n).card ≤ n.sqrt := by
  obtain ⟨⟨sw,_⟩,pw⟩ := block.mp hs
  rw [← card_range n.sqrt]
  refine card_le_card_of_injOn (fun x => x.minFac - 1) ?_ ?_
  · intro x hx
    obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (sw xs)
    have hnp : ¬ x.Prime := fun h => xp (mem_filter.mpr ⟨sw xs,h⟩)
    have le := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
    rw [sq] at le
    have := Nat.le_sqrt.mpr (le.trans hi.le)
    have := Nat.minFac_pos x
    exact mem_range.mpr (by change x.minFac - 1 < n.sqrt; omega)
  · intro x hx y hy he
    have xs := (mem_sdiff.mp hx).1
    have ys := (mem_sdiff.mp hy).1
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (sw xs)
    have eq : x.minFac = y.minFac := by
      change x.minFac - 1 = y.minFac - 1 at he
      have := Nat.minFac_pos x
      have := Nat.minFac_pos y
      omega
    by_contra ne
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨x.minFac, Nat.minFac_prime (by omega),
      Nat.minFac_dvd x, eq.symm ▸ Nat.minFac_dvd y⟩ (pw xs ys ne)

lemma dense (hc : c ≤ primeCount n) (hd : primeCount n + 2 * n.sqrt + d < 2*c) :
    extremum c n d = 1 := by
  obtain ⟨a,ha,e⟩ := best c n d
  obtain ⟨sub,pw⟩ := fam.mp ha
  apply le_antisymm
  · rw [e]
    apply card_le_one.mpr
    intro s hs t ht
    by_contra ne
    have hi := pw hs ht ne
    have u : s ∪ t ⊆ primes n ∪ ((s \ primes n) ∪ (t \ primes n)) := by
      intro x hx
      by_cases h : x ∈ primes n
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_union.mpr ((mem_union.mp hx).imp
        (fun z => mem_sdiff.mpr ⟨z,h⟩) (fun z => mem_sdiff.mpr ⟨z,h⟩)))
    have le := (card_le_card u).trans (card_union_le _ _)
    have le' := card_union_le (s \ primes n) (t \ primes n)
    have eq := card_union_add_card_inter s t
    rw [(block.mp (sub hs)).1.2, (block.mp (sub ht)).1.2] at eq
    have := few (sub hs)
    have := few (sub ht)
    unfold primeCount at hd
    omega
  · obtain ⟨s,hs,es⟩ := exists_subset_card_eq (show c ≤ (primes n).card from hc)
    have hb := primeBlock hs
    rw [es] at hb
    simpa using lower (show {s} ∈ families c n d from fam.mpr ⟨singleton_subset_iff.mpr hb, by simp⟩)

lemma many (hn : 8 ≤ n) : primeCount n < extremum (primeCount n) n (primeCount n - 1) := by
  let x := 2 * ((n-1)/2)
  have hw : x ∈ window n := mem_Ioo.mpr (by unfold x; omega)
  have np : x ∉ primes n := by
    intro hx
    have eq := ((mem_filter.mp hx).2.eq_one_or_self_of_dvd 2 (dvd_mul_right _ ((n-1)/2)))
    unfold x at eq
    omega
  let u := insert x (primes n)
  have eu : u.card = primeCount n + 1 := card_insert_of_notMem np
  have wu : u ⊆ window n := insert_subset hw (filter_subset _ _)
  have pu : (u : Set ℕ).Pairwise Nat.Coprime := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|ha'
    · rcases mem_insert.mp hb with h|hb'
      · exact (ne h.symm).elim
      exact (cross hb' hw ne.symm).symm
    exact cross ha' (wu hb) ne
  have su : u.powersetCard (primeCount n) ⊆ blocks (primeCount n) n := by
    intro s hs
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hs
    exact block.mpr ⟨⟨sub.trans wu,eq⟩,pu.mono (coe_subset.mpr sub)⟩
  rw [loose (by omega)]
  have le := card_le_card su
  rw [card_powersetCard,eu,← Nat.choose_symm (by omega : primeCount n ≤ primeCount n + 1),
    Nat.add_sub_cancel_left,Nat.choose_one_right] at le
  exact le

open Nat

-- Split off the primes in the open window in the central binomial product.
-- The estimates for the smaller factors follow Mathlib.NumberTheory.Bertrand.
lemma binom (hn : 8 ≤ n) :
    let t := n/2
    centralBinom t ≤ (2*t) ^ ((2*t).sqrt + primeCount n) * 4 ^ (2*t/3) := by
  let t := n/2
  have ht : 2 < t := by unfold t; omega
  have pos : 0 < 2*t := by omega
  let S := (range (2*t/3+1)).filter Nat.Prime
  let f := fun x : ℕ => x ^ t.centralBinom.factorization x
  have prod : t.centralBinom = ∏ x ∈ S ∪ primes n, f x := by
    rw [← prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro x hx
      rcases mem_union.mp hx with h|h
      · have := mem_range.mp (mem_filter.mp h).1
        exact mem_range.mpr (by omega)
      · have := (mem_Ioo.mp (mem_filter.mp h).1).2
        exact mem_range.mpr (by unfold t; omega)
    intro x hx h
    dsimp only [f]
    by_cases hp : x.Prime
    · have lo : 2*t/3 < x := by
        by_contra! bad
        exact h (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
      have hi : x ≤ t := by
        by_contra! bad
        have l := mem_range.mp hx
        have ne : x ≠ 2*t := by
          intro eq
          have := hp.eq_one_or_self_of_dvd 2 (eq.symm ▸ dvd_mul_right 2 t)
          omega
        exact h (mem_union_right _ (mem_filter.mpr ⟨mem_Ioo.mpr (by unfold t at *; omega),hp⟩))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul ht hi (by omega), pow_zero]
    rw [factorization_eq_zero_of_not_prime _ hp,pow_zero]
  have dis : Disjoint S (primes n) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_range.mp (mem_filter.mp hx).1
    have := (mem_Ioo.mp (mem_filter.mp hy).1).1
    unfold t at *
    omega
  have bound (x : ℕ) : f x ≤ 2*t := pow_factorization_choose_le pos
  change t.centralBinom ≤ (2*t) ^ ((2*t).sqrt + primeCount n) * 4 ^ (2*t/3)
  rw [prod, prod_union dis, ← prod_filter_mul_prod_filter_not S (· ≤ (2*t).sqrt),
    pow_add, mul_right_comm _ ((2*t)^primeCount n)]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => bound p).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ pos
      have e : (Icc 1 (2*t).sqrt).card = (2*t).sqrt := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (card_le_card ?_).trans e.le
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp h1).2.one_lt.le,h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*t/3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1,h2⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  · exact (Finset.prod_le_prod' fun p _ => bound p).trans (by rw [prod_const]; exact le_rfl)

-- Apply the numerical inequality in Bertrand's proof at a smaller scale.
set_option maxHeartbeats 1600000 in
lemma growth (M : ℕ) : ∀ᶠ n : ℕ in atTop, M * 2 * n.sqrt < primeCount n := by
  let B := 8 * (M*2+1)
  let L := B * B
  have hb : 8 ≤ B := by unfold B; omega
  have hl : 2 ≤ L := by unfold L; nlinarith
  have hd : 0 < 2*L := by omega
  filter_upwards [eventually_ge_atTop (2 * ((512 + 8*L) * (2*L))), eventually_ge_atTop 8]
    with n hn hn8
  let t := n/2
  let m := t/(2*L)
  have hm : 512 + 8*L ≤ m := (Nat.le_div_iff_mul_le hd).mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm _ 2]; exact hn))
  have mt : m*(2*L) ≤ t := Nat.div_mul_le_self _ _
  have tm : t < (m+1)*(2*L) := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
  have tn : 2*t ≤ n := by unfold t; omega
  have nle : n ≤ 8*L*m := by
    have : n ≤ 2*t+1 := by unfold t; omega
    nlinarith [Nat.mul_le_mul_left L (show 1 ≤ m by omega)]
  have nsq : n ≤ m^2 := nle.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  let z := (2*m).sqrt
  have hz : 1 ≤ z := Nat.le_sqrt.mpr (by omega)
  have zz : 2*m ≤ 4*(z*z) := by
    have hz' : 2*m < (z+1)*(z+1) := Nat.lt_succ_sqrt _
    nlinarith
  have sn : n.sqrt ≤ 4*B*z := by
    apply Nat.le_of_not_gt
    intro bad
    have bad' := (Nat.mul_self_lt_mul_self bad).trans_le (Nat.sqrt_le n)
    have big := Nat.mul_le_mul_left (4*L) zz
    unfold L at nle big
    nlinarith
  by_contra! small
  have exp : 2*((2*t).sqrt + primeCount n) ≤ z*L := by
    have st := Nat.sqrt_le_sqrt tn
    calc
      _ ≤ 2*((M*2+1)*n.sqrt) := by nlinarith
      _ ≤ 2*((M*2+1)*(4*B*z)) := by gcongr
      _ = z*L := by unfold L B; ring
  have tpos : 4 ≤ t := by unfold t; omega
  have b := binom hn8
  change centralBinom t ≤ (2*t)^((2*t).sqrt + primeCount n) * 4^(2*t/3) at b
  have aux : m * (2*m)^z ≤ 4^(m - 2*m/3) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(2*m/3) by positivity)
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
    exact bertrand_main_inequality (by omega)
  have rem : (m-2*m/3)*L + 2*t/3 ≤ t := by
    have h := Nat.mul_le_mul_right L (show 3*(m-2*m/3) ≤ 2*m by omega)
    nlinarith [show 3*(2*t/3) ≤ 2*t by omega]
  have hbase : 2*t ≤ (2*m)^2 := by nlinarith
  have hp : 1 ≤ m := by omega
  apply (Nat.four_pow_lt_mul_centralBinom t (by omega)).not_ge
  calc
    _ ≤ t * ((2*t)^((2*t).sqrt + primeCount n) * 4^(2*t/3)) := Nat.mul_le_mul_left _ b
    _ = t * (2*t)^((2*t).sqrt + primeCount n) * 4^(2*t/3) := by rw [mul_assoc]
    _ ≤ m^L * ((2*m)^2)^((2*t).sqrt + primeCount n) * 4^(2*t/3) := by
      have ht : t ≤ m^L := (show t ≤ m^2 by omega).trans (pow_right_mono₀ hp hl)
      gcongr
    _ ≤ m^L * (2*m)^(z*L) * 4^(2*t/3) := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_right_mono₀ (by omega) exp))
    _ = (m * (2*m)^z)^L * 4^(2*t/3) := by rw [pow_mul (2*m) z L, ← mul_pow]
    _ ≤ (4^(m-2*m/3))^L * 4^(2*t/3) := by gcongr
    _ ≤ 4^t := by rw [← pow_mul, ← pow_add]; exact pow_right_mono₀ (by decide) rem

lemma mono (c n : ℕ) {i j : ℕ} (h : i ≤ j) :
    extremum c n i ≤ extremum c n j := by
  obtain ⟨a,ha,e⟩ := best c n i
  obtain ⟨sub,pw⟩ := fam.mp ha
  rw [e]
  exact lower (fam.mpr ⟨sub,fun _ hs _ ht ne => (pw hs ht ne).trans h⟩)

end CoprimePacking

open CoprimePacking

theorem OMA.solution : type_of% @OMA.S_mo_221963_c2.main := by
  classical
  constructor
  · exact fun _ _ _ => ⟨loose, packing, dense⟩
  intro M hM
  filter_upwards [growth M, eventually_ge_atTop 8] with n h hn
  refine ⟨h, ?_⟩
  let p := primeCount n
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have gap : 2 * n.sqrt < p := by
    change M*2*n.sqrt < p at h
    nlinarith
  have ex : ∃ i, p < extremum p n i := ⟨p-1,many hn⟩
  let d := Nat.find ex
  have good : p < extremum p n d := Nat.find_spec ex
  have hi : d ≤ p-1 := Nat.find_min' ex (many hn)
  have lo : p ≤ 2*n.sqrt + d := by
    by_contra! bad
    have e := dense (d := d) (show p ≤ primeCount n from le_rfl)
      (by change p + 2*n.sqrt + d < 2*p; omega)
    omega
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pp : 0 ≤ (p : ℝ) := by positivity
  have mp : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have gp : 0 < (p : ℝ) - 2 * n.sqrt := sub_pos.mpr (by exact_mod_cast gap)
  refine ⟨(p : ℝ) / d, ?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left pp dp (le_sub_iff_add_le.mpr
      (by exact_mod_cast (show d + 1 ≤ p by omega)))
  · exact div_le_div_of_nonneg_left pp gp (sub_le_iff_le_add'.mpr (by exact_mod_cast lo))
  · rw [div_le_div_iff₀ dp mp]
    have large : (M : ℝ)*2*n.sqrt < p := by exact_mod_cast h
    have low : (p : ℝ) ≤ 2*n.sqrt + d := by exact_mod_cast lo
    nlinarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) M)]
  intro k hk
  have iffD (j : ℕ) : p < extremum p n j ↔ d ≤ j :=
    ⟨fun hj => Nat.find_min' ex hj, fun hj => good.trans_le (CoprimePacking.mono p n hj)⟩
  change p < extremum p n ⌊(p : ℝ) / k⌋₊ ↔ _
  rw [iffD, Nat.le_floor_iff (div_nonneg pp hk.le), le_div_iff₀ hk, le_div_iff₀ dp, mul_comm]
