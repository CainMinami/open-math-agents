-- Credit: @CainMinami
import OMAReductions.R_oeis_a367082_R2

/-!
# Proof of `oeis-a367082.R2.H2`

Every composite integer other than a power of two (in fact, every positive integer that is not a
power of two) appears in OEIS A367082.

Mathematical attribution:
- Prime entry and prime ordering invariants follow `@rautej1` (`reductions/oeis-a367082.R2.lean`,
  PR #239996) and `@sunidhiashtekar` (desk note #1647567).
- The unbounded-phase-gap and odd-prime-driver forcing argument adapts `@ksepehr`'s proof of
  `nonpowers` in `reductions/oeis-a367082.R3.lean` (PR #291235).
-/

namespace OeisA367082R2H2Proof

open OMA.S_oeis_a367082
open OMA.R_oeis_a367082_R2

/-! ### Section 1: Basic properties of `q`, `next`, `terms`, and `a` -/

private def symDiff (x y : ℕ) : Set ℕ :=
  {r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y)}

private theorem symDiff_finite {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : (symDiff x y).Finite := by
  apply (Set.finite_Iic (max x y)).subset
  rintro r ⟨_, hr⟩
  by_cases hrx : r ∣ x
  · exact (Nat.le_of_dvd hx hrx).trans (le_max_left _ _)
  · have hry : r ∣ y := by
      by_contra hny
      exact hrx (hr.mpr hny)
    exact (Nat.le_of_dvd hy hry).trans (le_max_right _ _)

private theorem q_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : (q x y).Prime := by
  classical
  unfold q
  split_ifs with h
  · exact ((show (symDiff x y).Nonempty from h).csSup_mem (symDiff_finite hx hy)).1
  · refine (Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y}) ?_).1
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max x y + 1)
    exact ⟨p, hprime,
      fun hdx => by have := Nat.le_of_dvd hx hdx; omega,
      fun hdy => by have := Nat.le_of_dvd hy hdy; omega⟩

private theorem q_comm (x y : ℕ) : q x y = q y x := by
  classical
  have hiff (p : ℕ) : (p ∣ x ↔ ¬ p ∣ y) ↔ (p ∣ y ↔ ¬ p ∣ x) := by tauto
  rw [q, q]
  split_ifs with h1 h2 h3
  · congr 1
    ext p
    simp only [Set.mem_ofPred, hiff]
  · obtain ⟨p, hp, hpxy⟩ := h1
    exact (h2 ⟨p, hp, (hiff p).mp hpxy⟩).elim
  · obtain ⟨p, hp, hpyx⟩ := h3
    exact (h1 ⟨p, hp, (hiff p).mpr hpyx⟩).elim
  · congr 1
    ext p
    simp only [Set.mem_ofPred]
    tauto

private theorem q_le_of_not_dvd {x y p : ℕ} (hp : p.Prime)
    (hbd : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p)
    (hnx : ¬ p ∣ x) (hny : ¬ p ∣ y) : q x y ≤ p := by
  classical
  unfold q
  split_ifs with h
  · apply csSup_le h
    rintro r ⟨hr, hxor⟩
    exact hbd r hr (by by_cases hry : r ∣ y; exact Or.inr hry; exact Or.inl (hxor.mpr hry))
  · exact Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ x ∧ ¬ r ∣ y}) ⟨hp, hnx, hny⟩

private theorem q_eq_of_dvd_not_dvd {x y p : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hbd : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p)
    (hpx : p ∣ x) (hny : ¬ p ∣ y) : q x y = p := by
  classical
  have hpm : p ∈ symDiff x y := ⟨hp, fun _ => hny, fun _ => hpx⟩
  have hne : (symDiff x y).Nonempty := ⟨p, hpm⟩
  rw [q, if_pos (show ∃ r : ℕ, r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y) from hne)]
  apply le_antisymm _ (le_csSup (symDiff_finite hx hy).bddAbove hpm)
  apply csSup_le hne
  rintro r ⟨hr, hxor⟩
  exact hbd r hr (by by_cases hry : r ∣ y; exact Or.inr hry; exact Or.inl (hxor.mpr hry))

private theorem next_spec {L : List ℕ}
    (hd : 0 < q (L.getLastD 0) (L.dropLast.getLastD 0)) :
    0 < next L ∧ next L ∉ L ∧ q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ next L := by
  classical
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m})
  let v := L.sum + 1
  have hnotin : v * q (L.getLastD 0) (L.dropLast.getLastD 0) ∉ L := by
    intro hmem
    have hle := List.le_sum_of_mem hmem
    have hge : v ≤ v * q (L.getLastD 0) (L.dropLast.getLastD 0) := Nat.le_mul_of_pos_right _ hd
    dsimp [v] at *
    omega
  exact ⟨v * q (L.getLastD 0) (L.dropLast.getLastD 0),
    Nat.mul_pos (by dsimp [v]; omega) hd, hnotin, dvd_mul_left _ _⟩

private theorem next_le {L : List ℕ} {m : ℕ}
    (hpos : 0 < m) (hmem : m ∉ L) (hdvd : q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m) :
    next L ≤ m :=
  Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m})
    ⟨hpos, hmem, hdvd⟩

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n <;> simp_all [terms]

private theorem getLastD_mem {L : List ℕ} (h : L ≠ []) : L.getLastD 0 ∈ L := by
  cases L with
  | nil => contradiction
  | cons a xs => simpa only [List.getLastD_cons] using List.getLastD_mem_cons (a := a) (l := xs)

private theorem terms_ne_nil (n : ℕ) : terms n ≠ [] := by
  intro h
  have := terms_length n
  rw [h] at this
  simp at this

private theorem terms_dropLast_ne_nil (n : ℕ) : (terms n).dropLast ≠ [] := by
  intro h
  have hh := congrArg List.length h
  simp [terms_length] at hh

private theorem terms_pos_nodup (n : ℕ) : (∀ x ∈ terms n, 0 < x) ∧ (terms n).Nodup := by
  induction n with
  | zero =>
    refine ⟨by intro x hx; simp [terms] at hx; omega, by simp [terms]⟩
  | succ n ih =>
    have hx : 0 < (terms n).getLastD 0 := ih.1 _ (getLastD_mem (terms_ne_nil n))
    have hy : 0 < (terms n).dropLast.getLastD 0 :=
      ih.1 _ (List.dropLast_subset _ (getLastD_mem (terms_dropLast_ne_nil n)))
    have hspec := next_spec (L := terms n) (q_prime hx hy).pos
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [terms, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact ih.1 z hz
      · exact hspec.1
    · rw [terms, List.nodup_append]
      exact ⟨ih.2, List.nodup_singleton _, fun z hz w hw => by
        simp only [List.mem_singleton] at hw
        subst hw
        exact fun h => hspec.2.1 (h ▸ hz)⟩

private theorem terms_prefix {i j : ℕ} (h : i ≤ j) : terms i <+: terms j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (List.prefix_append _ _)

private theorem a_eq_getElem {n i : ℕ} (_hi : 1 ≤ i) (hle : i ≤ n + 2) :
    a i = (terms n)[i - 1]'(by rw [terms_length]; omega) := by
  have bi : i - 1 < (terms i).length := by rw [terms_length]; omega
  rw [a, List.getD_eq_getElem (terms i) 0 bi]
  by_cases hin : i ≤ n
  · exact (terms_prefix hin).getElem bi
  · exact ((terms_prefix (by omega : n ≤ i)).getElem
      (by rw [terms_length]; omega : i - 1 < (terms n).length)).symm

private theorem mem_terms_iff {n x : ℕ} :
    x ∈ terms n ↔ ∃ i, 1 ≤ i ∧ i ≤ n + 2 ∧ a i = x := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    have bj := hj
    rw [terms_length] at bj
    exact ⟨j + 1, by omega, by omega, by
      simpa using a_eq_getElem (n := n) (i := j + 1) (by omega) (by omega)⟩
  · rintro ⟨i, hi, hle, rfl⟩
    rw [a_eq_getElem hi hle]
    exact List.getElem_mem _

private theorem a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [a_eq_getElem (n := k + 1) (by omega) (by omega)]
  simp only [terms]
  rw [List.getElem_append_right (by rw [terms_length]; omega)]
  simp [terms_length]

private theorem terms_last_two (k : ℕ) :
    (terms k).getLastD 0 = a (k + 2) ∧ (terms k).dropLast.getLastD 0 = a (k + 1) := by
  induction k with
  | zero =>
    constructor
    · rw [a_eq_getElem (n := 0) (by omega) (by omega)]; rfl
    · rw [a_eq_getElem (n := 0) (by omega) (by omega)]; rfl
  | succ k ih =>
    change (terms (k + 1)).getLastD 0 = a (k + 3) ∧
      (terms (k + 1)).dropLast.getLastD 0 = a (k + 2)
    rw [a_add_three, terms, List.dropLast_concat, ih.1]
    cases terms k <;> simp [List.getLastD]

private theorem a_pos {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rw [a_eq_getElem (n := i) hi (by omega)]
  exact (terms_pos_nodup i).1 _ (List.getElem_mem _)

private theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  let n := i + j
  rw [a_eq_getElem (n := n) hi (by dsimp [n]; omega),
      a_eq_getElem (n := n) hj (by dsimp [n]; omega)] at h
  have hh := (terms_pos_nodup n).2.getElem_inj_iff.mp h
  omega

private theorem a_step {i : ℕ} (hi : 3 ≤ i) :
    let p := q (a (i - 1)) (a (i - 2))
    p.Prime ∧ p ∣ a i ∧ ∀ m : ℕ, 0 < m → p ∣ m → m < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  let p := q (a (k + 2)) (a (k + 1))
  have hp : p.Prime := q_prime (a_pos (by omega)) (a_pos (by omega))
  have hd : q ((terms k).getLastD 0) ((terms k).dropLast.getLastD 0) = p := by
    rw [(terms_last_two k).1, (terms_last_two k).2]
  have hspec := next_spec (L := terms k) (hd.symm ▸ hp.pos)
  rw [hd] at hspec
  refine ⟨hp, by rw [a_add_three]; exact hspec.2.2, fun m hm hpm hlt => ?_⟩
  by_cases hmem : m ∈ terms k
  · obtain ⟨j, hj, hj', hja⟩ := mem_terms_iff.mp hmem
    exact ⟨j, hj, by omega, hja⟩
  · rw [a_add_three] at hlt
    exact (hlt.not_ge (next_le (L := terms k) hm hmem (by rw [hd]; exact hpm))).elim

private theorem a_le_of_fresh {i m : ℕ} (hi : 3 ≤ i) (hm : 0 < m)
    (hd : q (a (i - 1)) (a (i - 2)) ∣ m)
    (hf : ∀ j, 1 ≤ j → j < i → a j ≠ m) : a i ≤ m := by
  by_contra! h
  obtain ⟨j, hj, hji, hja⟩ := (a_step hi).2.2 m hm hd h
  exact hf j hj hji hja

private theorem driver_of_prime {i t : ℕ} (hi : 3 ≤ i) (ht : t.Prime) (ha : a i = t) :
    q (a (i - 1)) (a (i - 2)) = t :=
  (Nat.prime_dvd_prime_iff_eq (a_step hi).1 ht).mp (ha ▸ (a_step hi).2.1)

/-! ### Section 2: Prefix bounds before a prime appears and prime ordering -/

private theorem missing_bound (p : ℕ) (hp : p.Prime) (n : ℕ) (hnot : p ∉ terms n) :
    (∀ x ∈ terms n, x ≤ p ^ 2 ∧ ∀ r : ℕ, r.Prime → r ∣ x → r ≤ p) ∧
    (∀ x ∈ (terms n).dropLast, ¬ p ∣ x) := by
  induction n with
  | zero =>
    have hp2 := hp.two_le
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by nlinarith, fun r hr h1 => absurd (Nat.le_of_dvd (by omega) h1) (by have := hr.two_le; omega)⟩
      · exact ⟨by nlinarith, fun r hr h2 => (Nat.le_of_dvd (by omega) h2).trans hp2⟩
    · simp [terms] at hx
      subst hx
      exact hp.not_dvd_one
  | succ n ih =>
    have hnotn : p ∉ terms n := fun hm => hnot (by simp [terms, hm])
    have hnenext : next (terms n) ≠ p := fun h => hnot (by simp [terms, h])
    obtain ⟨hold, hdrop⟩ := ih hnotn
    let L := terms n
    let x := L.getLastD 0
    let y := L.dropLast.getLastD 0
    have hxmem : x ∈ L := getLastD_mem (terms_ne_nil n)
    have hymem : y ∈ L.dropLast := getLastD_mem (terms_dropLast_ne_nil n)
    have hxpos : 0 < x := (terms_pos_nodup n).1 x hxmem
    have hypos : 0 < y := (terms_pos_nodup n).1 y (List.dropLast_subset _ hymem)
    have hny : ¬ p ∣ y := hdrop y hymem
    have hbdxy : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p := fun r hr h =>
      h.elim ((hold x hxmem).2 r hr) ((hold y (List.dropLast_subset _ hymem)).2 r hr)
    have hnx : ¬ p ∣ x := by
      intro hpx
      have hq : q x y = p := q_eq_of_dvd_not_dvd hp hxpos hypos hbdxy hpx hny
      have hspec := next_spec (L := L) (hq.symm ▸ hp.pos)
      have hle : next L ≤ p := next_le (L := L) hp.pos hnotn (hq.symm ▸ dvd_refl p)
      have hge : p ≤ next L := Nat.le_of_dvd hspec.1 (hq ▸ hspec.2.2)
      exact hnenext (le_antisymm hle hge)
    have hnodvd : ∀ z ∈ L, ¬ p ∣ z := by
      intro z hz
      by_cases hzx : z = x
      · exact hzx ▸ hnx
      · exact hdrop z (List.mem_dropLast_of_mem_of_ne_getLastD hz hzx)
    have hqle : q x y ≤ p := q_le_of_not_dvd hp hbdxy hnx hny
    have hqprime : (q x y).Prime := q_prime hxpos hypos
    have hspec := next_spec (L := L) hqprime.pos
    have hpd_notin : p * q x y ∉ L := fun hm => hnodvd _ hm (dvd_mul_right p _)
    have hnext_le : next L ≤ p * q x y :=
      next_le (L := L) (Nat.mul_pos hp.pos hqprime.pos) hpd_notin (dvd_mul_left _ _)
    have hnew : next L ≤ p ^ 2 ∧ ∀ r : ℕ, r.Prime → r ∣ next L → r ≤ p := by
      refine ⟨hnext_le.trans (by rw [sq]; exact Nat.mul_le_mul_left p hqle), fun r hr hrd => ?_⟩
      obtain ⟨k, hk⟩ := hspec.2.2
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hk
        exact hspec.1.ne' hk
      have hkp : k ≤ p := by
        have : q x y * k ≤ q x y * p := by rw [← hk, mul_comm]; exact hnext_le
        exact Nat.le_of_mul_le_mul_left this hqprime.pos
      rw [hk] at hrd
      rcases hr.dvd_mul.mp hrd with h1 | h2
      · exact (Nat.le_of_dvd hqprime.pos h1).trans hqle
      · exact (Nat.le_of_dvd hkpos h2).trans hkp
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [terms, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hold z hz
      · exact hnew
    · simpa [terms, L] using hnodvd

private theorem before_prime {P s : ℕ} (hP : P.Prime) (hs : 3 ≤ s) (ha : a s = P) :
    (∀ i, 1 ≤ i → i < s → a i ≤ P ^ 2 ∧ ∀ r : ℕ, r.Prime → r ∣ a i → r ≤ P) ∧
    (∀ i, 1 ≤ i → i + 1 < s → ¬ P ∣ a i) := by
  let n := s - 3
  have hnot : P ∉ terms n := by
    intro hm
    obtain ⟨i, hi, hle, hia⟩ := mem_terms_iff.mp hm
    have := a_inj hi (by omega : 1 ≤ s) (hia.trans ha.symm)
    dsimp [n] at hle
    omega
  obtain ⟨h1, h2⟩ := missing_bound P hP n hnot
  have hmem (i : ℕ) (hi : 1 ≤ i) (his : i < s) : a i ∈ terms n :=
    mem_terms_iff.mpr ⟨i, hi, by dsimp [n]; omega, rfl⟩
  refine ⟨fun i hi his => h1 _ (hmem i hi his), fun i hi his => ?_⟩
  apply h2
  apply List.mem_dropLast_of_mem_of_ne_getLastD (hmem i hi (by omega))
  rw [(terms_last_two n).1]
  intro heq
  have := a_inj hi (by omega : 1 ≤ n + 2) heq
  dsimp [n] at this
  omega

private theorem prime_order {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hp : (a i).Prime) (hq : (a j).Prime) (hlt : a i < a j) : i < j := by
  by_contra! hji
  have hj2 : 2 ≤ j := by
    by_contra! hj1
    have eq1 : j = 1 := by omega
    rw [eq1] at hq
    norm_num [a, terms] at hq
  let n := j - 2
  have hqmem : a j ∈ terms n := mem_terms_iff.mpr ⟨j, hj, by dsimp [n]; omega, rfl⟩
  by_cases hmem : a i ∈ terms n
  · obtain ⟨v, hv, hvn, hveq⟩ := mem_terms_iff.mp hmem
    have := a_inj hv hi hveq
    dsimp [n] at hvn
    have : i = j := by omega
    simp [this] at hlt
  · have hb := ((missing_bound (a i) hp n hmem).1 _ hqmem).2 _ hq (dvd_refl _)
    omega

private theorem pos_ge_four {p s : ℕ} (h5 : 5 ≤ p) (hs : 1 ≤ s) (ha : a s = p) (hp : p.Prime) :
    4 ≤ s := by
  obtain ⟨i, hi, _, ha3⟩ := prime_by_square Nat.prime_three
  have hsi := prime_order hi hs (ha3.symm ▸ Nat.prime_three) (ha.symm ▸ hp) (by omega)
  have ha2 : a 2 = 2 := by rw [a_eq_getElem (n := 0) (by omega) (by omega)]; rfl
  have h2i := prime_order (i := 2) (by decide) hi
    (ha2.symm ▸ Nat.prime_two) (ha3.symm ▸ Nat.prime_three) (by omega)
  omega

/-! ### Section 3: Entry of large primes and unbounded phase gaps -/

private theorem exists_prime_lt_not_dvd {P z : ℕ} (hP : 1024 ≤ P) (hz : 0 < z) (hzP : z ≤ P ^ 2) :
    ∃ r : ℕ, r.Prime ∧ r < P ∧ ¬ r ∣ z := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P / 10) (by omega)
  obtain ⟨s, hs, h3, h4⟩ := Nat.exists_prime_lt_and_le_two_mul r hr.ne_zero
  obtain ⟨t, ht, h5, h6⟩ := Nat.exists_prime_lt_and_le_two_mul s hs.ne_zero
  by_contra! h
  have hrs := (Nat.coprime_primes hr hs).mpr h3.ne
  have hst := (Nat.coprime_primes hs ht).mpr h5.ne
  have hrt := (Nat.coprime_primes hr ht).mpr (h3.trans h5).ne
  have hd : r * s * t ∣ z :=
    (Nat.coprime_mul_iff_left.mpr ⟨hrt, hst⟩).mul_dvd_of_dvd_of_dvd
      (hrs.mul_dvd_of_dvd_of_dvd (h r hr (by omega)) (h s hs (by omega)))
      (h t ht (by omega))
  have hu : P ^ 3 ≤ 1000 * P ^ 2 := by
    calc
      P ^ 3 = P * P * P := by ring
      _ ≤ (10 * r) * (10 * s) * (10 * t) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = 1000 * (r * s * t) := by ring
      _ ≤ 1000 * P ^ 2 := Nat.mul_le_mul_left _ ((Nat.le_of_dvd hz hd).trans hzP)
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ'] at hu
  exact (Nat.not_le_of_lt (by omega : 1000 < P))
    (Nat.le_of_mul_le_mul_right hu (pow_pos (by omega : 0 < P) 2))

private theorem q_lt_of_absent {x y P : ℕ} (hx : 0 < x) (hy : 0 < y) (hP : 1024 ≤ P)
    (hxP : x ≤ P ^ 2) (hnx : ¬ P ∣ x) (hny : ¬ P ∣ y)
    (hbx : ∀ r : ℕ, r.Prime → r ∣ x → r ≤ P)
    (hby : ∀ r : ℕ, r.Prime → r ∣ y → r ≤ P) : q x y < P := by
  classical
  unfold q
  split_ifs with h
  · obtain ⟨hr, hxor⟩ := (show (symDiff x y).Nonempty from h).csSup_mem (symDiff_finite hx hy)
    by_cases hy' : sSup (symDiff x y) ∣ y
    · exact lt_of_le_of_ne (hby _ hr hy') (fun he => hny (he ▸ hy'))
    · have hx' := hxor.mpr hy'
      exact lt_of_le_of_ne (hbx _ hr hx') (fun he => hnx (he ▸ hx'))
  · obtain ⟨r, hr, hrP, hnrx⟩ := exists_prime_lt_not_dvd hP hx hxP
    have hnry : ¬ r ∣ y := fun hry => h ⟨r, hr, iff_of_false hnrx (not_not.mpr hry)⟩
    exact (Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ x ∧ ¬ r ∣ y}) ⟨hr, hnrx, hnry⟩).trans_lt hrP

private theorem prime_entry {P s : ℕ} (hP : P.Prime) (hP1024 : 1024 ≤ P)
    (hs : 1 ≤ s) (ha : a s = P) :
    ∃ d : ℕ, d.Prime ∧ d < P ∧ a (s - 1) = P * d ∧ P ≤ s := by
  have hs4 := pos_ge_four (by omega) hs ha hP
  obtain ⟨h1, h2⟩ := before_prime hP (by omega) ha
  have hx := h1 (s - 1) (by omega) (by omega)
  have hy := h1 (s - 2) (by omega) (by omega)
  have hz := h1 (s - 3) (by omega) (by omega)
  have hPdvd : P ∣ a (s - 1) := by
    by_contra hnot
    have hlt := q_lt_of_absent (a_pos (by omega)) (a_pos (by omega)) hP1024 hx.1
      hnot (h2 (s - 2) (by omega) (by omega)) hx.2 hy.2
    exact hlt.ne (driver_of_prime (by omega) hP ha)
  let d := q (a (s - 2)) (a (s - 3))
  have hstep := a_step (i := s - 1) (by omega)
  rw [show s - 1 - 1 = s - 2 by omega, show s - 1 - 2 = s - 3 by omega] at hstep
  have hdp : d.Prime := hstep.1
  have hdP : d < P := q_lt_of_absent (a_pos (by omega)) (a_pos (by omega)) hP1024 hy.1
    (h2 (s - 2) (by omega) (by omega)) (h2 (s - 3) (by omega) (by omega)) hy.2 hz.2
  have hprod : P * d ∣ a (s - 1) :=
    ((Nat.coprime_primes hP hdp).mpr hdP.ne').mul_dvd_of_dvd_of_dvd hPdvd hstep.2.1
  have heq : a (s - 1) = P * d := by
    refine le_antisymm (a_le_of_fresh (by omega) (Nat.mul_pos hP.pos hdp.pos) ?_ ?_)
      (Nat.le_of_dvd (a_pos (by omega)) hprod)
    · rw [show s - 1 - 1 = s - 2 by omega, show s - 1 - 2 = s - 3 by omega]
      exact dvd_mul_left _ _
    · intro j hj hjs hja
      exact h2 j hj (by omega) (hja.symm ▸ dvd_mul_right _ _)
  refine ⟨d, hdp, hdP, heq, ?_⟩
  have hsub : (Finset.Icc 1 P).image (· * d) ⊆ (terms (s - 3)).toFinset := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hk1, hkP⟩ := Finset.mem_Icc.mp hk
    rw [List.mem_toFinset, mem_terms_iff]
    rcases hkP.eq_or_lt with rfl | hlt
    · exact ⟨s - 1, by omega, by omega, heq⟩
    · obtain ⟨j, hj, hjs, hja⟩ := hstep.2.2 (k * d) (Nat.mul_pos hk1 hdp.pos) (dvd_mul_left _ _)
        (by rw [heq]; exact Nat.mul_lt_mul_of_pos_right hlt hdp.pos)
      exact ⟨j, hj, by omega, hja⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hdp.pos h),
    Nat.card_Icc, Nat.add_sub_cancel, List.toFinset_card_of_nodup (terms_pos_nodup _).2,
    terms_length] at hcard
  omega

open Filter Real in
private theorem prime_nth_superlinear (C : ℕ) : ∃ n : ℕ, C * (n + 1) < Nat.nth Nat.Prime n := by
  have ht : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))
        tendsto_id)
  have hpi := ht.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have hlog : ∀ᶠ n : ℕ in atTop, (C : ℝ) * (log 4 + 1) < log (Nat.nth Nat.Prime n) :=
    (tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop _)
  obtain ⟨n, hb, hh⟩ := (hpi.and hlog).exists
  rw [Nat.floor_natCast, Nat.primeCounting, Nat.primeCounting',
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime] at hb
  have hp : (1 : ℝ) < Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).one_lt
  have h := (le_div_iff₀ (log_pos hp)).mp hb
  have hs : (C : ℝ) * ((n + 1 : ℕ) : ℝ) < Nat.nth Nat.Prime n := by
    apply lt_of_mul_lt_mul_right _ (log_pos hp).le
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) C),
      mul_lt_mul_of_pos_right hh (zero_lt_one.trans hp)]
  exact ⟨n, by exact_mod_cast hs⟩

private theorem next_prime_bounds (n : ℕ) :
    let P := Nat.nth Nat.Prime n
    let Q := Nat.nth Nat.Prime (n + 1)
    P < Q ∧ Q < 2 * P ∧ ∀ z : ℕ, z.Prime → z < Q → z ≤ P := by
  intro P Q
  have hP : P.Prime := Nat.prime_nth_prime n
  have hQ : Q.Prime := Nat.prime_nth_prime (n + 1)
  have hPQ : P < Q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
  have hgap : ∀ z : ℕ, z.Prime → z < Q → z ≤ P := fun _ hz h => Nat.le_nth_of_lt_nth_succ h hz
  obtain ⟨z, hz, hPz, hz2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hQz : Q ≤ z := le_of_not_gt fun h => hPz.not_ge (hgap z hz h)
  refine ⟨hPQ, lt_of_le_of_ne (hQz.trans hz2) ?_, hgap⟩
  intro he
  have h2Q : 2 ∣ Q := he.symm ▸ dvd_mul_right _ _
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hQ).mp h2Q
  have := hP.two_le
  omega

private theorem exists_prime_positions :
    ∃ I : ℕ → ℕ, (∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) ∧
      StrictMono I ∧ ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n := by
  choose I h1 _ h3 using fun n => prime_by_square (Nat.prime_nth_prime n)
  refine ⟨I, fun n => ⟨h1 n, h3 n⟩, ?_, ?_⟩
  · intro n m hnm
    exact prime_order (h1 n) (h1 m) (h3 n ▸ Nat.prime_nth_prime n)
      (h3 m ▸ Nat.prime_nth_prime m)
      (by rw [h3 n, h3 m]; exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hnm)
  · intro n hn
    obtain ⟨_, _, _, _, hle⟩ := prime_entry (Nat.prime_nth_prime n)
      (by have := Nat.add_two_le_nth_prime n; omega) (h1 n) (h3 n)
    exact hle

private theorem exists_large_gap {I : ℕ → ℕ}
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n) (B L : ℕ) :
    ∃ n, B ≤ n ∧ I n + L < I (n + 1) := by
  by_contra! h
  let M := B + 1024
  let C := I M + Nat.nth Nat.Prime M + L
  have hbig (n : ℕ) (hn : M ≤ n) : I n ≤ C * (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact (show I M ≤ C by dsimp [C]; omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    | succ n hn ih =>
      have hBn : B ≤ n := by dsimp [M] at hn; omega
      exact (h n hBn).trans (by rw [Nat.mul_succ C (n + 1)]; dsimp [C] at *; omega)
  obtain ⟨n, hn⟩ := prime_nth_superlinear C
  apply hn.not_ge
  rcases le_total n M with hnm | hmn
  · exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hnm).trans
      ((show Nat.nth Nat.Prime M ≤ C by dsimp [C]; omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · exact (hl n (by dsimp [M] at hmn; omega)).trans (hbig n hmn)

/-! ### Section 4: Phase dynamics between consecutive primes `P` and `Q` -/

private theorem q_P_mul_d {P d : ℕ} (hP : P.Prime) (hd : d.Prime) (hdP : d < P) :
    q P (P * d) = d := by
  classical
  have hnd : ¬ d ∣ P := fun h => hdP.ne ((Nat.prime_dvd_prime_iff_eq hd hP).mp h)
  have hdm : d ∈ symDiff P (P * d) := ⟨hd, iff_of_false hnd (not_not.mpr (dvd_mul_left d P))⟩
  rw [q, if_pos (show ∃ r : ℕ, r.Prime ∧ (r ∣ P ↔ ¬ r ∣ P * d) from ⟨d, hdm⟩)]
  refine le_antisymm (csSup_le ⟨d, hdm⟩ ?_)
    (le_csSup (symDiff_finite hP.pos (Nat.mul_pos hP.pos hd.pos)).bddAbove hdm)
  rintro r ⟨hr, hxor⟩
  have hnrP : ¬ r ∣ P := fun h => hxor.mp h (dvd_mul_of_dvd_left h d)
  have hrPd : r ∣ P * d := Classical.byContradiction fun h => hnrP (hxor.mpr h)
  exact Nat.le_of_dvd hd.pos ((hr.dvd_mul.mp hrPd).resolve_left hnrP)

private theorem pair_driver_props {P d j u v : ℕ} (hP : P.Prime) (h5 : 5 ≤ P)
    (hd : d.Prime)
    (hu : u = if 2 * j + 2 < d then 2 * j + 2 else 2 * j + 3)
    (hv : v = if 2 * j + 3 < d then 2 * j + 3 else 2 * j + 4)
    (hbd : ∀ t : ℕ, t.Prime → (t ∣ u ∨ t ∣ v) → t ≤ P) :
    let r := q (P * v) (P * u)
    r.Prime ∧ r < P ∧ r ≤ v ∧
    ∀ t : ℕ, t.Prime → 2 < t → t < P → (u = t ∨ v = t) → r = t := by
  classical
  intro r
  have hgeom : 2 ≤ u ∧ u < v ∧ v ≤ u + 2 ∧ (2 ∣ u ∨ 2 ∣ v) ∧ (¬ 2 ∣ u → v = u + 1) := by
    have := hd.two_le
    split_ifs at hu hv <;> omega
  obtain ⟨hu2, huv, hgap, heven, hstep⟩ := hgeom
  have hx : 0 < P * v := Nat.mul_pos hP.pos (by omega)
  have hy : 0 < P * u := Nat.mul_pos hP.pos (by omega)
  have hr : r.Prime := q_prime hx hy
  have drop {t : ℕ} (ht : t.Prime) (hne : t ≠ P) (k : ℕ) : t ∣ P * k ↔ t ∣ k := by
    rw [ht.dvd_mul, Nat.prime_dvd_prime_iff_eq ht hP, or_iff_right hne]
  have excl {t : ℕ} (ht : t.Prime) (ht2 : 2 < t) (hne : t ≠ P) (hdv : t ∣ u ∨ t ∣ v) :
      t ∣ P * v ↔ ¬ t ∣ P * u := by
    rw [drop ht hne, drop ht hne]
    refine ⟨fun htv htu => ?_, fun hnu => hdv.resolve_left hnu⟩
    have := Nat.le_of_dvd (show 0 < v - u by omega) (Nat.dvd_sub htv htu)
    omega
  have hcase : (r ≠ P ∧ (r ∣ v ↔ ¬ r ∣ u)) ∨ (r = 3 ∧ 2 ∣ u) := by
    unfold r
    rw [q]
    split_ifs with h
    · left
      obtain ⟨ht, hxor⟩ := (show (symDiff (P * v) (P * u)).Nonempty from h).csSup_mem
        (symDiff_finite hx hy)
      have hn : sSup (symDiff (P * v) (P * u)) ≠ P := by
        intro eq
        rw [eq] at hxor
        exact hxor.mp (dvd_mul_right P v) (dvd_mul_right P u)
      rw [drop ht hn, drop ht hn] at hxor
      exact ⟨hn, hxor⟩
    · right
      have h3 : ¬ 3 ∣ u ∧ ¬ 3 ∣ v := by
        rw [← not_or]
        exact fun hd3 => h ⟨3, Nat.prime_three, excl Nat.prime_three (by decide) (by omega) hd3⟩
      have h2u : 2 ∣ u := by
        by_contra hnu
        apply h
        refine ⟨2, Nat.prime_two, ?_⟩
        rw [drop Nat.prime_two (by omega), drop Nat.prime_two (by omega)]
        exact iff_of_true (heven.resolve_left hnu) hnu
      let S := {t : ℕ | t.Prime ∧ ¬ t ∣ P * v ∧ ¬ t ∣ P * u}
      have h3m : 3 ∈ S := ⟨Nat.prime_three,
        fun hd3 => h3.2 ((drop Nat.prime_three (by omega) _).mp hd3),
        fun hd3 => h3.1 ((drop Nat.prime_three (by omega) _).mp hd3)⟩
      have hsm : sInf S ∈ S := Nat.sInf_mem ⟨3, h3m⟩
      have hmin : sInf S ≤ 3 := Nat.sInf_le h3m
      have hlo := hsm.1.two_le
      have hn2 : sInf S ≠ 2 := fun e => hsm.2.2 (e.symm ▸ dvd_mul_of_dvd_right h2u P)
      exact ⟨show sInf S = 3 by omega, h2u⟩
  have hrv : r < P ∧ r ≤ v := by
    rcases hcase with ⟨hn, hxor⟩ | ⟨h3, _⟩
    · have hdv : r ∣ u ∨ r ∣ v := or_iff_not_imp_left.mpr hxor.mpr
      refine ⟨lt_of_le_of_ne (hbd r hr hdv) hn, ?_⟩
      rcases hdv with hru | hrv'
      · exact (Nat.le_of_dvd (by omega : 0 < u) hru).trans huv.le
      · exact Nat.le_of_dvd (by omega) hrv'
    · omega
  refine ⟨hr, hrv.1, hrv.2, fun t ht ht2 htP htuv => ?_⟩
  have hdv : t ∣ u ∨ t ∣ v := htuv.elim (fun e => Or.inl (e ▸ dvd_refl t))
    (fun e => Or.inr (e ▸ dvd_refl t))
  have hte : t ∣ P * v ↔ ¬ t ∣ P * u := excl ht ht2 htP.ne hdv
  have htr : t ≤ r := by
    unfold r
    rw [q, if_pos ⟨t, ht, hte⟩]
    exact le_csSup (symDiff_finite hx hy).bddAbove ⟨ht, hte⟩
  have htodd := ht.eq_two_or_odd
  have hrodd := hr.eq_two_or_odd
  rcases htuv with rfl | rfl
  · have hv1 : v = u + 1 := hstep (by omega)
    omega
  · omega

private theorem prime_factor_le_before_next {P Q t i z : ℕ} (hQ : Q.Prime) (ht : 3 ≤ t)
    (haQ : a t = Q) (hgap : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hi : 1 ≤ i) (hit : i + 1 < t) (hz : z.Prime) (hzd : z ∣ a i) : z ≤ P := by
  have hu := ((before_prime hQ ht haQ).1 i hi (by omega)).2 z hz hzd
  exact hgap z hz (lt_of_le_of_ne hu fun he => (before_prime hQ ht haQ).2 i hi hit (he ▸ hzd))

private theorem low_avoids_P {P Q t n r : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQ2P : Q < 2 * P) (ht : 3 ≤ t) (haQ : a t = Q) (hn : 3 ≤ n) (hnt : n < t)
    (hqr : q (a (n - 1)) (a (n - 2)) = r) (hrP : r < P)
    (hold : ∃ l, 1 ≤ l ∧ l < n ∧ a l = P * r) : ¬ P ∣ a n := by
  intro hPan
  have hst := a_step hn
  rw [hqr] at hst
  obtain ⟨hr, hran, _⟩ := hst
  have hle : a n ≤ Q * r := by
    refine a_le_of_fresh hn (Nat.mul_pos hQ.pos hr.pos) (by rw [hqr]; exact dvd_mul_left _ _) ?_
    intro j hj hjn hja
    exact (before_prime hQ ht haQ).2 j hj (by omega) (hja.symm ▸ dvd_mul_right _ _)
  have hmul : P * r ∣ a n :=
    ((Nat.coprime_primes hP hr).mpr hrP.ne').mul_dvd_of_dvd_of_dvd hPan hran
  have hlt2 : a n < 2 * (P * r) := by
    rw [← mul_assoc]
    exact hle.trans_lt (Nat.mul_lt_mul_of_pos_right hQ2P hr.pos)
  obtain ⟨j, hj, hjn, hja⟩ := hold
  have heq := Nat.eq_of_dvd_of_lt_two_mul (a_pos (i := n) (by omega)).ne' hmul hlt2
  exact hjn.ne (a_inj hj (by omega : 1 ≤ n) (hja.trans heq.symm))

private theorem fill_one_P {P d n b : ℕ} (hP : P.Prime) (hn : 3 ≤ n)
    (hdrv : q (a (n - 1)) (a (n - 2)) = P) (hb : 1 ≤ b)
    (hpool : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P * i) ↔
      i = d ∨ i < (if b < d then b else b + 1))) :
    let v := if b < d then b else b + 1
    a n = P * v ∧ ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n + 1 ∧ a l = P * i) ↔
      i = d ∨ i < (if b + 1 < d then b + 1 else b + 2)) := by
  intro v
  have hv : v ≠ d ∧ 0 < v := by unfold v; split_ifs <;> omega
  have he : a n = P * v := by
    have hst := a_step hn
    rw [hdrv] at hst
    obtain ⟨i, hni⟩ := hst.2.1
    refine le_antisymm
      (a_le_of_fresh hn (Nat.mul_pos hP.pos hv.2) (by rw [hdrv]; exact dvd_mul_right _ _) ?_) ?_
    · intro j hj hjn hja
      have := (hpool v hv.2).mp ⟨j, hj, hjn, hja⟩
      omega
    · have hi : 0 < i := by
        have hpos := a_pos (show 1 ≤ n by omega)
        exact Nat.pos_of_ne_zero fun e => by simp [hni, e] at hpos
      rw [hni]
      apply Nat.mul_le_mul_left
      by_contra! hlt
      obtain ⟨j, hj, hjn, hja⟩ := (hpool i hi).mpr (.inr hlt)
      exact hjn.ne (a_inj hj (by omega : 1 ≤ n) (hja.trans hni.symm))
  refine ⟨he, fun i hi => ?_⟩
  have hsplit : (∃ l, 1 ≤ l ∧ l < n + 1 ∧ a l = P * i) ↔
      (∃ l, 1 ≤ l ∧ l < n ∧ a l = P * i) ∨ i = v := by
    constructor
    · rintro ⟨l, hl, hln, hle⟩
      by_cases h : l = n
      · subst l
        exact .inr (Nat.eq_of_mul_eq_mul_left hP.pos (hle.symm.trans he))
      · exact .inl ⟨l, hl, by omega, hle⟩
    · rintro (⟨l, hl, hln, hle⟩ | rfl)
      · exact ⟨l, hl, by omega, hle⟩
      · exact ⟨n, by omega, by omega, he⟩
  rw [hsplit, hpool i hi]
  unfold v
  split_ifs <;> omega

private theorem fill_pair_P {P Q t n b d : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQ2P : Q < 2 * P) (hgap : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (ht : 3 ≤ t) (haQ : a t = Q) (hn : 3 ≤ n) (hnt : n + 2 < t)
    (hb : 1 ≤ b) (hprev : P ∣ a (n - 1))
    (hlow : q (a (n - 1)) (a (n - 2)) < P)
    (hold : ∃ l, 1 ≤ l ∧ l < n ∧ a l = P * q (a (n - 1)) (a (n - 2)))
    (hpool : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P * i) ↔
      i = d ∨ i < (if b < d then b else b + 1))) :
    let u := if b < d then b else b + 1
    let v := if b + 1 < d then b + 1 else b + 2
    a (n + 1) = P * u ∧ a (n + 2) = P * v ∧
    ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n + 3 ∧ a l = P * i) ↔
      i = d ∨ i < (if b + 2 < d then b + 2 else b + 3)) := by
  intro u v
  have hnav := low_avoids_P hP hQ hQ2P ht haQ hn (by omega : n < t) rfl hlow hold
  have hbd (i : ℕ) (hi : 1 ≤ i) (hit : i + 1 < t) {z : ℕ} (hz : z.Prime) (hzd : z ∣ a i) :
      z ≤ P := prime_factor_le_before_next hQ ht haQ hgap hi hit hz hzd
  have hq1 : q (a n) (a (n - 1)) = P := by
    rw [q_comm]
    refine q_eq_of_dvd_not_dvd hP (a_pos (by omega)) (a_pos (by omega)) ?_ hprev hnav
    intro r hr hdv
    exact hdv.elim (hbd (n - 1) (by omega) (by omega) hr) (hbd n (by omega) (by omega) hr)
  have hq1' : q (a (n + 1 - 1)) (a (n + 1 - 2)) = P := by
    rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega]
    exact hq1
  have hpool1 : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n + 1 ∧ a l = P * i) ↔
      i = d ∨ i < (if b < d then b else b + 1)) := by
    intro i hi
    rw [← hpool i hi]
    constructor
    · rintro ⟨l, hl, hln, hle⟩
      have hne : l ≠ n := fun h => hnav (h ▸ ⟨i, hle⟩)
      exact ⟨l, hl, by omega, hle⟩
    · rintro ⟨l, hl, hln, hle⟩
      exact ⟨l, hl, by omega, hle⟩
  obtain ⟨ha1, hpool2⟩ := fill_one_P hP (by omega : 3 ≤ n + 1) hq1' hb hpool1
  have hq2 : q (a (n + 1)) (a n) = P := by
    refine q_eq_of_dvd_not_dvd hP (a_pos (by omega)) (a_pos (by omega)) ?_ ⟨u, ha1⟩ hnav
    intro r hr hdv
    exact hdv.elim (hbd (n + 1) (by omega) (by omega) hr) (hbd n (by omega) (by omega) hr)
  have hq2' : q (a (n + 2 - 1)) (a (n + 2 - 2)) = P := by
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    exact hq2
  obtain ⟨ha2, hpool3⟩ := fill_one_P hP (by omega : 3 ≤ n + 2) hq2' (by omega : 1 ≤ b + 1) hpool2
  exact ⟨ha1, ha2, by simpa only [show n + 2 + 1 = n + 3 by omega,
    show b + 1 + 1 = b + 2 by omega, show b + 1 + 2 = b + 3 by omega] using hpool3⟩

private theorem phase_invariant {P Q s t d : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hP5 : 5 ≤ P)
    (hQ2P : Q < 2 * P) (hgap : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (haP : a s = P) (ht : 3 ≤ t) (haQ : a t = Q)
    (hd : d.Prime) (hdP : d < P) (ha0 : a (s - 1) = P * d)
    (j : ℕ) (hj : s + 3 * j + 1 < t) :
    let n := s + 3 * j + 1
    let r := q (a (n - 1)) (a (n - 2))
    P ∣ a (n - 1) ∧ r < P ∧ (∃ l, 1 ≤ l ∧ l < n ∧ a l = P * r) ∧
    ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P * i) ↔
      i = d ∨ i < (if 2 * j + 2 < d then 2 * j + 2 else 2 * j + 3)) := by
  induction j with
  | zero =>
    have hbef := (before_prime hP (by omega) haP).2
    have hq0 : q (a (s + 3 * 0 + 1 - 1)) (a (s + 3 * 0 + 1 - 2)) = d := by
      rw [show s + 3 * 0 + 1 - 1 = s by omega, show s + 3 * 0 + 1 - 2 = s - 1 by omega,
        haP, ha0, q_P_mul_d hP hd hdP]
    dsimp only
    rw [hq0, show s + 3 * 0 + 1 - 1 = s by omega, haP]
    refine ⟨dvd_refl P, hdP, ⟨s - 1, by omega, by omega, ha0⟩, fun i hi => ?_⟩
    have hd2 := hd.two_le
    constructor
    · rintro ⟨l, hl, hls, hle⟩
      have hcases : l = s - 1 ∨ l = s := by
        have hnl : ¬ l + 1 < s := fun h => hbef l hl h ⟨i, hle⟩
        omega
      rcases hcases with rfl | rfl
      · rw [ha0] at hle
        exact .inl (Nat.eq_of_mul_eq_mul_left hP.pos hle.symm)
      · rw [haP] at hle
        have hi1 := Nat.eq_of_mul_eq_mul_left hP.pos (hle.symm.trans (mul_one P).symm)
        right
        split_ifs <;> omega
    · rintro (rfl | hi')
      · exact ⟨s - 1, by omega, by omega, ha0⟩
      · have hcases : i = 1 ∨ i = d := by split_ifs at hi' <;> omega
        rcases hcases with rfl | rfl
        · exact ⟨s, by omega, by omega, by rw [haP, mul_one]⟩
        · exact ⟨s - 1, by omega, by omega, ha0⟩
  | succ j ih =>
    let n := s + 3 * j + 1
    let u := if 2 * j + 2 < d then 2 * j + 2 else 2 * j + 3
    let v := if 2 * j + 3 < d then 2 * j + 3 else 2 * j + 4
    let m := if 2 * j + 4 < d then 2 * j + 4 else 2 * j + 5
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hstepn : s + 3 * (j + 1) + 1 = n + 3 := by dsimp [n]; omega
    obtain ⟨hprev, hlow, hold, hpool⟩ := ih (by omega)
    obtain ⟨ha1, ha2, hpool'⟩ :=
      fill_pair_P hP hQ hQ2P hgap ht haQ hn (by omega) (by omega : 1 ≤ 2 * j + 2)
        hprev hlow hold hpool
    change a (n + 1) = P * u at ha1
    change a (n + 2) = P * v at ha2
    change ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n + 3 ∧ a l = P * i) ↔ i = d ∨ i < m) at hpool'
    have hvm : v < m := by dsimp [v, m]; split_ifs <;> omega
    have hbd : ∀ z : ℕ, z.Prime → (z ∣ u ∨ z ∣ v) → z ≤ P := fun z hz hdv =>
      hdv.elim
        (fun hzu => prime_factor_le_before_next hQ ht haQ hgap (by omega : 1 ≤ n + 1)
          (by omega) hz (ha1.symm ▸ dvd_mul_of_dvd_right hzu P))
        (fun hzv => prime_factor_le_before_next hQ ht haQ hgap (by omega : 1 ≤ n + 2)
          (by omega) hz (ha2.symm ▸ dvd_mul_of_dvd_right hzv P))
    obtain ⟨hr, hrP, hrv, _⟩ := pair_driver_props (j := j) hP hP5 hd rfl rfl hbd
    dsimp only
    rw [hstepn, show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega, ha2, ha1]
    refine ⟨dvd_mul_right P v, hrP, (hpool' _ hr.pos).mpr (.inr (hrv.trans_lt hvm)), ?_⟩
    rw [show 2 * (j + 1) + 2 = 2 * j + 4 by omega, show 2 * (j + 1) + 3 = 2 * j + 5 by omega]
    exact hpool'

private theorem odd_driver_in_phase {P Q s t d r : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hP5 : 5 ≤ P)
    (hQ2P : Q < 2 * P) (hgap : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (haP : a s = P) (ht : 3 ≤ t) (haQ : a t = Q)
    (hd : d.Prime) (hdP : d < P) (ha0 : a (s - 1) = P * d)
    (hr : r.Prime) (hr2 : 2 < r) (hrP : r < P) (hlen : s + 3 * r + 4 < t) :
    ∃ n, s < n ∧ n < t ∧ q (a (n - 1)) (a (n - 2)) = r := by
  by_cases hdr : d = r
  · refine ⟨s + 1, by omega, by omega, ?_⟩
    rw [show s + 1 - 1 = s by omega, show s + 1 - 2 = s - 1 by omega, haP, ha0,
      q_P_mul_d hP hd hdP, hdr]
  · let j := (r - 3) / 2
    have h2j3 : 2 * j + 3 = r := by
      have := hr.eq_two_or_odd
      dsimp [j]
      omega
    let n := s + 3 * j + 1
    have hn3 : 3 ≤ n := by dsimp [n]; omega
    have hnt : n + 3 < t := by dsimp [n]; omega
    obtain ⟨hprev, hlow, hold, hpool⟩ :=
      phase_invariant hP hQ hP5 hQ2P hgap hs haP ht haQ hd hdP ha0 j (by omega)
    obtain ⟨ha1, ha2, _⟩ :=
      fill_pair_P hP hQ hQ2P hgap ht haQ hn3 (by omega)
        (by omega : 1 ≤ 2 * j + 2) hprev hlow hold hpool
    let u := if 2 * j + 2 < d then 2 * j + 2 else 2 * j + 3
    let v := if 2 * j + 3 < d then 2 * j + 3 else 2 * j + 4
    change a (n + 1) = P * u at ha1
    change a (n + 2) = P * v at ha2
    have hbd : ∀ z : ℕ, z.Prime → (z ∣ u ∨ z ∣ v) → z ≤ P := fun z hz hdv =>
      hdv.elim
        (fun hzu => prime_factor_le_before_next hQ ht haQ hgap (by omega : 1 ≤ n + 1)
          (by omega) hz (ha1.symm ▸ dvd_mul_of_dvd_right hzu P))
        (fun hzv => prime_factor_le_before_next hQ ht haQ hgap (by omega : 1 ≤ n + 2)
          (by omega) hz (ha2.symm ▸ dvd_mul_of_dvd_right hzv P))
    have hforce := (pair_driver_props (j := j) hP hP5 hd rfl rfl hbd).2.2.2 r hr hr2 hrP
    refine ⟨n + 3, by dsimp [n]; omega, hnt, ?_⟩
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega, ha2, ha1]
    apply hforce
    split_ifs <;> omega

/-! ### Section 5: Infinitely many odd prime drivers and coverage of non-powers of two -/

private theorem odd_driver_infinitely_often {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (B : ℕ) :
    ∃ n, B < n ∧ 3 ≤ n ∧ q (a (n - 1)) (a (n - 2)) = r := by
  obtain ⟨I, hI, hmono, hlarge⟩ := exists_prime_positions
  obtain ⟨k, hk, hgap_len⟩ := exists_large_gap hlarge (1024 + r + B) (3 * r + 4)
  obtain ⟨_, hQ2P, hgap⟩ := next_prime_bounds k
  have hIk := hlarge k (by omega)
  have hPk := Nat.add_two_le_nth_prime k
  have hst := hmono (Nat.lt_succ_self k)
  obtain ⟨d, hd, hdP, ha0, _⟩ :=
    prime_entry (Nat.prime_nth_prime k) (by omega) (hI k).1 (hI k).2
  obtain ⟨n, hn1, _, hq⟩ := odd_driver_in_phase (Nat.prime_nth_prime k)
    (Nat.prime_nth_prime (k + 1)) (by omega) hQ2P hgap
    (by omega : 4 ≤ I k) (hI k).2 (by omega : 3 ≤ I (k + 1)) (hI (k + 1)).2
    hd hdP ha0 hr hr2 (by omega) (by omega)
  exact ⟨n, by omega, by omega, hq⟩

open Filter in
private theorem a_eventually_gt (m : ℕ) : ∃ B : ℕ, ∀ i : ℕ, B < i → m < a i := by
  have hinj : Function.Injective (fun i : ℕ => a (i + 1)) := fun i j he =>
    Nat.add_right_cancel (a_inj (by omega : 1 ≤ i + 1) (by omega : 1 ≤ j + 1) he)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually (eventually_gt_atTop m))
  refine ⟨B, fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ j => exact hB j (by omega)

private theorem exists_odd_prime_dvd {m : ℕ} (hm : 1 ≤ m) (hnotpow : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r ∣ m := by
  by_contra! h
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := fun he => hnotpow ⟨0, by rw [he, pow_zero]⟩
  have honly2 : ∀ r : ℕ, r.Prime → r ∣ m → r = 2 := by
    intro r hr hrm
    have := hr.two_le
    have := h r hr
    by_contra hne
    exact absurd hrm (this (by omega))
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have h2m : 2 ∣ m := honly2 r hr hrm ▸ hrm
  have hpf : m.primeFactors = {2} := by
    ext k
    rw [Finset.mem_singleton]
    exact ⟨fun hk => honly2 k (Nat.prime_of_mem_primeFactors hk) (Nat.dvd_of_mem_primeFactors hk),
      fun hk => hk.symm ▸ Nat.prime_two.mem_primeFactors h2m hm0⟩
  apply hnotpow
  refine ⟨m.factorization 2, ?_⟩
  simpa [hpf] using Nat.prod_primeFactors_pow_factorization hm0

theorem appears_of_not_pow_two {m : ℕ} (hm : 1 ≤ m) (hnotpow : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨r, hr, hr2, hrm⟩ := exists_odd_prime_dvd hm hnotpow
  obtain ⟨B, hB⟩ := a_eventually_gt m
  obtain ⟨n, hBn, hn3, hq⟩ := odd_driver_infinitely_often hr hr2 B
  obtain ⟨i, hi, _, hia⟩ := (a_step hn3).2.2 m hm (hq.symm ▸ hrm) (hB n hBn)
  exact ⟨i, hi, hia⟩

end OeisA367082R2H2Proof

theorem OMA.solution : OMA.R_oeis_a367082_R2.H2 := by
  intro m hm _ hnotpow
  exact OeisA367082R2H2Proof.appears_of_not_pow_two (by omega) hnotpow
