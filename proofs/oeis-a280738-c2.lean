import OMAStatements.S_oeis_a280738_c2
import Mathlib

namespace KB280738
open OMA.S_oeis_a280738_c2

lemma dvd_prodP {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) {r : ℕ} (hr : r.Prime) :
    r ∣ ∏ x ∈ T, x ↔ r ∈ T := by
  constructor
  · intro h
    obtain ⟨x, hx, hd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hT x hx)).1 hd]
  · exact fun h => Finset.dvd_prod_of_mem (fun x => x) h

lemma prodP_dvd {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) {m : ℕ} (h : ∀ r ∈ T, r ∣ m) :
    ∏ x ∈ T, x ∣ m :=
  Finset.prod_primes_dvd m (fun r hr => (hT r hr).prime) h

lemma sqf_prodP {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) : Squarefree (∏ x ∈ T, x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : ∀ r ∈ T, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have h2 := hT a (Finset.mem_insert_self _ _)
    refine (Nat.squarefree_mul ?_).2 ⟨h2.prime.squarefree, ih h1⟩
    exact (Nat.Prime.coprime_iff_not_dvd h2).2 (fun h => ha ((dvd_prodP h1 h2).1 h))

lemma primes_shared (a b : ℕ) : ∀ r ∈ a.primeFactors ∩ b.primeFactors, r.Prime :=
  fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hr).1
lemma primes_fresh (a b : ℕ) : ∀ r ∈ b.primeFactors \ a.primeFactors, r.Prime :=
  fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hr).1
lemma primes_rad (a : ℕ) : ∀ r ∈ a.primeFactors, r.Prime :=
  fun _ hr => Nat.prime_of_mem_primeFactors hr

lemma dvd_shared {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : r.Prime) :
    r ∣ shared a b ↔ r ∣ a ∧ r ∣ b := by
  rw [shared, dvd_prodP (primes_shared a b) hr]
  simp [hr, ha.ne', hb.ne']
lemma dvd_fresh {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : r.Prime) :
    r ∣ fresh a b ↔ r ∣ b ∧ ¬ r ∣ a := by
  rw [fresh, dvd_prodP (primes_fresh a b) hr]
  simp [hr, ha.ne', hb.ne']
lemma dvd_rad {a r : ℕ} (ha : 0 < a) (hr : r.Prime) : r ∣ rad a ↔ r ∣ a := by
  rw [rad, dvd_prodP (primes_rad a) hr]
  simp [hr, ha.ne']

lemma cop_iff {m k : ℕ} : m.Coprime k ↔ ∀ r : ℕ, r.Prime → r ∣ k → ¬ r ∣ m := by
  constructor
  · intro h r hr h1 h2
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt h2 h1 h
  · intro h
    exact Nat.coprime_of_dvd (fun r hr h1 h2 => h r hr h2 h1)

lemma sqf_ext {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : ∀ r : ℕ, r.Prime → (r ∣ a ↔ r ∣ b)) : a = b := by
  exact (Nat.Squarefree.ext_iff ha hb).2 h

/-- previous term, `1` at the start -/
noncomputable def pr : ℕ → ℕ
  | 0 => 1
  | n + 1 => S n

lemma hist0 (n : ℕ) : (hist n).getD 0 1 = S n := rfl
lemma hist1 (n : ℕ) : (hist n).getD 1 1 = pr n := by
  cases n with
  | zero => simp [hist, pr]
  | succ n => simp [hist, pr, S]
lemma mem_hist (n m : ℕ) : m ∈ hist n ↔ ∃ i ≤ n, S i = m := by
  induction n with
  | zero => simp [hist, S, eq_comm]
  | succ n ih =>
    have h1 : hist (n + 1) = S (n + 1) :: hist n := by simp [hist, S]
    rw [h1, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge n i with h2 | h2
      · left; rw [← h]; congr 1; omega
      · exact Or.inr ⟨i, h2, h⟩

def Good (n m : ℕ) : Prop := 0 < m ∧ (∀ i ≤ n, S i ≠ m) ∧
  ∀ r : ℕ, r.Prime → r ∣ S n → (r ∣ m ↔ ¬ r ∣ pr n)

def Cand (n : ℕ) : Set ℕ := {m | 0 < m ∧ m ∉ hist n ∧ m.Coprime (shared (pr n) (S n)) ∧
    fresh (pr n) (S n) ∣ m}

lemma S_succ (n : ℕ) : S (n + 1) = sInf (Cand n) := by
  have : S (n + 1) = next (hist n) := by simp [S, hist]
  rw [this, next, hist0, hist1]; rfl

lemma cand_iff {n m : ℕ} (h1 : 0 < pr n) (h2 : 0 < S n) : m ∈ Cand n ↔ Good n m := by
  simp only [Cand, Good, Set.mem_ofPred_eq, mem_hist, cop_iff]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨a, fun i hi h => b ⟨i, hi, h⟩, fun r hr hS => ⟨fun h h' => ?_, fun h => ?_⟩⟩
    · exact c r hr ((dvd_shared h1 h2 hr).2 ⟨h', hS⟩) h
    · exact ((dvd_fresh h1 h2 hr).2 ⟨hS, h⟩).trans d
  · rintro ⟨a, b, c⟩
    refine ⟨a, fun ⟨i, hi, h⟩ => b i hi h, fun r hr h h' => ?_, ?_⟩
    · obtain ⟨x, y⟩ := (dvd_shared h1 h2 hr).1 h
      exact (c r hr y).1 h' x
    · refine prodP_dvd (primes_fresh _ _) (fun r hr => ?_)
      have hp := primes_fresh _ _ r hr
      have := (dvd_fresh h1 h2 hp).1 ((dvd_prodP (primes_fresh _ _) hp).2 hr)
      exact (c r hp this.1).2 this.2

lemma cand_ne (n : ℕ) : (Cand n).Nonempty := by
  have hs : 0 < shared (pr n) (S n) :=
    Nat.pos_of_ne_zero (sqf_prodP (primes_shared _ _)).ne_zero
  have hf : 0 < fresh (pr n) (S n) :=
    Nat.pos_of_ne_zero (sqf_prodP (primes_fresh _ _)).ne_zero
  have hfs : (fresh (pr n) (S n)).Coprime (shared (pr n) (S n)) := by
    rw [cop_iff]
    intro r hr h1 h2
    have h1' := (dvd_prodP (primes_shared _ _) hr).1 h1
    have h2' := (dvd_prodP (primes_fresh _ _) hr).1 h2
    exact (Finset.mem_sdiff.1 h2').2 (Finset.mem_inter.1 h1').1
  obtain ⟨l, hl, hlp⟩ := Nat.exists_infinite_primes
    (shared (pr n) (S n) + (hist n).sum + 1)
  refine ⟨fresh (pr n) (S n) * l, Nat.mul_pos hf hlp.pos, ?_, ?_, dvd_mul_right _ _⟩
  · intro h
    have h1 := List.le_sum_of_mem h
    have h2 : l ≤ fresh (pr n) (S n) * l := Nat.le_mul_of_pos_left _ hf
    omega
  · refine Nat.Coprime.mul_left hfs ?_
    exact (Nat.Prime.coprime_iff_not_dvd hlp).2
      (fun h => by have := Nat.le_of_dvd hs h; omega)

lemma pos_both (n : ℕ) : 0 < pr n ∧ 0 < S n := by
  induction n with
  | zero => simp [pr, S, hist]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := Nat.sInf_mem (cand_ne n)
    rw [← S_succ] at this
    exact this.1

lemma good (n : ℕ) : Good n (S (n + 1)) := by
  rw [← cand_iff (pos_both n).1 (pos_both n).2, S_succ]
  exact Nat.sInf_mem (cand_ne n)
lemma least {n m : ℕ} (h : Good n m) : S (n + 1) ≤ m := by
  rw [S_succ]
  exact Nat.sInf_le ((cand_iff (pos_both n).1 (pos_both n).2).2 h)

lemma inj : Function.Injective S := by
  have key : ∀ i j, i < j → S i ≠ S j := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (good k).2.1 i (by omega)
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1)
  · exact h1
  · exact absurd h.symm (key j i h1)

lemma S0 : S 0 = 1 := by simp [S, hist]

lemma paired_S : Paired S := by
  refine ⟨fun n => (pos_both n).2, inj, ?_, ?_⟩
  · intro r hr h
    rw [S0] at h
    exact absurd (Nat.dvd_one.1 h) hr.one_lt.ne'
  · intro r n hr h
    have := (good (n + 1)).2.2 r hr h
    simp only [pr] at this
    tauto

lemma lex (t : ℕ → ℕ) (ht : Paired t) (hne : t ≠ S) :
    ∃ n, (∀ i < n, t i = S i) ∧ S n < t n := by
  have hex : ∃ n, t n ≠ S n := by
    by_contra h; push Not at h; exact hne (funext h)
  classical
  refine ⟨Nat.find hex, fun i hi => not_not.1 (Nat.find_min hex hi), ?_⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ i < Nat.find hex, t i = S i := fun i hi => not_not.1 (Nat.find_min hex hi)
  generalize Nat.find hex = n at *
  obtain ⟨tp, ti, t0, tr⟩ := ht
  refine lt_of_le_of_ne ?_ h1.symm
  cases n with
  | zero => rw [S0]; exact tp 0
  | succ n =>
    apply least
    refine ⟨tp _, fun i hi h => ?_, fun r hr h => ?_⟩
    · rw [← h2 i (by omega)] at h
      have := ti h; omega
    · cases n with
      | zero => rw [S0] at h; exact absurd (Nat.dvd_one.1 h) hr.one_lt.ne'
      | succ n =>
        have := tr r n hr (by rw [h2 (n + 1) (by omega)]; exact h)
        rw [h2 n (by omega)] at this
        simp only [pr]
        tauto

lemma p_eq (n : ℕ) : p n = shared (pr n) (S n) := by
  cases n with
  | zero => simp [p, pr, shared]
  | succ n => rfl

lemma dvd_p {n r : ℕ} (hr : r.Prime) : r ∣ p n ↔ r ∣ pr n ∧ r ∣ S n := by
  rw [p_eq]; exact dvd_shared (pos_both n).1 (pos_both n).2 hr
lemma sqf_p (n : ℕ) : Squarefree (p n) := by
  rw [p_eq]; exact sqf_prodP (primes_shared _ _)
lemma sqf_rad (n : ℕ) : Squarefree (rad n) := sqf_prodP (primes_rad _)

lemma cop1 (n : ℕ) : (p n).Coprime (p (n + 1)) := by
  rw [cop_iff]
  intro r hr h2 h1
  rw [dvd_p hr] at h1 h2
  exact ((good n).2.2 r hr h1.2).1 h2.2 h1.1
lemma cop2 (n : ℕ) : (p n).Coprime (p (n + 2)) := by
  rw [cop_iff]
  intro r hr h2 h1
  rw [dvd_p hr] at h1 h2
  exact ((good n).2.2 r hr h1.2).1 h2.1 h1.1

lemma prod_eq (n : ℕ) : p n * p (n + 1) = rad (S n) := by
  refine sqf_ext ((Nat.squarefree_mul (cop1 n)).2 ⟨sqf_p _, sqf_p _⟩) (sqf_rad _) ?_
  intro r hr
  rw [hr.dvd_mul, dvd_p hr, dvd_p hr, dvd_rad (pos_both n).2 hr]
  simp only [pr]
  have := (good n).2.2 r hr
  tauto

lemma infset {d : ℕ} (h : InfOften d) : {n | p (n + 1) = d}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨n, hn, h1⟩ := h (a + 2)
  exact ⟨n - 1, by simp only [Set.mem_ofPred_eq]; rwa [show n - 1 + 1 = n by omega], by omega⟩

lemma hit {v : ℕ} (hv : 0 < v) (h : InfOften (rad v)) : ∃ n, S n = v := by
  by_contra hne
  push Not at hne
  refine (infset h) (Set.Finite.of_finite_image
    (f := fun n => S (n + 1)) ((Set.finite_Iic v).subset ?_) ?_)
  · rintro _ ⟨n, hn, rfl⟩
    refine least ⟨hv, fun i _ => hne i, fun r hr hS => ?_⟩
    rw [← dvd_rad hv hr, ← (show p (n + 1) = rad v from hn), dvd_p hr]
    have := (good n).2.2 r hr hS
    simp only [pr]
    tauto
  · intro a _ b _ hab
    have := inj hab; omega

lemma rad_pow {r k : ℕ} (hr : r.Prime) (hk : 1 ≤ k) : rad (r ^ k) = r := by
  rw [rad, Nat.primeFactors_prime_pow (by omega) hr]; simp

lemma rad_sqf {d : ℕ} (hd : Squarefree d) : rad d = d := Nat.prod_primeFactors_of_squarefree hd

end KB280738

open KB280738 OMA.S_oeis_a280738_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a280738_c2.main := by
  refine ⟨⟨paired_S, lex⟩, fun n => ⟨sqf_p n, prod_eq n, cop1 n, cop2 n⟩, fun v hv h => hit hv h,
    fun h => ⟨fun n _ => (pos_both n).2, inj.injOn, fun v hv => ?_⟩, fun r hr => ⟨fun h k hk => ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hit hv (h _ (sqf_rad v))
    exact ⟨n, trivial, hn⟩
  · exact hit (pow_pos hr.pos k) (by rw [rad_pow hr hk]; exact h)
  · intro h N
    choose! f hf using h
    have hfi : Set.InjOn f (Set.Ici 1) := by
      intro a ha b hb hab
      have h1 := hf a ha
      rw [hab, hf b hb] at h1
      exact (Nat.pow_right_injective hr.two_le h1).symm
    obtain ⟨n, ⟨k, hk, rfl⟩, hn⟩ := ((Set.Ici_infinite 1).image hfi).exists_gt N
    have h1 := prod_eq (f k)
    rw [hf k hk, rad_pow hr hk] at h1
    rcases (Nat.prime_mul_iff.1 (h1 ▸ hr)) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ⟨f k, hn.le, by simpa [h2] using h1⟩
    · exact ⟨f k + 1, by omega, by simpa [h2] using h1⟩
