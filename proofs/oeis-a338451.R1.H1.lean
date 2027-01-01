import OMAReductions.R_oeis_a338451_R1

/-!
# Prime debuts in A338338

The prime-debut argument was suggested by @MMexicann (team note 498482),
as recorded by @brennanmceachran in reductions/oeis-a338451.R1.lean.
For a related prefix-extension proof with one-based indexing, see
proofs/oeis-a338338.R1.H1.lean by @josephabickel.
Source: https://oeis.org/A338338

After a prime appears for the first time, its run has three entries.
By the end of the run the only additional prime that can remain active
is 2 or 3. A missing multiple of 6 can then be inserted after any
sufficiently late debut. The same argument for two separate missing
multiples, one of 2 and one of 3, gives the dichotomy.
-/

open OMA.S_oeis_a338451
namespace A338451Debut

def Run (A : ℕ → ℕ) (p j : ℕ) : Prop :=
  (∀ i, j ≤ i → i < j+3 → p ∣ A i) ∧
  (j = 0 ∨ ¬ p ∣ A (j-1)) ∧ ¬ p ∣ A (j+3)

def Runs (A : ℕ → ℕ) : Prop :=
  ∀ p, Nat.Prime p → ∀ i, p ∣ A i → ∃ j, j ≤ i ∧ i < j+3 ∧ Run A p j

def Fits (A : ℕ → ℕ) (t v : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ A t → (p ∣ v ↔ p ∣ A (t+1))

def Fresh (A : ℕ → ℕ) (t v : ℕ) : Prop := ∀ i ≤ t, A i ≠ v

structure Greedy (A : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < A i
  inj : Function.Injective A
  runs : Runs A
  least : ∀ t v, 0 < v → Fresh A t v → Fits A t v → A (t+1) ≤ v

lemma prime_eq {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) : p = q :=
  ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one

/-- A number whose prime divisors are exactly the selected primes up to N. -/
noncomputable def pick (F : ℕ → Prop) : ℕ → ℕ := by
  classical
  exact Nat.rec 1 (fun i r => if Nat.Prime (i+1) ∧ F (i+1) then (i+1)*r else r)

lemma pick_bounds (F : ℕ → Prop) (N : ℕ) :
    0 < pick F N ∧ pick F N ≤ N.factorial := by
  induction N with
  | zero => simp [pick]
  | succ N ih =>
    rw [Nat.factorial_succ]
    unfold pick at *
    simp only
    split
    · exact ⟨Nat.mul_pos (by omega) ih.1, Nat.mul_le_mul_left _ ih.2⟩
    · exact ⟨ih.1, le_trans ih.2 (Nat.le_mul_of_pos_left _ (by omega))⟩

lemma pick_spec {p : ℕ} (hp : Nat.Prime p) (F : ℕ → Prop) (N : ℕ) :
    p ∣ pick F N ↔ p ≤ N ∧ F p := by
  induction N with
  | zero => simp [pick, hp.not_dvd_one, hp.ne_zero]
  | succ N ih =>
    unfold pick at *
    simp only
    split
    next h =>
      rw [hp.dvd_mul, ih]
      constructor
      · rintro (hd|hd)
        · rw [prime_eq hp h.1 hd]
          exact ⟨le_rfl, h.2⟩
        · exact ⟨by omega, hd.2⟩
      · rintro ⟨h₁,h₂⟩
        by_cases he : p = N+1
        · exact Or.inl (he ▸ dvd_refl _)
        · exact Or.inr ⟨by omega,h₂⟩
    next h =>
      rw [ih]
      refine and_congr_left fun hF => ⟨fun hle => by omega,fun hle => ?_⟩
      have hn : p ≠ N+1 := by rintro rfl; exact h ⟨hp,hF⟩
      omega

/-- An increasing sequence of primes above a common bound. -/
noncomputable def high (M : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (Nat.exists_infinite_primes (M+1))
  | n+1 => Classical.choose (Nat.exists_infinite_primes (high M n + 1))

lemma high_prime (M n : ℕ) : Nat.Prime (high M n) := by
  cases n
  · exact (Classical.choose_spec (Nat.exists_infinite_primes (M+1))).2
  · exact (Classical.choose_spec (Nat.exists_infinite_primes (_+1))).2

lemma high_mono (M : ℕ) : StrictMono (high M) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (Classical.choose_spec (Nat.exists_infinite_primes (high M n + 1))).1

lemma high_gt (M n : ℕ) : M < high M n := by
  have h : M < high M 0 := (Classical.choose_spec (Nat.exists_infinite_primes (M+1))).1
  exact lt_of_lt_of_le h ((high_mono M).monotone (Nat.zero_le n))

/-- For primes already present at t, keep just the portion of the old
run which still has to be completed. Other primes in v start a new run. -/
def carry (A : ℕ → ℕ) (t v i p : ℕ) : Prop :=
  p ∣ v ∧ (if p ∣ A t then i = t+2 ∧ p ∣ A i else i ≤ t+3)

noncomputable def tag (M t i : ℕ) := high (M + M.factorial) ((i-(t+2))/3)

noncomputable def fill (A : ℕ → ℕ) (M t v i : ℕ) : ℕ :=
  if i ≤ t then A i else if i = t+1 then v else
    tag M t i ^ (i+1) * pick (carry A t v i) M

variable {A : ℕ → ℕ} {M t v p i : ℕ}

lemma fill_first (A : ℕ → ℕ) (M t v : ℕ) :
    fill A M t v (t+1) = v := by simp [fill]

lemma fill_tail (A : ℕ → ℕ) (M t v : ℕ) (hi : t+2 ≤ i) :
    fill A M t v i = tag M t i ^ (i+1) * pick (carry A t v i) M := by
  simp [fill, show ¬i ≤ t by omega, show i ≠ t+1 by omega]

lemma tag_gt (M t i : ℕ) : M < tag M t i ∧ M.factorial < tag M t i := by
  unfold tag
  have := high_gt (M + M.factorial) ((i-(t+2))/3)
  omega

lemma fill_gt (A : ℕ → ℕ) (M t v : ℕ) (hi : t+2 ≤ i) : M < fill A M t v i := by
  rw [fill_tail A M t v hi]
  have h := (tag_gt M t i).1
  apply lt_of_lt_of_le h
  apply Nat.le_of_dvd
  · exact Nat.mul_pos (Nat.pow_pos (by omega)) (pick_bounds _ _).1
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

lemma fill_rises (A : ℕ → ℕ) (M t v : ℕ) {j : ℕ} (hi : t+2 ≤ i) (hij : i < j) :
    fill A M t v i < fill A M t v j := by
  rw [fill_tail A M t v hi, fill_tail A M t v (show t+2 ≤ j by omega)]
  have htag : tag M t i ≤ tag M t j := (high_mono _).monotone (by omega)
  have hp := (high_prime (M+M.factorial) ((i-(t+2))/3)).pos
  calc
    _ < tag M t i ^ (i+1) * tag M t i := Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (pick_bounds _ _).2 (tag_gt M t i).2) (Nat.pow_pos hp)
    _ = tag M t i ^ (i+2) := (pow_succ _ _).symm
    _ ≤ tag M t i ^ (j+1) := Nat.pow_le_pow_right hp (by omega)
    _ ≤ tag M t j ^ (j+1) := Nat.pow_le_pow_left htag _
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pick_bounds _ _).1

lemma small_fill (hp : Nat.Prime p) (hM : p ≤ M) (hi : t+2 ≤ i) :
    p ∣ fill A M t v i ↔ carry A t v i p := by
  rw [fill_tail A M t v hi, hp.dvd_mul, pick_spec hp, and_iff_right hM]
  apply or_iff_right_of_imp
  intro hd
  have he : p = tag M t i :=
    prime_eq hp (high_prime _ _) (hp.dvd_of_dvd_pow hd)
  have := (tag_gt M t i).1
  omega

lemma big_fill (hp : Nat.Prime p) (hM : M < p) (hi : t+2 ≤ i) :
    p ∣ fill A M t v i ↔ p = tag M t i := by
  rw [fill_tail A M t v hi, hp.dvd_mul, pick_spec hp]
  constructor
  · rintro (hd|h)
    · exact prime_eq hp (high_prime _ _) (hp.dvd_of_dvd_pow hd)
    · omega
  · rintro rfl
    exact Or.inl (dvd_pow_self _ (by omega))

lemma old_run_fill (hp : Nat.Prime p) (hM : p ≤ M) (hf : Fits A t v)
    {j : ℕ} (hj : j ≤ t) (h : Run A p j) : Run (fill A M t v) p j := by
  have same (k : ℕ) (hk : k ≤ j+3) : p ∣ fill A M t v k ↔ p ∣ A k := by
    by_cases hkt : k ≤ t
    · simp [fill, hkt]
    have ht := h.1 t hj (by omega)
    have hz := hf p hp ht
    by_cases he : k = t+1
    · rw [he, fill_first]
      exact hz
    rw [small_fill hp hM (by omega)]
    unfold carry
    rw [if_pos ht, and_iff_right (hz.mpr (h.1 _ (by omega) (by omega)))]
    by_cases h₂ : k = t+2
    · exact and_iff_right h₂
    · have h₃ : k = j+3 := by omega
      simp [h₃, h.2.2]
  refine ⟨fun k hk hk' => (same k (by omega)).mpr (h.1 k hk hk'), ?_, ?_⟩
  · exact h.2.1.imp_right ((same (j-1) (by omega)).not.mpr)
  · exact (same (j+3) le_rfl).not.mpr h.2.2

lemma new_run_fill (hp : Nat.Prime p) (hM : p ≤ M)
    (ht : ¬ p ∣ A t) (hv : p ∣ v) : Run (fill A M t v) p (t+1) := by
  refine ⟨?_, Or.inr ?_, ?_⟩
  · intro k hk hk'
    by_cases he : k = t+1
    · rw [he, fill_first]
      exact hv
    rw [small_fill hp hM (by omega)]
    exact ⟨hv, by rw [if_neg ht]; omega⟩
  · simpa [fill] using ht
  · rw [small_fill hp hM (by omega)]
    simp [carry,ht]

lemma runs_small_fill (hp : Nat.Prime p) (hM : p ≤ M) (hf : Fits A t v)
    (hr : Runs A) (hi : p ∣ fill A M t v i) :
    ∃ j, j ≤ i ∧ i < j+3 ∧ Run (fill A M t v) p j := by
  by_cases hit : i ≤ t
  · have hd : p ∣ A i := by simpa [fill, hit] using hi
    obtain ⟨j,hj,hij,h⟩ := hr p hp i hd
    exact ⟨j,hj,hij,old_run_fill hp hM hf (by omega) h⟩
  have hv : p ∣ v := by
    by_cases he : i = t+1
    · simpa [he,fill_first] using hi
    · exact ((small_fill hp hM (by omega)).mp hi).1
  by_cases ht : p ∣ A t
  · have h₁ := (hf p hp ht).mp hv
    have h₂ : i = t+1 ∨ (i = t+2 ∧ p ∣ A i) := by
      by_cases he : i = t+1
      · exact Or.inl he
      · have ha := ((small_fill hp hM (by omega)).mp hi).2
        rw [if_pos ht] at ha
        exact Or.inr ha
    have hai : p ∣ A i := by rcases h₂ with rfl|h; exact h₁; exact h.2
    obtain ⟨j,hj,hij,h⟩ := hr p hp i hai
    have hjt : j ≤ t := by
      by_contra hn
      rcases h.2.1 with h₀|h₀
      · omega
      apply h₀
      have : j-1 = t ∨ j-1 = t+1 := by omega
      rcases this with e|e
      · exact e.symm ▸ ht
      · exact e.symm ▸ h₁
    exact ⟨j,hj,hij,old_run_fill hp hM hf hjt h⟩
  · refine ⟨t+1, by omega, ?_, new_run_fill hp hM ht hv⟩
    by_cases he : i = t+1
    · omega
    · have ha := ((small_fill hp hM (by omega)).mp hi).2
      rw [if_neg ht] at ha
      omega

lemma fill_prefix (hM : ∀ i ≤ t, A i ≤ M) (hv : v ≤ M) (hi : i ≤ t+1) :
    fill A M t v i ≤ M := by
  by_cases hi' : i ≤ t
  · simpa [fill, hi'] using hM i hi'
  · rw [show i = t+1 by omega, fill_first]
    exact hv

lemma fill_pos (ha : ∀ i, 0 < A i) (M t : ℕ) (hv : 0 < v) (i : ℕ) :
    0 < fill A M t v i := by
  by_cases hi : i ≤ t
  · simpa [fill,hi] using ha i
  by_cases h₁ : i = t+1
  · simpa [h₁,fill_first] using hv
  · exact lt_of_le_of_lt (Nat.zero_le M) (fill_gt A M t v (by omega))

lemma runs_big_fill (ha : ∀ i, 0 < A i) (hM : ∀ i ≤ t, A i ≤ M)
    (hv : 0 < v) (hvM : v ≤ M) (hp : Nat.Prime p) (hMp : M < p)
    (hi : p ∣ fill A M t v i) :
    ∃ j, j ≤ i ∧ i < j+3 ∧ Run (fill A M t v) p j := by
  let k := (i-(t+2))/3
  have eql : ∀ l, p ∣ fill A M t v l ↔ t+2 ≤ l ∧ p = tag M t l := by
    intro l
    by_cases hl : l ≤ t+1
    · have hlt : fill A M t v l < p := lt_of_le_of_lt (fill_prefix hM hvM hl) hMp
      exact iff_of_false (fun h => (Nat.not_le.mpr hlt) (Nat.le_of_dvd (fill_pos ha M t hv l) h))
        (fun h => by omega)
    · rw [big_fill hp hMp (by omega), and_iff_right (show t+2 ≤ l by omega)]
  have he := (eql i).mp hi
  have hr (l : ℕ) :
      p ∣ fill A M t v l ↔ t+2 ≤ l ∧ k = (l-(t+2))/3 := by
    rw [eql l,he.2]
    exact and_congr_right fun _ => (high_mono _).injective.eq_iff
  unfold k at *
  refine ⟨t+2+3*((i-(t+2))/3), by omega, by omega, ?_, Or.inr ?_, ?_⟩
  · intro l hl hl'
    rw [hr]
    omega
  · rw [hr]
    omega
  · rw [hr]
    omega

lemma fill_inj (ha : Function.Injective A) (hM : ∀ i ≤ t, A i ≤ M)
    (hvM : v ≤ M) (hu : Fresh A t v) : Function.Injective (fill A M t v) := by
  suffices hh : ∀ i j, i < j → fill A M t v i ≠ fill A M t v j by
    intro i j h
    rcases lt_trichotomy i j with ht|ht|ht
    · exact (hh i j ht h).elim
    · exact ht
    · exact (hh j i ht h.symm).elim
  intro i j hij he
  by_cases hj : j ≤ t
  · have h : A i = A j := by simpa [fill, hj, show i ≤ t by omega] using he
    exact (Nat.ne_of_lt hij) (ha h)
  by_cases hj' : j = t+1
  · exact hu i (by omega) (by simpa [hj',fill,show i ≤ t by omega] using he)
  by_cases hi : i ≤ t+1
  · have h := fill_prefix hM hvM hi
    have := fill_gt A M t v (show t+2 ≤ j by omega)
    omega
  · exact (fill_rises A M t v (by omega) hij).ne he

lemma extension (ha : ∀ i, 0 < A i) (hj : Function.Injective A) (hr : Runs A)
    (hv : 0 < v) (hu : Fresh A t v) (hf : Fits A t v) :
    ∃ B : ℕ → ℕ, (∀ i, 0 < B i) ∧ Function.Injective B ∧ Runs B ∧
      (∀ i ≤ t, B i = A i) ∧ B (t+1) = v := by
  let M := max v ((Finset.range (t+1)).sup A)
  have hM : ∀ i ≤ t, A i ≤ M := fun i hi =>
    le_trans (Finset.le_sup (f := A) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))) (le_max_right _ _)
  have hvM : v ≤ M := le_max_left _ _
  refine ⟨fill A M t v, fill_pos ha M t hv, fill_inj hj hM hvM hu, ?_,
    fun i hi => by simp [fill,hi], fill_first _ _ _ _⟩
  intro q hq i hi
  rcases le_or_gt q M with h|h
  · exact runs_small_fill hq h hf hr hi
  · exact runs_big_fill ha hM hv hvM hq h hi

lemma greedy {a : ℕ → ℕ+} (h : IsA338338 a) : Greedy (fun i => (a i : ℕ)) := by
  let A := fun i => (a i : ℕ)
  have ha : ∀ i, 0 < A i := fun i => (a i).2
  have hj : Function.Injective A := PNat.coe_injective.comp h.1.1
  have hr : Runs A := by
    intro q hq i hi
    obtain ⟨j,hj,hij,hall,hprev,hnext⟩ := h.1.2 q hq i hi
    refine ⟨j,hj,hij,?_,hprev,hnext⟩
    intro l hl hl'
    have h' := hall (l-j) (by omega)
    rw [Nat.add_sub_of_le hl] at h'
    exact h'
  refine ⟨ha,hj,hr,?_⟩
  intro t v hv hu hf
  obtain ⟨B,hpos,hinj,hrun,he,hv'⟩ := extension ha hj hr hv hu hf
  let b : ℕ → ℕ+ := fun i => ⟨B i,hpos i⟩
  have hb : Valid b := by
    refine ⟨fun i j heq => hinj (congrArg PNat.val heq),?_⟩
    intro q hq i hi
    obtain ⟨j,hj,hij,hall,hprev,hnext⟩ := hrun q hq i hi
    exact ⟨j,hj,hij,fun k hk => hall (j+k) (by omega) (by omega),hprev,hnext⟩
  have hle : a (t+1) ≤ b (t+1) := by
    rcases h.2 b hb with heq|⟨k,heq,hlt⟩
    · rw [heq]
    rcases lt_trichotomy k (t+1) with hk|hk|hk
    · have hba : b k = a k := PNat.coe_injective (he k (by omega))
      exact (hlt.ne hba.symm).elim
    · exact hk ▸ hlt.le
    · exact (heq (t+1) hk).le
  change A (t+1) ≤ v
  rw [← hv']
  exact hle

/-- Otherwise every step could be taken with a bounded product of
previously seen primes times a single absent prime. -/
lemma primes_unbounded (h : Greedy A) (M : ℕ) :
    ∃ p, Nat.Prime p ∧ M < p ∧ ∃ i, p ∣ A i := by
  by_contra hn
  have bound (q i : ℕ) (hq : Nat.Prime q) (hi : q ∣ A i) : q ≤ M :=
    le_of_not_gt fun hqM => hn ⟨q,hq,hqM,i,hi⟩
  let p := high M 0
  have hp := high_prime M 0
  have hMp : M < p := high_gt _ _
  have small (t : ℕ) : A (t+1) ≤ p * M.factorial := by
    let F : ℕ → Prop := fun q => q ∣ A (t+1)
    apply le_trans _ (Nat.mul_le_mul_left p (pick_bounds F M).2)
    apply h.least t _ (Nat.mul_pos hp.pos (pick_bounds _ _).1)
    · intro i _ he
      have hd : p ∣ A i := he.symm ▸ dvd_mul_right _ _
      exact (not_le_of_gt hMp) (bound _ i hp hd)
    · intro q hq hqt
      have hqM := bound _ _ hq hqt
      have hnq : ¬ q ∣ p := fun hd => by have := prime_eq hq hp hd; omega
      rw [hq.dvd_mul, or_iff_right hnq, pick_spec hq, and_iff_right hqM]
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (Set.infinite_range_of_injective h.inj).exists_gt
    (max (A 0) (p * M.factorial))
  cases i with
  | zero => omega
  | succ i => have := small i; omega

/-- A new prime p appears in positions t+1, t+2 and t+3. -/
structure Debut (A : ℕ → ℕ) (t p : ℕ) : Prop where
  prime : Nat.Prime p
  large : 3 < p
  new : ∀ i ≤ t, ¬ p ∣ A i
  run : Run A p (t+1)

lemma late_debut (h : Greedy A) (M : ℕ) :
    ∃ t p, Debut A t p ∧ M < p ∧ M < A (t+4) := by
  classical
  have hf : {i | A i ≤ M}.Finite := (Set.finite_Iic M).preimage h.inj.injOn
  let B := hf.toFinset.sup id
  have hB {l : ℕ} (hl : A l ≤ M) : l ≤ B :=
    Finset.le_sup (f := id) (hf.mem_toFinset.mpr hl : l ∈ hf.toFinset)
  let D := (Finset.range (B+1)).sup A
  obtain ⟨p,hp,hpM,hpA⟩ := primes_unbounded h (max D (M+3))
  let i := Nat.find hpA
  have hd : p ∣ A i := Nat.find_spec hpA
  have hi : B < i := by
    by_contra hn
    have h₁ : A i ≤ D := Finset.le_sup (f := A) (Finset.mem_range.mpr (by omega))
    have h₂ := Nat.le_of_dvd (h.pos _) hd
    omega
  have fresh (j : ℕ) (hj : j < i) : ¬ p ∣ A j := Nat.find_min hpA hj
  obtain ⟨j,hj,hij,hjrun⟩ := h.runs p hp i hd
  have he : j = i := le_antisymm hj (le_of_not_gt fun hl =>
    fresh j hl (hjrun.1 j le_rfl (by omega)))
  refine ⟨i-1,p,⟨hp,by omega,fun l hl => fresh l (by omega),?_⟩,by omega,?_⟩
  · rw [show i-1+1 = j by omega]
    exact hjrun
  · apply lt_of_not_ge
    intro hm
    have : i-1+4 ≤ B := hB hm
    omega

lemma begins (h : Greedy A) (hp : Nat.Prime p) (hprev : ¬ p ∣ A t)
    (hi : p ∣ A (t+1)) : Run A p (t+1) := by
  obtain ⟨j,hj,hij,hr⟩ := h.runs p hp _ hi
  have : j = t+1 := by
    by_contra hn
    exact hprev (hr.1 _ (by omega) (by omega))
  exact this ▸ hr

lemma no_four (h : Greedy A) (hp : Nat.Prime p) (h₀ : p ∣ A t)
    (h₁ : p ∣ A (t+1)) (h₂ : p ∣ A (t+2)) (h₃ : p ∣ A (t+3)) : False := by
  obtain ⟨j,hj,hij,hr⟩ := h.runs p hp _ h₀
  apply hr.2.2
  have he : j+3 = t+1 ∨ j+3 = t+2 ∨ j+3 = t+3 := by omega
  rcases he with e|e|e
  · rw [e]; exact h₁
  · rw [e]; exact h₂
  · rw [e]; exact h₃

/-- Removing a newly introduced factor preserves local admissibility.
The smaller quotient must therefore already have appeared. -/
lemma drop_factor (h : Greedy A) {q : ℕ} (hq : Nat.Prime q)
    (hn : ¬ q ∣ A t) (hd : q ∣ A (t+1)) :
    ∃ i ≤ t, A (t+1) = q * A i := by
  obtain ⟨m,he⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left (he ▸ h.pos (t+1) : 0 < q * m)
  have he' : m < A (t+1) := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hm
  by_contra hh
  apply he'.not_ge
  apply h.least t m hm
  · exact fun i hi hi' => hh ⟨i,hi,by rw [hi',he]⟩
  · intro r hr hr'
    have hne : ¬ r ∣ q := fun hdiv => hn ((prime_eq hr hq hdiv) ▸ hr')
    rw [he, hr.dvd_mul, or_iff_right hne]

lemma first_support (h : Greedy A) (d : Debut A t p)
    {q : ℕ} (hq : Nat.Prime q) (hne : q ≠ p) (hq₁ : q ∣ A (t+1)) : q ∣ A t := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := drop_factor h hq hn hq₁
  have hd := d.run.1 (t+1) le_rfl (by omega)
  rw [he, d.prime.dvd_mul] at hd
  exact hd.elim (fun hq' => hne (prime_eq d.prime hq hq').symm) (d.new _ hi)

lemma second_support (h : Greedy A) (d : Debut A t p)
    {q : ℕ} (hq : Nat.Prime q) (hq₁ : ¬ q ∣ A (t+1))
    (hq₂ : q ∣ A (t+2)) : q = 2 := by
  obtain ⟨i,hi,he⟩ := drop_factor h hq hq₁ hq₂
  have hp₁ := d.run.1 (t+1) le_rfl (by omega)
  have hp₂ := d.run.1 (t+2) (by omega) (by omega)
  have hneq : ¬ p ∣ q := fun hd => hq₁ ((prime_eq d.prime hq hd) ▸ hp₁)
  rw [he, d.prime.dvd_mul, or_iff_right hneq] at hp₂
  have : i = t+1 := by
    by_contra hn
    exact d.new i (by omega) hp₂
  subst i
  have hle : A (t+2) ≤ 2 * A (t+1) := by
    apply h.least (t+1) _ (Nat.mul_pos (by decide) (h.pos _))
    · intro l hl hl'
      by_cases he' : l = t+1
      · rw [he'] at hl'
        have := h.pos (t+1)
        omega
      exact d.new l (by omega) (hl'.symm ▸ dvd_mul_of_dvd_right hp₁ 2)
    · intro r _ hr
      rw [he]
      exact iff_of_true (dvd_mul_of_dvd_right hr 2) (dvd_mul_of_dvd_right hr q)
  rw [he] at hle
  have hqle := Nat.le_of_mul_le_mul_right hle (h.pos _)
  have := hq.two_le
  omega

lemma common_support (h : Greedy A) (d : Debut A t p)
    {q : ℕ} (hq : Nat.Prime q) (hne : q ≠ p)
    (hq₂ : q ∣ A (t+2)) (hq₃ : q ∣ A (t+3)) :
    q = 2 ∧ ¬ q ∣ A (t+1) := by
  have hq₁ : ¬ q ∣ A (t+1) :=
    fun h₁ => no_four h hq (first_support h d hq hne h₁) h₁ hq₂ hq₃
  exact ⟨second_support h d hq hq₁ hq₂, hq₁⟩

lemma fresh_third (d : Debut A t p) {u : ℕ} (hu : p ∣ u)
    (h₁ : A (t+1) ≠ u) (h₂ : A (t+2) ≠ u) : Fresh A (t+2) u := by
  intro i hi he
  by_cases hit : i ≤ t
  · exact d.new i hit (he.symm ▸ hu)
  have : i = t+1 ∨ i = t+2 := by omega
  rcases this with e|e
  · exact h₁ (e ▸ he)
  · exact h₂ (e ▸ he)

lemma third_even_bound (h : Greedy A) (d : Debut A t p)
    (ht₂ : 2 ∣ A (t+2)) (ht₃ : 2 ∣ A (t+3)) : A (t+3) ≤ 4*p := by
  have hlarge := d.large
  have ht₁ := (common_support h d Nat.prime_two (by omega) ht₂ ht₃).2
  have hfit : Fits A (t+2) (2*p) := by
    intro q hq hq₂
    rw [hq.dvd_mul]
    constructor
    · rintro (hd|hd)
      · rw [prime_eq hq Nat.prime_two hd]; exact ht₃
      · rw [prime_eq hq d.prime hd]; exact d.run.1 _ (by omega) (by omega)
    · intro hd
      by_cases he : q = p
      · exact Or.inr (he ▸ dvd_refl _)
      · left
        rw [(common_support h d hq he hq₂ hd).1]
  by_cases he : A (t+2) = 2*p
  · apply h.least (t+2) _ (by omega)
    · apply fresh_third d (dvd_mul_left _ _)
      · intro he'
        rw [he'] at ht₁
        exact ht₁ (by omega)
      · omega
    · intro q hq hq₂
      rw [← hfit q hq hq₂, show 4*p = 2*(2*p) by omega, hq.dvd_mul]
      exact or_iff_right_of_imp fun hd => dvd_mul_of_dvd_left hd _
  · suffices A (t+3) ≤ 2*p by omega
    apply h.least (t+2) _ (by omega) _ hfit
    exact fresh_third d (dvd_mul_left _ _) (fun he' => ht₁ (he'.symm ▸ dvd_mul_right _ _)) he

lemma third_other_bound (h : Greedy A) (d : Debut A t p)
    (ht : ¬ (2 ∣ A (t+2) ∧ 2 ∣ A (t+3))) : A (t+3) ≤ 3*p := by
  have hlarge := d.large
  have hfit (q : ℕ) (hq : Nat.Prime q) (hq₂ : q ∣ A (t+2)) :
      q ∣ p ↔ q ∣ A (t+3) := by
    constructor
    · intro hd
      rw [prime_eq hq d.prime hd]
      exact d.run.1 _ (by omega) (by omega)
    · intro hd
      by_cases he : q = p
      · rw [he]
      · have : q = 2 := (common_support h d hq he hq₂ hd).1
        subst q
        exact (ht ⟨hq₂,hd⟩).elim
  have hp₁ : A (t+1) ≠ p := by
    intro he
    have hh : A (t+2) ≤ 2*p := by
      apply h.least (t+1) _ (by omega)
      · intro l hl he'
        by_cases e : l = t+1
        · rw [e,he] at he'; omega
        · exact d.new l (by omega) (he'.symm ▸ dvd_mul_left _ _)
      · intro q hq hq'
        rw [he] at hq'
        rw [prime_eq hq d.prime hq']
        exact iff_of_true (dvd_mul_left _ _) (d.run.1 _ (by omega) (by omega))
    obtain ⟨m,hm⟩ := d.run.1 (t+2) (by omega) (by omega)
    have hm₂ := Nat.le_of_mul_le_mul_left (show p*m ≤ p*2 by rw [← hm,mul_comm p 2];exact hh)
      d.prime.pos
    have hne : A (t+2) ≠ A (t+1) := h.inj.ne (by omega)
    have hpos := h.pos (t+2)
    have hs : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    have ht₂ : 2 ∣ A (t+2) := by
      rcases hs with e|e|e
      · rw [hm,e,mul_zero] at hpos; omega
      · rw [hm,e,mul_one,he] at hne; exact (hne rfl).elim
      · rw [hm,e]; exact dvd_mul_left _ _
    have ht₁ : ¬ 2 ∣ A (t+1) := by
      rw [he]
      exact fun hd => by have := prime_eq Nat.prime_two d.prime hd; omega
    exact ht ⟨ht₂,(begins h Nat.prime_two ht₁ ht₂).1 _ (by omega) (by omega)⟩
  by_cases he : A (t+2) = p
  · have fits (u : ℕ) (hu : p ∣ u) : Fits A (t+2) u := by
      intro q hq hd
      rw [← hfit q hq hd]
      rw [he] at hd
      exact iff_of_true (dvd_trans hd hu) hd
    by_cases h₂ : A (t+1) = 2*p
    · exact h.least (t+2) _ (by omega)
        (fresh_third d (dvd_mul_left p 3) (by omega) (by omega)) (fits _ (dvd_mul_left _ _))
    · have : A (t+3) ≤ 2*p := h.least (t+2) _ (show 0 < 2*p by omega)
        (fresh_third d (dvd_mul_left _ _) h₂ (by omega)) (fits _ (dvd_mul_left _ _))
      omega
  · have : A (t+3) ≤ p := h.least (t+2) p d.prime.pos (fresh_third d (dvd_refl _) hp₁ he) hfit
    omega

/-- Immediately after a debut the only forbidden prime is p.
If another prime is required, it can only be 2 or 3. -/
lemma next_fits (h : Greedy A) (d : Debut A t p) :
    ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ ∀ u, 0 < u → u < p → r ∣ u → Fits A (t+3) u := by
  have hb : A (t+3) ≤ 4*p := by
    by_cases ht : 2 ∣ A (t+2) ∧ 2 ∣ A (t+3)
    · exact third_even_bound h d ht.1 ht.2
    · have := third_other_bound h d ht; omega
  obtain ⟨m,hm⟩ := d.run.1 (t+3) (by omega) (by omega)
  have h₄ : m ≤ 4 := Nat.le_of_mul_le_mul_left
    (show p*m ≤ p*4 by rw [← hm,mul_comm p 4]; exact hb) d.prime.pos
  have hpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ h.pos (t+3) : 0 < p*m)
  have small : ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ ∀ q : ℕ, Nat.Prime q → q ∣ m → q ∣ r := by
    by_cases h₃ : m = 3
    · exact ⟨3,Or.inr rfl,fun _ _ hd => h₃ ▸ hd⟩
    refine ⟨2,Or.inl rfl,?_⟩
    intro q hq hqm
    have hc : m = 1 ∨ m = 2 ∨ m = 2^2 := by omega
    rcases hc with e|e|e
    · exact (hq.not_dvd_one (e ▸ hqm)).elim
    · exact e ▸ hqm
    · rw [e] at hqm
      exact hq.dvd_of_dvd_pow hqm
  obtain ⟨r,hr,hfac⟩ := small
  refine ⟨r,hr,?_⟩
  intro u hu hup hru q hq hq₃
  by_cases he : q = p
  · subst q
    exact iff_of_false (fun hd => hup.not_ge (Nat.le_of_dvd hu hd)) d.run.2.2
  have hqm : q ∣ m := by
    rw [hm, hq.dvd_mul] at hq₃
    exact hq₃.resolve_left fun hd => he (prime_eq hq d.prime hd)
  refine iff_of_true (dvd_trans (hfac q hq hqm) hru) ?_
  by_cases hq₂ : q ∣ A (t+2)
  · have hn := (common_support h d hq he hq₂ hq₃).2
    exact (begins h hq hn hq₂).1 _ (by omega) (by omega)
  · exact (begins h hq hq₂ hq₃).1 _ (by omega) (by omega)

lemma one_occurs (h : Greedy A) (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx₂ : 2 ∣ x) (hy₃ : 3 ∣ y) : (∃ i, A i = x) ∨ ∃ i, A i = y := by
  obtain ⟨t,p,d,hpM,hbig⟩ := late_debut h (x+y)
  obtain ⟨r,hr,hfits⟩ := next_fits h d
  by_contra hn
  rcases hr with rfl|rfl
  · have hu : Fresh A (t+3) x := fun i _ he => hn (Or.inl ⟨i,he⟩)
    have hle : A (t+4) ≤ x := h.least (t+3) x hx hu (hfits x hx (by omega) hx₂)
    omega
  · have hu : Fresh A (t+3) y := fun i _ he => hn (Or.inr ⟨i,he⟩)
    have hle : A (t+4) ≤ y := h.least (t+3) y hy hu (hfits y hy (by omega) hy₃)
    omega

end A338451Debut

open A338451Debut in
theorem OMA.solution : OMA.R_oeis_a338451_R1.H1 := by
  intro a ha
  by_cases he : ∀ m : ℕ+, ∃ i, a i = 2*m
  · exact ⟨2,Or.inl rfl,he⟩
  obtain ⟨m,hm⟩ := not_forall.mp he
  refine ⟨3,Or.inr rfl,?_⟩
  intro n
  rcases one_occurs (greedy ha) (↑(2*m) : ℕ) (↑(3*n) : ℕ) (2*m).2 (3*n).2
      (dvd_mul_right 2 m.val) (dvd_mul_right 3 n.val) with ⟨i,hi⟩|⟨i,hi⟩
  · exact (hm ⟨i,PNat.coe_injective hi⟩).elim
  · exact ⟨i,PNat.coe_injective hi⟩
