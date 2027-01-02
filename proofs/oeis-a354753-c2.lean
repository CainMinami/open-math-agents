import OMAStatements.S_oeis_a354753_c2

open OMA.S_oeis_a354753_c2

namespace GreedyProducts

variable {u : Bool} {a b : ℕ → ℕ} {n : ℕ}

lemma bounded (f : ℕ → ℕ) (N : ℕ) : ∃ B, ∀ i ≤ N, f i ≤ B := by
  induction N with
  | zero => exact ⟨f 0, by simp⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (f (N + 1)), ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact le_max_right _ _
    · exact (hB i (by omega)).trans (le_max_left _ _)

lemma shared {x y d : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y) (h : 0 < y) :
    1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x h) (Nat.dvd_gcd hx hy))

lemma options_eq (u : Bool) (h : ∀ i ≤ n, a i = b i) :
    candidates u a n = candidates u b n := by
  ext k
  unfold candidates
  simp only [Set.mem_ofPred_eq, h n le_rfl]
  constructor
  · rintro ⟨hk, hg, ht, hp⟩
    refine ⟨hk, hg, ?_, ?_⟩
    · intro hu i hi hin
      rw [← h i hin]
      exact ht hu i hi hin
    · intro i hi hin
      rw [← h i hin.le, ← h (i + 1) hin]
      exact hp i hi hin
  · rintro ⟨hk, hg, ht, hp⟩
    refine ⟨hk, hg, ?_, ?_⟩
    · intro hu i hi hin
      rw [h i hin]
      exact ht hu i hi hin
    · intro i hi hin
      rw [h i hin.le, h (i + 1) hin]
      exact hp i hi hin

lemma options_exist (u : Bool) (h : 1 < a n) : (candidates u a n).Nonempty := by
  obtain ⟨B, hB⟩ := bounded (fun i => a i + a i * a (i + 1)) n
  let k := a n * (B + 1)
  have h1 : B + 1 ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : k ≤ a n * k := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨k, by omega, shared h dvd_rfl (dvd_mul_right _ _) (by omega), ?_, ?_⟩
  · intro _ i _ hi
    have := hB i hi
    omega
  · intro i _ hi
    have := hB i hi.le
    omega

/- 每次只修改下一个位置。已确定的部分将保持不变。 -/
noncomputable def grow (u : Bool) : ℕ → ℕ → ℕ
  | 0 => fun i => i
  | n + 1 => fun i => if i = n + 3 then sInf (candidates u (grow u n) (n + 2))
                       else grow u n i

lemma stable (u : Bool) {i s t : ℕ} (hi : i ≤ s + 2) (hst : s ≤ t) :
    grow u t i = grow u s i := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [grow]
    simpa only [if_neg (show i ≠ t + 3 by omega)] using ih

lemma exists_run (u : Bool) : ∃ a, Follows u a := by
  let f := fun i => grow u i i
  have agree (s i : ℕ) (hi : i ≤ s + 2) : f i = grow u s i := by
    rcases le_total s i with h | h
    · exact stable u hi h
    · exact (stable u (by omega) h).symm
  have h0 : f 0 = 0 := rfl
  have h1 : f 1 = 1 := (agree 0 1 (by decide)).trans rfl
  have h2 : f 2 = 2 := (agree 0 2 (by decide)).trans rfl
  have step (m : ℕ) (hm : 1 < f (m + 2)) :
      IsLeast (candidates u f (m + 2)) (f (m + 3)) := by
    have heq : f (m + 3) = sInf (candidates u f (m + 2)) := by
      rw [agree (m + 1) (m + 3) (by omega), grow, options_eq u (agree m)]
      simp only [if_true]
    rw [heq]
    exact ⟨Nat.sInf_mem (options_exist u hm), fun _ h => Nat.sInf_le h⟩
  have big (m : ℕ) : 1 < f (m + 2) := by
    induction m with
    | zero => change 1 < f 2; omega
    | succ m ih =>
      have hk := (step m ih).1
      exact hk.2.1.trans_le (Nat.le_of_dvd hk.1 (Nat.gcd_dvd_right _ _))
  refine ⟨f, h0, h1, h2, ?_⟩
  rintro (_ | _ | m) hn
  · omega
  · omega
  · exact step m (big m)

lemma unique_run (ha : Follows u a) (hb : Follows u b) : a = b := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact ha.1.trans hb.1.symm
    | 1 => exact ha.2.1.trans hb.2.1.symm
    | 2 => exact ha.2.2.1.trans hb.2.2.1.symm
    | m + 3 =>
      have he : candidates u a (m+2) = candidates u b (m+2) :=
        options_eq u (fun j hj => ih j (by omega))
      have hl := ha.2.2.2 (m+2) (by omega)
      rw [he] at hl
      exact hl.unique (hb.2.2.2 (m+2) (by omega))

lemma repeats (h : Follows false a) : a 2 = a 3 := by
  have h1 := h.2.1
  have h2 := h.2.2.1
  have hl := h.2.2.2 2 le_rfl
  have ht : 2 ∈ candidates false a 2 := by
    refine ⟨by decide, by rw [h2]; decide, by simp, ?_⟩
    intro i hi hi'
    have : i = 1 := by omega
    subst i
    norm_num [h1, h2]
  have hle : a 3 ≤ 2 := hl.2 ht
  have hgt : 1 < a 3 := hl.1.2.1.trans_le (Nat.le_of_dvd hl.1.1 (Nat.gcd_dvd_right _ _))
  omega

lemma pos (h : Follows u a) (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
  match i with
  | 0 => omega
  | 1 => rw [h.2.1]; decide
  | 2 => rw [h.2.2.1]; decide
  | m + 3 => exact (h.2.2.2 (m+2) (by omega)).1.1

lemma distinct (h : Follows true a) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    a i ≠ a j := by
  match j with
  | 0 | 1 => omega
  | 2 =>
    have : i = 1 := by omega
    subst i
    rw [h.2.1, h.2.2.1]
    decide
  | m + 3 => exact (h.2.2.2 (m+2) (by omega)).1.2.2.1 rfl i hi (by omega)

lemma escapes (h : Follows true a) (k : ℕ) :
    ∃ N, 2 ≤ N ∧ ∀ i ≥ N, k < a i := by
  induction k with
  | zero => exact ⟨2, le_rfl, fun i hi => pos h i (by omega)⟩
  | succ k ih =>
    obtain ⟨N, hN, hb⟩ := ih
    by_cases hx : ∃ j ≥ N, a j = k + 1
    · obtain ⟨j, hj, hjk⟩ := hx
      refine ⟨j+1, by omega, ?_⟩
      intro i hi
      have := distinct h (i := j) (j := i) (by omega) hi
      have := hb i (by omega)
      omega
    · push Not at hx
      exact ⟨N, hN, fun i hi => lt_of_le_of_ne (hb i hi) (Ne.symm (hx i hi))⟩

def Missing (a : ℕ → ℕ) (x : ℕ) : Prop := ∀ i, 1 ≤ i → a i ≠ x

/- 若两因子的积为 p*C 且 p 是素数，则至少有一个因子不超过 C。 -/
lemma small_side {p C x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (he : x * y = p * C) : x ≤ C ∨ y ≤ C := by
  have hd : p ∣ x * y := ⟨C, he⟩
  rcases hp.dvd_mul.mp hd with h | h
  · right
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← he]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hx h)
  · left
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← he, mul_comm x]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hy h)

/- 固定 d 和缺项 t。若 d 与 t 有公因子，则充分大的素数 p 对应的 p*d
也必定缺失。否则 p*d 之后可以取 t，乘积 p*(d*t) 不可能在此前出现。 -/
lemma exclude (h : Follows true a) {t d g : ℕ} (ht : 0 < t) (miss : Missing a t)
    (hd : 0 < d) (hg : 1 < g) (hgd : g ∣ d) (hgt : g ∣ t) :
    ∃ B, ∀ p > B, p.Prime → Missing a (p * d) := by
  obtain ⟨N, hN, hlarge⟩ := escapes h (d * t)
  obtain ⟨B, hB⟩ := bounded (fun i => a i + a i * a (i + 1)) N
  refine ⟨B, ?_⟩
  intro p hp hprime j hj he
  have hjN : N < j := by
    by_contra! hjN
    have hle := hB j hjN
    have : p ≤ p * d := Nat.le_mul_of_pos_right _ hd
    omega
  have hadm : t ∈ candidates true a j := by
    refine ⟨ht, shared hg (he.symm ▸ dvd_mul_of_dvd_right hgd p) hgt ht,
      fun _ i hi _ => miss i hi, ?_⟩
    intro i hi _ eq
    rw [he, mul_assoc] at eq
    by_cases hin : i ≤ N
    · have hle := hB i hin
      have : p ≤ p * (d * t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hd ht)
      omega
    · have hsmall := small_side hprime (pos h i hi) (pos h (i+1) (by omega)) eq
      have := hlarge i (by omega)
      have := hlarge (i+1) (by omega)
      omega
  have hle := (h.2.2.2 j (by omega)).2 hadm
  have := hlarge (j+1) (by omega)
  have : t ≤ d * t := Nat.le_mul_of_pos_left _ hd
  omega

/- 从一个缺项 m 出发，先找到一个缺失的 m*d 的倍数，再用它排除 p*d。 -/
lemma exclude_all (h : Follows true a) {m : ℕ} (hm : 1 < m) (miss : Missing a m)
    (d : ℕ) (hd : 1 < d) : ∃ B, ∀ p > B, p.Prime → Missing a (p * d) := by
  have hd' : 0 < d := by omega
  have hm' : 0 < m := by omega
  obtain ⟨B, hb⟩ := exclude h hm' miss (Nat.mul_pos hm' hd') hm (dvd_mul_right m d) dvd_rfl
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (B + 1)
  exact exclude h (Nat.mul_pos hprime.pos (Nat.mul_pos hm' hd'))
    (hb q hq hprime) hd' hd dvd_rfl (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

lemma uniform_exclusion (h : Follows true a) {m : ℕ} (hm : 1 < m) (miss : Missing a m)
    (K : ℕ) : ∃ B, ∀ d, 1 < d → d ≤ K → ∀ p > B, p.Prime → Missing a (p * d) := by
  induction K with
  | zero => exact ⟨0, fun _ hd hd' => by omega⟩
  | succ K ih =>
    obtain ⟨B, hb⟩ := ih
    by_cases hk : 1 < K + 1
    · obtain ⟨C, hc⟩ := exclude_all h hm miss (K+1) hk
      refine ⟨max B C, ?_⟩
      intro d hd hd' p hp
      rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
      · exact hc p (by omega)
      · exact hb d hd (by omega) p (by omega)
    · exact ⟨0, fun _ hd hd' => by omega⟩

lemma common_prime (h : Follows true a) (hn : 2 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a n ∧ q ∣ a (n+1) := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (h.2.2.2 n hn).1.2.1)
  exact ⟨q, hq, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩

lemma above_double {p x : ℕ} (hp : 0 < p) (hx : 0 < x) (hd : p ∣ x)
    (h1 : x ≠ p) (h2 : x ≠ p * 2) : p * 2 < x := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 < k := by
    by_contra! hle
    interval_cases k <;> simp_all
  exact Nat.mul_lt_mul_of_pos_left hk hp

/- 若 p 和 2p 都没有在先前出现，乘积 2p² 只能来自含极小项的相邻对。 -/
lemma block_double {p x y : ℕ} (hp : p.Prime) (hx : 2 < x) (hy : 2 < y)
    (h1 : x ≠ p) (h2 : x ≠ p * 2) (hd : p ∣ x) (he : x * y = p * (p * 2)) :
    False := by
  have hl := above_double hp.pos (by omega) hd h1 h2
  obtain ⟨k, rfl⟩ := hd
  rw [mul_assoc] at he
  have he' := Nat.eq_of_mul_eq_mul_left hp.pos he
  have hk : 2 < k := lt_of_mul_lt_mul_left' hl
  have := small_side hp (by omega) (by omega) he'
  omega

/- 充分大的素数 p 若单独出现，下一项只能取 2p。 -/
lemma exclude_primes (h : Follows true a) {m : ℕ} (hm : 1 < m) (miss : Missing a m) :
    ∃ B, ∀ p > B, p.Prime → Missing a p ∧ Missing a (p * 2) := by
  obtain ⟨B, hb⟩ := exclude_all h hm miss 2 (by decide)
  obtain ⟨N, hN, hlarge⟩ := escapes h 2
  obtain ⟨C, hc⟩ := bounded (fun i => a i + a i * a (i+1)) N
  refine ⟨max B C, ?_⟩
  intro p hp hprime
  have h2 := hb p (by omega) hprime
  refine ⟨?_, h2⟩
  intro j hj he
  have hjN : N < j := by
    by_contra! hjN
    have := hc j hjN
    omega
  have hadm : p * 2 ∈ candidates true a j := by
    have hpos := Nat.mul_pos hprime.pos (show 0 < 2 by decide)
    refine ⟨hpos, shared hprime.one_lt (by rw [he]) (dvd_mul_right _ _) hpos,
      fun _ i hi _ => h2 i hi, ?_⟩
    intro i hi hij eq
    rw [he] at eq
    by_cases hin : i ≤ N
    · have hle := hc i hin
      have : p ≤ p * (p * 2) := Nat.le_mul_of_pos_right _ hpos
      omega
    have hx := hlarge i (by omega)
    have hy := hlarge (i+1) (by omega)
    have hne : a i ≠ p := he ▸ distinct h hi hij
    have hne' : a (i+1) ≠ p := by
      rcases Nat.eq_or_lt_of_le hij with hij' | hij'
      · intro hy'
        rw [hy', mul_comm (a i)] at eq
        exact h2 i hi (Nat.eq_of_mul_eq_mul_left hprime.pos eq)
      · exact he ▸ distinct h (by omega) hij'
    have hd : p ∣ a i * a (i+1) := ⟨p * 2, eq⟩
    rcases hprime.dvd_mul.mp hd with hd | hd
    · exact block_double hprime hx hy hne (h2 i hi) hd eq
    · rw [mul_comm (a i)] at eq
      exact block_double hprime hy hx hne' (h2 _ (by omega)) hd eq
  have hle := (h.2.2.2 j (by omega)).2 hadm
  obtain ⟨q, hq, hd, hd'⟩ := common_prime h (n := j) (by omega)
  rw [he] at hd
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hd
  subst q
  have hne : a (j+1) ≠ p := he ▸ (distinct h hj (Nat.lt_succ_self j)).symm
  exact (not_lt_of_ge hle) (above_double hprime.pos (pos h _ (by omega)) hd' hne
    (h2 _ (by omega)))

/- 未见过的素因子自动保证候选项及其乘积都是新的。 -/
lemma new_factor (h : Follows true a) (hn : 2 ≤ n) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : q ∣ a n)
    (fresh : ∀ i, 1 ≤ i → i ≤ n → ¬ p ∣ a i) : a (n+1) ≤ p * q := by
  have hpq := Nat.mul_pos hp.pos hq.pos
  apply (h.2.2.2 n hn).2
  refine ⟨hpq, shared hq.one_lt hd (dvd_mul_left _ _) hpq, ?_, ?_⟩
  · intro _ i hi hin eq
    exact fresh i hi hin ⟨q, eq⟩
  · intro i hi hin eq
    have hm : p ∣ a i * a (i+1) := by
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_mul_right p q) _
    exact (hp.dvd_mul.mp hm).elim (fresh i hi hin.le) (fresh _ (by omega) hin)

lemma large_factor (h : Follows true a) (K : ℕ) :
    ∃ p > K, p.Prime ∧ ∃ j, 1 ≤ j ∧ p ∣ a j := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (K+1)
  by_cases hex : ∃ j, 1 ≤ j ∧ p ∣ a j
  · exact ⟨p, hp, hprime, hex⟩
  obtain ⟨n, hn, hn'⟩ := escapes h (p*K)
  obtain ⟨q, hq, hd, _⟩ := common_prime h hn
  have hle := new_factor h hn hprime hq hd (fun i hi _ hpi => hex ⟨i, hi, hpi⟩)
  refine ⟨q, ?_, hq, n, by omega, hd⟩
  by_contra! he
  exact (not_lt_of_ge (hle.trans (Nat.mul_le_mul_left p he))) (hn' (n+1) (by omega))

lemma first_factor (h : Follows true a) (K : ℕ) :
    ∃ p > K, p.Prime ∧ ∃ q : ℕ, q.Prime ∧ ∃ j, 2 ≤ j ∧ a j = p * q ∧
      ∀ i, 1 ≤ i → i < j → ¬ p ∣ a i := by
  classical
  obtain ⟨p, hp, hprime, hex⟩ := large_factor h (max K 2)
  let j := Nat.find hex
  have hj : 1 ≤ j ∧ p ∣ a j := Nat.find_spec hex
  have hj' : 2 < j := by
    have hle := Nat.le_of_dvd (pos h j hj.1) hj.2
    by_contra! he
    have hj12 : j = 1 ∨ j = 2 := by omega
    have h1 := h.2.1
    have h2 := h.2.2.1
    rcases hj12 with hj1 | hj2
    · rw [hj1, h1] at hle
      omega
    · rw [hj2, h2] at hle
      omega
  have fresh (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : ¬ p ∣ a i :=
    fun hd => Nat.find_min hex hij ⟨hi, hd⟩
  obtain ⟨n, hn⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  rw [hn] at hj hj' fresh
  obtain ⟨q, hq, hd, hd'⟩ := common_prime h (n := n) (by omega)
  refine ⟨p, by omega, hprime, q, hq, n+1, by omega, ?_, fresh⟩
  have hcop : p.Coprime q :=
    hprime.coprime_iff_not_dvd.mpr (fun he => fresh n (by omega) (by omega) (he.trans hd))
  exact le_antisymm
    (new_factor h (by omega) hprime hq hd (fun i hi hin => fresh i hi (by omega)))
    (Nat.le_of_dvd (pos h _ hj.1) (hcop.mul_dvd_of_dvd_of_dvd hj.2 hd'))

/- 在 p 第一次整除某项时，任何与该项有公因子的缺项都可接在它之后。
含 p 的旧乘积至多只有最后一个，而缺项不等于它的另一因子。 -/
lemma after_first (h : Follows true a) {p t g : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hd : p ∣ a n) (fresh : ∀ i, 1 ≤ i → i < n → ¬ p ∣ a i)
    (ht : 0 < t) (miss : Missing a t) (hg : 1 < g) (hg' : g ∣ a n) (hgt : g ∣ t) :
    a (n+1) ≤ t := by
  apply (h.2.2.2 n hn).2
  refine ⟨ht, shared hg hg' hgt ht, fun _ i hi _ => miss i hi, ?_⟩
  intro i hi hin eq
  have hm : p ∣ a i * a (i+1) := eq.symm ▸ dvd_mul_of_dvd_left hd t
  have hnext := (hp.dvd_mul.mp hm).resolve_left (fresh i hi hin)
  have he : i + 1 = n := by
    by_contra hne
    exact fresh _ (by omega) (by omega) hnext
  rw [he, mul_comm (a i)] at eq
  exact miss i hi (Nat.eq_of_mul_eq_mul_left (pos h n (by omega)) eq)

lemma onto (h : Follows true a) : Set.SurjOn a {i : ℕ | 0 < i} {k : ℕ | 0 < k} := by
  intro m hm
  change 0 < m at hm
  by_contra hmiss
  have miss : Missing a m := fun i hi he => hmiss ⟨i, hi, he⟩
  have hm' : 1 < m := by
    have := miss 1 le_rfl
    have := h.2.1
    omega
  obtain ⟨B, hb⟩ := exclude_primes h hm' miss
  obtain ⟨C, hc⟩ := uniform_exclusion h hm' miss B
  obtain ⟨p, hp, pp, q, pq, j, hj, he, hf⟩ := first_factor h (max B C)
  have hq : B < q := by
    by_contra! hle
    exact hc q pq.one_lt hle p (by omega) pp j (by omega) he
  obtain ⟨r, pr, hr, hr'⟩ := common_prime h hj
  have hrB : B < r := by
    have hd : r ∣ p * q := he ▸ hr
    rcases pr.dvd_mul.mp hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq pr pp).mp hd]
      omega
    · rw [(Nat.prime_dvd_prime_iff_eq pr pq).mp hd]
      exact hq
  obtain ⟨h1, h2⟩ := hb r hrB pr
  have hpd : p ∣ a j := ⟨q, he⟩
  have hle := after_first h pp hj hpd hf (Nat.mul_pos pr.pos (by decide : 0 < 2))
    h2 pr.one_lt hr (dvd_mul_right _ _)
  have hj' : 1 ≤ j+1 := by omega
  exact (not_lt_of_ge hle) (above_double pr.pos (pos h _ hj') hr' (h1 _ hj') (h2 _ hj'))

lemma permutation (h : Follows true a) : Set.BijOn a {i : ℕ | 0 < i} {k : ℕ | 0 < k} := by
  refine ⟨fun i hi => pos h i hi, ?_, onto h⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (distinct h hi hlt he).elim
  · exact heq
  · exact (distinct h hj hgt he.symm).elim

end GreedyProducts

open GreedyProducts

theorem OMA.solution : type_of% @OMA.S_oeis_a354753_c2.main := by
  intro u
  obtain ⟨f, hf⟩ := exists_run u
  refine ⟨⟨f, hf, fun _ h => unique_run h hf⟩, ?_⟩
  intro a h
  constructor
  · intro bij
    cases u with
    | true => rfl
    | false =>
      have he : (2 : ℕ) = 3 := bij.2.1 (by decide) (by decide) (repeats h)
      omega
  · intro hu
    subst u
    exact permutation h
