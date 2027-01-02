import OMAStatements.S_oeis_a358213

-- Problem: oeis-a358213
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a358213.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A358213

open OMA.S_oeis_a358213
noncomputable section

def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def P (k : ℕ) : ℕ := OMA.S_oeis_a358213.primorial k

def M : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => M k n + (if p k ∣ n then 0 else (p k - 1) * P k)

def b (k : ℕ) : ℕ := sInf {n | M k n < n}

theorem p_prime (i) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem p_pos (i) : 0 < p i := (p_prime i).pos

theorem p_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two

theorem P_zero : P 0 = 1 := rfl

theorem P_succ (k) : P (k+1) = P k * p k := Finset.prod_range_succ p k

theorem P_one : P 1 = 2 := (Finset.prod_range_one p).trans p_zero

theorem P_pos (k) : 0 < P k := Finset.prod_pos (f := p) (s := Finset.range k) fun i _ => p_pos i

theorem P_strict : StrictMono P := strictMono_nat_of_lt_succ fun k => by
  rw [P_succ]
  exact lt_mul_of_one_lt_right (P_pos k) (p_prime k).one_lt

theorem P_dvd {i k} (h : i ≤ k) : P i ∣ P k :=
  Finset.prod_dvd_prod_of_subset _ _ p (Finset.range_mono h)

theorem p_dvd_P {i k} (h : i < k) : p i ∣ P k := Finset.dvd_prod_of_mem p (Finset.mem_range.2 h)

theorem M_lt (k n) : M k n < P k := by
  induction k with
  | zero => exact P_pos 0
  | succ k ih =>
    have := Nat.le_mul_of_pos_left (P k) (p_pos k)
    rw [M, P_succ, Nat.mul_comm (P k), Nat.sub_one_mul]
    split <;> omega

theorem M_mono (n) : Monotone (M · n) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem M_mod (n) {m k} (h : k ≤ m) : M k (n % P m) = M k n := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [M, ih (by omega), Nat.dvd_mod_iff (p_dvd_P h)]

theorem M_small {k t n} (h : ∀ j < k, t ≤ j → p j ∣ n) : M k n < P t := by
  induction k with
  | zero => exact P_pos t
  | succ k ih =>
    rcases lt_or_ge k t with hk | hk
    · exact (M_lt _ _).trans_le (P_strict.monotone hk)
    · rw [M, if_pos (h k k.lt_succ_self hk)]
      exact ih fun j hj => h j (hj.trans k.lt_succ_self)

theorem b_spec (k) : M k (b k) < b k := Nat.sInf_mem (s := {n | M k n < n}) ⟨_, M_lt k _⟩

theorem b_min {k n} (h : M k n < n) : b k ≤ n := Nat.sInf_le (s := {n | M k n < n}) h

theorem b_pos (k) : 0 < b k := Nat.zero_lt_of_lt (b_spec k)

theorem keep {i j m} (h : i ≠ j) (hd : p i ∣ p j * m) : p i ∣ m :=
  ((Nat.coprime_primes (p_prime i) (p_prime j)).2 (p_strict.injective.ne h)).dvd_of_dvd_mul_left hd

theorem p_not_dvd_b (k) : ¬ p k ∣ b k := by
  rintro ⟨u, hu⟩
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ b_pos k)
  have hul : u < b k := hu ▸ lt_mul_of_one_lt_left hu0 (p_prime k).one_lt
  have : ∀ t ≤ k, (∀ j < k, t ≤ j → p j ∣ u) → False := by
    intro t
    induction t with
    | zero => exact fun _ h => hul.not_ge (b_min (Nat.lt_one_iff.1 (M_small h) ▸ hu0))
    | succ t ih =>
      intro htk h
      by_cases hd : p t ∣ b k
      · refine ih (by omega) fun j hj hjt => ?_
        obtain rfl | hjt := hjt.eq_or_lt
        · exact keep hj.ne (hu ▸ hd)
        · exact h j hj hjt
      · have := Nat.div_add_mod (p k - 1) (p t)
        have := Nat.mod_lt (p k - 1) (p_pos t)
        have := p_strict (show t < k by omega)
        have hd2 := Nat.le_mul_of_pos_right (p t)
          (Nat.div_pos (show p t ≤ p k - 1 by omega) (p_pos t))
        set d := p t * ((p k - 1) / p t)
        have hsize : P t ≤ u * d := by
          rcases t.eq_zero_or_pos with rfl | ht
          · exact Nat.mul_pos hu0 ((p_pos _).trans_le hd2)
          · have h3 := p_strict ht
            rw [p_zero] at h3
            have h4 : (p t - 1) * P t ≤ M (t+1) (b k) := by
              rw [M, if_neg hd]
              omega
            have := (h4.trans (M_mono (b k) htk)).trans_lt (b_spec k)
            have := Nat.mul_le_mul_right (P t) (show 2 ≤ p t - 1 by omega)
            have := Nat.mul_le_mul_right u (show p k ≤ 2 * d by omega)
            rw [← hu, Nat.mul_assoc, Nat.mul_comm d] at this
            omega
        have hmd : u * d < b k := by
          rw [hu, Nat.mul_comm (p k)]
          exact Nat.mul_lt_mul_of_pos_left (by omega) hu0
        refine hmd.not_ge (b_min ((M_small fun j hj hjt => ?_).trans_le hsize))
        obtain rfl | hjt := hjt.eq_or_lt
        · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        · exact dvd_mul_of_dvd_left (h j hj hjt) _
  exact this k le_rfl fun _ _ _ => by omega

def C (n x : ℕ) : Prop := ∀ j, p j ∣ n → x / P j % p j = 0

theorem digit_dvd {i x} (h : P (i+1) ∣ x) : x / P i % p i = 0 := by
  obtain ⟨m, rfl⟩ := h
  rw [P_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (P_pos i), Nat.mul_mod_right]

theorem mul_P_lt {d t} (h : d < p t) : d * P t < P (t+1) := by
  rw [P_succ, Nat.mul_comm (P t)]
  exact Nat.mul_lt_mul_of_pos_right h (P_pos t)

theorem C_add {n t z s} (hz : P t ∣ z) (hs : s < P t) : C n (z + s) ↔ C n z ∧ C n s := by
  rw [C, C, C, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [← imp_and]
  refine imp_congr_right fun _ => ?_
  rcases lt_or_ge j t with h | h
  · obtain ⟨m, hm⟩ := (P_dvd h).trans hz
    rw [digit_dvd ⟨m, hm⟩, hm, P_succ, Nat.mul_assoc, Nat.mul_add_div (P_pos j), Nat.mul_add_mod]
    simp
  · obtain ⟨m, hm⟩ := P_dvd h
    rw [Nat.div_eq_of_lt (hs.trans_le (P_strict.monotone h)), hm, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_div_of_dvd_right hz, Nat.div_eq_of_lt hs]
    simp

theorem C_single {n d t} (hd : d < p t) : C n (d * P t) ↔ (p t ∣ n → d = 0) := by
  refine ⟨fun h ht => ?_, fun h j hj => ?_⟩
  · simpa [Nat.mul_div_cancel _ (P_pos t), Nat.mod_eq_of_lt hd] using h t ht
  · rcases lt_trichotomy j t with hl | rfl | hl
    · exact digit_dvd ((P_dvd hl).mul_left _)
    · simp [h hj]
    · rw [Nat.div_eq_of_lt ((mul_P_lt hd).trans_le (P_strict.monotone hl)), Nat.zero_mod]

theorem C_step (n t h) :
    C n (h * P t) ↔ (p t ∣ n → h % p t = 0) ∧ C n (h / p t * P (t+1)) := by
  have he : h * P t = h / p t * P (t+1) + h % p t * P t := by
    rw [P_succ, Nat.mul_comm (P t), ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']
  have hr := Nat.mod_lt h (p_pos t)
  rw [he, C_add (dvd_mul_left _ _) (mul_P_lt hr), C_single hr, and_comm]

theorem co_iff (n f i x : ℕ) (hx : x ≤ f) : n.Coprime (expAux f i x) ↔ C n (x * P i) := by
  induction f generalizing i x with
  | zero => simp [Nat.le_zero.1 hx, expAux, C]
  | succ f ih =>
    have hq : x / p i ≤ f := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      have := Nat.mul_le_mul_right f.succ (p_prime i).two_le
      omega))
    rw [expAux, Nat.coprime_mul_iff_right, C_step, ← ih _ _ hq]
    refine and_congr ?_ Iff.rfl
    change n.Coprime (p i ^ (x % p i)) ↔ _
    rcases eq_or_ne (x % p i) 0 with h | h
    · simp [h]
    · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero h), Nat.coprime_comm,
        (p_prime i).coprime_iff_not_dvd]
      simp [h]

theorem C_iff (n x) : n.Coprime (A276086 x) ↔ C n x :=
  (co_iff n (x+1) 0 x x.le_succ).trans (by rw [P_zero, Nat.mul_one])

theorem M_ok (k n) : C n (M k n) := by
  induction k with
  | zero => simp [C, M]
  | succ k ih =>
    rw [M]
    split_ifs with h
    · exact ih
    · rw [Nat.add_comm, C_add (dvd_mul_left _ _) (M_lt _ _),
        C_single (Nat.sub_lt (p_pos k) one_pos)]
      exact ⟨fun hk => absurd hk h, ih⟩

theorem M_max {k n x} (hx : x < P k) (hc : C n x) : x ≤ M k n := by
  induction k generalizing x with
  | zero => exact Nat.le_of_lt_succ hx
  | succ k ih =>
    rw [← Nat.div_add_mod' x (P k), C_add (dvd_mul_left _ _) (Nat.mod_lt _ (P_pos k))] at hc
    have hd : x / P k < p k := Nat.div_lt_of_lt_mul (P_succ k ▸ hx)
    rw [C_single hd] at hc
    have := ih (Nat.mod_lt x (P_pos k)) hc.2
    have he := Nat.div_add_mod x (P k)
    rw [M]
    split_ifs with h
    · rw [hc.1 h, Nat.mul_zero] at he
      omega
    · have := Nat.mul_le_mul_left (P k) (Nat.le_sub_one_of_lt hd)
      rw [Nat.mul_comm (P k) (p k - 1)] at this
      omega

theorem L_le {n x} (hx : n ≤ x) (hc : C n x) : A356309 n ≤ x :=
  Nat.sInf_le ⟨hx, (C_iff _ _).2 hc⟩

theorem L_spec (n) : n ≤ A356309 n ∧ C n (A356309 n) := by
  rw [← C_iff]
  refine Nat.sInf_mem (s := {j | n ≤ j ∧ n.Coprime (A276086 j)})
    ⟨P n * n, Nat.le_mul_of_pos_left n (P_pos n), (C_iff _ _).2 fun i hi => ?_⟩
  rcases lt_or_ge i n with h | h
  · exact digit_dvd ((P_dvd h).mul_right _)
  · have := Nat.add_two_le_nth_prime i
    simp [Nat.eq_zero_of_dvd_of_lt hi (show n < p i by unfold p; omega)]

theorem jump_floor {k n} (hm : M k n < n) : P k ≤ A356309 n :=
  le_of_not_gt fun h => hm.not_ge ((L_spec n).1.trans (M_max h (L_spec n).2))

theorem L_b (k) : A356309 (b k) = P k :=
  (L_le (b_min (M_lt k _)) (by
    rw [← Nat.one_mul (P k), C_single (p_prime k).one_lt]
    exact fun h => absurd h (p_not_dvd_b k))).antisymm (jump_floor (b_spec k))

theorem b_strict : StrictMono b := strictMono_nat_of_lt_succ fun k =>
  (b_min ((M_mono _ k.le_succ).trans_lt (b_spec _))).lt_of_ne fun h =>
    (P_strict k.lt_succ_self).ne (by rw [← L_b, ← L_b, h])

theorem L_early {k n} (hn : n < b k) : A356309 n < P k :=
  (L_le (le_of_not_gt fun h => hn.not_ge (b_min h)) (M_ok k n)).trans_lt (M_lt k n)

theorem a_eq (k) : a k = b k := by
  have hm : b k ∈ {i | A356309 i = P k} := L_b k
  have hs := Nat.sInf_mem ⟨_, hm⟩
  exact (Nat.sInf_le hm).antisymm (le_of_not_gt fun h => (L_early h).ne hs)

theorem b_gap (k) : P (k+1) ≤ P (k+2) - b (k+2) := by
  obtain ⟨n, hn⟩ : p 0 ∣ P (k+2) := p_dvd_P (Nat.succ_pos _)
  have hm : M (k+2) n < P 1 := M_small fun j hj _ => keep (j := 0) (by omega) (hn ▸ p_dvd_P hj)
  have h2 := P_strict (show 1 < k+2 by omega)
  rw [p_zero] at hn
  rw [P_one] at h2 hm
  have := b_min (show M (k+2) n < n by omega)
  have : P (k+1) * 2 ≤ P (k+2) :=
    (Nat.mul_le_mul_left _ (p_prime (k+1)).two_le).trans_eq (P_succ _).symm
  omega

theorem jump_projection {n} (hn : n < A356309 n) :
    ∃ t, 0 < n % P t ∧ M t n < n % P t ∧ A356309 n + n % P t = n + P t := by
  have hc := (L_spec n).2
  set y := A356309 n
  obtain ⟨t, h1, h2⟩ : ∃ t, n / P t ≠ y / P t ∧ n / P (t+1) = y / P (t+1) := by
    by_contra! h
    have : ∀ k, n / P k ≠ y / P k := Nat.rec (by simpa [P_zero] using hn.ne) h
    have hb : y < P (y+1) := P_strict.id_le _
    exact this (y+1) (by rw [Nat.div_eq_of_lt (hn.trans hb), Nat.div_eq_of_lt hb])
  have hlt : n / P t < y / P t := (Nat.div_le_div_right hn.le).lt_of_ne h1
  rw [P_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h2
  rw [← Nat.div_add_mod' y (P t), C_add (dvd_mul_left _ _) (Nat.mod_lt _ (P_pos t)), C_step,
    ← h2] at hc
  have ht : ¬ p t ∣ n := fun h => by
    have := hc.1.1 h
    have := Nat.div_add_mod (n / P t) (p t)
    have := Nat.div_add_mod (y / P t) (p t)
    rw [← h2] at this
    omega
  have key : ∀ q, q / p t = n / P t / p t → ∀ s < P t, C n s → C n (q * P t + s) :=
    fun q e s hs hcs => by
      rw [C_add (dvd_mul_left _ _) hs, C_step, e]
      exact ⟨⟨fun h => absurd h ht, hc.1.2⟩, hcs⟩
  have hm := Nat.div_add_mod' n (P t)
  have := Nat.mod_lt n (P_pos t)
  have hy : y = (n / P t + 1) * P t :=
    (L_le (by rw [Nat.succ_mul]; omega) (key _ (le_antisymm (h2 ▸ Nat.div_le_div_right hlt)
      (Nat.div_le_div_right (Nat.le_succ _))) 0 (P_pos t) (by simp [C]))).antisymm
      ((Nat.mul_le_mul_right _ hlt).trans (Nat.div_mul_le_self _ _))
  rw [Nat.succ_mul] at hy
  have hs : M t n < n % P t := lt_of_not_ge fun h => by
    have := L_le (show n ≤ n / P t * P t + M t n by omega) (key _ rfl _ (M_lt t n) (M_ok t n))
    change y ≤ _ at this
    have := M_lt t n
    omega
  exact ⟨t, Nat.zero_lt_of_lt hs, hs, by omega⟩

theorem record_b (k) : IsRecord (b (k+2)) := by
  refine ⟨b_pos _, fun n _ h => ?_⟩
  have := L_early h
  have := b_gap k
  change A356309 n - n < A356309 (b (k+2)) - b (k+2)
  rw [L_b]
  rcases (L_spec n).1.eq_or_lt with e | hj
  · have := P_pos (k+1)
    omega
  · obtain ⟨t, _, _, hy⟩ := jump_projection hj
    have := Nat.mod_le n (P t)
    have : t < k+2 := P_strict.lt_iff_lt.1 (by omega)
    have := P_strict.monotone (Nat.le_of_lt_succ this)
    omega

theorem record_cases {n} (hr : IsRecord n) : n = 1 ∨ ∃ s, n = b (s+2) := by
  refine or_iff_not_imp_left.2 fun h1 => ?_
  have := hr.1
  have hj : n < A356309 n :=
    Nat.lt_of_sub_pos (Nat.zero_lt_of_lt (hr.2 1 le_rfl (by omega)))
  obtain ⟨t, hs, hm, hy⟩ := jump_projection hj
  have he : n % P t = n := (Nat.mod_le _ _).eq_of_not_lt fun h => by
    have := jump_floor (k := t) (n := n % P t) (by rwa [M_mod n le_rfl])
    have := hr.2 _ hs h
    change A356309 _ - _ < A356309 n - n at this
    omega
  rw [he] at hm hy
  have := Nat.mod_lt n (P_pos t)
  have : 1 < t := P_strict.lt_iff_lt.1 (by rw [P_one]; omega)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t from this)
  refine ⟨s, ((b_min hm).eq_of_not_lt fun h => ?_).symm⟩
  have := hr.2 _ (b_pos _) h
  change A356309 (b (s+2)) - b (s+2) < A356309 n - n at this
  rw [L_b] at this
  omega

def r : ℕ → ℕ
  | 0 => 1
  | i+1 => b (i+2)

theorem r_strict : StrictMono r := strictMono_nat_of_lt_succ fun
  | 0 => b_strict.id_le 2
  | _+1 => b_strict (Nat.lt_succ_self _)

theorem r_range : Set.range r = {n | IsRecord n} := Set.ext fun n => by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_ | i, rfl⟩
    exacts [⟨le_rfl, fun j h h' => absurd h h'.not_ge⟩, record_b i]
  · obtain rfl | ⟨s, rfl⟩ := record_cases h
    exacts [⟨0, rfl⟩, ⟨s+1, rfl⟩]

theorem nth_record (i) : Nat.nth IsRecord i = r i := by
  have h : {n | IsRecord n}.Infinite :=
    r_range ▸ Set.infinite_range_of_injective r_strict.injective
  exact congrFun (((Nat.nth_strictMono h).range_inj r_strict).1
    ((Nat.range_nth_of_infinite h).trans r_range.symm)) i

end
end A358213

theorem OMA.solution : type_of% @OMA.S_oeis_a358213.main := by
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (A358213.nth_record _).trans (A358213.a_eq _).symm
