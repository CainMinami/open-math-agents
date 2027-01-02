import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R1

-- Source: https://oeis.org/A069748 (Vladimir Shevelev's conjecture).
-- Credit: @Dugongue (statement), @strantalis and @AaronChapman (parent reductions),
-- @Genbox (reductions/oeis-a069748.R1.H1.R1.H3.R1.lean).

open OMA.S_oeis_a069748

private def revK : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => x % 10 * 10 ^ k + revK k (x / 10)

private lemma add_ten_mul_mod (a y m : ℕ) (ha : a < 10) (hm : 0 < m) :
    (a + 10 * y) % (10 * m) = a + 10 * (y % m) := by
  have h1 : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
  have h2 : a + 10 * (y % m) < 10 * m := by
    have := Nat.mod_lt y hm
    omega
  conv_lhs => rw [h1, show a + 10 * (m * (y / m) + y % m) = (a + 10 * (y % m)) + (10 * m) * (y / m) by ring]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

private lemma revK_ofDigits (k : ℕ) : ∀ (u t : List ℕ),
    u.length = k → (∀ x ∈ u, x < 10) →
    revK k (Nat.ofDigits 10 (u ++ t) % 10 ^ k) = Nat.ofDigits 10 u.reverse := by
  induction k with
  | zero =>
    intro u t hu _
    have : u = [] := List.eq_nil_of_length_eq_zero hu
    subst this
    simp [revK]
  | succ k ih =>
    intro u t hu hlt
    rcases u with _ | ⟨a, u⟩
    · simp at hu
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
      simp only [List.forall_mem_cons] at hlt
      obtain ⟨ha, hu_lt⟩ := hlt
      have hmod : Nat.ofDigits 10 ((a :: u) ++ t) % 10 ^ (k + 1) =
          a + 10 * (Nat.ofDigits 10 (u ++ t) % 10 ^ k) := by
        rw [List.cons_append, Nat.ofDigits_cons, pow_succ']
        exact add_ten_mul_mod a _ (10 ^ k) ha (by positivity)
      rw [revK, hmod]
      have h10 : (a + 10 * (Nat.ofDigits 10 (u ++ t) % 10 ^ k)) % 10 = a := by omega
      have hdiv : (a + 10 * (Nat.ofDigits 10 (u ++ t) % 10 ^ k)) / 10 =
          Nat.ofDigits 10 (u ++ t) % 10 ^ k := by omega
      rw [h10, hdiv, ih u t hu hu_lt]
      simp only [List.reverse_cons, Nat.ofDigits_append, List.length_reverse, hu,
        Nat.ofDigits_cons, Nat.ofDigits_nil]
      ring

private lemma blockK (K n m : ℕ) (hl : (Nat.digits 10 n).length = m + K)
    (hp : IsPalindrome10 n) :
    revK K (n % 10 ^ K) * 10 ^ m ≤ n ∧ n < (revK K (n % 10 ^ K) + 1) * 10 ^ m := by
  have h := Nat.ofDigits_digits 10 n
  have hr := h
  unfold IsPalindrome10 at hp
  rw [← hp] at hr
  have hb : ∀ x ∈ Nat.digits 10 n, x < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  generalize Nat.digits 10 n = l at hl h hr hb
  let u := l.take K
  let t := l.drop K
  have hut : u ++ t = l := List.take_append_drop K l
  have hu_len : u.length = K := by
    dsimp [u]
    rw [List.length_take]
    omega
  have ht_len : t.length = m := by
    dsimp [t]
    rw [List.length_drop]
    omega
  have hu_lt : ∀ x ∈ u, x < 10 := fun x hx => hb x (hut ▸ List.mem_append_left t hx)
  have ht_lt : ∀ x ∈ t, x < 10 := fun x hx => hb x (hut ▸ List.mem_append_right u hx)
  have hrev : revK K (n % 10 ^ K) = Nat.ofDigits 10 u.reverse := by
    rw [← h, ← hut]
    exact revK_ofDigits K u t hu_len hu_lt
  have hdecomp : n = Nat.ofDigits 10 t.reverse + 10 ^ m * Nat.ofDigits 10 u.reverse := by
    rw [← hr, ← hut, List.reverse_append, Nat.ofDigits_append, List.length_reverse, ht_len]
  have ht_bound : Nat.ofDigits 10 t.reverse < 10 ^ m := by
    simpa [List.length_reverse, ht_len] using
      Nat.ofDigits_lt_base_pow_length (b := 10) (l := t.reverse) (by decide)
        (fun x hx => ht_lt x (List.mem_reverse.mp hx))
  rw [hrev]
  constructor <;> nlinarith only [hdecomp, ht_bound, Nat.zero_le (Nat.ofDigits 10 t.reverse)]

private def okK (K p : ℕ) : Bool :=
  let rp := revK K p
  let rp3 := revK K (p ^ 3 % 10 ^ K)
  let scale := 10 ^ (2 * K)
  decide (rp ^ 3 < (rp3 + 1) * scale ∧ rp3 * scale < (rp + 1) ^ 3)

private lemma okK_of_pal (K k d : ℕ) (hK : K ≤ d + 1)
    (hl : (Nat.digits 10 k).length = d + 1)
    (hc : (Nat.digits 10 (k ^ 3)).length = 3 * d + 3)
    (hp : IsPalindrome10 k) (hq : IsPalindrome10 (k ^ 3)) :
    okK K (k % 10 ^ K) = true := by
  let m := d + 1 - K
  obtain ⟨a, b⟩ := blockK K k m (by unfold m; omega) hp
  obtain ⟨c, e⟩ := blockK K (k ^ 3) (3 * m + 2 * K) (by unfold m; omega) hq
  rw [pow_add, mul_comm 3 m, pow_mul] at c e
  have u := lt_of_le_of_lt (Nat.pow_le_pow_left a 3) e
  have v := lt_of_le_of_lt c (Nat.pow_lt_pow_left b (by decide : 3 ≠ 0))
  rw [mul_pow, mul_comm ((10 ^ m) ^ 3), ← mul_assoc, Nat.pow_mod] at u v
  have hu := Nat.lt_of_mul_lt_mul_right u
  have hv := Nat.lt_of_mul_lt_mul_right v
  unfold okK
  simp only [decide_eq_true_eq]
  exact ⟨hu, hv⟩

private lemma mod_step (K k : ℕ) (hK : 1 ≤ K) :
    ∃ j : Fin 10, k % 10 ^ K = k % 10 ^ (K - 1) + j.val * 10 ^ (K - 1) := by
  let M := 10 ^ (K - 1)
  have hM : 0 < M := by positivity
  refine ⟨⟨k / M % 10, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hpow : 10 ^ K = M * 10 := by
    dsimp [M]
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
  have h1 : k = M * (k / M) + k % M := (Nat.div_add_mod k M).symm
  have h2 : k / M = 10 * (k / M / 10) + k / M % 10 := (Nat.div_add_mod (k / M) 10).symm
  have hlt : k % M + (k / M % 10) * M < M * 10 := by
    have hm1 := Nat.mod_lt k hM
    have hm2 : k / M % 10 ≤ 9 := by omega
    nlinarith
  rw [hpow]
  conv_lhs => rw [h1, h2, show M * (10 * (k / M / 10) + k / M % 10) + k % M =
    (k % M + (k / M % 10) * M) + (M * 10) * (k / M / 10) by ring]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma step_mem (K k : ℕ) (S T : List ℕ) (hK : 1 ≤ K)
    (hS : k % 10 ^ (K - 1) ∈ S)
    (hok : okK K (k % 10 ^ K) = true)
    (hchk : S.all (fun s => (List.finRange 10).all (fun j =>
      !(okK K (s + j.val * 10 ^ (K - 1))) || decide (s + j.val * 10 ^ (K - 1) ∈ T))) = true) :
    k % 10 ^ K ∈ T := by
  obtain ⟨j, hj⟩ := mod_step K k hK
  rw [hj] at hok ⊢
  rw [List.all_eq_true] at hchk
  have h1 := hchk (k % 10 ^ (K - 1)) hS
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
  rcases h2 with hf | hm
  · rw [hok] at hf; exact absurd hf (by decide)
  · exact hm

private lemma exact_len_contra (L k : ℕ) (S : List ℕ)
    (hL : (Nat.digits 10 k).length = L)
    (hmem : k % 10 ^ L ∈ S)
    (hp : IsPalindrome10 k)
    (hchk : S.all (fun s => !(decide ((Nat.digits 10 s).length = L ∧ (Nat.digits 10 s).reverse = Nat.digits 10 s))) = true) :
    False := by
  have hk_lt : k < 10 ^ L := by
    have := Nat.lt_base_pow_length_digits (b := 10) (m := k) (by decide)
    rwa [hL] at this
  rw [Nat.mod_eq_of_lt hk_lt] at hmem
  rw [List.all_eq_true] at hchk
  have h1 := hchk k hmem
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] at h1
  exact h1 hL hp


private def S4 : List ℕ := [6727, 8727]
private def S5 : List ℕ := [66727, 78727, 98727]
private def S6 : List ℕ := [66727, 278727, 478727, 598727, 798727]
private def S7 : List ℕ := [6066727, 8066727, 4478727, 3598727]
private def S8 : List ℕ := [76066727, 88066727, 53598727]
private def S9 : List ℕ := [176066727, 588066727, 953598727]
private def S10 : List ℕ := [2176066727, 4176066727]
private def S11 : List ℕ := [42176066727]

private lemma chk5 : S4.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 5 (s + j.val * 10 ^ 4)) || decide (s + j.val * 10 ^ 4 ∈ S5))) = true := by decide +kernel
private lemma chk6 : S5.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 6 (s + j.val * 10 ^ 5)) || decide (s + j.val * 10 ^ 5 ∈ S6))) = true := by decide +kernel
private lemma chk7 : S6.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 7 (s + j.val * 10 ^ 6)) || decide (s + j.val * 10 ^ 6 ∈ S7))) = true := by decide +kernel
private lemma chk8 : S7.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 8 (s + j.val * 10 ^ 7)) || decide (s + j.val * 10 ^ 7 ∈ S8))) = true := by decide +kernel
private lemma chk9 : S8.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 9 (s + j.val * 10 ^ 8)) || decide (s + j.val * 10 ^ 8 ∈ S9))) = true := by decide +kernel
private lemma chk10 : S9.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 10 (s + j.val * 10 ^ 9)) || decide (s + j.val * 10 ^ 9 ∈ S10))) = true := by decide +kernel
private lemma chk11 : S10.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 11 (s + j.val * 10 ^ 10)) || decide (s + j.val * 10 ^ 10 ∈ S11))) = true := by decide +kernel
private lemma chk12 : S11.all (fun s => (List.finRange 10).all (fun j =>
    !(okK 12 (s + j.val * 10 ^ 11)) || decide (s + j.val * 10 ^ 11 ∈ ([] : List ℕ)))) = true := by decide +kernel

private lemma len7 : S7.all (fun s => !(decide ((Nat.digits 10 s).length = 7 ∧ (Nat.digits 10 s).reverse = Nat.digits 10 s))) = true := by decide +kernel
private lemma len8 : S8.all (fun s => !(decide ((Nat.digits 10 s).length = 8 ∧ (Nat.digits 10 s).reverse = Nat.digits 10 s))) = true := by decide +kernel
private lemma len9 : S9.all (fun s => !(decide ((Nat.digits 10 s).length = 9 ∧ (Nat.digits 10 s).reverse = Nat.digits 10 s))) = true := by decide +kernel
private lemma len10 : S10.all (fun s => !(decide ((Nat.digits 10 s).length = 10 ∧ (Nat.digits 10 s).reverse = Nat.digits 10 s))) = true := by decide +kernel
private lemma len11 : S11.all (fun s => !(decide ((Nat.digits 10 s).length = 11 ∧ (Nat.digits 10 s).reverse = Nat.digits 10 s))) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R1.H4 := by
  intro k d hk h4 hl hc hp hq
  have hd : 7 ≤ d + 1 := by
    have := (Nat.lt_digits_length_iff (b := 10) (k := 6) (by decide) k).mpr hk
    omega
  have m4 : k % 10 ^ 4 ∈ S4 := by
    rcases h4 with h | h <;> simp [S4, h]
  have m5 := step_mem 5 k _ _ (by decide) m4 (okK_of_pal 5 k d (by omega) hl hc hp hq) chk5
  have m6 := step_mem 6 k _ _ (by decide) m5 (okK_of_pal 6 k d (by omega) hl hc hp hq) chk6
  have m7 := step_mem 7 k _ _ (by decide) m6 (okK_of_pal 7 k d (by omega) hl hc hp hq) chk7
  by_cases h7 : d + 1 = 7
  · exact exact_len_contra 7 k _ (by omega) m7 hp len7
  have m8 := step_mem 8 k _ _ (by decide) m7 (okK_of_pal 8 k d (by omega) hl hc hp hq) chk8
  by_cases h8 : d + 1 = 8
  · exact exact_len_contra 8 k _ (by omega) m8 hp len8
  have m9 := step_mem 9 k _ _ (by decide) m8 (okK_of_pal 9 k d (by omega) hl hc hp hq) chk9
  by_cases h9 : d + 1 = 9
  · exact exact_len_contra 9 k _ (by omega) m9 hp len9
  have m10 := step_mem 10 k _ _ (by decide) m9 (okK_of_pal 10 k d (by omega) hl hc hp hq) chk10
  by_cases h10 : d + 1 = 10
  · exact exact_len_contra 10 k _ (by omega) m10 hp len10
  have m11 := step_mem 11 k _ _ (by decide) m10 (okK_of_pal 11 k d (by omega) hl hc hp hq) chk11
  by_cases h11 : d + 1 = 11
  · exact exact_len_contra 11 k _ (by omega) m11 hp len11
  have m12 := step_mem 12 k _ _ (by decide) m11 (okK_of_pal 12 k d (by omega) hl hc hp hq) chk12
  simp at m12
