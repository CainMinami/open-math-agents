import OMAStatements.S_mo_442684_c2
open Filter Topology Finset OMA.S_mo_442684_c2
open scoped Classical
noncomputable section

private lemma splitSquare {d k : ℕ} (hd : 0 < d) (h : d ∣ k*k) :
    ∃ y w u : ℕ, d = y*w*y ∧ k = y*w*u := by
  let x := d.gcd k
  let y := d / x
  let u := k / x
  have hx : 0 < x := Nat.gcd_pos_of_pos_left k hd
  have dy : x*y = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d k)
  have ku : x*u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)
  have co : y.Coprime u := Nat.coprime_div_gcd_div_gcd hx
  have h1 : y ∣ k*u := by
    apply Nat.dvd_of_mul_dvd_mul_left hx
    rw [dy, mul_left_comm, ku]
    exact h
  have h2 := co.dvd_of_dvd_mul_right h1
  rw [← ku] at h2
  obtain ⟨w, hw⟩ := co.dvd_of_dvd_mul_right h2
  exact ⟨y,w,u,by rw [← hw, dy],by rw [← hw, ku]⟩

private def wt (n : ℕ) : ℝ := (n : ℝ) ^ (-(4/3 : ℝ))
private def major (t : ℕ × ℕ × ℕ × ℕ) :=
  2 * (wt t.1 * (wt t.2.1 * (wt t.2.2.1 * wt t.2.2.2)))

private lemma major_sum : Summable major := by
  have h : Summable wt := Real.summable_nat_rpow.mpr (by norm_num)
  have hp : 0 ≤ wt := fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 := h.mul_of_nonneg h hp hp
  have h3 := h.mul_of_nonneg h2 hp (fun i => mul_nonneg (hp _) (hp _))
  exact (h.mul_of_nonneg h3 hp (fun i => mul_nonneg (hp _) (mul_nonneg (hp _) (hp _)))).mul_left 2

private lemma major_bound {y w u j m : ℕ} (hm : 0 < m)
    (hj : 0 < j) (hj' : j ≤ (y*w*u)^2) (hb : (y*w*u)^2*j ≤ 2*m) :
    1 / (m : ℝ) ≤ major (y,w,u,j) := by
  let k : ℝ := (y:ℝ)*w*u
  have h1 : (j:ℝ) ≤ k^2 := by unfold k; exact_mod_cast hj'
  have h2 : k^2*j ≤ 2*(m:ℝ) := by unfold k; exact_mod_cast hb
  have hk : 0 < k := lt_of_not_ge fun hn => by
    have h0 : 0 ≤ k := by unfold k; positivity
    rw [le_antisymm hn h0] at h1
    norm_num at h1
    omega
  have ew : major (y,w,u,j) = 2 * ((k*j) ^ (-(4/3 : ℝ))) := by
    simp only [major, wt, k, mul_assoc]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), Real.mul_rpow (Nat.cast_nonneg _) (by positivity), Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [ew]
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (4/3:ℝ) * (↑(3:ℕ):ℝ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast]
  calc
    _ = (k^4 * (j:ℝ)^3) * j := by ring
    _ ≤ (k^4 * (j:ℝ)^3) * k^2 := by gcongr
    _ = (k^2*j)^3 := by ring
    _ ≤ _ := by gcongr

private lemma encode (i : ℕ) (hi : modulus i ≠ 0) :
    ∃ t : ℕ × ℕ × ℕ × ℕ,
      (Nat.unpair i).1 = t.1*t.2.1*t.1*t.2.2.2 ∧
      (Nat.unpair i).1 + (Nat.unpair i).2 = (t.1*t.2.1*t.2.2.1)^2 ∧
      1 / (modulus i : ℝ) ≤ major t := by
  unfold modulus at *
  cases e : Nat.unpair i with
  | mk a b =>
    rw [e] at hi
    dsimp only at hi ⊢
    split at hi
    · rename_i h
      rw [if_pos h]
      obtain ⟨ha,hab,k,hk⟩ := h
      let d := a.gcd b
      have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
      obtain ⟨j,hj⟩ : d ∣ a := Nat.gcd_dvd_left a b
      obtain ⟨y,w,u,hy,hu⟩ := splitSquare hd (k := k) (hk ▸ (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b) : d ∣ a+b))
      have he : a+b = (y*w*u)^2 := by rw [hk,hu,pow_two]
      refine ⟨(y,w,u,j), hj.trans (by rw [hy]), he, major_bound (Nat.pos_of_ne_zero hi) ?_ ?_ ?_⟩
      · by_contra! h0
        simp [Nat.eq_zero_of_le_zero h0] at hj
        omega
      · rw [← he]
        exact (Nat.le_of_dvd ha ⟨d, hj.trans (mul_comm _ _)⟩).trans (by omega)
      · rw [← he]
        apply Nat.le_of_mul_le_mul_left _ hd
        calc
          d * ((a+b)*j) = (d*j)*(a+b) := by ring
          _ = a*(a+b) := by rw [← hj]
          _ ≤ 2*(a*b) := by nlinarith
          _ = d*(2*Nat.lcm a b) := by rw [mul_left_comm d, Nat.gcd_mul_lcm]
    · contradiction

private lemma reciprocal_sum : Summable fun i => 1 / (modulus i : ℝ) := by
  apply (summable_subtype_and_compl (s := {i | modulus i ≠ 0})).mp
  constructor
  · choose r hr hs hb using fun i : {i // modulus i ≠ 0} => encode i i.property
    have inj : Function.Injective r := by
      intro i j e
      have h := hr i
      have g := hs i
      rw [e, ← hr j] at h
      rw [e, ← hs j] at g
      apply Subtype.ext
      exact (Nat.pair_unpair i).symm.trans (by rw [h, show (Nat.unpair i).2 = (Nat.unpair j).2 by omega, Nat.pair_unpair])
    exact (major_sum.comp_injective inj).of_nonneg_of_le (fun i => by positivity) hb
  · convert! (summable_zero (α := ℝ) (β := ↥({i | modulus i ≠ 0} : Set ℕ)ᶜ)) using 1
    funext i
    have h : modulus i = 0 := not_not.mp i.property
    simp [h]


private def hit (i d j : ℕ) : ℝ :=
  if d ∣ j+1 ∧ ∀ r < i, ¬ modulus r ∣ j+1 then 1 else 0

private def freq (n i d : ℕ) : ℝ :=
  (∑ j ∈ range n, hit i d j) / n

private lemma base (n d : ℕ) : freq n 0 d = ((n / d : ℕ) : ℝ) / n := by
  simp [freq, hit, sum_boole, Nat.card_multiples]

private lemma freq_lim (i d : ℕ) :
    Tendsto (fun n => freq n i d) atTop (𝓝 (sieve i d)) := by
  induction i generalizing d with
  | zero =>
    have h := (tendsto_nat_floor_mul_div_atTop (a := 1 / (d:ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simp only [sieve, base]
    apply h.congr
    intro n
    simp only [Function.comp_apply, div_mul_eq_mul_div, one_mul, Nat.floor_div_natCast, Nat.floor_natCast]
  | succ i ih =>
    rw [sieve]
    apply ((ih d).sub (ih (d.lcm (modulus i)))).congr
    intro n
    unfold freq
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    have he : (∀ r < i+1, ¬ modulus r ∣ j+1) ↔
        (∀ r < i, ¬ modulus r ∣ j+1) ∧ ¬ modulus i ∣ j+1 := Nat.forall_lt_succ_right
    simp only [hit, he, Nat.lcm_dvd_iff]
    split_ifs <;> first | norm_num; done | tauto

private lemma freq_bound (n i d : ℕ) : ‖freq n i d‖ ≤ 1 / (d:ℝ) := by
  have hn : 0 ≤ freq n i d := by unfold freq; apply div_nonneg _ (by positivity); exact sum_nonneg fun j _ => by unfold hit; split <;> norm_num
  rw [Real.norm_of_nonneg hn]
  calc
    freq n i d ≤ freq n 0 d := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro j _
      simp only [hit, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
      split_ifs <;> first | norm_num; done | tauto
    _ ≤ _ := by
      rw [base]
      by_cases h : n = 0
      · simp [h]
      by_cases hd : d = 0
      · simp [hd]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast Nat.div_mul_le_self n d

private lemma exists_hit (j : ℕ) : SqSum (j+1) ↔ ∃ i, modulus i ∣ j+1 := by
  constructor
  · rintro ⟨a,ha,b,hb,hab,hs⟩
    refine ⟨Nat.pair a b, ?_⟩
    have hp := Nat.pos_of_mem_divisors ha
    simp only [modulus, Nat.unpair_pair, if_pos (show 0 < a ∧ a < b ∧ IsSquare (a+b) from ⟨hp,hab,hs⟩)]
    exact Nat.lcm_dvd_iff.mpr ⟨(Nat.mem_divisors.mp ha).1,(Nat.mem_divisors.mp hb).1⟩
  · rintro ⟨i,h⟩
    unfold modulus at h
    cases e : Nat.unpair i with
    | mk a b =>
      rw [e] at h
      dsimp only at h
      split at h
      · rename_i ht
        obtain ⟨ha,hb⟩ := Nat.lcm_dvd_iff.mp h
        exact ⟨a,Nat.mem_divisors.mpr ⟨ha,by omega⟩,b,Nat.mem_divisors.mpr ⟨hb,by omega⟩,ht.2⟩
      · simp at h

private lemma partition (j : ℕ) :
    HasSum (fun i => hit i (modulus i) j) (if SqSum (j+1) then 1 else 0) := by
  rw [exists_hit]
  split
  · rename_i h
    convert! hasSum_ite_eq (Nat.find h) (1:ℝ) using 1
    funext i
    unfold hit
    congr 1
    apply propext
    constructor
    · rintro ⟨hi,hmin⟩
      exact le_antisymm (le_of_not_gt fun e => hmin _ e (Nat.find_spec h)) (Nat.find_min' h hi)
    · rintro rfl
      exact ⟨Nat.find_spec h, fun _ e => Nat.find_min h e⟩
  · rename_i h
    push Not at h
    simp [hit,h]

private lemma total (n : ℕ) :
    (∑' i, freq n i (modulus i)) = (f n : ℝ) / n := by
  have h := hasSum_sum (s := range n) (f := fun j i => hit i (modulus i) j)
    (a := fun j => if SqSum (j+1) then (1:ℝ) else 0) (fun j _ => partition j)
  simpa [freq, f, sum_boole] using (h.div_const (n:ℝ)).tsum_eq

theorem OMA.solution : type_of% @OMA.S_mo_442684_c2.main := by
  constructor
  · apply reciprocal_sum.of_norm_bounded
    intro i
    exact le_of_tendsto (freq_lim i (modulus i)).norm (Eventually.of_forall fun n => freq_bound n i _)
  · simp_rw [← total]
    exact tendsto_tsum_of_dominated_convergence reciprocal_sum
      (fun i => freq_lim i (modulus i)) (Eventually.of_forall fun n i => freq_bound n i _)
