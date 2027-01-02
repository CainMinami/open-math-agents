import OMAReductions.R_mse_4815847_R1_H2_R1_H2_R1
-- Odd-row pivot chains (251..549) generated and verified for mse-4815847.R1.H2.R1.H2.R1.H1,
-- reusing the packed-prefix cone-cover engine from proofs/mse-4815847.R1.H2.R1.H1.R1.H1.lean.

-- Credit: @YOHSUKE-TAKAHASHI (the finite slice proof and the first 25 even rows)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R1.H2.R2.lean
-- Credit: @gaogentleman-beep (extension to 550, generation and verification of the new chains)

/- In each slope cone, both closed sides through a specified pivot contain
strictly more than half the weight. Any integer cut contains one such closed
side in its entirety. Each record stores n-i in four bits and j
in nine bits. Successive pivots give the shared cone boundary, checked
like every other endpoint. The final endpoint is rounded up to cover n/4. -/

namespace OddPascal

open Finset OMA.S_mse_4815847

private def mass (n : ℕ) (u v d : ℤ) : ℕ :=
  ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

private def total (n : ℕ) := 2^(n+1) - 2*(n+1)

private def row (r : ℕ) (u v d : ℤ) : ℕ :=
  ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

private lemma mass_rows (n : ℕ) (u v d : ℤ) :
    mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
  unfold mass entries row
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← he, sum_filter]

private lemma mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

private lemma mass_succ (n : ℕ) (u v d : ℤ) :
    mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
  simp only [mass_rows, sum_range_succ _ (n+1)]

private def rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

private lemma rowPrefix_zero (r : ℕ) : rowPrefix r 0 = 0 := by simp [rowPrefix]
private lemma rowPrefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) := by
  exact sum_Ioc_succ_top (a := 0) (b := k) (by omega) _

private lemma full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [sum_range_succ] at h
  have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
    have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
    rw [he,
      sum_insert (by simp), Nat.choose_zero_right, rowPrefix]
  rw [hh,Nat.choose_self] at h
  omega

private lemma total_eq (n : ℕ) : mass n 0 0 0 = total n := by
  induction n with
  | zero => simp [mass_zero,total]
  | succ n ih =>
    rw [mass_succ, ih]
    have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
    rw [h]
    have h₁ := full_row n
    have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
    unfold total
    rw [pow_succ 2 (n+1),pow_succ 2 n]
    omega

private lemma complement (n : ℕ) (u v d : ℤ) :
    mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
  rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
  split_ifs <;> omega

private lemma reflect_mass (n : ℕ) (u v d : ℤ) :
    mass n (u+v) (-v) d = mass n u v d := by
  rw [mass_rows,mass_rows]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  apply sum_nbij' (fun k => r-k) (fun k => r-k)
  · intro k hk
    simp only [mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    have hkr : k ≤ r := by omega
    rw [Nat.choose_symm hkr, Nat.cast_sub hkr]
    congr 1
    ring_nf

private lemma rowPrefix_le_row {n k : ℕ} {u v d : ℤ} (hk : k ≤ n-1)
    (H : ∀ x, 0 < x → x ≤ k → u*(n:ℤ)+v*x ≤ d) :
    rowPrefix n k ≤ row n u v d := by
  unfold rowPrefix row
  calc
    _ = ∑ x ∈ Ioc 0 k, (if u*(n:ℤ)+v*x ≤ d then n.choose x else 0) := by
      apply sum_congr rfl
      intro x hx
      rw [if_pos (H x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)]
    _ ≤ _ := sum_le_sum_of_subset (fun x hx => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2.trans hk⟩)

-- The row-prefix proof adapts @YOHSUKE-TAKAHASHI's finite_slice.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R1.H2.R2.lean
-- Store complementary suffixes. A left shift and two additions advance an entire row.
private def base : ℕ := 2^552
private def den : ℕ := base - 1
private def packed (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun t w => (w <<< 552) + w + 2^t) r
private def val (r k : ℕ) := 2^r - (((packed r >>> (552*k)) &&& den) + 1)

private lemma rowPrefix_pascal (r k : ℕ) :
    rowPrefix (r+1) (k+1) = rowPrefix r k + rowPrefix r (k+1) + 1 := by
  induction k with
  | zero => simp [rowPrefix_step,rowPrefix_zero,Nat.choose_succ_succ,Nat.choose_zero_right]; omega
  | succ k ih =>
    rw [rowPrefix_step (r+1) (k+1),ih,rowPrefix_step r (k+1),Nat.choose_succ_succ]
    rw [rowPrefix_step r k]
    simp only [Nat.succ_eq_add_one]
    omega

private def F (r k : ℕ) := rowPrefix r k + 1
private lemma F_zero (k : ℕ) : F 0 k = 1 := by
  have e : rowPrefix 0 k = 0 := by
    unfold rowPrefix
    apply Finset.sum_eq_zero
    intro i hi
    exact Nat.choose_eq_zero_of_lt (Finset.mem_Ioc.mp hi).1
  simp only [F,e]
private lemma F_first (r : ℕ) : F r 0 = 1 := by simp [F,rowPrefix_zero]
private lemma F_next (r k : ℕ) : F (r+1) (k+1) = F r k + F r (k+1) := by
  simp only [F,rowPrefix_pascal]; omega
private lemma F_bound (r k : ℕ) : F r k ≤ 2^r := by
  induction r generalizing k with
  | zero => simp [F_zero]
  | succ r ih =>
    cases k with
    | zero => rw [F_first]; exact (show 0 < 2^(r+1) by positivity)
    | succ k => rw [F_next,pow_succ]; have := ih k; have := ih (k+1); omega
private def G (r k : ℕ) := 2^r - F r k
private lemma G_zero (k : ℕ) : G 0 k = 0 := by simp [G,F_zero]
private lemma G_first (r : ℕ) : G (r+1) 0 = G r 0 + 2^r := by
  have h := F_bound r 0
  rw [F_first] at h
  simp only [G,F_first,pow_succ]
  omega
private lemma G_next (r k : ℕ) : G (r+1) (k+1) = G r k + G r (k+1) := by
  have h := F_bound r k
  have h' := F_bound r (k+1)
  simp only [G,F_next,pow_succ]
  omega
private lemma base_eq_den : base = den+1 := by decide +kernel
private lemma cap_den (r : ℕ) (hr : r ≤ 550) : 2^r < den :=
  (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr).trans_lt
    (by decide +kernel : 2^550 < den)
private lemma digit_lt (r k : ℕ) (hr : r ≤ 550) : G r k < base := by
  have h := cap_den r hr
  have hb := base_eq_den
  dsimp only [G]
  omega
private lemma packed_step (r : ℕ) (_hr : r+1 ≤ 550) :
    packed (r+1) = (base+1)*packed r + 2^r := by
  change (packed r <<< 552) + packed r + 2^r = _
  rw [Nat.shiftLeft_eq_mul_pow, add_mul, one_mul, Nat.mul_comm (packed r), base]
private def word (r k : ℕ) := ∑ i ∈ range k, base^i * G r i
private lemma wzero (r : ℕ) : word r 0 = 0 := by simp [word]
private lemma wstep (r k : ℕ) : word r (k+1) = word r k + base^k * G r k := by
  simp only [word,sum_range_succ]
private lemma wbound (r k : ℕ) (hr : r ≤ 550) : word r k < base^k := by
  induction k with
  | zero => simp [wzero]
  | succ k ih =>
    rw [wstep,pow_succ]
    have g := Nat.mul_le_mul_left (base^k) (digit_lt r k hr)
    rw [Nat.mul_succ] at g
    omega
private lemma next_word (r k : ℕ) :
    (base+1)*word r (k+1) + 2^r = word (r+1) (k+1) + base^(k+1)*G r k := by
  induction k with
  | zero =>
    simp only [wstep,wzero,pow_zero,pow_one,one_mul,zero_add,G_first]
    ring
  | succ k ih =>
    rw [wstep r (k+1),wstep (r+1) (k+1),G_next,pow_succ base (k+1)]
    nlinarith only [ih]
private lemma lowword (r k : ℕ) (hr : r ≤ 550) : ∃ q, packed r = word r k + base^k*q := by
  induction r with
  | zero =>
    have ez : packed 0 = 0 := by decide +kernel
    exact ⟨0, by simp [word,ez,G_zero]⟩
  | succ r ih =>
    cases k with
    | zero => exact ⟨packed (r+1),by simp [wzero]⟩
    | succ k =>
      obtain ⟨q,h⟩ := ih (by omega)
      refine ⟨G r k + (base+1)*q,?_⟩
      rw [packed_step r hr,h,mul_add,add_right_comm ((base+1) * word r (k+1)),next_word]
      ring
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma valid (r k : ℕ) (hr : r ≤ 550) (_hk : k ≤ r) : val r k = rowPrefix r k := by
  obtain ⟨q,h⟩ := lowword r (k+1) hr
  have e : packed r = word r k + base^k*(G r k+base*q) := by
    rw [h,wstep,pow_succ]; ring
  have bp : 0 < base := by decide +kernel
  have mask (x : ℕ) : x &&& den = x % base := by
    unfold den base
    exact Nat.and_two_pow_sub_one_eq_mod x 552
  dsimp only [val]
  rw [mask,Nat.shiftRight_eq_div_pow,show 2^(552*k)=base^k by simp only [base,pow_mul],
    e,Nat.add_mul_div_left _ _ (pow_pos bp _),Nat.div_eq_of_lt (wbound r k hr),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_lt r k hr)]
  have hF := F_bound r k
  dsimp only [G,F] at hF ⊢
  omega

private def atPt (s : (ℤ × ℕ)) (r k : ℕ) := s.1*(r:ℤ)+(s.2:ℤ)*k
private def mirror (s : (ℤ × ℕ)) : (ℤ × ℕ) := ⟨-s.1-s.2,s.2⟩
private def det (l h : (ℤ × ℕ)) := h.1*l.2-l.1*h.2
private def loOk (l : (ℤ × ℕ)) (u v : ℤ) := l.1*v ≤ u*l.2
private def hiOk (h : (ℤ × ℕ)) (u v : ℤ) := u*h.2 ≤ h.1*v

private lemma between {l h : (ℤ × ℕ)} {u v X Y : ℤ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : l.1*X+(l.2:ℤ)*Y ≤ 0) (h₂ : h.1*X+(h.2:ℤ)*Y ≤ 0) :
    u*X+v*Y ≤ 0 := by
  have m₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁
  have m₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h₂
  apply nonpos_of_mul_nonpos_right _ hd
  dsimp [det]
  linarith only [m₁,m₂]

private lemma location {l h : (ℤ × ℕ)} {u v : ℤ} {i j r x : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : atPt l r x ≤ atPt l i j) (h₂ : atPt h r x ≤ atPt h i j) :
    u*(r:ℤ)+v*x ≤ u*i+v*j := by
  unfold atPt at h₁ h₂
  have H := between (X := (r:ℤ)-i) (Y := (x:ℤ)-j) hd hl hh
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [H]

private def cap (s : (ℤ × ℕ)) (i j r : ℕ) : ℕ :=
  if s.2 = 0 then
    if s.1*r ≤ s.1*i then r-1 else 0
  else ((atPt s i j - s.1*r) / (s.2:ℤ)).toNat

private lemma cap_safe (s : (ℤ × ℕ)) (i j r x : ℕ) (hx : 0 < x) (h : x ≤ cap s i j r) :
    atPt s r x ≤ atPt s i j := by
  unfold cap at h
  split at h
  next hb =>
    split at h
    next hh => simpa [atPt,hb] using hh
    next => omega
  next hb =>
    have hp : 0 < (s.2:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have he : (x:ℤ) ≤ (atPt s i j-s.1*r)/(s.2:ℤ) := by omega
    have ht := (Int.le_ediv_iff_mul_le hp).mp he
    unfold atPt
    unfold atPt at ht
    linarith only [ht]

private def roof (s : (ℤ × ℕ)) (i j r : ℕ) : Bool :=
  decide (s.1*2+s.2 ≤ atPt s i j) &&
    decide ((s.1+s.2)*r-s.2 ≤ atPt s i j)

private lemma roof_safe {s : (ℤ × ℕ)} {i j r t x : ℕ} (hr : roof s i j r)
    (ht : t ≤ r) (hx : 0 < x) (hxt : x < t) : atPt s t x ≤ atPt s i j := by
  simp only [roof,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hx' : (x:ℤ) ≤ t-1 := by omega
  have hd := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg s.2)
  unfold atPt at hr ⊢
  by_cases h : 0 ≤ s.1+s.2
  · have he := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ r by exact_mod_cast ht) h
    linarith only [he,hd,hr.2]
  · have he := mul_le_mul_of_nonpos_left (show (2:ℤ) ≤ t by omega) (le_of_not_ge h)
    linarith only [he,hd,hr.1]

private lemma roof_total {l h : (ℤ × ℕ)} {u v : ℤ} {i j r : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (rl : roof l i j r) (rh : roof h i j r) :
    mass r u v (u*i+v*j) = total r := by
  rw [← total_eq r]
  apply congrArg (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, p.1.choose p.2)
  ext p
  simp only [mem_filter,zero_mul,zero_add,le_refl,and_true]
  constructor
  · exact And.left
  · intro hp
    obtain ⟨⟨hp₁,hp₂⟩, hk,ht⟩ := (show (p.1 < r+1 ∧ p.2 < r+1) ∧
      1 ≤ p.2 ∧ p.2+1 ≤ p.1 by simpa [entries] using hp)
    exact ⟨hp,location hd hl hh (roof_safe rl (by omega) hk (by omega))
      (roof_safe rh (by omega) hk (by omega))⟩

private def enough (l h : ℤ × ℕ) (i j r : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun need => need == 0) (fun r prev need =>
    if need = 0 then true else
    if roof l i j (r+1) && roof h i j (r+1) then decide (need ≤ total (r+1)) else
    let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
    prev (need-val (r+1) k)) r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma enough_sound (valid : ∀ r k, r ≤ 550 → k ≤ r → val r k = rowPrefix r k)
    {l h : (ℤ × ℕ)} {u v : ℤ} {i j : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v) (r need : ℕ)
    (hr : r ≤ 550) (H : enough l h i j r need) :
    need ≤ mass r u v (u*i+v*j) := by
  induction r generalizing need with
  | zero => simp [enough] at H; omega
  | succ r ih =>
    simp only [enough] at H
    split at H
    · omega
    split at H
    next hr' =>
      obtain ⟨rl,rh⟩ := Bool.and_eq_true_iff.mp hr'
      rw [roof_total hd hl hh rl rh]
      exact of_decide_eq_true H
    next =>
      let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
      have hk : k ≤ r := min_le_left ..
      have HL : k ≤ cap l i j (r+1) := (min_le_right ..).trans (min_le_left ..)
      have HH : k ≤ cap h i j (r+1) := (min_le_right ..).trans (min_le_right ..)
      have ha := ih (need-val (r+1) k) (by omega) H
      rw [valid _ _ hr (by omega)] at ha
      have hb : rowPrefix (r+1) k ≤ row (r+1) u v (u*i+v*j) :=
        rowPrefix_le_row (by omega) fun x hx hxk => location hd hl hh
          (cap_safe _ _ _ _ _ hx (hxk.trans HL)) (cap_safe _ _ _ _ _ hx (hxk.trans HH))
      rw [mass_succ]
      omega

private def target (n : ℕ) := total n / 2 + 1

private def good (n : ℕ) (l h : (ℤ × ℕ)) (i j : ℕ) : Bool :=
  decide (0 < det l h) && decide (j ≤ i) &&
    enough l h i j n (target n) &&
    enough (mirror h) (mirror l) i (i-j) n (target n)

private lemma mass_mono (n : ℕ) (u v : ℤ) {s t : ℤ} (hst : s ≤ t) :
    mass n u v s ≤ mass n u v t := by
  unfold mass
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,h.trans hst⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma good_sound (valid : ∀ r k, r ≤ 550 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 550) (l h : (ℤ × ℕ)) (i j : ℕ) (u v d : ℤ)
    (hl : loOk l u v) (hh : hiOk h u v) (H : good n l h i j) :
    2*mass n u v d ≠ total n := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨hdet,hji⟩,H₁⟩,H₂⟩ := H
  by_cases hs : u*(i:ℤ)+v*j ≤ d
  · have hle := (enough_sound valid hdet hl hh n _ hn H₁).trans (mass_mono _ _ _ hs)
    unfold target at hle
    omega
  · let u' := -u-v
    have hd' : 0 < det (mirror h) (mirror l) := by
      dsimp [det,mirror] at hdet ⊢
      linarith
    have hl' : loOk (mirror h) u' v := by
      dsimp [hiOk,loOk,mirror,u'] at hh ⊢
      linarith
    have hh' : hiOk (mirror l) u' v := by
      dsimp [hiOk,loOk,mirror,u'] at hl ⊢
      linarith
    have ht : u'*(i:ℤ)+v*((i-j:ℕ):ℤ) ≤ -d-1 := by
      rw [Nat.cast_sub hji]
      dsimp [u']
      linarith
    have hle := (enough_sound valid hd' hl' hh' n _ hn H₂).trans (mass_mono _ _ _ ht)
    have hr := reflect_mass n (-u) (-v) (-d-1)
    have hm : mass n u' v (-d-1) = mass n (-u) (-v) (-d-1) := by
      simpa [u',sub_eq_add_neg] using hr
    rw [hm] at hle
    have hc := complement n u v d
    unfold target at hle
    omega

private def coverPoints (n : ℕ) (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : ℤ × ℕ) : Bool :=
  (List.zipWith (fun (left : ℤ × ℕ) item => match item with
    | some (pt,right) => good n left right pt.1 pt.2
    | none => decide ((n:ℤ)*left.2 ≤ 4*left.1))
    (l :: ps.map Prod.snd) (ps.map some ++ [none])).all id

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma coverPoints_sound (valid : ∀ r k, r ≤ 550 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 550) (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : (ℤ × ℕ)) (u v d : ℤ)
    (hl : loOk l u v) (edge : (n:ℤ)*l.2 ≤ 4*l.1 → l.1*v < u*l.2) (hv : 0 ≤ v) (cutoff : 4*u < (n:ℤ)*v)
    (H : coverPoints n ps l) : 2*mass n u v d ≠ total n := by
  induction ps generalizing l with
  | nil =>
    have e : decide ((n:ℤ)*l.2 ≤ 4*l.1) = true := by simpa [coverPoints] using H
    have ht := of_decide_eq_true e
    have ge := mul_le_mul_of_nonneg_right ht hv
    have le := mul_le_mul_of_nonneg_right cutoff.le (Int.natCast_nonneg l.2)
    have he := edge ht
    nlinarith only [ge,le,he]
  | cons p ps ih =>
    obtain ⟨H₁,H₂⟩ := Bool.and_eq_true_iff.mp H
    by_cases hh : hiOk p.2 u v
    · exact good_sound valid n hn _ _ _ _ u v d hl hh H₁
    · exact ih _ (le_of_not_ge hh) (fun _ => lt_of_not_ge hh) H₂

-- The numeric checker is adapted from @YOHSUKE-TAKAHASHI's finite_slice.
private def decode (n count bits : ℕ) : List ((ℕ × ℕ) × (ℤ × ℕ)) :=
  let coord := fun (idx : ℕ) =>
    let w := bits >>> (13 * idx)
    (n - w % 16, (w >>> 4) % 512)
  let gap := fun (x y : ℕ) => (x - y) + (y - x)
  (List.range count).map fun t =>
    let p := coord t
    let q := coord (t + 1)
    let u := if t + 1 < count then gap p.2 q.2 else (n + 3) / 4
    let v := if t + 1 < count then gap p.1 q.1 else 1
    (p, ((u : ℤ), v))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row251 : ∃ ps, coverPoints 251 ps ⟨1,1⟩ = true := by
  exact ⟨decode 251 63 0x2704bc09b12f82684c0099130825c4c409613182544c8094132824c4cc09213382444d0090134823c4d408e13582344d808c136822c4dc08913782204e008713882184e4085139824c8e808213a82044ec08013b81fc4f008423c82088f408023d81f4508c7c0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row253 : ∃ ps, coverPoints 253 ps ⟨1,1⟩ = true := by
  exact ⟨decode 253 64 0x2f02744be09c130026c4c209a13102604c609713202584ca09513302504ce09313402484d209113502404d608f13602384da08d13702304de08a13802244e2088139021c4e608613a02104ea08313b02084ee08113c02004f208523d020c8f608123e01f851327d0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row255 : ∃ ps, coverPoints 255 ps ⟨1,1⟩ = true := by
  exact ⟨decode 255 64 0x2f82784c009d13082704c409b13182644c8098132825c4cc09613382544d0094134824c4d409213582444d8090136823c4dc08e13782344e008b13882284e408913982204e808713a82144ec08413b820c4f008213c82044f408623d82108f808223e81fc50ee7e0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row257 : ∃ ps, coverPoints 257 ps ⟨1,1⟩ = true := by
  exact ⟨decode 257 67 0x2804c009f13082784c409d131826c4c809a13282644cc098133825c4d009613482544d4094135824c4d809213682444dc090137823c4e008d13882304e408b13982284e808913a82204ec08613b82144f008413c820c4f408213d8204530a8723e02148fa08323f0200510e7f0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row259 : ∃ ps, coverPoints 259 ps ⟨1,1⟩ = true := by
  exact ⟨decode 259 66 0x142261050098813e26304f099013826504d899813426704c89a013026904b89a812c26b04a89b012826d04989b812426f04889c012027104709c811a27304609d011627504509d811227704389e010c27904289e810827b04189f010428d33e82188fc08423f8204512e800, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row261 : ∃ ps, coverPoints 261 ps ⟨1,1⟩ = true := by
  exact ⟨decode 261 67 0x184144262050898c14026404f899413a26604e099c13626804d09a413226a04c09ac12e26c04b09b412a26e04a09bc12627004909c412227204789cc11c27404689d411827604589dc11427804409e410e27a04309ec10a27c04209f410628e33f021c8fe085240020850c8810, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row263 : ∃ ps, coverPoints 263 ps ⟨1,1⟩ = true := by
  exact ⟨decode 263 67 0x1881462630510990142265050099813c26704e89a013826904d89a813426b04c89b013026d04b89b812c26f04a89c012827104989c812427304809d011e27504709d811a27704609e011627904489e811027b04389f010c27d04289f810828f33f8220900086240820c50e8820, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row265 : ∃ ps, coverPoints 265 ps ⟨1,1⟩ = true := by
  exact ⟨decode 265 68 0x52898c1482640518994144266050899c13e26804f09a413a26a04e09ac13626c04d09b413226e04c09bc12e27004b09c412a27204a09cc12627404889d412027604789dc11c27804689e411827a04509ec11227c04409f410e27e04309fc10a290340022490208724102105108830, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row267 : ∃ ps, coverPoints 267 ps ⟨1,1⟩ = true := by
  exact ⟨decode 267 68 0x53099014a265052099814626705089a014026904f89a813c26b04e89b013826d04d89b813426f04c89c013027104b89c812c27304a89d012827504909d812227704809e011e27904709e811a27b04589f011427d04489f811027f0438a0010c291340822890408824182145128840, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row269 : ∃ ps, coverPoints 269 ps ⟨1,1⟩ = true := by
  exact ⟨decode 269 69 0x64053899414c266052899c14826805109a414226a05009ac13e26c04f09b413a26e04e09bc13627004d09c413227204c09cc12e27404b09d412a27604989dc12427804889e412027a04789ec11c27c04609f411627e04509fc1122800440a0410e292341022c90608924202185148850, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row271 : ∃ ps, coverPoints 271 ps ⟨1,1⟩ = true := by
  exact ⟨decode 271 68 0x3282a04cc0a713382984d00a5134828c4d40a213582844d80a0136827c4dc09e13782744e009c138826c4e409a13982644e809813a825c4ec09613b82504f009313c82484f409113d82404f808e13e82344fc08c13f822c50008a1408224504088141823090808a242821c5168860, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row273 : ∃ ps, coverPoints 273 ps ⟨1,1⟩ = true := by
  exact ⟨decode 273 69 0xaa13302a44ce0a8134029c4d20a613502904d60a313602884da0a113702804de09f13802784e209d13902704e609b13a02684ea09913b02604ee09613c02544f209413d024c4f609213e02444fa08f13f02384fe08d140023050208b1410228506089142023490a08b24302205188870, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row275 : ∃ ps, coverPoints 275 ps ⟨1,1⟩ = true := by
  exact ⟨decode 275 69 0xab13382a84d00a913482a04d40a613582944d80a4136828c4dc0a213782844e00a0138827c4e409e13982744e809c13a826c4ec09a13b82644f009713c82584f409513d82504f809313e82484fc09013f823c50008e140823450408c141822c50808a142823890c08c243822451a8880, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row277 : ∃ ps, coverPoints 277 ps ⟨1,1⟩ = true := by
  exact ⟨decode 277 70 0xce0ac13402ac4d20aa13502a44d60a713602984da0a513702904de0a313802884e20a113902804e609f13a02784ea09d13b02704ee09b13c02684f209813d025c4f609613e02544fa09413f024c4fe091140024050208f141023850608d142023050a08b143023c90e08d244022851c8890, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row279 : ∃ ps, coverPoints 279 ps ⟨1,1⟩ = true := by
  exact ⟨decode 279 70 0xd00ad13482b04d40ab13582a84d80a8136829c4dc0a613782944e00a4138828c4e40a213982844e80a013a827c4ec09e13b82744f009c13c826c4f409913d82604f809713e82584fc09513f82505000921408244504090141823c50808e142823450c08c143824091008e244822c51e88a0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row281 : ∃ ps, coverPoints 281 ps ⟨1,1⟩ = true := by
  exact ⟨decode 281 71 0x2bc4d20ae13502b44d60ac13602ac4da0a913702a04de0a713802984e20a513902904e60a313a02884ea0a113b02804ee09f13c02784f209d13d02704f609a13e02644fa09813f025c4fe09614002545020931410248506091142024050a08f143023850e08d144024491208f245023052088b0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row283 : ∃ ps, coverPoints 283 ps ⟨1,1⟩ = true := by
  exact ⟨decode 283 71 0x2c04d40af13582b84d80ad13682ac4dc0aa13782a44e00a8138829c4e40a613982944e80a413a828c4ec0a213b82844f00a013c827c4f409e13d82744f809b13e82684fc09913f82605000971408258504094141824c508092142824450c090143823c51008e1448248914090245823452288c0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row285 : ∃ ps, coverPoints 285 ps ⟨1,1⟩ = true := by
  exact ⟨decode 285 72 0x3502c44d60b013602bc4da0ae13702b04de0ab13802a84e20a913902a04e60a713a02984ea0a513b02904ee0a313c02884f20a113d02804f609f13e02784fa09c13f026c4fe09a1400264502098141025c506095142025050a093143024850e091144024051208f145024c916091246023852488d0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row287 : ∃ ps, coverPoints 287 ps ⟨1,1⟩ = true := by
  exact ⟨decode 287 72 0x3582c84d80b113682c04dc0af13782b44e00ac13882ac4e40aa13982a44e80a813a829c4ec0a613b82944f00a413c828c4f40a213d82844f80a013e82784fc09d13f827050009b14082685040991418260508096142825450c094143824c51009214482445140901458250918092246823c52688e0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row289 : ∃ ps, coverPoints 289 ps ⟨1,1⟩ = true := by
  exact ⟨decode 289 73 0xb413602cc4da0b213702c44de0b013802b84e20ad13902b04e60ab13a02a84ea0a913b02a04ee0a713c02984f20a513d02904f60a313e02884fa0a113f027c4fe09e140027450209c141026c50609a142026450a097143025850e09514402505120931450248516091146025491a093247024052888f0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row291 : ∃ ps, coverPoints 291 ps ⟨1,1⟩ = true := by
  exact ⟨decode 291 73 0xb513682d04dc0b313782c84e00b013882bc4e40ae13982b44e80ac13a82ac4ec0aa13b82a44f00a813c829c4f40a613d82944f80a413e828c4fc0a213f828050009f140827850409d141827050809b142826450c098143825c5100961448254514094145824c518092146825891c094247824452a8900, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row293 : ∃ ps, coverPoints 293 ps ⟨1,1⟩ = true := by
  exact ⟨decode 293 74 0xda0b613702d44de0b413802cc4e20b113902c04e60af13a02b84ea0ad13b02b04ee0ab13c02a84f20a913d02a04f60a713e02984fa0a513f02904fe0a314002845020a0141027c50609e142027450a09c143026850e09914402605120971450258516095146025051a093147025c91e095248024852c8910, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row295 : ∃ ps, coverPoints 295 ps ⟨1,1⟩ = true := by
  exact ⟨decode 295 74 0xdc0b713782d84e00b513882d04e40b213982c44e80b013a82bc4ec0ae13b82b44f00ac13c82ac4f40aa13d82a44f80a813e829c4fc0a613f82945000a414082885040a1141828050809f142827850c09d143826c51009a1448264514098145825c518096146825451c0941478260920096248824c52e8920, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row297 : ∃ ps, coverPoints 297 ps ⟨1,1⟩ = true := by
  exact ⟨decode 297 75 0x2e44de0b813802dc4e20b613902d44e60b313a02c84ea0b113b02c04ee0af13c02b84f20ad13d02b04f60ab13e02a84fa0a913f02a04fe0a714002985020a5141028c5060a2142028450a0a0143027c50e09e144027051209b1450268516099146026051a097147025851e095148026492209724902505308930, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row299 : ∃ ps, coverPoints 299 ps ⟨1,1⟩ = true := by
  exact ⟨decode 299 75 0x2e84e00b913882e04e40b713982d84e80b413a82cc4ec0b213b82c44f00b013c82bc4f40ae13d82b44f80ac13e82ac4fc0aa13f82a45000a8140829c5040a614182905080a3142828850c0a1143828051009f144827451409c145826c51809a146826451c098147825c520096148826892409824982545328940, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row301 : ∃ ps, coverPoints 301 ps ⟨1,1⟩ = true := by
  exact ⟨decode 301 76 0x3802ec4e20ba13902e44e60b813a02d84ea0b513b02d04ee0b313c02c84f20b113d02c04f60af13e02b84fa0ad13f02b04fe0ab14002a85020a914102a05060a6142029450a0a4143028c50e0a214402845120a0145027851609d146027051a09b147026851e0991480260522097149026c92609924a02585348950, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row303 : ∃ ps, coverPoints 303 ps ⟨1,1⟩ = true := by
  exact ⟨decode 303 77 0x7105e09c817627305d09d017227505b89d816c27705a89e016827905989e816427b05889f016027d05789f815c27f0568a001582810558a081542830548a1014e2850530a1814a2870520a201462890510a2814228b04f8a3013c28d04e8a3813828f04d8a4015a69a1488264524098149827092809a24a825c5368960, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row305 : ∃ ps, coverPoints 305 ps ⟨1,1⟩ = true := by
  exact ⟨decode 305 77 0xbe13902f44e60bc13a02ec4ea0ba13b02e04ee0b713c02d84f20b513d02d04f60b313e02c84fa0b113f02c04fe0af14002b85020ad14102b05060ab14202a850a0a8143029c50e0a614402945120a4145028c5160a2146028051a09f147027851e09d14802705220a4249026852609914a027492a09b24b02605388970, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row307 : ∃ ps, coverPoints 307 ps ⟨1,1⟩ = true := by
  exact ⟨decode 307 77 0xbf13982f84e80bd13a82f04ec0bb13b82e44f00b813c82dc4f40b613d82d44f80b413e82cc4fc0b213f82c45000b014082bc5040ae14182b45080ac14282ac50c0a914382a05100a714482985140a514582905180a3146828451c0a0147827c52009e14882745240a5249826c52809a14a827892c09c24b826453a8980, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row309 : ∃ ps, coverPoints 309 ps ⟨1,1⟩ = true := by
  exact ⟨decode 309 78 0xe60c013a02fc4ea0be13b02f44ee0bb13c02e84f20b913d02e04f60b713e02d84fa0b513f02d04fe0b314002c85020b114102c05060af14202b850a0ad14302b050e0aa14402a45120a8145029c5160a6146029451a0a4147028851e0a1148028052209f14902a49260a624a027052a09b14b027c92e09d24c026853c8990, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row311 : ∃ ps, coverPoints 311 ps ⟨1,1⟩ = true := by
  exact ⟨decode 311 78 0xe80c113a83004ec0bf13b82f84f00bc13c82ec4f40ba13d82e44f80b813e82dc4fc0b613f82d45000b414082cc5040b214182c45080b014282bc50c0ae14382b45100ab14482a85140a914582a05180a7146829851c0a5147828c5200a214882845240a014982a89280a724a827452c09c14b828093009e24c826c53e89a0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row313 : ∃ ps, coverPoints 313 ps ⟨1,1⟩ = true := by
  exact ⟨decode 313 79 0x30c4ea0c213b03044ee0c013c02fc4f20bd13d02f04f60bb13e02e84fa0b913f02e04fe0b714002d85020b514102d05060b314202c850a0b114302c050e0af14402b85120ac14502ac5160aa14602a451a0a8147029c51e0a514802905220a314902885260a114a02ac92a0a824b027852e09d14c028493209f24d027054089b0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row315 : ∃ ps, coverPoints 315 ps ⟨1,1⟩ = true := by
  exact ⟨decode 315 79 0x3104ec0c313b83084f00c113c83004f40be13d82f44f80bc13e82ec4fc0ba13f82e45000b814082dc5040b614182d45080b414282cc50c0b214382c45100b014482b85140ad14582b05180ab14682a851c0a914782a05200a614882945240a4149828c5280a214a82b092c0a924b827c53009e14c82889340a024d827454289c0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row317 : ∃ ps, coverPoints 317 ps ⟨1,1⟩ = true := by
  exact ⟨decode 317 80 0x3b03144ee0c413c030c4f20c213d03004f60bf13e02f84fa0bd13f02f04fe0bb14002e85020b914102e05060b714202d850a0b514302d050e0b314402c85120b114502bc5160ae14602b451a0ac14702ac51e0aa14802a45220a714902985260a514a029052a0a314b02b492e0aa24c028053209f14d028c9360a124e027854489d0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row319 : ∃ ps, coverPoints 319 ps ⟨1,1⟩ = true := by
  exact ⟨decode 319 80 0x3b83184f00c513c83104f40c313d83044f80c013e82fc4fc0be13f82f45000bc14082ec5040ba14182e45080b814282dc50c0b614382d45100b414482cc5140b214582c05180af14682b851c0ad14782b05200ab14882a85240a8149829c5280a614a829452c0a414b82b89300ab24c82845340a014d82909380a224e827c54689e0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row321 : ∃ ps, coverPoints 321 ps ⟨1,1⟩ = true := by
  exact ⟨decode 321 81 0xc813c031c4f20c613d03144f60c413e03084fa0c113f03004fe0bf14002f85020bd14102f05060bb14202e850a0b914302e050e0b714402d85120b514502d05160b314602c451a0b014702bc51e0ae14802b45220ac14902ac5260a914a02a052a0a714b029852e0a514c02b89320ac24d02885360a114e029493a0a324f028054889f0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row323 : ∃ ps, coverPoints 323 ps ⟨1,1⟩ = true := by
  exact ⟨decode 323 81 0xc913c83204f40c713d83184f80c513e830c4fc0c213f83045000c014082fc5040be14182f45080bc14282ec50c0ba14382e45100b814482dc5140b614582d45180b414682c851c0b114782c05200af14882b85240ad14982b05280aa14a82a452c0a814b829c5300b324c82bc9340ad24d828c5380a214e829893c0a424f828454a8a00, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row325 : ∃ ps, coverPoints 325 ps ⟨1,1⟩ = true := by
  exact ⟨decode 325 83 0x1e419427a06489ec19027c06389f418a27e06209fc1862800610a041822820600a0c17e28405f0a1417a28605e0a1c17628805d0a2417228a05c0a2c16e28c05b0a3416a28e0598a3c1642900588a441602920578a4c15c2940568a541562960550a5c1522980540a6416849a058126c15c49c0599a9053a0a314f029c93e0a5250028854c8a10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row327 : ∃ ps, coverPoints 327 ps ⟨1,1⟩ = true := by
  exact ⟨decode 327 83 0x1e819627b06509f019227d06409f818c27f0628a001882810618a081842830608a1018028505f8a1817c28705e8a2017828905d8a2817428b05c8a3017028d05b8a3816c28f05a0a401662910590a481622930580a5015e2950570a581582970558a601542990548a6816a49b058927016e69d05a1a9453c0a414f82a09400a6250828c54e8a20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row329 : ∃ ps, coverPoints 329 ps ⟨1,1⟩ = true := by
  exact ⟨decode 329 84 0x6689ec19827c06589f419427e06489fc18e2800630a0418a2820620a0c1862840610a141822860600a1c17e28805f0a2417a28a05e0a2c17628c05d0a3417228e05c0a3c16e29005a8a441682920598a4c1642940588a541602960578a5c15a2980560a6415629a0550a6c16c49c059127417069e05e229853e0a515002a49420a725102905508a30, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row331 : ∃ ps, coverPoints 331 ps ⟨1,1⟩ = true := by
  exact ⟨decode 331 83 0x3384f80cd13e83304fc0cb13f83285000c8140831c5040c614183145080c4142830c50c0c214383045100c014482fc5140be14582f45180bc14682ec51c0ba14782e45200b714882d85240b514982d05280b314a82c852c0b114b82c05300ae14c82b45340ac14d82ac5380b624e82cc93c0b024f82b89400a615082a89440a825182945528a40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row333 : ∃ ps, coverPoints 333 ps ⟨1,1⟩ = true := by
  exact ⟨decode 333 84 0x3e033c4fa0ce13f03344fe0cc14003285020c914103205060c7142031850a0c5143031050e0c314403085120c114503005160bf14602f851a0bd14702f051e0bb14802e85220b814902dc5260b614a02d452a0b414b02cc52e0b214c02c05320af14d02b85360ad14e02b053a0b724f02d093e0b125002bc9420a715102ac9460a925202985548a50, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row335 : ∃ ps, coverPoints 335 ps ⟨1,1⟩ = true := by
  exact ⟨decode 335 84 0x3e83404fc0cf13f83385000cd140832c5040ca14183245080c8142831c50c0c614383145100c4144830c5140c214583045180c014682fc51c0be14782f45200bc14882ec5240b914982e05280b714a82d852c0b514b82d05300b314c82c45340b014d82bc5380ae14e82b453c0b824f82d49400b225082c09440a815182b09480aa252829c5568a60, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row337 : ∃ ps, coverPoints 337 ps ⟨1,1⟩ = true := by
  exact ⟨decode 337 87 0x3484fc0d113f83405000cf14083385040cc141832c5080ca142832450c0c8143831c5100c614483145140c4145830c5180c2146830451c0c014782fc5200be14882f45240bc14982e85280b914a82e052c0b714b82d85300b514c82d05340b214d82c45380b014e82bc53c0ae14f82e49400ab1601a841664a2058928c1522a405d2ab494a0ab25302a05588a70, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row339 : ∃ ps, coverPoints 339 ps ⟨1,1⟩ = true := by
  exact ⟨decode 339 85 0xd313f83485000d114083405040cf14183345080cc142832c50c0ca14383245100c8144831c5140c614583145180c4146830c51c0c214783045200c014882fc5240be14982f45280bb14a82e852c0b914b82e05300b714c82d85340b514d82cc5380b214e82c453c0b014f82bc5400ba25082b05440b425182c89480aa15282c8d4c0ac25382a455a8a80, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row341 : ∃ ps, coverPoints 341 ps ⟨1,1⟩ = true := by
  exact ⟨decode 341 86 0xfe0d4140034c5020d214103445060d0142033850a0cd143033050e0cb14403285120c914503205160c7146031851a0c5147031051e0c314803085220c114903005260bf14a02f852a0bc14b02ec52e0ba14c02e45320b814d02dc5360b614e02d053a0b314f02c853e0b115002c05420ae15102b45460b525202cc94a0ab15302ccd4e0ad25402a855c8a90, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row343 : ∃ ps, coverPoints 343 ps ⟨1,1⟩ = true := by
  exact ⟨decode 343 86 0x1000d514083505040d314183485080d0142833c50c0ce14383345100cc144832c5140ca14583245180c8146831c51c0c614783145200c4148830c5240c214983045280c014a82fc52c0bd14b82f05300bb14c82e85340b914d82e05380b714e82d453c0b414f82cc5400b215082c45440af15182b85480b625282d094c0ac15382d0d500ae25482ac55e8aa0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row345 : ∃ ps, coverPoints 345 ps ⟨1,1⟩ = true := by
  exact ⟨decode 345 87 0x35c5020d614103545060d4142034c50a0d1143034050e0cf14403385120cd14503305160cb146032851a0c9147032051e0c714803185220c514903105260c314a030852a0c114b02fc52e0be14c02f45320bc14d02ec5360ba14e02e453a0b814f02d853e0b515002d05420b315103049460b015202bc54a0b725302d494e0ad15402d4d520af25502b05608ab0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row347 : ∃ ps, coverPoints 347 ps ⟨1,1⟩ = true := by
  exact ⟨decode 347 87 0x3605040d714183585080d5142835050c0d214383445100d0144833c5140ce14583345180cc146832c51c0ca14783245200c8148831c5240c614983145280c414a830c52c0c214b83005300bf14c82f85340bd14d82f05380bb14e82e853c0b914f82dc5400b615082d45440b415183089480b115282c054c0b825382d89500ae15482d8d540b025582b45628ac0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row349 : ∃ ps, coverPoints 349 ps ⟨1,1⟩ = true := by
  exact ⟨decode 349 88 0x4103645060d8142035c50a0d6143035450e0d314403485120d114503405160cf146033851a0cd147033051e0cb14803285220c914903205260c714a031852a0c514b031052e0c314c03045320c014d02fc5360be14e02f453a0bc14f02ec53e0ba15002e05420b715102d85460b5152030894a0b215302c454e0b925402dc9520af15502dcd560b125602b85648ad0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row351 : ∃ ps, coverPoints 351 ps ⟨1,1⟩ = true := by
  exact ⟨decode 351 88 0x4183685080d9142836050c0d714383545100d4144834c5140d214583445180d0146833c51c0ce14783345200cc148832c5240ca14983245280c814a831c52c0c614b83145300c414c83085340c114d83005380bf14e82f853c0bd14f82f05400bb15082e45440b815182dc5480b6152830c94c0b315382c85500ba25482e09540b015582e0d580b225682bc5668ae0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row353 : ∃ ps, coverPoints 353 ps ⟨1,1⟩ = true := by
  exact ⟨decode 353 89 0xdc142036c50a0da143036450e0d814403585120d514503505160d3146034851a0d1147034051e0cf14803385220cd14903305260cb14a032852a0c914b032052e0c714c03185320c514d030c5360c214e030453a0c014f02fc53e0be15002f45420bb15102e85460b915202e054a0b715302d454e0b415402cc5520bb25502e49560b115602e4d5a0b325702c05688af0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row355 : ∃ ps, coverPoints 355 ps ⟨1,1⟩ = true := by
  exact ⟨decode 355 89 0xdd142837050c0db14383685100d9144835c5140d614583545180d4146834c51c0d214783445200d0148833c5240ce14983345280cc14a832c52c0ca14b83245300c814c831c5340c614d83105380c314e830853c0c114f83005400bf15082f85440bc15182ec5480ba15282e454c0b815382d85500b515482d05540bc25582e89580b215682e8d5c0b425782c456a8b00, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row357 : ∃ ps, coverPoints 357 ps ⟨1,1⟩ = true := by
  exact ⟨decode 357 90 0x10a0de143037450e0dc144036c5120da14503605160d7146035851a0d5147035051e0d314803485220d114903405260cf14a033852a0cd14b033052e0cb14c03285320c914d03205360c714e031453a0c414f030c53e0c215003045420c015102fc5460bd15202f054a0bb15302e854e0b915402dc5520b615502d45560bd25602ec95a0b315702ecd5e0b525802c856c8b10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row359 : ∃ ps, coverPoints 359 ps ⟨1,1⟩ = true := by
  exact ⟨decode 359 90 0x10c0df14383785100dd14483705140da14583645180d8146835c51c0d614783545200d4148834c5240d214983445280d014a833c52c0ce14b83345300cc14c832c5340ca14d83245380c714e831853c0c514f83105400c315083085440c115183005480be15282f454c0bc15382ec5500ba15482e05540b715582d85580be25682f095c0b415782f0d600b625882cc56e8b20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row361 : ∃ ps, coverPoints 361 ps ⟨1,1⟩ = true := by
  exact ⟨decode 361 91 0x38450e0e0144037c5120de14503745160db146036851a0d9147036051e0d714803585220d514903505260d314a034852a0d114b034052e0cf14c03385320cd14d03305360cb14e032853a0c814f031c53e0c615003145420c4151030c5460c2152030454a0bf15302f854e0bd15402f05520bb15502e45560b815602dc55a0bf25702f495e0b515802f4d620b725902d05708b30, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row363 : ∃ ps, coverPoints 363 ps ⟨1,1⟩ = true := by
  exact ⟨decode 363 92 0x710a201c22890700a281be28b06f0a301b828d06d8a381b428f06c8a401b029106b8a481ac29306a8a501a82950698a581a42970688a601a02990678a6819c29b0668a7019829d0658a7819229f0640a8018e2a10630a8818a2a30620a901862a50610a981802a705f8aa017c2a905e8aa81782ab05d0ab01722ad05c0ab816e2c835782f89600b615882f8d640b825982d45728b40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row365 : ∃ ps, coverPoints 365 ps ⟨1,1⟩ = true := by
  exact ⟨decode 365 93 0x880718a241c428a0708a2c1c028c06f8a341ba28e06e0a3c1b629006d0a441b229206c0a4c1ae29406b0a541aa29606a0a5c1a62980690a641a229a0680a6c19e29c0670a7419a29e0660a7c1942a00648a841902a20638a8c18c2a40628a941882a60618a9c1822a80600aa417e2aa05f0aac17a2ac05d8ab41742ae05c8abc1702c935802fc9620b715902fcd660b925a02d85748b50, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row367 : ∃ ps, coverPoints 367 ps ⟨1,1⟩ = true := by
  exact ⟨decode 367 94 0x1120e4145038c5160e2146038451a0df147037851e0dd14803705220db14903685260d914a036052a0d714b035852e0d514c03505320d314d03485360d114e034053a0cf14f033853e0cd150032c5420ca15103245460c8152031c54a0c6153031454e0c415403085520c115503005560bf156033c95a0bc15702ec55e0ba15802e45620c025902e05660c035a02dc5970ba25a82dc5768b60, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row369 : ∃ ps, coverPoints 369 ps ⟨1,1⟩ = true := by
  exact ⟨decode 369 95 0x3985140e514583905180e3146838851c0e0147837c5200de14883745240dc149836c5280da14a836452c0d814b835c5300d614c83545340d414d834c5380d214e834453c0d014f833c5400ce15083305440cb15183285480c9152832054c0c715383185500c5154830c5540c215583045580c0156833c95c0bd15782f05600bb15882e85640c125982e45680c135a82e058ccbb25b02e05788b70, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row371 : ∃ ps, coverPoints 371 ps ⟨1,1⟩ = true := by
  exact ⟨decode 371 95 0x39c5160e6146039451a0e4147038c51e0e114803805220df14903785260dd14a037052a0db14b036852e0d914c03605320d714d03585360d514e035053a0d314f034853e0d115003405420cf15103345460cc152032c54a0ca153032454e0c8154031c5520c615503105560c3156030855a0c1157034095e0be15802f45620bc15902ec5660c225a02e856a0c235b02e458ecbc25b82e457a8b80, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row373 : ∃ ps, coverPoints 373 ps ⟨1,1⟩ = true := by
  exact ⟨decode 373 96 0x4583a05180e7146839851c0e514783905200e214883845240e0149837c5280de14a837452c0dc14b836c5300da14c83645340d814d835c5380d614e835453c0d414f834c5400d215083445440cf15183385480cd152833054c0cb15383285500c915483205540c715583145580c4156830c55c0c215783005600bf15882f85640bd15982f05680c325a82ec56c0c335b82e858aabd25c02e857c8b90, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row375 : ∃ ps, coverPoints 375 ps ⟨1,1⟩ = true := by
  exact ⟨decode 375 96 0x4603a451a0e8147039c51e0e614803945220e314903885260e114a038052a0df14b037852e0dd14c03705320db14d03685360d914e036053a0d714f035853e0d515003505420d315103485460d0152033c54a0ce153033454e0cc154032c5520ca15503245560c7156031855a0c5157031055e0c315803045620c015902fc5660be15a02f456a0cb35b02f056e0c435c02ec58cabe25c82ec57e8ba0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row377 : ∃ ps, coverPoints 377 ps ⟨1,1⟩ = true := by
  exact ⟨decode 377 97 0xeb14683a851c0e914783a05200e714883945240e4149838c5280e214a838452c0e014b837c5300de14c83745340dc14d836c5380da14e836453c0d814f835c5400d615083545440d4151834c5480d1152834054c0cf15383385500cd15483305540cb15583285580c8156831c55c0c615783145600c415883085640c115983005680bf15a82f856c0cc35b82f45700c535c82f058eabf25d02f05808bb0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row379 : ∃ ps, coverPoints 379 ps ⟨1,1⟩ = true := by
  exact ⟨decode 379 97 0xec14703ac51e0ea14803a45220e814903985260e514a039052a0e314b038852e0e114c03805320df14d03785360dd14e037053a0db14f036853e0d915003605420d715103585460d5152035054a0d2153034454e0d0154033c5520ce15503345560cc156032c55a0c9157032055e0c715803185620c5159030c5660c215a030456a0c015b02fc56e0cd35c02f85720c635d02f4590ac025d82f45828bc0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row381 : ∃ ps, coverPoints 381 ps ⟨1,1⟩ = true := by
  exact ⟨decode 381 98 0x11c0ed14783b05200eb14883a85240e9149839c5280e614a839452c0e414b838c5300e214c83845340e014d837c5380de14e837453c0dc14f836c5400da15083645440d8151835c5480d6152835454c0d315383485500d115483405540cf15583385580cd156833055c0ca15783245600c8158831c5640c615983105680c315a830856c0c115b83005700ce35c82fc5740cb45d82f8592ac125e02f85848bd0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row383 : ∃ ps, coverPoints 383 ps ⟨1,1⟩ = true := by
  exact ⟨decode 383 98 0x11e0ee14803b45220ec14903ac5260ea14a03a052a0e714b039852e0e514c03905320e314d03885360e114e038053a0df14f037853e0dd15003705420db15103685460d9152036054a0d7153035854e0d4154034c5520d215503445560d0156033c55a0ce157033455e0cb15803285620c915903205660c715a031456a0c415b030c56e0c215c03045720cf35d03005760cc45e02fc594ac225e82fc5868be0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row385 : ∃ ps, coverPoints 385 ps ⟨1,1⟩ = true := by
  exact ⟨decode 385 99 0x3c05200ef14883b85240ed14983b05280ea14a83a452c0e814b839c5300e614c83945340e414d838c5380e214e838453c0e014f837c5400de15083745440dc151836c5480da152836454c0d8153835c5500d515483505540d315583485580d1156834055c0cf15783385600cc158832c5640ca15983245680c815a831856c0c515b83105700c315c83085740d745d83045780cd45e8300596ac325f03005888bf0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row387 : ∃ ps, coverPoints 387 ps ⟨1,1⟩ = true := by
  exact ⟨decode 387 99 0x3c45220f014903bc5260ee14a03b452a0eb14b03a852e0e914c03a05320e714d03985360e514e039053a0e314f038853e0e115003805420df15103785460dd152037054a0db153036854e0d9154035c5520d615503545560d4156034c55a0d2157034455e0d0158033c5620cd15903305660cb15a032856a0c915b031c56e0c615c03145720c415d030c5760d035e030857a0ce45f0304598ac425f830458a8c00, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row389 : ∃ ps, coverPoints 389 ps ⟨1,1⟩ = true := by
  exact ⟨decode 389 100 0x4883c85240f114983c05280ef14a83b852c0ec14b83ac5300ea14c83a45340e814d839c5380e614e839453c0e414f838c5400e215083845440e0151837c5480de152837454c0dc153836c5500da15483605540d715583585580d5156835055c0d315783485600d115883405640ce15983345680cc15a832c56c0ca15b83205700c715c83185740c515d83105780d135e830c57c0cf45f83085ab0c5260030858c8c10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row391 : ∃ ps, coverPoints 391 ps ⟨1,1⟩ = true := by
  exact ⟨decode 391 99 0x2481e62930790a501e22950780a581de2970768a601d82990758a681d429b0748a701d029d0738a781cc29f0728a801c82a10718a881c42a30708a901c02a506f8a981bc2a706e8aa01b82a906d8aa81b22ab06c0ab01ae2ad06b0ab81aa2af06a0ac01a62b10690ac81a22b30678ad019c2b50668ad81982b70658ae01922b90640ae818e2bb0630af018a2bd0691af81882bf06823001862cb460830c58e8c20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row393 : ∃ ps, coverPoints 393 ps ⟨1,1⟩ = true := by
  exact ⟨decode 393 100 0x7a8a4c1e82940798a541e42960788a5c1de2980770a641da29a0760a6c1d629c0750a741d229e0740a7c1ce2a00730a841ca2a20720a8c1c62a40710a941c22a60700a9c1be2a806f0aa41ba2aa06e0aac1b42ac06c8ab41b02ae06b8abc1ac2b006a8ac41a82b20698acc1a42b40680ad419e2b60670adc19a2b806f12e41942ba0648aec1902bc0638af418c2be0699afc18a2c0068a3041882cc46103105908c30, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row395 : ∃ ps, coverPoints 395 ps ⟨1,1⟩ = true := by
  exact ⟨decode 395 100 0x7b0a501ea29507a0a581e62970790a601e02990778a681dc29b0768a701d829d0758a781d429f0748a801d02a10738a881cc2a30728a901c82a50718a981c42a70708aa01c02a906f8aa81bc2ab06e8ab01b62ad06d0ab81b22af06c0ac01ae2b106b0ac81aa2b306a0ad01a42b50688ad81a02b70678ae019c2b90660ae81962bb0650af01922bd0640af818e2bf06a1b0018c2c106b2b0818a2cd46183145928c40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row397 : ∃ ps, coverPoints 397 ps ⟨1,1⟩ = true := by
  exact ⟨decode 397 101 0x9407b8a541ec29607a8a5c1e82980798a641e229a0780a6c1de29c0770a741da29e0760a7c1d62a00750a841d22a20740a8c1ce2a40730a941ca2a60720a9c1c62a80710aa41c22aa0700aac1be2ac06f0ab41b82ae06d8abc1b42b006c8ac41b02b206b8acc1ac2b406a8ad41a62b60690adc1a22b80680ae419e2ba0668aec1982bc0658af41942be0648afc1902c006a9b0418e2c206db30c18c2ce46203185948c50, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row399 : ∃ ps, coverPoints 399 ps ⟨1,1⟩ = true := by
  exact ⟨decode 399 101 0x9507c0a581ee29707b0a601ea29907a0a681e429b0788a701e029d0778a781dc29f0768a801d82a10758a881d42a30748a901d02a50738a981cc2a70728aa01c82a90718aa81c42ab0708ab01c02ad06f8ab81ba2af06e0ac01b62b106d0ac81b22b306c0ad01ae2b506b0ad81a82b70698ae01a42b90688ae81a02bb0670af019a2bd0660af81962bf0650b001922c106b1b081902c306bab1018e2cf462831c5968c60, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row401 : ∃ ps, coverPoints 401 ps ⟨1,1⟩ = true := by
  exact ⟨decode 401 102 0x1f429607c8a5c1f029807b8a641ec29a07a0a6c1e629c0790a741e229e0780a7c1de2a00770a841da2a20760a8c1d62a40750a941d22a60740a9c1ce2a80730aa41ca2aa0720aac1c62ac0710ab41c22ae0700abc1bc2b006e8ac41b82b206d8acc1b42b406c8ad41b02b606b8adc1aa2b806a0ae41a62ba0690aec1a22bc0678af419c2be0668afc1982c00658b041942c2068130c1922c406c2b141902d046303205988c70, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row403 : ∃ ps, coverPoints 403 ps ⟨1,1⟩ = true := by
  exact ⟨decode 403 102 0x1f629707d0a601f229907c0a681ee29b07a8a701e829d0798a781e429f0788a801e02a10778a881dc2a30768a901d82a50758a981d42a70748aa01d02a90738aa81cc2ab0728ab01c82ad0718ab81c42af0700ac01be2b106f0ac81ba2b306e0ad01b62b506d0ad81b22b706c0ae01ac2b906a8ae81a82bb0698af01a42bd0680af819e2bf0670b0019a2c10660b081962c306893101942c506aa3181922d1463832459a8c80, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row405 : ∃ ps, coverPoints 405 ps ⟨1,1⟩ = true := by
  exact ⟨decode 405 103 0x25c1f829807d8a641f429a07c8a6c1f029c07b0a741ea29e07a0a7c1e62a00790a841e22a20780a8c1de2a40770a941da2a60760a9c1d62a80750aa41d22aa0740aac1ce2ac0730ab41ca2ae0720abc1c62b00708ac41c02b206f8acc1bc2b406e8ad41b82b606d8adc1b42b806c8ae41ae2ba06b0aec1aa2bc06a0af41a62be0688afc1a02c00678b0419c2c20668b0c1982c406913141962c606b231c1942d2464032859c8c90, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row407 : ∃ ps, coverPoints 407 ps ⟨1,1⟩ = true := by
  exact ⟨decode 407 103 0x2601fa29907e0a681f629b07d0a701f229d07b8a781ec29f07a8a801e82a10798a881e42a30788a901e02a50778a981dc2a70768aa01d82a90758aa81d42ab0748ab01d02ad0738ab81cc2af0728ac01c82b10710ac81c22b30700ad01be2b506f0ad81ba2b706e0ae01b62b906d0ae81b02bb06b8af01ac2bd06a8af81a82bf0690b001a22c10680b0819e2c30670b1019a2c506993181982c706ba3201962d3464832c59e8ca0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row409 : ∃ ps, coverPoints 409 ps ⟨1,1⟩ = true := by
  exact ⟨decode 409 104 0x7f8a641fc29a07e8a6c1f829c07d8a741f429e07c0a7c1ee2a007b0a841ea2a207a0a8c1e62a40790a941e22a60780a9c1de2a80770aa41da2aa0760aac1d62ac0750ab41d22ae0740abc1ce2b00730ac41ca2b20718acc1c42b40708ad41c02b606f8adc1bc2b806e8ae41b82ba06d8aec1b22bc06c0af41ae2be06b0afc1aa2c00698b041a42c20688b0c1a02c40678b1419c2c606a131c19a2c806c23241982d446503305a08cb0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row411 : ∃ ps, coverPoints 411 ps ⟨1,1⟩ = true := by
  exact ⟨decode 411 104 0x800a681fe29b07f0a701fa29d07e0a781f429f07c8a801f02a107b8a881ec2a307a8a901e82a50798a981e42a70788aa01e02a90778aa81dc2ab0768ab01d82ad0758ab81d42af0748ac01d02b10738ac81cc2b30720ad01c62b50710ad81c22b70700ae01be2b906f0ae81ba2bb06e0af01b42bd06c8af81b02bf06b8b001ac2c106a0b081a62c30690b101a22c50680b1819e2c706a932019c2c906ca32819a2d546583345a28cc0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row413 : ∃ ps, coverPoints 413 ps ⟨1,1⟩ = true := by
  exact ⟨decode 413 105 0x9a0808a6c20029c07f8a741fc29e07e8a7c1f62a007d0a841f22a207c0a8c1ee2a407b0a941ea2a607a0a9c1e62a80790aa41e22aa0780aac1de2ac0770ab41da2ae0760abc1d62b00750ac41d22b20740acc1ce2b40728ad41c82b60718adc1c42b80708ae41c02ba06f8aec1bc2bc06e8af41b62be06d0afc1b22c006c0b041ae2c206a8b0c1a82c40698b141a42c60688b1c1a02c806b132419e2ca06d232c19c2d646603385a48cd0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row415 : ∃ ps, coverPoints 415 ps ⟨1,1⟩ = true := by
  exact ⟨decode 415 105 0x9b0810a7020229d0800a781fe29f07f0a801f82a107d8a881f42a307c8a901f02a507b8a981ec2a707a8aa01e82a90798aa81e42ab0788ab01e02ad0778ab81dc2af0768ac01d82b10758ac81d42b30748ad01d02b50730ad81ca2b70720ae01c62b90710ae81c22bb0700af01be2bd06e8af81b82bf06d8b001b42c106c8b081b02c306b0b101aa2c506a0b181a62c70690b201a22c906b93281a02cb06da33019e2d7466833c5a68ce0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row417 : ∃ ps, coverPoints 417 ps ⟨1,1⟩ = true := by
  exact ⟨decode 417 106 0x20829c0818a7420429e0808a7c2002a007f8a841fa2a207e0a8c1f62a407d0a941f22a607c0a9c1ee2a807b0aa41ea2aa07a0aac1e62ac0790ab41e22ae0780abc1de2b00770ac41da2b20760acc1d62b40750ad41d02b60738adc1cc2b80728ae41c82ba0718aec1c42bc0708af41c02be06f0afc1ba2c006e0b041b62c206d0b0c1dc4c406b8b141ac2c606a8b1c1a82c80698b241a42ca06c132c1a22cc06e23341a02d846703405a88cf0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row419 : ∃ ps, coverPoints 419 ps ⟨1,1⟩ = true := by
  exact ⟨decode 419 106 0x20a29d0820a7820629f0810a802022a107f8a881fc2a307e8a901f82a507d8a981f42a707c8aa01f02a907b8aa81ec2ab07a8ab01e82ad0798ab81e42af0788ac01e02b10778ac81dc2b30768ad01d82b50758ad81d22b70740ae01ce2b90730ae81ca2bb0720af01c62bd0710af81c22bf06f8b001bc2c106e8b081b82c306d8b101dc4c506c0b181ae2c706b0b201aa2c906a0b281a62cb06c93301a42cd06ea3381a22d946783445aa8d00, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row421 : ∃ ps, coverPoints 421 ps ⟨1,1⟩ = true := by
  exact ⟨decode 421 107 0x27420c29e0828a7c2082a00818a842042a20800a8c1fe2a407f0a941fa2a607e0a9c1f62a807d0aa41f22aa07c0aac1ee2ac07b0ab41ea2ae07a0abc1e62b00790ac41e22b20780acc1de2b40770ad41da2b60760adc1d42b80748ae41d02ba0738aec1cc2bc0728af41c82be0718afc1c42c00700b041be2c206f0b0c1ba2c406e0b141b42c606c8b1c1b02c806b8b241ac2ca06a8b2c1a82cc06d13341a62ce06f233c1a42da46803485ac8d10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row423 : ∃ ps, coverPoints 423 ps ⟨1,1⟩ = true := by
  exact ⟨decode 423 107 0x27820e29f0830a8020a2a10820a882062a30808a902002a507f8a981fc2a707e8aa01f82a907d8aa81f42ab07c8ab01f02ad07b8ab81ec2af07a8ac01e82b10798ac81e42b30788ad01e02b50778ad81dc2b70768ae01d62b90750ae81d22bb0740af01ce2bd0730af81ca2bf0720b001c62c10708b081c02c306f8b101bc2c506e8b181b62c706d0b201b22c906c0b281ae2cb06b0b301aa2cd06d93381a82cf06fa3401a62db468834c5ae8d20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row425 : ∃ ps, coverPoints 425 ps ⟨1,1⟩ = true := by
  exact ⟨decode 425 108 0x848a7c2102a00838a8420c2a20828a8c2082a40810a942022a60800a9c1fe2a807f0aa41fa2aa07e0aac1f62ac07d0ab41f22ae07c0abc1ee2b007b0ac41ea2b207a0acc1e62b40790ad41e22b60780adc1de2b80770ae41d82ba0758aec1d42bc0748af41d02be0738afc1cc2c00728b041c82c20710b0c1c22c40700b141be2c606f0b1c1b82c806d8b241b42ca06c8b2c1b02cc06b8b341ac2ce06e133c1aa2d006e1b441a82dc46903505b08d30, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row427 : ∃ ps, coverPoints 427 ps ⟨1,1⟩ = true := by
  exact ⟨decode 427 108 0x850a802122a10840a8820e2a30830a902082a50818a982042a70808aa02002a907f8aa81fc2ab07e8ab01f82ad07d8ab81f42af07c8ac01f02b107b8ac81ec2b307a8ad01e82b50798ad81e42b70788ae01e02b90778ae81da2bb0760af01d62bd0750af81d22bf0740b001ce2c10730b081ca2c30718b101c42c50708b181c02c706f8b201ba2c906e0b281b62cb06d0b301b22cd06c0b381ae2cf06e93401ac2d106e9b481aa2dd46983545b28d40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row429 : ∃ ps, coverPoints 429 ps ⟨1,1⟩ = true := by
  exact ⟨decode 429 109 0xa00858a842142a20848a8c2102a40838a9420a2a60820a9c2062a80810aa42022aa0800aac1fe2ac07f0ab41fa2ae07e0abc1f62b007d0ac41f22b207c0acc1ee2b407b0ad41ea2b607a0adc1e62b80790ae41e22ba0780aec1dc2bc0768af41d82be0758afc1d42c00748b041d02c20738b0c1cc2c40720b141c62c60710b1c1c22c80700b241bc2ca06e8b2c1b82cc06d8b341b42ce06c8b3c1b02d006f13441ae2d206f1b4c1ac2de46a03585b48d50, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row431 : ∃ ps, coverPoints 431 ps ⟨1,1⟩ = true := by
  exact ⟨decode 431 109 0xa10860a882162a30850a902122a50840a9820c2a70828aa02082a90818aa82042ab0808ab02002ad07f8ab81fc2af07e8ac01f82b107d8ac81f42b307c8ad01f02b507b8ad81ec2b707a8ae01e82b90798ae81e42bb0780af01de2bd0770af81da2bf0760b001d62c10750b081d22c30740b101ce2c50728b181c82c70718b201c42c90708b281be2cb06f0b301ba2cd06e0b381b62cf06d0b401b22d106f93481b02d306f9b501ae2df46a835c5b68d60, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row433 : ∃ ps, coverPoints 433 ps ⟨1,1⟩ = true := by
  exact ⟨decode 433 110 0x21c2a20868a8c2182a40858a942142a60848a9c20e2a80830aa420a2aa0820aac2062ac0810ab42022ae0800abc1fe2b007f0ac41fa2b207e0acc1f62b407d0ad41f22b607c0adc1ee2b807b0ae41ea2ba07a0aec1e62bc0788af41e02be0778afc1dc2c00768b041d82c20758b0c1d42c40748b141d02c60730b1c1ca2c80720b241c62ca0710b2c1c02cc06f8b341bc2ce06e8b3c1b82d006d8b441b42d2070134c1b22d40701b541b02e046b03605b88d70, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row435 : ∃ ps, coverPoints 435 ps ⟨1,1⟩ = true := by
  exact ⟨decode 435 110 0x21e2a30870a9021a2a50860a982162a70848aa02102a90838aa820c2ab0828ab02082ad0818ab82042af0808ac02002b107f8ac81fc2b307e8ad01f82b507d8ad81f42b707c8ae01f02b907b8ae81ec2bb07a8af01e82bd0790af81e22bf0780b001de2c10770b081da2c30760b101d62c50750b181d02c70738b201cc2c90728b281c82cb0718b301c22cd0700b381be2cf06f0b401ba2d106e0b481b62d307093501b42d50709b581b22e146b83645ba8d80, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row437 : ∃ ps, coverPoints 437 ps ⟨1,1⟩ = true := by
  exact ⟨decode 437 111 0x28c2202a40878a9421c2a60868a9c2182a80850aa42122aa0840aac20e2ac0830ab420a2ae0820abc2062b00810ac42022b20800acc1fe2b407f0ad41fa2b607e0adc1f62b807d0ae41f22ba07c0aec1ee2bc07b0af41ea2be0798afc1e42c00788b041e02c20778b0c1dc2c40768b141d82c60758b1c1d22c80740b241ce2ca0730b2c1ca2cc0720b341c42ce0708b3c1c02d006f8b441bc2d206e8b4c1b82d407113541b62d60711b5c1b42e246c03685bc8d90, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row439 : ∃ ps, coverPoints 439 ps ⟨1,1⟩ = true := by
  exact ⟨decode 439 111 0x2902222a50880a9821e2a70870aa021a2a90858aa82142ab0848ab02102ad0838ab820c2af0828ac02082b10818ac82042b30808ad02002b507f8ad81fc2b707e8ae01f82b907d8ae81f42bb07c8af01f02bd07b8af81ec2bf07a0b001e62c10790b081e22c30780b101de2c50770b181da2c70760b201d42c90748b281d02cb0738b301cc2cd0728b381c62cf0710b401c22d10700b481be2d306f0b501ba2d507193581b82d70719b601b62e346c836c5be8da0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row441 : ∃ ps, coverPoints 441 ps ⟨1,1⟩ = true := by
  exact ⟨decode 441 112 0x898a942242a60888a9c2202a80878aa421c2aa0860aac2162ac0850ab42122ae0840abc20e2b00830ac420a2b20820acc2062b40810ad42022b60800adc1fe2b807f0ae41fa2ba07e0aec1f62bc07d0af41f22be07c0afc1ee2c007a8b041e82c20798b0c1e42c40788b141e02c60778b1c1dc2c80768b241d62ca0750b2c1d22cc0740b341ce2ce0730b3c1c82d00718b441c42d20708b4c1c02d406f8b541bc2d6072135c1ba2d80721b641b82e446d03705c08db0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row443 : ∃ ps, coverPoints 443 ps ⟨1,1⟩ = true := by
  exact ⟨decode 443 112 0x8a0a982262a70890aa02222a90880aa821e2ab0868ab02182ad0858ab82142af0848ac02102b10838ac820c2b30828ad02082b50818ad82042b70808ae02002b907f8ae81fc2bb07e8af01f82bd07d8af81f42bf07c8b001f02c107b0b081ea2c307a0b101e62c50790b181e22c70780b201de2c90770b281d82cb0758b301d42cd0748b381d02cf0738b401ca2d10720b481c62d30710b501c22d50700b581be2d707293601bc2d90729b681ba2e546d83745c28dc0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row445 : ∃ ps, coverPoints 445 ps ⟨1,1⟩ = true := by
  exact ⟨decode 445 113 0xa608a8a9c2282a80898aa42242aa0888aac21e2ac0870ab421a2ae0860abc2162b00850ac42122b20840acc20e2b40830ad420a2b60820adc2062b80810ae42022ba0800aec1fe2bc07f0af41fa2be07e0afc1f62c007d0b041f02c207b8b0c1ec2c407a8b141e82c60798b1c1e42c80788b241e02ca0778b2c1da2cc0760b341d62ce0750b3c1d22d00738b441cc2d20728b4c1c82d40718b541c42d60708b5c1c02d807313641be2da0731b6c1bc2e646e03785c48dd0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row447 : ∃ ps, coverPoints 447 ps ⟨1,1⟩ = true := by
  exact ⟨decode 447 113 0xa708b0aa022a2a908a0aa82262ab0890ab02202ad0878ab821c2af0868ac02182b10858ac82142b30848ad02102b50838ad820c2b70828ae02082b90818ae82042bb0808af02002bd07f8af81fc2bf07e8b001f82c107d8b081f22c307c0b101ee2c507b0b181ea2c707a0b201e62c90790b281e22cb0780b301dc2cd0768b381d82cf0758b401d42d10740b481ce2d30730b501ca2d50720b581c62d70710b601c22d907393681c02db0739b701be2e746e837c5c68de0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row449 : ∃ ps, coverPoints 449 ps ⟨1,1⟩ = true := by
  exact ⟨decode 449 114 0x2302a808b8aa422c2aa08a8aac2282ac0898ab42222ae0880abc21e2b00870ac421a2b20860acc2162b40850ad42122b60840adc20e2b80830ae420a2ba0820aec2062bc0810af42022be0800afc1fe2c007f0b041fa2c207e0b0c1f42c407c8b141f02c607b8b1c1ec2c807a8b241e82ca0798b2c1e42cc0788b341de2ce0770b3c1da2d00760b441d62d20748b4c1d02d40738b541cc2d60728b5c1c82d80718b641c42da074136c1c22dc0741b741c02e846f03805c88df0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row451 : ∃ ps, coverPoints 451 ps ⟨1,1⟩ = true := by
  exact ⟨decode 451 115 0x464552118155045c556116156045455a114157044855e111158044056210f159043856610d15a043056a10b15b042856e10915c042057210715d041857610515e041057a10315f040857e10116004005820ff16103f85860fd16203ec58a0fa16303e458e0f816403dc5920f616503d45960f416603cc59a0f216703c059e0ef16803b85a20ed16903b05a60ea16a03a45aa0e816b039c5ae0e616c03945b20e416d038c5b60e926e03e55c42dd0749b781c22e946f83845ca8e00, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row453 : ∃ ps, coverPoints 453 ps ⟨1,1⟩ = true := by
  exact ⟨decode 453 116 0x5484685541191558460558117156845855c114157844c5601121588444564110159843c56810e15a843456c10c15b842c57010a15c842457410815d841c57810615e841457c10415f840c580102160840458410016183fc5880fe16283f058c0fb16383e85900f916483e05940f716583d85980f516683d059c0f316783c45a00f016883bc5a40ee16983b45a80eb16a83a85ac0e916b83a05b00e716c83985b40e516d83905b80ea26e83d11c62de0751b7c1c42ea47003885cc8e10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row455 : ∃ ps, coverPoints 455 ps ⟨1,1⟩ = true := by
  exact ⟨decode 455 117 0xaa08d8aac2342ac08c8ab42302ae08b8abc22a2b008a0ac42262b20890acc2222b40880ad421e2b60870adc21a2b80860ae42162ba0850aec2122bc0840af420e2be0830afc20a2c00820b042062c20810b0c2022c40800b141fe2c607e8b1c1f82c807d8b241f42ca07c8b2c1f02cc07b8b341ec2ce07a8b3c1e82d00790b441e22d20780b4c1de2d40770b541d82d60758b5c1d42d80748b641d02da0738b6c1cc2dc0728b741d64de07aa3905be0eb370038c5f12eb470838c5ce8e20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row457 : ∃ ps, coverPoints 457 ps ⟨1,1⟩ = true := by
  exact ⟨decode 457 118 0x23a2ab08e0ab02362ad08d0ab82322af08c0ac022c2b108a8ac82282b30898ad02242b50888ad82202b70878ae021c2b90868ae82182bb0858af02142bd0848af82102bf0838b0020c2c10828b082082c30818b102042c50808b182002c707f0b201fa2c907e0b281f62cb07d0b301f22cd07c0b381ee2cf07b0b401e82d10798b481e42d30788b501e02d50778b581da2d70760b601d62d90750b681d22db0809ba05b80e716e83985bc0ec26f83d91ca2e00761b841c82f167103905d08e30, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row459 : ∃ ps, coverPoints 459 ps ⟨1,1⟩ = true := by
  exact ⟨decode 459 117 0x11e156047455a11c157046c55e11a1580464562117159045856611515a045056a11315b044856e11115c044057210f15d043857610d15e043057a10b15f042857e10916004205821071610418586105162041058a103163040858e10116403fc5920fe16503f45960fc16603ec59a0fa16703e459e0f816803dc5a20f516903d05a60f316a03c85aa0f116b03c05ae0ee16c03b45b20ec16d03ac5b60ea16e03d49ba0e816f039c5be0ed27003c4dcc2e10769b881ca2f267183945d28e40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row461 : ∃ ps, coverPoints 461 ps ⟨1,1⟩ = true := by
  exact ⟨decode 461 118 0x15811f156847855c11d157847056011b1588464564118159845c56811615a845456c11415b844c57011215c844457411015d843c57810e15e843457c10c15f842c58010a1608424584108161841c588106162841458c104163840c59010116484005940ff16583f85980fd16683f059c0fb16783e85a00f916883e05a40f616983d45a80f416a83cc5ac0f216b83c45b00ef16c83b85b40ed16d83b05b80eb16e83d89bc0e916f83a05c00ee27083c8dce2e20771b8c1cc2f367203985d48e50, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row463 : ∃ ps, coverPoints 463 ps ⟨1,1⟩ = true := by
  exact ⟨decode 463 118 0x15a120157047c55e11e158047456211c159046856611915a046056a11715b045856e11515c045057211315d044857611115e044057a10f15f043857e10d160043058210b1610428586109162042058a107163041858e1051640410592102165040459610016603fc59a0fe16703f459e0fc16803ec5a20fa16903e45a60f716a03d85aa0f516b03d05ae0f316c03c85b20f016d03bc5b60ee16e03b45ba0ec16f03dc9be0ea17003a45c20ef27103ccdd02e30779b901ce2f4672839c5d68e60, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row465 : ∃ ps, coverPoints 465 ps ⟨1,1⟩ = true := by
  exact ⟨decode 465 119 0x48855c121157848056011f158847856411d159846c56811a15a846456c11815b845c57011615c845457411415d844c57811215e844457c11015f843c58010e160843458410c161842c58810a162842458c108163841c59010616484145941031658408598101166840059c0ff16783f85a00fd16883f05a40fb16983e85a80f816a83dc5ac0f616b83d45b00f416c83cc5b40f116d83c05b80ef16e83b85bc0ed16f83e09c00eb17083a85c40f027183d0dd22e40781b941d02f567303a05d88e70, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row467 : ∃ ps, coverPoints 467 ps ⟨1,1⟩ = true := by
  exact ⟨decode 467 119 0x48c55e1221580484562120159047c56611e15a047056a11b15b046856e11915c046057211715d045857611515e045057a11315f044857e111160044058210f161043858610d162043058a10b163042858e10916404205921071650418596104166040c59a102167040459e10016803fc5a20fe16903f45a60fc16a03ec5aa0f916b03e05ae0f716c03d85b20f516d03d05b60f216e03c45ba0f016f03bc5be0fc27003e49c20ec17103ac5c60f127203d4dd42e50789b981d22f877383a45da8e80, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row469 : ∃ ps, coverPoints 469 ps ⟨1,1⟩ = true := by
  exact ⟨decode 469 121 0xaf0920ac02462b10910ac82422b30900ad023c2b508e8ad82382b708d8ae02342b908c8ae82302bb08b8af022c2bd08a8af82282bf0898b002242c10888b082202c30878b1021c2c50868b182182c70858b202142c90848b282102cb0838b3020a2cd0820b382062cf0810b402022d10800b481fe2d307f0b501fa2d507e0b581f42d707c8b601f02d907b8b681ec2db07a8b701e62dd0790b781e22df0780b801fa4e107d13882046ed17183b05c80f227283d8dd62e60791b9c1d42f977403a85dc8e90, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row471 : ∃ ps, coverPoints 471 ps ⟨1,1⟩ = true := by
  exact ⟨decode 471 120 0x580494562124159048c56612215a048456a11f15b047856e11d15c047057211b15d046857611915e046057a11715f045857e11516004505821131610448586111162044058a10f163043858e10d164043059210b1650428596109166042059a106167041459e104168040c5a210216904045a610016a03fc5aa0fe16b03f45ae0fb16c03e85b20f916d03e05b60f716e03d45ba0f416f03cc5be0f217003c45c20fe27103ec9c60f827203b45ca0f327303dcdd82e70799ba01d62f557483ac5de8ea0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row473 : ∃ ps, coverPoints 473 ps ⟨1,1⟩ = true := by
  exact ⟨decode 473 121 0x1271588498564125159849056812315a848856c12015b847c57011e15c847457411c15d846c57811a15e846457c11815f845c5801161608454584114161844c588112162844458c110163843c59010e164843459410c165842c59810a166842459c10716784185a010516884105a410316984085a810116a84005ac0ff16b83f85b00fc16c83ec5b40fa16d83e45b80f816e83d85bc0f516f83d05c00f317083c85c40ff27183f09c80f927283b85cc0f427383e0dda2e807a1ba41d82f657503b05e08eb0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row475 : ∃ ps, coverPoints 475 ps ⟨1,1⟩ = true := by
  exact ⟨decode 475 121 0x128159049c56612615a049456a12415b048c56e12115c048057211f15d047857611d15e047057a11b15f046857e11916004605821171610458586115162045058a113163044858e111164044059210f165043859610d166043059a10b167042459e108168041c5a210616904145a610416a040c5aa10216b04045ae10016c03fc5b20fd16d03f05b60fb16e03e85ba0f916f03dc5be0f617003d45c20f417103cc5c610027203f49ca0fa27303bc5ce0f527403e4ddc2e907a9ba81da2f757583b45e28ec0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row477 : ∃ ps, coverPoints 477 ps ⟨1,1⟩ = true := by
  exact ⟨decode 477 123 0x2c82522b30940ad024e2b50930ad824a2b70920ae02442b90908ae82402bb08f8af023c2bd08e8af82382bf08d8b002342c108c8b082302c308b8b1022c2c508a8b182282c70898b202242c90888b282202cb0878b3021c2cd0868b382182cf0850b402122d10840b4820e2d30830b5020a2d50820b582062d70810b602022d907f8b681fc2db07e8b701f82dd07d8b781f42df07c0b801ee2e107b0b881ea2e307a0b902024e507f13981f64e70780ba01de30347483e8dde2ea07b1bac1dc2f857603b85e48ed0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row479 : ∃ ps, coverPoints 479 ps ⟨1,1⟩ = true := by
  exact ⟨decode 479 123 0x2cc2542b40948ad42502b60938adc24c2b80920ae42462ba0910aec2422bc0900af423e2be08f0afc23a2c008e0b042362c208d0b0c2322c408c0b1422e2c608b0b1c22a2c808a0b242262ca0890b2c2222cc0880b3421e2ce0870b3c21a2d00858b442142d20848b4c2102d40838b5420c2d60828b5c2082d80818b642042da0800b6c1fe2dc07f0b741fa2de07e0b7c1f62e007c8b841f02e207b8b8c1ec2e407a8b942044e607f939c1f84e80788ba41e030447503ecde02eb07b9bb01de2f957683bc5e68ee0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row481 : ∃ ps, coverPoints 481 ps ⟨1,1⟩ = true := by
  exact ⟨decode 481 124 0x960ad02562b50950ad82522b70940ae024e2b90928ae82482bb0918af02442bd0908af82402bf08f8b0023c2c108e8b082382c308d8b102342c508c8b182302c708b8b2022c2c908a8b282282cb0898b302242cd0888b382202cf0878b4021c2d10860b482162d30850b502122d50840b5820e2d70830b6020a2d90820b682062db0808b702002dd07f8b781fc2df07e8b801f82e107d0b881f22e307c0b901ee2e507b0b982044e70859ba01fa4e90790ba81e22fe37583f0de22ec07c1bb41e02fa57703c05e88ef0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row483 : ∃ ps, coverPoints 483 ps ⟨1,1⟩ = true := by
  exact ⟨decode 483 124 0x968ad42582b60958adc2542b80948ae42502ba0930aec24a2bc0920af42462be0910afc2422c00900b0423e2c208f0b0c23a2c408e0b142362c608d0b1c2322c808c0b2422e2ca08b0b2c22a2cc08a0b342262ce0890b3c2222d00880b4421e2d20868b4c2182d40858b542142d60848b5c2102d80838b6420c2da0828b6c2082dc0810b742022de0800b7c1fe2e007f0b841fa2e207d8b8c1f42e407c8b941f02e607b8b9c2064e808013a41fc4ea0798bac1e42ff37603f4de42ed07c9bb81e22fb57783c45ea8f00, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row485 : ∃ ps, coverPoints 485 ps ⟨1,1⟩ = true := by
  exact ⟨decode 485 125 0xb50970ad825a2b70960ae02562b90950ae82522bb0938af024c2bd0928af82482bf0918b002442c10908b082402c308f8b1023c2c508e8b182382c708d8b202342c908c8b282302cb08b8b3022c2cd08a8b382282cf0898b402242d10888b482202d30870b5021a2d50860b582162d70850b602122d90840b6820e2db0830b7020a2dd0818b782042df0808b802002e107f8b881fc2e307e0b901f62e507d0b981f22e708413a02084e908093a81fe4eb07a0bb01e630037683f8de62ee07d1bbc1e42fc57803c85ec8f10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row487 : ∃ ps, coverPoints 487 ps ⟨1,1⟩ = true := by
  exact ⟨decode 487 125 0xb60978adc25c2b80968ae42582ba0958aec2522bc0940af424e2be0930afc24a2c00920b042462c20910b0c2422c40900b1423e2c608f0b1c23a2c808e0b242362ca08d0b2c2322cc08c0b3422e2ce08b0b3c22a2d008a0b442262d20890b4c2222d40878b5421c2d60868b5c2182d80858b642142da0848b6c2102dc0838b7420c2de0820b7c2062e00810b842022e20800b8c1fe2e407e8b941f82e607d8b9c1f42e808493a420a4ea08113ac2004ec07a8bb41e830137703fcde82ef07d9bc01e62fd57883cc5ee8f20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row489 : ∃ ps, coverPoints 489 ps ⟨1,1⟩ = true := by
  exact ⟨decode 489 126 0x2622b70980ae025e2b90970ae825a2bb0960af02542bd0948af82502bf0938b0024c2c10928b082482c30918b102442c50908b182402c708f8b2023c2c908e8b282382cb08d8b302342cd08c8b382302cf08b8b4022c2d108a8b482282d30898b502222d50880b5821e2d70870b6021a2d90860b682162db0850b702122dd0840b7820e2df0828b802082e10818b882042e30808b902002e507f0b981fa2e707e0ba01f62e908513a820c4eb08193b02024ed07b0bb81ea3023778400dea2f007e1bc41e82fe57903d05f08f30, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row491 : ∃ ps, coverPoints 491 ps ⟨1,1⟩ = true := by
  exact ⟨decode 491 126 0x2642b80988ae42602ba0978aec25c2bc0968af42562be0950afc2522c00940b0424e2c20930b0c24a2c40920b142462c60910b1c2422c80900b2423e2ca08f0b2c23a2cc08e0b342362ce08d0b3c2322d008c0b4422e2d208b0b4c22a2d408a0b542242d60888b5c2202d80878b6421c2da0868b6c2182dc0858b742142de0848b7c2102e00830b8420a2e20820b8c2062e40810b942022e607f8b9c1fc2e807e8ba41f82ea08593ac20e4ec08213b42044ee07b8bbc1ec3033780404dec2f107e9bc81ea2ff57983d45f28f40, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row493 : ∃ ps, coverPoints 493 ps ⟨1,1⟩ = true := by
  exact ⟨decode 493 127 0x2e02662b90990ae82622bb0980af025e2bd0970af82582bf0958b002542c10948b082502c30938b1024c2c50928b182482c70918b202442c90908b282402cb08f8b3023c2cd08e8b382382cf08d8b402342d108c8b482302d308b8b5022c2d508a8b582262d70890b602222d90880b6821e2db0870b7021a2dd0860b782162df0850b802122e10838b8820c2e30828b902082e50818b982042e70800ba01fe2e907f0ba81fa2eb08613b02104ed08293b82064ef07c0bc01ee30437884355ee2f207f1bcc1ec30057a03d85f48f50, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row495 : ∃ ps, coverPoints 495 ps ⟨1,1⟩ = true := by
  exact ⟨decode 495 127 0x2e42682ba0998aec2642bc0988af42602be0970afc25a2c00960b042562c20950b0c2522c40940b1424e2c60930b1c24a2c80920b242462ca0910b2c2422cc0900b3423e2ce08f0b3c23a2d008e0b442362d208d0b4c2322d408c0b5422e2d608b0b5c2282d80898b642242da0888b6c2202dc0878b7421c2de0868b7c2182e00858b842142e20840b8c20e2e40830b9420a2e60820b9c2062e80808ba42002ea07f8bac1fc2ec08613b42124ee08313bc2084f007c8bc41f030537904211f02f307f9bd01ee30157a83dc5f68f60, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row497 : ∃ ps, coverPoints 497 ps ⟨1,1⟩ = true := by
  exact ⟨decode 497 128 0x9b0ae826a2bb09a0af02662bd0990af82622bf0978b0025c2c10968b082582c30958b102542c50948b182502c70938b2024c2c90928b282482cb0918b302442cd0908b382402cf08f8b4023c2d108e8b482382d308d8b502342d508c8b582302d708b8b6022a2d908a0b682262db0890b702222dd0880b7821e2df0870b8021a2e10860b882142e30848b902102e50838b9820c2e70828ba02062e90810ba82022eb0800bb01fe2ed08693b82144ef08393c020a4f107d0bc81f230637984251f22f40801bd41f030257b03e06030f70, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row499 : ∃ ps, coverPoints 499 ps ⟨1,1⟩ = true := by
  exact ⟨decode 499 128 0x9b8aec26c2bc09a8af42682be0998afc2642c00980b0425e2c20970b0c25a2c40960b142562c60950b1c2522c80940b2424e2ca0930b2c24a2cc0920b342462ce0910b3c2422d00900b4423e2d208f0b4c23a2d408e0b542362d608d0b5c2322d808c0b6422c2da08a8b6c2282dc0898b742242de0888b7c2202e00878b8421c2e20868b8c2162e40850b942122e60840b9c20e2e80830ba42082ea0818bac2042ec0808bb42002ee08713bc1fa2f008413c420c4f207d8bcc1f430737a04291f42f50809bd81f230357b83e46050f80, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row501 : ∃ ps, coverPoints 501 ps ⟨1,1⟩ = true := by
  exact ⟨decode 501 129 0xbb09c0af026e2bd09b0af826a2bf09a0b002662c10988b082602c30978b1025c2c50968b182582c70958b202542c90948b282502cb0938b3024c2cd0928b382482cf0918b402442d10908b482402d308f8b5023c2d508e8b582382d708d8b602342d908c8b6822e2db08b0b7022a2dd08a0b782262df0890b802222e10880b8821e2e30870b902182e50858b982142e70848ba02102e90838ba820a2eb0820bb02062ed0810bb82022ef08793c01fc2f108493c820e4f307e0bd01f630837a842d1f62f60811bdc1f430457c03e86070f90, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row503 : ∃ ps, coverPoints 503 ps ⟨1,1⟩ = true := by
  exact ⟨decode 503 129 0xbc09c8af42702be09b8afc26c2c009a8b042662c20990b0c2622c40980b1425e2c60970b1c25a2c80960b242562ca0950b2c2522cc0940b3424e2ce0930b3c24a2d00920b442462d20910b4c2422d40900b5423e2d608f0b5c23a2d808e0b642362da08c8b6c2302dc08b8b7422c2de08a8b7c2282e00898b842242e20888b8c2202e40878b9421a2e60860b9c2162e80850ba42122ea0840bac20c2ec0828bb42082ee0818bbc2042f008813c41fe2f208513cc2104f407e8bd41f830937b04311f82f70819be01f630557c83ec6090fa0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row505 : ∃ ps, coverPoints 505 ps ⟨1,1⟩ = true := by
  exact ⟨decode 505 131 0x4ec57a13a15f04e457e13816004dc58213616104d058613316204c858a13116304c058e12f16404b859212d16504b059612b16604a859a12916704a059e12716804985a212516904905a612316a04885aa12116b04805ae11f16c04785b211d16d04705b611a16e04645ba11816f045c5be11617004545c2114171044c5c611217204445ca11017304385ce10d17404305d210b17504285d6109176041c5da10617704145de104178040c5e210117904005e610b27a04249ea0fe17b03f46146f708114495fa2f80821be41f830657d03f060b0fb0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row507 : ∃ ps, coverPoints 507 ps ⟨1,1⟩ = true := by
  exact ⟨decode 507 129 0x13c15f04ec57e13a16004e458213816104dc58613516204d058a13316304c858e13116404c059212f16504b859612d16604b059a12b16704a859e12916804a05a212716904985a612516a04905aa12316b04885ae12116c04805b211f16d04785b611d16e046c5ba11a16f04645be118170045c5c211617104545c6114172044c5ca11217304445ce10f17404385d210d17504305d610b17604285da108177041c5de10617804145e210417904085e610117a04309ea10a27b03fc5ee0fe188a3e02064f90829be81fa30757d83f460d0fc0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row509 : ∃ ps, coverPoints 509 ps ⟨1,1⟩ = true := by
  exact ⟨decode 509 133 0xbe09e8afc2782c009d8b042742c209c8b0c2702c409b0b1426a2c609a0b1c2662c80990b242622ca0980b2c25e2cc0970b3425a2ce0960b3c2562d00950b442522d20940b4c24e2d40930b5424a2d60920b5c2462d80910b642422da0900b6c23e2dc08f0b742382de08d8b7c2342e008c8b842302e208b8b8c22c2e408a8b942282e60898b9c2242e80880ba421e2ea0870bac21a2ec0860bb42162ee0848bbc2102f00838bc420c2f208b93cc2062f40810bd421a4f608a9bdc2002f807f8c491f210427d0408a2af0637d83f860670f87e03f860f0fd0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row511 : ∃ ps, coverPoints 511 ps ⟨1,1⟩ = true := by
  exact ⟨decode 511 131 0x2fc27c2c009e8b042782c209d8b0c2742c409c8b1426e2c609b0b1c26a2c809a0b242662ca0990b2c2622cc0980b3425e2ce0970b3c25a2d00960b442562d20950b4c2522d40940b5424e2d60930b5c24a2d80920b642462da0910b6c2422dc0900b7423e2de08e8b7c2382e008d8b842342e208c8b8c2302e408b8b9422c2e608a8b9c2282e80898ba42222ea0880bac21e2ec0870bb421a2ee0860bbc2142f00848bc42102f20838bcc2304f40820bd42062f608713dc22c6f80808be420031347d04149f610328933f01fe30437e83fc6110fe0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row513 : ∃ ps, coverPoints 513 ps ⟨1,1⟩ = true := by
  exact ⟨decode 513 133 0x14016004fc58213e16104f458613c16204ec58a13916304e058e13716404d859213516504d059613316604c859a13116704c059e12f16804b85a212d16904b05a612b16a04a85aa12916b04a05ae12716c04985b212516d04905b612316e04885ba12116f04805be11e17004745c211c171046c5c611a17204645ca118173045c5ce11617404545d211417504485d611117604405da10f17704385de10d178042c5e210a17904245e610817a04649ea10517b04105ee10318d1be022c6f90810be820231a57d84189f8104287abf420030537f04006130ff0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row515 : ∃ ps, coverPoints 515 ps ⟨1,1⟩ = true := by
  exact ⟨decode 515 131 0x50458214016104fc58613e16204f458a13c16304e858e13916404e059213716504d859613516604d059a13316704c859e13116804c05a212f16904b85a612d16a04b05aa12b16b04a85ae12916c04a05b212716d04985b612516e04905ba12316f04885be121170047c5c211e17104745c611c172046c5ca11a17304645ce118174045c5d211617504545d611317604485da11117704405de10f17804385e210c179042c5e610a17a04245ea11927b04185ee10517c04105f211737d040c5f610217e041c9fa1052882bf820230637f840461f9000, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row517 : ∃ ps, coverPoints 517 ps ⟨1,1⟩ = true := by
  exact ⟨decode 517 132 0x608508584141161850058813f16284f858c13d16384ec59013a16484e459413816584dc59813616684d459c13416784cc5a013216884c45a413016984bc5a812e16a84b45ac12c16b84ac5b012a16c84a45b412816d849c5b812616e84945bc12416f848c5c012117084805c411f17184785c811d17284705cc11b17384685d011917484605d411717584545d8114176844c5dc11217784445e0110178843c5e410d17984305e810b17a84285ec11a27b841c5f010617c84145f411837d84105f810317e84209fc106288abfc20430738004086193010, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row519 : ∃ ps, coverPoints 519 ps ⟨1,1⟩ = true := by
  exact ⟨decode 519 132 0x61050c586142162050458a14016304fc58e13e16404f059213b16504e859613916604e059a13716704d859e13516804d05a213316904c85a613116a04c05aa12f16b04b85ae12d16c04b05b212b16d04a85b612916e04a05ba12716f04985be12517004905c212217104845c6120172047c5ca11e17304745ce11c174046c5d211a17504645d611817604585da11517704505de11317804485e211117904405e610e17a04345ea10c17b042c5ee11b27c04205f210717d04185f610f27e04145fa10417f04249fe1072892c00206308380840c61b3020, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row521 : ∃ ps, coverPoints 521 ps ⟨1,1⟩ = true := by
  exact ⟨decode 521 133 0x1451618510588143162850858c141163850059013e16484f459413c16584ec59813a16684e459c13816784dc5a013616884d45a413416984cc5a813216a84c45ac13016b84bc5b012e16c84b45b412c16d84ac5b812a16e84a45bc12816f849c5c012617084945c412317184885c812117284805cc11f17384785d011d17484705d411b17584685d8119176845c5dc11617784545e0114178844c5e411217984445e810f17a84385ec10d17b84305f011c27c84245f410817d841c5f811027e84185fc10517f8428a00108289ac04208309381041061d3030, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row523 : ∃ ps, coverPoints 523 ps ⟨1,1⟩ = true := by
  exact ⟨decode 523 133 0x146162051458a144163050c58e142164050459213f16504f859613d16604f059a13b16704e859e13916804e05a213716904d85a613516a04d05aa13316b04c85ae13116c04c05b212f16d04b85b612d16e04b05ba12b16f04a85be12917004a05c212717104985c6124172048c5ca12217304845ce120174047c5d211e17504745d611c176046c5da11a17704605de11717804585e211517904505e611317a04445ea11017b043c5ee10e17c04345f210b17d04285f610917e04205fa11127f041c5fe106180042ca0210928a2c0820a30a381841461f3040, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row525 : ∃ ps, coverPoints 525 ps ⟨1,1⟩ = true := by
  exact ⟨decode 525 134 0x188147162851858c1451638510590143164850859414016584fc59813e16684f459c13c16784ec5a013a16884e45a413816984dc5a813616a84d45ac13416b84cc5b013216c84c45b413016d84bc5b812e16e84b45bc12c16f84ac5c012a17084a45c4128171849c5c812517284905cc12317384885d012117484805d411f17584785d811d17684705dc11b17784645e0118178845c5e411617984545e811417a84485ec11117b84405f010f17c84385f410c17d842c5f810a17e84245fc11227f84206001071808430a0410a28e3c0c20c30b3820418616b050, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row527 : ∃ ps, coverPoints 527 ps ⟨1,1⟩ = true := by
  exact ⟨decode 527 134 0x18a148163051c58e1461640514592144165050c596141166050059a13f16704f859e13d16804f05a213b16904e85a613916a04e05aa13716b04d85ae13516c04d05b213316d04c85b613116e04c05ba12f16f04b85be12d17004b05c212b17104a85c612917204a05ca12617304945ce124174048c5d212217504845d6120176047c5da11e17704745de11c17804685e211917904605e611717a04585ea11517b044c5ee11217c04445f211017d043c5f610d17e04305fa10b17f04285fe113280048d2123010840c0821a503085941020e30c382841c618b060, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row529 : ∃ ps, coverPoints 529 ps ⟨1,1⟩ = true := by
  exact ⟨decode 529 135 0x52858c14916385205901471648518594145165850c598142166850459c14016784fc5a013e16884f45a413c16984ec5a813a16a84e45ac13816b84dc5b013616c84d45b413416d84cc5b813216e84c45bc13016f84bc5c012e17084b45c412c17184ac5c812a17284a45cc12717384985d012517484905d412317584885d812117684805dc11f17784785e011d178846c5e411a17984645e811817a845c5ec11617b84505f011317c84485f411117d84405f810e17e84345fc10c17f842c600114280846ce143020848c0c21c504086141421030d383042061ab070, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row531 : ∃ ps, coverPoints 531 ps ⟨1,1⟩ = true := by
  exact ⟨decode 531 135 0x52c58e14a1640524592148165051c596146166051059a143167050859e14116805005a213f16904f85a613d16a04f05aa13b16b04e85ae13916c04e05b213716d04d85b613516e04d05ba13316f04c85be13117004c05c212f17104b85c612d17204b05ca12b17304a85ce128174049c5d212617504945d6124176048c5da12217704845de120178047c5e211e17904705e611b17a04685ea11917b04605ee11717c04545f211417d044c5f611217e04445fa10f17f04385fe10d18004306021152810470e163030850c1021e505086941821230e383842461cb080, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row533 : ∃ ps, coverPoints 533 ps ⟨1,1⟩ = true := by
  exact ⟨decode 533 136 0x63853059014b16485285941491658520598147166851459c144167850c5a014216885045a414016984fc5a813e16a84f45ac13c16b84ec5b013a16c84e45b413816d84dc5b813616e84d45bc13416f84cc5c013217084c45c413017184bc5c812e17284b45cc12c17384a85d012917484a05d412717584985d812517684905dc12317784885e012117884805e411f17984745e811c17a846c5ec11a17b84645f011817c84585f411517d84505f811317e84485fc11017f843c60010e18084346041162818474e183040858c14220506087141c21430f384042861eb090, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row535 : ∃ ps, coverPoints 535 ps ⟨1,1⟩ = true := by
  exact ⟨decode 535 136 0x64053459214c165052c59614a166052459a148167051859e14516805105a214316905085a614116a05005aa13f16b04f85ae13d16c04f05b213b16d04e85b613916e04e05ba13716f04d85be13517004d05c213317104c85c613117204c05ca12f17304b85ce12d17404ac5d212a17504a45d6128176049c5da12617704945de124178048c5e212217904845e612017a04785ea11d17b04705ee11b17c04685f211917d045c5f611617e04545fa11417f044c5fe111180044060210f18104386061172820478e1a3050860c182225070879420216310384842c620b0a0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row537 : ∃ ps, coverPoints 537 ps ⟨1,1⟩ = true := by
  exact ⟨decode 537 137 0x14f164853859414d165853059814b166852859c148167851c5a014616885145a4144169850c5a814216a85045ac14016b84fc5b013e16c84f45b413c16d84ec5b813a16e84e45bc13816f84dc5c013617084d45c413417184cc5c813217284c45cc13017384bc5d012e17484b05d412b17584a85d812917684a05dc12717784985e012517884905e412317984885e812117a847c5ec11e17b84745f011c17c846c5f411a17d84605f811717e84585fc11517f84a0a001121808444604110181843c608118282847ce1c3060868c1c22450808814242183113850430622b0b0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row539 : ∃ ps, coverPoints 539 ps ⟨1,1⟩ = true := by
  exact ⟨decode 539 137 0x150165053c59614e166053459a14c167052c59e14916805205a214716905185a614516a05105aa14316b05085ae14116c05005b213f16d04f85b613d16e04f05ba13b16f04e85be13917004e05c213717104d85c613517204d05ca13317304c85ce13117404c05d212f17504b45d612c17604ac5da12a17704a45de128178049c5e212617904945e612417a048c5ea12117b04805ee11f17c04785f211d17d04705f611b17e04645fa11817f045c5fe11618004a4a021131810448606111182044060a11928304a121e3070870c20226509088942821a3123858434624b0c0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row541 : ∃ ps, coverPoints 541 ps ⟨1,1⟩ = true := by
  exact ⟨decode 541 137 0xca0a88b2c2a02cc0a78b3429c2ce0a68b3c2982d00a50b442922d20a40b4c28e2d40a30b5428a2d60a20b5c2862d80a10b642822da0a00b6c27e2dc09f0b7427a2de09e0b7c2762e009d0b842722e209c0b8c26e2e409b0b9426a2e609a0b9c2662e80990ba42622ea0980bac25c2ec0968bb42582ee0958bbc2542f00948bc42502f20938bcc24c2f40928bd42482f60910bdc2422f80900be423e2fa08f0bec23a2fc08e0bf42342fe08c8bfc23030008b8c0425250208a0c0c2263040890c1422230608d141c2305080878c2422850a089142c21c3133860438626b0d0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row543 : ∃ ps, coverPoints 543 ps ⟨1,1⟩ = true := by
  exact ⟨decode 543 137 0xcb0a90b302a22cd0a80b3829e2cf0a70b4029a2d10a58b482942d30a48b502902d50a38b5828c2d70a28b602882d90a18b682842db0a08b702802dd09f8b7827c2df09e8b802782e109d8b882742e309c8b902702e509b8b9826c2e709a8ba02682e90998ba82642eb0988bb025e2ed0970bb825a2ef0960bc02562f10950bc82522f30940bd024e2f50930bd824a2f70918be02442f90908be82402fb08f8bf023c2fd08e8bf82362ff08d0c0023230108c0c0825450308a8c102283050898c1822430708d94202325090880c2822a50b089943021e314386843c628b0e0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row545 : ∃ ps, coverPoints 545 ps ⟨1,1⟩ = true := by
  exact ⟨decode 545 138 0x2a82cc0a98b342a42ce0a88b3c2a02d00a78b4429c2d20a60b4c2962d40a50b542922d60a40b5c28e2d80a30b6428a2da0a20b6c2862dc0a10b742822de0a00b7c27e2e009f0b8427a2e209e0b8c2762e409d0b942722e609c0b9c26e2e809b0ba426a2ea09a0bac2662ec0990bb42602ee0978bbc25c2f00968bc42582f20958bcc2542f40948bd42502f60938bdc24c2f80920be42462fa0910bec2422fc0900bf423e2fe08f0bfc23830008d8c0423430208c8c0c22e30408b0c1422a30608a0c1c22630808e142423450a0888c2c22c50c08a1434220315387044062ab0f0, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row547 : ∃ ps, coverPoints 547 ps ⟨1,1⟩ = true := by
  exact ⟨decode 547 138 0x2aa2cd0aa0b382a62cf0a90b402a22d10a80b4829c2d30a68b502982d50a58b582942d70a48b602902d90a38b6828c2db0a28b702882dd0a18b782842df0a08b802802e109f8b8827c2e309e8b902782e509d8b982742e709c8ba02702e909b8ba826c2eb09a8bb02682ed0990bb82622ef0980bc025e2f10970bc825a2f30960bd02562f50950bd82522f70940be024e2f90928be82482fb0918bf02442fd0908bf82402ff08f8c0023a30108e0c0823630308d0c1023030508b8c1822c30708a8c2022830908e942823650b0890c3022e50d08a9438222316387844462cb100, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row549 : ∃ ps, coverPoints 549 ps ⟨1,1⟩ = true := by
  exact ⟨decode 549 139 0x3342ac2ce0aa8b3c2a82d00a98b442a42d20a88b4c29e2d40a70b5429a2d60a60b5c2962d80a50b642922da0a40b6c28e2dc0a30b7428a2de0a20b7c2862e00a10b842822e20a00b8c27e2e409f0b9427a2e609e0b9c2762e809d0ba42722ea09c0bac26e2ec09b0bb426a2ee0998bbc2642f00988bc42602f20978bcc25c2f40968bd42582f60958bdc2542f80948be42502fa0930bec24a2fc0920bf42462fe0910bfc2423000900c0423c30208e8c0c23830408d8c1423230608c0c1c22e30808b0c2422a30a08f142c23850c0898c3423050e08b143c224317388044862eb110, by decide +kernel⟩

private lemma certificates (n : ℕ) (hl : 250 < n) (hu : n ≤ 550) (odd : n % 2 = 1) :
    ∃ ps, coverPoints n ps ⟨1,1⟩ = true := by
  have hk : n = 2 * ((n - 251) / 2) + 251 := by omega
  have hq : (n - 251) / 2 < 150 := by omega
  generalize (n - 251) / 2 = k at hk hq
  subst hk
  interval_cases k
  · exact row251
  · exact row253
  · exact row255
  · exact row257
  · exact row259
  · exact row261
  · exact row263
  · exact row265
  · exact row267
  · exact row269
  · exact row271
  · exact row273
  · exact row275
  · exact row277
  · exact row279
  · exact row281
  · exact row283
  · exact row285
  · exact row287
  · exact row289
  · exact row291
  · exact row293
  · exact row295
  · exact row297
  · exact row299
  · exact row301
  · exact row303
  · exact row305
  · exact row307
  · exact row309
  · exact row311
  · exact row313
  · exact row315
  · exact row317
  · exact row319
  · exact row321
  · exact row323
  · exact row325
  · exact row327
  · exact row329
  · exact row331
  · exact row333
  · exact row335
  · exact row337
  · exact row339
  · exact row341
  · exact row343
  · exact row345
  · exact row347
  · exact row349
  · exact row351
  · exact row353
  · exact row355
  · exact row357
  · exact row359
  · exact row361
  · exact row363
  · exact row365
  · exact row367
  · exact row369
  · exact row371
  · exact row373
  · exact row375
  · exact row377
  · exact row379
  · exact row381
  · exact row383
  · exact row385
  · exact row387
  · exact row389
  · exact row391
  · exact row393
  · exact row395
  · exact row397
  · exact row399
  · exact row401
  · exact row403
  · exact row405
  · exact row407
  · exact row409
  · exact row411
  · exact row413
  · exact row415
  · exact row417
  · exact row419
  · exact row421
  · exact row423
  · exact row425
  · exact row427
  · exact row429
  · exact row431
  · exact row433
  · exact row435
  · exact row437
  · exact row439
  · exact row441
  · exact row443
  · exact row445
  · exact row447
  · exact row449
  · exact row451
  · exact row453
  · exact row455
  · exact row457
  · exact row459
  · exact row461
  · exact row463
  · exact row465
  · exact row467
  · exact row469
  · exact row471
  · exact row473
  · exact row475
  · exact row477
  · exact row479
  · exact row481
  · exact row483
  · exact row485
  · exact row487
  · exact row489
  · exact row491
  · exact row493
  · exact row495
  · exact row497
  · exact row499
  · exact row501
  · exact row503
  · exact row505
  · exact row507
  · exact row509
  · exact row511
  · exact row513
  · exact row515
  · exact row517
  · exact row519
  · exact row521
  · exact row523
  · exact row525
  · exact row527
  · exact row529
  · exact row531
  · exact row533
  · exact row535
  · exact row537
  · exact row539
  · exact row541
  · exact row543
  · exact row545
  · exact row547
  · exact row549

theorem finite_slice (n : ℕ) (hl : 250 < n) (hu : n ≤ 550) (odd : n % 2 = 1)
    (u v d : ℤ) (hvu : v < u) (hv : 0 < v) (hcut : 4*u < (n:ℤ)*v) :
    (∑ p ∈ (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), p.1.choose p.2 := by
  obtain ⟨ps,hps⟩ := certificates n hl hu odd
  have hb : 2*mass n u v d ≠ total n :=
    coverPoints_sound valid n (by omega) ps ⟨1,1⟩ u v d (by dsimp [loOk]; omega)
      (by simp; omega) hv.le hcut hps
  have hf : (OMA.S_mse_4815847.entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2) =
      (OMA.S_mse_4815847.entries n).filter (fun p => (-u)*(p.1:ℤ)+(-v)*p.2 ≤ -d-1) := by
    apply Finset.filter_congr
    intro p _
    simp only [neg_mul]
    omega
  rw [hf]
  change mass n (-u) (-v) (-d-1) ≠ mass n u v d
  have hc := complement n u v d
  omega

end OddPascal

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R1_H2_R1.H1 := by
  intro n hn hmax ho a b d _ hb _ _ _ _ hba hq
  have hc : 4*a < (n:ℤ)*b := by
    by_contra! no
    have h := mul_le_mul_of_nonneg_right no (show 0 ≤ (n:ℤ)*b by positivity)
    nlinarith only [h,hq,sq_nonneg a]
  exact OddPascal.finite_slice n hn hmax ho a b d hba hb hc
