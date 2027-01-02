import OMAReductions.R_oeis_a226607_R1_H2_R1

open OMA.S_oeis_a226607 OMA.R_oeis_a226607_R1_H2_R1

namespace ParityWords

private def code (w : List Bool) := w.foldr (fun b (v : ℕ × ℕ) =>
  if b then (3*v.1, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)

private def slope (w : List Bool) := (code w).1
private def weight (w : List Bool) := (code w).2
private def gap (w : List Bool) := 2^w.length - slope w
private def common (w : List Bool) := Nat.gcd (weight w) (gap w)

private def raw (b : Bool) (k x : ℕ) : ℕ := if b then 3*x+k else x

private theorem chooseStep {k : ℕ} (ho : k % 2 ≠ 0) (x : ℕ) :
    ∃ b, raw b k x = 2*T k x := by
  unfold T
  split
  · exact ⟨false, by simp only [raw, Bool.false_eq_true, if_false]; omega⟩
  · exact ⟨true, by simp only [raw, if_true]; omega⟩

private theorem forced {k x : ℕ} {b : Bool} (ho : k % 2 ≠ 0)
    (h : raw b k x % 2 = 0) : raw b k x = 2*T k x := by
  unfold T
  cases b <;> simp only [raw, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
    split <;> omega

private theorem oddSlope (w : List Bool) : slope w % 2 = 1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · exact ih
    · change (3*slope w)%2 = 1
      omega

private theorem expand (b : Bool) (w : List Bool) (k x : ℕ) :
    slope (b :: w)*x + weight (b :: w)*k =
      slope w * raw b k x + 2*(weight w*k) := by
  cases b <;> simp only [raw, Bool.false_eq_true, if_false, if_true, slope, weight, code, List.foldr_cons] <;> ring

private theorem encode {k : ℕ} (ho : k % 2 ≠ 0) (x n : ℕ) :
    ∃ w : List Bool, w.length = n ∧
      2^w.length * (T k)^[n] x = slope w * x + weight w * k := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,by simp [slope,weight,code]⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih (T k x)
    obtain ⟨b,hb⟩ := chooseStep ho x
    refine ⟨b :: w, by simp [hw], ?_⟩
    rw [List.length_cons, pow_succ, Function.iterate_succ_apply, expand, hb]
    linear_combination 2*he

private theorem decode {k : ℕ} (ho : k % 2 ≠ 0) (x y : ℕ) (w : List Bool)
    (he : 2^w.length * y = slope w * x + weight w * k) : (T k)^[w.length] x = y := by
  induction w generalizing x with
  | nil => simpa [slope,weight,code] using he.symm
  | cons b w ih =>
    rw [List.length_cons, pow_succ, expand] at he
    have hpar : slope w * raw b k x % 2 = 0 := by
      rw [mul_right_comm] at he
      omega
    rw [Nat.mul_mod, oddSlope, one_mul, Nat.mod_mod] at hpar
    rw [forced ho hpar] at he
    rw [List.length_cons, Function.iterate_succ_apply]
    apply ih
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    linear_combination he

private theorem preserves {k x : ℕ} (ho : k % 2 ≠ 0) (hc : k.Coprime 6)
    (hx : x.Coprime k) (n : ℕ) : ((T k)^[n] x).Coprime k := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨b,hb⟩ := chooseStep ho ((T k)^[n] x)
    have hr : (raw b k ((T k)^[n] x)).Coprime k := by
      cases b
      · exact ih
      · exact Nat.coprime_add_self_left.mpr
          ((Nat.Coprime.of_dvd_left (by decide : 3 ∣ 6) hc.symm).mul_left ih)
    exact Nat.Coprime.of_dvd_left (show T k ((T k)^[n] x) ∣ raw b k ((T k)^[n] x) by
      rw [hb]; exact dvd_mul_left _ _) hr

private theorem recover {k x : ℕ} {w : List Bool} (hk : 0 < k) (hx : 0 < x)
    (hc : x.Coprime k) (hl : 0 < w.length)
    (h : 2^w.length * x = slope w * x + weight w * k) :
    0 < weight w ∧ gap w = k * common w ∧ weight w = x * common w := by
  have hs : slope w ≤ 2^w.length := Nat.le_of_mul_le_mul_right (by omega) hx
  have hodd := oddSlope w
  have heven : 2^w.length % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hl.ne')
  have hd : 0 < gap w := by unfold gap; omega
  have he : gap w * x = weight w * k := by
    unfold gap
    rw [Nat.sub_mul,h,Nat.add_sub_cancel_left]
  have hw : 0 < weight w := by
    have hp := Nat.mul_pos hd hx
    rw [he] at hp
    exact Nat.pos_of_mul_pos_right hp
  obtain ⟨g,hg⟩ := hc.symm.dvd_of_dvd_mul_right
    (show k ∣ gap w*x from he.symm ▸ dvd_mul_left k (weight w))
  have ha : weight w = x*g := by
    apply Nat.eq_of_mul_eq_mul_right hk
    rw [← he,hg]
    ring
  have hg' : common w = g := by
    unfold common
    rw [ha,hg,Nat.gcd_mul_right,hc.gcd_eq_one,one_mul]
  rw [hg']
  exact ⟨hw,hg,ha⟩

end ParityWords

open ParityWords in
theorem OMA.solution : OMA.R_oeis_a226607_R1_H2_R1.H1 := by
  change ∀ k : ℕ, k % 2 ≠ 0 → 0 < k → Nat.Coprime k 6 → ∀ x : ℕ,
    PrimPeriodic k x ↔ ∃ w : List Bool, 0 < weight w ∧
      gap w = k * common w ∧ weight w = x * common w
  intro k ho hk hc x
  constructor
  · rintro ⟨hx,⟨n,hn,hcyc⟩,hprime⟩
    obtain ⟨w,hw,he⟩ := encode ho x n
    rw [hcyc] at he
    exact ⟨w,recover hk hx (hprime 0) (hw.symm ▸ hn) he⟩
  · rintro ⟨w,hw,hd,ha⟩
    have hg : 0 < common w := Nat.gcd_pos_of_pos_left _ hw
    have hgap : 0 < gap w := hd.symm ▸ Nat.mul_pos hk hg
    have hx : 0 < x := Nat.pos_of_mul_pos_right (ha ▸ hw : 0 < x * common w)
    have hcop : x.Coprime k := by
      change Nat.gcd x k = 1
      apply Nat.eq_of_mul_eq_mul_right hg
      rw [one_mul, ← Nat.gcd_mul_right, ← ha, ← hd]
      rfl
    have hl : 0 < w.length := by
      cases w with
      | nil => exact (Nat.lt_irrefl 0 hw).elim
      | cons => simp
    refine ⟨hx,⟨w.length,hl,decode ho x x w ?_⟩,preserves ho hc hcop⟩
    have hle : slope w ≤ 2^w.length := by unfold gap at hgap; omega
    calc
      2^w.length*x = (slope w + gap w)*x := by
        rw [gap,Nat.add_sub_of_le hle]
      _ = slope w*x + weight w*k := by rw [hd,ha]; ring
