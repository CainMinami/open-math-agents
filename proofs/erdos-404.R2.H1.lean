import OMAReductions.R_erdos_404_R2

-- Credit: @qwe75983 with OpenAI Codex
-- Encode the attainable residues by their bits. Each ascending factorial
-- contributes one cyclic shift. Only the starts x with d ∣ x+b are tested.
-- Small blocks let the kernel release the intermediate masks between checks.

namespace OMA.P_erdos_404_R2_H1
open Finset

def full (q : ℕ) : ℕ := (1 <<< q) - 1

def marks (q x : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let a := (x+1).ascFactorial i % q
    let s := marks q x i
    s ||| ((s <<< a) &&& full q) ||| (s >>> (q-a))

theorem sound (q x : ℕ) (hq : 0 < q) (n r : ℕ) (h : (marks q x n).testBit r = true) :
    ∃ s ∈ (range n).powerset, (∑ i ∈ s, (x+1).ascFactorial i) ≡ r [MOD q] := by
  induction n generalizing r with
  | zero =>
    rw [marks, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    subst r
    exact ⟨∅, by simp, by simp; exact Nat.ModEq.refl 0⟩
  | succ n ih =>
    let a := (x+1).ascFactorial n % q
    have put (i : ℕ) (hi : (marks q x n).testBit i = true) (he : a+i ≡ r [MOD q]) :
        ∃ s ∈ (range (n+1)).powerset, (∑ j ∈ s, (x+1).ascFactorial j) ≡ r [MOD q] := by
      obtain ⟨s,hs,hv⟩ := ih i hi
      have inc := mem_powerset.mp hs
      have hn : n ∉ s := fun g => (Nat.lt_irrefl n) (mem_range.mp (inc g))
      refine ⟨insert n s, mem_powerset.mpr ?_, ?_⟩
      · rw [range_add_one]
        exact insert_subset_insert n inc
      · rw [sum_insert hn]
        exact ((Nat.mod_modEq _ q).symm.add hv).trans he
    change ((marks q x n ||| ((marks q x n <<< a) &&& full q) |||
      (marks q x n >>> (q-a))).testBit r) = true at h
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | ⟨⟨le,h⟩,_⟩) | h
    · obtain ⟨s,hs,hv⟩ := ih _ h
      refine ⟨s,mem_powerset.mpr ((mem_powerset.mp hs).trans ?_),hv⟩
      exact range_mono (by omega)
    · exact put _ h (by rw [Nat.add_sub_of_le le])
    · apply put _ h
      have ha : a < q := Nat.mod_lt _ hq
      rw [show a+(q-a+r)=r+q by omega]
      exact Nat.add_mod_right r q

def checks (q b d z : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (marks q (d*(z+n+1)-b) b == full q) && checks q b d z n

def covered (q b d z h : ℕ) : Prop :=
  ∀ i : ℕ, z ≤ i → i < h → marks q (d*(i+1)-b) b = full q

theorem block {q b d z h : ℕ} (hc : checks q b d z (h-z) = true) :
    covered q b d z h := by
  intro i hi hj
  suffices ∀ n : ℕ, i < z+n → checks q b d z n = true → marks q (d*(i+1)-b) b = full q from
    this (h-z) (by omega) hc
  intro n
  induction n with
  | zero => intro g; omega
  | succ n ih =>
    intro hn he
    rw [checks, Bool.and_eq_true, beq_iff_eq] at he
    by_cases e : i = z+n
    · rw [e]; exact he.1
    · exact ih (by omega) he.2

theorem join {q b d z m h : ℕ} (hl : covered q b d z m) (hr : covered q b d m h) :
    covered q b d z h := by
  intro i hi hj
  rcases Nat.lt_or_ge i m with g|g
  · exact hl i hi g
  · exact hr i g hj

theorem solve {q b d c : ℕ} (hb : 0 < b) (hd : b ≤ d) (hq : 0 < q)
    (eq : d*c = q) (hc : covered q b d 0 c) :
    ∀ x ∈ range q, d ∣ x+b →
      ∀ r ∈ range q, ∃ s ∈ (range b).powerset, (∑ i ∈ s, (x+1).ascFactorial i) ≡ r [MOD q] := by
  intro x hx dvd r hr
  obtain ⟨i,e⟩ := dvd
  obtain _ | i := i
  · rw [Nat.mul_zero] at e; omega
  rw [Nat.mul_succ] at e
  have lt := mem_range.mp hx
  have hi : i < c := Nat.lt_of_mul_lt_mul_left (show d*i < d*c by omega)
  have h := hc i (Nat.zero_le i) hi
  rw [Nat.mul_succ, ← e, Nat.add_sub_cancel] at h
  apply sound q x hq b r
  rw [h,full,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact mem_range.mp hr

private theorem part0 : covered 823543 28 2401 0 16 := by
  apply block
  decide +kernel

private theorem part16 : covered 823543 28 2401 16 32 := by
  apply block
  decide +kernel

private theorem part32 : covered 823543 28 2401 32 48 := by
  apply block
  decide +kernel

private theorem part48 : covered 823543 28 2401 48 64 := by
  apply block
  decide +kernel

private theorem part64 : covered 823543 28 2401 64 80 := by
  apply block
  decide +kernel

private theorem part80 : covered 823543 28 2401 80 96 := by
  apply block
  decide +kernel

private theorem part96 : covered 823543 28 2401 96 112 := by
  apply block
  decide +kernel

private theorem part112 : covered 823543 28 2401 112 128 := by
  apply block
  decide +kernel

private theorem part128 : covered 823543 28 2401 128 144 := by
  apply block
  decide +kernel

private theorem part144 : covered 823543 28 2401 144 160 := by
  apply block
  decide +kernel

private theorem part160 : covered 823543 28 2401 160 176 := by
  apply block
  decide +kernel

private theorem part176 : covered 823543 28 2401 176 192 := by
  apply block
  decide +kernel

private theorem part192 : covered 823543 28 2401 192 208 := by
  apply block
  decide +kernel

private theorem part208 : covered 823543 28 2401 208 224 := by
  apply block
  decide +kernel

private theorem part224 : covered 823543 28 2401 224 240 := by
  apply block
  decide +kernel

private theorem part240 : covered 823543 28 2401 240 256 := by
  apply block
  decide +kernel

private theorem part256 : covered 823543 28 2401 256 272 := by
  apply block
  decide +kernel

private theorem part272 : covered 823543 28 2401 272 288 := by
  apply block
  decide +kernel

private theorem part288 : covered 823543 28 2401 288 304 := by
  apply block
  decide +kernel

private theorem part304 : covered 823543 28 2401 304 320 := by
  apply block
  decide +kernel

private theorem part320 : covered 823543 28 2401 320 336 := by
  apply block
  decide +kernel

private theorem part336 : covered 823543 28 2401 336 343 := by
  apply block
  decide +kernel

theorem large : covered 823543 28 2401 0 343 :=
  join part0
    (join part16
    (join part32
    (join part48
    (join part64
    (join part80
    (join part96
    (join part112
    (join part128
    (join part144
    (join part160
    (join part176
    (join part192
    (join part208
    (join part224
    (join part240
    (join part256
    (join part272
    (join part288
    (join part304
    (join part320 (part336)))))))))))))))))))))

theorem main :
    let test := fun (k b q : ℕ) =>
      ∀ x ∈ Finset.range q, 7 ^ k ∣ x + b →
        ∀ r ∈ Finset.range q, ∃ s ∈ (Finset.range b).powerset,
          (∑ i ∈ s, (x + 1).ascFactorial i) ≡ r [MOD q]
    test 1 7 7 ∧ test 2 7 49 ∧ test 3 21 16807 ∧ test 4 28 823543 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact solve (q := 7) (b := 7) (d := 7) (c := 1) (by decide)
      (by decide) (by decide) (by decide) (block (by decide +kernel))
  · exact solve (q := 49) (b := 7) (d := 49) (c := 1) (by decide)
      (by decide) (by decide) (by decide) (block (by decide +kernel))
  · exact solve (q := 16807) (b := 21) (d := 343) (c := 49) (by decide)
      (by decide) (by decide) (by decide) (block (by decide +kernel))
  · exact solve (by decide) (by decide) (by decide) (by decide) large

end OMA.P_erdos_404_R2_H1

theorem OMA.solution : OMA.R_erdos_404_R2.H1 := OMA.P_erdos_404_R2_H1.main
