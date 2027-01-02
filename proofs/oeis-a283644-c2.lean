import OMAStatements.S_oeis_a283644_c2
open OMA.S_oeis_a283644_c2 PowerSeries

namespace Strip694

-- 2 allows either bit. The fifth entry records only the light cone bound.
def col (a b c d e : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => 2

def ix (x : ℕ) := if x = 0 then 0 else (x-1)%8+1
def dk (k : ℕ) := if k < 8 then k else k%2+8

def table : ℕ → ℕ → ℕ → ℕ
  | 0, 0 => col 0 0 0 0 0
  | 0, 1 => col 1 0 0 0 0
  | 0, 2 => col 1 1 0 0 0
  | 0, 3 => col 1 0 1 0 0
  | 0, 4 => col 1 0 1 1 0
  | 0, 5 => col 1 0 1 0 2
  | 0, 6 => col 1 0 1 0 2
  | 0, 7 => col 1 0 1 1 2
  | 0, 8 => col 1 0 1 2 2
  | 0, 9 => col 1 0 1 2 2
  | 1, 0 => col 0 0 0 0 0
  | 1, 1 => col 1 0 0 0 0
  | 1, 2 => col 0 1 0 0 0
  | 1, 3 => col 0 1 1 0 0
  | 1, 4 => col 0 1 1 1 0
  | 1, 5 => col 0 1 1 0 2
  | 1, 6 => col 0 1 1 2 2
  | 1, 7 => col 0 1 1 2 2
  | 1, 8 => col 0 1 1 2 2
  | 1, 9 => col 0 1 1 2 2
  | 2, 0 => col 0 0 0 0 0
  | 2, 1 => col 1 0 0 0 0
  | 2, 2 => col 1 1 0 0 0
  | 2, 3 => col 1 1 1 0 0
  | 2, 4 => col 1 1 1 1 0
  | 2, 5 => col 1 1 1 0 2
  | 2, 6 => col 1 1 1 2 2
  | 2, 7 => col 1 1 1 2 2
  | 2, 8 => col 1 1 1 2 2
  | 2, 9 => col 1 1 1 2 2
  | 3, 0 => col 0 0 0 0 0
  | 3, 1 => col 1 0 0 0 0
  | 3, 2 => col 0 1 0 0 0
  | 3, 3 => col 0 0 1 0 0
  | 3, 4 => col 1 0 0 1 0
  | 3, 5 => col 1 1 0 1 2
  | 3, 6 => col 1 1 0 2 2
  | 3, 7 => col 1 1 0 2 2
  | 3, 8 => col 1 1 0 2 2
  | 3, 9 => col 1 1 0 2 2
  | 4, 0 => col 0 0 0 0 0
  | 4, 1 => col 1 0 0 0 0
  | 4, 2 => col 1 1 0 0 0
  | 4, 3 => col 1 0 1 0 0
  | 4, 4 => col 0 0 1 1 0
  | 4, 5 => col 1 0 1 1 2
  | 4, 6 => col 0 0 1 1 2
  | 4, 7 => col 1 0 1 1 2
  | 4, 8 => col 0 0 1 1 2
  | 4, 9 => col 1 0 1 1 2
  | 5, 0 => col 0 0 0 0 0
  | 5, 1 => col 1 0 0 0 0
  | 5, 2 => col 0 1 0 0 0
  | 5, 3 => col 0 1 1 0 0
  | 5, 4 => col 0 1 1 1 0
  | 5, 5 => col 0 1 1 1 2
  | 5, 6 => col 0 1 1 1 2
  | 5, 7 => col 0 1 1 1 2
  | 5, 8 => col 0 1 1 1 2
  | 5, 9 => col 0 1 1 1 2
  | 6, 0 => col 0 0 0 0 0
  | 6, 1 => col 1 0 0 0 0
  | 6, 2 => col 1 1 0 0 0
  | 6, 3 => col 1 1 1 0 0
  | 6, 4 => col 1 1 1 1 0
  | 6, 5 => col 1 1 1 1 2
  | 6, 6 => col 1 1 1 1 2
  | 6, 7 => col 1 1 1 1 2
  | 6, 8 => col 1 1 1 1 2
  | 6, 9 => col 1 1 1 1 2
  | 7, 0 => col 0 0 0 0 0
  | 7, 1 => col 1 0 0 0 0
  | 7, 2 => col 0 1 0 0 0
  | 7, 3 => col 0 0 1 0 0
  | 7, 4 => col 1 0 0 1 0
  | 7, 5 => col 1 1 0 0 2
  | 7, 6 => col 1 1 0 2 2
  | 7, 7 => col 1 1 0 2 2
  | 7, 8 => col 1 1 2 2 2
  | 7, 9 => col 1 1 2 2 2
  | 8, 0 => col 0 0 0 0 0
  | 8, 1 => col 1 0 0 0 0
  | 8, 2 => col 1 1 0 0 0
  | 8, 3 => col 1 0 1 0 0
  | 8, 4 => col 0 0 1 1 0
  | 8, 5 => col 1 0 1 0 2
  | 8, 6 => col 0 0 0 2 2
  | 8, 7 => col 1 1 1 2 2
  | 8, 8 => col 1 1 1 2 2
  | 8, 9 => col 1 1 1 2 2
  | _, _ => fun _ => 2

def P (x k y : ℕ) := if y = 4 then (if dk k ≤ 4 then 0 else 2) else table (ix x) (dk k) y

def fits (v : ℕ) (b : Bool) : Prop := v = 2 ∨ v = b.toNat
instance (v : ℕ) (b : Bool) : Decidable (fits v b) := by unfold fits; infer_instance

def safe (a b c d e f : ℕ) : Prop :=
  ∀ u v w z h : Bool, fits a u → fits b v → fits c w → fits d z → fits e h →
    fits f (rule u v w z h)

def cell (L M R N : ℕ → ℕ) (y : ℕ) :=
  safe (M y) (L y) (R y) (M (inward y)) (M (y+1)) (N y)

def valid (L M R N : ℕ → ℕ) :=
  cell L M R N 0 ∧ cell L M R N 1 ∧ cell L M R N 2 ∧ cell L M R N 3

def interior (i d : ℕ) :=
  valid (P i (d+1)) (P (i+1) d) (P (i+2) (d-1)) (P (i+1) (d+1))

def axis (d : ℕ) :=
  valid (P 1 (d-1)) (P 0 d) (P 1 (d-1)) (P 0 (d+1))

private theorem s000000 : safe 0 0 0 0 0 0 := by unfold safe; decide
private theorem s100001 : safe 1 0 0 0 0 1 := by unfold safe; decide
private theorem s000101 : safe 0 0 0 1 0 1 := by unfold safe; decide
private theorem s111111 : safe 1 1 1 1 1 1 := by unfold safe; decide
private theorem s100100 : safe 1 0 0 1 0 0 := by unfold safe; decide
private theorem s011110 : safe 0 1 1 1 1 0 := by unfold safe; decide
private theorem s111011 : safe 1 1 1 0 1 1 := by unfold safe; decide
private theorem s111001 : safe 1 1 1 0 0 1 := by unfold safe; decide
private theorem s011120 : safe 0 1 1 1 2 0 := by unfold safe; decide
private theorem s000121 : safe 0 0 0 1 2 1 := by unfold safe; decide
private theorem s122122 : safe 1 2 2 1 2 2 := by unfold safe; decide
private theorem s111021 : safe 1 1 1 0 2 1 := by unfold safe; decide
private theorem s222122 : safe 2 2 2 1 2 2 := by unfold safe; decide
private theorem s010001 : safe 0 1 0 0 0 1 := by unfold safe; decide
private theorem s110000 : safe 1 1 0 0 0 0 := by unfold safe; decide
private theorem s010101 : safe 0 1 0 1 0 1 := by unfold safe; decide
private theorem s101011 : safe 1 0 1 0 1 1 := by unfold safe; decide
private theorem s110101 : safe 1 1 0 1 0 1 := by unfold safe; decide
private theorem s111101 : safe 1 1 1 1 0 1 := by unfold safe; decide
private theorem s001122 : safe 0 0 1 1 2 2 := by unfold safe; decide
private theorem s111121 : safe 1 1 1 1 2 1 := by unfold safe; decide
private theorem s210122 : safe 2 1 0 1 2 2 := by unfold safe; decide
private theorem s101111 : safe 1 0 1 1 1 1 := by unfold safe; decide
private theorem s100111 : safe 1 0 0 1 1 1 := by unfold safe; decide
private theorem s110111 : safe 1 1 0 1 1 1 := by unfold safe; decide
private theorem s021122 : safe 0 2 1 1 2 2 := by unfold safe; decide
private theorem s110121 : safe 1 1 0 1 2 1 := by unfold safe; decide
private theorem s221122 : safe 2 2 1 1 2 2 := by unfold safe; decide
private theorem s011001 : safe 0 1 1 0 0 1 := by unfold safe; decide
private theorem s011010 : safe 0 1 1 0 1 0 := by unfold safe; decide
private theorem s121022 : safe 1 2 1 0 2 2 := by unfold safe; decide
private theorem s221022 : safe 2 2 1 0 2 2 := by unfold safe; decide
private theorem s001110 : safe 0 0 1 1 1 0 := by unfold safe; decide
private theorem s121121 : safe 1 2 1 1 2 1 := by unfold safe; decide
private theorem s112121 : safe 1 1 2 1 2 1 := by unfold safe; decide
private theorem s112111 : safe 1 1 2 1 1 1 := by unfold safe; decide
private theorem s011100 : safe 0 1 1 1 0 0 := by unfold safe; decide
private theorem s011022 : safe 0 1 1 0 2 2 := by unfold safe; decide
private theorem s210022 : safe 2 1 0 0 2 2 := by unfold safe; decide
private theorem s010122 : safe 0 1 0 1 2 2 := by unfold safe; decide
private theorem s212022 : safe 2 1 2 0 2 2 := by unfold safe; decide
private theorem s211122 : safe 2 1 1 1 2 2 := by unfold safe; decide
private theorem s212222 : safe 2 1 2 2 2 2 := by unfold safe; decide
private theorem s101000 : safe 1 0 1 0 0 0 := by unfold safe; decide
private theorem s001021 : safe 0 0 1 0 2 1 := by unfold safe; decide
private theorem s220022 : safe 2 2 0 0 2 2 := by unfold safe; decide
private theorem s101101 : safe 1 0 1 1 0 1 := by unfold safe; decide
private theorem s220122 : safe 2 2 0 1 2 2 := by unfold safe; decide
private theorem row0 (d : ℕ) (lo : 1 ≤ d) (hd : d ≤ 10) : axis d := by
  interval_cases d
  · exact ⟨s100001, s000101, s000000, s000000⟩
  · exact ⟨s111111, s100100, s000101, s000000⟩
  · exact ⟨s100001, s011110, s100001, s000101⟩
  · exact ⟨s100001, s011110, s111011, s100100⟩
  · exact ⟨s100001, s011110, s111001, s011120⟩
  · exact ⟨s100001, s011110, s111001, s000121⟩
  · exact ⟨s100001, s011110, s111011, s122122⟩
  · exact ⟨s100001, s011110, s111021, s222122⟩
  · exact ⟨s100001, s011110, s111021, s222122⟩
  · exact ⟨s100001, s011110, s111021, s222122⟩
private theorem row1 (d : ℕ) (hd : d ≤ 10) : interior 0 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s110000, s010101, s000000, s000000⟩
  · exact ⟨s011110, s100001, s010101, s000000⟩
  · exact ⟨s011110, s101011, s110101, s010101⟩
  · exact ⟨s011110, s101011, s111111, s100100⟩
  · exact ⟨s011110, s101011, s111101, s001122⟩
  · exact ⟨s011110, s101011, s111121, s210122⟩
  · exact ⟨s011110, s101011, s111121, s222122⟩
  · exact ⟨s011110, s101011, s111121, s222122⟩
  · exact ⟨s011110, s101011, s111121, s222122⟩
  · exact ⟨s011110, s101011, s111121, s222122⟩
private theorem row2 (d : ℕ) (hd : d ≤ 10) : interior 1 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s100001, s010101, s000000, s000000⟩
  · exact ⟨s101111, s110101, s010101, s000000⟩
  · exact ⟨s100111, s111111, s110101, s010101⟩
  · exact ⟨s100111, s110111, s111111, s100100⟩
  · exact ⟨s101111, s110111, s110101, s021122⟩
  · exact ⟨s101111, s111111, s110121, s221122⟩
  · exact ⟨s101111, s111111, s110121, s222122⟩
  · exact ⟨s101111, s111111, s110121, s222122⟩
  · exact ⟨s101111, s111111, s110121, s222122⟩
  · exact ⟨s101111, s111111, s110121, s222122⟩
private theorem row3 (d : ℕ) (hd : d ≤ 10) : interior 2 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s110000, s010101, s000000, s000000⟩
  · exact ⟨s011110, s110000, s010101, s000000⟩
  · exact ⟨s011001, s011010, s110000, s010101⟩
  · exact ⟨s111001, s010101, s011010, s100001⟩
  · exact ⟨s110111, s110101, s011110, s121022⟩
  · exact ⟨s111111, s110101, s011120, s221022⟩
  · exact ⟨s110111, s110101, s011120, s221022⟩
  · exact ⟨s111111, s110101, s011120, s221022⟩
  · exact ⟨s110111, s110101, s011120, s221022⟩
  · exact ⟨s111111, s110101, s011120, s221022⟩
private theorem row4 (d : ℕ) (hd : d ≤ 10) : interior 3 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s100001, s010101, s000000, s000000⟩
  · exact ⟨s101111, s100100, s010101, s000000⟩
  · exact ⟨s110000, s001110, s100001, s010101⟩
  · exact ⟨s010001, s011010, s101011, s110101⟩
  · exact ⟨s110000, s011110, s101011, s121121⟩
  · exact ⟨s010001, s011010, s101011, s121121⟩
  · exact ⟨s110000, s011110, s101011, s121121⟩
  · exact ⟨s010001, s011010, s101011, s121121⟩
  · exact ⟨s110000, s011110, s101011, s121121⟩
  · exact ⟨s010001, s011010, s101011, s121121⟩
private theorem row5 (d : ℕ) (hd : d ≤ 10) : interior 4 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s110000, s010101, s000000, s000000⟩
  · exact ⟨s011110, s100001, s010101, s000000⟩
  · exact ⟨s001110, s101011, s110101, s010101⟩
  · exact ⟨s011110, s101011, s111111, s110101⟩
  · exact ⟨s001110, s101011, s111111, s111121⟩
  · exact ⟨s011110, s101011, s111111, s111121⟩
  · exact ⟨s001110, s101011, s111111, s111121⟩
  · exact ⟨s011110, s101011, s111111, s111121⟩
  · exact ⟨s001110, s101011, s111111, s111121⟩
  · exact ⟨s011110, s101011, s111111, s111121⟩
private theorem row6 (d : ℕ) (hd : d ≤ 10) : interior 5 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s100001, s010101, s000000, s000000⟩
  · exact ⟨s101111, s110101, s010101, s000000⟩
  · exact ⟨s100111, s111111, s110101, s010101⟩
  · exact ⟨s100111, s110111, s111111, s110101⟩
  · exact ⟨s101111, s110111, s110111, s111121⟩
  · exact ⟨s101111, s111111, s110111, s110121⟩
  · exact ⟨s101111, s111111, s110111, s112121⟩
  · exact ⟨s101111, s111111, s110111, s112121⟩
  · exact ⟨s101111, s111111, s112111, s112121⟩
  · exact ⟨s101111, s111111, s112111, s112121⟩
private theorem row7 (d : ℕ) (hd : d ≤ 10) : interior 6 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s110000, s010101, s000000, s000000⟩
  · exact ⟨s011110, s110000, s010101, s000000⟩
  · exact ⟨s011001, s011010, s110000, s010101⟩
  · exact ⟨s111001, s010101, s011010, s110000⟩
  · exact ⟨s110111, s110101, s011100, s011022⟩
  · exact ⟨s111111, s110101, s011120, s210022⟩
  · exact ⟨s110111, s110101, s010122, s212022⟩
  · exact ⟨s111111, s111121, s211122, s212222⟩
  · exact ⟨s111111, s111121, s211122, s212222⟩
  · exact ⟨s111111, s111121, s211122, s212222⟩
private theorem row8 (d : ℕ) (hd : d ≤ 10) : interior 7 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s100001, s010101, s000000, s000000⟩
  · exact ⟨s101111, s100100, s010101, s000000⟩
  · exact ⟨s110000, s001110, s100001, s010101⟩
  · exact ⟨s010001, s011010, s101011, s100100⟩
  · exact ⟨s110000, s011110, s101000, s021122⟩
  · exact ⟨s010001, s011001, s001021, s220022⟩
  · exact ⟨s110111, s111111, s121121, s222122⟩
  · exact ⟨s110111, s111111, s121121, s222122⟩
  · exact ⟨s110111, s111111, s121121, s222122⟩
  · exact ⟨s110111, s111111, s121121, s222122⟩
private theorem row9 (d : ℕ) (hd : d ≤ 10) : interior 8 d := by
  interval_cases d
  · exact ⟨s010001, s000000, s000000, s000000⟩
  · exact ⟨s110000, s010101, s000000, s000000⟩
  · exact ⟨s011110, s100001, s010101, s000000⟩
  · exact ⟨s001110, s101011, s110101, s010101⟩
  · exact ⟨s011110, s101011, s111111, s100100⟩
  · exact ⟨s001110, s101011, s101101, s021122⟩
  · exact ⟨s011110, s111011, s111121, s220122⟩
  · exact ⟨s011110, s111011, s111121, s222122⟩
  · exact ⟨s011110, s111011, s111121, s222122⟩
  · exact ⟨s011110, s111011, s111121, s222122⟩
  · exact ⟨s011110, s111011, s111121, s222122⟩

private theorem small (i d : ℕ) (hi : i ≤ 8) (hd : d ≤ 10) : interior i d := by
  interval_cases i
  · exact row1 d hd
  · exact row2 d hd
  · exact row3 d hd
  · exact row4 d hd
  · exact row5 d hd
  · exact row6 d hd
  · exact row7 d hd
  · exact row8 d hd
  · exact row9 d hd

def cut (d : ℕ) := if d ≤ 10 then d else 9 + (d-9)%2

private theorem reduceD (d : ℕ) :
    dk (cut d + 1) = dk (d+1) ∧ dk (cut d) = dk d ∧ dk (cut d - 1) = dk (d-1) := by
  unfold dk cut
  split_ifs <;> omega

private theorem reduceX (i : ℕ) :
    ix (ix i) = ix i ∧ ix (ix i + 1) = ix (i+1) ∧ ix (ix i + 2) = ix (i+2) := by
  cases i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i =>
    simp [ix, Nat.mod_add_mod, Nat.add_assoc]

private theorem stepI (i d : ℕ) : interior i d := by
  have h := small (ix i) (cut d) (by unfold ix; split <;> omega)
    (by unfold cut; split <;> omega)
  obtain ⟨u,v,w⟩ := reduceD d
  obtain ⟨a,b,c⟩ := reduceX i
  unfold interior P at h ⊢
  rw [u,v,w,a,b,c] at h
  exact h

private theorem stepA (d : ℕ) (hd : 1 ≤ d) : axis d := by
  have h := row0 (cut d) (by unfold cut; split <;> omega) (by unfold cut; split <;> omega)
  obtain ⟨u,v,w⟩ := reduceD d
  unfold axis P at h ⊢
  rw [u,v,w] at h
  exact h

theorem cone (n x y : ℕ) (h : n < x+y) : state n x y = false := by
  induction n generalizing x y with
  | zero => simp [state]; omega
  | succ n ih =>
    have hin (z : ℕ) : z ≤ inward z + 1 := by cases z <;> simp [inward]
    have hx := hin x
    have hy := hin y
    rw [state]
    change rule _ _ _ _ _ = false
    rw [ih x y (by omega), ih (inward x) y (by omega), ih (x+1) y (by omega),
      ih x (inward y) (by omega), ih x (y+1) (by omega)]
    rfl

def predCol (n x : ℕ) := P x (n+1-x)

theorem transition (n x : ℕ) (hx : x ≤ n+1) :
    valid (predCol n (inward x)) (predCol n x) (predCol n (x+1)) (predCol (n+1) x) := by
  unfold predCol
  cases x with
  | zero => exact stepA (n+1) (by omega)
  | succ i =>
    simp only [inward]
    rw [show n+1-i = n-i+1 by omega, show n+1-(i+1) = n-i by omega,
      show n+1-(i+1+1) = n-i-1 by omega, show n+1+1-(i+1) = n-i+1 by omega]
    exact stepI i (n-i)

theorem atCell {L M R N : ℕ → ℕ} (h : valid L M R N) (y : ℕ) (hy : y < 4) :
    cell L M R N y := by
  interval_cases y
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem outside (x y : ℕ) (hy : y < 4) : P x 0 y = 0 := by
  have h : ix x ≤ 8 := by unfold ix; split <;> omega
  unfold P
  generalize ix x = j at *
  interval_cases j <;> interval_cases y <;> rfl

theorem strip (n x y : ℕ) (hy : y < 4) :
    fits (predCol n x y) (state n x y) := by
  induction n generalizing x y with
  | zero =>
    cases x with
    | zero => interval_cases y <;> exact Or.inr rfl
    | succ i =>
      rw [cone 0 _ _ (by omega)]
      unfold predCol
      rw [show 0+1-(i+1) = 0 by omega, outside _ _ hy]
      exact Or.inr rfl
  | succ n ih =>
    by_cases hx : x ≤ n+1
    · have u : fits (predCol n x (y+1)) (state n x (y+1)) := by
        by_cases h : y+1 < 4
        · exact ih _ _ h
        rw [show y+1 = 4 by omega]
        change fits (if dk (n+1-x) ≤ 4 then 0 else 2) (state n x 4)
        split
        · rw [cone n x 4 (by unfold dk at *; split at * <;> omega)]
          exact Or.inr rfl
        · exact Or.inl rfl
      have hi : inward y < 4 := by cases y <;> simp [inward]; omega
      rw [state]
      exact atCell (transition n x hx) y hy _ _ _ _ _ (ih _ _ hy) (ih _ _ hy)
        (ih _ _ hy) (ih _ _ hi) u
    · rw [cone (n+1) x y (by omega)]
      unfold predCol
      rw [show n+1+1-x = 0 by omega, outside _ _ hy]
      exact Or.inr rfl

theorem digit (n x : ℕ) : (state n x 0).toNat = table (ix x) (dk (n+1-x)) 0 := by
  have h := strip n x 0 (by decide)
  change fits (table (ix x) (dk (n+1-x)) 0) _ at h
  rcases h with h|h
  · have hi : ix x ≤ 8 := by unfold ix; split <;> omega
    have hj : dk (n+1-x) ≤ 9 := by unfold dk; split <;> omega
    generalize ix x = i at *
    generalize dk (n+1-x) = j at *
    interval_cases i <;> interval_cases j <;> contradiction
  · exact h.symm

theorem shift (n x : ℕ) (hn : 6 ≤ n) :
    (state (n+8) (8+x) 0).toNat = (state n x 0).toNat := by
  rw [digit, digit, show n+8+1-(8+x) = n+1-x by omega]
  by_cases hx : x = 0
  · subst x
    have h : 7 ≤ dk (n+1-0) ∧ dk (n+1-0) ≤ 9 := by unfold dk; split <;> omega
    generalize dk (n+1-0) = j at *
    obtain ⟨l,u⟩ := h
    interval_cases j <;> rfl
  · rw [show ix (8+x) = ix x by unfold ix; split_ifs <;> omega]

def low (n : ℕ) : ℤ := ∑ x ∈ Finset.range 8, (state n x 0).toNat * (10 : ℤ)^x

theorem splitA (n : ℕ) (hn : 6 ≤ n) : a (n+8) = low (n+8) + 100000000 * a n := by
  unfold a low
  rw [show n+8+1 = 8+(n+1) by omega, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [shift n x hn, pow_add]
  ring

theorem recA (n : ℕ) (hn : 16 ≤ n) :
    a n = a (n-2) + 100000000 * a (n-8) - 100000000 * a (n-10) := by
  have h : low n = low (n-2) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [digit, digit, show dk (n+1-x) = dk (n-2+1-x) by unfold dk; split_ifs <;> omega]
  have u := splitA (n-8) (by omega)
  have v := splitA (n-10) (by omega)
  rw [show n-8+8 = n by omega] at u
  rw [show n-10+8 = n-2 by omega] at v
  rw [u,v,h]
  ring

def calcA (n : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (n+1), (table (ix x) (dk (n+1-x)) 0 : ℤ) * 10^x

theorem initial (n : ℕ) (hn : n < 16) :
    a n - (if 2 ≤ n then a (n-2) else 0) -
    (if 8 ≤ n then a (n-8) - (if 2 ≤ n-8 then a (n-8-2) else 0) else 0) * 100000000 =
      numerator n := by
  have e (i : ℕ) : a i = calcA i := by simp only [a, calcA, digit]
  simp only [e]
  interval_cases n <;> decide +kernel

theorem gf : PowerSeries.mk a * ((1 - X^2) * (1 - X^8 * 100000000)) =
    PowerSeries.mk numerator := by
  rw [← mul_assoc]
  have hc : (100000000 : PowerSeries ℤ) = PowerSeries.C (100000000 : ℤ) := by
    rw [map_ofNat]
  rw [hc]
  simp only [mul_sub, mul_one, ← mul_assoc]
  ext n
  simp only [map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  by_cases hn : n < 16
  · exact initial n hn
  · have e : numerator n = 0 := by
      unfold numerator
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [e, if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show n-8-2 = n-10 by omega, recA n (by omega)]
    ring

end Strip694

theorem OMA.solution : type_of% @OMA.S_oeis_a283644_c2.main :=
  ⟨Strip694.gf, Strip694.recA⟩
