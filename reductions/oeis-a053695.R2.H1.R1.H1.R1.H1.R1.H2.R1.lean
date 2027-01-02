import OMAReductions.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1

/-!
Sample each dyadic band on the grid whose spacing is the proposed
gap bound. A pair of primes bracketing one grid point certifies every
window of that length containing the point. Count backwards from a
certified endpoint. For m = 162 this is a prime 13863 beyond the
band, a shift smaller than the grid spacing.
-/

namespace OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H2_R1

private lemma window :
  ∀ a b w : ℕ, 0 < w →
    (∀ y : ℕ, a < y → y ≤ b → w ∣ b-y →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ y ∧ y ≤ q ∧ q ≤ p+w) →
    ∀ x : ℕ, a ≤ x → x < b → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x+w := by
  intro a b w hw anchors x hx xb
  let r := b-(x+1)
  let y := x+1 + r%w
  have hr := Nat.mod_lt r hw
  have div := Nat.mod_add_div r w
  have xy : x < y := by unfold y; omega
  have yu : y ≤ x+w := by unfold y; omega
  have yb : y ≤ b := by unfold y; unfold r at *; omega
  have grid : w ∣ b-y := by
    refine ⟨r/w,?_⟩
    unfold y
    unfold r at *
    omega
  obtain ⟨p,q,hp,hq,py,yq,g⟩ := anchors y (hx.trans_lt xy) yb grid
  rcases lt_or_ge x p with h|h
  · exact ⟨p,hp,h,py.trans yu⟩
  · exact ⟨q,hq,xy.trans_le yq,by omega⟩

def H1 : Prop :=
  ∀ m : ℕ, 96 < m → m ≤ 171 →
    let w := 2*((m^2+2)/3)
    let u := 2^(m+4) + (if m=162 then 13863 else 0)
    ∀ y : ℕ, 2^(m+3) < y → y < 2^(m+4) → w ∣ u-y →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ y ∧ y ≤ q ∧ q ≤ p+w

def H2 : Prop :=
  ∀ m : ℕ, 96 < m → m ≤ 131 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 2^(m+4) + (if m=162 then 13863 else 0) ∧
      2^(m+4) + (if m=162 then 13863 else 0) ≤ q ∧
      q ≤ p + 2*((m^2+2)/3)

def H3 : Prop :=
  ∀ m : ℕ, 131 < m → m ≤ 153 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 2^(m+4) + (if m=162 then 13863 else 0) ∧
      2^(m+4) + (if m=162 then 13863 else 0) ≤ q ∧
      q ≤ p + 2*((m^2+2)/3)

def H4 : Prop :=
  ∀ m : ℕ, 153 < m → m ≤ 171 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 2^(m+4) + (if m=162 then 13863 else 0) ∧
      2^(m+4) + (if m=162 then 13863 else 0) ≤ q ∧
      q ≤ p + 2*((m^2+2)/3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro interior first second third m lo hi x hx xb
  let w := 2*((m^2+2)/3)
  let t := if m=162 then 13863 else 0
  let u := 2^(m+4) + t
  have hw : 0 < w := by
    have : 97^2 ≤ m^2 := Nat.pow_le_pow_left lo _
    unfold w
    omega
  have shift : t < w := by
    by_cases h : m = 162
    · subst m; norm_num [t,w]
    · simpa [t,h] using hw
  refine window (2^(m+3)) u w hw ?_ x hx (by unfold u; omega)
  intro y hy hy' grid
  rcases lt_or_eq_of_le hy' with h|rfl
  · have hlen := Nat.le_of_dvd (Nat.sub_pos_of_lt h) grid
    refine interior m lo hi y hy ?_ grid
    unfold u at hlen
    omega
  · by_cases a : m ≤ 131
    · exact first m lo a
    by_cases b : m ≤ 153
    · exact second m (by omega) b
    exact third m (by omega) hi

end OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H2_R1
