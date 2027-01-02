import OMAReductions.R_OeisA110854_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Transfer two local four-prime blocks to an even starting index. -/

namespace OMA.P_A110854

def adj (x y : ℕ) : Prop :=
  x.Prime ∧ x < y ∧ ∀ z : ℕ, x < z → z < y → ¬ z.Prime

lemma nextCount {x y : ℕ} (h : adj x y) :
    Nat.count Nat.Prime y = Nat.count Nat.Prime x + 1 := by
  obtain ⟨hp,hxy,skip⟩ := h
  induction y, hxy using Nat.le_induction with
  | base => rw [Nat.count_succ, if_pos hp]
  | succ n hn ih =>
    rw [Nat.count_succ, if_neg (skip n hn (by omega)), add_zero]
    exact ih (fun z hz hl => skip z hz (by omega))

lemma indexed {x y z w d : ℕ} (h : adj x y) (g : adj y z) (f : adj z w)
    (p : w.Prime) (even : Nat.count Nat.Prime x % 2 = 0)
    (diff : d = ((w:ℤ)-z-y+x).natAbs) :
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs := by
  let n := Nat.count Nat.Prime x / 2 + 1
  have hn : n ≠ 0 := by unfold n; omega
  have hx : 2*n-1-1 = Nat.count Nat.Prime x := by unfold n; omega
  have hy : 2*n-1 = Nat.count Nat.Prime y := by rw [nextCount h]; unfold n; omega
  have hz : 2*n+1-1 = Nat.count Nat.Prime z := by rw [nextCount g]; omega
  have hw : 2*n+2-1 = Nat.count Nat.Prime w := by rw [nextCount f]; omega
  refine ⟨n,by omega,?_⟩
  simp only [OeisA110854.a, if_neg hn]
  rw [hw, hz, hx, hy, Nat.nth_count p, Nat.nth_count f.1,
    Nat.nth_count g.1,Nat.nth_count h.1]
  exact diff


lemma localHit {d p : ℕ}
    (block : ∃ q r s : ℕ, p < q ∧ q < r ∧ r < s ∧ s ≤ p+2000 ∧
      (∀ u : ℕ, p ≤ u → u ≤ s → (u.Prime ↔ u=p ∨ u=q ∨ u=r ∨ u=s)) ∧
      d = ((s:ℤ)-r-q+p).natAbs)
    (he : Nat.count Nat.Prime p % 2 = 0) :
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs := by
  obtain ⟨q,r,s,hq,hr,hs,_,interval,eq⟩ := block
  have cert (u : ℕ) (hu : p ≤ u) (ht : u ≤ s) :=
    interval u hu ht
  have hp : p.Prime := (cert p le_rfl (by omega)).mpr (by omega)
  have hq' : q.Prime := (cert q (by omega) (by omega)).mpr (by omega)
  have hr' : r.Prime := (cert r (by omega) (by omega)).mpr (by omega)
  have hs' : s.Prime := (cert s (by omega) le_rfl).mpr (by omega)
  refine indexed (x:=p) (y:=q) (z:=r) ?_ ?_ ?_ hs' he eq
  · refine ⟨hp,hq,?_⟩
    intro u hu ht
    rw [interval u (by omega) (by omega)]
    omega
  · refine ⟨hq',hr,?_⟩
    intro u hu ht
    rw [interval u (by omega) (by omega)]
    omega
  · refine ⟨hr',hs,?_⟩
    intro u hu ht
    rw [interval u (by omega) (by omega)]
    omega

theorem pick : ∀ d x y : ℕ, (x < y ∧ Nat.count (fun i => (x+i).Prime) (y-x) % 2 = 1 ∧
    ∀ p ∈ [x,y], ∃ q r s : ℕ, p < q ∧ q < r ∧ r < s ∧ s ≤ p+2000 ∧
      (∀ u : ℕ, p ≤ u → u ≤ s → (u.Prime ↔ u=p ∨ u=q ∨ u=r ∨ u=s)) ∧
      d = ((s:ℤ)-r-q+p).natAbs) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs := by
  rintro d x y ⟨hlt,hodd,blocks⟩
  have cnt : Nat.count Nat.Prime y = Nat.count Nat.Prime x +
      Nat.count (fun i => (x+i).Prime) (y-x) := by
    exact (congrArg (Nat.count Nat.Prime) (Nat.add_sub_cancel' hlt.le).symm).trans
      (Nat.count_add (p:=Nat.Prime) x (y-x))
  by_cases h : Nat.count Nat.Prime x % 2 = 0
  · exact localHit (blocks x (by simp)) h
  · exact localHit (blocks y (by simp)) (by omega)

end OMA.P_A110854

theorem OMA.solution : OMA.R_OeisA110854_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact OMA.P_A110854.pick

