import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1

-- Reduction truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4.R1.H3.R1.H2.R1 of step truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4.R1.H3.R1.H2
-- Credit: @0thomas
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Conjecture 2)

/-!
Replace the compactness input at every scale by a single test on
the actual coordinates. The first step is a quantitative local
rigidity theorem, independent of extremality or pressure. In a copy,
twelve contacts saturate the capacities of three parallel circles.
The six equatorial contacts and the two triples determine rigid
tetrahedra and octahedra. This is the reason to expect the exact
equations at the smaller scale.

The second step is the remaining boundary problem. One fixed
observation scale suffices. It may be arbitrarily large but must
be chosen before the population. Directions at different sites
do not have to agree.
-/

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1_H2_R1
open Finset Classical OMA.S_truncated_octahedron_clusters_most_contacts

/-- At scale l, the number of exceptions to the exact layer equations
is at most a constant times the total deficit. Only the contact copies
at scale 2*l+8 are required. No layer equations on the original positions
are assumed. -/
def H1 : Prop :=
  let box := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) (k : ℕ) =>
    univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let deg := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) =>
    (univ.filter fun j => sqDist (x i) (x j) = 1).card
  let bad := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (l : ℕ) =>
    univ.filter fun i => ¬ ∃ u : Fin 3 → ℝ, sqDist u 0 = 1 ∧
      ∀ j ∈ box x i l, ∀ k ∈ box x i l,
        (∃ m : ℤ, ∑ d, u d * (x j d-x k d) = m * Real.sqrt (2/3)) ∧
        (∃ b : ℕ, 3 * sqDist (x j) (x k) = b) ∧
        (1 < sqDist (x j) (x k) → 2 ≤ sqDist (x j) (x k))
  ∀ l k n : ℕ, ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    let L := 2*l+8
    (∀ i, (∀ j ∈ box x i k, deg x j = 12) →
      ∃ (u : (Fin 3 → ℝ)) (y : Fin n → (Fin 3 → ℝ)), sqDist u 0 = 1 ∧
        (∀ j ∈ box x i L, ∀ d, |x j d-x i d-y j d| < 1 / ((L:ℝ)+1)) ∧
        ∀ j ∈ box x i L, ∀ k ∈ box x i L,
          (j ≠ k → 1 ≤ sqDist (y j) (y k)) ∧
          (sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1) ∧
          (∃ m : ℤ, ∑ d, u d * (y j d-y k d) = m * Real.sqrt (2/3)) ∧
          (∃ b : ℕ, 3 * sqDist (y j) (y k) = b) ∧
          (1 < sqDist (y j) (y k) → 2 ≤ sqDist (y j) (y k))) →
    (bad x l).card ≤ 2*(4*max L k+1)^3*(6*n-contacts x)

/-- A finite boundary comparison at one fixed scale. Fewer than one
site in l may fail the exact equations on its l-cube. The conclusion
uses independent ordered pairs of planar witnesses. -/
def H2 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2+(p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1:ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    S P ∧ S Q ∧ (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q)
  let J := fun P Q => E P P 1 / 2 + E P Q (1/3)
  let test := fun (m q : ℕ) (u : ℝ) =>
    ∃ P Q : Finset (ℝ × ℝ), P.card = m ∧ Q.card = q ∧ V P Q ∧ u ≤ J P Q
  let box := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) (k : ℕ) =>
    univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let bad := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (l : ℕ) =>
    univ.filter fun i => ¬ ∃ u : Fin 3 → ℝ, sqDist u 0 = 1 ∧
      ∀ j ∈ box x i l, ∀ k ∈ box x i l,
        (∃ m : ℤ, ∑ d, u d * (x j d-x k d) = m * Real.sqrt (2/3)) ∧
        (∃ b : ℕ, 3 * sqDist (x j) (x k) = b) ∧
        (1 < sqDist (x j) (x k) → 2 ≤ sqDist (x j) (x k))
  ∃ l : ℕ, 0 < l ∧ ∃ R : ℕ, ∀ r ≥ R, ∀ n ≤ nk (r+1), 43*r^3 < 54*n →
    ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    (∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y ≤ contacts x) →
    (∀ s : Finset (Fin n), 0 < s.card →
      (6*r-3)*s.card < r*(contacts (fun i : Fin s.card => x (s.orderEmbOfFin rfl i)) +
        ∑ i ∈ s, (sᶜ.filter fun j => sqDist (x i) (x j) = 1).card)) →
    l*(bad x l).card < n →
    ∃ (h : ℕ) (m : ℕ → ℕ) (u v : ℕ → ℝ), m 0 = 0 ∧ m (h+1) = 0 ∧
      (∀ i < h, 0 < m (i+1)) ∧ (∑ i ∈ range h, m (i+1)) = n ∧
      (∀ i < h, test (m (i+1)) (m (i+2)) (u i) ∧ test (m (i+1)) (m i) (v i)) ∧
      2*(contacts x:ℝ) ≤ ∑ i ∈ range h, (u i+v i)

lemma whole {n : ℕ} (x : Fin n → Fin 3 → ℝ) (r : ℕ) (hn : 0 < n)
    (ht : ∀ s : Finset (Fin n), 0 < s.card →
      (6*r-3)*s.card < r*(contacts (fun i : Fin s.card => x (s.orderEmbOfFin rfl i)) +
        ∑ i ∈ s, (sᶜ.filter fun j => sqDist (x i) (x j) = 1).card)) :
    (6*r-3)*n < r*contacts x := by
  let t := fun i : Fin n => (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1 ∧ (i = p.1 ∨ i = p.2)
  let E := (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1
  have he : contacts x = E.card := by
    rw [contacts, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [E]
  have sub : univ.biUnion t ⊆ E := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    have hh := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hh.1,hh.2.1⟩
  have hh := ht univ (by simpa using hn)
  rw [← OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1.incident_count] at hh
  rw [card_univ,Fintype.card_fin] at hh
  rw [he]
  exact hh.trans_le (Nat.mul_le_mul_left r (card_le_card sub))

lemma fraction {n r C l b A : ℕ} (hn : 0 < n)
    (hf : (6*r-3)*n < r*C) (hb : b ≤ A*(6*n-C)) (h : 3*l*A ≤ r) : l*b < n := by
  have hu : r*(6*n-C) < 3*n := by
    rw [Nat.sub_mul] at hf
    rw [Nat.mul_sub]
    rw [Nat.mul_assoc,show 6*(r*n) = r*(6*n) by ring] at hf
    omega
  have hh : 3*(l*b) < 3*n := by
    calc
      _ ≤ 3*(l*(A*(6*n-C))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = 3*l*A*(6*n-C) := by ring
      _ ≤ r*(6*n-C) := Nat.mul_le_mul_right _ h
      _ < _ := hu
  omega

theorem main : H1 → H2 → OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro h g
  obtain ⟨l,_,R,hR⟩ := g
  intro K
  let L := 2*l+8
  let A := 2*(4*max L (K L)+1)^3
  refine ⟨max R (3*l*A),?_⟩
  intro r hr n hn hv x hp hm hf hc
  have hs := (OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1.allocation x r).mpr hf
  have hn' : 0 < n := by omega
  have ht := whole x r hn' hs
  have hb := h l (K L) n x hp (hc L)
  exact hR r (le_trans (le_max_left _ _) hr) n hn hv x hp hm hs
    (fraction hn' ht hb (show 3*l*A ≤ r by omega))

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1_H2_R1
