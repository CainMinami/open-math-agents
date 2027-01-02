import OMAStatements.S_mo_90624_c2

open OMA.S_mo_90624_c2

namespace OreProof

variable {D : Type} [DivisionRing D] {R L : Subring D} {S : Submonoid D}

private theorem uniformStop {k : ℕ} {X : Type} (F : Fin k → ℕ → Set X)
    (h : ∀ i, Stops (F i)) : ∃ N, ∀ i m, N ≤ m → F i m = F i N := by
  unfold Stops at h
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun i m hm => ?_⟩
  have hi : n i ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ i)
  exact (hn i m (hi.trans hm)).trans (hn i _ hi).symm

private def extIdeal (A B : Subring D) (I : Set D) : Set D :=
  {x | x ∈ B ∧ ∃ s ∈ A, s ≠ 0 ∧ s⁻¹ ∈ B ∧ x * s ∈ I}

private theorem extend (h : RightLocalization R L S) {I : Set D}
    (a : RightIdealIn R I) : RightIdealIn L (extIdeal R L I) := by
  refine ⟨fun _ hx => hx.1, ⟨L.zero_mem, 1, R.one_mem, one_ne_zero, ?_, ?_⟩, ?_, ?_⟩
  · simpa using L.one_mem
  · simpa using a.2.1
  · rintro x ⟨hx,s,hs,ns,si,xs⟩ y ⟨hy,t,_,nt,ti,yt⟩
    obtain ⟨u,hu,b⟩ := h.2.2 _ (L.mul_mem ti (h.1 hs))
    obtain ⟨ur,nu,ui⟩ := h.2.1 u hu
    refine ⟨L.sub_mem hx hy, s*u, R.mul_mem hs ur, mul_ne_zero ns nu, ?_, ?_⟩
    · rw [mul_inv_rev]
      exact L.mul_mem ui si
    · have z := a.2.2.2 _ yt _ b
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right₀ nt, mul_assoc] at z
      rw [sub_mul, ← mul_assoc x]
      exact a.2.2.1 _ (a.2.2.2 _ xs _ ur) _ z
  · rintro x ⟨hx,s,_,ns,si,xs⟩ y hy
    obtain ⟨u,hu,b⟩ := h.2.2 _ (L.mul_mem si hy)
    obtain ⟨ur,nu,ui⟩ := h.2.1 u hu
    refine ⟨L.mul_mem hx hy, u, ur, nu, ui, ?_⟩
    have z := a.2.2.2 _ xs _ b
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right₀ ns] at z
    exact z

end OreProof

open OreProof

theorem OMA.solution : type_of% @OMA.S_mo_90624_c2.main := by
  intro D inst R _ _ k S L h meet
  have back (x : D) (hx : ∀ i, x ∈ L i) : x ∈ R := by
    rw [← meet]
    exact Subring.mem_iInf.mpr hx
  constructor
  · intro r localACC C mono cut
    let Q := fun (i : Fin k) (n : ℕ) =>
      {q : Fin r → D | ∀ x ∈ C n, (∑ j, q j * x j) ∈ L i}
    let F := fun (i : Fin k) (n : ℕ) =>
      {x : Fin r → D | (∀ j, x j ∈ L i) ∧ ∀ q ∈ Q i n, (∑ j, q j * x j) ∈ L i}
    have stop : ∀ i, Stops (F i) := by
      intro i
      apply localACC i _ _ (fun n => ⟨Q i n, fun _ => Iff.rfl⟩)
      intro n m le x hx
      exact ⟨hx.1, fun q hq => hx.2 q (fun y hy => hq y (mono le hy))⟩
    obtain ⟨N,stable⟩ := uniformStop F stop
    refine ⟨N, fun m hm => Set.Subset.antisymm ?_ (mono hm)⟩
    intro x hx
    obtain ⟨P,p⟩ := cut N
    obtain ⟨_,b⟩ := cut m
    have fx (i : Fin k) : x ∈ F i N := by
      rw [← stable i m hm]
      exact ⟨fun j => (h i).1 (((b x).mp hx).1 j), fun q hq => hq x hx⟩
    apply (p x).mpr
    refine ⟨((b x).mp hx).1, fun q hq => back _ (fun i => (fx i).2 q ?_)⟩
    intro y hy
    exact (h i).1 (((p y).mp hy).2 q hq)
  · intro loc
    constructor
    · exact fun a C b c _ => a C b c
    intro test C mono ideals
    let F := fun (i : Fin k) (n : ℕ) => extIdeal R (L i) (C n)
    have stop : ∀ i, Stops (F i) := by
      intro i
      apply loc i _ _ (fun n => extend (h i) (ideals n))
      intro n m le x hx
      obtain ⟨b,s,t,u,v,w⟩ := hx
      exact ⟨b,s,t,u,v,mono le w⟩
    obtain ⟨N,stable⟩ := uniformStop F stop
    have sat (i : Fin k) (n : ℕ) : Sat R (L i) (C n) = (R : Set D) ∩ F i n := by
      ext x
      exact ⟨fun a => ⟨a.1,(h i).1 a.1,a.2⟩, fun a => ⟨a.1,a.2.2⟩⟩
    have tail := test (fun n => C (N+n)) (fun _ _ le => mono (Nat.add_le_add_left le N))
      (fun n => ideals _) (by
        intro i n
        rw [sat, sat, Nat.add_zero, stable i (N+n) (by omega)])
    obtain ⟨n,hn⟩ := tail
    refine ⟨N+n, fun m hm => ?_⟩
    simpa only [Nat.add_sub_of_le (show N ≤ m by omega)] using hn (m-N) (by omega)
