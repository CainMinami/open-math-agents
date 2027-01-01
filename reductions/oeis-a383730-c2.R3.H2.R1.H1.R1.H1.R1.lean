import OMAReductions.R_oeis_a383730_c2_R3_H2_R1_H1_R1

/-!
# A383730. The last first visit and isolated missing sites

Credit to @al5ar8. Source https://oeis.org/A383730

In a row of length R, call a first visit y isolated if all other sites
at distance at most R from y have already appeared. Two tests at that
instant concern the location of y and the distance to a different hole.
The proof tracks the last first visit before a much later endpoint.
It yields an exact radius of 2m in the original integer coordinates.
-/

namespace OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3
open OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1

/-- The absolute location of an isolated first visit eventually
dominates the length of its row by a factor of 9/2. -/
def H1 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  ∃ b : ℕ, ∀ r ≥ b, ∀ i ≤ r,
    let n := T r+i
    let y := a (n+1)
    y ∉ pre n →
    (∀ z : ℤ, z ≠ y → |y-z| ≤ (r : ℤ)+1 → z ∈ pre n) →
    9*((r : ℤ)+1) ≤ 2*|y|

/-- At an isolated first visit, a different unvisited integer eventually
lies within two fifths of the distance to the origin. -/
def H2 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  ∃ b : ℕ, ∀ r ≥ b, ∀ i ≤ r,
    let n := T r+i
    let y := a (n+1)
    y ∉ pre n →
    (∀ z : ℤ, z ≠ y → |y-z| ≤ (r : ℤ)+1 → z ∈ pre n) →
    ∃ z : ℤ, z ≠ y ∧ z ∉ pre n ∧ 5*|y-z| ≤ 2*|y|

lemma long_jumps (B : ℤ) : ∃ n, B < |a n| := by
  let T := fun m : ℕ => m*(m+1)/2
  let m := 2*B.toNat
  have hl : t (T m+m+1) = m+1 := in_row _ _ le_rfl
  by_contra! h
  have h1 := abs_le.mp (h (T m+m))
  have h2 := abs_le.mp (h (T m+m+1))
  have hm : (2 : ℤ)*B < (m : ℤ)+1 := by unfold m; omega
  rw [step,hl] at h2
  split at h2 <;> rcases neg_one_pow_eq_or ℤ (T m+m) with s|s <;>
    rw [s] at h2 <;> simp only [mul_one,mul_neg_one] at h2 <;> omega

lemma eventually_new (b : ℕ) :
    let T := fun m : ℕ => m*(m+1)/2
    ∃ M, ∀ m ≥ M, ¬(∀ z ∈ pre (T m), z ∈ pre (T b)) := by
  intro T
  have inc : StrictMono T := tri_inc
  let S := (Finset.range (T b+1)).image fun i => |a i|
  have hs : S.Nonempty := ⟨|a 0|,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩⟩
  obtain ⟨n,hn⟩ := long_jumps (S.max' hs)
  refine ⟨n,?_⟩
  intro m hm h
  obtain ⟨i,hi,he⟩ := (mem_pre _ _).mp (h (a n)
    ((mem_pre _ _).mpr ⟨n,hm.trans (inc.id_le m),rfl⟩))
  rw [← he] at hn
  exact hn.not_ge (Finset.le_max' S _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩))

lemma last_change {l t : ℕ} (h : l ≤ t) :
    (∀ z ∈ pre t, z ∈ pre l) ∨
    (∃ n, l ≤ n ∧ n < t ∧ a (n+1) ∉ pre n ∧
      (∀ z ∈ pre t, z ≠ a (n+1) → z ∈ pre n)) := by
  induction t,h using Nat.le_induction with
  | base => exact .inl (fun _ hz => hz)
  | succ t ht ih =>
    by_cases f : a (t+1) ∉ pre t
    · refine .inr ⟨t,ht,by omega,f,?_⟩
      intro z hz ne
      obtain ⟨k,hk,ev⟩ := (mem_pre _ _).mp hz
      have lt : k ≤ t := by
        by_contra! bad
        rw [show k=t+1 by omega] at ev
        exact ne ev.symm
      exact (mem_pre _ _).mpr ⟨k,lt,ev⟩
    have old : a (t+1) ∈ pre t := not_not.mp f
    have back (z : ℤ) (hz : z ∈ pre (t+1)) : z ∈ pre t := by
      obtain ⟨k,hk,ev⟩ := (mem_pre _ _).mp hz
      rcases lt_or_eq_of_le hk with hl|rfl
      · exact (mem_pre _ _).mpr ⟨k,by omega,ev⟩
      · rwa [← ev]
    rcases ih with prev|⟨n,l',r',nf,hprev⟩
    · exact .inl (fun z hz => prev z (back _ hz))
    exact .inr ⟨n,l',by omega,nf,fun z hz => hprev z (back z hz)⟩

/-- A settled suffix may start in the middle of a row. Its corrected
endpoint is already fixed at the instant of the last new site. -/
lemma settled_suffix :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    let F := fun m i : ℕ => 4*a (T m+i) - (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) +
        (-1 : ℤ)^(T m)*(1-2*u m)
    ∀ r i m : ℕ, i ≤ r → r < m →
      (∀ z ∈ pre (T m), z ∈ pre (T r+i+1)) →
      C (r+1) = C m ∧
      (∀ j, i < j → j ≤ r+1 → F r j = 2*C m) ∧
      |C m-2*a (T r+i+1)| ≤ 2*((r : ℤ)+1) := by
  intro T u C F r i m hi hm h
  have inc : StrictMono T := tri_inc
  have et : T (r+1)=T r+(r+1) := tri_step r
  have hr : T (r+1) ≤ T m := inc.monotone hm
  have ep : C (r+1) = C m := (reverse_block (r+1) m hm
    (fun z hz _ => earlier (h z hz) (by change T r+i+1 ≤ T (r+1); omega))).1
  have aux (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ r+1) : F r j = F r (i+1) := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hji ih =>
      have mem : a (T r+j+1) ∈ pre (T m) := (mem_pre _ _).mpr ⟨_,by omega,rfl⟩
      have stay : a (T r+j+1) ∈ pre (T r+j) := earlier (h _ mem) (by omega)
      have ht : t (T r+j+1)=j+1 := in_row r j (by omega)
      rw [← ih (by omega)]
      unfold F
      rw [← Nat.add_assoc (T r) j 1, fallback _ stay, ht,pow_succ (-1 : ℤ) (T r+j)]
      push_cast
      ring
  have ef : F r (r+1) = 2*C (r+1) := (phase_ends r).2
  have ec := aux (r+1) (by omega) le_rfl
  rw [ef,ep] at ec
  refine ⟨ep,fun j hji hj => (aux j hji hj).trans ec.symm,?_⟩
  unfold F u at ec
  rw [← Nat.add_assoc (T r) i 1] at ec
  push_cast at ec
  rw [abs_le]
  split at ec <;> rcases neg_one_pow_eq_or ℤ (T r+i+1) with s|s <;>
    rcases neg_one_pow_eq_or ℤ (T r) with t|t <;>
      rw [s,t] at ec <;> simp only [one_mul,neg_one_mul] at ec <;> omega

/-- The last first visit through a late row m is within its own row
length of the final half-center. Immediately beforehand every other
site of the entire final prefix has already occurred. -/
theorem last_site (b : ℕ) :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    ∃ M : ℕ, ∀ m ≥ M, ∃ r ≥ b, ∃ i ≤ r,
      let n := T r+i
      let y := a (n+1)
      r < m ∧ y ∉ pre n ∧ |C m-2*y| ≤ 2*((r : ℤ)+1) ∧
      ∀ z ∈ pre (T m), z ≠ y → z ∈ pre n := by
  intro T u C
  have inc : StrictMono T := tri_inc
  obtain ⟨M,hM⟩ := eventually_new b
  refine ⟨max M b,?_⟩
  intro m hm
  rcases last_change (inc.monotone (show b ≤ m by omega)) with old|⟨n,lo,lt,f,prior⟩
  · exact (hM m (by omega) old).elim
  let r := Nat.findGreatest (fun r => T r ≤ n) n
  have low : b ≤ r := Nat.le_findGreatest (P := fun r => T r ≤ n)
    ((inc.id_le _).trans lo) lo
  have hnr : T r ≤ n := Nat.findGreatest_spec (P := fun r => T r ≤ n)
    (Nat.zero_le _) (by simp [T])
  have high : r < m := inc.lt_iff_lt.mp (hnr.trans_lt lt)
  have next : n < T (r+1) := by
    by_contra! he
    have h' : r+1 ≤ r := Nat.le_findGreatest (P := fun r => T r ≤ n)
      ((inc.id_le _).trans he) he
    omega
  let i := n-T r
  have eq : T r+i=n := Nat.add_sub_of_le hnr
  have ht : T (r+1)=T r+(r+1) := tri_step r
  have hi : i ≤ r := by omega
  have settled : ∀ z ∈ pre (T m), z ∈ pre (T r+i+1) := by
    rw [eq]
    intro z hz
    by_cases e : z = a (n+1)
    · exact (mem_pre _ _).mpr ⟨n+1,le_rfl,e.symm⟩
    · exact earlier (prior z hz e) (by omega)
  have dist : |C m-2*a (T r+i+1)| ≤ 2*((r : ℤ)+1) :=
    (settled_suffix r i m hi high settled).2.2
  rw [eq] at dist
  refine ⟨r,low,i,hi,?_⟩
  rw [eq]
  exact ⟨high,f,dist,prior⟩

/-- The two estimates give a uniform bound with no asymptotic slack. -/
theorem uniform (h₁ : H1) (h₂ : H2) :
    let T := fun m : ℕ => m*(m+1)/2
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
    ∃ M : ℕ, ∀ m ≥ M, |a (T m)| < 2*(m : ℤ) →
      ∃ z : ℤ, z ∉ pre (T m) ∧ |C m-2*z| ≤ 4*(m : ℤ) := by
  intro T u C
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨c,hc⟩ := h₂
  obtain ⟨M,hM⟩ := last_site (max b c)
  refine ⟨M,?_⟩
  intro m hm ha
  have bound : |C m| ≤ 5*(m : ℤ) := center_bound m ha
  obtain ⟨r,hr,i,hi,lt,first,dist,prior⟩ := hM m hm
  let n := T r+i
  let y := a (n+1)
  change |C m-2*y| ≤ 2*((r : ℤ)+1) at dist
  change ∀ z ∈ pre (T m), z ≠ y → z ∈ pre n at prior
  have ex : ∃ z : ℤ, z ≠ y ∧ z ∉ pre n ∧ |y-z| ≤ 2*(m : ℤ)-((r : ℤ)+1) := by
    by_cases isolated : ∀ z : ℤ, z ≠ y → |y-z| ≤ (r : ℤ)+1 → z ∈ pre n
    · have far : 9*((r : ℤ)+1) ≤ 2*|y| := hb r (by omega) i hi first isolated
      obtain ⟨z,ne,missing,close⟩ := hc r (by omega) i hi first isolated
      change 5*|y-z| ≤ 2*|y| at close
      have loc : 2*|y| ≤ 5*(m : ℤ)+2*((r : ℤ)+1) := by
        rw [abs_le] at bound dist
        rcases le_total 0 y with pos|neg
        · rw [abs_of_nonneg pos]; omega
        · rw [abs_of_nonpos neg]; omega
      exact ⟨z,ne,missing,by omega⟩
    · push Not at isolated
      obtain ⟨z,ne,close,missing⟩ := isolated
      exact ⟨z,ne,missing,by omega⟩
  obtain ⟨z,ne,missing,close⟩ := ex
  refine ⟨z,fun old => missing (prior z old ne),?_⟩
  rw [abs_le] at close dist ⊢
  omega

theorem main : H1 → H2 → OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ q
  obtain ⟨M,hM⟩ := uniform h₁ h₂
  refine ⟨M,?_⟩
  intro m hm ha
  obtain ⟨z,hz,dist⟩ := hM m hm ha
  refine ⟨z,hz,?_⟩
  let T := fun m : ℕ => m*(m+1)/2
  let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
  let C := fun m : ℕ => 2*a (T m) - (-1 : ℤ)^(T m)*u m
  change (q : ℤ)*|C m-2*z| ≤ (4*(q : ℤ)+1)*(m : ℤ)
  change |C m-2*z| ≤ 4*(m : ℤ) at dist
  nlinarith [mul_le_mul_of_nonneg_left dist (by omega : 0 ≤ (q : ℤ))]

end OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H1_R1
