import OMAStatements.S_oeis_a379548
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice

open Set OMA.S_oeis_a379548

noncomputable def sel (x : ℕ) := sInf {p : ℕ | p.Prime ∧ ¬p∣x}

noncomputable def build : ℕ → ℕ
  | 0 => 1
  | n+1 => sInf {m : ℕ | 0<m ∧ Squarefree m ∧ sel (build n) ∣ m ∧ ∀ i, ∀ _ : i≤n, build i ≠ m}
termination_by n => n
decreasing_by all_goals omega

theorem large {x : ℕ} (h : 0<x) (s : Squarefree x) (B : ℕ) :
    ∃ r : ℕ, r.Prime ∧ B<r ∧ B<x*r ∧ Squarefree (x*r) := by
  obtain ⟨r,l,p⟩ := Nat.exists_infinite_primes (B+x+1)
  have := Nat.le_mul_of_pos_left r h
  have c := p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h (by omega))
  exact ⟨r,p,by omega,by omega,(Nat.squarefree_mul c.symm).mpr ⟨s,p.squarefree⟩⟩

theorem construction (n : ℕ) : IsLeast {p : ℕ | p.Prime ∧ ¬p∣build n} (sel (build n)) ∧
    IsLeast {m : ℕ | 0<m ∧ Squarefree m ∧ sel (build n) ∣ m ∧ ∀ i ≤ n, build i ≠ m}
      (build (n+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h : 0 < build n := by
      cases n with
      | zero => simp [build]
      | succ k => exact (ih k (by omega)).2.1.1
    have p : IsLeast {p : ℕ | p.Prime ∧ ¬p∣build n} (sel (build n)) := by
      obtain ⟨r,l,t⟩ := Nat.exists_infinite_primes (build n+1)
      exact ⟨Nat.sInf_mem ⟨r,t,Nat.not_dvd_of_pos_of_lt h l⟩,fun _ u => Nat.sInf_le u⟩
    obtain ⟨r,_,_,l,s⟩ := large p.1.1.pos p.1.1.squarefree ((Finset.range (n+1)).sup build)
    rw [build]
    refine ⟨p, Nat.sInf_mem ⟨_,by omega,s,dvd_mul_right _ r,?_⟩,fun _ u => Nat.sInf_le u⟩
    exact fun i e => ne_of_lt (lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr (by omega))) l)

theorem OMA.solution : type_of% @OMA.S_oeis_a379548.main := by
  classical
  constructor
  · exact ⟨build,by rw [build],fun n => ⟨_,construction n⟩⟩
  rintro a ⟨z,h⟩
  choose p hp step using h
  have diff {i j} (l : i<j) : a i ≠ a j := by
    obtain _|j := j
    · omega
    exact (step j).1.2.2.2 i (by omega)
  have inj : Function.Injective a := fun i j e => le_antisymm
    (le_of_not_gt fun l => diff l e.symm) (le_of_not_gt fun l => diff l e)
  have prime (i) := (hp i).1.1
  let R (q : ℕ) := {i | p i=q}.Infinite
  have full {q x : ℕ} (r : R q) (l : 0<x) (s : Squarefree x) (d : q ∣ x) : x ∈ range a := by
    by_contra m
    apply r.image (inj.comp Nat.succ_injective).injOn
    refine (finite_Iic x).subset ?_
    rintro _ ⟨i,e,rfl⟩
    exact (step i).2 ⟨l,s,by rwa [show p i=q from e],fun j _ t => m ⟨j,t⟩⟩
  -- A recurring selector forces every possible next selector.
  -- Multiplication by a fresh large prime leaves the first missing prime unchanged.
  have force {q d t : ℕ} (r : R q) (l : 0<d) (s : Squarefree d) (v : q ∣ d)
      (pt : t.Prime) (w : ¬t∣d) (u : ∀ x : ℕ, x.Prime → x<t → x∣d) : R t := by
    intro f
    obtain ⟨B,H⟩ := (f.image a).bddAbove
    obtain ⟨x,px,b,k,g⟩ := large l s (B+t)
    obtain ⟨i,e⟩ := full r (by omega : 0<d*x) g (dvd_mul_of_dvd_left v _)
    have m : p i = t := by
      apply le_antisymm
      · refine (hp i).2 ⟨pt,?_⟩
        rw [e,pt.dvd_mul]
        exact not_or.mpr ⟨w,fun y => (Nat.dvd_prime px).mp y |>.elim pt.ne_one (by omega)⟩
      exact le_of_not_gt fun a => (hp i).1.2 (by rw [e]; exact dvd_mul_of_dvd_left (u _ (prime i) a) _)
    have := H (show a i ∈ a '' {j | p j=t} from ⟨i,m,rfl⟩)
    omega
  have two : R 2 := by
    intro f
    have b : (range p).Finite := by
      apply ((f.image a).insert 2).subset
      rintro _ ⟨i,rfl⟩
      by_cases t : p i=2
      · exact Or.inl t
      have seen : p i ∈ range a := by
        by_contra m
        have h := step i
        exact m ⟨i+1,le_antisymm (h.2 ⟨(prime i).pos,(prime i).squarefree,dvd_rfl,fun j _ e => m ⟨j,e⟩⟩)
          (Nat.le_of_dvd h.1.1 h.1.2.2.1)⟩
      obtain ⟨j,e⟩ := seen
      have v : p j ≤ 2 := (hp j).2 ⟨Nat.prime_two,by rw [e]; exact fun l => ((Nat.dvd_prime (prime i)).mp l).elim (by decide) (Ne.symm t)⟩
      exact Or.inr ⟨j,le_antisymm v (prime j).two_le,e⟩
    let _ := b.fintype
    obtain ⟨⟨q,i,rfl⟩,u⟩ := Finite.exists_infinite_fiber (fun j => (⟨p j,j,rfl⟩ : range p))
    have r : R (p i) := (infinite_coe_iff.mp u).mono fun j e =>
      congrArg Subtype.val (show (⟨p j,j,rfl⟩ : range p)=⟨p i,i,rfl⟩ from e)
    have t : p i ≠ 2 := fun e => (show R 2 by rwa [← e]) f
    exact force r (prime i).pos (prime i).squarefree dvd_rfl Nat.prime_two
      (fun l => ((Nat.dvd_prime (prime i)).mp l).elim (by decide) (Ne.symm t))
      (fun x hx e => (e.not_ge hx.two_le).elim) f
  have all (q : ℕ) (g : q.Prime) : R q := by
    by_cases e : q=2
    · rwa [e]
    have := g.two_le
    exact force two (primorial_pos (q-1)) (squarefree_primorial _)
      (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) g
      (fun d => by have := g.dvd_primorial_iff.mp d; omega)
      (fun x h t => h.dvd_primorial_iff.mpr (by omega))
  refine ⟨inj,Set.ext fun x => ⟨?_,fun ⟨l,s⟩ => ?_⟩⟩
  · rintro ⟨_|i,rfl⟩
    · simp [z]
    exact ⟨(step i).1.1,(step i).1.2.1⟩
  by_cases u : x=1
  · exact ⟨0,z.trans u.symm⟩
  obtain ⟨q,pq,d⟩ := Nat.exists_prime_and_dvd u
  exact full (all q pq) l s d
