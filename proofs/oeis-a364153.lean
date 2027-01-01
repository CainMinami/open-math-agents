import OMAStatements.S_oeis_a364153
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a364153 Finset

-- Divide each sum of two marks by 2p to recover the sum of the
-- indices. Their squares modulo p then recover the unordered pair.
theorem OMA.solution : type_of% @OMA.S_oeis_a364153.main := by
  refine ⟨6,3,fun n hn => ?_⟩
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  let f (i : ℕ) := 2*p*i + i^2%p
  have rem (i : ℕ) := Nat.mod_lt (i^2) hp.pos
  have step (i : ℕ) : f i < f (i+1) ∧ f (i+1)-f i ≤ 3*p-1 := by
    have := rem i
    have := rem (i+1)
    unfold f
    rw [Nat.mul_succ]
    omega
  suffices a n ≤ 3*p-1 by omega
  apply Nat.sInf_le
  refine ⟨by omega,fun k => f (k+1)-f k,fun k _ => ⟨Nat.sub_pos_of_lt (step k).1,(step k).2⟩,?_⟩
  intro i j k l ij jn kl ln h
  have t := congrArg (Nat.cast (R:=ℤ)) h
  simp only [Nat.cast_sum,show ∀ i, ((f (i+1)-f i:ℕ):ℤ)=(f (i+1):ℤ)-f i from fun i => Nat.cast_sub (step i).1.le,sum_Icc_sub ij (fun m => (f m:ℤ)),sum_Icc_sub kl (fun m => (f m:ℤ))] at t
  have eq : f (j+1)+f k=f (l+1)+f i := by omega
  have div (u v) : (f u+f v)/(2*p)=u+v := by
    rw [show f u+f v=2*p*(u+v)+(u^2%p+v^2%p) by unfold f; ring,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by have := rem u; have := rem v; omega),add_zero]
  have e := congrArg (·/(2*p)) eq
  rw [div,div] at e
  have s := congrArg (Nat.cast (R:=ZMod p)) e
  have q := congrArg (Nat.cast (R:=ZMod p)) eq
  simp [f,ZMod.natCast_mod] at s q
  have d : (2:ZMod p) ≠ 0 := by
    rw [Ne,← Nat.cast_two,ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have z : (2:ZMod p)*(((j:ZMod p)+1-(l+1))*((j:ZMod p)+1-i))=0 := by
    linear_combination q + ((j:ZMod p)+1-k-(l+1)-i)*s
  have inj {u v : ℕ} (h : (u:ZMod p)=v) (a : u<p) (b : v<p) :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt a b
  rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left d) with h|h
  · have := inj (u:=j+1) (v:=l+1) (by simpa using sub_eq_zero.mp h) (by omega) (by omega)
    omega
  · have := inj (u:=j+1) (v:=i) (by simpa using sub_eq_zero.mp h) (by omega) (by omega)
    omega
