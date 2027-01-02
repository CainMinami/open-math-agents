import OMAStatements.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001
import Mathlib

/-! Reduction by uniform coin preparation and reversible evaluation.

H1 expands a clean register into a uniform sum of basis states. H2 shows
that distinguishable basis outputs have the classical acceptance fraction.
H3 asks for a uniform reversible implementation of each deterministic verifier
on basis inputs. H4 leaves the opposite inclusion as a separate question. -/

open OMA.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001

namespace OMA.R_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001_R1

def H1 : Prop := ∀ (m k : ℕ) (x : List Bool), x.length + k ≤ m →
    let ket := fun (w : List Bool) =>
      (Pi.single (fun j : Fin m => w.getD j.val false) (1 : ℂ) : (Fin m → Bool) → ℂ)
    (List.ofFn fun i : Fin k => Gate.hadamard (x.length + i.val)).foldl
      (fun ψ g => (g.matrix m).mulVec ψ) (ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ k • ∑ r : Fin k → Bool, ket (x ++ List.ofFn r)

def H2 : Prop := ∀ (m k : ℕ) (R : List Gate) (v : (Fin k → Bool) → (Fin m → Bool) → ℂ)
    (u : (Fin k → Bool) → (Fin m → Bool)) (f : (Fin k → Bool) → Bool),
    Function.Injective u → (∀ r, wire (u r) 0 = f r) →
    (∀ r, R.foldl (fun ψ g => (g.matrix m).mulVec ψ) (v r) = Pi.single (u r) 1) →
    let ψ := R.foldl (fun ψ g => (g.matrix m).mulVec ψ)
      (((Real.sqrt 2 : ℂ)⁻¹) ^ k • ∑ r, v r)
    (∑ b : Fin m → Bool, if wire b 0 then ‖ψ b‖ ^ 2 else 0) =
      ((Finset.univ.filter fun r => f r = true).card : ℝ) / (2:ℝ)^k

def H3 : Prop := ∀ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode Computability.encodeBool V) →
    ∃ Q : ℕ → Circuit,
      Nonempty (Turing.TM2ComputableInPolyTime Computability.unaryEncodeNat
        (Computability.encodingList Bool).encode fun n => (Q n).code) ∧
      ∀ x : List Bool,
        let C := Q x.length
        let k := q.eval x.length
        C.FitsInput x.length ∧ x.length + k ≤ C.width ∧
        ∃ (R : List Gate) (u : (Fin k → Bool) → Fin C.width → Bool),
          C.gates = (List.ofFn fun i : Fin k => Gate.hadamard (x.length + i.val)) ++ R ∧
          Function.Injective u ∧
          (∀ r, wire (u r) 0 = V (x, List.ofFn r)) ∧
          ∀ r, R.foldl (fun ψ g => (g.matrix C.width).mulVec ψ)
            (Pi.single (fun j : Fin C.width => (x ++ List.ofFn r).getD j.val false) (1:ℂ)) =
              Pi.single (u r) 1

def H4 : Prop := BQP ⊆ BPP

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001.main := by
  intro hcoins hmeasure hcompile hreverse
  apply Set.Subset.antisymm _ hreverse
  rintro L ⟨q,V,hV,hacc⟩
  obtain ⟨Q,hQ,himpl⟩ := hcompile q V hV
  refine ⟨Q,hQ,?_⟩
  intro x
  let k := q.eval x.length
  let C := Q x.length
  let f := fun r : Fin k → Bool => V (x, List.ofFn r)
  let v := fun (r : Fin k → Bool) =>
    (Pi.single (fun j : Fin C.width => (x ++ List.ofFn r).getD j.val false)
      (1 : ℂ) : (Fin C.width → Bool) → ℂ)
  obtain ⟨hfit,hw,R,u,hg,hu,hf,hR⟩ := himpl x
  let a := (Finset.univ.filter fun r => f r = true).card
  let b := (Finset.univ.filter fun r => f r = false).card
  have hcount : a + b = 2 ^ k := by
    simpa [a,b,Fintype.card_fun] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun r => f r = true)
  have hprob : C.acceptProb x = (a : ℝ) / (2:ℝ)^k := by
    have hp := hmeasure C.width k R v u f hu hf hR
    have hψ := hcoins C.width k x hw
    have he : (fun z => if z = (fun j : Fin C.width => x.getD j.val false)
        then (1 : ℂ) else 0) =
        Pi.single (fun j : Fin C.width => x.getD j.val false) (1 : ℂ) := by
      funext z
      simp [Pi.single_apply]
    change C.gates = _ at hg
    unfold Circuit.acceptProb Circuit.finalState
    simp only [hg, List.foldl_append, he]
    dsimp only at hψ
    rw [hψ]
    exact hp
  refine ⟨hfit, ?_, ?_⟩
  · intro hx
    change (2/3 : ℝ) ≤ C.acceptProb x
    rw [hprob, div_le_div_iff₀ (by norm_num) (by positivity), mul_comm (a:ℝ)]
    have hh : 2 * 2 ^ k ≤ 3 * a := (hacc x).1 hx
    exact_mod_cast hh
  · intro hx
    change C.acceptProb x ≤ (1/3 : ℝ)
    rw [hprob, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have hh : 2 * 2 ^ k ≤ 3 * b := (hacc x).2 hx
    have hh' : a * 3 ≤ 2 ^ k := by omega
    exact_mod_cast hh'

end OMA.R_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001_R1
