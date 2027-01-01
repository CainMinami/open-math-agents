import OMAStatements.S_mo_233393_c2

open OMA.S_mo_233393_c2
namespace CommutatorProof

lemma transport {G : Type} [Group G] (ρ : ℕ → G) (s : Term) :
    FreeGroup.lift ρ (eval 1 bracket FreeGroup.of s) = eval 1 bracket ρ s := by
  induction s with
  | var i => simp [eval]
  | unit => simp [eval]
  | br s t ih ik =>
    simp only [eval, bracket, map_mul, map_inv, ih, ik]

inductive M where
  | o | a | b | c
  deriving DecidableEq

open M
def op : M → M → M
  | a, c => a
  | b, a => c
  | c, a => a
  | _, _ => o

lemma model : laws o op := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> decide
  · intro x y
    cases x <;> cases y <;> decide
  · intro x y z
    cases x <;> cases y <;> cases z <;> decide

open Term
def p := br (var 0) (var 1)
def q := br (var 2) (br (var 1) (var 0))
def r := br (var 2) p

end CommutatorProof
open CommutatorProof

theorem OMA.solution : type_of% @OMA.S_mo_233393_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    constructor
    · intro h
      exact congrArg FreeGroup.toWord (h (FreeGroup ℕ) FreeGroup.of)
    · intro h G inst ρ
      have he := congrArg FreeGroup.mk h
      simp only [word, FreeGroup.mk_toWord] at he
      rw [← transport ρ s, ← transport ρ t, he]
  · intro G inst
    refine ⟨?_, ?_, ?_⟩
    · intro x
      unfold bracket
      exact ⟨by group, by group, by group⟩
    · intro x y
      unfold bracket
      group
    · intro x y z
      dsimp only [bracket]
      exact ⟨by group, by group⟩
  · refine ⟨.br (.br p q) r, .br q r, ?_, M, M.o, op,
      (fun i => match i with | 0 => M.c | 1 => M.a | _ => M.b), model, ?_⟩
    · intro G inst ρ
      simp only [p, q, r, eval, bracket]
      group
    · decide
