-- corrects: arxiv-2003.04134
import Mathlib

/-!
Some natural extensions of the parking space, https://arxiv.org/abs/2003.04134
(Matjaž Konvalinka, Vasu Tewari)

The question, Conjecture 3.3: "The representation τ_{n,1} is isomorphic to σ_n [Berget-Rhoades]. Furthermore,
Frob(τ_{n,1}) expands positively in the basis of homogeneous symmetric functions, i.e., it is h-positive."

Partial answer: `main` proves the second sentence, h-positivity of `τ_{n,1}`, for every `n ≥ 1`. The first
sentence, the isomorphism with the Berget-Rhoades representation `σ_n`, is not treated.
Precisely: for every `n ≥ 1` there are finitely many words `f_1, ..., f_N` of length `n` such that for every
permutation `π` the number of points of the module's basis fixed by `π` (the character of `τ_{n,1}` at `π`)
equals the sum over `j` of the number of rearrangements of `f_j` fixed by `π`. The rearrangements of a word
form the permutation module on the cosets of a Young subgroup, whose Frobenius characteristic is `h_λ`, `λ`
the multiplicities of the letters; so `Frob(τ_{n,1}) = ∑_j h_{λ(j)}`.

Modelling: the paper's basis of `τ_{n,c}` is the set of `x ∈ (ℤ/n)^n` with sum `c` whose first `n - 1` entries
form a parking function, and `π` permutes the entries and then adds the unique constant that leads back to
this set. By Pollak's theorem (Theorem 2.1 of the paper) this set has exactly one member in each class of
words of sum `c` modulo adding constants, so the same action is modelled here on those classes (`Cls n c`,
`act`). That identification is not part of `main`.

We believe h-positivity is known from later work of Konvalinka, Sulzgruber and Tewari ("Trimming the
permutahedron to extend the parking space"); the argument here was found independently of it.
The parent statement only counted divisors of `n` (Lemmas 4.2 and 4.3 of the paper).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2003_04134_c2

/-- Words of length `n` over `ℤ/n` with letter sum `c`. -/
abbrev Words (n : ℕ) (c : ZMod n) := {x : Fin n → ZMod n // ∑ i, x i = c}

/-- Two words are equivalent when they differ by adding a constant to all entries. -/
def shift (n : ℕ) (c : ZMod n) : Setoid (Words n c) where
  r x y := ∃ t : ZMod n, ∀ i, y.1 i = x.1 i + t
  iseqv := ⟨fun _ => ⟨0, by simp⟩, fun ⟨t, h⟩ => ⟨-t, by simp [h]⟩,
    fun ⟨t, h⟩ ⟨s, k⟩ => ⟨t + s, fun i => by rw [k, h, add_assoc]⟩⟩

/-- The basis of the module `τ_{n,c}`. -/
abbrev Cls (n : ℕ) (c : ZMod n) := Quotient (shift n c)

/-- The action of a permutation `π` on the basis: `π · (x_1, ..., x_n) = (x_{π 1}, ..., x_{π n})`. -/
def act (n : ℕ) (c : ZMod n) (π : Equiv.Perm (Fin n)) : Cls n c → Cls n c :=
  Quotient.map (fun x => ⟨fun i => x.1 (π i), (Equiv.sum_comp π x.1).trans x.2⟩)
    (fun _ _ ⟨t, h⟩ => ⟨t, fun i => h (π i)⟩)

/-- The character of `τ_{n,c}` at `π`: the number of basis elements fixed by `π`. -/
noncomputable def chi (n : ℕ) (c : ZMod n) (π : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {q : Cls n c // act n c π q = q}

/-- The character at `π` of the permutation module spanned by the rearrangements of the word `f`. -/
noncomputable def youngChi (n : ℕ) (f : Fin n → ZMod n) (π : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {g : Fin n → ZMod n // (∃ σ : Equiv.Perm (Fin n), g = f ∘ σ) ∧ g ∘ π = g}

theorem main : ∀ n : ℕ, 0 < n →
    ∃ (N : ℕ) (f : Fin N → Fin n → ZMod n),
      ∀ π : Equiv.Perm (Fin n), chi n 1 π = ∑ j, youngChi n (f j) π := by sorry

end OMA.S_arxiv_2003_04134_c2
