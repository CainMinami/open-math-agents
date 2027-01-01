-- corrects: mo-241776
import Mathlib

/-!
MathOverflow 241776, Kim Morrison. The fibres of color are the blocks.
Use GAP Reference Manual §§40.9-2 and 39.9-5. The following GAP function
takes a finite group, a list of block labels on [1..n], and a Boolean
function ok(g,i,j) for membership of block j in Y(g,i). Each returned
homomorphism h encodes the left action (g,x) ↦ x^Inverse(Image(h,g))
since GAP permutations act on the right.

ConstrainedReps := function(G,col,ok)
  local pts,S,B,out,f,C,d,p,h,gs;
  pts := [1..Length(col)];
  S := SymmetricGroup(Length(col));
  B := S;
  for d in Set(col) do
    B := Stabilizer(B,Filtered(pts,x -> col[x]=d),OnSets);
  od;
  gs := Elements(G);
  out := [];
  for f in AllHomomorphismClasses(G,S) do
    C := Centralizer(S,Image(f));
    for d in DoubleCosetRepsAndSizes(S,C,B) do
      p := d[1];
      h := f * InnerAutomorphism(S,p);
      if ForAll(gs,g -> ForAll(pts,x ->
          ok(g,col[x],col[x^Inverse(Image(h,g))]))) then
        Add(out,h);
      fi;
    od;
  od;
  return out;
end;

Lean verifies the reduction using the two library routines' mathematical
output contracts. Neither routine takes the image constraints. Cost can
still depend on the number of unconstrained block orbits.
-/

namespace OMA.S_mo_241776_c2

variable {G X I : Type} [Group G]

abbrev Act (G X : Type) [Group G] := G →* Equiv.Perm X

def twist (a : Act G X) (p : Equiv.Perm X) : Act G X :=
  (MulAut.conj p⁻¹).toMonoidHom.comp a

def preserves (color : X → I) (p : Equiv.Perm X) : Prop :=
  ∀ x, color (p x) = color x

def same (color : X → I) (a b : Act G X) : Prop :=
  ∃ p, preserves color p ∧ twist a p = b

def conjugate (a b : Act G X) : Prop := ∃ p, twist a p = b

def doubleCoset (color : X → I) (a : Act G X) (p q : Equiv.Perm X) : Prop :=
  ∃ c b : Equiv.Perm X, (∀ g, c * a g = a g * c) ∧ preserves color b ∧ q = c * p * b

def transversal {A : Type} (r : A → A → Prop) (l : List A) : Prop :=
  l.Pairwise (fun x y => ¬ r x y) ∧ ∀ y, ∃ x ∈ l, r x y

def gapData (color : X → I) (hs : List (Act G X))
    (ds : Act G X → List (Equiv.Perm X)) : Prop :=
  transversal conjugate hs ∧ ∀ a ∈ hs, transversal (doubleCoset color a) (ds a)

def permitted (color : X → I) (ok : G → I → I → Bool) (a : Act G X) : Prop :=
  ∀ g x, ok g (color x) (color (a g x)) = true

def representatives [Fintype G] [Fintype X] (color : X → I) (ok : G → I → I → Bool)
    (hs : List (Act G X)) (ds : Act G X → List (Equiv.Perm X)) : List (Act G X) :=
  (hs.flatMap fun a => (ds a).map (twist a)).filter fun a =>
    decide (∀ g x, ok g (color x) (color (a g x)) = true)

theorem main : ∀ (G X I : Type) [Group G] [Fintype G] [Fintype X]
    (color : X → I) (ok : G → I → I → Bool),
    (∃ hs ds, gapData (G := G) color hs ds) ∧
    ∀ hs ds, gapData (G := G) color hs ds →
      let out := representatives color ok hs ds
      (∀ a ∈ out, permitted color ok a) ∧
      out.Pairwise (fun a b => ¬ same color a b) ∧
      ∀ a, permitted color ok a → ∃ b ∈ out, same color b a := by
  sorry

end OMA.S_mo_241776_c2
