import OMAReductions.R_seese_conjecture_R1
import Mathlib

open OMA.S_seese_conjecture
open OMA.R_seese_conjecture_R1

private theorem exprAdj_irrefl {k : ℕ} : ∀ (e : Expr k) (x : VExpr e), ¬ exprAdj e x x
  | .empty, x => Empty.elim x
  | .single _, _ => fun h => h
  | .union a _, Sum.inl x => exprAdj_irrefl a x
  | .union _ b, Sum.inr y => exprAdj_irrefl b y
  | .relabel _ _ e, x => exprAdj_irrefl e x
  | .addEdges _ _ e, x => fun h => by
    rcases h with h1 | ⟨hne, _, _⟩
    · exact exprAdj_irrefl e x h1
    · exact hne rfl

private theorem exprAdj_symm {k : ℕ} : ∀ (e : Expr k) (x y : VExpr e),
    exprAdj e x y → exprAdj e y x
  | .empty, x, _, _ => Empty.elim x
  | .single _, _, _, h => h
  | .union a _, Sum.inl x, Sum.inl y, h => exprAdj_symm a x y h
  | .union _ b, Sum.inr x, Sum.inr y, h => exprAdj_symm b x y h
  | .union _ _, Sum.inl _, Sum.inr _, h => h
  | .union _ _, Sum.inr _, Sum.inl _, h => h
  | .relabel _ _ e, x, y, h => exprAdj_symm e x y h
  | .addEdges _ _ e, x, y, h => by
    rcases h with h1 | ⟨hne, hij, hlab⟩
    · exact Or.inl (exprAdj_symm e x y h1)
    · refine Or.inr ⟨hne.symm, hij, ?_⟩
      rcases hlab with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
      · exact Or.inl ⟨hy, hx⟩

theorem OMA.solution : OMA.R_seese_conjecture_R1.H1 := by
  refine ⟨fun e x => exprAdj_irrefl e x, fun e x y h => exprAdj_symm e x y h, ?_, ?_⟩
  · intro k G
    refine ⟨Expr.empty, ⟨Fin.elim0, Empty.elim, fun i => Fin.elim0 i, fun e => Empty.elim e⟩, ?_⟩
    intro u; exact Fin.elim0 u
  · intro k hk G
    refine ⟨Expr.single ⟨0, hk⟩,
      ⟨fun _ => (), fun _ => ⟨0, by omega⟩, fun i => Fin.ext (by omega), fun _ => rfl⟩, ?_⟩
    intro u v
    have huv : u = v := Fin.ext (by omega)
    subst huv
    simp [exprAdj]
