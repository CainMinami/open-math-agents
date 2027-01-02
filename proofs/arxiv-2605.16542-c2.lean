import OMAStatements.S_arxiv_2605_16542_c2
import Mathlib

namespace ArxivFolkman

open OMA.S_arxiv_2605_16542_c2

/-- Pentagon colouring of the pairs of residues mod 5. -/
def pent (a b : ℕ) : Bool := decide ((a + 5 - b) % 5 = 1 ∨ (a + 5 - b) % 5 = 4)

lemma pent_symm (a b : ℕ) (ha : a < 5) (hb : b < 5) : pent a b = pent b a := by
  unfold pent
  congr 1
  apply propext
  omega

lemma pent_ok : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    ¬ (pent a b = pent b c ∧ pent b c = pent a c) := by decide

lemma small (n : ℕ) (hn : n ≤ 5) (G : SimpleGraph (Fin n)) : ¬ Arrows33 G := by
  intro h
  let c : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y => pent x.val y.val,
    fun x y => pent_symm _ _ (by omega) (by omega)⟩
  obtain ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩ := h c
  have := pent_ok ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ⟨z.val, by omega⟩
    (by intro e; apply hxy.ne; ext; simpa using congrArg Fin.val e)
    (by intro e; apply hyz.ne; ext; simpa using congrArg Fin.val e)
    (by intro e; apply hxz.ne; ext; simpa using congrArg Fin.val e)
  exact this ⟨h1, h2⟩

/-- Index of the pair {x, y} among the 15 pairs of Fin 6, lexicographically. -/
def pidx (x y : Fin 6) : ℕ :=
  let i := (min x y).val
  let j := (max x y).val
  i * (11 - i) / 2 + (j - i - 1)

lemma pidx_symm (x y : Fin 6) : pidx x y = pidx y x := by
  simp only [pidx, min_comm, max_comm]

/-- For each missing pair {u, v}, a 2-colouring of the other 14 edges of K_6 (bit k of the
mask colours the k-th pair) with no monochromatic triangle; found by exhaustive search. -/
def mask (u v : Fin 6) : ℕ :=
  [7064, 7060, 7050, 7045, 7043, 7000, 6840, 6745, 6713, 5496, 4954, 4474, 1852, 1404, 956].getD
    (pidx u v) 0

def col (u v x y : Fin 6) : Bool := Nat.testBit (mask u v) (pidx x y)

lemma col_symm (u v x y : Fin 6) : col u v x y = col u v y x := by
  simp only [col, pidx_symm x y]

lemma table : ∀ u v x y z : Fin 6, u ≠ v → x ≠ y → y ≠ z → x ≠ z →
    pidx x y ≠ pidx u v → pidx y z ≠ pidx u v → pidx x z ≠ pidx u v →
    ¬ (col u v x y = col u v y z ∧ col u v y z = col u v x z) := by
  decide +kernel

lemma pidx_inj : ∀ x y u v : Fin 6, x ≠ y → u ≠ v → pidx x y = pidx u v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  decide +kernel

lemma six (G : SimpleGraph (Fin 6)) (hG : HFree G) : ¬ Arrows33 G := by
  intro h
  have hmiss : ∃ u v : Fin 6, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hc
    push Not at hc
    apply hG
    refine ⟨Fin.castSucc, Fin.castSucc_injective 5, fun i j hij => ?_⟩
    exact hc _ _ (by simpa using hij.ne)
  obtain ⟨u, v, huv, hnot⟩ := hmiss
  let c : Sym2 (Fin 6) → Bool := Sym2.lift ⟨fun x y => col u v x y, fun x y => col_symm u v x y⟩
  obtain ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩ := h c
  have avoid : ∀ p q : Fin 6, G.Adj p q → pidx p q ≠ pidx u v := by
    intro p q hpq e
    rcases pidx_inj p q u v hpq.ne huv e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hpq
    · exact hnot hpq.symm
  exact table u v x y z huv hxy.ne hyz.ne hxz.ne (avoid _ _ hxy) (avoid _ _ hyz)
    (avoid _ _ hxz) ⟨h1, h2⟩

end ArxivFolkman

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16542_c2.main :=
  ⟨ArxivFolkman.small, ArxivFolkman.six⟩
