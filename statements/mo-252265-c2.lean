-- corrects: mo-252265
import Mathlib

/-!
https://mathoverflow.net/questions/252265
采用复点的通常拓扑。按原题的 all，标准抛物子群包括 G 本身。
在忠实矩阵表示中，代数子群由 GL 内的多项式方程定义。
-/
namespace OMA.S_mo_252265_c2
noncomputable section
open CategoryTheory

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev GLC (d : ℕ) := (Mat d)ˣ
abbrev Sub (d : ℕ) := Subgroup (GLC d)
variable {d : ℕ}

def Algebraic (P : Sub d) : Prop :=
  ∃ E : Set (MvPolynomial (Fin d × Fin d) ℂ), ∀ g : GLC d,
    g ∈ P ↔ ∀ p ∈ E, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p = 0

def ConnectedAlg (P : Sub d) : Prop :=
  Algebraic P ∧ IsConnected ((fun g : GLC d => g.val) '' (P : Set (GLC d)))

/-- 连通正规幺幂代数子群均平凡。 -/
def Reductive (G : Sub d) : Prop :=
  ∀ U : Sub d, U ≤ G → ConnectedAlg U →
    (∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∀ u ∈ U, IsNilpotent (u.val - 1)) → U = ⊥

def Torus (T : Sub d) : Prop :=
  ConnectedAlg T ∧ ∃ s : GLC d, ∀ t ∈ T, ∀ i j : Fin d,
    i ≠ j → (s * t * s⁻¹).val i j = 0

def BorelPair (G B T : Sub d) : Prop :=
  B ≤ G ∧ ConnectedAlg B ∧ Group.IsSolvable B ∧
  (∀ H : Sub d, B ≤ H → H ≤ G → ConnectedAlg H → Group.IsSolvable H → H = B) ∧
  T ≤ B ∧ Torus T ∧ (∀ H : Sub d, T ≤ H → H ≤ G → Torus H → H = T)

abbrev Parabolic (G B : Sub d) := {P : Sub d // B ≤ P ∧ P ≤ G ∧ Algebraic P}

def whole {G B : Sub d} (h : ConnectedAlg G) (b : B ≤ G) : Parabolic G B :=
  ⟨G, b, le_rfl, h.1⟩

abbrev V (n : SimplexCategory) := Fin (n.len + 1)
abbrev ΔR (n : SimplexCategory) := stdSimplex ℝ (V n)

/-- BP 为拓扑群的 nerve 逐层取奇异复形后的对角。
边标记满足复合律，等价于给出连续变化的 n 个相邻边标记。 -/
structure BP (P : Sub d) (n : SimplexCategory) where
  edge : V n → V n → ΔR n → GLC d
  cont : ∀ i j, Continuous (fun s => (edge i j s).val)
  mem : ∀ i j s, edge i j s ∈ P
  comp : ∀ i j k s, edge i j s * edge j k s = edge i k s

variable {G B P Q : Sub d} {m n : SimplexCategory}

def BP.incl (h : P ≤ Q) (x : BP P n) : BP Q n :=
  ⟨x.edge, x.cont, fun i j s => h (x.mem i j s), x.comp⟩

def BP.res (a : m ⟶ n) (x : BP P n) : BP P m where
  edge i j s := x.edge (a.toOrderHom i) (a.toOrderHom j) (stdSimplex.map a.toOrderHom s)
  cont i j := (x.cont (a.toOrderHom i) (a.toOrderHom j)).comp (stdSimplex.continuous_map a.toOrderHom)
  mem _ _ _ := x.mem _ _ _
  comp _ _ _ _ := x.comp _ _ _ _

/-- Bousfield–Kan 单纯替换的对角，链的首项携带 BP 单形。 -/
structure Hocolim (G B : Sub d) (n : SimplexCategory) where
  chain : V n →o Parabolic G B
  point : BP (chain 0).val n

def res (a : m ⟶ n) (x : Hocolim G B n) : Hocolim G B m :=
  ⟨x.chain.comp a.toOrderHom,
   (x.point.res a).incl (show (x.chain 0).val ≤ (x.chain (a.toOrderHom 0)).val from
     x.chain.monotone (Fin.zero_le _))⟩

def aug (x : Hocolim G B n) : BP G n := x.point.incl (x.chain 0).property.2.1

def sectionG (h : ConnectedAlg G) (b : B ≤ G) (z : BP G n) : Hocolim G B n :=
  ⟨⟨fun _ => whole h b, fun _ _ _ => le_rfl⟩, z⟩

/-- 典范映射 hocolim BP → BG 有单纯同伦逆。 -/
theorem main : ∀ (d : ℕ) (G B T : Sub d) (h : ConnectedAlg G) (_hr : Reductive G)
    (p : BorelPair G B T),
    (∀ (m n : SimplexCategory) (a : m ⟶ n) (x : Hocolim G B n),
      aug (res a x) = (aug x).res a) ∧
    (∀ (m n : SimplexCategory) (a : m ⟶ n) (z : BP G n),
      res a (sectionG h p.1 z) = sectionG h p.1 (z.res a)) ∧
    (∀ (n : SimplexCategory) (z : BP G n), aug (sectionG h p.1 z) = z) ∧
    ∃ H : ∀ n : SimplexCategory, (V n →o Fin 2) → Hocolim G B n → Hocolim G B n,
      (∀ (m n : SimplexCategory) (a : m ⟶ n) t x,
        res a (H n t x) = H m (t.comp a.toOrderHom) (res a x)) ∧
      (∀ n x, H n ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ x = x) ∧
      (∀ n x, H n ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ x = sectionG h p.1 (aug x)) := by
  sorry

end
end OMA.S_mo_252265_c2
