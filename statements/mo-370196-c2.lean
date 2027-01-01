-- corrects: mo-370196
import Mathlib

/-!
# Frobenius 平坦与完美环扩张

原题 https://mathoverflow.net/questions/370196

任意素特征交换环的 Frobenius 平坦，当且仅当它有忠实平坦的完美交换环扩张。
这个存在性条件不指定扩张映射，也不要求原环 Noetherian。
-/

namespace OMA.S_mo_370196_c2

theorem main :
    ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      (frobenius R p).Flat ↔
        ∃ (S : Type) (_ : CommRing S) (_ : CharP S p) (_ : PerfectRing S p),
          ∃ f : R →+* S, f.FaithfullyFlat := by sorry

end OMA.S_mo_370196_c2
