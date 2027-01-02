-- corrects: mo-408116
import Mathlib

/-!
# 有限集合上自映射的分解计数

原题 https://mathoverflow.net/questions/408116 （yhay81）

固定外层映射 g 后，每个 t 上可独立选择从 f 的纤维到 g 的纤维的映射。
因此每一项只依赖于两个映射的纤维大小。空定义域贡献一个选择。
-/

namespace OMA.S_mo_408116_c2

open scoped Classical

theorem main :
    ∀ (S : Type) [Fintype S] (f : S → S),
      Nat.card {p : (S → S) × (S → S) // p.1 ∘ p.2 = f} =
        ∑ g : S → S, ∏ t : S,
          Nat.card {y : S // g y = t} ^ Nat.card {x : S // f x = t} := by sorry

end OMA.S_mo_408116_c2
