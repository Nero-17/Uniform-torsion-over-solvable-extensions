import TateGeo30
import TateGeo32
import TateGeo34
import TateGeo35

namespace Q473Plus
open Q473.ITateProd Q473.Variety Q473Plus.Effect.RankTables Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] (A B F : AbelianVariety K)
  (e : F.Points ≃+ (Fin 4 → A.Points × B.Points)) (p : ℕ) [Fact p.Prime]

noncomputable def geo39Split :
    geometricTate F p ≃ₗ[ℤ_[p]] (Fin 4 → geometricTate A p × geometricTate B p) :=
  (geo32Tower p ((geo30Primary p e).trans
    (primaryPairs34 p (Fin 4) A.Points B.Points))).trans
    (geo35Split p ↥(primary p A.Points) ↥(primary p B.Points))

theorem geo39Levels (y : geometricTate F p) (n : ℕ) (j : Fin 4) :
    (((geo39Split A B F e p y j).1.val n).val,
     ((geo39Split A B F e p y j).2.val n).val) =
      e.toAddMonoidHom (y.val n).val j := rfl

end Q473Plus
