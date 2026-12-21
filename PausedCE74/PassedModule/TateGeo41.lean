import TateGeo40

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge
variable {K : Type} [Field K] {A B : AbelianVariety K}
    (P : BinaryProduct A B) (W : FinitePower P.variety 4)

theorem geo41Product (σ : Field.absoluteGaloisGroup K) (x : W.variety.Points) (j : Fin 4) :
    geo40Product P W (σ • x) j =
      (σ • (geo40Product P W x j).1, σ • (geo40Product P W x j).2) := by
  rw [geo40Product_apply, geo40Product_apply]
  exact Prod.ext ((P.fst.comp (W.proj j)).equivariant σ x)
    ((P.snd.comp (W.proj j)).equivariant σ x)

end Q473Plus.Effect.RankTables
