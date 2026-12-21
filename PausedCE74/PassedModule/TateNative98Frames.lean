import TateNative98Fields
import TateNative95Iso
namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety Q473Plus.Effect.RankTables
theorem crossFieldFrameFinite98 {I : Type} {n : ℕ} (F : I → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (A : ∀ i, AbelianVariety (F i))
    (b : ∀ i, (Fin n → ZMod 3) ≃+ ↥(division (A i).Points 3))
    (K : ∀ i, IntermediateField (F i) (AlgebraicClosure (F i)))
    [∀ i, FiniteDimensional (F i) (K i)] (d : ℕ)
    (degree : ∀ i, Module.finrank (F i) (K i) ≤ d) :
    (Set.range fun i => ((geo7Rep (A i) (b i)).comp (K i).fixingSubgroup.subtype).range).Finite := by
  exact restrictedFieldsFinite98 (F := F) (Ω := fun i => AlgebraicClosure (F i))
    K (fun i => geo7Rep (A i) (b i)) d degree
end Q473Plus.Cad.Fiber7
