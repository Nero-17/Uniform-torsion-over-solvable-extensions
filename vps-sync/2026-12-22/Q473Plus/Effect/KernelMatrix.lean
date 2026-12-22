import Q473Plus.Effect.KernelPointLayer
import Q473Plus.AllImages
open CategoryTheory Q473.Variety Q473.PrimeBridge
namespace Q473Plus.Effect.KernelPoint
variable {K : Type} [Field K] (A : AbelianVariety K) {p n : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]

theorem kernel_matrix_action (E : LayerCoordinates p I A.Points) (hn : 0 < n) :
    ∃ e : sections A p n (geometricSpec K) ≃+ (I → ZMod (p^n)),
      ∀ (s : Field.absoluteGaloisGroup K) (x : sections A p n (geometricSpec K)),
        e (specAction s ≫ (show geometricSpec K ⟶ torsionScheme A p n from x)) =
          ((E.representation (Field.absoluteGaloisGroup K) s).val.map
            (PadicInt.toZModPow n)).mulVec (e x) := by
  refine ⟨(kernelAddEquiv A p n (geometricSpec K)).trans (E.coord n hn),?_⟩
  intro s x
  symm
  exact LayerCoordinates.representation_apply (Field.absoluteGaloisGroup K) E n hn s _ _
    (kernel_galois A p n s x).symm
end Q473Plus.Effect.KernelPoint
