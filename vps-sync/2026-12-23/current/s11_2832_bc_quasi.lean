import Q473Plus.Effect.FixedCanonical
import Q473Plus.Effect.PowerTriv
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem fixedCanonical_linePower_quasicoherent
    {X : Scheme.{0}} {K : Type} [Field K] (π : X ⟶ Spec (CommRingCat.of K))
    (D : X.Modules) (h : fixedCanonical π D) (m : ℕ) :
    (linePower D m).IsQuasicoherent := by
  classical
  have line : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.over D U ≅ SheafOfModules.unit _) := h.1
  choose U hx ht using line
  have cov : (Opens.grothendieckTopology X).CoversTop U := by
    rw [Opens.coversTop_iff, IsOpenCover]
    exact eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  let e (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (U x)) Unit ≅
      SheafOfModules.over (linePower D m) (U x) :=
    (coproductUniqueIso (fun _ : Unit => SheafOfModules.unit
      (X.ringCatSheaf.over (U x)))) ≪≫
        (powerTriv D (U x) (ht x).some m).symm
  let q : SheafOfModules.LocalGeneratorsData.{0} (linePower D m) :=
    { I := X
      X := U
      coversTop := cov
      generators := fun x =>
        (SheafOfModules.free.generatingSections Unit).ofEpi (e x).hom }
  letI : q.IsLocallyFreeData := by
    constructor
    intro x
    dsimp only [q]
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    infer_instance
  exact q.quasiCoherentData.isQuasicoherent

#print axioms fixedCanonical_linePower_quasicoherent
end Q473Plus.Effect.Payload
