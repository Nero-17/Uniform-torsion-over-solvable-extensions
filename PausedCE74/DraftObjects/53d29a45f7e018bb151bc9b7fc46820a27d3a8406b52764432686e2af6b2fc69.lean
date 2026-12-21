import MarkingStableChartsNative100
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

open AlgebraicGeometry

noncomputable def markingPiece100 (P : MarkingCharts100 F E) :
    (markingOpen100 F E).toScheme.Opens :=
  (markingOpen100 F E).ι ⁻¹ᵁ (PrimeSpectrum.basicOpen P.val)

theorem marking_piece_cover100 :
    (⨆ P : MarkingCharts100 F E, markingPiece100 P) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x.val ∈ markingOpen100 F E := x.property
  unfold markingOpen100 at hx
  obtain ⟨P,hP⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨P,hP⟩

noncomputable def markingCover100 (F E : Type) [Group F] [Field E] :
    (markingOpen100 F E).toScheme.OpenCover :=
  (markingOpen100 F E).toScheme.openCoverOfIsOpenCover
    (fun P : MarkingCharts100 F E => markingPiece100 P) marking_piece_cover100

#print axioms markingCover100
end Q473Plus.Lie.Grid.Model
