import AtlasSection21Preserve
import AtlasSectionFourCharts19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L] [Algebra K L]
theorem section_restrict21 {b c d r : ℕ}
    {H : Fin b → List (Formula L (Fin b))} [IsIntegral (equationTarget H)]
    {k : Fin b} (z : Fin c → L) (u : Fin d → L) (N : Formula K (Fin b ⊕ Fin c))
    (orig : Nonempty (SectionChartData H (Fin.append z u) k
      (N.relabel (Sum.map id (Fin.castAdd d))) (fun _ : Fin r => sectionFour19 K (c+d))
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3))) :
    Nonempty (SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)) := by
  obtain ⟨C⟩ := orig
  refine ⟨⟨C.U,C.ne,C.idx,C.sub,C.i,C.ui,C.D,C.can,C.f,C.cover,C.hp,C.e,C.he,?_⟩⟩
  have h := C.genericData
  dsimp only
  intro x full rel
  obtain ⟨a,den,ha,rest⟩ := h x full rel
  rw [section_specialize_append21] at ha
  refine ⟨a,den,ha,?_⟩
  intro j
  obtain ⟨y,hy,e⟩ := rest j
  exact ⟨y,hy,e⟩
#print axioms section_restrict21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
