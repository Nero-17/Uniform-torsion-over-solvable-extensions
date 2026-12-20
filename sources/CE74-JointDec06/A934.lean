import AtlasAnyClosed
import AtlasClosedRecurse

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false

theorem atlas934ClosedCover {K : Type} [Field K] (a : Ranked K)
    (good : a.family.FibreAt ℂ)
    {ι : Type} [Fintype ι] (S : ι → TopologicalSpace.Closeds a.family.B)
    (small : ∀ i, ∃ d : ℕ, d < a.d ∧ topologicalKrullDim ↥(S i) < d)
    (ih : ∀ b : Smaller rank a, b.val.family.FibreAt ℂ → ∃ m, Tree b.val m) :
    ∃ (b : ι → Smaller rank a) (m : ι → ℕ),
      (∀ i, (b i).val.family = a.family.closedRebase (S i) ∧
        (b i).val.family.FibreAt ℂ ∧ AlgebraicGeometry.IsReduced (b i).val.family.B ∧
        Tree (b i).val (m i)) ∧
      ∀ n, ({a.family with base := a.family.base ∩ ⋃ i, (S i : Set ↥a.family.B)} :
        GeometricFamily K).occurs n → ∃ i, (b i).val.family.occurs n := by
  classical
  choose d hd hdim using small
  choose b hb gb red lift using fun i => atlasSmallClosed a (S i) good (hd i) (hdim i)
  choose m hm using fun i => ih (b i) (gb i)
  refine ⟨b,m,fun i => ⟨hb i,gb i,red i,hm i⟩,?_⟩
  rintro n ⟨x,hx,e⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.2.2
  exact ⟨i,lift i n ⟨x,⟨hx.1,hx.2.1,hi⟩,e⟩⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

