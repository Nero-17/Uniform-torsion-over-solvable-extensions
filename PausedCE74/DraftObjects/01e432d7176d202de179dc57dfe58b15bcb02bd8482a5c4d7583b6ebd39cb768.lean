import AtlasAnyClosed
import AtlasDominantTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology
set_option backward.isDefEq.respectTransparency false

theorem atlasOpenComplementTree {K : Type} [Field K] (a : Ranked K)
    [IrreducibleSpace a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    (U : Set ↥a.family.B) (ho : IsOpen U) (hne : U.Nonempty)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ {a.family with base := a.family.base ∩ Uᶜ} p ∧
      ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m := by
  let S : TopologicalSpace.Closeds a.family.B := ⟨Uᶜ,ho.isClosed_compl⟩
  have small : topologicalKrullDim ↥S < D := complement_dim_lt dim ho hne
  obtain ⟨b,_,gb,_,lift⟩ := atlasSmallClosed a S good hd small
  let u : Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ :=
    ⟨⟨b.val,trivial⟩,b.property⟩
  refine ⟨.recurse u,fun n h => .recurse (Or.inr (lift n h)),?_⟩
  intro c hc
  have eq : c = u := by simpa [Machine.support] using hc
  subst c
  exact ih b gb

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
