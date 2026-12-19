import Q473.Main.Family
import Q473.PrimeBridge.Uniform
import Q473.DepthBridge.Homology
noncomputable section

namespace Q473.Main
open Q473.Variety Q473.ModelBridge Q473.PrimeBridge Q473.DepthBridge

variable {g d : ℕ}
    {R H : Member g d → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))

include hs rings jz geom in
theorem supported_of_integral_actions (C : ℕ)
    (modRep : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      ModRepresentation (action i.variety) g p)
    (quotients : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      GeometricFamily ρ C (modRep i p).matrices) :
    ∃ B, Supported g d B := by
  obtain ⟨B, hb⟩ := uniform_prime_bound_of_geometric_family ρ b s hs rings jz geom C
  refine ⟨B, ?_⟩
  intro i p hp x hx hk h hf
  letI : Fact p.Prime := ⟨hp⟩
  let m := modRep i p
  let v : division i.variety.Points p := ⟨x, hk⟩
  have hv : m.coordinates v ≠ 0 := by
    intro hz
    have eq : v = 0 := m.coordinates.injective (hz.trans (map_zero m.coordinates).symm)
    exact hx (congrArg Subtype.val eq)
  apply hb p m.image m.matrices (quotients i p) (m.coordinates v) hv h
  exact fixedAt_of_surjective (action i.variety) m.quotient m.onto h hf (m.coordinates v)
    (fun a => (m.matrices a).mulVec) (fun σ hs' => m.commute σ v v hs')

end Q473.Main
