import AtlasPowerBase
import SearchPath
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionOpenCover {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (ha : AtlasLocal a) (s : Stage a n) (h : s.Valid)
    (V : a.family.B.Opens)
    (sub : s.V 0 ⊆ (a.family.powers.q 0) ⁻¹' (V : Set ↥a.family.B)) :
    let U : Set ↥a.family.B := inv (a.family.powers.q 0) ⁻¹' s.V 0
    let c := (s.realizedBranch h none).val
    U ⊆ V ∧ (V : Set ↥a.family.B)ᶜ ⊆ Uᶜ ∧
    AtlasLocal c ∧ c.r = a.r ∧ c.d = a.d.pred := by
  intro U c
  have inside : U ⊆ (V : Set ↥a.family.B) := by
    intro x hx
    have t : a.family.powers.q 0 (inv (a.family.powers.q 0) x) ∈ V := sub hx
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id] at t
    exact t
  exact ⟨inside, fun _ hx hu => hx (inside hu), Stage.atlasBase ha s h, rfl, rfl⟩
end Q473Plus.Effect.FiniteProof
