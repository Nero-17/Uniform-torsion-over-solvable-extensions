import Q473Plus.Effect.DivisionField
import Q473.PrimeBridge.TorusAction
import Q473.PrimeBridge.FromLevels

namespace Q473.CE74.Tower2340
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge Q473.DepthBridge
open Q473Plus.Effect.RankTables

theorem torus_level_two_kernel {g d : ℕ} {H : Member g d → Type}
    [∀ j, AddCommGroup (H j)]
    (ρ : ∀ j : Member g d, MemberOrder j →+* Module.End ℤ (H j))
    (T : ∀ j, TorusAction j (ρ j))
    (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) (σ : Gal i.K) :
    ((LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c) σ).val.map
      (PadicInt.toZModPow 2)) = 1 ↔ σ ∈ (divisionRep i.variety (p^2)).ker := by
  let E := torusFamily ρ T i p c
  have hn : 0 < (2 : ℕ) := by decide
  refine Iff.trans ?_ (divisionRep_ker i.variety (p^2) σ).symm
  constructor
  · intro h x
    let u : killedBy i.variety.Points p 2 := ⟨x.val, x.property⟩
    let y := divisionGalois i.variety (p^2) σ x
    let v : killedBy i.variety.Points p 2 := ⟨y.val, y.property⟩
    have eq := LayerCoordinates.representation_apply (Gal i.K) E 2 hn σ u v rfl
    change (LayerCoordinates.representation (Gal i.K) E σ).val.map
      (PadicInt.toZModPow 2) = 1 at h
    rw [h, Matrix.one_mulVec] at eq
    exact congrArg Subtype.val ((E.coord 2 hn).injective eq.symm)
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec]
    obtain ⟨u, hu⟩ := (E.coord 2 hn).surjective (Pi.single j 1)
    rw [← hu]
    exact LayerCoordinates.representation_apply (Gal i.K) E 2 hn σ u u
      (h ⟨u.val, u.property⟩)

end Q473.CE74.Tower2340
