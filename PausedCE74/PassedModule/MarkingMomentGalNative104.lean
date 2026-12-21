import MarkingWeightedGalNative93
import MarkingFiniteOrbitNative94
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem moment_gal104 [Fintype (V ≃ₗ[ZMod 3] W)]
    (σ : Γ →* (W ≃ₗ[ZMod 3] W))
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (desc : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W),
      a (p.trans (σ g)) = postFree91 g g.injective (a p))
    (g : Γ) (p : V ≃ₗ[ZMod 3] W) (v : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (j : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V)) :
    finiteMoments94 a (p.trans (σ g)) (postFree91 g g.injective v) j =
      g (finiteMoments94 a p v j) := by
  let weight := fun (r : V ≃ₗ[ZMod 3] W) (i : List (V ≃ₗ[ZMod 3] V)) =>
    (i.map (a r).val).prod
  have hw (h : Γ) (r : V ≃ₗ[ZMod 3] W) (i : List (V ≃ₗ[ZMod 3] V)) :
      weight (r.trans (σ h)) i = h (weight r i) := by
    unfold weight
    rw [desc]
    induction i with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons,map_mul]
      exact congrArg (fun y => h ((a r).val x) * y) ih
  exact marking_weighted_gal93 σ weight hw g p v (List.ofFn j.2)

#print axioms moment_gal104
end Q473Plus.Lie.Grid.Model
