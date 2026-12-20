import ExactJoinFirst19Elliptic
import ExactJoinFirst19Member

namespace Q473Plus.Elliptic.Theta
open Filter Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

theorem elliptic_boundary_from_fixed_variety {d : ℕ} (analytic : GeometricUniformisation) (i : Member 1 d)
    (huryn : Q473Plus.HurynFixedVariety) :
    Two (fun h => Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h)))) ∧
    ∀ p : ℕ, p.Prime →
      ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
        (∀ j, Monotone (a j)) ∧ (∀ k, Function.Periodic (b k) 2) ∧
        ∀ᶠ j in atTop, Nonempty (PrimaryTower i.variety p j ≃+ (∀ k, ZMod (p ^ a j k))) ∧
          ∀ k, (a j k : ℚ) = r k * 2^j + b k j := by
  obtain ⟨fin, points⟩ := huryn i.K i.variety i.nonCM
  exact elliptic_from_huryn analytic i fin (Q473Plus.support_from_prime_points i points)

end Q473Plus.Elliptic.Theta

