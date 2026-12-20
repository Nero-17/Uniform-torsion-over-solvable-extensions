import Cartier473Hyperplane
import HilbertUniversalPower

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

/-- The level used for the Hilbert polynomial also fixes the complementary
ideal power on every stalk, independently of the chosen affine chart. -/
theorem hilbert_level_cartier_stalk {X Y P : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (m : ℕ) (hlevel : 3 ≤ level m)
    (heq : I ^ (2 * level m) = H.comap i)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (charts : ∀ p : P, ∃ U : P.affineOpens, p ∈ U.1 ∧
      ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) ∧
      Ideal.span {a} * Ideal.span {a} ^ (2 * level m - 1) =
        Ideal.map (X.presheaf.germ V.1 p hp).hom ((H.comap i).ideal V) := by
  obtain ⟨a, ha, hinj⟩ := Cartier473.pullback_power_cartier f i I H
    (level m) (by omega) heq avoids charts p V hp
  refine ⟨a, ha, hinj, ?_⟩
  rw [← ha, ← pow_succ', show 2 * level m - 1 + 1 = 2 * level m by omega,
    ← Ideal.map_pow, ← heq] <;> rfl

end Q473Plus.Effect.Payload
