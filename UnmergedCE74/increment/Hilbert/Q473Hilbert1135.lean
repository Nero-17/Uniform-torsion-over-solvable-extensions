import HilbertDegree
import HilbertReal24FibreRank

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas RankTables RankTables.StandardChart

/-- The degree of the hyperplane polarisation fixes the size of a complete
section frame on every chart fibre. The RR input is at twist one. -/
theorem hilbert1135_chart_sections {X E : Scheme.{0}} (u : E ⟶ X) (U : X.OpenCover.{0})
    {L : Type} [Field L] (m : ℕ)
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (finite : ∀ y : Spec (.of L) ⟶ X, FiniteDimensional L (V (pullback u y)))
    (points : (Spec (.of L) ⟶ X) → Type) [∀ y, AddCommGroup (points y)]
    (torsion : ∀ y, ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion (points y) s) : ℤ) = s^(2*(4*m)))
    (rr : ∀ y : Spec (.of L) ⟶ X,
      (Module.finrank L (V (pullback u y)) : ℤ)^2 =
        (Nat.card (HilbertTorsion (points y) (2*(level m : ℤ))) : ℤ))
    (i : U.I₀) (x : Spec (.of L) ⟶ U.X i) :
    Nonempty (V (pullback (pullback.snd u (U.f i)) x) ≃ₗ[L]
      (Fin ((2 * level m)^(4*m)) → L)) := by
  have rank : ∀ y : Spec (.of L) ⟶ X,
      Module.finrank L (V (pullback u y)) = (2 * level m)^(4*m) := by
    intro y
    have hn : 0 < level m := Nat.zero_lt_of_lt (level_large m)
    have h := rr y
    rw [torsion y _ (by positivity), mul_comm 2 (4*m), pow_mul] at h
    have he : (Module.finrank L (V (pullback u y)) : ℤ) =
        (2 * (level m : ℤ))^(4*m) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp h
    exact_mod_cast he
  exact ⟨hilbertReal24FibreFrame u U V sections finite rank i x⟩

end Q473Plus.Effect.Payload
