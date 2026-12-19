import Q473.Main.Both
import Q473.Variety.FieldStatements
import Q473.DepthBridge.Both
import Q473.ModelBridge.Actual
noncomputable section
namespace Q473.Main
open Q473.Variety Q473.ModelBridge Q473.Rank Q473.DepthBridge Q473.Limit
universe v
variable {g d : ℕ} {H : Member g d → Type}
  [∀ i, AddCommGroup (H i)]
  [∀ i : Member g d, Module.Free ℤ (MemberOrder i)] [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
  (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
  (Γ : ∀ i : Member g d, Subgroup (Gal i.K))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])


theorem field_statements_of_split_homology
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i : Member g d, ∃ j ∈ s, Nonempty (MemberOrder i ≃+* MemberOrder j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (geom : ∀ i, SplitHomology i.variety (fun a : MemberOrder i => matrixAction (ρ i) (b i) a))
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : TateAllLevels.{v} ρ Γ τ)
    (e : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → ∀ n : ℕ, 0 < n →
      (killedBy i.variety.Points p n →+ (Fin (2*g) → ZMod (p ^ n))))
    (he : ∀ i (p : ℕ) [Fact p.Prime] c n hn, Function.Injective (e i p c n hn))
    (hrep : ∀ i (p : ℕ) [Fact p.Prime] c n hn (z : Γ i)
      (x y : killedBy i.variety.Points p n),
      z • (x : i.variety.Points) = (y : i.variety.Points) →
      ((τ i p c z).val.map (PadicInt.toZModPow n)).mulVec (e i p c n hn x) = e i p c n hn y)
    (hc : ComplexComparison g d) :
    (∃ B, Supported g d B) ∧ FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  obtain ⟨hB,hp,ht⟩ := both_of_quotients ρ Γ τ b s hs rings jz
    (member_regular ρ b geom) hτ hq e he hrep hc
  exact ⟨hB, fieldPrimeClaim_of_primeClaim hp,
    fun h => fieldCardinalityClaim_of_cardinalityClaim (ht h)⟩

end Q473.Main


