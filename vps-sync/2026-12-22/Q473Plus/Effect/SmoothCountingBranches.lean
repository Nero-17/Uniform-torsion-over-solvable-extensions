import Q473Plus.Effect.ThreePieces
import Q473Plus.Effect.OpenImage
import Q473Plus.Effect.ResImage
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)
theorem threePieceBound (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V)
    {a b c : ℕ}
    (base : ∀ k, (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).occurs k → k ≤ a)
    (good : ∀ k, (F.openImage U V e).occurs k → k ≤ b)
    (residual : ∀ k, (F.overHitComplement U V).occurs k → k ≤ c) :
    ∀ k, F.occurs k → k ≤ max a (b+c) := by
  intro k hk
  rcases F.threePieceSamples U V k hk with h | ⟨p,q,rfl,hp,hq⟩
  · exact le_max_of_le_left (base k h)
  · have bp : p ≤ b := by
      rcases Nat.eq_zero_or_pos p with h | h
      · exact h ▸ Nat.zero_le b
      · exact good p (F.occurs_openImage U V e h hp)
    exact le_max_of_le_right (Nat.add_le_add bp (residual q hq))

theorem smoothCountingBranches [CharZero K] [IsIntegral F.X] [IsIntegral F.B]
    [IsDominant F.π] [LocallyOfFinitePresentation F.π] [GeometricallyIntegral F.π]
    {d r : ℕ} (dim : topologicalKrullDim F.B ≤ d)
    (fib : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r) :
    ∃ (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V),
      Dense (U : Set F.X) ∧ Dense (V : Set F.B) ∧
      Smooth (F.openPiece U).π ∧ Surjective (F.openImage U V e).π ∧
      GeometricallyIntegral (F.openImage U V e).π ∧
      topologicalKrullDim (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).B < d ∧
      (∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < r) ∧
      ∀ a b c : ℕ,
      (∀ k, (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).occurs k → k ≤ a) →
      (∀ k, (F.openImage U V e).occurs k → k ≤ b) →
      (∀ k, (F.overHitComplement U V).occurs k → k ≤ c) →
      ∀ k, F.occurs k → k ≤ max a (b+c) := by
  have irr (b : F.B) : IrreducibleSpace ↥(F.π ⁻¹' {b}) :=
    isIrreducible_iff_irreducibleSpace.mp (by
      rw [← F.π.range_fiberι b, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (F.π.fiberι b).continuous.continuousOn)
  obtain ⟨U,V,du,dv,sm,eq,bd,fd,_⟩ := F.smoothThreePieces dim irr fib
  have e : U ≤ F.π ⁻¹ᵁ V := by
    intro x hx
    change F.π x ∈ (V : Set F.B)
    rw [eq]
    exact ⟨x,hx,rfl⟩
  obtain ⟨sur,gi⟩ := Q473Open.resImageIntegral F.π U V e eq
  exact ⟨U,V,e,du,dv,sm,sur,gi,bd,fd,fun _ _ _ => F.threePieceBound U V e⟩
#print axioms smoothCountingBranches
end Q473Plus.Effect.Payload.GeometricFamily
