import SearchTableKernel
import SearchTableCoords
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 3000000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (machine : UniformLogMachine)
  (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [NumberField L]
  (ι : L →ₐ[K] Ω) (α : L) (f : Coeff) (rep : Payload.Represents f α)
  (repr : L → Coeff) (inv : Function.LeftInverse (Payload.value α) repr)
  {m z : ℕ} (b : Module.Basis (Fin m) K L) (w : Fin m → L) (he : w = ⇑b)
  (basis : Module.Basis (Fin z) ℤ (𝓞 L)) (V : Fin z → Coeff)
  (hv : ∀ i, Payload.value α (V i) = (basis i : L))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

theorem basisEquations_spec [DecidableEq L] : relations w (basisEquations b w he) := by
  subst w
  exact tableRelations b _ _ (tableCoordinates b b rfl 1).property
    (fun i j => (tableCoordinates b b rfl (b i * b j)).property)

def tableNumberAtlas :
    {D : AtlasField K Ω machine.solver //
      D.field = f ∧ fieldShape D.field = true ∧
      (∃ h : D.L = L, cast h D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  letI : DecidableEq L := fun x y =>
    if h : repr x = repr y then isTrue (inv.injective h)
    else isFalse (fun e => h (congrArg repr e))
  have hw : Algebra.adjoin K (Set.range w) = ⊤ := by
    rw [he]
    apply top_unique
    intro x _
    have h : Submodule.span K (Set.range b) ≤ (Algebra.adjoin K (Set.range b)).toSubmodule :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    exact h (by rw [b.span_eq]; trivial : x ∈ Submodule.span K (Set.range b))
  exact presentedNumberAtlas machine L ι α f rep repr inv w hw
    (basisEquations b w he) (basisEquations_spec L b w he) basis V hv empty
#print axioms tableNumberAtlas
end Q473Plus.Effect.FiniteProof
