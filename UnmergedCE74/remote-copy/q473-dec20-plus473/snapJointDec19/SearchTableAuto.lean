import SearchTableAtlas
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
  {m z : ℕ} (b : Module.Basis (Fin m) K L)
  (w : Fin m → L) (hw : ∀ i, w i = b i)
  (basis : Module.Basis (Fin z) ℤ (𝓞 L))
  (v : Fin z → L) (hv : ∀ i, v i = (basis i : L))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

def tableNumberAtlasAuto :
    {D : AtlasField K Ω machine.solver //
      D.field = f ∧ fieldShape D.field = true ∧
      (∃ h : D.L = L, cast h D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  exact tableNumberAtlas machine L ι α f rep repr inv b w (funext hw) basis
    (fun i => repr (v i)) (fun i => (inv (v i)).trans (hv i)) empty
#print axioms tableNumberAtlasAuto
end Q473Plus.Effect.FiniteProof
