import SearchCodedAtlas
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
  {m z : ℕ} (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations w F)
  (basis : Module.Basis (Fin z) ℤ (𝓞 L)) (V : Fin z → Coeff)
  (hv : ∀ i, Payload.value α (V i) = (basis i : L))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

def presentedNumberAtlas :
    {D : AtlasField K Ω machine.solver //
      D.field = f ∧ fieldShape D.field = true ∧
      (∃ h : D.L = L, cast h D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  letI : Countable L := inv.injective.countable
  letI : Encodable L := Encodable.ofLeftInverse repr (Payload.value α) inv
  letI : DecidableEq L := fun x y =>
    if h : repr x = repr y then isTrue (inv.injective h)
    else isFalse (fun e => h (congrArg repr e))
  exact codedNumberAtlas machine L ι α f rep w hw F hF basis (fun i => Payload.value α (V i)) hv empty
#print axioms presentedNumberAtlas
end Q473Plus.Effect.FiniteProof
