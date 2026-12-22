import Q473Plus.Effect.RegularEuclidean
import Q473Plus.Effect.RegularTransport
import Q473Plus.Effect.HomologyRegularGram
import Q473Plus.Effect.DiscShort
import Q473Plus.Effect.DiscGround
import Q473Plus.Effect.EmbeddingPairs
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open CornerTransport Matrix

def discTables (δ k : ℕ) := computedCatalog ((k^k * δ)^2) ((k^k * δ)^3) k

def RosatiAction (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∃ (s : R →+ R) (f : R →+* Matrix (Fin n) (Fin n) ℝ), Function.Injective f ∧
    (∀ x, f (s x) = (f x)ᴴ) ∧ ∀ x, ∃ z : ℤ, (f x).trace = (z : ℝ)

set_option maxHeartbeats 1800000 in
theorem disc_to_tables {R : Type} [Ring R] {n k δ : ℕ}
    (cube : CubeMinimaReference) (D : Coordinates (1 : R) k)
    (bound : (tableTrace (regularCoefficients D)).det.natAbs ≤ δ)
    (rosati : RosatiAction R n) :
    ∃ C : Coordinates (1 : R) k, regularCoefficients C ∈ discTables δ k := by
  obtain ⟨s,f,injection,adjoint,integral⟩ := rosati
  have inv : Function.Involutive s := by
    intro x
    apply injection
    rw [adjoint,adjoint,conjTranspose_conjTranspose]
  obtain ⟨G,pos,adj⟩ := homology_regular_gram D s f injection adjoint integral
  obtain ⟨C,hC⟩ := regular_transport D s G pos adj
  obtain ⟨v,hv,innerp,submul⟩ := regular_euclidean D s (regularMatrix D C)
    (regularMatrix_add D C) (regularMatrix_mul D C) hC (regularMatrix_trace D C)
    (regularMatrix_injective D C)
  let e : (Fin k → ℤ) ≃+ R := {
    toFun := D.decode
    invFun := D.encode
    left_inv := D.roundtrip
    right_inv := fun x => (D.project x).trans (one_mul x)
    map_add' := map_add D.decode }
  let b := (Pi.basisFun ℤ (Fin k)).map e.toIntLinearEquiv
  have eb (i : Fin k) : b i = basisElement D i := by
    rw [show b = _ from rfl,Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  apply disc_short_catalog cube b (regularPair D s) v hv innerp submul δ
  simp only [eb,regularPair_apply]
  exact (star_disc D s inv).trans_le bound

theorem disc_ground_tables {δ : ℕ} (comparison : IntegralComparison)
    (cube : CubeMinimaReference) {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (bound : ∀ k, ∀ D : Coordinates (1 : groundOrder A) k,
      (tableTrace (regularCoefficients D)).det.natAbs ≤ δ)
    (rosati : RosatiAction ↥(groundOrder A) (2*A.dim)) :
    ∃ k ≤ 4*A.dim^2, ∃ C : Coordinates (1 : groundOrder A) k, regularCoefficients C ∈ discTables δ k := by
  obtain ⟨k,hk,⟨D⟩⟩ := ground_order_coordinates comparison A
  exact ⟨k,hk,disc_to_tables cube D (bound k D) rosati⟩
end Q473Plus.Effect.RankTables
