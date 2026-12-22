import Q473Plus.Effect.RealBettiCoordinates
import Q473Plus.Effect.PpTableOutput
import Q473Plus.Effect.DiscToTables
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open CornerTransport Matrix
theorem integral_conjugate_rosati {R : Type} [Ring R] {n : ℕ}
    (f : R →+* Matrix (Fin n) (Fin n) ℝ) (hf : Function.Injective f)
    (closed : ∀ x, (f x)ᴴ ∈ Set.range f)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (inverse : Q * P = 1)
    (integral : ∀ x, ∃ M : Matrix (Fin n) (Fin n) ℤ,
      f x = P * M.map (Int.cast : ℤ → ℝ) * Q) : RosatiAction R n := by
  choose s hs using closed
  let a : R →+ R := {
    toFun := s
    map_zero' := hf (by rw [hs, map_zero, conjTranspose_zero])
    map_add' := fun x y => hf (by rw [hs, map_add, conjTranspose_add, map_add, hs, hs]) }
  refine ⟨a,f,hf,hs,fun x => ?_⟩
  obtain ⟨M,hM⟩ := integral x
  refine ⟨M.trace, ?_⟩
  rw [hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, inverse, one_mul]
  simp [Matrix.trace, Matrix.diag]
theorem integral_conjugate_ground_tables {δ : ℕ} (comparison : IntegralComparison)
    (cube : CubeMinimaReference) {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (bound : ∀ k, ∀ D : Coordinates (1 : groundOrder A) k,
      (tableTrace (regularCoefficients D)).det.natAbs ≤ δ)
    (f : ↥(groundOrder A) →+* Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (hf : Function.Injective f) (closed : ∀ x, (f x)ᴴ ∈ Set.range f)
    (P Q : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ) (inverse : Q * P = 1)
    (integral : ∀ x, ∃ M : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ,
      f x = P * M.map (Int.cast : ℤ → ℝ) * Q) :
    ∃ k ≤ 4*A.dim^2, ∃ C : Coordinates (1 : groundOrder A) k, regularCoefficients C ∈ discTables δ k :=
  disc_ground_tables comparison cube A bound (integral_conjugate_rosati f hf closed P Q inverse integral)
end Q473Plus.Effect.RankTables
namespace Q473Plus.Effect.RankTables
open Q473.ModelBridge Matrix Module
theorem lattice_rosati {R S T U : Type} [Ring R] [Algebra ℚ R] [StarRing R]
    [Ring S] [AddCommGroup T] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {n : ℕ} {L : Subring R}
    (e : S ≃+* L) (r : S →+* Module.End ℤ T) (b : T ≃ₗ[ℤ] (Fin n → ℤ))
    (u : Basis (Fin n) ℝ U) (a : R →+* Module.End ℝ U)
    (faithful : Function.Injective a)
    (rosati : ∀ x v w, inner ℝ (a x v) w = inner ℝ v (a (star x) w))
    (inc : T →+ U) (matchBasis : ∀ i, inc (b.symm (Pi.single i 1)) = u i)
     (compat : ∀ s t, inc (r s t) = a (e s).val (inc t))
    (hs : ∀ z ∈ L, star z ∈ L) : RosatiAction S n := by
  obtain ⟨f,hf,adj,P,hP⟩ := real_betti_coordinates e r b u a faithful rosati inc matchBasis compat
  let g := f.toRingHom.comp (L.subtype.comp e.toRingHom)
  apply integral_conjugate_rosati g (hf.comp (Subtype.val_injective.comp e.injective)) _ P.val (P⁻¹).val (Units.inv_mul P)
  · intro s
    refine ⟨matrixAction r b s, ?_⟩
    change f (e s).val = P.val * (Int.castRingHom ℝ).mapMatrix (matrixAction r b s) * (P⁻¹).val
    rw [hP, Matrix.mul_assoc, Units.mul_inv, mul_one]
  · intro s
    obtain ⟨t,ht⟩ := e.surjective ⟨star (e s).val,hs _ (e s).property⟩
    refine ⟨t,?_⟩
    change f (e t).val = (f (e s).val)ᴴ
    rw [ht,← adj]
end Q473Plus.Effect.RankTables
#print axioms Q473Plus.Effect.RankTables.lattice_rosati
