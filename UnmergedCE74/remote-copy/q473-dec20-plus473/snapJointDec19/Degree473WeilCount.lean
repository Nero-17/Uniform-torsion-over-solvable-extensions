import Degree473UniformAtlas
import ClassifiedWeil473
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open Payload.GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 2600000
theorem degree473_weil_count {k : Type} [Field k] [NumberField k]
    {Y : Scheme.{0}} (U : Y.OpenCover.{0}) (q : Y ⟶ Spec (.of k))
    (H : FineHilbertRepresentation q) {r : U.I₀ → ℕ}
    (A : ∀ i, List (Formula k (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (A i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (affineEquations (A i)))) = U.f i ≫ q)
    (c : ℕ → k) (hc : Function.Surjective c) (D : ℕ) :
    ∃ E : ∀ i, List (EquationCode (Fin (r i))),
      (∀ i, (E i).map (decodeEquation c) = (A i).map (fun u => u.poly id)) ∧
      ∀ C : ℕ, (∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L],
        Module.finrank k L ≤ D → ∀ (T : Type)
        (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → T),
        Function.Surjective chart → Finite T ∧ Nat.card T ≤ C) →
      ∀ {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (X : AbelianVariety K)
    (u d : ℕ) (large : 48 * X.dim < 3^u) (small : Module.finrank ℚ K ≤ d)
    (ι : k →+* AlgebraicClosure K) (ζ : k) (gen : Subfield.closure ({ζ} : Set k) = ⊤)
    (pair : ↥(division X.Points (3^u)) → ↥(division X.Points (3^u)) → AlgebraicClosure K)
    (value : ∃ x y, pair x y = ι ζ)
    (equivariance : ∀ (σ : Field.absoluteGaloisGroup K) (x y x' y' : ↥(division X.Points (3^u))),
      σ • x.val = x'.val → σ • y.val = y'.val → (AlgEquiv.toRingEquiv σ) (pair x y) = pair x' y')
    (W : Type) (budget : d * (((3^u)^(2*X.dim))^((3^u)^(2*X.dim))) ≤ D)
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K L →
      L.fixingSubgroup = (metricLevelStabilizer X (3^u) :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) →
      ∀ [alg : Algebra k ↥L], (∀ a : k, (algebraMap k ↥L a).val = ι a) →
        FiniteDimensional k ↥L →
        Module.finrank k ↥L ≤ d * (((3^u)^(2*X.dim))^((3^u)^(2*X.dim))) →
        Nonempty (W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap k ↥L))))),
    Finite W ∧ Nat.card W ≤ C := by
  obtain ⟨E, dec, bound⟩ := degree473_uniform_atlas U q H A charts base c hc D
  refine ⟨E, dec, ?_⟩
  intro C count K _ _ analytic X u d large small ι ζ gen pair value equivariance W budget realize
  obtain ⟨_, L, fin, fix, alg, compat, finiteK, hL⟩ :=
    levelWeil473 analytic X u d large small ι ζ gen pair value equivariance
  letI : Algebra k ↥L := alg
  haveI : FiniteDimensional k ↥L := finiteK
  obtain ⟨w⟩ := realize L fin fix compat finiteK hL
  exact bound C count ↥L (hL.trans budget) W w

#print axioms degree473_weil_count
end Q473Plus.Effect.FiniteProof

