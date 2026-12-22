import Q473Plus.Effect.HomologyPairs
import Q473Plus.Effect.EmbeddingAction
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
set_option maxHeartbeats 1800000 in
theorem embedding_pairs {g d rankCap : ℕ} (analytic : GeometricUniformisation)
    (ss : GroundSemisimplicity) (cube : CubeMinimaReference)
    (catalog : ∀ k, Finset (ProductTable k))
    (coverage : ∀ j : ProductEntry g d, ∃ k ≤ rankCap, ∃ D : Coordinates (1 : productOrder j) k,
      regularCoefficients D ∈ catalog k)
    (j : ProductEntry g d) (σ : j.K →+* ℂ) :
    ∃ (ι : AlgebraicClosure j.K →+* ℂ)
      (e : j.variety.ComplexPoints ι ≃+ (Fin (2*j.variety.dim) → Additive Circle))
      (ρ : productOrder j →+* Matrix (Fin (2*j.variety.dim)) (Fin (2*j.variety.dim)) ℤ),
      (∀ x, ι (algebraMap j.K (AlgebraicClosure j.K) x) = σ x) ∧
      (letI := j.variety.analyticTopology ι; Continuous e ∧ Continuous e.symm) ∧
      Function.Injective ρ ∧
      (∀ (f : productOrder j) (x : j.variety.Points) a,
        e (j.variety.toComplex ι (f.val x)) a = ∑ b, ρ f a b • e (j.variety.toComplex ι x) b) ∧
      ∃ k, ∃ D : Coordinates (1 : productOrder j) k, ∃ Y : Actions k (2*j.variety.dim),
        ((⟨k,regularCoefficients D⟩ : Σ m, ProductTable m),2*j.variety.dim,ActionBlock.encodeAction Y) ∈
          homologyPairs rankCap g catalog ∧
        ∃ B : (Fin (2*j.variety.dim) → ℤ) ≃+ (Fin (2*j.variety.dim) → ℤ),
          ∀ i x, B (ρ (basisElement D i) *ᵥ x) = Y i *ᵥ B x := by
  let : Algebra j.K ℂ := σ.toAlgebra
  let φ : AlgebraicClosure j.K →ₐ[j.K] ℂ := IsAlgClosed.lift
  obtain ⟨e,M,cont,inj,act⟩ := embedding_action j.variety analytic φ.toRingHom
  let f : productOrder j →+* ↥(geometricEndRing j.variety) :=
    Subring.inclusion (show fixedEndRing j.variety ⊥ ≤ geometricEndRing j.variety from fun _ h => h.1)
  let ρ := M.comp f
  refine ⟨_,e,ρ,fun x => φ.commutes x,cont,fun x y h => Subtype.ext (congrArg (fun a : ↥(geometricEndRing j.variety) => a.val) (inj h)),
    fun x => act (f x),?_⟩
  obtain ⟨k,hk,D,mem⟩ := coverage j
  obtain ⟨Y,hY,B,hB⟩ := homology_pairs ss cube catalog j hk D mem (Fin (2*j.variety.dim) → ℤ)
    (Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp ρ) ⟨AddEquiv.refl _⟩
  exact ⟨k,D,Y,hY,B,hB⟩

open Q473.Polar Coleman
set_option maxHeartbeats 1800000 in
theorem coleman_embedding_pairs {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference)
    (j : ProductEntry g d) (σ : j.K →+* ℂ) :
    ∃ (ι : AlgebraicClosure j.K →+* ℂ)
      (e : j.variety.ComplexPoints ι ≃+ (Fin (2*j.variety.dim) → Additive Circle))
      (ρ : productOrder j →+* Matrix (Fin (2*j.variety.dim)) (Fin (2*j.variety.dim)) ℤ),
      (∀ x, ι (algebraMap j.K (AlgebraicClosure j.K) x) = σ x) ∧
      (letI := j.variety.analyticTopology ι; Continuous e ∧ Continuous e.symm) ∧
      Function.Injective ρ ∧
      (∀ (f : productOrder j) (x : j.variety.Points) a,
        e (j.variety.toComplex ι (f.val x)) a = ∑ b, ρ f a b • e (j.variety.toComplex ι x) b) ∧
      ∃ k, ∃ D : Coordinates (1 : productOrder j) k, ∃ Y : Actions k (2*j.variety.dim),
        ((⟨k,regularCoefficients D⟩ : Σ m, ProductTable m),2*j.variety.dim,ActionBlock.encodeAction Y) ∈
          homologyPairs ((colemanFamily count g d).sup Sigma.fst) g (tableSlice (colemanFamily count g d)) ∧
        ∃ B : (Fin (2*j.variety.dim) → ℤ) ≃+ (Fin (2*j.variety.dim) → ℤ),
          ∀ i x, B (ρ (basisElement D i) *ᵥ x) = Y i *ᵥ B x := by
  apply embedding_pairs analytic ss cube _ _ j σ
  intro i
  obtain ⟨k,hk,D,mem,_⟩ := coleman_catalog analytic ss count positive cube i
  exact ⟨k,hk,D,mem⟩
end Q473Plus.Effect.RankTables
