import Q473Plus.Effect.RegularChartLift
import Q473Plus.Effect.BigImage
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {I k : Type} [Fintype I] [Field k] [Algebra k X.functionField]
    {n m : I → ℕ}

def tensorChart (M : X.Modules)
    (e : differentialBlocks k X.functionField n m ≃ₗ[X.functionField] stalkSpace M (genericPoint X))
    (U : X.Opens) (h : genericPoint X ∈ U) : Prop :=
  ∃ (A : Subring X.functionField) (_ : IsFractionRing A X.functionField)
    (_ : IsIntegrallyClosed A) (_ : IsNoetherianRing A) (r : ℕ)
    (b : Module.Basis (Fin r) X.functionField (KaehlerDifferential k X.functionField)),
    (∀ t : k, algebraMap k X.functionField t ∈ A) ∧
    (∀ a : A, ∃ f : Γ(X,U), X.presheaf.germ U _ h f = (a : X.functionField)) ∧
    (∀ j t, t ∈ A → b.coord j (KaehlerDifferential.D k X.functionField t) ∈ A) ∧
    (∀ p, ∃ s : Γ(M,U), M.presheaf.germ U _ h s = e (blockBasis n m b p))

set_option maxHeartbeats 800000 in
theorem cotangent_image {ι : Type} (M : X.Modules)
    (e : differentialBlocks k X.functionField n m ≃ₗ[X.functionField] stalkSpace M (genericPoint X))
    (U : ι → X.Opens) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (chart : ∀ i, tensorChart M e (U i) (hp i))
    (hz : ∀ V : X.Opens, ∀ hv : genericPoint X ∈ V,
      Function.Injective (M.presheaf.germ V (genericPoint X) hv))
    (x : ∀ i, Fin (n i) → X.functionField) (c : I → X.functionField)
    (hn : productWord k m x c ≠ 0) (h0 : regularProduct k m x c 1)
    (h1 : ∀ i j, regularProduct k m x c (x i j))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) X.functionField) :
    bigImage k M := by
  have lifts (a : Option (Σ i, Fin (n i))) (i : ι) :
      ∃ s : Γ(M,U i), M.presheaf.germ (U i) _ (hp i) s =
        ratioGenerators x a • e (productWord k m x c) := by
    obtain ⟨A,frac,ic,noeth,r,b,base,lift,reg,hb⟩ := chart i
    rw [← map_smul]
    apply regular_chart_lift M _ (hp i) e A base lift b reg hb
    intro O hd hc _
    apply regular_lattice m x c h0 h1 O hc
    exact Submodule.subset_span (Set.mem_range_self a)
  choose w hw using lifts
  exact big_image_of_cover M U cover hp x _ ((map_ne_zero_iff e e.injective).mpr hn) w hw hz ha
end Q473Plus.Effect.Degree
