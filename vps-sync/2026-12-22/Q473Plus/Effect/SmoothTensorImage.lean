import Q473Plus.Effect.SmoothDifferentialBasis
import Q473Plus.Effect.IntegralCoordinateMap
import Q473Plus.Effect.TensorBlockCoordinates
import Q473Plus.Effect.AffineTensorImage
namespace Q473Plus.Effect.Degree
variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I] {n : I → ℕ}

theorem smooth_tensor_image (A : Subring K) [Algebra k A] [IsScalarTower k A K]
    [IsFractionRing A K] [IsNoetherianRing A] [IsIntegrallyClosed A]
    {r : ℕ} (b : Module.Basis (Fin r) A (KaehlerDifferential k A))
    (m : I → ℕ) (x : ∀ i, Fin (n i) → K) (c : I → K)
    (hn : productWord k m x c ≠ 0) (h0 : regularProduct k m x c 1)
    (h1 : ∀ i j, regularProduct k m x c (x i j)) :
    (Submodule.span A (Set.range (ratioGenerators x))).FG ∧
    Module.finrank A (Submodule.span A (Set.range (ratioGenerators x))) = 1 ∧
    ∃ (B : Module.Basis (Fin r) K (KaehlerDifferential k K))
      (g : Submodule.span A (Set.range (ratioGenerators x)) →ₗ[A]
        ((∀ i, Fin (m i) → Fin (n i) → Fin r) → A)),
      (∀ j t, t ∈ A → B.coord j (KaehlerDifferential.D k K t) ∈ A) ∧
      Function.Injective g ∧ ∀ s p, (g s p : K) =
        (blockBasis n m B).coord p (s.val • productWord k m x c) := by
  obtain ⟨B,reg⟩ := smooth_differential_basis A b
  obtain ⟨fg,rk,f,inj,eq,hw⟩ := affine_tensor_image A m x c hn h0 h1
  have base (t : k) : algebraMap k K t ∈ A := by
    rw [IsScalarTower.algebraMap_apply k A K]
    exact (algebraMap k A t).property
  obtain ⟨g,hg,he⟩ := integral_coordinate_map (M := ↥(Submodule.span A (Set.range (ratioGenerators x)))) (V := differentialBlocks k K n m) (J := ∀ i, Fin (m i) → Fin (n i) → Fin r) A (blockBasis n m B) f inj
    (fun s p => tensor_descent A base B reg (f s) (fun O hd hc ha => hw O hc ha s) p)
  exact ⟨fg,rk,B,g,reg,hg,fun s p => by rw [he,eq]⟩

end Q473Plus.Effect.Degree
