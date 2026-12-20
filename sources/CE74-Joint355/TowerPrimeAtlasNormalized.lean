import TowerAtlasSubsequence
import Q473Plus.Volume.PrimeAtlasCost
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ j, Algebra ℂ Γ(X, V j)]

local instance towerPrimeCostOverlap (p : I × I) : Nonempty (overlap X U p) := overlap_nonempty X (U p.1) (U p.2)

variable [∀ p : I × I, Algebra ℂ Γ(X, overlap X U p)]

theorem tower_prime_atlas_normalized
    (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ)
    (hU : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)
    (hW : ∀ p (z : ℂ), X.germToFunctionField (overlap X U p)
      (algebraMap ℂ Γ(X, overlap X U p) z) = algebraMap ℂ X.functionField z)
    (aff : ∀ i, IsAffineOpen (U i)) (aff' : ∀ j, IsAffineOpen (V j))
    (cov : ∀ x : X, ∃ i, x ∈ U i) (cov' : ∀ x : X, ∃ j, x ∈ V j)
    (L : FrameChange X U U a a) (T : FrameChange X U V a b) (m : ℕ)
    [∀ j, IsNoetherianRing Γ(X, V j)] [∀ j, IsIntegrallyClosed Γ(X, V j)]
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    [Algebra Z.functionField X.functionField] [IsScalarTower ℂ Z.functionField X.functionField]
    [FiniteDimensional Z.functionField X.functionField]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    {K : Type} [Field K] [Algebra ℂ K] [Algebra K Z.functionField]
    [IsScalarTower ℂ K Z.functionField] [FiniteDimensional K Z.functionField]
    {d : ℕ} (B : Module.Basis (Fin d) Z.functionField (KaehlerDifferential ℂ Z.functionField))
    (C : Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField))

    (sourceBasis : J → Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (targetBasis : ∀ j, Module.Basis (Fin d) Γ(X, V j) (KaehlerDifferential ℂ Γ(X, V j)))
    (frame : ∀ j, (↑(b j) : X.functionField) = C.det
      (affineGenericBasis X (V j) (aff' j) (hV j) (targetBasis j)))
    (x : J → Fin d → K) (y : ∀ j, Fin d → Γ(X, V j)) (s : J → Finset (Fin d))
    (dx : ∀ j i, KaehlerDifferential.D ℂ K (x j i) = sourceBasis j i)
    (xy : ∀ j i, algebraMap Γ(X, V j) X.functionField (y j i) =
      algebraMap Z.functionField X.functionField (algebraMap K Z.functionField (x j i)))
    (fixed : J → Z.functionFieldˣ)
    (pull : ∀ j, Γ(Z, W j) →+* Γ(X, V j))
    (hpull : ∀ j r, algebraMap Γ(X, V j) X.functionField (pull j r) =
      algebraMap Z.functionField X.functionField (Z.germToFunctionField (W j) r))
    (factor : ∀ j, Γ(X, V j))
    (hfactor : ∀ j, algebraMap Γ(X, V j) X.functionField (factor j) =
      algebraMap Z.functionField X.functionField (fixed j))
    [∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → Algebra ℂ (Localization.AtPrime P)]
    (scalars : ∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → ∀ c : ℂ,
      algebraMap ℂ (Localization.AtPrime P) c =
        algebraMap Γ(X, V j) (Localization.AtPrime P) (algebraMap ℂ Γ(X, V j) c))
    {ι : Type} [Fintype ι] [Finite J] {ε : ℚ} (hε : 0 ≤ ε)
    (equations : ι → ∀ j, Γ(Z, W j))
    (centers : ∀ j, ∀ P : Ideal Γ(X, V j), [P.IsPrime] → P.height ≤ 1 →
      (∏ i ∈ s j, y j i) ^ m ∈ P →
      Nonempty (PrimeRayCenter ((algebraMap Γ(X, V j) (Localization.AtPrime P)).comp (pull j))
        ι d m ε (fun i => equations i j)
        (algebraMap Γ(X, V j) (Localization.AtPrime P) (factor j)))) :
    let w := sourcePoleFrame Z B (fun k => pulledDifferentialBasis Z.functionField (sourceBasis k))
      m (pulledPole Z sourceBasis m x dx s) fixed
    let P := ↥(frameSections (R := fun i => (Γ(X, U i) : Type))
      (T := fun p => (Γ(X, overlap X U p) : Type)) Prod.fst Prod.snd
      (fun p => restrictAlg X (W := overlap X U p) inf_le_left (hU p.1) (hW p))
      (fun p => restrictAlg X (W := overlap X U p) inf_le_right (hU p.2) (hW p))
      (fun p => L.unit p.1 p.2 ^ m))
    ∀ [FiniteDimensional ℂ (atlasSpace Z W hZ w)] [FiniteDimensional ℂ P]
      [∀ v i, IsNoetherianRing (Fibre (equations v) i)],
      (∀ v i, equations v i ≠ 0) →
      ∀ D : ∀ v, BoundaryAtlas (atlasValue Z W hZ w) (equations v) m,
      ∀ [∀ v, FiniteDimensional ℂ (D v).sections],
      ∀ r : ℕ, 0 < m →
      ((r+1).factorial : ℝ) / (m : ℝ)^(r+1) * Module.finrank ℂ (atlasSpace Z W hZ w) ≤
      ((r+1).factorial : ℝ) / (m : ℝ)^(r+1) * Module.finrank ℂ P +
        ∑ v, ((r+1).factorial : ℝ) * ((Module.finrank ℂ (D v).sections : ℝ) / (m : ℝ)^r) := by
  intro w P hA hP hN hx D hD r hm
  refine Q473Plus.Cad.tower_normalized_cost r m _ _ (fun v => Module.finrank ℂ (D v).sections) hm ?_
  exact prime_atlas_cost X U V a b hU hV hW aff aff' cov cov'
    L T m Z W hZ B C sourceBasis targetBasis frame x y s dx xy fixed pull hpull factor
    hfactor scalars hε equations centers hx D
#print axioms tower_prime_atlas_normalized
end Q473Plus.Volume.Cartier

