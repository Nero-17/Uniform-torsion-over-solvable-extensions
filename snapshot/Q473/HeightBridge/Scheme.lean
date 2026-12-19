import Q473.HeightBridge.Projective
import Q473.HeightBridge.GeneratedHeight
import Q473.HeightBridge.AffineEvaluation
import Q473.HeightBridge.AffineScheme

open AlgebraicGeometry CategoryTheory Module

namespace Q473.Height

variable {P k A I D : Type} [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000 in
/-- A separated integral scheme over a number field with a projective chart,
canonical and hyperplane frames, and integral and local presentations.
The height comparison uses the relative Jacobian theorem as an input. -/
theorem not_dense_of_projective_scheme
    {X : Scheme.{0}} [IsIntegral X] [Nontrivial X]
    (base : X ⟶ Spec (CommRingCat.of k)) [IsSeparated base]
    (rational : P → (Spec (CommRingCat.of k) ⟶ X))
    (hbase : ∀ p, rational p ≫ base = 𝟙 _)
    (U : X.Opens) [Nonempty U]
    [Algebra k Γ(X, U)] [Algebra k X.functionField] [CharZero X.functionField]
    [IsFractionRing Γ(X, U) X.functionField] [IsScalarTower k Γ(X, U) X.functionField]
    (hscalar : algebraMap k Γ(X, U) = (SchemePoints.sectionScalar base U).hom)
    (q : MvPolynomial D k →ₐ[k] Γ(X, U)) (hq : Function.Surjective q)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (x : P → D → k)
    (f : A → I → X.functionField) (L : LineAtlas k X.functionField A)
    (basis : Basis I X.functionField Ω[X.functionField⁄ℚ])
    (determinant : ∀ a, L.J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a j)))
    (hx : ∀ p, x p ≠ 0)
    (inj : ∀ p q (c : k), c ≠ 0 → (∀ i, x p i = c * x q i) → p = q)
    (i₀ : D) (normalized : ∀ p, SchemePoints.point rational p ∈ U → x p i₀ = 1)
    (chart_eval : ∀ p hp j, SchemePoints.spec rational U p hp (q (MvPolynomial.X j)) =
      x p j / x p i₀)
    (frame : A → Basis I X.functionField Ω[X.functionField⁄ℚ])
    (differentials : ∀ a i, KaehlerDifferential.D ℚ X.functionField (f a i) = frame a i)
    (hyper : ∀ j, algebraMap Γ(X, U) X.functionField (q (MvPolynomial.X j)) ∈ L.Hyper)
    (σ : ↥L.Hyper) (hσ : σ.val ≠ 0)
    [∀ m, FiniteDimensional k ↥(L.V m)]
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k ↥(L.V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (L.W σ m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (B : ∀ m, ↥(L.T m) → Finset (canonicalPlaces k).Place)
    (model : ∀ m t u, u ∉ B m t → SpreadData (fun p => SchemePoints.point rational p ∈ U)
      ((canonicalPlaces k).abv u).toMonoidWithZeroHom
      (fun p a i => residueEval (SchemePoints.R rational) (SchemePoints.φ rational) (f a i) p)
      (fun p a j => residueEval (SchemePoints.R rational) (SchemePoints.φ rational)
        (L.scale m t * algebraMap Γ(X, U) X.functionField (q (MvPolynomial.X j)) / L.J a ^ m) p))
    (K : (canonicalPlaces k).Place → Type)
    [∀ u, NormedField (K u)] [∀ u, ProperSpace (K u)]
    (embed : ∀ u, k →+* K u)
    (hnorm : ∀ u z, ‖embed u z‖ = (canonicalPlaces k).abv u z)
    (charts : ∀ u, StandardOpenCharts L.chart (SchemePoints.R rational) (SchemePoints.φ rational) (embed u) x (fun p => SchemePoints.point rational p ∈ U)) :
    ¬ DenseRange (SchemePoints.point rational) := by
  letI : Algebra.FiniteType k Γ(X, U) := affine_chart_finiteType q hq
  have hn : (U : Set X).Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ⟨u.val, u.property⟩
  exact not_dense_projective Γ(X, U) generated external x
    (SchemePoints.R rational) (SchemePoints.φ rational) f L basis determinant
    (SchemePoints.point rational) (SchemePoints.closedPoint_of_section rational base hbase)
    U.isOpen hn hx inj i₀ normalized
    (fun j => q (MvPolynomial.X j)) (affine_chart_generators q hq)
    (SchemePoints.specAlg rational base hbase U hscalar)
    (SchemePoints.eval_section rational U) chart_eval (SchemePoints.domain rational)
    frame differentials hyper σ hσ n hc big hyperplane B model K embed hnorm charts

end Q473.Height
