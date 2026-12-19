import Q473.CountBridge.Descent
import Q473.HeightBridge.Canonical

/-! # Canonical height data on the actual section locus of a scheme -/

open AlgebraicGeometry CategoryTheory Filter Module Q473.Height
open scoped Topology

namespace Q473.CountBridge

theorem sectionPoint_closed {S Z : Scheme.{0}} [Subsingleton S]
    (z : Z ⟶ S) [IsSeparated z] (p : sectionPoints z) :
    IsClosed ({p.val} : Set Z) := by
  obtain ⟨s, hs, t, ht⟩ := p.property
  let : IsClosedImmersion (s ≫ z) := by rw [hs]; infer_instance
  let : IsClosedImmersion s := IsClosedImmersion.of_comp s z
  have h : Set.range s = {p.val} := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact (congrArg (fun a => s a) (Subsingleton.elim v t)).trans ht
    · rintro rfl
      exact ⟨t, ht⟩
  rw [← h]
  exact s.isClosedEmbedding.isClosed_range

/-- A separated target over a number field with canonical height data.
All projective coordinates and residue evaluations are indexed by the
whole section locus of the indicated structural morphism. -/
inductive heightTarget : ∀ (S Z : Scheme.{0}), (Z ⟶ S) → Prop where
  | ofCanonical (k : Type) [Field k] [NumberField k] (Z : Scheme.{0})
    (z : Z ⟶ Spec (CommRingCat.of k)) [IsSeparated z]
    [IrreducibleSpace Z] [Nontrivial Z]
    (F A I D : Type) [Field F] [CharZero F]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
    (affine : Type) [CommRing affine] [Algebra k affine] [Algebra.FiniteType k affine]
    [Algebra affine F] [IsFractionRing affine F] [Algebra k F] [IsScalarTower k affine F]
    (x : sectionPoints z → D → k) (R : sectionPoints z → Subring F) (φ : ∀ p, R p →+* k)
    (f : A → I → F) (J : A → F)
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ F (f a j)))
    (U : Set Z) (hU : IsOpen U) (hne : U.Nonempty)
    (hx : ∀ p, x p ≠ 0)
    (inj : ∀ p q (c : k), c ≠ 0 → (∀ i, x p i = c * x q i) → p = q)
    (i₀ : D) (normalized : ∀ p : sectionPoints z, p.val ∈ U → x p i₀ = 1)
    (generators : D → affine)
    (generate : Algebra.adjoin k (Set.range generators) = ⊤)
    (spec : ∀ p : sectionPoints z, p.val ∈ U → affine →ₐ[k] k)
    (heval : ∀ p hp a, algebraMap affine F a ∈ R p ∧
      residueEval R φ (algebraMap affine F a) p = spec p hp a)
    (chart_eval : ∀ p hp j, spec p hp (generators j) = x p j / x p i₀)
    (domain : ∀ g : F, ∃ O : Set Z, IsOpen O ∧ O.Nonempty ∧
      ∀ p : sectionPoints z, p.val ∈ O → g ∈ R p)
    (frame : A → Basis I F Ω[F⁄ℚ])
    (differentials : ∀ a i, KaehlerDifferential.D ℚ F (f a i) = frame a i)
    (V W T : ℕ → Type)
    [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] [∀ m, FiniteDimensional k (V m)]
    [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)] [∀ m, FiniteDimensional k (W m)]
    [∀ m, AddCommGroup (T m)] [∀ m, Module k (T m)]
    (incl : ∀ m, T m →ₗ[k] V m) (restrict : ∀ m, V m →ₗ[k] W m)
    (exactness : ∀ m, LinearMap.range (incl m) = LinearMap.ker (restrict m))
    (n : ℕ) (c C : ℝ) (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k (V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (W m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (scale : ∀ m, T m →ₗ[k] F) (injective : ∀ m, Function.Injective (scale m))
    (B : ∀ m, T m → Finset (canonicalPlaces k).Place)
    (model : ∀ m t u, u ∉ B m t → IntegralChartModel.{0,0,0,0,0,0}
      (fun p : sectionPoints z => p.val ∈ U)
      ((canonicalPlaces k).abv u).toMonoidWithZeroHom
      (fun p a i => residueEval R φ (f a i) p)
      (fun p a j => residueEval R φ (scale m t * algebraMap affine F (generators j) / J a ^ m) p))
    (Y : (canonicalPlaces k).Place → Type) [∀ u, TopologicalSpace (Y u)]
    (s : ∀ u, Set (Y u)) (hs : ∀ u, IsCompact (s u))
    (lift : ∀ u, sectionPoints z → Y u)
    (hlift : ∀ u (p : sectionPoints z), p.val ∈ U → lift u p ∈ s u)
    (valid : ∀ u, Y u → A → Prop)
    (ext : ∀ m, T m → ∀ u, Y u → A → D → ℝ)
    (hlocal : ∀ m t u, ∀ y ∈ s u, ∃ a, (∀ᶠ w in 𝓝 y, valid u w a) ∧
      ∀ j, ContinuousAt (fun w => ext m t u w a j) y)
    (hagrees : ∀ m t u (p : sectionPoints z), p.val ∈ U → ∀ a, valid u (lift u p) a →
      ∀ j, (canonicalPlaces k).abv u
        (residueEval R φ (scale m t * algebraMap affine F (generators j) / J a ^ m) p)
        = ext m t u (lift u p) a j) :
    heightTarget _ Z z

theorem langFor_heightTarget
    (generated : ∀ (K : Type) [Field K] [NumberField K] (x : Option Unit → K),
      (Set.range x).Finite →
      FieldPlaces.generatedHeight x = _root_.Height.logHeight x / Module.finrank ℚ K)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    LangFor heightTarget := by
  intro S Z z h
  cases h with
  | @ofCanonical k _ _ Z z _ _ _ F A I D _ _ _ _ _ _ _ _ affine _ _ _ _ _ _ _
      x R φ f J basis determinant U hU hne hx inj i₀ normalized generators generate spec
      heval chart_eval domain frame differentials V W T _ _ _ _ _ _ _ _ incl restrict
      exactness n c C hc big hyperplane scale injective B model Y _ s hs lift hlift valid
      ext hlocal hagrees =>
    let : Subsingleton (Spec (CommRingCat.of k)) := ⟨fun _ _ =>
      (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
        (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
    have hn := not_dense_of_canonical affine generated external x R φ f J basis determinant
      (fun p : sectionPoints z => p.val) (sectionPoint_closed z) hU hne hx inj i₀ normalized
      generators generate spec heval chart_eval domain frame differentials V W T incl restrict
      exactness n hc big hyperplane scale injective B model Y s hs lift hlift valid ext hlocal hagrees
    intro hd
    apply hn
    exact hd.mono (fun p hp => ⟨⟨p, hp⟩, rfl⟩)

end Q473.CountBridge
