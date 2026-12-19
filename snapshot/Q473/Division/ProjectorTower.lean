import Mathlib
import Q473.Division.GeometricImage
import Q473.Division.NumberFieldBound
import Q473.Division.ImageTower

namespace Q473.Division

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type v}
    [AddCommGroup A] [DistribMulAction G A] {U : Type*} [CommGroup U]

/-- Geometric input is restricted to the image of an actual integral
endomorphism with the specified rational right ideal. The existence of that
endomorphism and the injections at all torsion levels are proved here. -/
theorem cmFactor_of_projector {R D : Type*} [Ring R] [Ring D] [Algebra ℚ D]
    [MulSemiringAction G R] [MulSemiringAction G D] [SMulCommClass G ℚ D]
    (ι : R →+* D) (hinj : Function.Injective ι)
    (hspan : Submodule.span ℚ (Set.range ι) = ⊤)
    (evaluate : R → A →+ A)
    (heval : ∀ (s : G) (f : R) (x : A), evaluate (s • f) (s • x) = s • evaluate f x)
    (χ : G →* U) (p g extensionBound : ℕ)
    (CM : ∀ H : Subgroup G, ℕ → ∀ X : ℕ → Type v, (∀ n, H →* Equiv.Perm (X n)) → Prop)
    (H : Subgroup G) (hclosed : IsClosed (H : Set G)) (hindex : H.FiniteIndex)
    (hbound : H.index ≤ extensionBound) (hι : ∀ s ∈ H, ∀ f : R, ι (s • f) = s • ι f)
    (e : D) (he : e * e = e) (hne : e ≠ 0) (hfix : ∀ s ∈ H, s • e = e)
    (himage : ∀ f : R, f ≠ 0 → (∀ s ∈ H, s • f = f) →
      Set.range (fun x : D => ι f * x) = Set.range (fun x : D => e * x) →
      ∀ hf : ∀ s ∈ H, ∀ x : A, evaluate f (s • x) = s • evaluate f x,
        DivisionData (χ.comp H.subtype) (imageLayerAction H (evaluate f) hf p) ∧
        ∃ m : ℕ, 0 < m ∧ m ≤ g ∧ CM H m (imageLayer (evaluate f) p)
          (imageLayerAction H (evaluate f) hf p)) :
    Nonempty (CMFactor (geomLayerAction G A p) (fun J m X σ =>
      IsClosed (J : Set G) ∧ DivisionData (χ.comp J.subtype) σ ∧ CM J m X σ)
      g extensionBound) := by
  obtain ⟨_, _, f, hf, _, hfixed, _, hideal⟩ :=
    exists_fixed_integral_endomorphism ι hinj hspan H hι e he hne hfix
  have equiv : ∀ s ∈ H, ∀ x : A, evaluate f (s • x) = s • evaluate f x := by
    intro s hs x
    simpa only [hfixed s hs] using heval s f x
  obtain ⟨hdata, m, hm, hmg, hcm⟩ := himage f hf hfixed hideal equiv
  exact ⟨⟨H, hindex, hbound, m, hm, hmg, imageLayer (evaluate f) p,
    imageLayerAction H (evaluate f) equiv p, ⟨hclosed, hdata, hcm⟩,
    imageInclusion (evaluate f) p, imageInclusion_equivariant H (evaluate f) equiv p⟩⟩

end Q473.Division
