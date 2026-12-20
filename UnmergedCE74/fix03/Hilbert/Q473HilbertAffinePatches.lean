import AtlasImagePatch
import Q473HilbertChartPurity

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert473_affine_patch
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {X Y : Scheme.{0}} (g : X ⟶ Y) (U : Set X)
    (f : A →ₐ[K] B) (inj : Function.Injective f)
    (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y)
    (op : IsOpenMap target) (inside : ∀ t, source t ∈ U)
    (square : ∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' U := by
  obtain ⟨w,hw,patch⟩ := Q473Plus.Effect.Atlas.imagePatch f inj
  let V : Set (PrimeSpectrum A) := (PrimeSpectrum.basicOpen w : Set _)
  have hV : IsOpen V := (PrimeSpectrum.basicOpen w).isOpen
  let p : PrimeSpectrum A := ⟨⊥, by infer_instance⟩
  have hp : p ∈ V := by
    change w ∉ (⊥ : Ideal A)
    simpa using hw
  refine ⟨target '' V, op V hV, ⟨target p, p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨t,ht⟩ := patch q hq
  exact ⟨source t, inside t, (square t).trans (congrArg target ht)⟩

theorem hilbert473_integral_of_affine_patches
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (U : X → Set X) (ho : ∀ x, IsOpen (U x))
    (hi : ∀ x, IsIrreducible (U x)) (hx : ∀ x, x ∈ U x)
    (A B : X → Type) [∀ x, CommRing (A x)] [∀ x, IsDomain (A x)]
    [∀ x, CommRing (B x)] [∀ x, Algebra K (A x)] [∀ x, Algebra K (B x)]
    [∀ x, Algebra.FiniteType K (A x)] [∀ x, Algebra.FiniteType K (B x)]
    (f : ∀ x, A x →ₐ[K] B x) (inj : ∀ x, Function.Injective (f x))
    (source : ∀ x, PrimeSpectrum (B x) → X)
    (target : ∀ x, PrimeSpectrum (A x) → Y)
    (op : ∀ x, IsOpenMap (target x))
    (inside : ∀ x t, source x t ∈ U x)
    (square : ∀ x t, g (source x t) =
      target x (PrimeSpectrum.comap (f x).toRingHom t)) : IsIntegral X := by
  apply hilbert_integral_of_local_images g bij
  intro x
  exact ⟨U x, ho x, hi x, hx x, hilbert473_affine_patch g (U x) (f x)
    (inj x) (source x) (target x) (op x) (inside x) (square x)⟩

end Q473Plus.Effect.Payload
