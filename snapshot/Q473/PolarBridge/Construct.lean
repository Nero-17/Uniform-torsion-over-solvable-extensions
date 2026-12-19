import Q473.PolarBridge.IntegralAction
import Q473.PolarBridge.Geometry
import Q473.PolarBridge.Span
import Q473.PolarBridge.Base
import Q473.PolarBridge.Hilbert

namespace Q473.PolarBridge
open Q473.Polar Matrix Module Submodule

variable {R A Y ι : Type*} [Ring R] [StarRing R] [Module.Finite ℤ R]
    [NormedRing A] [StarRing A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    [Fintype ι] [DecidableEq ι]

/-- The same primitive shear is used for the entire set of primes.
The integral coordinates and real span are obtained from the short lattice. -/
theorem construct_marks (f : R →+* A) (hinj : Function.Injective f)
    (hf : ∀ x, f (star x) = star (f x))
    (hspan : Submodule.span ℚ (Set.range f) = ⊤)
    (hint : ∀ x ∈ f.toAddMonoidHom.range, ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ))
    (ρ : A →+* Matrix ι ι ℝ) (hρ : ∀ v, ρ (star v) = (ρ v)ᵀ)
    (hn : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2)
    (D : ModuliData Y (ρ.comp f)) (P i : ℕ) (r : ℝ)
    (hi : i < Module.finrank ℚ A)
    (hdim : Module.finrank ℚ (shortSpan f.toAddMonoidHom.range r) = i)
    (hone : (1 : A) ∈ shortSpan f.toAddMonoidHom.range r) :
    Nonempty (MarkedIntersections Y f.toAddMonoidHom.range i P r) := by
  have hproper : shortSpan f.toAddMonoidHom.range r ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at hdim
    exact hi.ne hdim.symm
  obtain ⟨z, π, φ, x₀, hπ, hφ, hx⟩ := primitive_restriction f r hinj hspan hproper hone
  have hstar (x : R) : ρ.comp f (star x) = (ρ.comp f x)ᵀ := by
    rw [RingHom.comp_apply, RingHom.comp_apply, hf, hρ]
  obtain ⟨H, point, hH, hpoint⟩ := moduli_points hstar D z P
  obtain ⟨j, hj⟩ := exists_hilbert_map ρ hn
  let L := f.toAddMonoidHom.range
  let b := shortRealMap j L r
  let E := ↥(shortReal j L r)
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hb := shortRealMap_injOn j L r hj
  have hm := shortRealMap_metric j L r hj
  letI := base_discrete L r b hm hint
  letI := base_isZLattice L r b (shortRealMap_span j L r)
  let small := shortPairBasis f r hinj hdim
  refine marks_from_shear L r (ringShear f z) (ringShear_mem f z)
    small (fullPairBasis f hinj) π hπ φ hφ x₀ hx b
    (base_finrank L r b hb small) hb hm point ?_
  intro s t hst
  obtain ⟨F, G, hFG, hGF, heq⟩ := hpoint s t hst
  exact integral_four_isometry f hf ρ hρ hn z s t (H s) (H t) F G
    (hH s) (hH t) hFG hGF heq

end Q473.PolarBridge
