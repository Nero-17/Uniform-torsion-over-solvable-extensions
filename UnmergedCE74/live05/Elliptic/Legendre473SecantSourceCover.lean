import Legendre473SecantBasicCover

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry Q473.Variety.Legendre473

variable {R : Type} [CommRing R] [Algebra ℚ R]

def secantSourceOpen (p q : WeightedPoint R) (i : RootOrder R × RootOrder R) :
    (Spec (CommRingCat.of R)).Opens :=
  PrimeSpectrum.basicOpen (secantBasicElement (p.translate i.1) (q.translate i.2))

theorem secantSourceOpen_covers (p q : WeightedPoint R)
    (hp : IsCoprime p.a p.b) (hq : IsCoprime q.a q.b)
    (x : Spec (CommRingCat.of R)) :
    ∃ i, x ∈ secantSourceOpen p q i := by
  have hx : (x : PrimeSpectrum R) ∈
      ⨆ k : RootOrder R, ⨆ l : RootOrder R, PrimeSpectrum.basicOpen
        (secantBasicElement (p.translate k) (q.translate l)) := by
    rw [secant_basic_cover p q hp hq]
    trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  exact ⟨(k,l), hl⟩

def secantSourceCover (p q : WeightedPoint R)
    (hp : IsCoprime p.a p.b) (hq : IsCoprime q.a q.b) :
    (Spec (CommRingCat.of R)).OpenCover where
  I₀ := RootOrder R × RootOrder R
  X i := (secantSourceOpen p q i).toScheme
  f i := (secantSourceOpen p q i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (secantSourceOpen p q i).ι)⟩
    intro x
    obtain ⟨i, hi⟩ := secantSourceOpen_covers p q hp hq x
    exact ⟨i, ⟨x, hi⟩, rfl⟩

end Q473.Legendre473
