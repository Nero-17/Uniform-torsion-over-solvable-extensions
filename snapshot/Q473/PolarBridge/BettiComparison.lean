import Q473.PolarBridge.Presentation
import Q473.PolarBridge.BettiTrace
import Q473.PolarBridge.BettiNorm
import Q473.PolarBridge.BettiOrder
import Q473.PolarBridge.RightJZ

noncomputable section
namespace Q473.PolarBridge

open Q473.Polar Matrix

variable {S R : Type} [Ring S] [StarRing S] [Ring R] {N u : ℕ} {Y : Type*}

/-- The rational and orthonormal real coordinates of the same
Betti action. The columns of the first basis form the integral lattice. -/
structure BettiComparison (S : Type) [Ring S] [StarRing S] (N : ℕ) where
  A : Type
  [ring : Ring A]
  [starA : StarRing A]
  [alg : Algebra ℚ A]
  f : S →+* A
  hinj : Function.Injective f
  hstar : ∀ x, f (star x) = star (f x)
  hspan : Submodule.span ℚ (Set.range f) = ⊤
  rat : A →+* Matrix (Fin N) (Fin N) ℚ
  faithful : Function.Injective rat
  lattice : ∀ x : S, ∀ i j, ∃ z : ℤ, rat (f x) i j = (z : ℚ)
  ρ : A →+* Matrix (Fin N) (Fin N) ℝ
  hρ : ∀ x, ρ (star x) = (ρ x)ᵀ
  B : Matrix (Fin N) (Fin N) ℝ
  C : Matrix (Fin N) (Fin N) ℝ
  inverse : C * B = 1
  conjugate : ∀ x, ρ x = B * (rat x).map (fun q : ℚ => (q : ℝ)) * C

namespace BettiComparison

variable (D : BettiComparison S N)

def realAction : S →+* Matrix (Fin N) (Fin N) ℝ := by
  letI := D.ring
  exact D.ρ.comp D.f

/-- Finiteness of the order, the trace lattice, and the norm are
consequences of the two compatible Betti coordinate systems. -/
def toProduct (hN : 0 < N) (split : ZarhinFactor R S)
    (jz : RightJZ S) (moduli : ModuliData Y D.realAction)
    (same : moduli.u = u) : PolarizedProduct R Y N u := by
  letI := D.ring
  letI := D.starA
  letI := D.alg
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Nontrivial D.A := ⟨⟨0, 1, fun h => by
    have hh := congrArg D.rat h
    rw [map_zero, map_one] at hh
    exact zero_ne_one hh⟩⟩
  letI : Module.Finite ℤ S :=
    bettiOrder_finite D.f D.rat D.hinj D.faithful D.lattice
  letI : Module.Free ℤ S :=
    bettiOrder_free D.f D.rat D.hinj D.faithful D.lattice
  have hf := bettiReal_injective D.rat D.ρ D.B D.C D.inverse D.conjugate D.faithful
  letI : NormedRing D.A := bettiNormedRing D.ρ hf
  exact {
    S := S
    A := D.A
    fd := bettiAlgebra_finiteDimensional D.rat D.faithful
    f := D.f
    hinj := D.hinj
    hstar := D.hstar
    hspan := D.hspan
    rat := bettiLinear D.rat
    faithful := D.faithful
    ρ := D.ρ
    hρ := D.hρ
    norm := betti_trace_norm D.ρ hf
    pair := bettiPair D.rat
    integral := bettiPair_integral D.f D.hstar D.rat D.lattice
    realizes := bettiPair_realizes D.rat D.ρ D.hρ D.B D.C D.inverse D.conjugate
    moduli := moduli
    same_level := same
    split := split
    jz := jz.representatives
  }

end BettiComparison
end Q473.PolarBridge
end
