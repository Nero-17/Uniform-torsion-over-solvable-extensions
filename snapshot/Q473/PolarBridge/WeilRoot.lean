import Mathlib

noncomputable section
namespace Q473.PolarBridge

/-- The root with the sign in the complex Weil pairing formula of
Milne, Abelian Varieties, Example 16.3. -/
def complexWeilRoot (n : ℕ) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹

theorem lift_weilRoot {K : Type} [Field K] [IsAlgClosed K]
    (ι : K →+* ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ ζ : K, ι ζ = complexWeilRoot n ∧ IsPrimitiveRoot ζ n := by
  let _ := ι.toAlgebra
  have hp : IsPrimitiveRoot (complexWeilRoot n) n :=
    (Complex.isPrimitiveRoot_exp n hn.ne').inv
  have hi : IsIntegral K (complexWeilRoot n) := (hp.isIntegral hn).tower_top
  have hm : complexWeilRoot n ∈ algebraicClosure K ℂ :=
    mem_algebraicClosure_iff.mpr hi.isAlgebraic
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K ℂ)] at hm
  obtain ⟨ζ, hζ⟩ := (show complexWeilRoot n ∈ Set.range ι from hm)
  refine ⟨ζ, hζ, ?_⟩
  rw [← hζ] at hp
  exact hp.of_map_of_injective ι.injective

end Q473.PolarBridge
end
