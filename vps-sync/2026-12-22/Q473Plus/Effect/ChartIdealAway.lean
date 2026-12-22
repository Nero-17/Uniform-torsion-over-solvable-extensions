import Q473Plus.Effect.LinearCoverMap
import Q473Plus.Effect.ScaledIdeal

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r m : ℕ}

theorem chart_ideal_away {R B : Type} [CommRing B]
    (c : R → Ω) (g : Fin m → Formula R (Fin r))
    (hom : ∀ i, ∃ n, ((g i).poly c).IsHomogeneous n)
    (π : MvPolynomial (Fin r) Ω →+* B) (v : Fin r → MvPolynomial (Fin r) Ω)
    (u : Bˣ) (ψ : MvPolynomial (Fin r) Ω →+* B)
    (ev : ∀ p, ψ p = eval₂Hom (π.comp C) ((u : B) • (π ∘ v)) p) :
    (equations c g).map ψ = ((equations c g).map (aeval v).toRingHom).map π := by
  choose n hn using hom
  rw [Ideal.map_map,equations,Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp]
  have he (i) : ψ ((g i).poly c) = ((u ^ n i : Bˣ) : B) * π (aeval v ((g i).poly c)) := by
    rw [ev,chart_scaled_eval π v _ _ (hn i),Units.val_pow_eq_pow_val]
  simp only [Function.comp_def,he]
  exact scaledIdeal (fun i => π (aeval v ((g i).poly c))) (fun i => u ^ n i)
end Q473Plus.Effect.Atlas.Query

