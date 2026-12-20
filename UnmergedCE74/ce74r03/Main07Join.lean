import Q473Plus.Surface.AdelicQuadratic
import Q473Plus.Surface.StandardCount

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open QuadraticAlgebra Filter Q473Plus.Exact Topology

theorem nonsquare_principal_count {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace G]
    (ρ : Gal K →* G) (action : G.subtype.comp ρ = LayerCoordinates.representation (Gal K) C)
    (symp : standardDualGroup G)
    (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    (hp : 5 ≤ p) :
    ∃ D : ℤ_[p], ¬ IsSquare (PadicInt.toZMod D) ∧
      ∃ x : QuadraticAlgebra ℤ_[p] D 0, (p : ℤ_[p]) ∣ x.im ∧
      ∀ L : ℕ, 2 ≤ L →
      (∀ E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) 1 (-p),
        ∀ᶠ r : ℕ in atTop, surfaceProfile D p x.re x.im 1 (-p) L r E
          (fun h => 4*r*2^h-7*L+1+correction p L h)) ∧
      realizesProfile A ρ (fun r h => 4*r*2^h-7*L+1+correction p L h) := by
  obtain ⟨D, hD, hn⟩ := quadChoose hp
  have odd : 2 < p := by omega
  obtain ⟨x, hd, H⟩ := principal_profiles analytic bch odd hD
  refine ⟨D, hn, x, hd, ?_⟩
  intro L hL
  have hv : IsUnit ((1 : ℤ_[p])^2-D*(-p)^2) := by rw [unit_residue]; simp
  exact ⟨H L hL, standard_count C G ρ action symp bch odd D p x.re x.im 1 (-p) L
    hv hD (dvd_pow_self _ (by omega)) _ (H L hL)⟩

end Q473Plus.Surface

