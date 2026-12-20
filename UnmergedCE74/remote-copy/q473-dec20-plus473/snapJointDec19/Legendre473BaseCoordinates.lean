import Legendre473BasePoint
import ExactJoinTerminal21Dimension

namespace Q473.Legendre473
open Q473.Main Q473.Variety Q473.ModelBridge Q473Plus.Lie
open scoped Classical

noncomputable section

def FinitePoint.map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (p : FinitePoint K) : FinitePoint L :=
  ⟨(f p.val.1, f p.val.2), by
    simpa only [map_pow, map_sub, map_add, map_mul, map_ofNat] using congrArg f p.property⟩

def FinitePoint.flip {K : Type*} [Field K] (p : FinitePoint K) : FinitePoint K :=
  ⟨(p.val.1, -p.val.2), by change (-p.val.2)^2 = _; rw [neg_sq]; exact p.property⟩

def ofFinitePointEquiv {A : AbelianVariety ℚ}
    (e : Option (FinitePoint (AlgebraicClosure ℚ)) ≃ A.Points)
    (hzero : e none = 0)
    (hneg : ∀ p, e (some (FinitePoint.flip p)) = -e (some p))
    (hgal : ∀ (σ : Gal ℚ) p,
      let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
      σ • e (some p) = e (some (FinitePoint.map τ.toRingEquiv.toRingHom p))) :
    Terminal21Coordinates A where
  point x y := if h : y^2 = x^3 - 4*x^2 + 3*x then e (some ⟨(x,y),h⟩) else 0
  cover z hz := by
    obtain ⟨_ | ⟨⟨x,y⟩,h⟩,rfl⟩ := e.surjective z
    · exact (hz hzero).elim
    · exact ⟨x,y,h,dif_pos h⟩
  nonzero x y h := by
    rw [dif_pos h, ← hzero]
    exact fun he => Option.some_ne_none _ (e.injective he)
  neg x y h := by
    rw [dif_pos (show (-y)^2 = x^3 - 4*x^2 + 3*x by rw [neg_sq,h]), dif_pos h]
    exact hneg ⟨(x,y),h⟩
  inj x y w h hw he := by
    rw [dif_pos h, dif_pos hw] at he
    exact congrArg (fun p : FinitePoint (AlgebraicClosure ℚ) => p.val.2)
      (Option.some.inj (e.injective he))
  gal x y h σ := by
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    have ht : (τ y)^2 = (τ x)^3 - 4*(τ x)^2 + 3*(τ x) := by
      simpa only [map_pow, map_sub, map_add, map_mul, map_ofNat] using congrArg τ h
    dsimp only
    rw [dif_pos h, dif_pos ht]
    exact hgal σ ⟨(x,y),h⟩

end
end Q473.Legendre473
