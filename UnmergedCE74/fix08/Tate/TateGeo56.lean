import TateGeo27
import TateGeo36
import TateGeo46

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Matrix

theorem pairing_matrix56 {R N : Type} [CommRing R] [Fintype N] [DecidableEq N]
    (a b w : Matrix N N R) (c : R)
    (h : ∀ x y : N → R, dotProduct (a *ᵥ x) (w *ᵥ (b *ᵥ y)) =
      c * dotProduct x (w *ᵥ y)) :
    a.transpose * w * b = c • w := by
  rw [Matrix.mul_assoc]
  apply Matrix.ext
  intro i j
  have t := h (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at t
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    Matrix.transpose_apply, Matrix.smul_apply] using t

theorem geometric_pair_matrix56 {g d p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation) (i : Member g d)
    (B : AbelianVariety i.K) (dim : B.dim = i.variety.dim)
    (χ : Gal i.K →* ℤ_[p]ˣ)
    (pair : ∀ n : ℕ, ↥(division i.variety.Points (p^n)) →+
      ↥(division B.Points (p^n)) →+ ZMod (p^n))
    (compat : ∀ m n : ℕ, 0 < m → ∀ h : m ≤ n,
      ∀ (x : geometricTate i.variety p) (y : geometricTate B p),
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
        (pair n (torsionPoint46 i.variety n x) (torsionPoint46 B n y)) =
        pair m (torsionPoint46 i.variety m x) (torsionPoint46 B m y))
    (equiv : ∀ n : ℕ, 0 < n → ∀ s (x : geometricTate i.variety p) (y : geometricTate B p),
      pair n (torsionPoint46 i.variety n (primaryGaloisRep i.variety p s x))
        (torsionPoint46 B n (primaryGaloisRep B p s y)) =
      PadicInt.toZModPow n (χ s).val *
        pair n (torsionPoint46 i.variety n x) (torsionPoint46 B n y))
    (w : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[p])
    (entries : ∀ (x y : Fin (2*g) → ℤ_[p]) n, 0 < n →
      PadicInt.toZModPow n (dotProduct x (w *ᵥ y)) =
        pair n (torsionPoint46 i.variety n
          ((geometricBasis27 i.variety (actualCoordinates analytic p i)).symm x))
          (torsionPoint46 B n
          ((geometricBasis27 B (partnerCoordinates22 analytic p i B dim)).symm y))) :
    ∀ s, (tateRep analytic p i s).val.transpose * w *
      (partnerTateRep22 analytic p i B dim s).val = (χ s).val • w := by
  obtain ⟨f, hf, he⟩ := geometric_weil_limit46 i.variety B pair χ compat equiv
  let a := (geometricBasis27 i.variety (actualCoordinates analytic p i)).symm
  let b := (geometricBasis27 B (partnerCoordinates22 analytic p i B dim)).symm
  have eval (x y : Fin (2*g) → ℤ_[p]) : dotProduct x (w *ᵥ y) = f (a x) (b y) := by
    apply padic_ext_positive
    intro n hn
    exact (entries x y n hn).trans (hf (a x) (b y) n hn).symm
  intro s
  apply pairing_matrix56
  intro x y
  have ha : a ((tateRep analytic p i s).val *ᵥ x) = primaryGaloisRep i.variety p s (a x) :=
    geometricBasis27_action i.variety (actualCoordinates analytic p i) s x
  have hb : b ((partnerTateRep22 analytic p i B dim s).val *ᵥ y) =
      primaryGaloisRep B p s (b y) :=
    geometricBasis27_action B (partnerCoordinates22 analytic p i B dim) s y
  rw [eval, eval, ha, hb, he]

end Q473Plus
