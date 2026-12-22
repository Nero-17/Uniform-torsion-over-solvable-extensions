import Q473Plus.Effect.FrameRatio
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module
namespace Q473Plus.Effect.Payload
open Module exteriorPower KaehlerDifferential
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  (S : Type) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  (U : Submonoid R) [IsLocalization U S]

def overlapBasis (b : Basis (Fin n) R (KaehlerDifferential K R)) :
    Basis (Fin n) S (KaehlerDifferential K S) :=
  b.ofIsLocalizedModule S U (KaehlerDifferential.map K K R S)

theorem overlapBasis_D (b : Basis (Fin n) R (KaehlerDifferential K R))
    (x : Fin n → R) (h : ∀ i, b i = D K R (x i)) (i : Fin n) :
    overlapBasis S U b i = D K S (algebraMap R S (x i)) := by
  rw [overlapBasis, Basis.ofIsLocalizedModule_apply,h,map_D]

theorem overlap_det (b c : Basis (Fin n) R (KaehlerDifferential K R)) :
    (overlapBasis S U b).det (overlapBasis S U c) = algebraMap R S (b.det c) := by
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply,overlapBasis]

theorem overlap_wedge (b c : Basis (Fin n) R (KaehlerDifferential K R)) :
    ιMulti S n (overlapBasis S U c) =
      algebraMap R S (b.det c) • ιMulti S n (overlapBasis S U b) := by
  rw [wedgeFrame_change (overlapBasis S U b) (overlapBasis S U c), overlap_det]
end
end Q473Plus.Effect.Payload

