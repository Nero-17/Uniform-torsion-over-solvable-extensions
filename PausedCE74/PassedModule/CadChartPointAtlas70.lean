import CadChartPointKernel69

open MvPolynomial UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
namespace Q473Plus.Cad

variable {k R I : Type} [Field k] [CommRing R] [Finite I]
  {n : I → ℕ} {S : I → Type} [∀ i, CommRing (S i)]

theorem chart_atlas_point_embedding70
    (L : Set k) (Y : Set (R →+* k))
    (Q : ∀ i, MvPolynomial (Fin (n i)) k →+* S i)
    (onto : ∀ i, Function.Surjective (Q i))
    (lookup : ∀ i, (Fin (n i) → k) → S i →+* k)
    (he : ∀ i, ∀ w ∈ zeroLocus k (RingHom.ker (Q i)),
      ∀ P, lookup i w (Q i P) = eval w P)
    (base : ∀ i, R →+* S i)
    (cover : ∀ y ∈ Y, ∃ i, ∃ w ∈ points L (zeroLocus k (RingHom.ker (Q i))),
      (lookup i w).comp (base i) = y) :
    (∃ code : ↥Y ↪ (Σ i, ↥(points L (zeroLocus k (RingHom.ker (Q i))))),
      ∀ y, (lookup (code y).1 (code y).2.val).comp (base (code y).1) = y.val) ∧
    (∀ i, ∀ w ∈ points L (zeroLocus k (RingHom.ker (Q i))),
      ∀ w' ∈ points L (zeroLocus k (RingHom.ker (Q i))),
      RingHom.ker (lookup i w) ≤ RingHom.ker (lookup i w') ↔ w = w') ∧
    (∀ i j, ∀ w ∈ points L (zeroLocus k (RingHom.ker (Q i))),
      ∀ w' ∈ points L (zeroLocus k (RingHom.ker (Q j))),
      (lookup i w).comp (base i) = (lookup j w').comp (base j) ↔
      ∀ r : R, ∀ P P', Q i P = base i r → Q j P' = base j r →
        eval w P = eval w' P') := by
  classical
  refine ⟨?_,?_,?_⟩
  · have lifts : ∀ y : ↥Y, ∃ c : Σ i, ↥(points L (zeroLocus k (RingHom.ker (Q i)))),
        (lookup c.1 c.2.val).comp (base c.1) = y.val := by
      intro y
      obtain ⟨i,w,hw,eq⟩ := cover y.val y.property
      exact ⟨⟨i,⟨w,hw⟩⟩,eq⟩
    choose code desc using lifts
    have inj : Function.Injective code := by
      intro y y' h
      apply Subtype.ext
      rw [← desc y,← desc y',h]
    exact ⟨⟨code,inj⟩,desc⟩
  · intro i w hw w' hw'
    exact (chart_coordinate_kernel_collision69 (Q i) (onto i) (lookup i w)
      (lookup i w') w w' (he i w hw.1) (he i w' hw'.1)).1
  · intro i j w hw w' hw'
    constructor
    · intro h r P P' hp hp'
      rw [← he i w hw.1,← he j w' hw'.1,hp,hp']
      exact DFunLike.congr_fun h r
    · intro h
      apply DFunLike.ext
      intro r
      obtain ⟨P,hp⟩ := onto i (base i r)
      obtain ⟨P',hp'⟩ := onto j (base j r)
      change lookup i w (base i r) = lookup j w' (base j r)
      rw [← hp,← hp',he i w hw.1,he j w' hw'.1]
      exact h r P P' hp hp'

end Q473Plus.Cad
