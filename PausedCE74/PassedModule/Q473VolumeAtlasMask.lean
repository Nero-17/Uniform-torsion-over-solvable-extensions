import Q473Plus.Volume.Atlas
import Q473VolumeChartProjection

open Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

variable {A I C : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m) (tag : I → Option C)

theorem volumeAtlasOverlapZero (o : B.O) (hu : IsUnit (B.F o (x (B.left o)))) :
    Subsingleton (B.D o) := by
  have hz := B.hf o (x (B.left o))
  have hq : Ideal.Quotient.mk (Ideal.span ({x (B.left o)} : Set _)) (x (B.left o)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hq, map_zero] at hz
  obtain ⟨u,hu'⟩ := hu.map (B.π o)
  have hzero : (u : B.D o) = 0 := hu'.trans hz.symm
  have hone : (1 : B.D o) = 0 := by
    calc
      (1 : B.D o) = (u : B.D o) * ↑(u⁻¹) := u.val_inv.symm
      _ = 0 := by rw [hzero, zero_mul]
  exact ⟨fun a b => by calc
    a = 1 * a := (one_mul _).symm
    _ = 1 * b := by rw [hone, zero_mul, zero_mul]
    _ = b := one_mul _⟩

theorem volumeAtlasMaskStable
    (apart : ∀ o, tag (B.left o) ≠ tag (B.right o) → IsUnit (B.F o (x (B.left o))))
    (c : C) (a : B.sections) :
    (fun j => if tag j = some c then a.val j else 0) ∈ B.sections := by
  intro o
  by_cases h : tag (B.left o) = tag (B.right o)
  · by_cases hr : tag (B.right o) = some c
    · simpa only [h, hr, if_true] using a.property o
    · have hl : tag (B.left o) ≠ some c := fun he => hr (h.symm.trans he)
      simp [hr, hl]
  · letI := volumeAtlasOverlapZero B o (apart o h)
    exact Subsingleton.elim _ _

end Q473Plus.Cad
