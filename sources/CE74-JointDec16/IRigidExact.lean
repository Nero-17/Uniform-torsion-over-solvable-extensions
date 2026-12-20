import IRigidKernel
import IRigidSurj

namespace Q473.ITateProd

theorem levelProjection_surjective (R : Type*) [CommRing R] {M : Type}
    [AddCommGroup M] [Module R M] {p : ℕ}
    (h : Function.Surjective (fun x : M => p • x)) (n : ℕ) :
    Function.Surjective (levelProjection (M := M) R p n) := by
  intro x
  obtain ⟨y,hy⟩ := level_surj R h n x.val x.property
  exact ⟨y, Subtype.ext hy⟩

end Q473.ITateProd
