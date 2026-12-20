import AtlasImagePatch
import AtlasLiftPoint
import Q473Plus.Effect.AffineSeparation
namespace Q473Plus.Effect.Atlas
/- Geometry assignments. imagepatch supplies the open in the spectrum, liftpoint
   the algebraic lift. atlas26 joins them here. graphcover and totalgraph use the
   same graph representatives. ratiojoin treats the target independently. -/
variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
  [CommRing B] [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem openPointLift (f : A →ₐ[K] B) (hf : Function.Injective f) :
    ∃ w : A, (∃ x : A →ₐ[K] K, x w ≠ 0) ∧
      ∀ x : A →ₐ[K] K, x w ≠ 0 → ∃ y : B →ₐ[K] K, y.comp f = x := by
  obtain ⟨w,ne,inside⟩ := imagePatch f hf
  refine ⟨w,?_,?_⟩
  · by_contra! h
    exact ne (affine_separates (K := K) K w h)
  · intro x hx
    let p : PrimeSpectrum A := ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime x.toRingHom⟩
    have live : w ∉ p.asIdeal := fun hw => hx (RingHom.mem_ker.mp hw)
    obtain ⟨q,hq⟩ := inside p live
    exact liftPoint_of_comap f x q (congrArg PrimeSpectrum.asIdeal hq)
#print axioms openPointLift
end Q473Plus.Effect.Atlas
