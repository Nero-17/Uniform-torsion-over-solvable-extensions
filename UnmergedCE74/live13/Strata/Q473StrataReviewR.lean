import Mathlib

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem formallySmoothCancelTarget {A B D : Type*}
    [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (j : B →+* D) (hj : Function.Bijective j)
    (h : (j.comp f).FormallySmooth) : f.FormallySmooth := by
  let e := RingEquiv.ofBijective j hj
  have hinv : e.symm.toRingHom.FormallySmooth :=
    RingHom.FormallySmooth.of_bijective e.symm.bijective
  have heq : e.symm.toRingHom.comp (j.comp f) = f := by
    ext x
    change e.symm (e (f x)) = f x
    exact e.symm_apply_apply _
  exact heq ▸ h.comp hinv

#print axioms formallySmoothCancelTarget

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
