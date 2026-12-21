import Mathlib

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem formallySmoothSquare {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (i : A →+* C) (j : B →+* D)
    (hi : Function.Bijective i) (hj : Function.Bijective j)
    (comm : j.comp f = g.comp i) : f.FormallySmooth ↔ g.FormallySmooth := by
  constructor
  · intro hf
    let e := RingEquiv.ofBijective i hi
    have hinv : e.symm.toRingHom.FormallySmooth :=
      RingHom.FormallySmooth.of_bijective e.symm.bijective
    have h : (j.comp f).comp e.symm.toRingHom = g := by
      rw [comm]
      ext x
      change g (e (e.symm x)) = g x
      rw [e.apply_symm_apply]
    rw [← h]
    exact hinv.comp (hf.comp (RingHom.FormallySmooth.of_bijective hj))
  · intro hg
    let e := RingEquiv.ofBijective j hj
    have hinv : e.symm.toRingHom.FormallySmooth :=
      RingHom.FormallySmooth.of_bijective e.symm.bijective
    have h : e.symm.toRingHom.comp (g.comp i) = f := by
      rw [← comm]
      ext x
      change e.symm (e (f x)) = f x
      rw [e.symm_apply_apply]
    rw [← h]
    exact ((RingHom.FormallySmooth.of_bijective hi).comp hg).comp hinv

#print axioms formallySmoothSquare

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
