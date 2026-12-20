import HilbertGluedIso

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial

variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] [Field L] [Algebra K L]

theorem hilbert_affine_image {n : ℕ} (x : Fin n → A)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (y : Fin n → L)
    (vanish : ∀ p ∈ RingHom.ker (aeval (R := K) x), aeval y p = 0) :
    ∃ z : markedPoints (Spec.map (CommRingCat.ofHom (algebraMap K A))) L,
      ∀ i, (Spec.preimage z.val).hom (x i) = y i := by
  let f := (aeval (R := K) x).toRingHom
  let g := (aeval (R := K) y).toRingHom
  have onto : Function.Surjective f := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro r
    have hr : r ∈ (aeval (R := K) x).range := by rw [full]; trivial
    exact hr
  have ker : RingHom.ker f ≤ RingHom.ker g := by
    intro p hp
    exact RingHom.mem_ker.mpr (vanish p hp)
  let v := f.liftOfSurjective onto ⟨g,ker⟩
  have ev (p : MvPolynomial (Fin n) K) : v (aeval x p) = aeval y p :=
    f.liftOfSurjective_comp_apply onto ⟨g,ker⟩ p
  have base : CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom v =
      CommRingCat.ofHom (algebraMap K L) := by
    ext k
    change v (algebraMap K A k) = algebraMap K L k
    simpa using ev (C k)
  have compat : Spec.map (CommRingCat.ofHom v) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Spec.map_comp, base]
  refine ⟨⟨Spec.map (CommRingCat.ofHom v),compat⟩,?_⟩
  intro i
  change (Spec.preimage (Spec.map (CommRingCat.ofHom v))).hom (x i) = y i
  rw [Spec.preimage_map]
  change v (x i) = y i
  simpa using ev (X i)

end Q473Plus.Effect.Payload
