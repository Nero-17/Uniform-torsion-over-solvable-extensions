import HilbertChartCones
import HilbertAffineImage

namespace Q473Plus.Effect.Payload.HilbertChartCones
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

set_option maxHeartbeats 5000000

theorem meetOfAffine {K A L : Type} [Field K] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] {X P : Scheme.{0}} (p : X ⟶ Spec (.of K)) (emb : X ⟶ P)
    {m n : ℕ} (j : Fin m) (x : Fin m → L)
    (chart : Spec (.of (MvPolynomial {i : Fin m // i ≠ j} K)) ⟶ P)
    (v : Fin n → A) (full : Algebra.adjoin K (Set.range v) = ⊤)
    (y : Fin n → L)
    (vanish : ∀ f ∈ RingHom.ker (aeval (R := K) v), aeval y f = 0)
    (ι : Spec (.of A) ⟶ X)
    (base : ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (project : ∀ z : markedPoints (Spec.map (CommRingCat.ofHom (algebraMap K A))) L,
      (∀ i, (Spec.preimage z.val).hom (v i) = y i) →
      z.val ≫ ι ≫ emb = HilbertParameterCode.pivotPoint K j x ≫ chart) :
    Nonempty ↥(pullback (prod.lift p emb)
      (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (HilbertParameterCode.pivotPoint K j x ≫ chart))) := by
  obtain ⟨z,hz⟩ := hilbert_affine_image v full y vanish
  let t := prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (HilbertParameterCode.pivotPoint K j x ≫ chart)
  have comm : (z.val ≫ ι) ≫ prod.lift p emb = 𝟙 _ ≫ t := by
    rw [Category.id_comp]
    apply prod.hom_ext
    · simpa only [t, Category.assoc, prod.lift_fst, base] using z.property
    · simpa only [t, Category.assoc, prod.lift_snd] using project z hz
  let a := pullback.lift (z.val ≫ ι) (𝟙 _) comm
  exact ⟨a (Classical.arbitrary ↥(Spec (.of L)))⟩

end Q473Plus.Effect.Payload.HilbertChartCones
