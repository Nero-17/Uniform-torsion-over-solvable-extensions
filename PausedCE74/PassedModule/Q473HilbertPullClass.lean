import Q473HilbertOrbitOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

namespace FineHilbertRepresentation
variable {K : Type} [Field K] {Y X T S : Scheme.{0}}
    {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    {p : X ⟶ Spec (.of K)} {t : T ⟶ Spec (.of K)} {s : S ⟶ Spec (.of K)}

noncomputable def pullClass473 (A : H.Family p) (a : T ⟶ X) (ha : a ≫ p = t) : H.Family t :=
  (H.classify t).symm ⟨a ≫ (H.classify p A).val, by
    rw [Category.assoc, (H.classify p A).property, ha]⟩

theorem pullClass473_val (A : H.Family p) (a : T ⟶ X) (ha : a ≫ p = t) :
    (H.classify t (H.pullClass473 A a ha)).val = a ≫ (H.classify p A).val := by
  rw [pullClass473, Equiv.apply_symm_apply]

theorem pullClass473_comp (A : H.Family p) (a : T ⟶ X) (ha : a ≫ p = t)
    (b : S ⟶ T) (hb : b ≫ t = s) :
    H.pullClass473 (H.pullClass473 A a ha) b hb =
      H.pullClass473 A (b ≫ a) (by rw [Category.assoc, ha, hb] : (b ≫ a) ≫ p = s) := by
  apply (H.classify s).injective
  apply Subtype.ext
  rw [H.pullClass473_val, H.pullClass473_val, H.pullClass473_val, Category.assoc]

theorem pullClass473_fibre (A : H.Family p) {L : Type} [Field L] [Algebra K L]
    (z : markedPoints p L) : H.pullClass473 A z.val z.property = H.fibre A z := by
  apply (H.classify _).injective
  apply Subtype.ext
  rw [H.pullClass473_val, H.naturality]

end FineHilbertRepresentation

theorem hilbert_orbit_global_family473
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (H : FineHilbertRepresentation q)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∃! A : H.Family p, ∀ i, H.pullClass473 A (U.f i) rfl = families i := by
  have compat := hilbert_orbit_overlap473 p q H families data valid classes
  obtain ⟨g, ⟨hg, hp⟩, uniq⟩ := hilbert_glue_over U p q (H.maps U p families)
    compat (H.maps_base U p families)
  refine ⟨(H.classify p).symm ⟨g,hp⟩, ?_, ?_⟩
  · intro i
    apply (H.classify _).injective
    apply Subtype.ext
    rw [H.pullClass473_val, Equiv.apply_symm_apply]
    exact hg i
  · intro B hB
    apply (H.classify p).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply uniq
    refine ⟨?_, (H.classify p B).property⟩
    intro i
    rw [← H.pullClass473_val B (U.f i) (rfl : U.f i ≫ p = U.f i ≫ p), hB i]
    rfl

end Q473Plus.Effect.Payload

