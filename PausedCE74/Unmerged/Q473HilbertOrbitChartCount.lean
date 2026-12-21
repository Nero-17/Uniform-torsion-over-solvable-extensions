import Q473HilbertOrbitLifts

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {valid : Query R (Fin n)}
    (C : HilbertReal24ClassOrbit D (fun i => U.f i) valid)

include C in
theorem hilbertOrbitChart_unique
    (z : {z : Fin n → F // Query.holds D.c valid z}) :
    ∃! a : Spec (.of F) ⟶ X, ∃ i, ∃ x : Spec (.of F) ⟶ U.X i,
      x ≫ U.f i = a ∧ Query.holds D.c orbit (Sum.elim (D.read i x) z.val) := by
  obtain ⟨i, x, hx⟩ := hilbert_lift_field_point U (C.point z)
  refine ⟨C.point z, ⟨i, x, hx, ?_⟩, ?_⟩
  · exact (C.orbit_iff_point1224 ⟨_, C.legal i x⟩ z).mpr ((C.localClass i x).trans hx)
  · rintro a ⟨j, y, hy, ho⟩
    exact hy.symm.trans ((C.localClass j y).symm.trans
      (C.reflectPoint ⟨_, C.legal j y⟩ z ho))

include C in
theorem hilbertOrbitChart_count [Fintype U.I₀]
    {I : Type} [Fintype I]
    (z : I → {z : Fin n → F // Query.holds D.c valid z})
    (distinct : ∀ a b, Query.holds D.c orbit (Sum.elim (z a).val (z b).val) → a = b)
    (chart : U.I₀ → Type) [∀ i, Fintype (chart i)]
    (pts : ∀ i, chart i → (Spec (.of F) ⟶ U.X i))
    (covers : ∀ a i (x : Spec (.of F) ⟶ U.X i), x ≫ U.f i = C.point (z a) →
      ∃ t, pts i t = x) :
    Fintype.card I ≤ ∑ i, Fintype.card (chart i) := by
  classical
  let proj : (Σ i, chart i) → (Spec (.of F) ⟶ X) := fun t => pts t.1 t.2 ≫ U.f t.1
  have lift : ∀ a, ∃ t, proj t = C.point (z a) := by
    intro a
    obtain ⟨i,x,hx⟩ := hilbert_lift_field_point U (C.point (z a))
    obtain ⟨t,ht⟩ := covers a i x hx
    refine ⟨⟨i,t⟩, ?_⟩
    change pts i t ≫ U.f i = _
    rw [ht, hx]
  choose pick hp using lift
  have inj : Function.Injective pick := by
    intro a b h
    exact distinct a b ((C.orbit_iff_point1224 (z a) (z b)).mpr
      ((hp a).symm.trans ((congrArg proj h).trans (hp b))))
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective pick inj

#print axioms hilbertOrbitChart_count
end Q473Plus.Effect.Payload
