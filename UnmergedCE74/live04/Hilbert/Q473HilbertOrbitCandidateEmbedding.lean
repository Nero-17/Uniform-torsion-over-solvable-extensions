import Q473HilbertOrbitChartCount

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbertOrbitCandidateEmbedding
    {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}} [Fintype U.I₀]
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {valid : Query R (Fin n)}
    (C : HilbertReal24ClassOrbit D (fun i => U.f i) valid)
    {I : Type} (z : I → {z : Fin n → F // Query.holds D.c valid z})
    (distinct : ∀ a b, Query.holds D.c orbit (Sum.elim (z a).val (z b).val) → a = b)
    (chart : U.I₀ → Type) [∀ i, Fintype (chart i)]
    (pts : ∀ i, chart i → (Spec (.of F) ⟶ U.X i))
    (cover : ∀ a, ∃ i, ∃ t : chart i,
      Query.holds D.c orbit (Sum.elim (D.read i (pts i t)) (z a).val)) :
    (∃ pick : I ↪ (Σ i, chart i), ∀ a,
      pts (pick a).1 (pick a).2 ≫ U.f (pick a).1 = C.point (z a)) ∧
    Finite I ∧ Nat.card I ≤ ∑ i, Fintype.card (chart i) := by
  classical
  let proj : (Σ i, chart i) → (Spec (.of F) ⟶ X) := fun t => pts t.1 t.2 ≫ U.f t.1
  have lift : ∀ a, ∃ t, proj t = C.point (z a) := by
    intro a
    obtain ⟨i,t,h⟩ := cover a
    exact ⟨⟨i,t⟩, (C.localClass i (pts i t)).symm.trans
      (C.reflectPoint ⟨_, C.legal i (pts i t)⟩ (z a) h)⟩
  choose pick hp using lift
  have inj : Function.Injective pick := by
    intro a b h
    apply distinct
    exact (C.orbit_iff_point1224 (z a) (z b)).mpr
      ((hp a).symm.trans ((congrArg proj h).trans (hp b)))
  letI : Finite I := Finite.of_injective pick inj
  refine ⟨⟨⟨pick, inj⟩, hp⟩, inferInstance, ?_⟩
  letI := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective pick inj

#print axioms hilbertOrbitCandidateEmbedding
end Q473Plus.Effect.Payload
