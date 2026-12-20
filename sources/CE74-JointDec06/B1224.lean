import HilbertReal24ClassOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)}

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem HilbertReal24ClassOrbit.orbit_iff_point1224
    (C : HilbertReal24ClassOrbit D f valid)
    (z w : {z : Fin n → F // Query.holds D.c valid z}) :
    Query.holds D.c orbit (Sum.elim z.val w.val) ↔ C.point z = C.point w := by
  refine ⟨C.reflectPoint z w, fun h => ?_⟩
  have hw : ∃ b, C.embed (C.point z) b = w.val := by
    rw [h]
    exact ⟨C.frame w, C.roundtrip w⟩
  obtain ⟨b,hb⟩ := hw
  have he := (C.act (C.point z)).action.1 (C.frame z) b
  rw [C.roundtrip z, hb] at he
  exact he

theorem HilbertReal24ClassOrbit.unique_base_iff1224
    (C : HilbertReal24ClassOrbit D f valid)
    (g : X ⟶ Y) (hg : ∀ i, U.f i ≫ g = f i)
    (cover : ∀ a : Spec (.of F) ⟶ X, ∃ i, ∃ x : Spec (.of F) ⟶ U.X i,
      x ≫ U.f i = a)
    (frames : ∀ y, Nonempty (C.V y ≃ₗ[F] (Fin r → F)))
    (legal : ∀ y b, Query.holds D.c valid (C.embed y b)) :
    (∀ z : {z : Fin n → F // Query.holds D.c valid z},
      ∃! a : Spec (.of F) ⟶ X, ∃ i, ∃ x : Spec (.of F) ⟶ U.X i,
        x ≫ U.f i = a ∧ Query.holds D.c orbit (Sum.elim (D.read i x) z.val)) ↔
      Function.Bijective (fun a : Spec (.of F) ⟶ X => a ≫ g) := by
  have test (z : {z : Fin n → F // Query.holds D.c valid z})
      (a : Spec (.of F) ⟶ X) :
      (∃ i, ∃ x : Spec (.of F) ⟶ U.X i,
        x ≫ U.f i = a ∧ Query.holds D.c orbit (Sum.elim (D.read i x) z.val)) ↔
        a ≫ g = C.point z := by
    constructor
    · rintro ⟨i,x,rfl,h⟩
      rw [Category.assoc, hg, ← C.localClass]
      exact C.reflectPoint ⟨_, C.legal i x⟩ z h
    · intro h
      obtain ⟨i,x,rfl⟩ := cover a
      refine ⟨i,x,rfl,(C.orbit_iff_point1224 ⟨_, C.legal i x⟩ z).mpr ?_⟩
      rw [C.localClass, ← hg i, ← Category.assoc]
      exact h
  simp only [test]
  constructor
  · intro h
    have fibres (y : Spec (.of F) ⟶ Y) : ∃! a : Spec (.of F) ⟶ X, a ≫ g = y := by
      obtain ⟨b⟩ := frames y
      let z := (⟨C.embed y b, legal y b⟩ : {z : Fin n → F // Query.holds D.c valid z})
      have e : C.point z = y := C.forget _ _ (C.frame z) b (C.roundtrip z)
      rw [← e]
      exact h z
    exact ⟨fun a b e => (fibres (b ≫ g)).unique e rfl, fun y => (fibres y).exists⟩
  · intro h z
    obtain ⟨a,ha⟩ := h.2 (C.point z)
    exact ⟨a,ha,fun b hb => h.1 (hb.trans ha.symm)⟩

end Q473Plus.Effect.Payload
