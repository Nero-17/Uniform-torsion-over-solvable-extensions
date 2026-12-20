import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload.HilbertEmbeddedCones
open CategoryTheory AlgebraicGeometry Atlas
open UniformBombieriLang.BirationalTypes
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n : ℕ} {r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)

theorem cones_injective473 : Function.Injective w.cones := by
  intro y z h
  apply w.classify y z (LinearEquiv.refl L (Fin r → L))
  rw [h]
  funext i
  change (fun x : w.arity i → Fin r → L => x) '' w.cones z i = w.cones z i
  simp

theorem code_separates473 (y z : markedPoints q L)
    (a b : (Fin r → L) ≃ₗ[L] (Fin r → L))
    (eq : HilbertConeEncode.f (w.cones y) w.code (w.framed y) a =
      HilbertConeEncode.f (w.cones z) w.code (w.framed z) b) : y = z := by
  apply hilbertSeparateCones (V := fun _ : markedPoints q L => Fin r → L)
    w.cones w.classify y z a b
  unfold HilbertConeEncode.f at eq
  exact congrArg Subtype.val (w.code.injective eq)

theorem code_ranges_disjoint473 (y z : markedPoints q L) (hne : y ≠ z) :
    Disjoint (Set.range (HilbertConeEncode.f (w.cones y) w.code (w.framed y)))
      (Set.range (HilbertConeEncode.f (w.cones z) w.code (w.framed z))) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a,ha⟩ ⟨b,hb⟩
  exact hne (w.code_separates473 y z a b (ha.trans hb.symm))

#print axioms cones_injective473
#print axioms code_ranges_disjoint473
end Q473Plus.Effect.Payload.HilbertEmbeddedCones
