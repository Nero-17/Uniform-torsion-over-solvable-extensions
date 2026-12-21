import Q473HilbertThreeOrbitRead
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph

theorem HilbertMarkedGeometry.threeCanonicalOrbit473
    {K L A : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Encodable A]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n m : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    (y z : markedPoints q L) (labels : Fin (m+m) ≃ w.M) :
    letI := w.ag
    ∃ x v : Fin n → L,
    Query.holds (id : K → K) valid x ∧ Query.holds (id : K → K) valid v ∧
    w.read x = family L (w.coords y) (w.mark y) ∧
    w.read v = family L (w.coords z) (w.mark z) ∧
    (∀ a, Query.holds (id : K → K) valid a →
      w.read a = family L (w.coords y) (w.mark y) → a = x) ∧
    (∀ b, Query.holds (id : K → K) valid b →
      w.read b = family L (w.coords z) (w.mark z) → b = v) ∧
    (Query.holds (id : K → K) orbit (Sum.elim x v) →
    ∀ (first second : torsionPoints 3 (w.A y) ≃+ (Fin (m+m) → ZMod 3))
      (ζ : L), IsPrimitiveRoot ζ 3 →
    ∀ (pair : torsionPoints 3 (w.A y) →+ torsionPoints 3 (w.A y) →+ ZMod 3)
      (marks : Fin (m+m) → torsionPoints 3 (w.A y)),
    (∀ k, (marks k).val = w.mark y (labels k)) →
    ∀ (decode : A → Fin (m+m) → Fin (m+m) → ZMod 3) (xs : List A),
    threeListFibreCheck473 first second ζ pair marks decode xs = true →
    Query.holds (id : K → K) valid x ∧ Query.holds (id : K → K) valid v ∧ y = z ∧
    ∃ i ≤ Encodable.encode xs, ∃ ys : List A,
      (Encodable.decode i : Option (List A)) = some ys ∧ ys ≠ [] ∧
      (∀ j < i, hilbertListTest473 (threeListFibreCheck473 first second ζ pair marks decode) j = false) ∧
      ∀ t : Fin ys.length,
        (∀ k, (second.symm (decode (ys.get t) k)).val = w.mark y (labels k)) ∧
        ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 (w.A y),
          (∀ k, (e (Pi.single k 1)).val = w.mark y (labels k)) ∧
          ∀ a b, pair (e a) (e b) =
            ∑ k, a k * (∑ j, b j * symplecticEntry 3 k j)) := by
  letI := w.ag
  obtain ⟨x, lx, rx⟩ := w.written y (LinearEquiv.refl L _)
  obtain ⟨v, lv, rv⟩ := w.written z (LinearEquiv.refl L _)
  have hx : w.read x = family L (w.coords y) (w.mark y) := by
    rw [rx]
    funext i
    simp [hilbertPush, Function.comp_def]
  have hv : w.read v = family L (w.coords z) (w.mark z) := by
    rw [rv]
    funext i
    simp [hilbertPush, Function.comp_def]
  refine ⟨x, v, lx, lv, hx, hv, ?_, ?_, ?_⟩
  · intro a ha read
    exact w.unique ha lx (read.trans hx.symm)
  · intro b hb read
    exact w.unique hb lv (read.trans hv.symm)
  · intro related
    exact HilbertMarkedGeometry.threeOrbitRead473 (A := A) H u U p families r valid orbit D
      w y z labels x v related hx hv

#print axioms HilbertMarkedGeometry.threeCanonicalOrbit473
end Q473Plus.Effect.Payload
