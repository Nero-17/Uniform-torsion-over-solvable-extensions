import Q473HilbertThreeListFibre
import HilbertMarkedGeometry

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph

theorem HilbertMarkedGeometry.threeOrbitRead473
    {K L A : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Encodable A]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n m : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    (y z : markedPoints q L) (labels : Fin (m+m) ≃ w.M)
    (x v : Fin n → L) (related : Query.holds (id : K → K) orbit (Sum.elim x v)) :
    letI := w.ag
    w.read x = family L (w.coords y) (w.mark y) →
    w.read v = family L (w.coords z) (w.mark z) →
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
            ∑ k, a k * (∑ j, b j * symplecticEntry 3 k j) := by
  letI := w.ag
  intro hx hv first second ζ primitive pair marks marked decode xs hit
  obtain ⟨B, C, bc, cb, legalX, legalV, transport⟩ := (w.orbitTest x v).mp related
  rw [hx, hv] at transport
  let equiv : (Fin r → L) ≃ₗ[L] (Fin r → L) :=
    { Matrix.toLin' B with
      invFun := fun a => C.mulVec a
      left_inv := by
        intro a
        change C.mulVec (B.mulVec a) = a
        rw [Matrix.mulVec_mulVec, cb, Matrix.one_mulVec]
      right_inv := by
        intro a
        change B.mulVec (C.mulVec a) = a
        rw [Matrix.mulVec_mulVec, bc, Matrix.one_mulVec] }
  have same := HilbertMarkedGeometry.separation H u U p families r valid orbit D w y z equiv transport
  obtain ⟨i, bound, ys, dec, ne, prev, read⟩ :=
    threeListFibreFirst473 first second ζ primitive pair marks decode xs hit
  refine ⟨legalX, legalV, same, i, bound, ys, dec, ne, prev, ?_⟩
  intro t
  obtain ⟨code, e, basis, form⟩ := read t
  refine ⟨?_, e, ?_, form⟩
  · intro k
    rw [code k, marked k]
  · intro k
    rw [basis k, marked k]

#print axioms HilbertMarkedGeometry.threeOrbitRead473
end Q473Plus.Effect.Payload
