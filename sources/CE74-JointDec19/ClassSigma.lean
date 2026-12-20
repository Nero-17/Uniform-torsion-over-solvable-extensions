import ClassSigmaInjective
import ClassSigmaOnto
import HilbertOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_class_sigma
    {K F R : Type} [Field K] [Field F] [Algebra K F]
    {X Y : Scheme.{0}} (U : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) (hg : g ≫ q = p)
    (f : ∀ i, U.X i ⟶ Y) (glued : ∀ i, U.f i ≫ g = f i)
    {n : ℕ} (c : R → F) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → F))
    (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (P : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit P = true)
    (encode : markedPoints p F → Fin P.1 → F) (inj : Function.Injective encode)
    (image : ∀ t : Fin P.1 → F, P.2.2.1.holds c t → ∃ y, encode y = t)
    (point : {z : Fin n → F // Query.holds c valid z} → markedPoints q F)
    (frames : Function.Surjective point)
    (compare : ∀ z w : {z : Fin n → F // Query.holds c valid z},
      Query.holds c orbit (Sum.elim z.val w.val) ↔ point z = point w)
    (localRead : ∀ i (a : Spec (.of F) ⟶ U.X i) (x : markedPoints p F),
      a ≫ U.f i = x.val → ∃ z : {z : Fin n → F // Query.holds c valid z},
        Joint.relation P.2.2.2 c z.val (encode x) ∧ (point z).val = a ≫ f i) :
    Function.Bijective (sigmaMap (F := F) p q g hg) := by
  have reads (x : markedPoints p F) :
      ∃ z : {z : Fin n → F // Query.holds c valid z},
        Joint.relation P.2.2.2 c z.val (encode x) ∧ point z = sigmaMap p q g hg x := by
    obtain ⟨i, a, ha⟩ := hilbert_lift_field_point U x.val
    obtain ⟨z, hz, he⟩ := localRead i a x ha
    refine ⟨z, hz, Subtype.ext ?_⟩
    change (point z).val = x.val ≫ g
    rw [← ha, Category.assoc, glued, he]
  choose z rel eq using reads
  refine ⟨sigmaMap_injective p q g hg c one solve correct valid orbit P ok encode inj
    (fun x => (z x).val) rel ?_, hilbert_class_sigma_onto (sigmaMap p q g hg)
      c one solve correct valid orbit P ok encode (fun x => (z x).val) image rel ?_⟩
  · intro x y h
    exact (compare (z x) (z y)).mpr ((eq x).trans (h.trans (eq y).symm))
  · intro y
    obtain ⟨w, hw⟩ := frames y
    refine ⟨w.val, w.property, fun x h => ?_⟩
    exact (eq x).symm.trans (((compare w (z x)).mp h).symm.trans hw)

end Q473Plus.Effect.Payload
