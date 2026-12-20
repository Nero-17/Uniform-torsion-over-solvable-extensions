import HilbertCoordinateLift
import HilbertRecognize

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_atlas_code {K L R : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{0}} (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    {n : ℕ} (D : PresentationCode R n) (c : R → K)
    (data : hilbertChartPoints U p L → Fin n → L)
    (localCode : hilbertChartPoints U p L → Fin D.1 → L)
    (overlap : ∀ a b, localCode a = localCode b ↔ a.2.val ≫ U.f a.1 = b.2.val ≫ U.f b.1)
    (cover : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ a, localCode a = x)
    (graph : ∀ a, Joint.relation D.2.2.2 c (data a) (localCode a)) :
    ∃ encode : markedPoints p L → Fin D.1 → L, Function.Injective encode ∧
      (∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ y, encode y = x) ∧
      (∀ a, Joint.relation D.2.2.2 c (data a) (encode (chartImage U p a))) := by
  let pick := Function.surjInv (hilbert_chart_surjective U p L)
  have right : ∀ y, chartImage U p (pick y) = y :=
    Function.rightInverse_surjInv (hilbert_chart_surjective U p L)
  have eq (a : hilbertChartPoints U p L) : localCode (pick (chartImage U p a)) = localCode a :=
    (overlap _ _).mpr (congrArg (fun w : markedPoints p L => w.val) (right _))
  refine ⟨fun y => localCode (pick y), ?_, ?_, ?_⟩
  · intro y z h
    exact (right y).symm.trans ((show chartImage U p (pick y) = chartImage U p (pick z)
      from Subtype.ext ((overlap _ _).mp h)).trans (right z))
  · intro x hx
    obtain ⟨a,ha⟩ := cover x hx
    exact ⟨chartImage U p a,(eq a).trans ha⟩
  · intro a
    change Joint.relation D.2.2.2 c (data a) (localCode (pick (chartImage U p a)))
    rw [eq a]
    exact graph a

end Q473Plus.Effect.Payload
