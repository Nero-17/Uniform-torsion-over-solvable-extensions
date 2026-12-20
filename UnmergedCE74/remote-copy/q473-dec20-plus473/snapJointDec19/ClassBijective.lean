import ClassInjective
import ClassOnto

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem hilbert_classification_glued
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid)
    (frames : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Spec (.of F) ⟶ Y),
      ∃ b, Query.holds (data F).c valid ((classes F).embed y b))
    (representatives : ∀ (F : Type) [Field F] [IsAlgClosed F]
      (z : {z : Fin n → F // Query.holds (data F).c valid z}),
      ∃ (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
        Query.holds (data F).c orbit (Sum.elim z.val ((data F).read i x)))
    (unique : ∀ (F : Type) [Field F] [IsAlgClosed F] (i j : U.I₀)
      (a : Spec (.of F) ⟶ U.X i) (b : Spec (.of F) ⟶ U.X j),
      Query.holds (data F).c orbit (Sum.elim ((data F).read i a) ((data F).read j b)) →
      a ≫ U.f i = b ≫ U.f j) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  obtain ⟨g, ⟨hg, hp⟩, huniq⟩ :=
    hilbert_real24_class_orbit_glue p q f mapBase data valid classes
  refine ⟨g, ⟨hg, hp, ?_⟩, fun h hh => huniq h ⟨hh.1, hh.2.1⟩⟩
  intro F _ _
  let C := classes F
  refine ⟨C.injective_glued g hg (unique F), C.onto ?_ (representatives F) g hg⟩
  intro y
  obtain ⟨b, hb⟩ := frames F y
  let z : {z : Fin n → F // Query.holds (data F).c valid z} := ⟨C.embed y b, hb⟩
  exact ⟨z, C.forget _ _ (C.frame z) b (C.roundtrip z)⟩

end Q473Plus.Effect.Payload
