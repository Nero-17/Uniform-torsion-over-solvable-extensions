import HilbertRecognize
import HilbertPointBound

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem recognize_and_count {K R : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    {n : ℕ} (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (D : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit D = true)
    (interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q f c valid orbit D L))
    {degree bound : ℕ}
    (coords : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ degree →
      Nonempty (markedPoints p L ↪ {x : Fin D.1 → L // D.2.2.1.holds c x}))
    (count : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ degree →
      Finite {x : Fin D.1 → L // D.2.2.1.holds c x} ∧
        Nat.card {x : Fin D.1 → L // D.2.2.1.holds c x} ≤ bound) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ bound := by
  obtain ⟨g,hg,base,iso⟩ := recognize_hilbert_atlas U p q refs f mapBase c one solve
    correct valid orbit D ok interp
  refine ⟨g,hg,base,iso,?_⟩
  intro L _ _ _ hL
  obtain ⟨emb⟩ := coords L hL
  obtain ⟨fin,le⟩ := count L hL
  letI := Finite.of_injective emb emb.injective
  exact hilbert_points_bound g base ⟨by assumption,(Nat.card_le_card_of_injective emb emb.injective).trans le⟩

end Q473Plus.Effect.Payload
