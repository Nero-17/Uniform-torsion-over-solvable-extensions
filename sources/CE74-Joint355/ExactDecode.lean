import Q473Plus.Effect.PacketReturn
import Q473Plus.Effect.PatchException

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem unpack_exact_decode
    {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] (A : J → Subalgebra K S)
    {l n : ℕ} (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (b c : ℕ) (i : J) (x : Fin n → A i)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (eqs : List (Formula K (Fin n)))
    (rel : relations x eqs) (p : Packet) (hp : realizesPair A H T α b c i x p.1)
    (N : ℤ) (out : Cut) (correct : returnLaw α (equations α gen eqs) p N out)
    {X : Scheme.{0}} (j : Spec (CommRingCat.of (A i)) ⟶ X) [IsOpenImmersion j] :
    let w := (unpack A H T α gen b c i x full eqs rel p hp N out correct).val
    w = evaluateRing α (List.ofFn x) out.2 ∧
      exceptionSet j α x out.2 =
        (j '' (PrimeSpectrum.basicOpen w : Set (PrimeSpectrum (A i))))ᶜ := by
  exact ⟨rfl, rfl⟩

end Q473Plus.Effect.Payload
