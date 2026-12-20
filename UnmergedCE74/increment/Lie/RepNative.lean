import NativeZeroLift
import RepResidue

namespace Q473Plus.Lie.Grid.Model
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas Matrix

theorem greenberg_rep_native {r d p n c : ℕ} [Fact p.Prime]
    (rank : r ≤ d^2) (hn : 2 ≤ n)
    (x : RepVar r d → ZMod (p ^ (greenbergRepBound d * (n+c))))
    (hx : ∀ f ∈ repSystem r d (d^2), MvPolynomial.eval₂Hom
      (Int.castRingHom (ZMod (p ^ (greenbergRepBound d * (n+c)))))
      x (poly id f) = 0) :
    ∃ z : RepVar r d → ℤ_[p],
      (∀ i, PadicInt.toZModPow (n+c) (z i) = ((x i).val : ZMod (p^(n+c)))) ∧
      (∀ u v, repLin (matrices z) (op (evRep z) repB u v) =
        repLin (matrices z) u * repLin (matrices z) v -
        repLin (matrices z) v * repLin (matrices z) u) ∧
      ∀ y ∈ layer (op (evRep z) repB) ⊤ (d^2), repLin (matrices z) y *ᵥ vectorAt z = 0 := by
  apply greenberg_rep_residue (p := p) (c := c) rank hn x
  intro f hf
  exact (reduce_canonical_intEval (p := p) (k := greenbergRepBound d * (n+c))
    x (poly id f)).trans (hx f hf)

end Q473Plus.Lie.Grid.Model
