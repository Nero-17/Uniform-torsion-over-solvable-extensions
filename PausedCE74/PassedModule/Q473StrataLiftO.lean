import Q473StrataLiftN
import Q473StrataEmptyFiberN
import Q473StrataClosureL

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem retainedPrincipalLex21 {K R S : Type} [Field K] [CommRing R] [CommRing S]
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (f : R →+* S) (d : R) (V : Set G.B)
    (live : ∀ b ∈ V, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal ∧ f d ∉ (chart y).asIdeal)
    (baseChart : G.B → PrimeSpectrum R) (r : R)
    (sub : baseChart ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆ V)
    (irr : ∀ b ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)),
      IrreducibleSpace ↥(G.π ⁻¹' {b}))
    (dim : ∀ b ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)),
      topologicalKrullDim ↥(G.π ⁻¹' {b}) ≤ s)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (aboveBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (cut : ∀ x ∈ H.total, r ∉ (baseChart (G.π (ι x))).asIdeal)
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    (∀ b ∈ H.base, Nonempty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) →
      ∃ y : G.X, G.π y = parent b ∧ B * f d ∉ (chart y).asIdeal) ∧
    (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  let U := baseChart ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))
  have good : ∀ b ∈ U, ∃ y : G.X, G.π y = b ∧ B * f d ∉ (chart y).asIdeal := by
    intro b hb
    obtain ⟨y,hy,hB,hd⟩ := live b (sub hb)
    exact ⟨y,hy,fun bad => ((chart y).isPrime.mem_or_mem bad).elim hB hd⟩
  refine ⟨principalEffectiveLive21 (G := G) (H := H) parent (B * f d) chart
    baseChart r ι aboveBase cut good, ?_⟩
  refine denominatorEffectiveLex21 h small parent U ?_ irr dim (B * f d) chart cont
    good ι emb aboveBase (fun y hy => Ideal.mul_mem_right _ _ (closed y hy))
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [← aboveBase x]
  exact cut x hx

#print axioms retainedPrincipalLex21
end Q473Plus.Effect.FiniteProof.Strat22

