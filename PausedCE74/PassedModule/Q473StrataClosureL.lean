import Q473StrataLiftJ

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem pulledDenominatorOpenLex21 {K R S : Type} [Field K] [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (inj : Function.Injective f) (d : R) (hd : d ≠ 0)
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {parent b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {parent b}) ≤ s)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (op : IsOpenMap G.π) (η : G.X) (generic : (chart η).asIdeal = ⊥) (nz : B ≠ 0)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (overBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    ∃ V : Set G.B, IsOpen V ∧ G.π η ∈ V ∧
      (∀ b ∈ V, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal ∧ f d ∉ (chart y).asIdeal) ∧
      (parent '' H.base ⊆ V →
        (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G)) := by
  have nd : f d ≠ 0 := fun h => hd (inj (h.trans (map_zero f).symm))
  have nprod : B * f d ∉ (chart η).asIdeal := by
    rw [generic]
    exact fun he => mul_ne_zero nz nd (Ideal.mem_bot.mp he)
  have bad : ∀ y ∈ H.total, B * f d ∈ (chart (ι y)).asIdeal := by
    intro y hy
    exact Ideal.mul_mem_right _ _ (closed y hy)
  obtain ⟨V,ho,hη,live,lex⟩ :=
    denominatorOpenLex21 h small parent irr dim (B * f d) chart cont op η nprod ι emb overBase bad
  refine ⟨V,ho,hη,?_,lex⟩
  intro b hb
  obtain ⟨y,hy,good⟩ := live b hb
  exact ⟨y,hy,fun hB => good (Ideal.mul_mem_right _ _ hB),
    fun hf => good (Ideal.mul_mem_left _ _ hf)⟩

#print axioms pulledDenominatorOpenLex21
end Q473Plus.Effect.FiniteProof.Strat22
