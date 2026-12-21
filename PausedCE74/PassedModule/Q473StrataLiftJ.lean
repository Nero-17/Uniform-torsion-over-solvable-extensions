import Q473StrataLiftI

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem denominatorOpenLex21 {K S : Type} [Field K] [CommRing S]
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {parent b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {parent b}) ≤ s)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (op : IsOpenMap G.π) (η : G.X) (nz : B ∉ (chart η).asIdeal)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (overBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    ∃ V : Set G.B, IsOpen V ∧ G.π η ∈ V ∧
      (∀ b ∈ V, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal) ∧
      (parent '' H.base ⊆ V →
        (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G)) := by
  let U := chart ⁻¹' (PrimeSpectrum.basicOpen B : Set (PrimeSpectrum S))
  have hu : IsOpen U := (PrimeSpectrum.basicOpen B).isOpen.preimage cont
  have live : ∀ b ∈ G.π '' U, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal := by
    rintro b ⟨y,hy,rfl⟩
    exact ⟨y,rfl,hy⟩
  refine ⟨G.π '' U, op U hu, ⟨η,nz,rfl⟩, live, ?_⟩
  intro sub
  exact denominatorFibreLex21 h small parent irr dim B chart cont
    (fun b hb => live _ (sub ⟨b,hb,rfl⟩)) ι emb overBase closed

theorem genericDenominator21 {S : Type} [CommRing S] [IsDomain S] (B : S) (nz : B ≠ 0) :
    B ∉ (⟨⊥, inferInstance⟩ : PrimeSpectrum S).asIdeal :=
  fun h => nz (Ideal.mem_bot.mp h)

#print axioms denominatorOpenLex21
#print axioms genericDenominator21
end Q473Plus.Effect.FiniteProof.Strat22

