import AtlasStrat22Rank
import SearchLeaf19Wide

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Q473Plus.Effect.FiniteProof.Strat22 Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open AlgebraicGeometry MvPolynomial Extend19

variable {K B T : Type} [Field K]

noncomputable def chartIdeal (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) : Ideal (MvPolynomial (Option (B ⊕ T)) K) :=
  Ideal.span (insert (X none * rename some g - 1) (rename some '' {p | p ∈ E}))

noncomputable def chartFamily (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) : GeometricFamily K :=
  let j : MvPolynomial B K →ₐ[K] (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) :=
    (Ideal.Quotient.mkₐ K _).comp (rename (fun b => some (Sum.inl b)))
  let π := Spec.map (CommRingCat.ofHom j.toRingHom)
  ⟨Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)),
    Spec (CommRingCat.of (MvPolynomial B K)), π,
    Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))),
    closure (Set.range π), Set.univ⟩

theorem chart_base (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) :
    AtlasFiniteSet (X := (chartFamily E g).B) (chartFamily E g).base := by
  let G := chartFamily E g
  refine ⟨Unit,inferInstance,fun _ => ⊤,
    fun _ => (⟨closure (Set.range G.π),isClosed_closure⟩ : TopologicalSpace.Closeds G.B),?_⟩
  intro x
  exact ⟨fun h => ⟨(),trivial,h⟩,fun ⟨_,_,h⟩ => h⟩

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

noncomputable def tableFamily (a : wideNode J D) : GeometricFamily (F a.2.1) :=
  chartFamily (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1)))
    (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))).prod

theorem table_attained (a : wideNode J D) (h : Good (tableFamily J F cs f N a)) :
    ∃ b : Ranked (F a.2.1), b.family = tableFamily J F cs f N a ∧ AtlasLocal b ∧
      b.rank = size (tableFamily J F cs f N a) :=
  attained h

#print axioms table_attained
#print axioms chart_base
end Q473Plus.Effect.FiniteProof.Strat23Support
