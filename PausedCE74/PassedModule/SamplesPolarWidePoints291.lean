import CommonWide
import SearchRootBatchCount
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {K I : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (base : baseIndex a.1 → F a.2.1)

theorem wideRootFinset291 (s : Finset (pointIndex J a.1 → F a.2.1))
    (hs : ∀ v ∈ s, (fun v : pointIndex J a.1 → F a.2.1 => satisfies (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1))) (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))) (Sum.elim base v)) v) : nativeRootOccurs E D (wideOccurs J F cs f N) (.inr a) s.card := by
  exact ⟨base, s, rfl, hs⟩

theorem wideRootEmbedding291 {m : ℕ} (e : Fin m ↪ (pointIndex J a.1 → F a.2.1))
    (he : ∀ k, (fun v : pointIndex J a.1 → F a.2.1 => satisfies (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1))) (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))) (Sum.elim base v)) (e k)) : nativeRootOccurs E D (wideOccurs J F cs f N) (.inr a) m := by
  refine ⟨base, Finset.univ.map e, by simp, ?_⟩
  intro v hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hv
  exact he k

#print axioms wideRootFinset291
#print axioms wideRootEmbedding291

end Q473Plus.Effect.FiniteProof
