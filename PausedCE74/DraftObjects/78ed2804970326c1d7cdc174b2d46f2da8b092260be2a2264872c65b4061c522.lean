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
local notation "sat291" => fun v : pointIndex J a.1 → F a.2.1 => satisfies
  (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1)))
  (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))) (Sum.elim base v)
local notation "root291" => nativeRootOccurs E D (wideOccurs J F cs f N) (.inr a)

theorem wideRootFull293 (B : ℕ) (bound : ∀ k, root291 k → k ≤ B) :
    let Y := {v : pointIndex J a.1 → F a.2.1 // (sat291) v}
    Finite Y ∧ Nat.card Y ≤ B ∧ ∀ l : ℕ, Nat.card (Fin l → Y) ≤ B ^ l := by
  classical
  intro Y
  have small : ∀ s : Finset Y, s.card ≤ B := by
    intro s
    let e : Y ↪ (pointIndex J a.1 → F a.2.1) := ⟨Subtype.val,Subtype.val_injective⟩
    apply bound
    refine ⟨base,s.map e,(Finset.card_map _).symm,?_⟩
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  have hf : Finite Y := by
    by_contra h
    letI : Infinite Y := ⟨h⟩
    let e : Fin (B+1) ↪ Y := (Fin.valEmbedding).trans (Infinite.natEmbedding Y)
    have hsmall := small (Finset.univ.map e)
    simp at hsmall
  letI : Fintype Y := Fintype.ofFinite _
  have hc : Fintype.card Y ≤ B := by simpa using small Finset.univ
  refine ⟨hf,by simpa using hc,?_⟩
  intro l
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left hc l

#print axioms wideRootFull293

theorem familyFull293 (g : Ranked K) :
    ∀ b, g.family.valid b → ∀ s : Finset (g.family.points b), g.family.occurs s.card := by
  intro b hb s
  classical
  have he : Fintype.card ↥s = s.card := Fintype.card_coe s
  rw [← he]
  exact ⟨b,hb,⟨(Fintype.equivFin ↥s).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩⟩⟩
#print axioms familyFull293

end Q473Plus.Effect.FiniteProof
