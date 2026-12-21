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

theorem wideRootRepeated292 [DecidableEq (pointIndex J a.1 → F a.2.1)]
    {l : ℕ} (v : Fin l → pointIndex J a.1 → F a.2.1)
    (hs : ∀ i, (sat291) (v i)) :
    root291 (Finset.univ.image v).card := by
  refine ⟨base, Finset.univ.image v, rfl, ?_⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact hs i

#print axioms wideRootRepeated292

theorem familyRepeated292 (g : Ranked K) :
    ∀ b, g.family.valid b → ∀ l : ℕ, ∀ v : Fin l → g.family.points b,
      g.family.occurs (Nat.card (Set.range v)) := by
  intro b hb l v
  classical
  letI : Fintype (Set.range v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact ⟨b,hb,⟨(Fintype.equivFin (Set.range v)).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩⟩⟩
#print axioms familyRepeated292

end Q473Plus.Effect.FiniteProof
