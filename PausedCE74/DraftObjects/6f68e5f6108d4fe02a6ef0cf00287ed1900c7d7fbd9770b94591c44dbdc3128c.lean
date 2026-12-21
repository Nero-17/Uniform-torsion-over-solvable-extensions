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
local notation "sat294" => fun v : pointIndex J a.1 → F a.2.1 => satisfies
  (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1)))
  (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))) (Sum.elim base v)
local notation "root294" => nativeRootOccurs E D (wideOccurs J F cs f N) (.inr a)

theorem wideRootInterval294 [DecidableEq (pointIndex J a.1 → F a.2.1)]
    {l : ℕ} (v : Fin l → pointIndex J a.1 → F a.2.1)
    (hs : ∀ i, (sat294) (v i)) :
    (∀ k : ℕ, ∀ hk : k ≤ l,
      root294 (Finset.univ.image (fun i : Fin k => v (Fin.castLE hk i))).card) ∧
    (∀ k m : ℕ, ∀ hkm : k ≤ m, ∀ hm : m ≤ l,
      (Finset.univ.image (fun i : Fin k => v (Fin.castLE (hkm.trans hm) i))).card ≤
      (Finset.univ.image (fun i : Fin m => v (Fin.castLE hm i))).card) := by
  constructor
  · intro k hk
    refine ⟨base, Finset.univ.image (fun i : Fin k => v (Fin.castLE hk i)), rfl, ?_⟩
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hs (Fin.castLE hk i)
  · intro k m hkm hm
    apply Finset.card_le_card
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨Fin.castLE hkm i, Finset.mem_univ _, rfl⟩

#print axioms wideRootInterval294
end Q473Plus.Effect.FiniteProof
