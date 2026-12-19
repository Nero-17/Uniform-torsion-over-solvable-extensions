import Q473Plus.Lie.MemberOrderData
import Q473Plus.Lie.TraceRadical
import Q473Plus.Lie.BasisFrame
namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473Plus.Lie.Primes Q473.Variety
open Q473Plus.Lie Q473Plus.Lie.Grid.Model Q473.Rank Matrix
variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)
set_option maxHeartbeats 1800000 in
theorem actual_frame {p D : ℕ} [Fact p.Prime]
    (geom : PoincareData i.variety (fun a : MemberOrder i => matrixAction (ρ i) (b i) a))
    (M : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) (Fin (Module.finrank ℤ (MemberOrder i))) ℤ)
    (hg : ∀ s t, M s t = (basisMatrices ρ b i s * basisMatrices ρ b i t).trace)
    (hm : M.det ≠ 0) (hd : M.det.natAbs ≤ D)
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) (O : LocalIntegers p L) :
    Nonempty (Nearby.SplitFrame O (Set.range (linComb (basisMatrices ρ b i) :
      (Fin (Module.finrank ℤ (MemberOrder i)) → ℤ_[p]) → Mat (2*g) p)) (Nat.log p D)) := by
  let e := basisMatrices ρ b i
  obtain ⟨exclude,one,mul⟩ := member_order_data ρ b i geom
  obtain ⟨E,he,span,mem⟩ := reduced_order (AlgebraicClosure ℚ_[p]) e e one mul
    (fun t => ⟨fun s => if s = t then 1 else 0,by simp⟩)
  obtain ⟨n,s,ne,⟨w⟩,⟨f⟩⟩ := Nearby.trace_split e M hm hg E he span
  exact basis_frame (g := g) _ (fun j => ⟨0,Nat.pos_of_ne_zero (ne j).out⟩) w M hm hd e one mul hg
    E f he span (intrinsic_integral_poly (Fintype.card_fin _) e M hm exclude one mul hg _)
    (map_linComb_mem e E mem) L O
end Q473Plus.Effect.Swap
