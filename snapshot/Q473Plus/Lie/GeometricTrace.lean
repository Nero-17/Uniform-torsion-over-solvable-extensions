import Q473.Main.ColemanBounds
import Q473Plus.Lie.MemberSupport
import Q473Plus.Lie.MemberTrace

namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit Q473.Variety
open Q473.DepthBridge Q473.PrimeBridge Q473.GroupTheory Q473Plus.Lie.Primes

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

inductive MemberSplitOrder (D : ℕ) : Prop where
  | mk (J K : Type) [Fintype J] [DecidableEq J] [Field K] [CharZero K]
    (M : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) (Fin (Module.finrank ℤ (MemberOrder i))) ℤ)
    (hg : ∀ s t, M s t = (basisMatrices ρ b i s * basisMatrices ρ b i t).trace)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D)
    (P : Matrix J (Fin (2*g)) K) (Q : Matrix (Fin (2*g)) J K)
    (h1 : Q * P = 1) (h2 : P * Q = 1) (C : Coordinates J)
    (closed : ∀ t ∈ C.units, flipIndex t ∈ C.units)
    (rowExists : ∀ t : C.units, ∃ y, C.block y = t.val.1 ∧ C.row y = t.val.2.1)
    (copies : ∀ u : C.units,
      (Finset.univ.filter fun x => C.block x = u.val.1 ∧ C.row x = u.val.2.2).card =
        C.mult u.val.1)
    (U : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) C.units K)
    (V : Matrix C.units (Fin (Module.finrank ℤ (MemberOrder i))) K)
    (hUV : V * U = 1)
    (he : ∀ t, P * (Int.castRingHom K).mapMatrix (basisMatrices ρ b i t) =
      (∑ u, U t u • standard C u) * P)
    (mult : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ 2*g)

theorem MemberSplitOrder.reduce {D p : ℕ} [Fact p.Prime]
    (w : MemberSplitOrder ρ b i D) (hp : D < p)
    (L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p))) :
    TraceModel (basisMatrices ρ b i) g L := by
  cases w with
  | mk J K M hg hM hd P Q h1 h2 C closed rowExists copies U V hUV he mult =>
    exact member_trace_model ρ b i M hg hM hd hp P Q h1 h2 C closed rowExists copies
      U V hUV he mult

theorem geometric_member_support {B D : ℕ}
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*(3^((2*g)^4)*solvableLineBound (2*g))),
      BoundedCorners (productOrder j) B)
    (splitOrder : ∀ j : Member g d, MemberSplitOrder (chosenHomology comparison)
      (fun a => homologyCoordinates (chosenTorus comparison a).rank) j D) :
    Supported g d (max (B^(2*(2*g*g))) (max D (2*g+1))) := by
  let r := chosenHomology comparison (g := g) (d := d)
  let T := chosenTorus comparison (g := g) (d := d)
  let c := fun j => homologyCoordinates (T j).rank
  have t : IntegralComparison := comparison.integral
  exact member_supported r c (torusFamily r T)
    (fun j => (T j).faithful) (fun j => (T j).rank)
    (individual_of_products r T (products_of_comparison t) quotients (fun A => t.complex A))
    hB hcorner (fun j _ _ hp L => MemberSplitOrder.reduce r c j (splitOrder j) hp L)

end Q473Plus.Effect.Swap
