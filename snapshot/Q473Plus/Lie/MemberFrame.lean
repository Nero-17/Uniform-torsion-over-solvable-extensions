import Q473Plus.Lie.GeometricTrace
import Q473Plus.Lie.BasisFrame
import Q473Plus.Lie.SwapTransfer
namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473Plus.Lie.Primes Q473.Variety

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

open Q473Plus.Lie Q473Plus.Lie.Grid.Model Q473Plus.Lie.Nearby

set_option maxHeartbeats 1600000 in
theorem MemberSplitOrder.frame {p D : ℕ} [Fact p.Prime]
    (data : MemberSplitOrder ρ b i D)
    {F : Type} [Field F] [CharZero F] [Algebra ℚ_[p] F] [Algebra.IsAlgebraic ℚ_[p] F]
    {I : Type} [Fintype I] [DecidableEq I] {s : I → ℕ}
    (S : Set (Mat (2*g) p))
    (z : ∀ j, Fin (s j))
    (w : Fin (Module.finrank ℤ (MemberOrder i)) ≃ (Σ j, Fin (s j) × Fin (s j)))
    (E : Subalgebra F (Matrix (Fin (2*g)) (Fin (2*g)) F)) (f : E ≃ₐ[F] Components s F)
    (he : ∀ t, (Int.castRingHom F).mapMatrix (basisMatrices ρ b i t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → F,
      a = ∑ t, c t • (Int.castRingHom F).mapMatrix (basisMatrices ρ b i t))
    (mem : ∀ t : S, t.val.map ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) ∈ E)
    (L : IntermediateField ℚ_[p] F) (O : LocalIntegers p L) :
    Nonempty (SplitFrame O S (Nat.log p D)) := by
  obtain ⟨J,K,M,hg,hM,hd,P,Q,h1,h2,C,closed,rowExists,copies,U,V,hUV,hact,mult⟩ := data
  have pol := integral_swap_of_split (basisMatrices ρ b i) M hM P Q h1 h2 C closed
    rowExists copies U V hUV hact mult hg
  have expand (r : MemberOrder i) : ∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → ℤ,
      matrixAction (ρ i) (b i) r = ∑ t, c t • basisMatrices ρ b i t := by
    obtain ⟨c,hc⟩ := finBasis_generates (MemberOrder i) r
    refine ⟨c, ?_⟩
    rw [← hc, map_sum]
    simp only [map_zsmul, basisMatrices]
  refine basis_frame S z w M hM hd (basisMatrices ρ b i) ?_ ?_ hg E f he hspan
    (swap_transfer _ _ hM pol) mem L O
  · have one : matrixAction (ρ i) (b i) 1 = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro k
      obtain ⟨x,hx⟩ := (b i).surjective (Pi.single k 1)
      rw [← hx, matrixAction_mulVec, map_one, Matrix.one_mulVec]
      rfl
    rw [← one]
    exact expand 1
  · intro s t
    let e := Module.finBasis ℤ (MemberOrder i)
    have mul : matrixAction (ρ i) (b i) (e s * e t) =
        basisMatrices ρ b i s * basisMatrices ρ b i t := by
      apply Matrix.ext_of_mulVec_single
      intro k
      obtain ⟨x,hx⟩ := (b i).surjective (Pi.single k 1)
      rw [← hx, ← Matrix.mulVec_mulVec]
      simp only [basisMatrices, matrixAction_mulVec, map_mul]
      rfl
    rw [← mul]
    exact expand _

end Q473Plus.Effect.Swap
