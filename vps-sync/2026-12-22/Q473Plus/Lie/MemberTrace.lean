import Q473Plus.Effect.TraceConclusion
import Q473.ModelBridge.Actual
import Q473.Main.Representation

namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473Plus.Lie.Primes Q473.Variety

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

theorem member_trace_model {J K L : Type} [Fintype J] [DecidableEq J]
    [Field K] [CharZero K] [Field L] {p D : ℕ} [CharP L p]
    (M : Matrix (Fin (Module.finrank ℤ (MemberOrder i))) (Fin (Module.finrank ℤ (MemberOrder i))) ℤ)
    (hg : ∀ s t, M s t = (basisMatrices ρ b i s * basisMatrices ρ b i t).trace)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p)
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
    (mult : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ 2*g) :
    TraceModel (basisMatrices ρ b i) g L := by
  have expand (r : MemberOrder i) : ∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → ℤ,
      matrixAction (ρ i) (b i) r = ∑ t, c t • basisMatrices ρ b i t := by
    obtain ⟨c,hc⟩ := finBasis_generates (MemberOrder i) r
    refine ⟨c, ?_⟩
    rw [← hc, map_sum]
    simp only [map_zsmul, basisMatrices]
  refine traceModel_of_split_action _ _ (basisMatrices ρ b i) M hM hd hp P Q h1 h2 C
    closed rowExists copies U V hUV he mult ?_ ?_ (fun t => expand (Module.finBasis ℤ _ t)) hg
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

theorem member_prime_bound {p C D : ℕ} [Fact p.Prime]
    (m : ModRepresentation (action i.variety) g p)
    (hq : StableQuotients (S := fun _ : Unit => Fin (Module.finrank ℤ (MemberOrder i)))
      (fun _ => basisMatrices ρ b i) C m.matrices)
    (models : D < p → ∀ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)),
      TraceModel (basisMatrices ρ b i) g L)
    (x : i.variety.Points) (hx : x ≠ 0) (hk : p • x = 0)
    (h : ℕ) (hfix : fixedAt (action i.variety) h x) :
    p ≤ max C (max D (2*g+1)) := by
  let v : division i.variety.Points p := ⟨x, hk⟩
  have hv : m.coordinates v ≠ 0 := by
    intro hz
    have eq : v = 0 := m.coordinates.injective (hz.trans (map_zero m.coordinates).symm)
    exact hx (congrArg Subtype.val eq)
  exact prime_bound_of_trace_model (D := D) _ m.matrices hq (m.coordinates v) hv h
    (fixedAt_of_surjective (action i.variety) m.quotient m.onto h hfix (m.coordinates v)
      (fun a => (m.matrices a).mulVec) (fun σ hs => m.commute σ v v hs))
    (fun hp _ L => models hp L)

end Q473Plus.Effect.Swap
