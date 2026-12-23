import Mathlib

namespace Q473.CE74.ChartEval923
open MvPolynomial
noncomputable section

variable {R K ι : Type*} [CommRing R] [Field K]
    (b : R →+* K) {σ : ι → Type*} (I : ∀ i, Ideal (MvPolynomial (σ i) R)) (i : ι)

def J : Ideal (MvPolynomial (σ i) K) :=
  Ideal.map (MvPolynomial.map b) (I i)

def U := {x : σ i → K // ∀ p ∈ I i, MvPolynomial.eval x (MvPolynomial.map b p) = 0}

theorem vanishes (x : U b I i) :
    J b I i ≤ RingHom.ker (MvPolynomial.aeval x.val : MvPolynomial (σ i) K →ₐ[K] K) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  exact x.property p hp

def evaluate (x : U b I i) : (MvPolynomial (σ i) K ⧸ J b I i) →ₐ[K] K :=
  Ideal.Quotient.liftₐ (J b I i) (MvPolynomial.aeval x.val)
    (fun _ hp => vanishes b I i x hp)

theorem evaluate_mk (x : U b I i) (p : MvPolynomial (σ i) K) :
    evaluate b I i x (Ideal.Quotient.mk (J b I i) p) = MvPolynomial.eval x.val p := by
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (J b I i)
    (MvPolynomial.aeval x.val : MvPolynomial (σ i) K →ₐ[K] K)
    (fun _ hp => vanishes b I i x hp)) p

theorem evaluate_X (x : U b I i) (j : σ i) :
    evaluate b I i x (Ideal.Quotient.mk (J b I i) (MvPolynomial.X j)) = x.val j := by
  rw [evaluate_mk, MvPolynomial.eval_X]

def chartEmbedding :
    U b I i ↪ ((MvPolynomial (σ i) K ⧸ J b I i) →ₐ[K] K) where
  toFun := evaluate b I i
  inj' := by
    intro x y h
    apply Subtype.ext
    funext j
    rw [← evaluate_X b I i x j, ← evaluate_X b I i y j, h]

end
end Q473.CE74.ChartEval923
