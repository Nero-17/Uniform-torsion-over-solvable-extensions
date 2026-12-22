import Q473Plus.Effect.SplitOnPoints
namespace Q473Plus.Effect.RankTables
open Module
open scoped TensorProduct
variable {L Ω B H : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω]
    [CommRing B] [Algebra L B] [FiniteDimensional L B] [Finite H] [AddCommGroup H]

def pairEval (x y : B →ₐ[L] Ω) : B ⊗[L] B →ₐ[L] Ω :=
  Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)

theorem pairEval_scalar (x y : B →ₐ[L] L) (a b : B →ₐ[L] Ω)
    (hx : ∀ z, algebraMap L Ω (x z) = a z) (hy : ∀ z, algebraMap L Ω (y z) = b z)
    (z : B ⊗[L] B) : algebraMap L Ω (pairEval x y z) = pairEval a b z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp [hu,hv]
  | tmul u v =>
    change algebraMap L Ω (x u * y v) = a u * b v
    rw [map_mul,hx,hy]

def atLabel (e : B ≃ₐ[L] (H → L)) (i : H) : B →ₐ[L] L :=
  (Pi.evalAlgHom L (fun _ : H => L) i).comp e.toAlgHom

theorem split_group_points (Δ : B →ₐ[L] B ⊗[L] B) (ε : B →ₐ[L] L) (neg : B →ₐ[L] B)
    (x : H → B →ₐ[L] Ω) (inj : Function.Injective x)
    (size : finrank L B = Nat.card H)
    (fixed : ∀ i (σ : Ω ≃ₐ[L] Ω) b, σ (x i b) = x i b)
    (add : ∀ i j b, pairEval (x i) (x j) (Δ b) = x (i+j) b)
    (unit : ∀ b, algebraMap L Ω (ε b) = x 0 b)
    (inv : ∀ i b, x i (neg b) = x (-i) b) :
    ∃ e : B ≃ₐ[L] (H → L), (∀ b i, algebraMap L Ω (e b i) = x i b) ∧
      (∀ i j b, pairEval (atLabel e i) (atLabel e j) (Δ b) = e b (i+j)) ∧
      (∀ b, ε b = e b 0) ∧ ∀ i b, e (neg b) i = e b (-i) := by
  obtain ⟨e,he⟩ := etale_split_fixed x inj size fixed
  refine ⟨e,he,?_,?_,?_⟩
  · intro i j b
    apply (algebraMap L Ω).injective
    exact (pairEval_scalar (atLabel e i) (atLabel e j) (x i) (x j)
      (fun z => he z i) (fun z => he z j) (Δ b)).trans ((add i j b).trans (he _ _).symm)
  · intro b
    exact (algebraMap L Ω).injective ((unit b).trans (he b 0).symm)
  · intro i b
    exact (algebraMap L Ω).injective ((he _ _).trans ((inv i b).trans (he _ _).symm))
end Q473Plus.Effect.RankTables
