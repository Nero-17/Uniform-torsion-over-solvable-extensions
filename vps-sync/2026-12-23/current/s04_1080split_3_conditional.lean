import Mathlib

namespace Q473.Cotangent1080

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {I : Type*} [Fintype I] (d : I → ℕ)
  (D : ∀ i, V →ₗ[K] (Fin (d i) → K))

/-- In frames at the generic point, evaluate the tensor of pulled-back
volume forms on a block of tangent vectors for each projection. -/
noncomputable def volume (u : ∀ i, Fin (d i) → V) : K :=
  ∏ i, Matrix.det (Matrix.of fun a b : Fin (d i) => D i (u i b) a)

/-- The full-rank differential condition is supplied by generic smoothness
for the dominant maps in characteristic zero. Different blocks of the
tensor may use different lifts, even when the images overlap. -/
theorem volume_unit (rank : ∀ i, Function.Surjective (D i)) :
    ∃ u, volume d D u = 1 := by
  classical
  have lifts (i : I) (b : Fin (d i)) :
      ∃ x, D i x = fun a => if a = b then 1 else 0 :=
    rank i _
  choose u hu using lifts
  refine ⟨u, ?_⟩
  unfold volume
  apply Finset.prod_eq_one
  intro i _
  have h : (Matrix.of fun a b : Fin (d i) => D i (u i b) a) =
      (1 : Matrix (Fin (d i)) (Fin (d i)) K) := by
    ext a b
    simp [hu, Matrix.one_apply]
  rw [h, Matrix.det_one]

/-- Evaluation on tangent vectors realizes the generic cotangent tensor
as a function of its slots. The generic line has a chosen frame. -/
theorem generic_embedding (rank : ∀ i, Function.Surjective (D i)) :
    Function.Injective (fun c : K => fun u => c * volume d D u) := by
  obtain ⟨u, hu⟩ := volume_unit d D rank
  intro a b h
  simpa only [hu, mul_one] using congrFun h u

/-- Apply on each nonempty trivializing open. The line coefficient
restricts injectively to the generic point by torsion-freeness. The
compatibility formula expresses the determinant construction in frames. -/
theorem section_embedding {S T : Type*}
    (rank : ∀ i, Function.Surjective (D i))
    (coeff : S → K) (torsionFree : Function.Injective coeff)
    (pull : S → T) (evaluate : T → (∀ i, Fin (d i) → V) → K)
    (formula : ∀ s u, evaluate (pull s) u = coeff s * volume d D u) :
    Function.Injective pull := by
  intro s t h
  apply torsionFree
  apply generic_embedding d D rank
  funext u
  change coeff s * volume d D u = coeff t * volume d D u
  rw [← formula, ← formula, h]

end Q473.Cotangent1080
