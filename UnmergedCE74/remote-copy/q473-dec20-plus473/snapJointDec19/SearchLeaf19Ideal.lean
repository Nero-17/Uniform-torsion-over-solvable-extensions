import NumericFinite
import NumericIdeal

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Payload
variable {Ω K B I : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem finite_ideal_points {J : Type} [Finite J]
    (A : Set (MvPolynomial J Ω))
    (hz : Ring.KrullDimLE 0 (MvPolynomial J Ω ⧸ Ideal.span A)) :
    Finite {x : J → Ω // ∀ f ∈ A, MvPolynomial.aeval x f = 0} := by
  classical
  letI := Fintype.ofFinite J
  letI : Module.Finite Ω (MvPolynomial J Ω ⧸ Ideal.span A) :=
    (Module.finite_iff_krullDimLE_zero Ω
      (MvPolynomial J Ω ⧸ Ideal.span A)).mpr hz
  obtain ⟨p,nz,cert⟩ := numericEliminants A
  exact (numericGrid (fun k => (p k).map (algebraMap Ω Ω))
    (fun k => Polynomial.map_ne_zero (nz k))
    {x : J → Ω | ∀ f ∈ A, MvPolynomial.aeval x f = 0}
    (fun x hx k => numericIdealRoot A (p k) k (cert k) x hx)).1.to_subtype

noncomputable def specialise (z : B → Ω) (p : MvPolynomial (B ⊕ I) K) :
    MvPolynomial (Option I) Ω :=
  MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (z j))
    (fun i => MvPolynomial.X (some i))) p

theorem specialise_eval (z : B → Ω) (p : MvPolynomial (B ⊕ I) K)
    (x : I → Ω) (t : Ω) :
    MvPolynomial.aeval (fun i => Option.elim i t x) (specialise z p) =
      MvPolynomial.aeval (Sum.elim z x) p := by
  unfold specialise
  induction p using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply K Ω (MvPolynomial (Option I) Ω)]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    cases i <;> simp [Option.elim]

noncomputable def fibre_equations (E : List (MvPolynomial (B ⊕ I) K))
    (g : MvPolynomial (B ⊕ I) K) (z : B → Ω) : Set (MvPolynomial (Option I) Ω) :=
  insert (MvPolynomial.X none * specialise z g - 1)
    (specialise z '' {p | p ∈ E})

theorem finite_open_fibre [Finite I] (E : List (MvPolynomial (B ⊕ I) K))
    (g : MvPolynomial (B ⊕ I) K) (z : B → Ω)
    (hz : Ring.KrullDimLE 0
      (MvPolynomial (Option I) Ω ⧸ Ideal.span (fibre_equations E g z))) :
    Finite {x : I → Ω // (∀ p ∈ E, MvPolynomial.aeval (Sum.elim z x) p = 0) ∧
      MvPolynomial.aeval (Sum.elim z x) g ≠ 0} := by
  let T := {x : I → Ω // (∀ p ∈ E, MvPolynomial.aeval (Sum.elim z x) p = 0) ∧
      MvPolynomial.aeval (Sum.elim z x) g ≠ 0}
  let v : T → Option I → Ω := fun x i =>
    Option.elim i (MvPolynomial.aeval (Sum.elim z x.val) g)⁻¹ x.val
  have hv (x : T) : ∀ p ∈ fibre_equations E g z, MvPolynomial.aeval (v x) p = 0 := by
    intro p hp
    rcases hp with rfl | ⟨a,ha,rfl⟩
    · rw [map_sub,map_one,map_mul,MvPolynomial.aeval_X]
      unfold v
      rw [specialise_eval]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ x.property.2)
    · unfold v
      rw [specialise_eval]
      exact x.property.1 a ha
  haveI := finite_ideal_points (fibre_equations E g z) hz
  apply Finite.of_injective (fun x : T =>
    (⟨v x,hv x⟩ : {w : Option I → Ω // ∀ p ∈ fibre_equations E g z, MvPolynomial.aeval w p = 0}))
  intro x y eq
  apply Subtype.ext
  funext i
  exact congrFun (congrArg Subtype.val eq) (some i)

#print axioms finite_open_fibre
end Q473Plus.Effect.FiniteProof.Leaf19
