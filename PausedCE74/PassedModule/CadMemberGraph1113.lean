import CadMemberCoordinates1113
namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem member_marked_graph1113 {g d n a : ℕ} (i : Member g d)
    {A Ω : Type} [CommRing A] [Algebra ℚ A] [Field Ω]
    (emb : i.K →+* Ω) (q : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A)
    (sur : Function.Surjective q) (v w : A →ₐ[ℚ] i.K)
    (collision : ∀ j, emb (v (q (MvPolynomial.X j))) = emb (w (q (MvPolynomial.X j))))
    {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (f : P ≃ Q)
    (marks : Fin (2*a) → P) (marks' : Fin (2*a) → Q)
    (graph : ∀ x y z : P, x + y = z → f x + f y = f z)
    (ordered : ∀ j, f (marks j) = marks' j) :
    v = w ∧ evaluationResidue1113 v = evaluationResidue1113 w ∧
    ∃ e : P ≃+ Q, (∀ x, e x = f x) ∧ e 0 = 0 ∧
      (∀ j, e (marks j) = marks' j) ∧
      ∀ x y z : P, x + y = z ↔ e x + e y = e z := by
  obtain ⟨eq,res,_⟩ := member_coordinates_determine_evaluation1113 i emb q sur v w collision
  let e : P ≃+ Q := { f with map_add' := fun x y => (graph x y (x+y) rfl).symm }
  refine ⟨eq,res,e,fun _ => rfl,map_zero e,ordered,?_⟩
  intro x y z
  rw [← map_add, e.injective.eq_iff]

end Q473Plus.Cad
