import Mathlib

namespace Q473.CE74.MarkedRecovery1205B

/-- The projective equivalence restricted to the embedded varieties is f.
The two hyperplane classes are compared on the source after restriction.
The two polarization maps likewise live in Hom(A,Aᵛ) after pullback. -/
theorem recover {A B I L H : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup H] (N : ℕ) (positive : 0 < N)
    (f : A ≃ B) (a : I → A) (b : I → B)
    (graph : ∀ x y z : A, x + y = z → f x + f y = f z)
    (marks : ∀ i, f (a i) = b i)
    (hyperA hyperPull : L) (restrictEq : hyperA = hyperPull)
    (induced : L → H) (polA : H) (pullPolB : (A ≃+ B) → H)
    (canonicalA : induced hyperA = (2 * N) • polA)
    (canonicalB : ∀ g : A ≃+ B, (∀ x, g x = f x) →
      induced hyperPull = (2 * N) • pullPolB g)
    (torsionFree : ∀ n : ℕ, 0 < n → ∀ h : H, n • h = 0 → h = 0) :
    ∃ g : A ≃+ B, (∀ x, g x = f x) ∧ g 0 = 0 ∧
      (∀ i, g (a i) = b i) ∧ polA = pullPolB g := by
  let g : A ≃+ B :=
    { toEquiv := f
      map_add' := fun x y => (graph x y (x + y) rfl).symm }
  have agrees : ∀ x, g x = f x := fun _ => rfl
  refine ⟨g, agrees, map_zero g, fun i => (agrees _).trans (marks i), ?_⟩
  have scaled : (2 * N) • polA = (2 * N) • pullPolB g :=
    canonicalA.symm.trans ((congrArg induced restrictEq).trans (canonicalB g agrees))
  apply sub_eq_zero.mp
  apply torsionFree (2 * N) (by omega)
  rw [smul_sub, scaled, sub_self]

end Q473.CE74.MarkedRecovery1205B
