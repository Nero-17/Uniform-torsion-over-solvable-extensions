import Mathlib

namespace Q473Plus.Effect.Degree
open exteriorPower
variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]
    [Algebra F L] [IsScalarTower k F L] {n : ℕ}

private theorem alternating_det {V W : Type} [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] (e : Module.Basis (Fin n) L V)
    (f : V [⋀^Fin n]→ₗ[L] W) (x : Fin n → V) :
    f x = e.det x • f e := by
  have eq : f = e.det.smulRight (f e) := by
    refine e.ext_alternating fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm,
      AlternatingMap.smulRight_apply, Module.Basis.det_self, one_smul]
  exact congrArg (fun g : V [⋀^Fin n]→ₗ[L] W => g x) eq

theorem tensor_basis_change (b : Module.Basis (Fin n) F (KaehlerDifferential k F))
    (t : Fin n → F) :
    toTensorPower L _ n (ιMulti L n (fun i => KaehlerDifferential.D k L (algebraMap F L (t i)))) =
      algebraMap F L (Matrix.of fun i j => b.repr (KaehlerDifferential.D k F (t j)) i).det •
        toTensorPower L _ n (ιMulti L n (fun i => KaehlerDifferential.map k k F L (b i))) := by
  let e := Pi.basisFun L (Fin n)
  let w := fun i => KaehlerDifferential.map k k F L (b i)
  let f := e.constr L w
  let x := fun j i => algebraMap F L (b.repr (KaehlerDifferential.D k F (t j)) i)
  have image : f ∘ x = fun j => KaehlerDifferential.D k L (algebraMap F L (t j)) := by
    funext j
    change e.constr L w (x j) = _
    rw [Module.Basis.constr_apply_fintype]
    have h := congrArg (KaehlerDifferential.map k k F L)
      (b.sum_repr (KaehlerDifferential.D k F (t j)))
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at h
    simpa only [e, Pi.basisFun_equivFun, LinearEquiv.refl_apply, x, w,
      IsScalarTower.algebraMap_smul] using h
  have basis : f ∘ e = w := funext fun i => e.constr_basis L w i
  have det : e.det x =
      algebraMap F L (Matrix.of fun i j => b.repr (KaehlerDifferential.D k F (t j)) i).det := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
  have wedge := alternating_det e ((ιMulti L n).compLinearMap f) x
  change ιMulti L n (f ∘ x) = e.det x • ιMulti L n (f ∘ e) at wedge
  rw [image, basis, det] at wedge
  rw [wedge, map_smul]

end Q473Plus.Effect.Degree

