import Mathlib
namespace Q473Plus.Cad
variable {G X V : Type*} [Group G] [MulAction G X] [MulAction G V]
    (p : X → V) (hp : ∀ (g : G) x, p (g • x) = g • p x)
    (v : V) (hv : ∀ w : V, ∃! g : G, g • v = w)

include hp hv in
theorem free_fiber_bijective :
    Function.Bijective (fun x : {x // p x = v} => Quotient.mk (MulAction.orbitRel G X) x.val) := by
  constructor
  · intro x y hxy
    obtain ⟨g,hg⟩ := Quotient.exact hxy
    change g • y.val = x.val at hg
    have he : g • v = v := by
      rw [← y.property, ← hp, hg, x.property, y.property]
    have h1 : g = 1 := (hv v).unique he (one_smul G v)
    exact Subtype.ext (by simpa [h1] using hg.symm)
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨g,hg,_⟩ := hv (p x)
      refine ⟨⟨g⁻¹ • x, by rw [hp, ← hg, inv_smul_smul]⟩,?_⟩
      exact Quotient.sound ⟨g⁻¹,rfl⟩

noncomputable def freeFiberEquiv : {x // p x = v} ≃ Quotient (MulAction.orbitRel G X) :=
  Equiv.ofBijective _ (free_fiber_bijective p hp v hv)
end Q473Plus.Cad
