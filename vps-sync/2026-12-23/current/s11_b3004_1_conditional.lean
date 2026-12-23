import Mathlib

namespace Q473.Transport3004
variable {R M N G : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def transport (e : M ≃ₗ[R] N) (p : M →ₗ[R] M) : N →ₗ[R] N :=
  e.toLinearMap.comp (p.comp e.symm.toLinearMap)

@[simp] theorem transport_apply (e : M ≃ₗ[R] N) (p : M →ₗ[R] M) (x : M) :
    transport e p (e x) = e (p x) := by
  change e (p (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem projection (e : M ≃ₗ[R] N) (p : M →ₗ[R] M)
    (hp : ∀ x, p (p x) = p x) :
    (∀ y, transport e p (transport e p y) = transport e p y) ∧
    (∀ x, e x ∈ LinearMap.ker (transport e p) ↔ x ∈ LinearMap.ker p) := by
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [transport_apply, hp]
  · intro x
    simp [LinearMap.mem_ker]

def onImage (e : M ≃ₗ[R] N) (p : M →ₗ[R] M) :
    LinearMap.range p ≃ₗ[R] LinearMap.range (transport e p) where
  toFun x := ⟨e x.val, by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨e a, by rw [transport_apply, ha]⟩⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨b, hb⟩ := y.property
    refine ⟨e.symm b, ?_⟩
    rw [← hb]
    change p (e.symm b) = e.symm (e (p (e.symm b)))
    rw [e.symm_apply_apply]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)

def restrictImage (p a : M →ₗ[R] M) (h : ∀ x, a (p x) = p (a x)) :
    LinearMap.range p →ₗ[R] LinearMap.range p where
  toFun x := ⟨a x.val, by
    obtain ⟨b, hb⟩ := x.property
    exact ⟨a b, by rw [← h, hb]⟩⟩
  map_add' x y := Subtype.ext (map_add a x.val y.val)
  map_smul' r x := Subtype.ext (map_smul a r x.val)

variable (e : M ≃ₗ[R] N) (p : M →ₗ[R] M)
  (a : G → M →ₗ[R] M) (b : G → N →ₗ[R] N)
  (he : ∀ g x, e (a g x) = b g (e x))
  (hc : ∀ g x, a g (p x) = p (a g x))

include he hc in
theorem transported_commutes (g : G) (y : N) :
    b g (transport e p y) = transport e p (b g y) := by
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [transport_apply, ← he, ← he, transport_apply, hc]

include he hc in
theorem small_conjugacy {I : Type*} [Finite I]
    (u : Module.Basis I R (LinearMap.range p))
    (v : Module.Basis I R (LinearMap.range (transport e p))) :
    ∃ c : (I →₀ R) ≃ₗ[R] (I →₀ R), ∀ g z,
      c (u.repr (restrictImage p (a g) (hc g) (u.repr.symm z))) =
        v.repr (restrictImage (transport e p) (b g)
          (transported_commutes e p a b he hc g) (v.repr.symm (c z))) := by
  refine ⟨u.repr.symm.trans ((onImage e p).trans v.repr), ?_⟩
  intro g z
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  apply congrArg v.repr
  exact Subtype.ext (he g (u.repr.symm z).val)

end Q473.Transport3004
