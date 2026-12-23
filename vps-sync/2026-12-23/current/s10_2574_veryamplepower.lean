import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q473.CE74.Power2574
noncomputable section
universe u
variable {E : Scheme.{u}}

/-- A twist is applied to the actual module sheaf at each step. -/
def power (T : E.Modules ⥤ E.Modules) : ℕ → E.Modules ⥤ E.Modules
  | 0 => 𝟭 _
  | n+1 => power T n ⋙ T

theorem power_obj (T : E.Modules ⥤ E.Modules) (n : ℕ) (G : E.Modules) :
    (power T n).obj G = T.obj^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.obj ((power T n).obj G) = _
    rw [ih, Function.iterate_succ_apply']

theorem rescale (T : E.Modules ⥤ E.Modules) (G : E.Modules) (k n : ℕ) :
    (power (power T k) n).obj G = (power T (k*n)).obj G := by
  rw [power_obj, power_obj T (k*n), Function.iterate_mul]
  exact congrArg (fun f : E.Modules → E.Modules => f^[n] G) (funext (power_obj T k))

def twistIso (T : E.Modules ⥤ E.Modules) (G : E.Modules) (k n : ℕ) :
    (power (power T k) n).obj G ≅ (power T (k*n)).obj G :=
  eqToIso (rescale T G k n)

variable {K : Type*} [Field K]

def sectionEquiv (scalars : ∀ M : E.Modules, Module K Γ(M, ⊤))
    {M N : E.Modules} (h : M = N) :
    letI : Module K Γ(M, ⊤) := scalars M
    letI : Module K Γ(N, ⊤) := scalars N
    Γ(M, ⊤) ≃ₗ[K] Γ(N, ⊤) := by
  subst N
  letI := scalars M
  exact LinearEquiv.refl K _

theorem sectionEquiv_apply (scalars : ∀ M : E.Modules, Module K Γ(M, ⊤))
    {M N : E.Modules} (h : M = N) (x : Γ(M, ⊤)) :
    sectionEquiv scalars h x = (eqToIso h).hom.app ⊤ x := by
  subst N
  rfl

theorem same_twist (scalars : ∀ M : E.Modules, Module K Γ(M, ⊤))
    (T : E.Modules ⥤ E.Modules) (G : E.Modules) (k : ℕ) :
    ∀ n : ℕ, let M := (power (power T k) n).obj G
             let N := (power T (k*n)).obj G
             letI : Module K Γ(M, ⊤) := scalars M
             letI : Module K Γ(N, ⊤) := scalars N
             ∃ e : Γ(M, ⊤) ≃ₗ[K] Γ(N, ⊤), ∀ x,
               e x = (twistIso T G k n).hom.app ⊤ x := by
  intro n
  exact ⟨sectionEquiv scalars (rescale T G k n), sectionEquiv_apply scalars _⟩

end
end Q473.CE74.Power2574
