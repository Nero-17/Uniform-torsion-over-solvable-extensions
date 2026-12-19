import Q473Plus.Effect.OrderedTuples
import Mathlib.Algebra.Category.ModuleCat.Stalk
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules)

abbrev underlyingModule : PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := M.val
abbrev stalkSpace (x : X) := (M.presheaf.stalk x : Type)
scoped instance stalkSpaceModule (x : X) : Module (X.presheaf.stalk x) (stalkSpace M x) :=
  inferInstanceAs (Module (X.presheaf.stalk x)
    ↑(TopCat.Presheaf.stalk (underlyingModule M).presheaf x))

def spansAt {U : X.Opens} (s : Γ(M,U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (X.presheaf.stalk x)
    ({M.presheaf.germ U x hx s} : Set (stalkSpace M x)) = ⊤

theorem unit_spans {U : X.Opens} (s : Γ(M,⊤)) (u : Γ(M,U)) (r : Γ(X,U))
    (hr : IsUnit r) (res : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = r • u)
    (x : X) (hx : x ∈ U) (hu : spansAt M u x hx) : spansAt M s x trivial := by
  have eq : M.presheaf.germ ⊤ x trivial s =
      X.presheaf.germ U x hx r • M.presheaf.germ U x hx u := by
    have h := ConcreteCategory.congr_hom
      (M.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) x hx) s
    rw [ConcreteCategory.comp_apply,res] at h
    exact h.symm.trans ((underlyingModule M).germ_smul x U hx r u)
  unfold spansAt at *
  rw [eq]
  obtain ⟨v,hv⟩ := hr.map (X.presheaf.germ U x hx).hom
  apply top_unique
  conv_lhs => rw [← hu]
  apply Submodule.span_le.mpr
  rw [Set.singleton_subset_iff]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(↑(v⁻¹) : X.presheaf.stalk x), ?_⟩
  change (↑(v⁻¹) : X.presheaf.stalk x) •
    ((X.presheaf.germ U x hx).hom r • M.presheaf.germ U x hx u) = _
  rw [← hv,smul_smul,Units.inv_mul,one_smul]
end
end Q473Plus.Effect.Payload
