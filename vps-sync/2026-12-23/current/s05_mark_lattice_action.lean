import Mathlib

noncomputable section
namespace Q473.MarkLattice

variable (N : ℕ) (Λ : Type*) [AddCommGroup Λ]

def multiple : Λ →+ Λ where
  toFun x := N • x
  map_zero' := nsmul_zero N
  map_add' := fun x y => smul_add N x y

abbrev M := Λ ⧸ (multiple N Λ).range

theorem annihilates (x : M N Λ) : N • x = 0 := by
  refine QuotientAddGroup.induction_on x fun y => ?_
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact ⟨y, rfl⟩

instance moduleM : Module (ZMod N) (M N Λ) :=
  AddCommGroup.zmodModule (annihilates N Λ)

variable {Λ}

theorem stable (F : Λ →+ Λ) :
    (multiple N Λ).range ≤ (multiple N Λ).range.comap F := by
  rintro _ ⟨x, rfl⟩
  exact ⟨F x, (map_nsmul F _ _).symm⟩

def induced (F : Λ →+ Λ) : M N Λ →ₗ[ZMod N] M N Λ :=
  AddMonoidHom.toZModLinearMap N
    (QuotientAddGroup.map (multiple N Λ).range (multiple N Λ).range F (stable N F))

@[simp] theorem induced_mk (F : Λ →+ Λ) (x : Λ) :
    induced N F (QuotientAddGroup.mk x) = QuotientAddGroup.mk (F x) := rfl

@[simp] theorem induced_comp (F G : Λ →+ Λ) :
    induced N (F.comp G) = (induced N F).comp (induced N G) := by
  apply LinearMap.ext
  intro x
  exact QuotientAddGroup.induction_on x fun _ => rfl

@[simp] theorem induced_id :
    induced N (AddMonoidHom.id Λ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact QuotientAddGroup.induction_on x fun _ => rfl

def levelActions (F G : Λ →+ Λ) :
    Module.End (ZMod N) (M N Λ) × Module.End (ZMod N) (M N Λ) :=
  (induced N F, induced N G)

theorem levelActions_mk (F G : Λ →+ Λ) (x : Λ) :
    (levelActions N F G).1 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (F x) ∧
    (levelActions N F G).2 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (G x) :=
  ⟨rfl, rfl⟩

end Q473.MarkLattice
