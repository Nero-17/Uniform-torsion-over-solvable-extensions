import Q473.Division.WeilToBound
import Q473.DepthBridge.GroundMap

/-! Duality on the actual finite torsion subgroups of a variety and its
dual, with values in the corresponding group of roots of unity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.Main
namespace Q473.Division

variable {k : Type} [Field k] {Y D : AbelianVariety k} {N : ℕ}

abbrev WeilCharacter (Y : AbelianVariety k) (N : ℕ) :=
  ↥(division Y.Points N) →+ Additive ↥(rootsOfUnity N (AlgebraicClosure k))

def weilTorsionAction (Y : AbelianVariety k) (N : ℕ)
    (s : Field.absoluteGaloisGroup k) (x : ↥(division Y.Points N)) :
    ↥(division Y.Points N) :=
  ⟨s • x.val, by
    change N • Y.restrict (specAction s) x.val = 0
    rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩

def characterValue (f : WeilCharacter Y N) (x : ↥(division Y.Points N)) :
    (AlgebraicClosure k)ˣ :=
  (Additive.toMul (f x)).val

/-- The dual torsion group is the character group of the original
torsion group. Equivariance is expressed by evaluation on two arguments. -/
structure FiniteWeilLevel (Y D : AbelianVariety k) (N : ℕ) where
  duality : ↥(division D.Points N) ≃+ WeilCharacter Y N
  natural : ∀ (s : Field.absoluteGaloisGroup k)
    (x : ↥(division Y.Points N)) (z : ↥(division D.Points N)),
    (characterValue (duality (weilTorsionAction D N s z)) (weilTorsionAction Y N s x) :
      AlgebraicClosure k) =
      (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from s) (characterValue (duality z) x)

/-- The classical input is entirely over the given number field and its own
algebraic closure, independently of any choice of fixed field or subgroup. -/
def FiniteWeilDuality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (Y : AbelianVariety k), 0 < Y.dim →
    ∃ (D : AbelianVariety k) (polar : GroundMap Y D) (back : GroundMap D Y)
      (d : ℕ), 0 < d ∧ back.comp polar = GroundMap.times Y d ∧
      ∀ N : ℕ, 0 < N → Nonempty (FiniteWeilLevel Y D N)

namespace FiniteWeilLevel
variable (e : FiniteWeilLevel Y D N)

/-- Extend the evaluation by the identity off the torsion layer. -/
def value (x : Y.Points) (z : D.Points) : (AlgebraicClosure k)ˣ := by
  classical
  exact if hx : N • x = 0 then
    if hz : N • z = 0 then characterValue (e.duality ⟨z,hz⟩) ⟨x,hx⟩ else 1
    else 1

theorem value_torsion (x : Y.Points) (z : D.Points) (hx : N • x = 0) (hz : N • z = 0) :
    e.value x z = characterValue (e.duality ⟨z,hz⟩) ⟨x,hx⟩ := by
  unfold value
  rw [dif_pos hx, dif_pos hz]

theorem value_add (x y : Y.Points) (z : D.Points) (hx : N • x = 0) (hy : N • y = 0)
    (hz : N • z = 0) : e.value (x+y) z = e.value x z * e.value y z := by
  have hxy : N • (x+y) = 0 := by rw [smul_add, hx, hy, zero_add]
  rw [e.value_torsion _ _ hxy hz, e.value_torsion _ _ hx hz, e.value_torsion _ _ hy hz]
  exact congrArg (fun a : Additive ↥(rootsOfUnity N (AlgebraicClosure k)) =>
    (Additive.toMul a).val) (map_add (e.duality ⟨z,hz⟩) ⟨x,hx⟩ ⟨y,hy⟩)

theorem value_separate (z : D.Points) (hz : N • z = 0) (hne : z ≠ 0) :
    ∃ x : Y.Points, N • x = 0 ∧ e.value x z ≠ 1 := by
  by_contra! h
  apply hne
  have eq : e.duality ⟨z,hz⟩ = 0 := by
    apply AddMonoidHom.ext
    intro x
    have hval := h x.val x.property
    rw [e.value_torsion _ _ x.property hz] at hval
    apply Additive.toMul.injective
    exact Subtype.ext hval
  have hzero : (⟨z,hz⟩ : ↥(division D.Points N)) = 0 :=
    e.duality.injective (eq.trans (map_zero _).symm)
  exact congrArg Subtype.val hzero

theorem value_natural (s : Field.absoluteGaloisGroup k)
    (x : Y.Points) (z : D.Points) (hx : N • x = 0) (hz : N • z = 0) :
    (e.value (s • x) (s • z) : AlgebraicClosure k) =
      (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from s) (e.value x z) := by
  have hsx : N • (s • x) = 0 := (weilTorsionAction Y N s ⟨x,hx⟩).property
  have hsz : N • (s • z) = 0 := (weilTorsionAction D N s ⟨z,hz⟩).property
  rw [e.value_torsion _ _ hsx hsz, e.value_torsion _ _ hx hz]
  exact e.natural s ⟨x,hx⟩ ⟨z,hz⟩

end FiniteWeilLevel
end Q473.Division

