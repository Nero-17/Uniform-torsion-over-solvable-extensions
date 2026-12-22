import Q473Plus.Effect.StandardMarking
import Q473Plus.Effect.WeilLinear
import Q473Plus.Effect.WeilFamily
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
variable {K E : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
    {A : AbelianVariety K} (P : BinaryProduct A A)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    (F : WeilFamily P.variety identify)

set_option maxHeartbeats 1800000 in
theorem weil_marking (analytic : GeometricUniformisation) {u : ℕ} (hu : 0 < u)
    (l : F.W u ≃+ ZMod (3^u)) (alt : ∀ x, F.pairing u x x = 0) :
    let G := ↥(division A.Points (3^u))
    let H := Fin P.variety.dim → ZMod (3^u) × ZMod (3^u)
    ∃ α : H ≃+ G × G, ∀ x y, productWeil P identify F u (α x) (α y) =
      l.symm (standardPair x y) := by
  letI : NeZero u := ⟨hu.ne'⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨ι,a,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 P.variety
  let t := (P.variety.divisionEquiv ι a (3^u) (by positivity)).symm
  let M := Fin (2 * P.variety.dim) → ZMod (3^u)
  let p : M →+ M →+ F.W u :=
    { toFun := fun x => (F.pairing u (t x)).comp t.toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hp : ∀ y z, (∀ x, p x y = p x z) → y = z := by
    intro y z h
    apply t.injective
    apply F.perfect u hu
    intro x
    obtain ⟨w,rfl⟩ := t.surjective x
    exact h w
  have ha (x : M) : weilLinear p l x x = 0 := by
    change l (F.pairing u (t x) (t x)) = 0
    rw [alt,map_zero]
  obtain ⟨e,he⟩ := standard_marking P.variety.dim (weilLinear p l) ha
    (weilLinear_nd p l hp) (by simp [M])
  refine ⟨e.toAddEquiv.trans (t.trans (divisionPair P.points (3^u))),?_⟩
  intro x y
  let q := divisionPair P.points (3^u)
  change F.pairing u (q.symm (q (t (e x)))) (q.symm (q (t (e y)))) = _
  rw [q.symm_apply_apply,q.symm_apply_apply]
  apply l.injective
  rw [l.apply_symm_apply]
  exact he x y
end Q473Plus.Effect.RankTables
