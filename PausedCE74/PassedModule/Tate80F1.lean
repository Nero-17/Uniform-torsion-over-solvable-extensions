import TateGeo143
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem comparisonProjections80F1 {X Y U V : Type*}
    (δ : X ≃ U) (β : U ≃ Y) (δ' : X ≃ V) (β' : V ≃ Y) (r : U ≃ V)
    (hb : ∀ u, β' (r u) = β u) (hd : ∀ x, δ' x = r (δ x)) :
    (∀ x, β' (δ' x) = β (δ x)) ∧
    (∀ y, δ'.symm (β'.symm y) = δ.symm (β.symm y)) := by
  have eq (x : X) : β' (δ' x) = β (δ x) := by rw [hd, hb]
  refine ⟨eq, ?_⟩
  intro y
  apply δ'.injective
  apply β'.injective
  rw [δ'.apply_symm_apply, β'.apply_symm_apply, eq, δ.apply_symm_apply, β.apply_symm_apply]

theorem comparisonSections80F1 {K L : Type} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {A : AbelianVariety K} {W : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W D.variety)
    (localData : ∀ T, ∃ (U V : Type) (δ : D.variety.sections T ≃ U)
      (β : U ≃ W.sections T) (δ' : D.variety.sections T ≃ V)
      (β' : V ≃ W.sections T) (r : U ≃ V),
      (∀ u, β' (r u) = β u) ∧ (∀ x, δ' x = r (δ x)) ∧
      (∀ y, f.app T y = δ'.symm (β'.symm y))) :
    (∀ T, Function.Bijective (f.app T)) ∧
    IsIso ((overChange A (residueSpecMap K L) W.obj).symm
      (D.eval W.obj (f.app W.obj (𝟙 W.obj)))) := by
  have bij (T) : Function.Bijective (f.app T) := by
    obtain ⟨U, V, δ, β, δ', β', r, hb, hd, localEq⟩ := localData T
    have inv := (comparisonProjections80F1 δ β δ' β' r hb hd).2
    have eq : (fun y => f.app T y) = fun y => δ.symm (β.symm y) :=
      funext fun y => (localEq y).trans (inv y)
    change Function.Bijective (fun y => f.app T y)
    rw [eq]
    exact δ.symm.bijective.comp β.symm.bijective
  exact ⟨bij, section_iso143 D f bij⟩

end Q473Plus.Effect.RankTables
