import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CE74.Kernel1240
noncomputable section
universe v
variable {A S U : Scheme.{v}} (p : A ⟶ S) (m : A ⟶ A) (z : S ⟶ A)

def endChange (hm : m ≫ p = p) (u : U ⟶ S) : pullback p u ⟶ pullback p u :=
  pullback.lift (pullback.fst p u ≫ m) (pullback.snd p u)
    (by rw [Category.assoc, hm, pullback.condition])

def zeroChange (hz : z ≫ p = 𝟙 S) (u : U ⟶ S) : U ⟶ pullback p u :=
  pullback.lift (u ≫ z) (𝟙 U) (by rw [Category.assoc, hz, Category.comp_id, Category.id_comp])

lemma kernel_over (hm : m ≫ p = p) (hz : z ≫ p = 𝟙 S) :
    pullback.fst m z ≫ p = pullback.snd m z := by
  calc
    _ = pullback.fst m z ≫ m ≫ p := by rw [hm]
    _ = _ := by rw [pullback.condition_assoc, hz, Category.comp_id]

def projection (hm : m ≫ p = p) (hz : z ≫ p = 𝟙 S) (u : U ⟶ S) :
    pullback (pullback.snd m z) u ⟶ pullback p u :=
  pullback.lift (pullback.fst (pullback.snd m z) u ≫ pullback.fst m z)
    (pullback.snd (pullback.snd m z) u)
    (by rw [Category.assoc, kernel_over p m z hm hz, pullback.condition])

def comparison (hm : m ≫ p = p) (hz : z ≫ p = 𝟙 S) (u : U ⟶ S) :
    pullback (pullback.snd m z) u ≅
      pullback (endChange p m hm u) (zeroChange p z hz u) := by
  let a := pullback.fst (endChange p m hm u) (zeroChange p z hz u)
  let b := pullback.snd (endChange p m hm u) (zeroChange p z hz u)
  have h : a ≫ endChange p m hm u = b ≫ zeroChange p z hz u := pullback.condition
  have ha : (a ≫ pullback.fst p u) ≫ m = (b ≫ u) ≫ z := by
    have hp : (a ≫ endChange p m hm u) ≫ pullback.fst p u =
        (b ≫ zeroChange p z hz u) ≫ pullback.fst p u :=
      congrArg (fun t => t ≫ pullback.fst p u) h
    rw [Category.assoc a, Category.assoc b] at hp
    unfold endChange zeroChange at hp
    rw [pullback.lift_fst, pullback.lift_fst] at hp
    rw [Category.assoc a, Category.assoc b]
    exact hp
  have hb : a ≫ pullback.snd p u = b := by
    have hp : (a ≫ endChange p m hm u) ≫ pullback.snd p u =
        (b ≫ zeroChange p z hz u) ≫ pullback.snd p u :=
      congrArg (fun t => t ≫ pullback.snd p u) h
    rw [Category.assoc a, Category.assoc b] at hp
    unfold endChange zeroChange at hp
    rw [pullback.lift_snd, pullback.lift_snd] at hp
    calc
      a ≫ pullback.snd p u = b ≫ 𝟙 U := hp
      _ = b := Category.comp_id b
  let f : pullback (pullback.snd m z) u ⟶
      pullback (endChange p m hm u) (zeroChange p z hz u) :=
    pullback.lift (projection p m z hm hz u) (pullback.snd (pullback.snd m z) u) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, endChange, zeroChange, projection,
          pullback.lift_fst, pullback.lift_fst_assoc, pullback.condition,
          pullback.condition_assoc]
      · simp only [Category.assoc, endChange, zeroChange, projection,
          pullback.lift_snd, Category.comp_id])
  let g : pullback (endChange p m hm u) (zeroChange p z hz u) ⟶
      pullback (pullback.snd m z) u :=
    pullback.lift (pullback.lift (a ≫ pullback.fst p u) (b ≫ u) ha) b
      (by rw [pullback.lift_snd])
  refine ⟨f, g, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [f, g, a, b, projection, Category.assoc, Category.id_comp,
          pullback.lift_fst_assoc, pullback.lift_fst]
      · simp only [f, g, a, b, Category.assoc, Category.id_comp,
          pullback.lift_snd_assoc,
          pullback.condition]
    · simp only [f, g, b, Category.assoc, Category.id_comp, pullback.lift_snd]
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [f, g, a, projection, Category.assoc, Category.id_comp,
          pullback.lift_fst_assoc, pullback.lift_fst]
      · simp only [f, g, projection, Category.assoc, Category.id_comp,
          pullback.lift_fst_assoc, pullback.lift_snd]
        exact hb.symm
    · simp only [f, g, b, Category.assoc, Category.id_comp, pullback.lift_snd]

theorem comparison_fst (hm : m ≫ p = p) (hz : z ≫ p = 𝟙 S) (u : U ⟶ S) :
    (comparison p m z hm hz u).hom ≫
      pullback.fst (endChange p m hm u) (zeroChange p z hz u) =
        projection p m z hm hz u := by
  unfold comparison
  exact pullback.lift_fst _ _ _

end
end Q473.CE74.Kernel1240
