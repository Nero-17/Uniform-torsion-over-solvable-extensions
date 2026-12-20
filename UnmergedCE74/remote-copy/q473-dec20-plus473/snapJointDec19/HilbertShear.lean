import HilbertGraphIso
import HilbertGroupLaws

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {A S : Scheme.{0}} (h : A ⟶ S) (a : pullback h h ⟶ A)
    (ha : a ≫ h = pullback.fst h h ≫ h)

def hilbertShear : pullback h h ⟶ pullback h h :=
  pullback.lift (pullback.fst h h) a ha.symm

@[reassoc (attr := simp)]
theorem hilbertShear_fst : hilbertShear h a ha ≫ pullback.fst h h = pullback.fst h h :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hilbertShear_snd : hilbertShear h a ha ≫ pullback.snd h h = a :=
  pullback.lift_snd _ _ _

variable [IsIso (hilbertShear h a ha)] (e : S ⟶ A) (he : e ≫ h = 𝟙 S)

def hilbertNegPair : A ⟶ pullback h h :=
  pullback.lift (𝟙 A) (h ≫ e) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id]) ≫
    inv (hilbertShear h a ha)

theorem hilbertNegPair_fst :
    hilbertNegPair h a ha e he ≫ pullback.fst h h = 𝟙 A := by
  calc
    _ = hilbertNegPair h a ha e he ≫ hilbertShear h a ha ≫ pullback.fst h h := by
      rw [hilbertShear_fst]
    _ = _ := by
      simp only [hilbertNegPair, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

def hilbertNeg : A ⟶ A := hilbertNegPair h a ha e he ≫ pullback.snd h h

theorem hilbertNeg_over : hilbertNeg h a ha e he ≫ h = h := by
  rw [hilbertNeg, Category.assoc, ← pullback.condition, ← Category.assoc,
    hilbertNegPair_fst, Category.id_comp]

theorem hilbert_add_neg :
    pullback.lift (𝟙 A) (hilbertNeg h a ha e he)
      ((Category.id_comp h).trans (hilbertNeg_over h a ha e he).symm) ≫ a = h ≫ e := by
  have eq : pullback.lift (𝟙 A) (hilbertNeg h a ha e he)
      ((Category.id_comp h).trans (hilbertNeg_over h a ha e he).symm) =
        hilbertNegPair h a ha e he := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hilbertNegPair_fst]
    · rw [pullback.lift_snd, hilbertNeg]
  rw [eq]
  calc
    _ = hilbertNegPair h a ha e he ≫ hilbertShear h a ha ≫ pullback.snd h h := by
      rw [hilbertShear_snd]
    _ = _ := by
      simp only [hilbertNegPair, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]

end
end Q473Plus.Effect.Payload
