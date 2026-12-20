import AtlasSection23FractionQuery
import AtlasSection21Coordinates
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [NumberField K] [Algebra K ℂ]
variable {r p m c : ℕ}

theorem SectionTest21.coords25 (test : SectionTest21 K r p m c)
    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    (a : Formula K (Fin p ⊕ Fin c) → F) (x : Fin r → Fin p → F)
    (hB : ∀ j, a (B j) ≠ 0) (hA : ∀ j t, x j t * a (B j) = a (A j t)) :
    let S := fun j l => A j (test.f j l)
    let N := fun j (_ : Fin m) => B j
    (∀ j l, a (N j l) ≠ 0) ∧
    (∀ j l, x j (test.f j l) * a (N j l) = a (S j l)) ∧
    (∀ j l, x j (test.f j l) = a (S j l) / a (N j l)) :=
  ⟨fun j _ => hB j, fun j l => hA j (test.f j l),
    fun j l => (eq_div_iff (hB j)).mpr (hA j (test.f j l))⟩

theorem SectionTest21.mat25 [Algebra ℂ F] (test : SectionTest21 K r p m c)
    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    (a : Formula K (Fin p ⊕ Fin c) → F) (x : Fin r → Fin p → F)
    (hB : ∀ j, a (B j) ≠ 0) (hA : ∀ j t, x j t * a (B j) = a (A j t))
    (i : Fin r) (T : Fin r → Matrix (Fin m) (Fin m) F)
    (mat : ∀ j l, D ℂ F (x j (test.f j l)) =
      ∑ k, T j k l • D ℂ F (x i (test.f i k))) :
    ∀ j l, D ℂ F (a (A j (test.f j l)) / a (B j)) =
      ∑ k, T j k l • D ℂ F (x i (test.f i k)) := by
  intro j l
  exact (congrArg (D ℂ F) ((test.coords25 A B a x hB hA).2.2 j l).symm).trans (mat j l)

#print axioms SectionTest21.coords25
#print axioms SectionTest21.mat25
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
