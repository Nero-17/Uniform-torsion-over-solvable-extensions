import Q473Plus.Effect.LabelCover
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry Module
variable {K : Type} [Field K] {T : Scheme.{0}} (F : GeometricFamily K)
  (q : F.X ⟶ T) (r : T ⟶ F.B)

noncomputable def overBranches : GeometricFamily K :=
  ⟨F.X,T,q,r ≫ F.t,Set.univ,F.total⟩

namespace Ranked
variable {P : Ranked K → Prop} {a : Subtype P}
    {p : Strata (Smaller (measure P) a)}

theorem handles.finiteBranches (factor : q ≫ r = F.π)
    (valid : handles a (F.overBranches q r) p) (d : ℕ)
    (charts : ∀ b, F.valid b → ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
      (_ : Module.Finite K R), finrank K R ≤ d ∧
      Nonempty ({t : Spec (CommRingCat.of K) ⟶ T // t ≫ r = b} ↪ (R →ₐ[K] K))) :
    handles a F (.cover d p) := by
  apply valid.labelCover
  intro b hb
  obtain ⟨R,_,_,_,bd,⟨ev⟩⟩ := charts b hb
  let ι := {t : Spec (CommRingCat.of K) ⟶ T // t ≫ r = b}
  let label : F.points b → ι := fun x =>
    ⟨x.val ≫ q,by rw [Category.assoc,factor]; exact x.property.1⟩
  refine ⟨ι,Finite.of_injective ev ev.injective,label,
    (Nat.card_le_card_of_injective ev ev.injective).trans
      ((card_algHom_le_finrank K R K).trans bd),?_⟩
  intro i _
  refine ⟨i.val,⟨?_,Set.mem_univ _⟩,⟨⟨fun x =>
    ⟨x.val.val,congrArg Subtype.val x.property,x.val.property.2⟩,?_⟩⟩⟩
  · change i.val ≫ r ≫ F.t = 𝟙 _
    rw [← Category.assoc,i.property,hb.1]
  · intro x y h
    have he := congrArg (fun z : (F.overBranches q r).points i.val => z.val) h
    exact Subtype.ext (Subtype.ext he)
#print axioms handles.finiteBranches
end Ranked
end Q473Plus.Effect.Payload.GeometricFamily
