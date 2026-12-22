import Q473Plus.Effect.SectionField

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry

theorem image_stalk_mono {X : Scheme.{0}} [IsIntegral X] {N M : X.Modules}
    (j : N ⟶ M) [Mono j] :
    Function.Injective ((TopCat.Presheaf.stalkFunctor Ab (genericPoint X)).map
      ((Scheme.Modules.toPresheaf X).map j)) := by
  apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
  intro U
  apply (AddCommGrpCat.mono_iff_injective _).mp
  exact (NatTrans.mono_iff_mono_app _).mp (Functor.map_mono (Scheme.Modules.toPresheaf X) j) _

end Q473Plus.Effect.Degree
