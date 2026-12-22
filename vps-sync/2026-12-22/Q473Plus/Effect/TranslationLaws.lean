import Q473Plus.Effect.MorphismGeometry
open AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.RankTables.StandardChart
variable {Ω A : Type} [Field Ω] [IsAlgClosed Ω] [AddCommGroup A] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of Ω)) [LocallyOfFiniteType f] [IsSeparated f] [IsReduced X]
    (point : A ≃ {p : Spec (CommRingCat.of Ω) ⟶ X // p ≫ f = 𝟙 _})

theorem points_ext (g h : X ⟶ X) (hg : g ≫ f = f) (hh : h ≫ f = f)
    (e : ∀ a, (point a).val ≫ g = (point a).val ≫ h) : g = h := by
  haveI : LocallyOfFiniteType (g ≫ f) := hg.symm ▸ (inferInstance : LocallyOfFiniteType f)
  apply ext_of_apply_eq f Set.univ isOpen_univ.isLocallyClosed dense_univ _ (hg.trans hh.symm)
  intro x _ hx
  obtain ⟨a,ha⟩ := point.surjective ⟨pointOfClosedPoint f x hx,pointOfClosedPoint_comp f x hx⟩
  have eq := e a
  rw [ha] at eq
  let z : ↥(Spec (CommRingCat.of Ω)) := IsLocalRing.closedPoint Ω
  have same := congrArg (fun t : Spec (CommRingCat.of Ω) ⟶ X => t z) eq
  simpa only [Scheme.Hom.comp_apply,pointOfClosedPoint_apply] using same

theorem translation_laws (t : A → (X ⟶ X)) (base : ∀ a, t a ≫ f = f)
    (act : ∀ a b, (point b).val ≫ t a = (point (a+b)).val) :
    t 0 = 𝟙 _ ∧ ∀ a b, t a ≫ t b = t (a+b) := by
  constructor
  · apply points_ext f point _ _ (base _) (Category.id_comp _)
    intro a
    rw [act,zero_add,Category.comp_id]
  · intro a b
    apply points_ext f point _ _ (by rw [Category.assoc,base,base]) (base _)
    intro x
    rw [← Category.assoc,act,act,act,← add_assoc,add_comm b a]
end Q473Plus.Effect.RankTables.StandardChart
