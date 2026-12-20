import AtlasSourceChartEval
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
theorem sourceChartClosed {U B V T : Scheme.{0}} [IsAffine U] [IsAffine T]
    (l : U ⟶ T) (p : T ⟶ B) (q : T ⟶ V)
    (d : U ⟶ B) (g : U ⟶ V) (e : l ≫ p = d) (eq : l ≫ q = g)
    {I : Type} (x : I → Γ(U,⊤)) (hx : ∀ i, x i ∈ Set.range g.appTop)
    (full : letI := d.appTop.hom.toAlgebra
            Algebra.adjoin Γ(B,⊤) (Set.range x) = ⊤) :
    IsClosedImmersion l := by
  letI := d.appTop.hom.toAlgebra
  apply IsClosedImmersion.of_surjective_of_isAffine
  intro r
  have hr : r ∈ Algebra.adjoin Γ(B,⊤) (Set.range x) := by rw [full]; trivial
  change r ∈ Set.range l.appTop.hom
  induction hr using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨u,hu⟩ := hx i
    refine ⟨q.appTop u,?_⟩
    rw [← eq, Scheme.Hom.comp_appTop] at hu
    exact hu
  | algebraMap b =>
    refine ⟨p.appTop b,?_⟩
    change _ = d.appTop b
    rw [← e, Scheme.Hom.comp_appTop]
    rfl
  | add a b _ _ ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u + v, map_add l.appTop.hom u v⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u * v, map_mul l.appTop.hom u v⟩

theorem sourceChartGenerated {U B V P : Scheme.{0}} [IsAffine U] [IsAffine B] [IsAffine V]
    (d : U ⟶ B) (g : U ⟶ V) (j : V ⟶ P) [IsOpenImmersion j]
    {I : Type} (x : I → Γ(U,⊤)) (hx : ∀ i, x i ∈ Set.range g.appTop)
    (full : letI := d.appTop.hom.toAlgebra
            Algebra.adjoin Γ(B,⊤) (Set.range x) = ⊤) :
    IsImmersion (prod.lift d (g ≫ j)) := by
  let l : U ⟶ pullback (prod.snd : B ⨯ P ⟶ P) j :=
    pullback.lift (prod.lift d (g ≫ j)) g (prod.lift_snd d (g ≫ j))
  have hf : IsAffineHom (prod.snd : B ⨯ P ⟶ P) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  have : IsAffine (pullback (prod.snd : B ⨯ P ⟶ P) j) :=
    isAffine_of_isAffineHom (pullback.snd _ _)
  have cl := sourceChartClosed l (pullback.fst _ _ ≫ prod.fst) (pullback.snd _ _)
    d g (by simp [l]) (by simp [l]) x hx full
  exact sourceChartImmersion d g j
#print axioms sourceChartGenerated
end Q473Plus.Effect.Payload
