import Q473Plus.Effect.NormalizedFiber
import Q473Plus.Effect.NormalChart
import Q473Plus.Effect.SmoothReduced
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query

theorem smooth_graph_iso {X Y : Scheme.{0}} {K R : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {r : ℕ} (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    [IsProper f] [Smooth (f ≫ π)] [IsIntegral Y] [Smooth π] (refs : SchemeCitations)
    (c : R → K) (one : R) (q : Query R (Fin r)) (g : Query R (Fin 3 × Fin r))
    (solver : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
      ∀ t, solver t = true ↔ Query.holds c t (Empty.elim : Empty → L))
    (test : solver (bijectiveSentence one (pairTarget one q) (graphOutput one g)) = true)
    (embedding : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      let src := {u : Spec (.of L) ⟶ X // u ≫ f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))}
      let dst := {u : Spec (.of L) ⟶ Y // u ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))}
      let proj : src → dst := fun u => ⟨u.val ≫ f, by rw [Category.assoc,u.property]⟩
      ∃ (b : dst → Fin (r+r) → L) (a : src → Fin r → L),
        Function.Injective b ∧ Function.Injective (fun x => (a x,b (proj x))) ∧
        (∀ y, (normalized (b y ∘ Fin.castAdd r) ∧ Query.holds c q (b y ∘ Fin.castAdd r)) ∧
          (normalized (b y ∘ Fin.natAdd r) ∧ Query.holds c q (b y ∘ Fin.natAdd r))) ∧
        ∀ y u, (normalized u ∧ Query.holds c g (triple (b y ∘ Fin.castAdd r)
          (b y ∘ Fin.natAdd r) u)) ↔ (u,b y) ∈ Set.range (fun x => (a x,b (proj x)))) :
    IsIso f := by
  have := Q473Plus.Effect.RankTables.smoothReduced (f ≫ π)
  refine encoded_graph_iso f π (normal_chart_of_smooth π refs) c one (pairTarget one q)
    (graphOutput one g) solver correct ((bijectiveSentence_spec c one _ _).mp ((correct K _).mp test)) ?_
  intro L _ _ _
  obtain ⟨b,a,inj,sep,valid,image⟩ := embedding L
  exact normalized_fiber c one q g _ b inj a sep valid image
end Q473Plus.Effect.Payload
