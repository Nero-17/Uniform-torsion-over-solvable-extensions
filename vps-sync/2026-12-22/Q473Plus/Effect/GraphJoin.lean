import Q473Plus.Effect.GraphReady
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query

theorem closed_smooth_graph_iso {X Y : Scheme.{0}} {K R : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {r : ℕ} (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K)) [IsProper p] (i : X ⟶ pullback π p) [IsClosedImmersion i] (e : i ≫ pullback.fst π p = f) [Smooth (f ≫ π)] [IsIntegral Y] [Smooth π] (refs : SchemeCitations)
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
  letI := closed_graph_projection_proper f π p i e
  exact smooth_graph_iso f π refs c one q g solver correct test embedding
end Q473Plus.Effect.Payload
