import Q473Plus.Effect.StdGroupModel
import Q473Plus.Effect.StdGroupConnected
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)

structure ComponentData (D : ℕ) (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] where
  finite : Fintype (ConnectedComponents X)
  law : AddCommGroup (ConnectedComponents X)
  map : letI := law; A →+ ConnectedComponents X
  onto : Function.Surjective map
  degree : ConnectedComponents X → ℕ
  positive : ∀ i, 0 < degree i
  total : letI := finite; ∑ i, degree i ≤ D
  divisible : ConnectedSpace X → ∀ n : ℕ, 0 < n → Function.Surjective fun a : A => n • a

theorem ComponentData.connected {D : ℕ} {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]
    (B : ComponentData D X A) :
    (∀ i : Fin D, Function.Surjective fun a : A => (i.val+1) • a) ↔ ConnectedSpace X := by
  letI := B.finite
  letI := B.law
  haveI : Nonempty X := ConnectedComponents.nonempty_iff_nonempty.mp inferInstance
  exact std_group_connected B.map B.onto D B.degree B.positive B.total B.divisible

variable (D : ℕ) (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Type)
    [∀ P, TopologicalSpace (X P)]

def HasComponents : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
      Nonempty (ComponentData D (X P) (groupCone P))

theorem components_iff (B : S.HasComponents c D M X)
    (P : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω)) (h : M.good P Q) :
    groupData S.matrix.idx D P Q ↔ groupData S.matrix.idx 0 P Q ∧ ConnectedSpace (X P) := by
  constructor
  · rintro ⟨inside,A,graph,sur⟩
    obtain ⟨C⟩ := B P Q h inside graph
    exact ⟨⟨inside,A,graph,fun i => Fin.elim0 i⟩,C.connected.mp sur⟩
  · rintro ⟨⟨inside,A,graph,_⟩,connected⟩
    obtain ⟨C⟩ := B P Q h inside graph
    exact ⟨inside,A,graph,C.connected.mpr connected⟩

set_option maxHeartbeats 2000000 in
def connectedModel (B : S.HasComponents c D M X) : (S.withGroup D).Model (Ω := Ω) c where
  good P Q := M.good P Q ∧ groupData S.matrix.idx 0 P Q ∧ ConnectedSpace (X P)
  size := fun P Q h => M.size P Q h.1
  minors := fun P Q h => M.minors P Q h.1
  stable := by
    intro P Q h f
    have old := (S.components_iff c D M X B P Q h.1).mpr h.2
    have moved := (S.groupModel c D M).stable P Q ⟨h.1,old⟩ f
    exact ⟨moved.1,(S.components_iff c D M X B _ _ moved.1).mp moved.2⟩
  spec := by
    intro x
    exact ((S.groupModel c D M).spec x).trans
      (and_congr_right fun h => S.components_iff c D M X B _ _ h)
end Q473Plus.Effect.RankTables.StandardChart

