import Q473Plus.Effect.AdditionGraphGroup
import Q473Plus.Effect.SmoothGraphIso
namespace Q473Plus.Effect.Atlas.Query
variable {R K X Y : Type} [Field K] {r : ℕ}

theorem group_of_graph_image (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → K) (solver : Query R Empty → Bool)
    (correct : ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → K))
    (test : solver (bijectiveSentence one (pairTarget one P) (graphOutput one G)) = true)
    (S : Set (Fin r → K)) (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (proj : X → Y) (b : Y → Fin (r+r) → K) (a : X → Fin r → K)
    (cover : ∀ x y : S, ∃ z, b z = Fin.append x.val y.val)
    (valid : ∀ x, a x ∈ S)
    (image : ∀ y u, (normalized u ∧ holds c G (triple (b y ∘ Fin.castAdd r)
          (b y ∘ Fin.natAdd r) u)) ↔ (u,b y) ∈ Set.range (fun x => (a x,b (proj x)))) :
    solver (groupSentence one P G) = true ↔
      ∃ A : AddCommGroup S, ∀ x y d : S, holds c G (triple x.val y.val d.val) ↔ x + y = d := by
  apply addition_graph_group one P G c solver correct test S points
  intro x y u hu hg
  obtain ⟨z,hz⟩ := cover x y
  have hl : b z ∘ Fin.castAdd r = x.val := by rw [hz]; funext i; simp
  have hr : b z ∘ Fin.natAdd r = y.val := by
    rw [hz]; funext i; exact Fin.append_right x.val y.val i
  obtain ⟨w,hw⟩ := (image z u).mp ⟨hu,by rw [hl,hr]; exact hg⟩
  have he : a w = u := congrArg Prod.fst hw
  rw [← he]
  exact ((points _).mp (valid w)).2
end Q473Plus.Effect.Atlas.Query
