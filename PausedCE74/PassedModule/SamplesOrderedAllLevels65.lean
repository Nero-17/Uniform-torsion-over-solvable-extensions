import AtlasSeed24OrderedBounds
import SearchRules

namespace Q473Plus.Effect.FiniteProof.Project19
open Topology
open scoped Classical

theorem orderedAllLevels65 {m l n : ℕ} (u : Fin l → Fin m)
    (P : Fin n → Prop) (stages : ∀ j, P j) :
    ∀ t ≤ l, ∀ ht : t < n,
      ∃ j : Fin n, j.val = ((List.ofFn u).take t).length ∧
        j.val = t ∧ P j := by
  intro t le ht
  refine ⟨⟨t,ht⟩, ?_, rfl, stages _⟩
  simp [List.length_take, min_eq_left le]

theorem orderedSampleLevels65 {m l : ℕ} (u : Fin l → Fin m)
    (good : List (Fin m) → Prop) (bound : ℕ → ℕ)
    (localBound : ∀ xs : List (Fin m), xs.length ≤ l → good xs.reverse →
      ((Finset.univ : Finset (Fin m)).filter
        (fun x => ¬ good (xs ++ [x]).reverse)).card ≤ bound xs.length)
    (path : ∀ t ≤ l, good ((List.ofFn u).take t).reverse) :
    ∀ t ≤ l, ((Finset.univ : Finset (Fin m)).filter
      (fun x => ¬ good (((List.ofFn u).take t) ++ [x]).reverse)).card ≤ bound t := by
  intro t ht
  have len : ((List.ofFn u).take t).length = t := by
    simp [List.length_take, min_eq_left ht]
  simpa only [len] using localBound ((List.ofFn u).take t) (len.le.trans ht) (path t ht)

theorem orderedInducingComposite65 {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A → B} {g : B → C}
    (hf : IsInducing f) (hg : IsInducing g) : IsInducing (g ∘ f) :=
  hg.comp hf

end Q473Plus.Effect.FiniteProof.Project19
