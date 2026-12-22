import Q473Plus.Effect.SetCheck
import Q473Plus.Effect.FibreCheck

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.QueryFibre
open Q473Plus.Effect.Atlas
variable {R K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {P : Ranked K → Prop} {n : ℕ}
    (solve : Query R Empty → Bool) (one : R)
    (matching : Fin n → Subtype P → Bool)
    (width : ℕ → ℕ) (chart target : ∀ j, Query R (Fin (width j)))
    (base : ∀ i : Fin n, Subtype P → Query R (Fin (width i.val)))
    (total : ∀ i : Fin n, Subtype P → Query R (Fin (width (i.val+1))))

def test : Fin n → Subtype P → Bool :=
  fibreTest matching
    (fun i b => solve (Query.sameOnChart (chart i.val) (base i b) (target i.val)))
    (fun i b => solve (Query.sameOnChart (chart (i.val+1)) (total i b)
      (Query.outsideChartSet one (target (i.val+1)))))

theorem fibre_iff (a : Subtype P) (V : ∀ j, Set ↥(a.val.family.powers.W j))
    (c : R → K) (hc : c one = 1)
    (correct : ∀ s, solve s = true ↔ Query.holds c s (Empty.elim : Empty → Ω))
    (point : ∀ j, (Fin (width j) → Ω) → ↥(a.val.family.powers.W j) → Prop)
    (cover : ∀ j x, ∃ y, Query.holds c (chart j) y ∧ point j y x)
    (realize : ∀ j y, Query.holds c (chart j) y → ∃ x, point j y x)
    (target_ok : ∀ j y x, Query.holds c (chart j) y → point j y x →
      (Query.holds c (target j) y ↔ x ∈ V j))
    (U : ∀ i : Fin n, Subtype P → Set ↥(a.val.family.powers.W i.val))
    (Z : ∀ i : Fin n, Subtype P → Set ↥(a.val.family.powers.W (i.val+1)))
    (frame : ∀ i b, matching i b = true →
      b.val.family = fibreFrame a i.val (U i b) (Z i b))
    (recognize : ∀ (i : Fin n) (b : Subtype P) S T,
      b.val.family = fibreFrame a i.val S T → matching i b = true)
    (base_ok : ∀ i b, matching i b = true → ∀ y x,
      Query.holds c (chart i.val) y → point i.val y x →
      (Query.holds c (base i b) y ↔ x ∈ U i b))
    (total_ok : ∀ i b, matching i b = true → ∀ y x,
      Query.holds c (chart (i.val+1)) y → point (i.val+1) y x →
      (Query.holds c (total i b) y ↔ x ∈ Z i b)) :
    ∀ i b, test solve one matching width chart target base total i b = true ↔
      b.val.family = a.val.family.powers.fibrePart V i.val := by
  unfold test
  refine fibreTest_iff a V matching _ _ U Z frame recognize ?_ ?_
  · intro i b hm
    exact Query.chartSet_eq c solve correct (chart i.val) (point i.val)
      (cover i.val) (realize i.val) (base i b) (target i.val) (U i b) (V i.val)
      (base_ok i b hm) (target_ok i.val)
  · intro i b hm
    exact Query.chartSet_compl c solve correct (chart (i.val+1)) (point (i.val+1))
      (cover (i.val+1)) (realize (i.val+1)) one hc (total i b) (target (i.val+1))
      (Z i b) (V (i.val+1)) (total_ok i b hm) (target_ok (i.val+1))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.QueryFibre

