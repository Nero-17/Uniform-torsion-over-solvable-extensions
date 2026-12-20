import TowerFibreImage

open Filter
namespace Q473Plus.Cad

theorem finite_image_of_bounded_separating_layers {B : Type} (S : Set B)
    {b : ℕ} (observe : ℕ → S → Fin b)
    (sep : ∀ x y : S, x ≠ y → ∀ᶠ n in atTop, observe n x ≠ observe n y) :
    S.Finite := by
  classical
  by_contra h
  letI : Infinite S := Set.infinite_coe_iff.mpr h
  let e := Infinite.natEmbedding S
  let a : Fin (b+1) → S := fun i => e i.val
  have inj : Function.Injective a := fun _ _ he => Fin.ext (e.injective he)
  have ev : ∀ᶠ n in atTop, ∀ i j : Fin (b+1), observe n (a i) = observe n (a j) → i = j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [sep (a i) (a j) (fun h => hij (inj h))] with n hn
    exact fun eq => (hn eq).elim
  obtain ⟨n, hn⟩ := ev.exists
  have bad := Fintype.card_le_of_injective (fun i => observe n (a i))
    (show Function.Injective (fun i => observe n (a i)) from fun i j => hn i j)
  simp at bad

end Q473Plus.Cad
