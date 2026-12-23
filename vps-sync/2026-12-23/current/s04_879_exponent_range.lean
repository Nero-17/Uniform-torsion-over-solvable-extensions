import Mathlib

namespace Q473.ExponentRange879

theorem exponent_range {I F : Type*} [Fintype I] [CommMonoid F] (x : I → F) (b : ℕ) :
    Set.range (fun e : {e : I → ℕ // ∑ i, e i = b} => ∏ i, x i ^ e.val i) =
      Set.range (fun u : Fin b → I => ∏ j, x (u j)) := by
  classical
  ext z
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    have hc : Fintype.card (Fin b) = Fintype.card (Σ i : I, Fin (e i)) := by
      simp only [Fintype.card_sigma, Fintype.card_fin, he]
    let E := Fintype.equivOfCardEq hc
    refine ⟨fun j => (E j).1, ?_⟩
    calc
      (∏ j, x (E j).1) = ∏ p : (Σ i : I, Fin (e i)), x p.1 :=
        Fintype.prod_equiv E _ _ (fun _ => rfl)
      _ = ∏ i, x i ^ e i := by rw [Fintype.prod_sigma]; simp
  · rintro ⟨u, rfl⟩
    let e := fun i : I => Fintype.card {j : Fin b // u j = i}
    let E := Equiv.sigmaFiberEquiv u
    have hc : ∑ i, e i = b := by
      simpa only [e, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr E
    refine ⟨⟨e, hc⟩, ?_⟩
    calc
      (∏ i, x i ^ e i) = ∏ p : (Σ i : I, {j : Fin b // u j = i}), x p.1 := by
        rw [Fintype.prod_sigma]
        simp [e]
      _ = ∏ j, x (u j) := Fintype.prod_equiv E _ _ (fun p => congrArg x p.2.property.symm)

end Q473.ExponentRange879
