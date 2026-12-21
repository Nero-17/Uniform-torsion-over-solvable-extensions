import RankSand
import Q473Plus.Lie.BlockColumns

namespace Q473Plus.Lie.Nearby
open Matrix

/-- The same integral change of lattice works for the entire family of
column blocks supplied by the image sandwich. -/
theorem rank_change_actual {R V L : Type} [CommRing R] [CommRing V]
    [IsDomain V] [ValuationRing V] [Field L] [Algebra V L] [IsFractionRing V L]
    {r d : ℕ} [NeZero r]
    (total : ∀ x y : V, x ∣ y ∨ y ∣ x)
    (j : R →+* V) (β : Fin r → V) (S : Set (Matrix (Fin d) (Fin d) R))
    (p δ : V) (hp : p ≠ 0) (hnu : ¬ IsUnit p)
    (a b n : ℕ) (hn : a + b < n) (hδ : δ^2 ∣ p^a)
    (P₀ Q₀ : Matrix (Fin d) (Fin d) L)
    (hP : ∀ k l, IsLocalization.IsInteger V (P₀ k l))
    (hQ : ∀ k l, IsLocalization.IsInteger V (algebraMap V L δ * Q₀ k l))
    (inv : Q₀ * P₀ = 1)
    (rep : CommonRepeated (fun X : S =>
      P₀ * (X.val.map j).map (algebraMap V L) * Q₀))
    (w : Fin d → V) (i : Fin d) (hi : IsUnit (w i))
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (hf : ∀ k l, f k l ∈ S)
    (upper : ∀ x, along j β (p^n) w (act f x))
    (lower : ∃ x, p^n ∣ flat j β (act f x) i - p^b * w i) : False := by
  obtain ⟨P,Q,hPQ,hblocks⟩ := block_columns j β S δ P₀ Q₀ hP hQ inv rep
  exact rank_sand_actual total j β p δ hp hnu a b n hn hδ w i hi f upper lower
    P Q hPQ (hblocks f hf)

end Q473Plus.Lie.Nearby
