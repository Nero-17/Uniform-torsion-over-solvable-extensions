import Q473Plus.Effect.MarkedDivision
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety
abbrev SymplecticCoordinates (n N : ℕ) := Fin n → ZMod N × ZMod N

def standardSymplectic {n N : ℕ} (x y : SymplecticCoordinates n N) : ZMod N :=
  ∑ i, ((x i).1 * (y i).2 - (x i).2 * (y i).1)

theorem standardSymplectic_onto {n N : ℕ} (hn : 0 < n) (z : ZMod N) :
    ∃ x y : SymplecticCoordinates n N, standardSymplectic x y = z := by
  let j : Fin n := ⟨0,hn⟩
  refine ⟨fun i => if i = j then (1,0) else (0,0),fun _ => (0,z),?_⟩
  unfold standardSymplectic
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

theorem symplectic_weil_onto {K : Type} [Field K] {n N : ℕ} [NeZero N] (hn : 0 < n)
    {G : Type} (e : G → G → AlgebraicClosure K)
    (α : SymplecticCoordinates n N → G)
    (χ : ZMod N ≃+ Additive (rootsOfUnity N (AlgebraicClosure K)))
    (standard : ∀ x y, e (α x) (α y) =
      (χ (standardSymplectic x y)).toMul.val.val) :
    ∀ ζ : AlgebraicClosure K, ζ^N = 1 → ∃ x y, e x y = ζ := by
  intro ζ hζ
  let w := Additive.ofMul (rootsOfUnity.mkOfPowEq ζ hζ)
  obtain ⟨x,y,hxy⟩ := standardSymplectic_onto hn (χ.symm w)
  refine ⟨α x,α y,?_⟩
  rw [standard,hxy,χ.apply_symm_apply]
  rfl
end Q473Plus.Effect.RankTables
