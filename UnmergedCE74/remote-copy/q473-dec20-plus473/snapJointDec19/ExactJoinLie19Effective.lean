import ExactJoinLie19Prime
import ExactJoinLie19Rep

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas

def greenbergPrecision {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) : ℕ := treePrecision (generic_minors σ) F

theorem greenbergPrecision_spec {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) :
    0 < greenbergPrecision F ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n → ∀ x : σ → ℤ_[p],
      (∀ f ∈ F, (p : ℤ_[p])^(greenbergPrecision F*n) ∣ valueAt x f) →
      ∃ y, (∀ i, (p : ℤ_[p])^n ∣ y i - x i) ∧ ∀ f ∈ F, valueAt y f = 0 :=
  treePrecision_spec (generic_minors σ) F

namespace Model
open Matrix
variable {r d p : ℕ} [Fact p.Prime]

def greenbergRepBound (d : ℕ) : ℕ :=
  treeRepBound d (fun k => generic_minors (RepVar k d))

theorem greenberg_rep_lift (rank : r ≤ d^2) (x : RepVar r d → ℤ_[p])
    (rep : ∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
        repLin (matrices x) u * repLin (matrices x) v -
        repLin (matrices x) v * repLin (matrices x) u)
    {n : ℕ} (hn : 0 < n)
    (deep : ∀ j, ∀ y ∈ layer (op (evRep x) repB) ⊤ (d^2),
        (p : ℤ_[p])^(greenbergRepBound d * n) ∣ (repLin (matrices x) y *ᵥ vectorAt x) j) :
    ∃ z : RepVar r d → ℤ_[p],
      (∀ i, ∃ Z : Mat d p, matrices z i - matrices x i = (p : ℤ_[p])^n • Z) ∧
      (∀ i, (p : ℤ_[p])^n ∣ vectorAt x i - vectorAt z i) ∧
      (∀ u v, repLin (matrices z) (op (evRep z) repB u v) =
        repLin (matrices z) u * repLin (matrices z) v -
        repLin (matrices z) v * repLin (matrices z) u) ∧
      ∀ y ∈ layer (op (evRep z) repB) ⊤ (d^2), repLin (matrices z) y *ᵥ vectorAt z = 0 :=
  tree_rep_lift (fun k => generic_minors (RepVar k d)) rank x rep hn deep

end Model
end Q473Plus.Lie.Grid
