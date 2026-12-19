import Q473Plus.Effect.RankOneValues
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R L : Type} [Field K] [CommRing R] [Field L]
  [Algebra K R] [Algebra K L] (j : Spec (CommRingCat.of R) ⟶ X) {n : ℕ}

structure ChartSystem (z : Fin n → R) where
  M : X.Modules
  s : Fin n → Γ(M,⊤)
  frame : ChartFrame j M s z
  rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
    Module.finrank F (atPoint M x) = 1
  gen : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
    ∃ i, fibreValue M x (s i) le_rfl ≠ 0

variable {S J : Type} [Field S] [Algebra K S] [NumberField K] [Fintype J] [Encodable J]
    (A : J → Subalgebra K S) {l b c m : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (i : J) (ι : Spec (CommRingCat.of (A i)) ⟶ X)

def posCoords (b c : ℕ) (w : Fin (Fintype.card (Fin (b+c) → Fin l))) : A i :=
  ∏ k, (H (order (Fin (b+c) → Fin l) w k)).2 i

def negCoords (c : ℕ) (z : Fin (Fintype.card (J × Fin l))) : A i :=
  (T (order (J × Fin l) z).1).2 i * (H (order (J × Fin l) z).2).2 i ^ c

theorem sheaf_recipe (α : K) (x : Fin m → A i) (p : HeightCode)
    (hp : realizesPair A H T α b c i x p)
    (P : ChartSystem ι (posCoords A H i b c)) (Q : ChartSystem ι (negCoords A H T i c))
    (v : A i →ₐ[K] L) :
    let xs := List.ofFn fun k => v (x k)
    let β := algebraMap K L α
    recipeEval β xs p.1 ⊆ fibreLists (L := L) (sheafFibre P.M (chartPoint ι v) P.s).s ∧
    recipeEval β xs p.2 ⊆ fibreLists (L := L) (sheafFibre Q.M (chartPoint ι v) Q.s).s := by
  obtain ⟨a,d⟩ := hp L v
  have pos := rank_one_values ι P.M P.s _ P.frame v (P.rank L _) (P.gen L _)
  have neg := rank_one_values ι Q.M Q.s _ Q.frame v (Q.rank L _) (Q.gen L _)
  simp only [posCoords,map_prod] at pos
  simp only [negCoords,map_mul,map_pow] at neg
  exact ⟨a.subset.trans (Set.singleton_subset_iff.mpr pos),
    d.subset.trans (Set.singleton_subset_iff.mpr neg)⟩
end
end Q473Plus.Effect.Payload
