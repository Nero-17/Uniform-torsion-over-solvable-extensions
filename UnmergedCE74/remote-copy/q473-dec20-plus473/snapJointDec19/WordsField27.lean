import Q473Plus.PrescribedWords

namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

noncomputable def primeBlock27 (n : ℕ) (l : {i : ℕ // i.Prime}) : Type :=
  letI : Fact l.val.Prime := ⟨l.property⟩
  blockGSp ℤ_[l.val] n

noncomputable instance primeBlock27Group (n : ℕ) (l : {i : ℕ // i.Prime}) :
    Group (primeBlock27 n l) := by
  letI : Fact l.val.Prime := ⟨l.property⟩
  unfold primeBlock27
  infer_instance

noncomputable instance primeBlock27Topology (n : ℕ) (l : {i : ℕ // i.Prime}) :
    TopologicalSpace (primeBlock27 n l) := by
  letI : Fact l.val.Prime := ⟨l.property⟩
  unfold primeBlock27
  infer_instance

theorem fullSymplecticExistence_of_prime_product
    (full : ∀ n : ℕ, 3 ≤ n → ∃ A : AbelianVariety ℚ, A.dim = n ∧
      ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          ∀ l : {i : ℕ // i.Prime}, primeBlock27 n l,
        Continuous ρ ∧ Function.Surjective ρ ∧
        ∀ (l : ℕ) [h : Fact l.Prime], ∃ C : LayerCoordinates l (Fin (2*n)) A.Points,
          ∀ σ, wordEmbed ℤ_[l] n (ρ σ ⟨l,h.out⟩) =
            LayerCoordinates.representation (Gal ℚ) C σ) :
    FullSymplecticExistence := by
  intro n hn
  obtain ⟨A, dim, ρ, cont, surj, places⟩ := full n hn
  let F := fun i : ℕ => ∀ h : PLift i.Prime, primeBlock27 n ⟨i,h.down⟩
  letI : ∀ i, Group (F i) := fun i => by unfold F; infer_instance
  letI : ∀ i, TopologicalSpace (F i) := fun i => by unfold F; infer_instance
  let σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ∀ i, F i :=
    { toFun := fun g i h => ρ g ⟨i,h.down⟩
      map_one' := by funext i h; exact congrFun (map_one ρ) ⟨i,h.down⟩
      map_mul' := by intro x y; funext i h; exact congrFun (map_mul ρ x y) ⟨i,h.down⟩ }
  refine ⟨A, dim, F, inferInstance, inferInstance, σ, ?_, ?_, ?_⟩
  · exact continuous_pi fun i => continuous_pi fun h =>
      (continuous_apply (⟨i,h.down⟩ : {i : ℕ // i.Prime})).comp cont
  · intro x
    obtain ⟨g,hg⟩ := surj (fun l => x l.val ⟨l.property⟩)
    refine ⟨g, ?_⟩
    funext i h
    cases h
    exact congrFun hg ⟨i,by assumption⟩
  · intro l hl
    obtain ⟨C,hC⟩ := places l
    let b : F l →* blockGSp ℤ_[l] n :=
      { toFun := fun x => x ⟨hl.out⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨C, b, ?_, ?_, ?_⟩
    · exact fun x => ⟨fun _ => x, rfl⟩
    · exact continuous_apply (⟨hl.out⟩ : PLift l.Prime)
    · exact MonoidHom.ext hC

end Q473Plus
