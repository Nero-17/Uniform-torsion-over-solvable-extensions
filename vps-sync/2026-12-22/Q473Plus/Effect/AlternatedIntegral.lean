import Q473Plus.Effect.TensorLattice

namespace Q473Plus.Effect.Degree

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem alternated_integral (A : Subring K)
    (d : Fin n → Module.Dual K (KaehlerDifferential k K)) (x : Fin n → K)
    (h : ∀ i j, d j (KaehlerDifferential.D k K (x i)) ∈ A) :
    TensorPower.multilinearMapToDual K _ n d (alternated k x) ∈ A := by
  change exteriorPower.alternatingMapToDual K (KaehlerDifferential k K) n d
    (exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (x i))) ∈ A
  rw [exteriorPower.alternatingMapToDual_apply_ιMulti]
  let M : Matrix (Fin n) (Fin n) A :=
    Matrix.of fun i j => ⟨d j (KaehlerDifferential.D k K (x i)), h i j⟩
  have hm : A.subtype M.det ∈ A := M.det.property
  rw [RingHom.map_det] at hm
  exact hm

end Q473Plus.Effect.Degree

