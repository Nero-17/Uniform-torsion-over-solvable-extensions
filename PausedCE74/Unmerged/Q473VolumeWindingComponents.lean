import Q473VolumeOrbitSum
import Q473VolumeReturn

namespace Q473.Volume

/-- Local connected components may have different winding lattices. -/
theorem winding_component_sheets {W C : Type} [AddCommGroup W]
    (H : C → AddSubgroup W) [∀ c, Finite (W ⧸ H c)] (v : W) :
    ∃ (e deg : C → ℕ),
      (∀ c, IsLeast {n : ℕ | 0 < n ∧ n • v ∈ H c} (e c)) ∧
      (∀ c, Nat.card (W ⧸ H c) = e c * deg c) ∧
      ∃ (E : (Σ c, Fin (e c) × Fin (deg c)) ≃ (Σ c, W ⧸ H c)),
        (∀ c j k, (E ⟨c,j,k⟩).1 = c) ∧
        ∀ c (j : Fin (e c)) k (hp : 0 < e c),
          E ⟨c,⟨(j.val+1) % e c, Nat.mod_lt _ hp⟩,k⟩ =
            (fun p : Σ c, W ⧸ H c => (⟨p.1,p.2 + QuotientAddGroup.mk v⟩ : Σ c, W ⧸ H c))
              (E ⟨c,j,k⟩) := by
  classical
  choose e least per using fun c => winding_ray_firstReturn (H c) v
  choose I b step using fun c =>
    transverse_all_sheets (H c) v (least c).1.1 (per c)
  letI : ∀ c, Finite (I c) := fun c =>
    Finite.of_injective (fun i : I c => b c (i,⟨0,(least c).1.1⟩))
      (fun _ _ h => congrArg Prod.fst ((b c).injective h))
  letI : ∀ c, Fintype (I c) := fun c => Fintype.ofFinite _
  let deg := fun c => Fintype.card (I c)
  let a : ∀ c, Fin (e c) × Fin (deg c) ≃ (W ⧸ H c) := fun c =>
    (Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (Fintype.equivFin (I c)).symm (Equiv.refl _)).trans (b c))
  refine ⟨e,deg,least,?_,Equiv.sigmaCongrRight a,fun _ _ _ => rfl,?_⟩
  · intro c
    rw [← Nat.card_congr (a c), Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · intro c j k hp
    exact congrArg (fun z : W ⧸ H c => (⟨c,z⟩ : Σ c, W ⧸ H c))
      (step c ((Fintype.equivFin (I c)).symm k) j)

end Q473.Volume
