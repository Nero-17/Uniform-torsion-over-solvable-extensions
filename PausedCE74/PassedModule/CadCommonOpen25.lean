import CadDenseCount25

namespace Q473Plus.Cad

theorem commonOpen25 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (s : Set G) (hs : s.Finite)
    (hd : Dense (Subgroup.closure s : Set G)) (n : ℕ) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ H : Subgroup G, IsOpen (H : Set G) → H.index ≤ n → U ≤ H := by
  classical
  let R := {H : Subgroup G | IsOpen (H : Set G) ∧ Nat.card (G ⧸ H) ≤ n}
  have fin : R.Finite := realBoundedRepresentatives25 n
    (fun m _ => denseActionsFinite25 s hs hd m)
  letI := fin.fintype
  refine ⟨⨅ H : R, H.val, ?_, ?_⟩
  · have eq : (↑(⨅ H : R, H.val) : Set G) = ⋂ H : R, (H.val : Set G) := by
      ext g
      simp only [SetLike.mem_coe, Subgroup.mem_iInf, Set.mem_iInter]
    rw [eq]
    exact isOpen_iInter_of_finite fun H : R => H.property.1
  · intro H ho hb
    exact iInf_le (fun K : R => K.val) ⟨H, ho, hb⟩

end Q473Plus.Cad
