import CadDegreeRepresentatives
import CadFrameOpen

namespace Q473Plus.Cad

theorem represented_open_indices11 {X G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ}
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d) (L : X → Subgroup G)
    (fixed : ∀ j : Fin (d+1), Nonempty {x // deg x = j.val} →
      FiniteClasses (fun x : {x // deg x = j.val} => L x.val) Set.univ) :
    ∃ (R : Fin (d+1) → Finset X) (T : Finset X) (S : Finset (ℕ × ℕ)),
      (∀ j, ∀ y ∈ R j, deg y = j.val) ∧
      (∀ j, IsEmpty {x // deg x = j.val} → R j = ∅) ∧
      S.card ≤ T.card ∧ T.card ≤ ∑ j, (R j).card ∧
      ∀ m n, (m,n) ∈ S ↔ ∃ x, deg x = m ∧ IsOpen (L x : Set G) ∧ (L x).index = n := by
  classical
  obtain ⟨R,T,layers,empty,card,cover⟩ := degree_actual_card09 deg bound L fixed
  refine ⟨R,T,(T.filter (fun x => IsOpen (L x : Set G))).image
    (fun x => (deg x,(L x).index)),layers,empty,
    Finset.card_image_le.trans (Finset.card_filter_le _ _),card,?_⟩
  intro m n
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
    exact ⟨x,congrArg Prod.fst eq,(Finset.mem_filter.mp hx).2,congrArg Prod.snd eq⟩
  · rintro ⟨x,rfl,ho,rfl⟩
    obtain ⟨y,hy,dy,a,ha⟩ := cover x
    refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,?_⟩
    · rw [← ha]
      exact (frame_open_iff473 (L x) a).mpr ho
    · rw [dy,← ha,frame_index473]

end Q473Plus.Cad
