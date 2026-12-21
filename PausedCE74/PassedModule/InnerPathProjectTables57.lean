import InnerPathWidePoints55
import InnerPathWideReverse56

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem innerPathProjectTables57 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))
    (tables : ∀ a t b fs, proj a t = some (b,fs) →
      let H := Strat23Support.tableFamily J F cs f N a
      ∃ V : ∀ i, Set ↥(H.powers.W i),
        (∀ m, 0 < m → (H.powers.basePart V).occurs m →
          (Strat23Support.tableFamily J F cs f N b).occurs m) ∧
        (∀ i, i < fs.length → ∀ m, 0 < m → (H.powers.fibrePart V i).occurs m →
          (Strat23Support.tableFamily J F cs f N (fs[i]?.getD b)).occurs m) ∧
        (∀ z : Spec (CommRingCat.of (F a.2.1)) ⟶ H.powers.W fs.length,
          z ≫ H.powers.q fs.length ≫ H.t = 𝟙 _ →
          z (IsLocalRing.closedPoint (F a.2.1)) ∉ V fs.length)) :
    ∀ a t b fs, proj a t = some (b,fs) →
      ∃ n : ℕ, ∃ H : GeometricFamily (F n), ∃ V : ∀ i, Set ↥(H.powers.W i),
        (∀ m, 0 < m → wideOccurs J F cs f N a m → H.occurs m) ∧
        (∀ m, 0 < m → (H.powers.basePart V).occurs m → wideOccurs J F cs f N b m) ∧
        (∀ i, i < fs.length → ∀ m, 0 < m →
          (H.powers.fibrePart V i).occurs m → wideOccurs J F cs f N (fs[i]?.getD b) m) ∧
        (∀ z : Spec (CommRingCat.of (F n)) ⟶ H.powers.W fs.length,
          z ≫ H.powers.q fs.length ≫ H.t = 𝟙 _ →
          z (IsLocalRing.closedPoint (F n)) ∉ V fs.length) := by
  intro a t b fs hr
  obtain ⟨V,base,child,avoid⟩ := tables a t b fs hr
  exact ⟨a.2.1,Strat23Support.tableFamily J F cs f N a,V,
    innerPathWidePoints55 J F cs f N a,
    fun m pos hm => innerPathWideReverse56 J F cs f N b m (base m pos hm),
    fun i hi m pos hm => innerPathWideReverse56 J F cs f N (fs[i]?.getD b) m
      (child i hi m pos hm),avoid⟩

#print axioms innerPathProjectTables57
end Q473Plus.Effect.FiniteProof
