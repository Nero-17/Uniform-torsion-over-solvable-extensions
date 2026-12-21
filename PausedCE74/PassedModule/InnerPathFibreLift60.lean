import AtlasStrat23Support

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem innerPathFibreLift60 {K : Type} [Field K] (H G : GeometricFamily K)
    (full : G.total = Set.univ) (image : Set.range G.π ⊆ G.base)
    (read : G.X ⟶ H.X)
    (lift : ∀ b : Spec (CommRingCat.of K) ⟶ H.B, H.valid b →
      ∃ c : Spec (CommRingCat.of K) ⟶ G.B, c ≫ G.t = 𝟙 _ ∧
        ∀ x : H.points b, ∃ y : Spec (CommRingCat.of K) ⟶ G.X,
          y ≫ G.π = c ∧ y ≫ read = x.val)
    (m : ℕ) (pos : 0 < m) (hm : H.occurs m) : G.occurs m := by
  classical
  obtain ⟨b,hb,⟨s⟩⟩ := hm
  obtain ⟨c,hc,all⟩ := lift b hb
  choose y hproj back using all
  have valid : G.valid c := by
    refine ⟨hc,image ?_⟩
    exact ⟨y (s ⟨0,pos⟩) (IsLocalRing.closedPoint K),
      congrArg (fun v : Spec (CommRingCat.of K) ⟶ G.B => v (IsLocalRing.closedPoint K))
        (hproj (s ⟨0,pos⟩))⟩
  let e : H.points b → G.points c := fun x =>
    ⟨y x,hproj x,by rw [full]; exact Set.mem_univ _⟩
  have inj : Function.Injective e := by
    intro x z eq
    have h : y x = y z := congrArg Subtype.val eq
    apply Subtype.ext
    exact (back x).symm.trans ((congrArg (fun v => v ≫ read) h).trans (back z))
  exact ⟨c,valid,⟨s.trans ⟨e,inj⟩⟩⟩

theorem innerPathTableLift60 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (H : GeometricFamily (F a.2.1)) :
    let G := Strat23Support.tableFamily J F cs f N a
    ∀ read : G.X ⟶ H.X,
      (∀ b : Spec (CommRingCat.of (F a.2.1)) ⟶ H.B, H.valid b →
        ∃ c : Spec (CommRingCat.of (F a.2.1)) ⟶ G.B, c ≫ G.t = 𝟙 _ ∧
          ∀ x : H.points b, ∃ y : Spec (CommRingCat.of (F a.2.1)) ⟶ G.X,
            y ≫ G.π = c ∧ y ≫ read = x.val) →
      ∀ m, 0 < m → H.occurs m → G.occurs m := by
  intro G read lift
  exact innerPathFibreLift60 H G rfl subset_closure read lift

#print axioms innerPathFibreLift60
#print axioms innerPathTableLift60
end Q473Plus.Effect.FiniteProof
