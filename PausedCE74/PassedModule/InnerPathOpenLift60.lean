import InnerPathFibreLift60

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19
set_option backward.isDefEq.respectTransparency false

theorem innerPathOpenLift60 {K : Type} [Field K] (H G : GeometricFamily K)
    (u : G.B ⟶ H.B) (v : G.X ⟶ H.X) [IsOpenImmersion u] [IsOpenImmersion v]
    (structural : u ≫ H.t = G.t) (sq : G.π ≫ u = v ≫ H.π)
    (base : H.base ⊆ Set.range u)
    (total : ∀ x ∈ H.total, H.π x ∈ H.base → x ∈ Set.range v)
    (b : Spec (CommRingCat.of K) ⟶ H.B) (hb : H.valid b) :
    ∃ c : Spec (CommRingCat.of K) ⟶ G.B, c ≫ G.t = 𝟙 _ ∧
      ∀ x : H.points b, ∃ y : Spec (CommRingCat.of K) ⟶ G.X,
        y ≫ G.π = c ∧ y ≫ v = x.val := by
  have sub : Set.range b ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact base hb.2
  let c := IsOpenImmersion.lift u b sub
  have fac : c ≫ u = b := IsOpenImmersion.lift_fac _ _ _
  refine ⟨c,?_,?_⟩
  · rw [← structural,← Category.assoc,fac,hb.1]
  intro x
  have inside : Set.range x.val ⊆ Set.range v := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    apply total _ x.property.2
    rw [← Scheme.Hom.comp_apply,x.property.1]
    exact hb.2
  let y := IsOpenImmersion.lift v x.val inside
  have back : y ≫ v = x.val := IsOpenImmersion.lift_fac _ _ _
  refine ⟨y,?_,back⟩
  apply (cancel_mono u).mp
  rw [Category.assoc,sq,← Category.assoc,back,x.property.1,fac]

theorem innerPathTableOpen60 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (H : GeometricFamily (F a.2.1)) :
    let G := Strat23Support.tableFamily J F cs f N a
    ∀ (u : G.B ⟶ H.B) (v : G.X ⟶ H.X), IsOpenImmersion u → IsOpenImmersion v →
      u ≫ H.t = G.t → G.π ≫ u = v ≫ H.π → H.base ⊆ Set.range u →
      (∀ x ∈ H.total, H.π x ∈ H.base → x ∈ Set.range v) →
      ∀ m, 0 < m → H.occurs m → G.occurs m := by
  intro G u v hu hv structural sq base total
  letI := hu
  letI := hv
  exact innerPathTableLift60 J F cs f N a H v
    (innerPathOpenLift60 H G u v structural sq base total)

#print axioms innerPathOpenLift60
#print axioms innerPathTableOpen60
end Q473Plus.Effect.FiniteProof
