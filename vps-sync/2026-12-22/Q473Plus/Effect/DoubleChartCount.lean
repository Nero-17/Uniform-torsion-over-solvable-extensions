import Q473Plus.Effect.AffineBranchChart
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry PrimeSpectrum
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
variable {k : Type} [Field k] {P : Ranked k → Prop}
set_option maxHeartbeats 2600000
theorem double_chart_count (F : GeometricFamily k) (a : Subtype P)
    (U : F.X.Opens) (V : F.B.Opens) (le : U ≤ F.π ⁻¹ᵁ V)
    (i : R →+* S) (e : Arrow.mk (F.openImage U V le).π ≅ Arrow.mk (Spec.map (CommRingCat.ofHom i)))
    (q : Polynomial R) (m : q.Monic) (w : S) (h : q.eval₂ i w = 0)
    (v : S) (u : R) :
    let M := F.openImage U V le
    let B := M.overBranches
      (e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot q))) ≫ e.inv.right)
    let W : B.B.Opens := basicOpen (algebraMap R (AdjoinRoot q) u)
    let T : B.X.Opens := (e.hom.left ⁻¹ᵁ basicOpen v) ⊓ B.π ⁻¹ᵁ W
    ∀ (b c l r : Smaller (measure P) a),
      b.val.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ →
      c.val.val.family = F.overHitComplement U V →
      l.val.val.family = B.closedRebase ⟨(W : Set B.B)ᶜ,W.isOpen.isClosed_compl⟩ →
      r.val.val.family = B.overHitComplement T W →
      ∀ (d : Subtype P), d.val.family = B.openImage T W inf_le_right →
      ∀ (hr : d.val.r ≤ a.val.r) (hdim : d.val.r = a.val.r → d.val.d ≤ a.val.d)
        (p : Candidate (Subtype P)), realizedStep P d p →
      ∀ (drop : Candidate.decreases (measure P) d p = true),
      handles a F (.add (.recurse b) (.add (.cover q.natDegree
        (.add (.recurse l) (.add
          ((Candidate.compile (measure P) d p drop).reindex (widen hr hdim))
          (.recurse r)))) (.recurse c))) := by
  intro M B W T b c l r hb hc hl hr d same h1 h2 p step drop
  have left := handles.recur b
  have right := handles.recur c
  have left' := handles.recur l
  have right' := handles.recur r
  rw [hb] at left
  rw [hc] at right
  rw [hl] at left'
  rw [hr] at right'
  have middle := (handles.search p step drop).move h1 h2
  rw [same] at middle
  have branch := handles.openImageCount B T W inf_le_right left' middle right'
  exact handles.openImageCount F U V le left
    (handles.selector M (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
      i e.hom.w q m w h branch) right
#print axioms double_chart_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
