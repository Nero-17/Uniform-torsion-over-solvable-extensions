import MetricHilbertIso
import J81
import J82

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem n05_geometric_marked_descent
    {K E Z H D : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup D]
    [AddCommGroup H] (X : AbelianVariety K)
    (identify : E ≃+* ↥(geometricEndRing X)) (p : X.Points ≃+ D)
    (dual : E → D → D) (b : Z → E) (m : Z → H → X.Points) (x y : Z)
    (iso : metricMarkedIso X identify p dual b m x y)
    (u : ℕ) (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (T U : ↥(division X.Points (3 ^ u)) ≃+ ↥(division X.Points (3 ^ u)))
    (A C : GroundMap X X) (d e : ℕ) (hd : Nat.Coprime d 3) (he : Nat.Coprime e 3)
    (ct : ∀ z, A.pts (T z).val = d • z.val)
    (cu : ∀ z, C.pts (U z).val = e • z.val)
    (mx : ∀ w, m x w = (T.symm (α w)).val)
    (my : ∀ w, m y w = (U.symm (α w)).val) :
    ∃ (φ : X.Points ≃+ X.Points) (hφ : φ.toAddMonoidHom ∈ geometricEndRing X),
      φ.symm.toAddMonoidHom ∈ geometricEndRing X ∧
      (∀ v, dual (identify.symm ⟨φ.toAddMonoidHom,hφ⟩) (p ((identify (b y)).val (φ v))) =
        p ((identify (b x)).val v)) ∧
      (∀ w, φ (m x w) = m y w) ∧
      ∀ (σ : Field.absoluteGaloisGroup K) (z : ↥(division X.Points (3 ^ u))),
        φ (σ • z.val) = σ • φ z.val := by
  obtain ⟨φ, hφ, hi, polar, marked⟩ :=
    (metric_geometric_iso_iff X identify p dual b m x y).mp iso
  obtain ⟨k, hk⟩ := Audit.G82.coprime_inverse_three_pow d u hd
  obtain ⟨l, hl⟩ := Audit.G82.coprime_inverse_three_pow e u he
  refine ⟨φ, hφ, hi, polar, marked, ?_⟩
  apply inverse_frames_82 u α T U A C d e k l hk hl ct cu φ
  intro w
  rw [← mx w, ← my w, marked w]

end Q473Plus.Effect.RankTables
