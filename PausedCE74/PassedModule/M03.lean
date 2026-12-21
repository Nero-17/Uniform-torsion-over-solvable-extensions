import TateGeo134

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem quotient_on_multiplication_image (l : ℕ) (f : GroundMap X X) (a : ℤ)
    (scalar : ∀ x : division X.Points l, f.pts x.val = a • x.val) :
    ∃! h : (l • AddMonoidHom.id X.Points).range →+ X.Points,
      ∀ x : X.Points, h ((l • AddMonoidHom.id X.Points).rangeRestrict x) =
        f.pts x - a • x := by
  classical
  let m := l • AddMonoidHom.id X.Points
  let g : X.Points →+ X.Points := f.pts - a • AddMonoidHom.id X.Points
  have same (x y : X.Points) (h : m x = m y) : g x = g y := by
    have hz : l • (x - y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      simpa [m] using h
    rw [← sub_eq_zero, ← map_sub]
    have hs : f.pts (x - y) = a • (x - y) := scalar ⟨x - y, hz⟩
    simp [g, hs]
  choose pre hp using (fun z : m.range => z.property)
  let h : m.range →+ X.Points :=
    { toFun := fun z => g (pre z)
      map_zero' := (same (pre 0) 0 (by simpa using hp 0)).trans (map_zero g)
      map_add' := fun x y =>
        (same (pre (x + y)) (pre x + pre y)
          (by rw [hp, map_add, hp, hp] <;> rfl)).trans (map_add g _ _) }
  have hh (x : X.Points) : h (m.rangeRestrict x) = f.pts x - a • x := by
    have hs := same (pre (m.rangeRestrict x)) x (hp (m.rangeRestrict x))
    simpa [h, g] using hs
  refine ⟨h, hh, ?_⟩
  intro k hk
  ext z
  have he : m.rangeRestrict (pre z) = z := Subtype.ext (hp z)
  rw [← he]
  exact (hk _).trans (hh _).symm

end Q473Plus.Effect.RankTables
