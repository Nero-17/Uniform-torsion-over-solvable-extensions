import TowerVol24Extension
open AlgebraicGeometry Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
open scoped Classical
set_option maxHeartbeats 2400000

theorem tower_vol24_height_one {ι J I : Type} {m : ℕ} (X : Resolution ι m)
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    (W : I → Z.Opens) [∀ i, Nonempty (W i)] [∀ i, Algebra ℂ Γ(Z, W i)]
    (hZ : ∀ i (c : ℂ), Z.germToFunctionField (W i)
      (algebraMap ℂ Γ(Z, W i) c) = algebraMap ℂ Z.functionField c)
    (w : I → Z.functionFieldˣ) (x : J → ∀ i, Γ(Z, W i))
    (pull : ↥(markedCoefficientSpace Z W hZ w m x) →ₗ[ℂ] X.M)
    (center : X.J → I) (coord : ∀ j, Γ(Z, W (center j)) →+* X.S j)
    (transition : ∀ (t : ↥(markedCoefficientSpace Z W hZ w m x)) j r, genericSection Z W w (center j) (hZ (center j)) r = t.val →
      X.logChart j (pull t) = (X.C j).multiplier * coord j r)
    (mark : ∀ j h, (X.D j).selected → ∃ i,
      Associated (coord j (x i (center j)))
        (X.pullRing j (X.x ((X.D j).label h) (X.center j)))) :
    ∀ t j (P : Ideal (X.S j)) [P.IsPrime], P.height ≤ 1 →
      algebraMap (X.S j) (Localization.AtPrime P) ((X.C j).z (X.C j).a ^ m) ∣
      algebraMap (X.S j) (Localization.AtPrime P) (X.logChart j (pull t)) := by
  intro t j P _ _
  apply map_dvd
  obtain ⟨r, hr⟩ := (iInf_le (fun i => LinearMap.range (genericSection Z W w i (hZ i)))
    (center j)) (marked_space_le Z W hZ w m x t.property)
  rw [transition t j r hr]
  let C := (X.C j).chart
  obtain ⟨k, hk, hd⟩ := fixed_part_from_coordinates (X.ray j) C.v C.e m C.n C.p X.ε
    C.hlen C.he C.hn C.hp ((X.C j).z (X.C j).a) C.y (X.C j).multiplier
    C.coord C.unit C.hc C.hy C.hb
  refine local_extension (X.ray j) X.hε m k _ _ _ hk hd ?_
  intro hm
  have H := ((X.ray j).marked_iff_sheet X.ε (X.D j).s (X.D j).L (X.D j).v 0
    (X.D j).he (X.D j).hf (X.D j).ho).mp hm
  have hs : (X.D j).selected := H.2
  obtain ⟨i, hi⟩ := mark j H.1 hs
  have he := X.eqn j H.1
  rw [if_pos hs] at he
  refine ⟨coord j (x i (center j)), (X.C j).divides_extracted.trans
    (he.symm.dvd.trans hi.symm.dvd), ?_⟩
  rw [← map_pow]
  exact map_dvd (coord j) (marked_coefficient_dvd Z W hZ w m x t (center j) r hr i)

#print axioms tower_vol24_height_one
end Q473Plus.Cad
