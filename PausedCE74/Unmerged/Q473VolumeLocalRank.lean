import Q473VolumeRestrict
import Q473Plus.Volume.Atlas
import Q473Plus.Volume.MarkedFiltration
import Q473Plus.Volume.ChartAssembly

open AlgebraicGeometry Module

namespace Q473Plus.Volume.Cartier

theorem marked_local_image_cost (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
    [Algebra ℂ Z.functionField] {J ι : Type} [Finite J] [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : J → Z.functionFieldˣ) (m : ℕ) (x : ι → ∀ j, Γ(Z, W j))
    {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (chart : ∀ j, A →ₗ[ℂ] Γ(Z, W j)) (generic : A →ₗ[ℂ] Z.functionField)
    (matching : ∀ t j, genericSection Z W w j (hZ j) (chart j t) = generic t)
    (hx : ∀ v i, x v i ≠ 0)
    [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ v, BoundaryAtlas chart (x v) m) [∀ v, FiniteDimensional ℂ (B v).sections] :
    let localMap := LinearMap.pi fun v : ι => LinearMap.pi fun j : J =>
      ((Ideal.span ({x v j ^ m} : Set Γ(Z, W j))).restrictScalars ℂ).mkQ.comp (chart j)
    finrank ℂ (LinearMap.range localMap) ≤ m * ∑ v, finrank ℂ (B v).sections := by
  classical
  let localMap := LinearMap.pi fun v : ι => LinearMap.pi fun j : J =>
      ((Ideal.span ({x v j ^ m} : Set Γ(Z, W j))).restrictScalars ℂ).mkQ.comp (chart j)
  change finrank ℂ (LinearMap.range localMap) ≤ _
  have hk : LinearMap.ker localMap = ⨅ v, globalVanishing chart (x v) m := by
    rw [← Q473Plus.Cad.volume_restriction_same_kernel Z W hZ w m x generic chart matching]
    ext t
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, marked_membership_iff Z W hZ w m x chart generic matching]
  have rank := localMap.finrank_range_add_finrank_ker
  rw [hk] at rank
  choose aux0 haux using fun v j hj => (B v).choose_section j hj
  let T := fun v => (B v).sections
  let aux := fun v j hj i => Ideal.Quotient.mk (Ideal.span ({x v i} : Set _))
    ((B v).localValue j i (aux0 v j hj))
  have matchAux : ∀ v j hj (s : globalVanishing chart (x v) j),
      restrictionTuple chart (x v) (hx v) j (aux v j hj) s ∈ T v := by
    intro v j hj s
    let L := B v
    exact restriction_matches (x v) L.left L.right L.f L.g (fun o => L.π o (L.ample o))
      chart (hx v) L.F L.G L.π L.hf L.hg L.u L.l L.ample (fun _ => rfl)
      L.hne L.heq L.hchart j (fun i => L.localValue j i (aux0 v j hj))
        (L.hb j hj (aux0 v j hj)) s
  let F := fun v => globalVanishing chart (x v)
  let f : ∀ v j, j < m → F v j →ₗ[ℂ] T v := fun v j hj =>
    (restrictionTuple chart (x v) (hx v) j (aux v j hj)).codRestrict (T v)
      (matchAux v j hj)
  have hf (v : ι) (j : ℕ) (hj : j < m) (s : F v j) (hs : f v j hj s = 0) :
      s.val ∈ F v (j+1) := by
    apply (tuple_zero_iff chart (x v) (hx v) j (aux v j hj) (haux v j hj) s).mp
    exact congrArg (fun z : T v => z.val) hs
  let U := ⨅ v, F v (min m m)
  let g := Submodule.inclusion (show U ≤ ⨅ v, F v m by simp [U])
  let D := restrictionsOfFiltrations (fun v j => F v (min j m))
    (boundedRestriction F m f) (boundedRestriction_exact F m f hf) m g
    (Submodule.inclusion_injective _)
  have h := section_cost D.V D.W m D.restrict D.advance D.advance_injective
    D.extend D.extend_injective
  change finrank ℂ ↥(⨅ v, F v (min 0 m)) ≤ finrank ℂ ↥(⨅ v, F v m) + m * ∑ v, finrank ℂ (T v) at h
  rw [min_eq_left (Nat.zero_le m)] at h
  have htop : (⨅ v, F v 0) = ⊤ := by
    apply top_unique
    apply le_iInf
    intro v t _
    apply (Submodule.mem_iInf (fun i => vanishing (chart i) (x v i) 0)).mpr
    intro i
    change x v i ^ 0 ∣ chart i t
    simp
  rw [htop] at h
  have hh : finrank ℂ A ≤ finrank ℂ ↥(⨅ v, globalVanishing chart (x v) m) +
      m * ∑ v, finrank ℂ (B v).sections := by simpa [F, T] using h
  omega

end Q473Plus.Volume.Cartier

