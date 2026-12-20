import Q473Plus.FrameInduction
import Q473Plus.Cad.ResidueOrbit
namespace Q473Plus.Cad
variable {G Γ ι : Type} [Group G] [Group Γ]

theorem frame_eq_of_components {a b : Frames ι Γ}
    (perm : ∀ j : ι, a • j = b • j)
    (stalk : ∀ j, (frameStalk ι Γ).act a j = (frameStalk ι Γ).act b j) : a = b := by
  apply SemidirectProduct.ext
  · funext j
    have e := stalk (a.right.symm j)
    change a.left (a.right (a.right.symm j)) = b.left (b.right (a.right.symm j)) at e
    have h (i : ι) : a.right i = b.right i := perm i
    rw [← h,a.right.apply_symm_apply] at e
    exact e
  · ext j
    exact perm j

theorem transitive_frame_conjugate (f g : G →* Frames ι Γ) (i : ι)
    (trans : ∀ j : ι, ∃ t : G, f t • i = j) (same : ∀ t : G, f t • i = g t • i)
    (matchAt : ∀ t : G, f t • i = i →
      (frameStalk ι Γ).act (f t) i = (frameStalk ι Γ).act (g t) i) :
    ∃ a : Frames ι Γ, ∀ s : G, g s = a * f s * a⁻¹ := by
  classical
  choose t ht using trans
  let B := frameStalk ι Γ
  let d := fun j => B.act (g (t j)) i * (B.act (f (t j)) i)⁻¹
  let a : Frames ι Γ := ⟨d,1⟩
  have ha (j : ι) : a • j = j := rfl
  have hact (j : ι) : B.act a j = d j := rfl
  have perm (s : G) (j : ι) : f s • j = g s • j := by
    have e := same (s * t j)
    rw [map_mul,map_mul,mul_smul,mul_smul,← same (t j),ht] at e
    exact e
  refine ⟨a,?_⟩
  intro s
  rw [eq_mul_inv_iff_mul_eq]
  apply frame_eq_of_components
  · intro j
    rw [mul_smul,mul_smul,ha,ha,perm]
  intro j
  change B.act (g s * a) j = B.act (a * f s) j
  rw [B.mul,B.mul,ha,hact,hact]
  let u := (t (f s • j))⁻¹ * (s * t j)
  have fix : f u • i = i := by
    unfold u
    rw [map_mul,map_inv,map_mul,mul_smul,mul_smul,ht,inv_smul_eq_iff,ht]
  have eq : t (f s • j) * u = s * t j := mul_inv_cancel_left _ _
  have e₁ : B.act (f (t (f s • j))) i * B.act (f u) i =
      B.act (f s) j * B.act (f (t j)) i := by
    have e := congrArg (fun z => B.act (f z) i) eq
    simp only [map_mul,B.mul,fix,ht] at e
    exact e
  have e₂ : B.act (g (t (f s • j))) i * B.act (f u) i =
      B.act (g s) j * B.act (g (t j)) i := by
    have e := congrArg (fun z => B.act (g z) i) eq
    simp only [map_mul,B.mul,← same,fix,ht] at e
    rw [show B.act (f u) i = B.act (g u) i from matchAt _ fix]
    exact e
  unfold d
  rw [← mul_assoc,← e₂,mul_assoc,mul_assoc]
  congr 1
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,e₁,mul_inv_cancel_right]

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

theorem geometric_frame_range (E : IntermediateField F Ω) (e : (E →ₐ[F] Ω) ≃ ι)
    (τ : (Ω ≃ₐ[E] Ω) →* Γ) (f : (Ω ≃ₐ[F] Ω) →* Frames ι Γ)
    (perm : ∀ s : Ω ≃ₐ[F] Ω, e (s.toAlgHom.comp E.val) = f s • e E.val)
    (compare : ∀ s : Ω ≃ₐ[E] Ω, (frameStalk ι Γ).act (f (s.restrictScalars F)) (e E.val) = τ s) :
    ∃ a : Frames ι Γ, (configurationRep E e τ).range = f.range.map (MulAut.conj a).toMonoidHom := by
  let g := configurationRep E e τ
  obtain ⟨pg,cg⟩ := (frame_galois E e τ).choose_spec
  have trans (j : ι) : ∃ t, f t • e E.val = j := by
    obtain ⟨t,ht⟩ := residue_transitive E E.val (e.symm j)
    exact ⟨t,by rw [← perm,ht,e.apply_symm_apply]⟩
  have same (s) : f s • e E.val = g s • e E.val := (perm s).symm.trans (pg s)
  have eq (s) (h : f s • e E.val = e E.val) :
      (frameStalk ι Γ).act (f s) (e E.val) = (frameStalk ι Γ).act (g s) (e E.val) := by
    let u : Ω ≃ₐ[E] Ω := { s.toRingEquiv with
      commutes' := (residue_stabilizer E s).mp (e.injective ((perm s).trans h)) }
    exact (compare u).trans (cg u).symm
  obtain ⟨a,ha⟩ := transitive_frame_conjugate f g _ trans same eq
  refine ⟨a,?_⟩
  have hg : g = (MulAut.conj a).toMonoidHom.comp f := MonoidHom.ext ha
  change g.range = _
  rw [hg,MonoidHom.range_comp]

end Q473Plus.Cad
