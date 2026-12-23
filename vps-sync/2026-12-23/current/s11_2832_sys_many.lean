import Q473Plus.Effect.FixedCanonical
import Q473Plus.Effect.BigOfRatios
import Q473Plus.Effect.NormalizedFrames
import Q473Plus.Effect.GenericCancel
import Q473Plus.Effect.SectionField
-- Signed growth and generic injectivity lemmas, included for standalone verification.

namespace Q473Plus.Effect.Payload
open Filter CategoryTheory AlgebraicGeometry Opposite

theorem s11_2832_aux_growth {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules)
    (hb : bigLine π D) {d : ℕ} (dim : topologicalKrullDim X = d)
    (hd : 0 < d) (B N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧
      B * m^(d-1) < globalDimension π (linePower D m) := by
  obtain ⟨e, he, C, hg⟩ := hb
  have hed : e = d := by exact_mod_cast he.symm.trans dim
  subst e
  obtain ⟨m, hm, h⟩ := frequently_atTop.mp hg (max N (C*B+1))
  rw [← power_eq] at h
  have hbig : C * B < m := (le_max_right _ _).trans hm
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt hbig
  refine ⟨m, (le_max_left _ _).trans hm, hm0, ?_⟩
  by_contra! hsmall
  have hlt : C * (B * m^(d-1)) < m^d := by
    calc
      C * (B * m^(d-1)) = C * B * m^(d-1) := (mul_assoc _ _ _).symm
      _ < m * m^(d-1) := Nat.mul_lt_mul_of_pos_right hbig (pow_pos hm0 _)
      _ = m^d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_left C hsmall))) hlt

end Q473Plus.Effect.Payload

namespace Q473.GermMono2832
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)

private theorem coefficient (V U W : X.Opens) (i : W ≤ V) (j : W ≤ U)
    (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
    (p : genericPoint X ∈ W) (s : Γ(M,V)) (a : Γ(X,W))
    (ha : a • M.presheaf.map (homOfLE j).op (frameOfIso M U f) =
      M.presheaf.map (homOfLE i).op s) :
    (X.presheaf.germ W _ p a : X.functionField) •
      M.presheaf.germ U _ (j p) (frameOfIso M U f) =
      M.presheaf.germ V _ (i p) s := by
  have hi := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE i) _ p) s
  have hj := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE j) _ p) (frameOfIso M U f)
  rw [ConcreteCategory.comp_apply, ← ha] at hi
  rw [ConcreteCategory.comp_apply] at hj
  rw [← hj]
  exact ((underlyingModule M).germ_smul _ W p a
    (M.presheaf.map (homOfLE j).op (frameOfIso M U f))).symm.trans hi

/-- The open-set form supplies the entire hz argument of big_image_of_cover. -/
theorem germ_injective (line : isLineModule M) (V : X.Opens)
    (hv : genericPoint X ∈ V) :
    Function.Injective (M.presheaf.germ V (genericPoint X) hv) := by
  intro s t eq
  choose U hu e using line
  let W : V → X.Opens := fun x => V ⊓ U x.val
  have cov : V ≤ iSup W := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hx,hu x⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,M.isSheaf⟩ W V
    (fun _ => homOfLE inf_le_left) cov
  intro x
  let i : W x ≤ V := inf_le_left
  let j : W x ≤ U x.val := inf_le_right
  let f := (e x.val).some
  have hne : Nonempty (W x) := ⟨⟨x.val,x.property,hu x.val⟩⟩
  have p : genericPoint X ∈ W x :=
    ((genericPoint_spec X).mem_open_set_iff (W x).isOpen).mpr (by simpa using hne)
  obtain ⟨a,ha⟩ := iso_local_frame M _ f _ j (M.presheaf.map (homOfLE i).op s)
  obtain ⟨b,hb⟩ := iso_local_frame M _ f _ j (M.presheaf.map (homOfLE i).op t)
  have he : a = b := by
    apply X.germToFunctionField_injective (W x)
    apply generic_cancel M (U x.val) f (j p)
    exact (coefficient M V _ _ i j f p s a ha).trans
      (eq.trans (coefficient M V _ _ i j f p t b hb).symm)
  subst b
  exact ha.symm.trans hb

theorem genericValue_injective (line : isLineModule M) :
    Function.Injective (genericValue M) :=
  germ_injective M line ⊤ trivial

end Q473.GermMono2832

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

set_option maxHeartbeats 1500000 in
theorem s11_2832_sys_many {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules)
    (hc : fixedCanonical π D) (hb : bigLine π D) {d : ℕ}
    (dim : topologicalKrullDim X = d) (hd : 0 < d) (B N : ℕ) :
    letI := baseField π
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧
      ∃ s : Γ(linePower D m,⊤), s ≠ 0 ∧ genericValue (linePower D m) s ≠ 0 ∧
      ∃ w : Fin (B*m^(d-1)+1) → Γ(linePower D m,⊤),
      ∃ z : Fin (B*m^(d-1)+1) → X.functionField,
        w 0 = s ∧ z 0 = 1 ∧
        (∀ i, genericValue (linePower D m) (w i) =
          z i • genericValue (linePower D m) s) ∧ LinearIndependent K z := by
  classical
  letI := baseField π
  obtain ⟨m,hm,hm0,hbig⟩ := s11_2832_aux_growth π D hb dim hd B N
  let M := linePower D m
  letI := globalScalars π M
  let n := B*m^(d-1)
  have hle : n+1 ≤ Module.finrank K Γ(M,⊤) := hbig
  letI : FiniteDimensional K Γ(M,⊤) :=
    Module.finite_of_finrank_pos ((Nat.succ_pos n).trans_le hle)
  let b := Module.finBasis K Γ(M,⊤)
  let w : Fin (n+1) → Γ(M,⊤) := fun i => b (Fin.castLE hle i)
  have hw : LinearIndependent K w :=
    b.linearIndependent.comp (Fin.castLE hle) (by
      intro i j he
      have hv := congrArg Fin.val he
      exact Fin.ext hv)
  have line : isLineModule M := by
    intro x
    obtain ⟨V,hV,⟨e⟩⟩ := hc.1 x
    exact ⟨V,hV,⟨powerTriv D V e m⟩⟩
  have inj := Q473.GermMono2832.genericValue_injective M line
  have nz : genericValue M (w 0) ≠ 0 := by
    intro h
    apply hw.ne_zero 0
    apply inj
    unfold genericValue at h ⊢
    rw [map_zero]
    exact h
  obtain ⟨V,hV,⟨e⟩⟩ := line (genericPoint X)
  letI : Nonempty V := ⟨⟨_,hV⟩⟩
  choose a ha using fun i => section_multiple M V hV e (w 0) (w i) nz
  let z : Fin (n+1) → X.functionField := fun i => if i = 0 then 1 else a i
  have hz (i : Fin (n+1)) : genericValue M (w i) = z i • genericValue M (w 0) := by
    by_cases hi : i = 0
    · subst i
      simp [z]
    · simpa [z,hi] using ha i
  refine ⟨m,hm,hm0,w 0,hw.ne_zero 0,nz,w,z,rfl,by simp [z],hz,?_⟩
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  apply hw
  apply inj
  unfold genericValue at hz ⊢
  rw [map_sum,map_zero]
  calc
    _ = ∑ i, (algebraMap K X.functionField (g i) * z i) •
        M.presheaf.germ ⊤ (genericPoint X) trivial (w 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [global_germ π M, hz i, smul_smul]
    _ = 0 := by
      simp only [Algebra.smul_def] at hg
      rw [← Finset.sum_smul,hg,zero_smul]

end Q473Plus.Effect.Payload
#print axioms Q473Plus.Effect.Payload.s11_2832_sys_many
