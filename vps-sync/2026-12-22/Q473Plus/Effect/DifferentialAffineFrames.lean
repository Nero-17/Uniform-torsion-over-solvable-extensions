import Q473Plus.Effect.CanonicalTransitionAtlas
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Opposite
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {K : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)
  (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
  (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val))

include hd in
theorem local_diff_ext (V : X.Opens)
    (T : ∀ W : X.Opens, W ≤ V → (Γ(M,W) →ₗ[Γ(X,W)] Γ(M,W)))
    (nat : ∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (s : Γ(M,U)),
      M.presheaf.map i.op (T U g s) = T W (i.le.trans g) (M.presheaf.map i.op s))
    (test : ∀ W (g : W ≤ V), IsAffineOpen W → Nonempty W → ∀ x : Γ(X,W),
      T W g (d.d (X := op W) x) = d.d (X := op W) x)
    (W : X.Opens) (g : W ≤ V) (s : Γ(M,W)) : T W g s = s := by
  have all (U : X.Opens) (h : U ≤ V) (x : Γ(X,U)) :
      T U h (d.d (X := op U) x) = d.d (X := op U) x := by
    choose A aff mem sub using fun p : U => exists_isAffineOpen_mem_and_subset p.property
    have cov : U ≤ ⨆ i, A i := fun p hp =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨p,hp⟩,mem ⟨p,hp⟩⟩
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,M.isSheaf⟩ A U (fun i => homOfLE (sub i)) cov
    intro i
    let j : A i ⟶ U := homOfLE (show A i ≤ U from sub i)
    change M.presheaf.map j.op (T U h _) = M.presheaf.map j.op _
    erw [nat h j,← d.d_map j.op]
    exact test _ _ (aff i) ⟨⟨i,mem i⟩⟩ _
  let a : SheafOfModules.over M V ⟶ SheafOfModules.over M V :=
    { val := PresheafOfModules.homMk {
        app := fun U => AddCommGrpCat.ofHom (T U.unop.left U.unop.hom.le).toAddMonoidHom
        naturality := by
          intro U W i
          ext s
          exact (nat U.unop.hom.le i.unop.left s).symm
      } (by intro U r s; exact (T U.unop.left U.unop.hom.le).map_smul r s) }
  let adj := SheafOfModules.overPushforwardOverAdj (R := X.ringCatSheaf) V
  have ea : a = 𝟙 _ := by
    apply (adj.homEquiv M (SheafOfModules.over M V)).injective
    apply (hd _).injective
    ext U x
    let j : V ⨯ U.unop ⟶ U.unop := Limits.prod.snd
    have E := all (V ⨯ U.unop) Limits.prod.fst.le (X.presheaf.map j.op x)
    erw [d.d_map j.op] at E
    exact E
  exact congrArg (fun r : SheafOfModules.over M V ⟶ SheafOfModules.over M V =>
    r.val.app (op (Over.mk (homOfLE g))) s) ea

include hd in
theorem diff_dual_basis [IsIntegral X] (U : X.Opens) [Nonempty U] (au : IsAffineOpen U)
    {n : ℕ} (x : Fin n → Γ(X,U))
    (bas : letI := (baseRing π U).toAlgebra
           ∃ b : Basis (Fin n) Γ(X,U) (KaehlerDifferential K Γ(X,U)),
             ∀ i, b i = D K Γ(X,U) (x i))
    (f : Fin n → ∀ W : X.Opens, W ≤ U → (Γ(M,W) →ₗ[Γ(X,W)] Γ(X,W)))
    (nat : ∀ k {V W : X.Opens} (g : V ≤ U) (i : W ⟶ V) (s : Γ(M,V)),
      X.presheaf.map i.op (f k V g s) = f k W (i.le.trans g) (M.presheaf.map i.op s))
    (dual : ∀ k j, f k U le_rfl (d.d (X := op U) (x j)) = if k = j then 1 else 0)
    (W : X.Opens) (g : W ≤ U) :
    ∃ b : Basis (Fin n) Γ(X,W) Γ(M,W), ∀ i,
      b i = M.presheaf.map (homOfLE g).op (d.d (X := op U) (x i)) := by
  let _ := (baseRing π U).toAlgebra
  obtain ⟨b,hb⟩ := bas
  let s (V : X.Opens) (h : V ≤ U) (i : Fin n) :=
    M.presheaf.map (homOfLE h).op (d.d (X := op U) (x i))
  have ds (V : X.Opens) (h : V ≤ U) (i) :
      s V h i = d.d (X := op V) (X.presheaf.map (homOfLE h).op (x i)) :=
    (d.d_map (homOfLE h).op (x i)).symm
  have hs (V : X.Opens) (h : V ≤ U) (k j) :
      f k V h (s V h j) = if k = j then 1 else 0 := by
    unfold s
    rw [← nat k le_rfl (homOfLE h),dual]
    split <;> simp
  let T (V : X.Opens) (h : V ≤ U) : Γ(M,V) →ₗ[Γ(X,V)] Γ(M,V) :=
    ∑ i, (f i V h).smulRight (s V h i)
  have act (V : X.Opens) (h : V ≤ U) (y : Γ(M,V)) :
      T V h y = ∑ i, f i V h y • s V h i := by
    simp [T,LinearMap.sum_apply]
  have fixed (V : X.Opens) (h : V ≤ U) (j) : T V h (s V h j) = s V h j := by
    rw [act]
    simp [hs,ite_smul]
  have natural {V Z : X.Opens} (h : V ≤ U) (i : Z ⟶ V) (y : Γ(M,V)) :
      M.presheaf.map i.op (T V h y) = T Z (i.le.trans h) (M.presheaf.map i.op y) := by
    rw [act,act,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← nat k h i]
    rw [show M.presheaf.map i.op (f k V h y • s V h k) =
      X.presheaf.map i.op (f k V h y) • M.presheaf.map i.op (s V h k) from
        (underlyingModule M).map_smul i.op _ _]
    unfold s
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  have test (V : X.Opens) (h : V ≤ U) (av : IsAffineOpen V) (ne : Nonempty V)
      (a : Γ(X,V)) : T V h (d.d (X := op V) a) = d.d (X := op V) a := by
    let _ := (baseRing π V).toAlgebra
    obtain ⟨c,hc⟩ := restricted_basis π au av h b x hb
    obtain ⟨l,hl⟩ := section_derivation π M d V
    have e : (T V h).comp l = l := by
      apply c.ext
      intro i
      rw [LinearMap.comp_apply,hc,hl,← ds,fixed]
    rw [← hl]
    exact LinearMap.congr_fun e _
  have all := local_diff_ext π M d hd U T natural test W g
  let equiv : Γ(M,W) ≃ₗ[Γ(X,W)] (Fin n → Γ(X,W)) :=
    { toFun := fun y i => f i W g y
      invFun := fun a => ∑ i, a i • s W g i
      map_add' := by intro a b; ext i; exact map_add _ _ _
      map_smul' := by intro r a; ext i; exact map_smul _ _ _
      left_inv := fun y => (act W g y).symm.trans (all y)
      right_inv := by
        intro a
        funext i
        simp [map_sum,map_smul,hs] }
  refine ⟨(Pi.basisFun Γ(X,W) (Fin n)).map equiv.symm,fun i => ?_⟩
  apply equiv.injective
  rw [Basis.map_apply,LinearEquiv.apply_symm_apply]
  funext j
  change Pi.basisFun Γ(X,W) (Fin n) i j = f j W g (s W g i)
  simp [hs,Pi.basisFun_apply,Pi.single_apply]

theorem differential_open_frames {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] [CharZero K]
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (n : ℕ) (dim : topologicalKrullDim X = n)
    (M : X.Modules)
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val))
    (point : X) : ∃ U : X.Opens, point ∈ U ∧ IsAffineOpen U ∧ ∃ s : Fin n → Γ(M,U),
      ∀ (V : X.Opens) (h : V ≤ U), ∃ b : Basis (Fin n) Γ(X,V) Γ(M,V),
        ∀ i, b i = M.presheaf.map (homOfLE h).op (s i) := by
  let _ := baseField π
  have eq := rank_matches π n dim
  subst n
  let n := finrank X.functionField (KaehlerDifferential K X.functionField)
  obtain ⟨A,aa,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show point ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨t,ht,std⟩ := section_refinement π aa
  rw [← ht] at hx
  obtain ⟨r,mr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let V := X.basicOpen r.val
  have ne : Nonempty V := (std r).1
  have av : IsAffineOpen V := (std r).2.1
  let _ := (baseRing π V).toAlgebra
  have st : Algebra.IsStandardSmooth K Γ(X,V) := (std r).2.2
  have := affine_base_tower π (V := V)
  have := functionField_isFractionRing_of_isAffineOpen X _ av
  obtain ⟨ι,σ,_,_,Q,e,_⟩ := standard_generic_basis (R := Γ(X,V)) (K := K) X.functionField
  let b := chartDifferentials Q e
  let x : Fin n → Γ(X,V) := fun k => Q.val (e.symm k)
  have h : ∀ k, b k = D K Γ(X,V) (x k) := chartDifferentials_apply Q e

  let B := overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) b
  let P (i : Fin n) : X.functionField →+ X.functionField :=
    AddMonoidHom.mk' (fun y => B.repr (D K X.functionField y) i)
      (fun y z => by rw [map_add,map_add,Finsupp.add_apply])
  have mul (i : Fin n) (y z : X.functionField) : P i (y*z) = y*P i z + z*P i y := by
    change B.repr (D K X.functionField (y*z)) i = _
    rw [Derivation.leibniz,map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
      Finsupp.smul_apply]
    rfl
  have zero (i : Fin n) (r : K) : P i (X.germToFunctionField ⊤ (baseRing π ⊤ r)) = 0 := by
    change B.repr (D K X.functionField (algebraMap K X.functionField r)) i = 0
    rw [Derivation.map_algebraMap,map_zero]
    rfl
  have regular (i : Fin n) (U : X.Opens) [Nonempty U] (au : IsAffineOpen U)
      (g : U ≤ V) (y : Γ(X,U)) :
      ∃ z : Γ(X,U), X.germToFunctionField U z = P i (X.germToFunctionField U y) :=
    affine_partial π av au g b x h i y
  choose E he using fun i => generic_derivation π V (P i) (mul i) (zero i) (regular i)
  choose f hf using fun i => local_derivation π d hd V (E i) (he i).1 (he i).2.1 (he i).2.2.1
  refine ⟨V,mr,av,fun i => d.d (X := op V) (x i), fun W g =>
    diff_dual_basis π M d hd V av x ⟨b,h⟩ f (fun i => (hf i).1) ?_ W g⟩
  intro i j
  rw [(hf i).2 V le_rfl]

  apply X.germToFunctionField_injective V
  rw [(he i).2.2.2 V le_rfl (x j) ne]
  change B.repr (D K X.functionField (algebraMap Γ(X,V) X.functionField (x j))) i = _
  rw [← overlapBasis_D X.functionField (nonZeroDivisors Γ(X,V)) b x h j]
  change B.repr (B j) i = _
  simp [Basis.repr_self,Finsupp.single_apply,eq_comm,apply_ite]
end
end Q473Plus.Effect.Payload
