import Q473Plus.Effect.LocalAlternating
import Q473Plus.Effect.SectionDerivation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite OpenAlt
noncomputable section
theorem local_derivation {X : Scheme.{0}} {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) {M : X.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val))
    (V : X.Opens) (D : ∀ W : X.Opens, W ≤ V → (Γ(X,W) →+ Γ(X,W)))
    (mul : ∀ W g x y, D W g (x*y) = x * D W g y + y * D W g x)
    (nat : ∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (x : Γ(X,U)),
      X.presheaf.map i.op (D U g x) = D W (i.le.trans g) (X.presheaf.map i.op x))
    (zero : ∀ W g r, D W g (baseRing π W r) = 0) :
    ∃ f : ∀ W : X.Opens, W ≤ V → (Γ(M,W) →ₗ[Γ(X,W)] Γ(X,W)),
      (∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (s : Γ(M,U)),
        X.presheaf.map i.op (f U g s) = f W (i.le.trans g) (M.presheaf.map i.op s)) ∧
      ∀ W (g : W ≤ V) x, f W g (d.d (X := op W) x) = D W g x := by
  have scalar (U : (Spec (CommRingCat.of K)).Opens) (x : Γ(Spec (CommRingCat.of K),U)) :
      ∃ r : K, X.presheaf.map (homOfLE (inf_le_right : V ⊓ (π ⁻¹ᵁ U) ≤ _)).op (π.app U x) =
        baseRing π _ r := by
    by_cases h : Nonempty U
    · obtain ⟨p⟩ := h
      have e : U = ⊤ := top_unique fun y _ => by
        rw [Subsingleton.elim y p.val]
        exact p.property
      subst U
      refine ⟨(Scheme.ΓSpecIso (.of K)).hom x,?_⟩
      have eq : (Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom x) = x :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id x
      unfold baseRing
      simp only [CommRingCat.hom_comp,RingHom.comp_apply]
      erw [eq]
      rfl
    · have e : U = ⊥ := bot_unique fun y hy => (h ⟨⟨y,hy⟩⟩).elim
      subst U
      refine ⟨0,?_⟩
      rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  let T (U : X.Opens) : Γ(X,U) →+ Γ(target V,U) :=
    { toFun := fun x => send V U (D _ inf_le_left (X.presheaf.map (homOfLE inf_le_right).op x))
      map_add' := by intro x y; erw [map_add,map_add,map_add]; rfl
      map_zero' := by erw [map_zero,map_zero,map_zero]; rfl }
  have te (U : X.Opens) (x : Γ(X,U)) : T U x = send V U (D _ inf_le_left (X.presheaf.map (homOfLE inf_le_right).op x)) := rfl
  have tm (U : X.Opens) (x y : Γ(X,U)) : T U (x*y) = x • T U y + y • T U x := by
    erw [te,te,te,map_mul,mul,map_add,map_mul,map_mul,send_res,send_res]
    rfl
  have tn {U W : X.Opens} (i : W ⟶ U) (x : Γ(X,U)) :
      T W (X.presheaf.map i.op x) = (target V).presheaf.map i.op (T U x) := by
    change send V W (D _ inf_le_left (X.presheaf.map (homOfLE inf_le_right).op
      (X.presheaf.map i.op x))) = V.toScheme.presheaf.map ((TopologicalSpace.Opens.map V.ι.base).map i).op
        (send V U (D _ inf_le_left (X.presheaf.map (homOfLE inf_le_right).op x)))
    rw [send_nat,nat,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp]
    rfl
  have tz (U : (Spec (CommRingCat.of K)).Opens) (x : Γ(Spec (CommRingCat.of K),U)) :
      T _ (π.app U x) = 0 := by
    obtain ⟨r,e⟩ := scalar U x
    erw [te,e,zero,map_zero]
    rfl
  let t : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base)
      (target V).val π.c :=
    { d := fun {U} => T U.unop
      d_mul := fun {U} => tm U.unop
      d_map := fun i x => tn i.unop x
      d_app := fun {U} => tz U.unop }
  obtain ⟨h,hh⟩ := (hd (target V)).surjective t
  refine ⟨back V h,?_,?_⟩
  · intro U W g i s
    let _ := isom V (i.le.trans g)
    apply (ConcreteCategory.bijective_of_isIso (V.ι.app W)).injective
    rw [after,← ConcreteCategory.comp_apply]
    erw [Scheme.Hom.naturality,ConcreteCategory.comp_apply,after]
    exact (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op) s).symm
  · intro W g x
    let _ := isom V g
    apply (ConcreteCategory.bijective_of_isIso (V.ι.app W)).injective
    erw [after]
    have e : h.app W (d.d (X := op W) x) = T W x :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hh (X := op W) x
    erw [e,← send_res,nat]
    rfl
end
end Q473Plus.Effect.Payload

