import Q473Plus.Effect.FixedCanonical
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
namespace OpenAlt
variable {X : Scheme.{0}} {M L : X.Modules} {n : ℕ} (V : X.Opens)
def target : X.Modules := (Scheme.Modules.pushforward V.ι).obj (SheafOfModules.unit _)
def send (U : X.Opens) : Γ(X,V ⊓ U) ⟶ Γ(V.toScheme,V.ι ⁻¹ᵁ U) :=
  V.ι.appLE _ _ (fun x hx => ⟨x.property,hx⟩)
theorem send_res (U : X.Opens) (r : Γ(X,U)) :
    send V U (X.presheaf.map (homOfLE inf_le_right).op r) = V.ι.app U r := by
  unfold send
  erw [← ConcreteCategory.comp_apply,Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]
theorem send_nat {U W : X.Opens} (i : W ⟶ U) (r : Γ(X,V ⊓ U)) :
    V.toScheme.presheaf.map ((TopologicalSpace.Opens.map V.ι.base).map i).op (send V U r) =
    send V W (X.presheaf.map (homOfLE (inf_le_inf le_rfl i.le)).op r) := by
  unfold send
  erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,Scheme.Hom.appLE_map,Scheme.Hom.map_appLE]
theorem upd [DecidableEq (Fin n)] {A B : Type} (f : A → B) (v : Fin n → A) (i : Fin n) (x : A) :
    (fun j => f (Function.update v i x j)) = Function.update (fun j => f (v j)) i (f x) := by
  funext j
  by_cases h : j = i <;> simp [h]
variable (b : ∀ W : X.Opens, W ≤ V → AlternatingMap Γ(X,W) Γ(M,W) Γ(X,W) (Fin n))
def lift (U : X.Opens) : AlternatingMap Γ(X,U) Γ(M,U) Γ(target V,U) (Fin n) where
  toFun v := send V U (b _ inf_le_left (fun j => M.presheaf.map (homOfLE inf_le_right).op (v j)))
  map_update_add' := by
    intro _ v i x y
    erw [upd,upd,upd,map_add,AlternatingMap.map_update_add,map_add]
    rfl
  map_update_smul' := by
    intro _ v i r x
    have e : M.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (r • x) =
        X.presheaf.map (homOfLE inf_le_right).op r • M.presheaf.map (homOfLE inf_le_right).op x :=
      (underlyingModule M).map_smul _ r x
    erw [upd,upd,e,AlternatingMap.map_update_smul,smul_eq_mul,map_mul,send_res]
    rfl
  map_eq_zero_of_eq' := by
    intro v i j e ne
    erw [AlternatingMap.map_eq_zero_of_eq (b _ inf_le_left) (fun k => M.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op (v k)) (i := i) (j := j) (congrArg (M.presheaf.map
      (homOfLE (inf_le_right : V ⊓ U ≤ U)).op) e) ne,map_zero]
    rfl
variable (hb : ∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (v : Fin n → Γ(M,U)),
  X.presheaf.map i.op (b U g v) = b W (i.le.trans g) (fun a => M.presheaf.map i.op (v a)))
include hb in
theorem lift_nat {U W : X.Opens} (i : W ⟶ U) (v : Fin n → Γ(M,U)) :
    (target V).presheaf.map i.op (lift V b U v) =
      lift V b W (fun j => M.presheaf.map i.op (v j)) := by
  change V.toScheme.presheaf.map ((TopologicalSpace.Opens.map V.ι.base).map i).op
    (send V U (b _ inf_le_left (fun j => M.presheaf.map (homOfLE inf_le_right).op (v j)))) =
    send V W (b _ inf_le_left (fun j => M.presheaf.map (homOfLE inf_le_right).op
      (M.presheaf.map i.op (v j))))
  rw [send_nat,hb]
  congr 2
  funext j
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← Functor.map_comp]
  rfl
include hb in
theorem lift_eq (U : X.Opens) (g : U ≤ V) (v : Fin n → Γ(M,U)) :
    lift V b U v = V.ι.app U (b U g v) := by
  rw [← send_res,hb]
  rfl
theorem isom {U : X.Opens} (g : U ≤ V) : IsIso (V.ι.app U) :=
  V.ι.isIso_app U (by simpa using g)
def back (h : L ⟶ target V) (U : X.Opens) (g : U ≤ V) :
    Γ(L,U) →ₗ[Γ(X,U)] Γ(X,U) :=
  letI := isom V g
  { toFun := fun s => inv (V.ι.app U) (h.app U s)
    map_add' := by intro s t; erw [map_add,map_add]
    map_smul' := by
      intro r s
      rw [Scheme.Modules.Hom.app_smul]
      change inv (V.ι.app U) (V.ι.app U r * (show Γ(V.toScheme,V.ι ⁻¹ᵁ U) from h.app U s)) =
        r * inv (V.ι.app U) (h.app U s)
      rw [map_mul,← ConcreteCategory.comp_apply,IsIso.hom_inv_id]
      rfl }
theorem after (h : L ⟶ target V) (U : X.Opens) (g : U ≤ V) (s : Γ(L,U)) :
    V.ι.app U (back V h U g s) = h.app U s := by
  letI := isom V g
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (V.ι.app U)) (h.app U s)
end OpenAlt
open OpenAlt
theorem local_alternating {X : Scheme.{0}} {M L : X.Modules} {n : ℕ} (w : AlternatingSections M L n)
    (hw : ∀ (N : X.Modules) (b : AlternatingSections M N n), ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v)
    (V : X.Opens)
    (b : ∀ W : X.Opens, W ≤ V → AlternatingMap Γ(X,W) Γ(M,W) Γ(X,W) (Fin n))
    (hb : ∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (v : Fin n → Γ(M,U)),
      X.presheaf.map i.op (b U g v) = b W (i.le.trans g) (fun a => M.presheaf.map i.op (v a))) :
    ∃ f : ∀ W : X.Opens, W ≤ V → (Γ(L,W) →ₗ[Γ(X,W)] Γ(X,W)),
      (∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (s : Γ(L,U)),
        X.presheaf.map i.op (f U g s) = f W (i.le.trans g) (L.presheaf.map i.op s)) ∧
      ∀ W (g : W ≤ V) v, f W g (w.value W v) = b W g v := by
  obtain ⟨h,hh,_⟩ := hw (target V) ⟨OpenAlt.lift V b,fun i v => lift_nat V b hb i v⟩
  refine ⟨back V h,?_,?_⟩
  · intro U W g i s
    letI := isom V (i.le.trans g)
    apply (ConcreteCategory.bijective_of_isIso (V.ι.app W)).injective
    rw [after,← ConcreteCategory.comp_apply]
    erw [Scheme.Hom.naturality,ConcreteCategory.comp_apply,after]
    exact (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op) s).symm
  · intro W g v
    letI := isom V g
    apply (ConcreteCategory.bijective_of_isIso (V.ι.app W)).injective
    rw [after]
    exact (hh W v).trans (lift_eq V b hb W g v)
end
end Q473Plus.Effect.Payload

