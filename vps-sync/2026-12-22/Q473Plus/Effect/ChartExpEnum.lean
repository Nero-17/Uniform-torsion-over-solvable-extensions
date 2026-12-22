import Q473Plus.Effect.ChartExponent
namespace Q473Plus.Effect.Atlas.Query

def chartBox (r d : ℕ) : (Fin 1 × Fin r → Fin (d+1)) ≃ Fin ((d+1)^(1*r)) :=
  (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)).trans finFunctionFinEquiv

def chartCodes (r d : ℕ) : Finset (Fin ((d+1)^(1*r))) :=
  Finset.univ.filter (fun j => ∑ i, ((chartBox r d).symm j i).val = d)

def chartCount (r d : ℕ) := (chartCodes r d).card

def chartExpEnum (r d : ℕ) : Fin (chartCount r d) ≃ chartExp r d :=
  ((chartCodes r d).orderIsoOfFin (k := chartCount r d) rfl).toEquiv.trans
    { toFun := fun j => ⟨(chartBox r d).symm j.val,(Finset.mem_filter.mp j.property).2⟩
      invFun := fun v => ⟨chartBox r d v.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simp only [Equiv.symm_apply_apply]; exact v.property⟩⟩
      left_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply _ _)
      right_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply _ _) }

end Q473Plus.Effect.Atlas.Query

