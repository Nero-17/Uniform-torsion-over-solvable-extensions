import Q473Plus.Effect.ChartExpEnum
namespace Q473Plus.Effect.Atlas.Query

theorem chart_count_choose (r d : ℕ) : chartCount r d = (r+d-1).choose d := by
  classical
  let e : Fin (chartCount r d) ≃ Sym (Fin 1 × Fin r) d :=
    ((chartExpEnum r d).trans (chartExpMap r d)).trans (Sym.equivNatSum _ d).symm
  simpa only [Fintype.card_fin,Sym.card_sym_eq_choose,Fintype.card_prod,one_mul] using
    Fintype.card_congr e

end Q473Plus.Effect.Atlas.Query

