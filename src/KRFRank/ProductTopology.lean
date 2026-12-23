import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarCover

/-! # Topological hypotheses for both factors of an arbitrary product chart -/
noncomputable section
open Set
open DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

namespace AncientKRF.Factor
variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  [SigmaCompactSpace M] [SimplyConnectedSpace M]

theorem retract_topology (i : C(N,M)) (r : C(M,N)) (h : ∀ p, r (i p) = p) :
    SigmaCompactSpace N ∧ SimplyConnectedSpace N := by
  have hr : Function.Surjective r := fun p => ⟨i p,h p⟩
  refine ⟨⟨?_⟩,simplyConnectedSpace_of_retract i r (ContinuousMap.ext h)⟩
  rw [← hr.range_eq]
  exact isSigmaCompact_range r.continuous

theorem product_topology (e : N × X ≃ₜ M) (p : N) (q : X) :
    (SigmaCompactSpace N ∧ SimplyConnectedSpace N) ∧
    (SigmaCompactSpace X ∧ SimplyConnectedSpace X) := by
  refine ⟨retract_topology ⟨fun a => e (a,q),e.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    ⟨fun z => (e.symm z).1,continuous_fst.comp e.symm.continuous⟩ ?_,
    retract_topology ⟨fun b => e (p,b),e.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
    ⟨fun z => (e.symm z).2,continuous_snd.comp e.symm.continuous⟩ ?_⟩
  · intro a
    exact congrArg Prod.fst (e.symm_apply_apply (a,q))
  intro b
  exact congrArg Prod.snd (e.symm_apply_apply (p,b))

end AncientKRF.Factor
end
