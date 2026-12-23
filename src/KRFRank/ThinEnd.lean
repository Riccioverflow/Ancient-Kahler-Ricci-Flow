import KRFRank.EndDifference

/-! # A strict trace margin yields a vanishing normalized volume at an endpoint -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)



variable {σ a ε r : ℝ} {d : ℕ}



theorem EndEstimate.thin (h : EndEstimate g f σ a r d)
    (hb : ∃ C : ℝ, ∀ t : ℝ, 0 < t → endMoment g f σ a t d ≤ C)
    {D : ℝ} (hD : 0 < D) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε ∈ Ioc (0:ℝ) τ,
      (μg g).real {x | σ * (f x - a) ≤ ε} ≤ D * ε^d := by
  let F (t : ℝ) := endMoment g f σ a t d
  let S := F '' Ioi (0:ℝ)
  have hs : S.Nonempty := ⟨_,mem_image_of_mem F (mem_Ioi.mpr zero_lt_one)⟩
  obtain ⟨C,hC⟩ := hb
  have hB : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hC t ht
  have hg := endDiff_pos h.rank
  obtain ⟨_,⟨t,ht,rfl⟩,hh⟩ := exists_lt_of_lt_csSup hs (sub_lt_self (sSup S) (mul_pos hD hg))
  refine ⟨t/4,div_pos ht (by norm_num),fun ε hε => ?_⟩
  have he := le_csSup hB (show F ε ∈ S from mem_image_of_mem F hε.1)
  have hl : F ε - F t ≤ D * endDiff d := by linarith only [hh,he]
  apply le_of_mul_le_mul_right _ hg
  refine (h.difference hε.1 hε.2).trans ?_
  rw [show D * ε^d * endDiff d = ε^d * (D * endDiff d) by ring]
  exact mul_le_mul_of_nonneg_left hl (pow_nonneg hε.1.le _)

end AncientKRF.Soliton
end
