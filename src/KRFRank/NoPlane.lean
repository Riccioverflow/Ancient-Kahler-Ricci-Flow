import KRFSphere.Plane

/-! # A compact simply connected slice cannot have a parallel Ricci-null direction -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF
open Product
set_option maxHeartbeats 950000
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

omit [SigmaCompactSpace M] in
theorem IsKahler.rank_positive_iff (hk : IsKahler g J) (x : M) (hb : BKAt g J x) :
    finrank ℝ E ≤ ricciRank g x ↔
      ∀ v : TangentSpace 𝓘(ℝ,E) x, v ≠ 0 → 0 < ricciTensor g x v v := by
  have eq : ricciRank g x + finrank ℝ (ricciSharp g x).ker = finrank ℝ E :=
    (ricciSharp g x).toLinearMap.finrank_range_add_finrank_ker
  constructor
  · intro h v hv
    have hz : (ricciSharp g x).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hn := ricci_nonneg hk x hb v
    rw [metricRicciAt_apply_eq_ricciTensor] at hn
    apply lt_of_le_of_ne hn
    intro he
    have hmem := (hk.sharp_null_iff x hb v).mpr he.symm
    rw [hz] at hmem
    exact hv hmem
  · intro h
    have hz : (ricciSharp g x).ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      show v = 0
      by_contra hn
      exact (h v hn).ne' ((hk.sharp_null_iff x hb v).mp hv)
    have h0 := Submodule.finrank_eq_zero.mpr hz
    omega

theorem ParallelRicciKernel.compact_rank [SimplyConnectedSpace M] [CompactSpace M]
    (hp : ParallelRicciKernel g J) (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hc : RiemannianMetricComplete g) (x : M) :
    finrank ℝ E ≤ ricciRank g x := by
  apply (hk.rank_positive_iff x (hb x)).mpr
  intro v hv
  have hr := ricci_nonneg hk x (hb x) v
  rw [metricRicciAt_apply_eq_ricciTensor] at hr
  apply lt_of_le_of_ne hr
  intro he
  obtain ⟨d,_,⟨S⟩⟩ := Sphere.split_null hk hb hc hp hv he.symm
  let f : M → ℝ := Prod.snd ∘ S.F.symm
  have hf : Continuous f := continuous_snd.comp S.F.symm.continuous
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨z⟩ := (inferInstance : Nonempty S.N)
    exact ⟨S.F ((z,0),r),by simp [f]⟩
  have h := isCompact_range hf
  rw [hs.range_eq] at h
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp h)

end AncientKRF
end
