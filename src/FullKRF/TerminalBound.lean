import FullKRF.NegativeTime

/-! # A bound before every negative time gives the global bound by Theorem 3.3 -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}


variable [ConnectedSpace M]

theorem KahlerData.monotone_before [NeZero n] (h : KahlerData F J κ)
    (hp : PastBounds F) (hst : s ≤ t) (ht : t < 0) (x : M) :
    F.S.scalar s x ≤ F.S.scalar t x := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  have he := h.earlier_solution hp ht
  have hh := AncientFlow.scalar_monotone_of_bounded he.kahler he.bk he.bounded x
    (show s-t ∈ Iic (0:ℝ) from sub_nonpos.mpr hst) (show (0:ℝ) ∈ Iic (0:ℝ) from mem_Iic.mpr le_rfl)
    (sub_nonpos.mpr hst)
  change F.S.scalar (t+(s-t)) x ≤ F.S.scalar (t+0) x at hh
  simpa only [add_sub_cancel,add_zero] using hh

omit [ConnectedSpace M] in
theorem scalar_left (F : AncientFlow (𝓡 n) M) (x : M) :
    Tendsto (fun t => F.S.scalar t x) (𝓝[<] 0) (𝓝 (F.S.scalar 0 x)) := by
  have hcont : ContinuousOn (fun r => F.S.scalar r x) (Iic (0:ℝ)) :=
    F.onPast.scalarCont.comp (f := fun r => (r,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,mem_univ _⟩)
  exact (hcont 0 (mem_Iic.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem KahlerData.terminal_upper [NeZero n] (h : KahlerData F J κ) (hp : PastBounds F)
    (ht : t ≤ 0) (x y : M) : F.S.scalar t x ≤ F.S.scalar 0 y := by
  rcases ht.eq_or_lt with rfl | ht
  · exact le_of_tendsto_of_tendsto (scalar_left F x) (scalar_left F y)
      (by filter_upwards [self_mem_nhdsWithin] with a ha using (h.scalar_equal_before hp ha x y).le)
  rw [h.scalar_equal_before hp ht x y]
  apply ge_of_tendsto (scalar_left F y)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with r hr htr using h.monotone_before hp (le_of_lt htr) hr y

theorem KahlerData.uniform_of_past (h : KahlerData F J κ)
    (hp : PastBounds F) : F.UniformCurvature := by
  by_cases hn : n = 0
  · refine ⟨0,le_rfl,fun t ht x => ?_⟩
    have hh := (AncientFlow.curvature h.kahler h.bk ht x).2
    simpa only [finrank_euclideanSpace_fin,hn,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,zero_mul] using hh
  let : NeZero n := ⟨hn⟩
  let y := Classical.arbitrary M
  let C := 2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)^2
  refine ⟨max 0 (C * F.S.scalar 0 y), le_max_left _ _,fun t ht x => ?_⟩
  exact (AncientFlow.curvature h.kahler h.bk ht x).2.trans
    ((mul_le_mul_of_nonneg_left (h.terminal_upper hp ht x y) (by unfold C; positivity : 0 ≤ C)).trans
      (le_max_right _ _))


end Paper
end AncientKRF
end
