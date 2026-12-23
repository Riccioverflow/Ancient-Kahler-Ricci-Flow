import KRFExperiment.Flow

/-! # Parabolic changes of scale on the original differentiable manifold -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {Q : ℝ}

omit [CompleteSpace E] in
theorem IsKahler.scale (h : IsKahler g J) (hq : 0 < Q) :
    IsKahler (scaleMetric Q hq g) J := by
  refine ⟨h.square, ?_, h.smooth, ?_⟩
  · intro x u v
    rw [scaleMetric_inner, scaleMetric_inner, h.orthogonal]
  · intro Y hy x u
    rw [lcConn_scaleMetric]
    exact h.parallel Y hy x u

theorem ricci_scale (g : SmoothRiemannianMetric I M) (hq : 0 < Q) (x : M) :
    metricRicciAt (scaleMetric Q hq g) x = metricRicciAt g x := by
  ext v
  simp [metricRicciAt, metricCov, lcConn_scaleMetric]

variable [T2Space M] [SigmaCompactSpace M]

namespace AncientFlow

def zoom (F : AncientFlow I M) (t : ℝ) (hq : 0 < Q) : SolutionFamily (I := I) (M := M) :=
  ⟨fun s => scaleMetric Q hq (F.S.metric (t + s/Q))⟩

variable (F : AncientFlow I M) (t : ℝ) (hq : 0 < Q)

theorem zoom_scalar (s : ℝ) (x : M) :
    (F.zoom t hq).scalar s x = Q⁻¹ * F.S.scalar (t + s/Q) x :=
  scalar_scale _ hq x

theorem zoom_equation {s : ℝ} (hs : t + s/Q < 0) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun a => ((F.zoom t hq).metric a).inner x u v)
      (-2 * metricRicciAt ((F.zoom t hq).metric s) x (vec2 u v)) s := by
  have hp : HasDerivAt (fun a : ℝ => t + a/Q) (1/Q) s :=
    ((hasDerivAt_id' s).div_const Q).const_add t
  have hd := (F.equation _ hs.le x u v).hasDerivAt (Iic_mem_nhds hs)
  have c := (hd.comp s hp).const_mul Q
  change HasDerivAt (fun a => Q * (F.S.metric (t + a/Q)).inner x u v)
    (-2 * metricRicciAt (scaleMetric Q hq (F.S.metric (t + s/Q))) x (vec2 u v)) s
  rw [ricci_scale]
  have factor (r : ℝ) : Q * (r * (1/Q)) = r := by field_simp
  rw [factor] at c
  exact c


end AncientFlow

variable [I.Boundaryless] [BoundarylessManifold I M]

omit [SigmaCompactSpace M] in
theorem BKAt.scale {x : M} (hk : IsKahler g J) (hb : BKAt g J x) (hq : 0 < Q) :
    BKAt (scaleMetric Q hq g) J x := by
  apply (complexBK_iff ((hk.scale hq).identities x)).mpr
  intro u v
  have hv := (complexBK_iff (hk.identities x)).mp hb u v
  unfold bisec paperRm at hv ⊢
  rw [eq_inner_riem] at hv
  rw [eq_inner_riem, scaleMetric_inner, ← mul_neg]
  simp only [lcConn_scaleMetric]
  exact mul_nonneg hq.le hv

end AncientKRF
end
