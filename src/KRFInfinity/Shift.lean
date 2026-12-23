import KRFInfinity.Nearby
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}
def shift (S : SolutionFamily (I := I) (M := M)) (t : ℝ) {Q : ℝ} (hq : 0 < Q) :
    SolutionFamily (I := I) (M := M) :=
  ⟨fun s => scaleMetric Q hq (S.metric (t+s/Q))⟩

variable {Q : ℝ}
omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem shift_scalar (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (hq : 0 < Q) (s : ℝ) (x : M) :
    (shift S t hq).scalar s x = Q⁻¹ * S.scalar (t+s/Q) x := scalar_scale _ hq x

omit [I.Boundaryless] [BoundarylessManifold I M] [ConnectedSpace M] in
theorem shift_equation (h : EternalKappaSolution S J κ) (t : ℝ) (hq : 0 < Q) (s : ℝ) (x : M)
    (u v : TangentSpace I x) :
    HasDerivAt (fun a => ((shift S t hq).metric a).inner x u v)
      (-2 * metricRicciAt ((shift S t hq).metric s) x (vec2 u v)) s := by
  have hp : HasDerivAt (fun a : ℝ => t + a/Q) (1/Q) s :=
    ((hasDerivAt_id' s).div_const Q).const_add t
  have c := ((h.equation _ x u v).comp s hp).const_mul Q
  change HasDerivAt (fun a => Q * (S.metric (t + a/Q)).inner x u v)
    (-2 * metricRicciAt (scaleMetric Q hq (S.metric (t + s/Q))) x (vec2 u v)) s
  rw [ricci_scale]
  have factor (r : ℝ) : Q * (r * (1/Q)) = r := by field_simp
  rw [factor] at c
  exact c

omit [I.Boundaryless] [BoundarylessManifold I M] [ConnectedSpace M] in
theorem shift_smooth (h : EternalKappaSolution S J κ) (t : ℝ) (hq : 0 < Q) :
    JointSmooth (shift S t hq) univ := by
  let φ : ℝ × M → ℝ × M := fun p => (t + p.1/Q, p.2)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ φ := by
    have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => t + r/Q) := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.add (contDiff_id.div_const Q)
    exact (ht.comp contMDiff_fst).prodMk contMDiff_snd
  have hmap : ((univ : Set ℝ) ×ˢ (univ : Set M)) ⊆ φ ⁻¹' (univ ×ˢ univ) :=
    fun _ _ => ⟨mem_univ _,mem_univ _⟩
  have u := ContMDiffOn.comp h.smooth hφ.contMDiffOn hmap
  let _ : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ => inferInstance
  exact scale_fibers (B := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    Q (f := fun q => (S.metric (t + q.1/Q)).inner q.2) u

end Infinity
end AncientKRF
