import FullKRF.RealRicci

/-! # Weak PIC₂ is preserved by rescaling, pullback and smooth limits -/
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
section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : V → V → V → V → ℝ}

theorem PIC2.pull (h : PIC2 T) (D : W →ₗ[ℝ] V) :
    PIC2 (fun a b d e => T (D a) (D b) (D d) (D e)) := by
  intro u v
  simpa only [extendCurvature,extendPair,starVec,map_neg] using
    h (D u.1,D u.2) (D v.1,D v.2)

omit [NormedSpace ℝ V] in
theorem PIC2.mul (h : PIC2 T) {a : ℝ} (ha : 0 ≤ a) :
    PIC2 (fun x y z w => a * T x y z w) := by
  intro u v
  obtain ⟨r,hr,he⟩ := h u v
  refine ⟨a*r,mul_nonneg ha hr,?_⟩
  rw [Complex.ofReal_mul,← he]
  simp only [extendCurvature,extendPair,Complex.ofReal_mul]
  ring

omit [NormedSpace ℝ V] in
theorem PIC2.closed {A : ℕ → V → V → V → V → ℝ}
    (hs : ∀ i, PIC2 (A i))
    (hc : ∀ v w z u, Tendsto (fun i => A i v w z u) atTop (𝓝 (T v w z u))) : PIC2 T := by
  intro u v
  have hm (a b d e : V) := (Complex.continuous_ofReal.tendsto _).comp (hc a b d e)
  have hp (z w : V) : Tendsto (fun i => extendPair (A i) u v z w) atTop
      (𝓝 (extendPair T u v z w)) :=
    ((hm _ _ _ _).sub (hm _ _ _ _)).add (((hm _ _ _ _).add (hm _ _ _ _)).const_mul _)
  have he : Tendsto (fun i => extendCurvature (A i) u v (starVec u) (starVec v)) atTop
      (𝓝 (extendCurvature T u v (starVec u) (starVec v))) :=
    ((hp _ _).sub (hp _ _)).add (((hp _ _).add (hp _ _)).const_mul _)
  choose r hpos hr using fun i => hs i u v
  have hlim : Tendsto (fun i => (r i : ℂ)) atTop
      (𝓝 (extendCurvature T u v (starVec u) (starVec v))) :=
    he.congr' (Eventually.of_forall hr)
  have hrlim : Tendsto r atTop (𝓝 (extendCurvature T u v (starVec u) (starVec v)).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hlim
  exact ⟨_,ge_of_tendsto hrlim (Eventually.of_forall hpos),
    tendsto_nhds_unique hlim ((Complex.continuous_ofReal.tendsto _).comp hrlim)⟩
end

omit [SigmaCompactSpace M] in
theorem PIC2.scale {x : M} (h : PIC2 (paperRm G x)) {q : ℝ} (hq : 0 < q) :
    PIC2 (paperRm (scaleMetric q hq G) x) := by
  have he : paperRm (scaleMetric q hq G) x = fun a b d e => q * paperRm G x a b d e := by
    funext a b d e
    unfold paperRm
    rw [eq_inner_riem,eq_inner_riem,scaleMetric_inner,← mul_neg]
    simp only [lcConn_scaleMetric]
  rw [he]
  exact h.mul hq.le

end Paper
end AncientKRF
end
