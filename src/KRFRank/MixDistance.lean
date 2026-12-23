import KRFRank.MixEnergy
import DifferentialGeometry.Geometry.Metric.Comparison.DerivativeDistance

/-! # Each partial map in the rectangle construction is locally nonexpanding -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.TwoPlanes
open AncientKRF.Symmetry
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}

  {ρ : ℝ} {p q : M} {e e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
local notation "I₁" => 𝓘(ℝ,E)

variable (D : TangentReflection g) {c : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {z : X} {f k : X → M}

namespace TangentReflection
omit [T2Space (TangentBundle 𝓘(ℝ,E) M)]

theorem mix_other_energy (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1)
    (hf : ContMDiffAt I I₁ ∞ f z) (hk : ContMDiffAt I I₁ ∞ k z)
    (hx : f z ∈ e.target) (hy : k z ∈ e.target) (v : TangentSpace I z) :
    D.energy (-c) (D.mix hn p e c (f z) (k z))
        (mfderiv I I₁ (fun x => D.mix hn p e c (f x) (k x)) z v) =
      D.energy (-c) (k z) (mfderiv I I₁ k z v) := by
  have hs : (fun x => D.mix hn p e c (f x) (k x)) =
      fun x => D.mix hn p e (-c) (k x) (f x) := funext fun x => D.mix_swap _ _ _
  rw [hs,D.mix_swap c]
  exact D.mix_energy h he (by rw [neg_mul_neg,hc]) hk hf hy hx v

theorem mix_norm (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1)
    (hf : ContMDiffAt I I₁ ∞ f z) (hk : ContMDiffAt I I₁ ∞ k z)
    (hx : f z ∈ e.target) (hy : k z ∈ e.target) (v : TangentSpace I z) :
    let m := fun x => D.mix hn p e c (f x) (k x)
    g.inner (m z) (mfderiv I I₁ m z v) (mfderiv I I₁ m z v) =
      D.energy c (f z) (mfderiv I I₁ f z v) + D.energy (-c) (k z) (mfderiv I I₁ k z v) :=
  (D.project_norm h.toOrthogonal hc _ _).symm.trans
    (congrArg₂ (· + ·) (D.mix_energy h he hc hf hk hx hy v)
      (D.mix_other_energy h he hc hf hk hx hy v))

theorem mix_first_norm (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1)
    {x y : M} (hx : x ∈ e.target) (hy : y ∈ e.target) (u : E) :
    let m := fun z => D.mix hn p e c z y
    g.inner (m x) (mfderiv I₁ I₁ m x u) (mfderiv I₁ I₁ m x u) = D.energy c x u := by
  have hh := D.mix_norm h he hc (I := I₁) (f := id) (k := fun _ => y)
    (z := x) contMDiffAt_id contMDiffAt_const hx hy u
  simpa only [id_eq,mfderiv_id,ContinuousLinearMap.id_apply,mfderiv_const,
    zero_apply,energy,map_zero,add_zero] using hh

theorem mix_dist (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1)
    {x y w : M} (hx : dist x p < ρ/4) (hy : dist y p < ρ/4) (hw : w ∈ e.target) :
    dist (D.mix hn p e c x w) (D.mix hn p e c y w) ≤ dist x y := by
  let f := fun z => D.mix hn p e c z w
  have hr : 0 < ρ/2 := by linarith [dist_nonneg (x := x) (y := p)]
  have hsub : Metric.closedEBall x (ENNReal.ofReal (ρ/2)) ⊆ e.target := by
    intro z hz
    rw [Metric.mem_closedEBall,edist_dist,ENNReal.ofReal_le_ofReal_iff hr.le] at hz
    rw [he.target,Metric.mem_ball]
    linarith only [hx,hr,hz,dist_triangle z x p]
  have hs : ContMDiffOn I₁ I₁ 1 f e.target := fun z hz =>
    ((D.mix_smooth hn c p (I := I₁) (f := id) (k := fun _ => w) (z := z)
      contMDiffAt_id contMDiffAt_const hz hw).of_le (by decide)).contMDiffWithinAt
  have hxy : edist x y < ENNReal.ofReal (ρ/2) := by
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hr]
    linarith only [hx,hy,dist_triangle_right x y p]
  have hh := edist_map_le_mul_of_enorm_mfderiv_le_on_closedEBall
    (C := 1) e.open_target hs hsub (fun z hz v => by
      rw [ENNReal.coe_one,one_mul,hn,hn]
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      exact (D.mix_first_norm h he hc (hsub hz) hw v).trans_le (D.project_bound h.toOrthogonal hc z v)) hxy
  rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hh
  exact hh

end TangentReflection
end AncientKRF.TwoPlanes
end
