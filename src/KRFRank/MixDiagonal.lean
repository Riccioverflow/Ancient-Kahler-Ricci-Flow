import KRFRank.MixDistance

/-! # On the diagonal the differential is intrinsic -/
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

theorem projected_inverse (h : D.Parallel) (he : Normal hn ρ p e)
    (c : ℝ) {x : M} (hx : x ∈ e.target) (u : E) :
    let F := fun a : E => expMapIntrinsic g hn p a
    (mfderiv I₁ I₁ F (e.symm x) (D.project c p (mfderiv I₁ I₁ e.symm x u)) : E) =
      D.project c x u := by
  let F := fun z : E => expMapIntrinsic g hn p z
  have heq : F ∘ e.symm =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact (he.exp _ (e.map_target hy)).symm.trans (e.right_inv hy)
  have hd : (mfderiv I₁ I₁ (F ∘ e.symm) x : E →L[ℝ] E) = mfderiv I₁ I₁ id x :=
    heq.mfderiv_eq
  have hh := DFunLike.congr_fun hd u
  have hf : ContMDiff I₁ I₁ ∞ F := Intrinsic.intrinsicFiber_smooth g hn p
  erw [mfderiv_comp_apply x (hf.mdifferentiable (by simp) _)
    (e.symm.mdifferentiableAt (by simp) hx),mfderiv_id] at hh
  exact (D.exp_project h hn c p (e.symm x) (mfderiv I₁ I₁ e.symm x u)).trans
    (congrArg₂ (fun y v => D.project c y v) heq.self_of_nhds hh)

theorem mix_diagonal (h : D.Parallel) (he : Normal hn ρ p e) (c : ℝ)
    (hf : ContMDiffAt I I₁ ∞ f z) (hk : ContMDiffAt I I₁ ∞ k z)
    (hx : f z ∈ e.target) (hy : k z = f z) (v : TangentSpace I z) :
    (mfderiv I I₁ (fun x => D.mix hn p e c (f x) (k x)) z v : E) =
      D.project c (f z) (mfderiv I I₁ f z v) +
        D.project (-c) (f z) (mfderiv I I₁ k z v) := by
  let F := fun r : E => expMapIntrinsic g hn p r
  let L := fun r : E => (mfderiv I₁ I₁ F r : E →L[ℝ] E)
  let R := fun y => (mfderiv I₁ I₁ e.symm y : E →L[ℝ] E)
  let u : E := mfderiv I I₁ f z v
  let w : E := mfderiv I I₁ k z v
  refine (D.mix_deriv hn c p hf hk hx (by rwa [hy]) v).trans ?_
  change L (D.project c p (e.symm (f z)) + D.project (-c) p (e.symm (k z)))
      (D.project c p (R (f z) u) + D.project (-c) p (R (k z) w)) = _
  rw [hy,D.project_add,map_add]
  exact congrArg₂ (· + ·) (D.projected_inverse h he c hx u) (D.projected_inverse h he (-c) hx w)

end TangentReflection
end AncientKRF.TwoPlanes
end
