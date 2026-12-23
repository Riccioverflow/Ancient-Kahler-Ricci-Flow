import KRFRank.PlaneMix

/-! # The local mixing operation preserves the selected part of the metric -/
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
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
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

omit [CompleteSpace E] in
theorem mix_smooth (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (c : ℝ) (p : M)
    (hf : ContMDiffAt I I₁ ∞ f z) (hk : ContMDiffAt I I₁ ∞ k z)
    (hx : f z ∈ e.target) (hy : k z ∈ e.target) :
    ContMDiffAt I I₁ ∞ (fun x => D.mix hn p e c (f x) (k x)) z := by
  have h₁ := (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hx)).comp z hf
  have h₂ := (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hy)).comp z hk
  exact (Intrinsic.intrinsicFiber_smooth g hn p).contMDiffAt.comp z
    (((D.project c p).contDiff.contMDiff.contMDiffAt.comp z h₁).add
      ((D.project (-c) p).contDiff.contMDiff.contMDiffAt.comp z h₂))

omit [CompleteSpace E] in
theorem mix_deriv (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (c : ℝ) (p : M)
    (hf : ContMDiffAt I I₁ ∞ f z) (hk : ContMDiffAt I I₁ ∞ k z)
    (hx : f z ∈ e.target) (hy : k z ∈ e.target) (v : TangentSpace I z) :
    let u := D.project c p (e.symm (f z)) + D.project (-c) p (e.symm (k z))
    let a : E := mfderiv I₁ I₁ e.symm (f z) (mfderiv I I₁ f z v)
    let b : E := mfderiv I₁ I₁ e.symm (k z) (mfderiv I I₁ k z v)
    (mfderiv I I₁ (fun x => D.mix hn p e c (f x) (k x)) z v : E) =
      mfderiv I₁ I₁ (fun w : E => expMapIntrinsic g hn p w) u
        (D.project c p a + D.project (-c) p b) := by
  let F := fun w : E => expMapIntrinsic g hn p w
  let A := (D.project c p) ∘ (e.symm ∘ f)
  let B := (D.project (-c) p) ∘ (e.symm ∘ k)
  have hF : ContMDiff I₁ I₁ ∞ F := Intrinsic.intrinsicFiber_smooth g hn p
  have h₁ := (e.symm.mdifferentiableAt (by simp) hx).comp z (hf.mdifferentiableAt (by simp))
  have h₂ := (e.symm.mdifferentiableAt (by simp) hy).comp z (hk.mdifferentiableAt (by simp))
  have hA : MDifferentiableAt I I₁ A z := (D.project c p).differentiableAt.mdifferentiableAt.comp z h₁
  have hB : MDifferentiableAt I I₁ B z := (D.project (-c) p).differentiableAt.mdifferentiableAt.comp z h₂
  have hu := DFunLike.congr_fun (mfderiv_add hA hB) v
  rw [add_apply] at hu
  unfold A B at hu
  erw [mfderiv_comp_apply z (D.project c p).differentiableAt.mdifferentiableAt h₁,
    mfderiv_comp_apply z (D.project (-c) p).differentiableAt.mdifferentiableAt h₂,
    mfderiv_comp_apply z (e.symm.mdifferentiableAt (by simp) hx) (hf.mdifferentiableAt (by simp)),
    mfderiv_comp_apply z (e.symm.mdifferentiableAt (by simp) hy) (hk.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv] at hu
  exact (mfderiv_comp_apply z (hF.mdifferentiable (by simp) _) (hA.add hB) v).trans
    (congrArg (mfderiv I₁ I₁ F ((A+B) z)) hu)

omit [CompleteSpace E] in
theorem mix_energy (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1)
    (hf : ContMDiffAt I I₁ ∞ f z) (hk : ContMDiffAt I I₁ ∞ k z)
    (hx : f z ∈ e.target) (hy : k z ∈ e.target) (v : TangentSpace I z) :
    D.energy c (D.mix hn p e c (f z) (k z))
        (mfderiv I I₁ (fun x => D.mix hn p e c (f x) (k x)) z v) =
      D.energy c (f z) (mfderiv I I₁ f z v) := by
  let u := D.project c p (e.symm (f z)) + D.project (-c) p (e.symm (k z))
  let a : E := mfderiv I₁ I₁ e.symm (f z) (mfderiv I I₁ f z v)
  let b : E := mfderiv I₁ I₁ e.symm (k z) (mfderiv I I₁ k z v)
  refine (congrArg (D.energy c (D.mix hn p e c (f z) (k z)))
    (D.mix_deriv hn c p hf hk hx hy v)).trans ?_
  refine (D.energy_exp h hn p c u (D.project c p a + D.project (-c) p b)).trans ?_
  rw [map_add,D.project_project h.toOrthogonal hc,D.project_zero h.toOrthogonal hc,add_zero]
  exact (D.block_length h hn hc p _ _ a).trans (D.energy_log h he c hx _)

end TangentReflection
end AncientKRF.TwoPlanes
end
