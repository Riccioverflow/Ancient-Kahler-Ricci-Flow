import KRFRank.PlaneExpProduct
import KRFRank.NormalCharts

/-! # Mixing the two coordinates in a normal chart -/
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

namespace TangentReflection

def energy (c : ℝ) (x : M) (u : E) : ℝ :=
  g.inner x (D.project c x u) (D.project c x u)

def mix (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (p : M)
    (e : PartialDiffeomorph I₁ I₁ E M ∞) (c : ℝ) (x y : M) : M :=
  expMapIntrinsic g hn p (D.project c p (e.symm x) + D.project (-c) p (e.symm y))

omit [T2Space (TangentBundle 𝓘(ℝ,E) M)]

omit [CompleteSpace E] in
theorem mix_swap (c : ℝ) (x y : M) :
    D.mix hn p e c x y = D.mix hn p e (-c) y x := by
  rw [mix,mix,neg_neg,add_comm]

omit [CompleteSpace E] in
theorem mix_self (he : Normal hn ρ p e) (c : ℝ) {x : M} (hx : x ∈ e.target) :
    D.mix hn p e c x x = x := by
  rw [mix,project_add]
  exact (he.exp _ (e.map_target hx)).symm.trans (e.right_inv hx)

omit [CompleteSpace E] in
theorem mix_log (he : Normal hn ρ p e) (hc : c*c = 1)
    {x y : M} (hxy : g.inner p (e.symm x) (e.symm x) + g.inner p (e.symm y) (e.symm y) < ρ^2)
    (hd : D.Orthogonal) :
    D.mix hn p e c x y ∈ e.target ∧
    e.symm (D.mix hn p e c x y) = D.project c p (e.symm x) + D.project (-c) p (e.symm y) := by
  let a := D.project c p (e.symm x)
  let b := D.project (-c) p (e.symm y)
  have hab : g.inner p a b = 0 := D.project_orth hd hc _ _ _
  have hba := (g.symm p b a).trans hab
  have hl : a + b ∈ e.source := by
    rw [he.source,mem_ofPred]
    simp only [map_add,add_apply,hab,hba,zero_add,add_zero]
    exact lt_of_le_of_lt (add_le_add (D.project_bound hd hc p (e.symm x))
      (D.project_bound hd (show -c * -c = 1 by rw [neg_mul_neg,hc]) p (e.symm y))) hxy
  rw [mix,← he.exp _ hl]
  exact ⟨e.map_source hl,e.left_inv hl⟩

omit [CompleteSpace E] in
theorem energy_exp (h : D.Parallel) (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g)
    (p : M) (c : ℝ) (u a : E) :
    let F := fun z : E => expMapIntrinsic g hn p z
    D.energy c (F u) (mfderiv I₁ I₁ F u a) =
      expInner g hn p u (D.project c p a) (D.project c p a) := by
  let F := fun z : E => expMapIntrinsic g hn p z
  let L : E →L[ℝ] E := mfderiv I₁ I₁ F u
  have he : L (D.project c p a) = D.project c (F u) (L a) := D.exp_project h hn c p u a
  change g.inner (F u) (D.project c (F u) (L a)) (D.project c (F u) (L a)) =
    g.inner (F u) (L (D.project c p a)) (L (D.project c p a))
  rw [he]

omit [CompleteSpace E] in
theorem energy_log (h : D.Parallel) (he : Normal hn ρ p e) (c : ℝ)
    {x : M} (hx : x ∈ e.target) (v : E) :
    let a : E := mfderiv I₁ I₁ e.symm x v
    expInner g hn p (e.symm x) (D.project c p a) (D.project c p a) = D.energy c x v := by
  let F := fun z : E => expMapIntrinsic g hn p z
  have heq : F ∘ e.symm =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact (he.exp (e.symm y) (e.map_target hy)).symm.trans (e.right_inv hy)
  have hd : (mfderiv I₁ I₁ (F ∘ e.symm) x : E →L[ℝ] E) = mfderiv I₁ I₁ id x :=
    heq.mfderiv_eq
  have hh := DFunLike.congr_fun hd v
  have hf : ContMDiff I₁ I₁ ∞ F := Intrinsic.intrinsicFiber_smooth g hn p
  erw [mfderiv_comp_apply x (hf.mdifferentiable (by simp) _)
    (e.symm.mdifferentiableAt (by simp) hx),mfderiv_id] at hh
  exact (D.energy_exp h hn p c (e.symm x) (mfderiv I₁ I₁ e.symm x v)).symm.trans
    (congrArg₂ (D.energy c) heq.self_of_nhds hh)

end TangentReflection
end AncientKRF.TwoPlanes
end
