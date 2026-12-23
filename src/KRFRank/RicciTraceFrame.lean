import KRFRank.PairBasis
import KRFRank.MixedReaction
import DifferentialGeometry.Geometry.Curvature.Bochner.ContractedBianchi

/-! # Orthonormal traces in the contracted Bianchi identity -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Module.Basis ι ℝ (TangentSpace I x)}

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem orth_trace_slots
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    {s : ℕ} (A : Tensor0SSpace (s+2) I x) (z : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0STensor g A z = ∑ i, A (metricTraceInput (e i) (e i) z) := by
  have h := metricInverseInBasis_identity_of_orthonormal g e he
  rw [metricTraceFirstTwo0STensor_apply,metricTraceFirstTwo0SAt_eq_sum_basis g e _ h]
  simp [metricTrace0S2InBasis,identityInvMetric,diagonalInvMetric,ite_mul]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem orth_trace_derivative
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (z : TangentSpace I x) :
    (∑ i, metricNabla2Ric g x (vec4 (e i) z z (e i))) =
      (1/2:ℝ) * hessianScalar g x (vec2 z z) +
      ricciSquare g x (vec2 z z) - rmRicciContraction g x (vec2 z z) := by
  have h := congrArg (fun A : Tensor0SSpace 2 I x => A (vec2 z z))
    (metricTraceFirstTwo_nabla2Ric_eq_half_hessian_add_ricciSquare_sub_curvatureRicci g x)
  have hm (i : ι) : (fun q => metricTraceInput (I := I) (e i) (e i) (vec2 z z)
      (covariantFourTracePerm q)) = vec4 (I := I) (e i) z z (e i) := by
    funext q; fin_cases q <;> rfl
  simp only [orth_trace_slots he,Tensor0SSpace.domDomCongr_apply,hm,add_apply,
    Tensor0SSpace.sub_apply,Tensor0SSpace.smul_apply,smul_eq_mul] at h
  exact h

omit [I.Boundaryless] in
theorem orth_ricci_square
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (z : TangentSpace I x) :
    ricciSquare g x (vec2 z z) = ∑ i, ricciTensor g x z (e i) * ricciTensor g x (e i) z := by
  rw [ricciSquare_apply_def,orth_trace_slots he]
  apply Finset.sum_congr rfl
  intro i _
  let s := fun q => metricTraceInput (I := I) (e i) (e i) (vec2 z z) (ricciSquarePerm q)
  have hl : s ∘ Fin.castAdd 2 = vec2 (I := I) z (e i) := by funext j; fin_cases j <;> rfl
  have hr : s ∘ Fin.natAdd 2 = vec2 (I := I) (e i) z := by funext j; fin_cases j <;> rfl
  unfold s at hl hr
  rw [Tensor0SSpace.domDomCongr_apply,Tensor0SSpace.product_apply,hl,hr,
    metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,metricRicciAt_apply_eq_ricciTensor]

theorem orth_ricci_contraction
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (hk : IsKahler g J)
    (z : TangentSpace I x) :
    rmRicciContraction g x (vec2 z z) =
      ∑ i, ∑ j, paperRm g x z (e j) z (e i) * ricciTensor g x (e j) (e i) := by
  rw [rmRicciContraction_apply_def,orth_trace_slots he]
  apply Finset.sum_congr rfl
  intro i _
  rw [orth_trace_slots he]
  apply Finset.sum_congr rfl
  intro j _
  let s := fun q => metricTraceInput (I := I) (e j) (e j)
    (metricTraceInput (I := I) (e i) (e i) (vec2 z z)) (curvatureRicciPerm q)
  have hl : s ∘ Fin.castAdd 2 = vec4 (I := I) z (e j) (e i) z := by
    funext t; fin_cases t <;> rfl
  have hr : s ∘ Fin.natAdd 4 = vec2 (I := I) (e j) (e i) := by funext t; fin_cases t <;> rfl
  unfold s at hl hr
  have k := hk.identities x
  have hs : metricRm04 g x (vec4 z (e j) (e i) z) = paperRm g x z (e j) z (e i) := by
    rw [k.pair,k.skew z (e i),k.pair (e i) z,paperRm,neg_neg,
      metricRm04StandardAt_apply,metricRm04_apply]
  rw [Tensor0SSpace.domDomCongr_apply,Tensor0SSpace.product_apply,hl,hr,hs,
    metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]

end

variable {e : Fin 4 → TangentSpace I x}

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem Adapted.trace_slots (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    {s : ℕ} (A : Tensor0SSpace (s+2) I x) (z : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0STensor g A z = ∑ i, A (metricTraceInput (e i) (e i) z) := by
  obtain ⟨f,rfl⟩ := he.basis hd
  exact orth_trace_slots (e := f) he.orth A z

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem Adapted.trace_derivative (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (z : TangentSpace I x) :
    (∑ i, metricNabla2Ric g x (vec4 (e i) z z (e i))) =
      (1/2:ℝ) * hessianScalar g x (vec2 z z) +
      ricciSquare g x (vec2 z z) - rmRicciContraction g x (vec2 z z) := by
  obtain ⟨f,rfl⟩ := he.basis hd
  exact orth_trace_derivative (e := f) he.orth z

omit [I.Boundaryless] in
theorem Adapted.ricci_square (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (z : TangentSpace I x) :
    ricciSquare g x (vec2 z z) = ∑ i, ricciTensor g x z (e i) * ricciTensor g x (e i) z := by
  obtain ⟨f,rfl⟩ := he.basis hd
  exact orth_ricci_square (e := f) he.orth z

theorem Adapted.ricci_contraction (he : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (z : TangentSpace I x) :
    rmRicciContraction g x (vec2 z z) =
      ∑ i, ∑ j, paperRm g x z (e j) z (e i) * ricciTensor g x (e j) (e i) := by
  obtain ⟨f,rfl⟩ := he.basis hd
  exact orth_ricci_contraction (e := f) he.orth hk z

end AncientKRF.TwoPlanes
end
