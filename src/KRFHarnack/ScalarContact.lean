import KRFHarnack.Scalar
import KRFHarnack.TraceNull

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

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable (S : SolutionFamily (I := I) (M := M)) (q : HarnackClock)
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
variable {D : RealTimeInterval}

theorem trace_pair (hs : IsSolutionOn S D) (ht : q.time ∈ D.regular)
    (h : IsKahler (S.metric q.time) J) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    ∑ i, (blocks S q h x).pair (J x) (e i) v = scalarTest S q x v := by
  let j : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x := {
    toLinearMap := J x
    invFun := fun a => -J x a
    left_inv := fun a => by simp [h.square]
    right_inv := fun a => by simp [h.square] }
  have hj (a b) : (S.metric q.time).inner x (e.map j a) (e.map j b) =
      if a = b then 1 else 0 := (h.orthogonal x (e a) (e b)).trans (he a b)
  unfold Data.pair
  rw [Finset.sum_add_distrib,trace_test S q hs ht h x e he]
  change _ + (∑ i, (blocks S q h x).test (e.map j i) v) = _
  rw [trace_test S q hs ht h x (e.map j) hj]
  ring

theorem scalar_contact (hs : IsSolutionOn S D) (ht : q.time ∈ D.regular)
    (h : IsKahler (S.metric q.time) J) (x : M) (v : TangentSpace I x)
    (pos : ∀ w, 0 ≤ (blocks S q h x).pair (J x) w v) :
    0 ≤ scalarTest S q x v ∧
    (scalarTest S q x v = 0 ↔ ∀ w, (blocks S q h x).pair (J x) w v = 0) := by
  let e := smoothOrthoFrameBasis (S.metric q.time) x
  have he (i j : Fin (Module.finrank ℝ E)) :
      (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, smoothOrthoFrameBasis_apply]
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center _ x i j
  rw [← trace_pair S q hs ht h x e he v]
  exact ⟨Finset.sum_nonneg fun _ _ => pos _,
    Data.all_null _ _ _ e pos, fun hz => Finset.sum_eq_zero fun _ _ => hz _⟩

end Harnack
end AncientKRF
