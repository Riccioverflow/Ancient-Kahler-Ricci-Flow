import KRFJets.Pencil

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

namespace Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)

/-- A pair of one-forms with prescribed values and space-time derivatives.
The skew two-form is always half their alternating product. -/
structure Adapted (g : SmoothRiemannianMetric I M) (x : M) (t τ : ℝ)
    (w v : TangentSpace I x) (A B : ℝ → TF 1) : Prop where
  left : ∀ y, A t x (one y) = g.inner x w y
  right : ∀ y, B t x (one y) = g.inner x v y
  flat : d1 g (A t) x = 0
  bend : Bend g x τ (B t)
  moveA : Moves g A x t (1/τ)
  moveB : Moves g B x t (-(1/τ))

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_adapted (g : SmoothRiemannianMetric I M) (x : M) (t τ : ℝ)
    (w v : TangentSpace I x) :
    ∃ U W : VF I M, ∃ B : ℝ → TF 1, Adapted g x t τ w v (pencil t (dual g U) (dual g W)) B := by
  obtain ⟨U,hu,hd⟩ := normal_form g x w
  obtain ⟨V,hv,hb⟩ := bent_form g x v τ
  obtain ⟨W,hm⟩ := prescribe g (dual g U) x t (1/τ)
  obtain ⟨Y,hn⟩ := prescribe g (dual g V) x t (-(1/τ))
  refine ⟨U,W,pencil t (dual g V) (dual g Y),?_,?_,?_,?_,hm,hn⟩
  · intro y; rw [pencil_center,dual_one,hu]
  · intro y; rw [pencil_center,dual_one,hv]
  · rwa [pencil_center]
  · rwa [pencil_center]

theorem Adapted.turn (h : IsKahler g J) {x : M} {t τ : ℝ} {w v : TangentSpace I x}
    {A B C : ℝ → TF 1} (k : Adapted g x t τ w v A B)
    (hr : ∀ r, Rot J (A r) (C r)) : Adapted g x t τ (J x w) v C B := by
  refine ⟨?_,k.right,zero_of_one ?_,k.bend,Rot.moving h hr _ _ _ k.moveA,k.moveB⟩
  · intro y
    rw [hr t,k.left,kahler_skew h]
  · intro y z
    rw [(hr t).first h,k.flat,Tensor0SSpace.zero_apply,neg_zero]

/-- The rotation constraint holds on space-time, including away from the contact. -/
theorem paired_jets (h : IsKahler g J) (x : M) (t τ : ℝ) (w v : TangentSpace I x) :
    ∃ A B C : ℝ → TF 1, Adapted g x t τ w v A B ∧ Adapted g x t τ (J x w) v C B ∧
      ∀ r, Rot J (A r) (C r) := by
  obtain ⟨U,W,B,k⟩ := exists_adapted g x t τ w v
  have hr := pencil_rot t (dual_turn h U) (dual_turn h W)
  exact ⟨_,B,_,k,k.turn h hr,hr⟩

end Harnack.Jets
end AncientKRF
