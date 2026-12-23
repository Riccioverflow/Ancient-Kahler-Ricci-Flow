import KRFSphere.Exterior
import KRFRank.Reaction
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace

/-! # Tracing a positive exact two-form against a Kähler metric -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.Sphere
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
local notation "N" => Module.finrank ℝ E

theorem divergence_frame (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (b : Module.Basis (Fin N) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    divergenceG g Z x =
      ∑ i, g.inner x ((leviCivitaConnection g).toFun Z.toFun x (b i)) (b i) := by
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g Z
    (BoundarylessManifold.isInteriorPoint : x ∈ I.interior M),divergence_eq]
  have ht := linearMap_trace_eq_sum_inv_inner_apply g x b _
    (metricInverseInBasis_identity_of_orthonormal g b hb)
    ((leviCivitaConnection g).toFun Z.toFun x).toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at ht
  exact ht

omit [T2Space M] [BoundarylessManifold I M] in
private theorem pointwise_skew (hk : IsKahler g J) (x : M) (v w : TangentSpace I x) :
    g.inner x (J x v) w = -g.inner x v (J x w) := by
  have he := hk.orthogonal x v (J x w)
  rw [hk.square,map_neg] at he
  linarith only [he]

variable [I.Boundaryless]

/-- The trace identity does not require pointwise strict positivity. -/
theorem exact_trace (hk : IsKahler g J) (α : DifferentialForm I M 1) :
    ∃ Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∀ x,
      -(divergenceG g Z x + divergenceG g Z x) =
        ∑ i, exteriorDerivative α x
          ![smoothOrthoFrameBasis g x i,J x (smoothOrthoFrameBasis g x i)] := by
  obtain ⟨X,hX,he⟩ := exterior_dual g α
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => J x (X x),hk.smooth X hX⟩
  refine ⟨Z,fun x => ?_⟩
  let L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    { toLinearMap := J x
      invFun := fun v => -J x v
      left_inv := by intro v; simp [hk.square]
      right_inv := by intro v; simp [hk.square] }
  let b := smoothOrthoFrameBasis g x
  let c := b.map L
  have hv (i) : c i = J x (b i) := by rw [show c = b.map L from rfl,Module.Basis.map_apply]; rfl
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := Sectional.frame g x i j
  have hc (i j) : g.inner x (c i) (c j) = if i = j then 1 else 0 := by
    rw [hv,hv,hk.orthogonal,hb]
  conv_lhs =>
    arg 1
    lhs
    rw [divergence_frame g Z x b hb]
  rw [divergence_frame g Z x c hc,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [he,hv]
  change -(g.inner x ((leviCivitaConnection g).toFun (fun y => J y (X y)) x (b i)) (b i) +
    g.inner x ((leviCivitaConnection g).toFun (fun y => J y (X y)) x (J x (b i))) (J x (b i))) =
    g.inner x ((leviCivitaConnection g).toFun X x (b i)) (J x (b i)) -
    g.inner x ((leviCivitaConnection g).toFun X x (J x (b i))) (b i)
  rw [hk.parallel X hX,hk.parallel X hX,hk.orthogonal,pointwise_skew hk]
  ring

variable [NeZero (Module.finrank ℝ E)]

theorem exact_divergence (hk : IsKahler g J) (α : DifferentialForm I M 1)
    (hp : ∀ x v, v ≠ 0 → 0 < exteriorDerivative α x ![v,J x v]) :
    ∃ Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∀ x, divergenceG g Z x < 0 := by
  obtain ⟨Z,hZ⟩ := exact_trace hk α
  refine ⟨Z,fun x => ?_⟩
  have hs := Finset.sum_pos (s := Finset.univ) (fun i _ =>
    hp x _ ((smoothOrthoFrameBasis g x).ne_zero i)) Finset.univ_nonempty
  rw [← hZ x] at hs
  linarith

end AncientKRF.Sphere
end
