import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialSplitting
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic

/-! # Restricting a product potential to a slice
The potential need not be presented as the sum of two functions.
The zero mixed Hessian plays no role in restricting the vertical equation.
-/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Factor
set_option maxHeartbeats 1600000

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]

private theorem directional (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    mvfderiv (I := I) (fun y => mvfderiv (I := I) f y (Y y)) x v =
      hessFun (I := I) g f x v (Y x) +
      mvfderiv (I := I) f x (leviCivitaConnection g Y x v) := by
  have hd : MDiffAtCotangent (mvfderiv (I := I) f) x :=
    (cotangentCov_mvfderiv_smooth hf x).mdifferentiableAt (by simp)
  rw [hessFun_eq_abstract g hf x v (Y x),abstractHessian_apply]
  exact cotangentCov_dualPairing (leviCivitaConnection g) hd
    (Y.contMDiff.mdifferentiable (by simp) x) v

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space X]
    [IsManifold I ∞ M] [IsManifold J ∞ X] in
theorem slice_derivative {u : M × X → ℝ} (hu : ContMDiff (I.prod J) 𝓘(ℝ) ∞ u)
    (q : M) (x : X) (v : TangentSpace J x) :
    mvfderiv (I := J) (fun y => u (q,y)) x v =
      mvfderiv (I := I.prod J) u (q,x) (0,v) := by
  have hι : MDifferentiableAt J (I.prod J) (fun y : X => (q,y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have he := mvfderiv_comp_apply x (hu.mdifferentiableAt (by simp)) hι v
  rw [mfderiv_prod_right] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
theorem slice_hessian (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    {u : M × X → ℝ} (hu : ContMDiff (I.prod J) 𝓘(ℝ) ∞ u)
    (q : M) (x : X) (v w : TangentSpace J x) :
    hessFun (I := J) h (fun y => u (q,y)) x v w =
      hessFun (I := I.prod J) (g.prod h) u (q,x) (0,v) (0,w) := by
  obtain ⟨Y,rfl⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : X → Type _)) (n := (⊤ : ℕ∞)) x w
  let Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := 0
  let L := productVectorField Z Y
  have hs : ContMDiff J 𝓘(ℝ) ∞ (fun y => u (q,y)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have he := slice_derivative (mvfderiv_apply_contMDiff (I.prod J) u hu L) q x v
  have hpair : (fun y : X => mvfderiv (I := I.prod J) u (q,y) (L (q,y))) =
      (fun y : X => mvfderiv (I := J) (fun z => u (q,z)) y (Y y)) :=
    funext fun y => (slice_derivative hu q y (Y y)).symm
  rw [hpair,directional h hs Y x v,directional (g.prod h) hu L (q,x) (0,v),
    slice_derivative hu] at he
  unfold L at he
  rw [leviCivita_productVectorField_apply] at he
  simp only [map_zero] at he
  exact add_right_cancel he

/-- The vertical factor satisfies the same soliton equation, with its own
intrinsic Ricci tensor and the restriction of the actual product potential. -/
theorem slice_shrinker {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J X}
    {u : C^∞⟮I.prod J, M × X; ℝ⟯} {σ : ℝ}
    (hs : gradientRicciSoliton (g.prod h) u σ) (q : M) :
    gradientRicciSoliton h
      ⟨fun x => u (q,x),u.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩ σ := by
  intro x v w
  have he := gradientRicciSoliton_prod_snd_component hs (q,x) v w
  rw [← slice_hessian g h u.contMDiff q x v w] at he
  exact he

end AncientKRF.Factor
end
