import KRFOrbit.Unbounded
import KRFOrbit.Ray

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

namespace Orbit
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem periodic {f : C^∞⟮I, M; ℝ⟯} (hf : gradientRicciSoliton g f 0)
    (hg : RiemannianMetricComplete g) (hc : Complete X) (hk : KillingField g X)
    (hp : X p = 0) (pos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor g x v v)
    (hj : IsKahler g J) (hb : BKAt g J p)
    (hd : ∀ v, leviCivitaConnection g X p v = -J p (ricciSharp g p v)) :
    ∃ T : ℝ, 0 < T ∧ ∀ K : Set M, IsCompact K → ∃ x ∉ K, act hc T x = x := by
  obtain ⟨e,weights,_,ev,_,_⟩ := hj.ricci_eigenframe p hb
  let i : Fin (Module.finrank ℝ E) := 0
  let v := e i
  let a := weights i
  have nv : v ≠ 0 := e.ne_zero _
  have eq : ricciSharp g p v = a • v := (sharp_eq_raised _ _ _).trans (ev i)
  have ha : 0 < a := by
    have h := pos p v nv
    rw [← inner_ricciSharp,eq,map_smul,smul_apply,smul_eq_mul] at h
    exact pos_of_mul_pos_left h (g.pos _ _ nv).le
  have he : leviCivitaConnection g X p v = -a • J p v := by
    rw [hd,eq,map_smul,neg_smul]
  have he' : leviCivitaConnection g X p (J p v) = a • v := by
    rw [hd,commute hj,eq,hj.square,neg_neg]
  have hr := returns g hc hp v (J p v) a ha he he'
  obtain ⟨γ,hγ,hgeo,_,hv,q⟩ := axis hg hc hk hp v _ hr
  refine ⟨2*Real.pi/a,by positivity,fun K hK => ?_⟩
  have hn : mfderiv 𝓘(ℝ,ℝ) I γ 0 1 ≠ 0 := fun hz => nv (hv.symm.trans hz)
  obtain ⟨t,ht⟩ := escape hγ hgeo hn pos hf K hK
  exact ⟨γ t,ht,q t⟩

end Orbit
end AncientKRF
