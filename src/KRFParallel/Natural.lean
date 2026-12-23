import KRFParallel.Germs
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIsoDifferentiable
import DifferentialGeometry.Topology.Manifold.CurveExtension

/-!
# Parallelism under a local Riemannian isometry

We test along a smooth curve with prescribed initial velocity whose image
stays in the neighbourhood of agreement. The parameter on the two sides
is the same. Neither field is required to be parallel along this curve.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant
namespace AncientKRF.Parallel
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
  {D : PartialDiffeomorph I I M N ∞} {U : Set M} {x : M}

theorem natural (hU : IsOpen U) (hD : U ⊆ D.source)
    (hm : ∀ y ∈ U, ∀ v w, g.inner y v w = h.inner (D y)
      (mfderiv I I D y v) (mfderiv I I D y w)) (hx : x ∈ U)
    {Y : ∀ y : M, TangentSpace I y} {Z : ∀ z : N, TangentSpace I z}
    (hY : MDifferentiableAt I I.tangent (T% Y) x)
    (hZ : MDifferentiableAt I I.tangent (T% Z) (D x))
    (he : ∀ᶠ y in 𝓝 x, mfderiv I I D y (Y y) = Z (D y)) (u : TangentSpace I x) :
    mfderiv I I D x ((leviCivitaConnection g) Y x u) =
      (leviCivitaConnection h) Z (D x) (mfderiv I I D x u) := by
  have hf : IsLocalDiffeomorphOn I I ∞ D U :=
    fun y => PartialDiffeomorph.isLocalDiffeomorphAt I I ∞ D (hD y.2)
  obtain ⟨c,hc,hr,hjet⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (BoundarylessManifold.isInteriorPoint (I := I)) u (inter_mem (hU.mem_nhds hx) he)
  change (⟨c 0,mfderiv 𝓘(ℝ,ℝ) I c 0 1⟩ : TangentBundle I M) = ⟨x,u⟩ at hjet
  have h0 : c 0 = x := congrArg TotalSpace.proj hjet
  have hv : (mfderiv 𝓘(ℝ,ℝ) I c 0 1 : E) = u :=
    congrArg (fun p : TangentBundle I M => (p.2 : E)) hjet
  subst x
  subst u
  have hc' := (hc 0).mdifferentiableAt (by simp)
  have hdc : ContMDiff 𝓘(ℝ,ℝ) I ∞ (D ∘ c) :=
    D.contMDiffOn.comp_contMDiff hc (fun s => hD (hr (mem_range_self s)).1)
  have hV := (mdifferentiableAt_tangentField_iff (I := I) (γ := c)
    (V := fun s => Y (c s)) (t := 0)).mp (hY.comp 0 hc')
  have hm' := Naturality.covDerivAlong_map_of_local_isometry_on_of_mdifferentiableAt
    g h hU hf hm c (fun s => Y (c s)) hx hc' hV.2
  have hfield : (fun s => mfderiv I I D (c s) (Y (c s))) = (fun s => Z (D (c s))) :=
    funext fun s => (hr (mem_range_self s)).2
  rw [covDerivAlong_restrict_eq_leviCivita g c Y 0 hc hY, hfield] at hm'
  have hz := covDerivAlong_restrict_eq_leviCivita h (D ∘ c) Z 0 hdc hZ
  have hchain := mfderiv_comp_apply 0 (D.mdifferentiableAt (by simp) (hD hx)) hc' (1 : ℝ)
  exact hm'.trans (hz.trans (congrArg ((leviCivitaConnection h) Z (D (c 0))) hchain))

end AncientKRF.Parallel
