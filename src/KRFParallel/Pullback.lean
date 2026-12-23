import KRFParallel.Natural

/-!
# A local test for parallel endomorphisms

For every locally smooth section, prove both regularity of its image and
the connection identity at the base point. The pullback criterion uses
only the metric equality and the intertwining identity on an open set.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
namespace AncientKRF.Parallel
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

def ParallelAt (g : SmoothRiemannianMetric I M) (K : TangentJ I M) (x : M) : Prop :=
  ∀ Y : ∀ y : M, TangentSpace I y,
    (∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% Y) y) →
    ContMDiffAt I I.tangent ∞ (T% (fun y => K y (Y y))) x ∧
    ∀ u : TangentSpace I x, (leviCivitaConnection g) (fun y => K y (Y y)) x u =
      K x ((leviCivitaConnection g) Y x u)

variable [I.Boundaryless]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
  {D : PartialDiffeomorph I I M N ∞} {U : Set M} {x : M}
  {K : TangentJ I M} {J : TangentJ I N}

theorem parallel_pullback (hU : IsOpen U) (hD : U ⊆ D.source)
    (hm : ∀ y ∈ U, ∀ v w, g.inner y v w = h.inner (D y)
      (mfderiv I I D y v) (mfderiv I I D y w))
    (hJ : IsKahler h J)
    (hk : ∀ y ∈ U, ∀ v, mfderiv I I D y (K y v) = J (D y) (mfderiv I I D y v))
    (hx : x ∈ U) : ParallelAt g K x := by
  intro Y hY
  obtain ⟨Z,hZ,hf⟩ := push_field D (hD hx) Y hY
  have hJZ := hJ.smooth Z hZ
  have he : ∀ᶠ y in 𝓝 x, mfderiv I I D y (K y (Y y)) = J (D y) (Z (D y)) := by
    filter_upwards [hU.mem_nhds hx,hf] with y hy hy'
    rw [hk y hy, hy']
  have hs := smooth_of_push D (hD hx) (fun y => K y (Y y)) (fun z => J z (Z z)) (hJZ _) he
  refine ⟨hs,fun u => ?_⟩
  have hi := PartialDiffeomorph.isLocalDiffeomorphAt I I ∞ D (hD hx)
  have hinj : Function.Injective (mfderiv I I D x) :=
    (hi.mfderivToContinuousLinearEquiv (by simp)).injective
  apply hinj
  have ht := natural (D := D) hU hD hm hx (Y := Y) (Z := Z)
    (hY.self_of_nhds.mdifferentiableAt (by simp)) ((hZ _).mdifferentiableAt (by simp)) hf u
  have ht' := natural (D := D) hU hD hm hx (Y := fun y => K y (Y y)) (Z := fun z => J z (Z z))
    (hs.mdifferentiableAt (by simp)) ((hJZ _).mdifferentiableAt (by simp)) he u
  rw [ht',hk x hx,ht]
  exact hJ.parallel Z hZ _ _

end AncientKRF.Parallel
