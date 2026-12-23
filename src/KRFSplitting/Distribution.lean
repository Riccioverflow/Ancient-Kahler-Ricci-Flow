import KRFSplitting.BundleHeat
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth

/-! # The smooth, complex, parallel Ricci kernel on each time slice. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative


def ricciRank (g : SmoothRiemannianMetric I M) (x : M) : ℕ :=
  Module.finrank ℝ (ricciSharp g x).range

omit [CompleteSpace E] [I.Boundaryless] in
theorem ricciSharp_null (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    v ∈ (ricciSharp g x).ker ↔ v ∈ LinearMap.ker (ricciTensor g x).toLinearMap := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change ricciSharp g x v = 0 ↔ ricciTensor g x v = 0
  constructor
  · intro hv
    ext w
    rw [← inner_ricciSharp, hv, map_zero]
  · intro hv
    apply inner_ext_at g x
    intro w
    rw [inner_ricciSharp, hv, map_zero]

theorem IsKahler.sharp_null_iff (hk : IsKahler g J) (x : M) (hb : BKAt g J x)
    (v : TangentSpace I x) :
    v ∈ (ricciSharp g x).ker ↔ ricciTensor g x v v = 0 :=
  (ricciSharp_null g x v).trans (hk.ricci_kernel x hb v).symm

structure ParallelRicciKernel (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop where
  rank : ∀ x y, ricciRank g x = ricciRank g y
  kernel : ∃ K : ContMDiffVectorSubbundle (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := ∞),
    (∀ x, K.fiber x = (ricciSharp g x).ker) ∧
    (∀ x v, v ∈ K.fiber x → J x v ∈ K.fiber x) ∧
    (∀ x v, v ∈ K.fiber x ↔ ∀ a b c, paperRm g x v a b c = 0) ∧
    IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection g) K.fiber ∧
    (leviCivitaConnection g).IsParallelSet {p : TangentBundle I M | p.2 ∈ K.fiber p.1}

theorem IsKahler.parallel_kernel_of_invariant [Nonempty M]
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hr : ∀ x y, ricciRank g x = ricciRank g y)
    (hi : IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection g)
      (fun y => (ricciSharp g y).ker)) :
    ParallelRicciKernel g J := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let k := Module.finrank ℝ E - ricciRank g p
  have hker (x : M) : Module.finrank ℝ (ricciSharp g x).ker = k := by
    rw [show k = Module.finrank ℝ E - ricciRank g p from rfl, ← hr x p]
    have hsum := (ricciSharp g x).toLinearMap.finrank_range_add_finrank_ker
    have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    unfold ricciRank
    omega
  obtain ⟨K,_,he⟩ := ContMDiffVectorSubbundle.exists_smooth_kernel (ricciSharp g)
    (ricciSharp_contMDiff g) k hker
  have hK : IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection g) K.fiber :=
    (show K.fiber = fun x => (ricciSharp g x).ker from funext he).symm ▸ hi
  refine ⟨hr,K,he,?_,?_,hK,K.isParallelSet_of_covariantly_invariant
    _ hK (leviCivitaConnection_contMDiffCovariantDerivative g)⟩
  · intro x v
    rw [he, hk.sharp_null_iff x (hb x), hk.sharp_null_iff x (hb x), hk.ricci_J_diag]
    exact id
  · intro x v
    rw [he, hk.sharp_null_iff x (hb x)]
    exact hk.ricci_null_iff x (hb x) v

variable [SigmaCompactSpace M] [ConnectedSpace M]

theorem EternalKappaSolution.ricci_rank (h : EternalKappaSolution S J κ) :
    (∀ s t, s ≤ t → ∀ x y, ricciRank (S.metric s) x ≤ ricciRank (S.metric t) y) ∧
    (∀ t, ∃ a < t, ∀ s ∈ Ioc a t, ∀ x y,
      ricciRank (S.metric s) x = ricciRank (S.metric t) y) ∧
    ∀ t, ParallelRicciKernel (S.metric t) J := by
  obtain ⟨G⟩ := exists_ricciGauge h.solution
  obtain ⟨mono,local_rank,inv⟩ := G.rank_and_invariance h
  simp_rw [G.rank_pulled] at mono local_rank
  refine ⟨mono,local_rank,fun t => (h.kahler t).parallel_kernel_of_invariant (h.bk t)
    ?_ (G.kernel_invariant t (inv t))⟩
  exact fun x y => le_antisymm (mono t t le_rfl x y) (mono t t le_rfl y x)

end AncientKRF
