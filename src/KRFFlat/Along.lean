import KRFFlat.Rays
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.InvariantSet

/-! # Parallel transport along a smooth segment in an invariant subbundle. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

abbrev Subspaces (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] := ∀ x : M, Submodule ℝ (TangentSpace I x)

def Invariant (g : SmoothRiemannianMetric I M) (K : Subspaces I M) : Prop :=
  (leviCivitaConnection g).IsParallelSet {v : TangentBundle I M | v.2 ∈ K v.1}

variable {g : SmoothRiemannianMetric I M} {K : Subspaces I M}

omit [CompleteSpace E] [I.Boundaryless] in
theorem parallel_segment (inv : Invariant g K) (X : SmoothField I M)
    {γ : ℝ → M} {b : ℝ} (hb : 0 < b)
    (c : ∀ t ∈ Icc (0:ℝ) b, ContMDiffAt 𝓘(ℝ,ℝ) I ∞ γ t)
    (d : ∀ t ∈ Icc (0:ℝ) b, covDerivAlong g γ (fun s => X (γ s)) t = 0)
    (h : X (γ 0) ∈ K (γ 0)) :
    X (γ b) ∈ K (γ b) ∧
      leviCivitaConnection g X (γ b) (mfderiv 𝓘(ℝ,ℝ) I γ b (1 : ℝ)) = 0 := by
  have md (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) :=
    (X.contMDiff.contMDiffAt.comp t (c t ht)).mdifferentiableAt (by simp)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) {U : Set ℝ} (hu : UniqueDiffWithinAt ℝ U t) :
      (leviCivitaConnection g).derivAlongWithin γ (fun s => X (γ s)) U t = 0 :=
    (derivAlongWithin_leviCivita_eq_covDerivAlong_of_mdifferentiableAt g γ _ hu (md t ht)
      BoundarylessManifold.isInteriorPoint).trans (d t ht)
  have r : (0:ℝ) ∈ Icc (0:ℝ) b := left_mem_Icc.mpr hb.le
  have l : b ∈ Icc (0:ℝ) b := right_mem_Icc.mpr hb.le
  constructor
  · exact inv.mem_of_parallel (γ := γ) (Z := fun s => X (γ s)) r
      (fun t ht => (c t ht).contMDiffWithinAt)
      (fun t ht => (md t ht).mdifferentiableWithinAt)
      (fun t ht => hz t ht (uniqueDiffOn_Icc hb t ht)) h b l
  · have z := hz b l (U := univ) (by simp)
    rw [CovariantDerivative.derivAlongWithin_section _
      ((c b l).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (X.contMDiff.mdifferentiableAt (by simp)), mfderivWithin_univ] at z
    exact z

end AncientKRF.Flat
