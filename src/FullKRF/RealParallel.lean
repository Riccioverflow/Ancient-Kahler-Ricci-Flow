import FullKRF.RealNull
import FullKRF.RealKernel
import FullKRF.RealCompactness
import KRFFlat.Ricci

/-! # Global parallel extension of Ricci null vectors on a real shrinking soliton -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open CovariantDerivative
open DifferentialGeometry.Geometry.Operator
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

omit [SigmaCompactSpace M] in
theorem extends_real_null [SimplyConnectedSpace M] (hs : gradientRicciSoliton G f 1)
    (hp : ∀ x, PIC2 (paperRm G x)) : ExtendsNullVectors G := by
  obtain ⟨hr,hi⟩ := invariant_real_kernel hs (fun x => (hp x).ricci x)
    (fun x => (hp x).plane (Eternal.algebraic G x))
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - ricciRank G p
  have hker (x : M) : Module.finrank ℝ (ricciSharp G x).ker = k := by
    rw [show k = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - ricciRank G p from rfl, ← hr x p]
    have hsum := (ricciSharp G x).toLinearMap.finrank_range_add_finrank_ker
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := rfl
    unfold ricciRank
    omega
  obtain ⟨K,_,he⟩ := ContMDiffVectorSubbundle.exists_smooth_kernel (ricciSharp G)
    (ricciSharp_contMDiff G) k hker
  have hK : IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection G) K.fiber :=
    (show K.fiber = fun x => (ricciSharp G x).ker from funext he).symm ▸ hi
  have inv := K.isParallelSet_of_covariantly_invariant
    _ hK (leviCivitaConnection_contMDiffCovariantDerivative G)
  have curv : Flat.Nullity G K.fiber := by
    intro x v hv a b
    rw [he,ricciSharp_null,LinearMap.mem_ker] at hv
    have hd : ricciTensor G x v v = 0 := by
      change ricciTensor G x v = 0 at hv
      rw [hv,zero_apply]
    apply inner_ext_at G x
    intro w
    have z := (hp x).rm_zero_of_ricci_zero x hd w a b
    rw [(Eternal.algebraic G x).pair_swap,paperRm,eq_inner_riem,neg_eq_zero] at z
    rw [G.symm x _ w,G.symm x 0 w,map_zero]
    exact z
  intro x v hv
  obtain ⟨X,hx,hpar,_⟩ := Flat.global_parallel (g := G) (K := K.fiber) inv curv
    (fun p q => (K.finrank_fiber p).trans (K.finrank_fiber q).symm)
    x v (by rwa [he])
  exact ⟨X,hx,hpar⟩

theorem RicciShrinker.parallel_direction [SimplyConnectedSpace M] (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) :
    ∃ X : SmoothField (𝓡 n) M, ParallelField G X ∧ ∃ x, X x ≠ 0 := by
  obtain ⟨x,v,hv,hr⟩ := h.null_direction hp hn
  have hk : v ∈ (ricciSharp G x).ker := by
    rw [ricciSharp_null,LinearMap.mem_ker]
    ext w
    exact hr w
  obtain ⟨X,hx,hs⟩ := extends_real_null h.equation hp x v hk
  exact ⟨X,hs,x,hx.symm ▸ hv⟩

end Paper
end AncientKRF
end
