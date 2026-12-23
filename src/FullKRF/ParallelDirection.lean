import FullKRF.ParallelKernel
import FullKRF.RealUnit
import FullKRF.RealFlatModel
import KRFRank.ParallelPositive
import KRFRank.ParallelScalar

/-! # Noncompact parallel curvature and nonnegative complex sectional curvature yield a line -/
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

open Symmetry TwoPlanes Product CovariantDerivative
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

omit [SigmaCompactSpace M] in
theorem parallel_ricci (hs : ParallelCurvature G) : metricNabla0S G (metricRicci G) = 0 := by
  apply DFunLike.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  change metricNabla0S G (metricRicci G) x v = 0
  have he : v = vec3 (I := 𝓡 n) (v 0) (v 1) (v 2) := by funext i; fin_cases i <;> rfl
  rw [he]
  change dRic G x _ _ _ = 0
  obtain ⟨e,h⟩ := exists_orthonormal_basis G x
  rw [dRic_frame e h]
  exact Finset.sum_eq_zero fun _ _ => by rw [dRm,hs,zero_apply]

omit [SigmaCompactSpace M] in
theorem extends_parallel_null [SimplyConnectedSpace M] (hs : ParallelCurvature G)
    (hp : ∀ x, PIC2 (paperRm G x)) : ExtendsNullVectors G := by
  obtain ⟨hr,hi⟩ := parallel_ricci_kernel (parallel_ricci hs) (fun x => (hp x).ricci x)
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

variable [SimplyConnectedSpace M]

omit [SigmaCompactSpace M] in
theorem unit_of_parallel_null (h : ParallelCurvature G)
    (hp : ∀ x, PIC2 (paperRm G x)) {x : M} {v : TangentSpace (𝓡 n) x}
    (hv : v ≠ 0) (hr : ∀ w, ricciTensor G x v w = 0) :
    ∃ X : SmoothField (𝓡 n) M, CommonUnit (fun _ => G) X := by
  have hk : v ∈ (ricciSharp G x).ker := by
    rw [ricciSharp_null,LinearMap.mem_ker]
    ext w
    exact hr w
  let a := G.inner x v v
  have ha : 0 < a := G.pos x v hv
  let w := (Real.sqrt a)⁻¹ • v
  have hw : G.inner x w w = 1 := by
    unfold w
    rw [map_smul,map_smul,smul_apply]
    change (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1
    rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  have mw : w ∈ (ricciSharp G x).ker := Submodule.smul_mem _ _ hk
  obtain ⟨X,ex,hX⟩ := extends_parallel_null h hp x w mw
  have pa : ParallelOn G univ X :=
    ⟨fun y _ => X.contMDiff y,fun y _ => hX y⟩
  refine ⟨X,?_,fun _ => hX,fun _ _ _ => rfl⟩
  intro y
  rw [pa.inner_eq pa isOpen_univ isPreconnected_univ (mem_univ y) (mem_univ x),ex,hw]

theorem unit_of_parallel_noncompact (h : ParallelCurvature G) (hc : RiemannianMetricComplete G)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) :
    ∃ X : SmoothField (𝓡 n) M, CommonUnit (fun _ => G) X := by
  have hn' : n ≠ 0 := by
    intro he
    let : Subsingleton M := singleton_of_dim_zero he
    exact hn inferInstance
  let : NeZero n := ⟨hn'⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  by_cases hpos : ∀ v : TangentSpace (𝓡 n) x, v ≠ 0 → 0 < ricciTensor G x v v
  · exfalso
    apply hn
    apply h.radial.compact hc _ x hpos
    by_contra! hd
    obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    have hz := FlatModel.ricci_zero (g := G)
      (metricRm04At_eq_zero_of_finrank_le_one G (by rw [finrank_euclideanSpace_fin]; omega)) x v v
    rw [metricRicciAt_apply_eq_ricciTensor] at hz
    exact (hpos v hv).ne' hz
  push Not at hpos
  obtain ⟨v,hv,hz⟩ := hpos
  apply unit_of_parallel_null h hp hv
  intro w
  have hr : RealPropagation.RicNonneg G x := (hp x).ricci x
  have he := hr v
  rw [metricRicciAt_apply_eq_ricciTensor] at he
  have hh := hr.cauchy v w
  rw [hz.antisymm he,zero_mul] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

end Paper
end AncientKRF
end
