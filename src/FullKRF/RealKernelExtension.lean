import FullKRF.PicRicKernelInvariant

/-! # Ricci-null vectors extend to global parallel fields on weak PIC2 slices -/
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
open Isotropic.Deform Isotropic.Deform.Jacobi
variable [SimplyConnectedSpace M] [NeZero n]

theorem extends_kernel_of_invariant (hp : ∀ x, PIC2 (paperRm G x))
    (hc : RiemannianMetricComplete G) (ht : ParallelNull G)
    (hi : IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection G)
      (fun y => (ricciSharp G y).ker)) : ExtendsNullVectors G := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let k := Module.finrank ℝ (ricciSharp G p).ker
  have hker (x : M) : Module.finrank ℝ (ricciSharp G x).ker = k :=
    kernel_dim hp hc ht x p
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

theorem WeakPIC2.extends_kernel (h : WeakPIC2 F) (ht : t < 0) :
    ExtendsNullVectors (F.S.metric t) := by
  have hp : ParallelNull (F.S.metric t) := by
    intro γ hγ b hb
    exact flow_parallel_null h ht hγ hb
  exact extends_kernel_of_invariant (h t ht.le) (F.complete t ht.le) hp (flow_invariant_kernel h ht)

omit [SigmaCompactSpace M] [NeZero n] in
theorem unit_of_kernel (h : ExtendsNullVectors G) {x : M} {v : TangentSpace (𝓡 n) x}
    (hv : v ≠ 0) (hk : v ∈ (ricciSharp G x).ker) :
    ∃ X : SmoothField (𝓡 n) M, CommonUnit (fun _ => G) X := by
  let a := G.inner x v v
  have ha : 0 < a := G.pos x v hv
  let w := (Real.sqrt a)⁻¹ • v
  have hw : G.inner x w w = 1 := by
    unfold w
    rw [map_smul,map_smul,smul_apply]
    change (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1
    rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  have mw : w ∈ (ricciSharp G x).ker := Submodule.smul_mem _ _ hk
  obtain ⟨X,ex,hX⟩ := h x w mw
  have pa : ParallelOn G univ X :=
    ⟨fun y _ => X.contMDiff y,fun y _ => hX y⟩
  refine ⟨X,?_,fun _ => hX,fun _ _ _ => rfl⟩
  intro y
  rw [pa.inner_eq pa isOpen_univ isPreconnected_univ (mem_univ y) (mem_univ x),ex,hw]

theorem WeakPIC2.unit_of_null (h : WeakPIC2 F) (ht : t < 0)
    {x : M} {v : TangentSpace (𝓡 n) x}
    (hv : v ≠ 0) (hz : ricciTensor (F.S.metric t) x v v ≤ 0) :
    ∃ X : SmoothField (𝓡 n) M, CommonUnit (fun _ => F.S.metric t) X := by
  have hr := (h t ht.le x).ricci x v
  rw [metricRicciAt_apply_eq_ricciTensor] at hr
  exact unit_of_kernel (h.extends_kernel ht) hv ((mem_kernel_iff (h t ht.le x) v).mpr (hz.antisymm hr))

end Paper
end AncientKRF
end
