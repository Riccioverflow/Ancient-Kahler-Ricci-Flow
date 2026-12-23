import FullKRF.RealParallel
import KRFProduct.Split

/-! # Unit parallel directions and the isometric line splitting -/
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
open Product CovariantDerivative
variable [SimplyConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem RicciShrinker.unit_of_null (h : RicciShrinker G f)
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
  obtain ⟨X,ex,hX⟩ := extends_real_null h.equation hp x w mw
  have pa : ParallelOn G univ X :=
    ⟨fun y _ => X.contMDiff y,fun y _ => hX y⟩
  refine ⟨X,?_,fun _ => hX,fun _ _ _ => rfl⟩
  intro y
  rw [pa.inner_eq pa isOpen_univ isPreconnected_univ (mem_univ y) (mem_univ x),ex,hw]

theorem RicciShrinker.unit_direction (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) :
    ∃ X : SmoothField (𝓡 n) M, CommonUnit (fun _ => G) X := by
  obtain ⟨x,v,hv,hr⟩ := h.null_direction hp hn
  exact h.unit_of_null hp hv hr

attribute [local instance] LineSplit.topology LineSplit.charted LineSplit.smooth
  LineSplit.t2 LineSplit.sigma LineSplit.simply

theorem RicciShrinker.pos_of_compact [CompactSpace M] (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (x : M) (v : TangentSpace (𝓡 n) x)
    (hv : v ≠ 0) : 0 < ricciTensor G x v v := by
  have hr : RealPropagation.RicNonneg G x := (hp x).ricci x
  have hl := hr v
  rw [metricRicciAt_apply_eq_ricciTensor] at hl
  apply lt_of_le_of_ne hl
  intro he
  have hz (w : TangentSpace (𝓡 n) x) : ricciTensor G x v w = 0 := by
    have hh := hr.cauchy v w
    rw [← he,zero_mul] at hh
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  obtain ⟨X,hu⟩ := h.unit_of_null hp hv hz
  have hn : n ≠ 0 := by
    rintro rfl
    exact hv (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  obtain ⟨S⟩ := split_line hu (fun _ => h.complete) (m := n - 1)
    (by rw [finrank_euclideanSpace_fin]; omega)
  let q : M → ℝ := Prod.snd ∘ S.F.symm
  have hq : Continuous q := continuous_snd.comp S.F.symm.continuous
  have hs : Function.Surjective q := by
    intro r
    obtain ⟨z⟩ := (inferInstance : Nonempty S.N)
    exact ⟨S.F (z,r),by simp [q]⟩
  have hc := isCompact_range hq
  rw [hs.range_eq] at hc
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp hc)

theorem RicciShrinker.line_factor (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M)
    {d : ℕ} (hd : n = d + 1) :
    ∃ X : SmoothField (𝓡 n) M, Nonempty (LineSplit (fun _ => G) X d) := by
  obtain ⟨X,hu⟩ := h.unit_direction hp hn
  exact ⟨X,split_line hu (fun _ => h.complete) (finrank_euclideanSpace_fin.trans hd)⟩

end Paper
end AncientKRF
end
