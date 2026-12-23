import FullKRF.RicNonneg
import FullKRF.RealRicci
import FullKRF.TerminalBound

/-! # Detecting scalar positivity under weak PIC₂ -/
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
section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {T : V → V → V → V → ℝ}

private theorem zero_section (ha : IsAlgCurvForm T)
    (hp : ∀ v w, 0 ≤ T v w v w) {ι : Type*} (e : Module.Basis ι ℝ V)
    (v : V) (he : ∀ i, T (e i) v (e i) v = 0) (w : V) : T w v w v = 0 := by
  let L : V →ₗ[ℝ] ℝ := {
    toFun := fun z => T z v w v
    map_add' := fun _ _ => ha.add_left _ _ _ _ _
    map_smul' := fun _ _ => ha.smul_left _ _ _ _ _ }
  have h : L = 0 := by
    apply e.ext
    intro i
    have q (a : ℝ) : 0 ≤ T w v w v * (a*a) + 2*T (e i) v w v * a + 0 := by
      have hr := hp (a • w + e i) v
      rw [ha.add_left,ha.smul_left,ha.add_three,ha.add_three,
        ha.pair_swap w v (a • w) v,ha.pair_swap (e i) v (a • w) v,
        ha.smul_left,ha.smul_left,he i,ha.pair_swap w v (e i) v] at hr
      linarith only [hr]
    have hd := discrim_le_zero q
    unfold discrim at hd
    change T (e i) v w v = 0
    nlinarith only [hd]
  change L w = 0
  rw [h]
  rfl

end Algebra

omit [SigmaCompactSpace M] in
theorem PIC2.scalar_positive (x : M) (h : PIC2 (paperRm G x))
    (hne : metricRm04At G x ≠ 0) : 0 < metricScalarAt G x := by
  have ha := Eternal.algebraic G x
  have hr : RealPropagation.RicNonneg G x := h.ricci x
  by_contra! h0
  apply hne
  obtain ⟨e,_,he,_,_,_⟩ := hr.eigenframe
  have hz (v : TangentSpace (𝓡 n) x) : metricRicciAt G x (vec2 v v) = 0 := by
    refine le_antisymm ?_ (hr v)
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact (hr.diag v).trans (mul_nonpos_of_nonpos_of_nonneg h0 (metric_inner_self_nonneg _ _ _))
  have ht (v w : TangentSpace (𝓡 n) x) : paperRm G x v w v w = 0 := by
    apply zero_section ha (h.plane ha) e w _ v
    intro i
    have hsum := (sectional_trace G x w e he).trans (hz w)
    have hdiag := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => h.plane ha w (e j))).mp hsum i (Finset.mem_univ _)
    rw [ha.anti_first,ha.anti_last w (e i) (e i) w,hdiag,neg_zero,neg_zero]
  ext z
  have eq : z = vec4 (I := 𝓡 n) (z 0) (z 1) (z 2) (z 3) := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  exact neg_eq_zero.mp (ha.zero_of_diag ht _ _ _ _)

theorem WeakPIC2.nonneg (h : WeakPIC2 F) : RealPropagation.Nonneg F :=
  fun r hr x => (h r hr x).ricci x

theorem WeakPIC2.positive_before (h : WeakPIC2 F) (hn : Nonflat F) :
    ∃ b < 0, ∃ x, 0 < F.S.scalar b x := by
  obtain ⟨a,ha,x,hx⟩ := hn
  have hp : 0 < F.S.scalar a x := (h a ha x).scalar_positive x hx
  rcases ha.eq_or_lt with rfl|ha
  · have hlt : ∀ᶠ r : ℝ in 𝓝[<] 0, r < 0 := self_mem_nhdsWithin
    obtain ⟨b,hb,hb'⟩ := (hlt.and
      ((scalar_left F x).eventually (lt_mem_nhds hp))).exists
    exact ⟨b,hb,x,hb'⟩
  exact ⟨a,ha,x,hp⟩

end Paper
end AncientKRF
end
