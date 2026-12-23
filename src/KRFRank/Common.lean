import KRFRank.Forward
import KRFFlat.Ricci

/-! # Simultaneous null fields on a simply connected ancient flow -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {J : TangentJ I M} {κ : ℝ}
variable [SigmaCompactSpace M]


variable {F : AncientFlow I M}


/-- Index the closed half-line by ℝ. No evolution equation is asserted on positive times. -/
def AncientFlow.pastFamily (F : AncientFlow I M) : SolutionFamily (I := I) (M := M) where
  metric t := F.S.metric (min t 0)

omit [I.Boundaryless] in
theorem AncientFlow.past_metric (F : AncientFlow I M) {t : ℝ} (ht : t ≤ 0) :
    F.pastFamily.metric t = F.S.metric t := by
  change F.S.metric (min t 0) = _
  rw [min_eq_left ht]

variable [SimplyConnectedSpace M] [NeZero (Module.finrank ℝ E)]

theorem AncientFlow.KappaSolution.common_kernel (h : F.KappaSolution J κ) :
    CommonKernel F.pastFamily := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  obtain ⟨rank_le,par⟩ := AncientFlow.past_rank h.kahler h.bk
  have exts (a : ℝ) (ha : a < 0) : ExtendsNullVectors (F.S.metric a) :=
    (par a ha).extends_null (h.kahler a ha.le)
  have fixed (t : ℝ) (ht : t ≤ 0) (x : M) :
      (ricciSharp (F.S.metric t) x).ker = (ricciSharp (F.S.metric 0) x).ker := by
    rcases ht.eq_or_lt with rfl|lt
    · rfl
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      obtain ⟨X,rfl,P⟩ := exts t lt x v hv
      exact h.null_later lt.le le_rfl X P x
    · have ma := (ricciSharp (F.S.metric t) x).toLinearMap.finrank_range_add_finrank_ker
      have mb := (ricciSharp (F.S.metric 0) x).toLinearMap.finrank_range_add_finrank_ker
      have l := rank_le lt.le le_rfl x x
      unfold ricciRank at l
      omega
  have eq (a b : ℝ) (x : M) :
      (ricciSharp (F.pastFamily.metric a) x).ker = (ricciSharp (F.pastFamily.metric b) x).ker :=
    (fixed _ (min_le_right a 0) x).trans (fixed _ (min_le_right b 0) x).symm
  refine ⟨eq,?_,?_⟩
  · intro a b x y
    have ma := (ricciSharp (F.pastFamily.metric a) x).toLinearMap.finrank_range_add_finrank_ker
    have mb := (ricciSharp (F.pastFamily.metric b) x).toLinearMap.finrank_range_add_finrank_ker
    have m := congrArg (fun K : Submodule ℝ (TangentSpace I x) => Module.finrank ℝ K) (eq a b x)
    have e : ricciRank (F.pastFamily.metric b) x = ricciRank (F.pastFamily.metric b) y :=
      le_antisymm (rank_le le_rfl (min_le_right b 0) x y)
        (rank_le le_rfl (min_le_right b 0) y x)
    rw [← e]
    unfold ricciRank
    omega
  · intro a x v
    rw [eq a (-1) x,F.past_metric (show (-1:ℝ) ≤ 0 by norm_num)]
    constructor
    · intro hv
      obtain ⟨X,e,P⟩ := exts (-1) (by norm_num) x v hv
      refine ⟨X,e,fun b => ?_⟩
      rcases le_or_gt (-1:ℝ) (min b 0) with hab|hba
      · exact h.parallel_later hab (min_le_right b 0) X P
      · have he := (fixed (-1) (by norm_num) x).trans (fixed _ (min_le_right b 0) x).symm
        obtain ⟨Y,d,Q⟩ := exts _ (by linarith : min b 0 < 0) x v (he ▸ hv)
        have same := P.unique (h.parallel_later hba.le (by norm_num) Y Q) (e.trans d.symm)
        exact same.symm ▸ Q
    · rintro ⟨X,rfl,P⟩
      have p := P (-1)
      rw [F.past_metric (show (-1:ℝ) ≤ 0 by norm_num)] at p
      exact h.null_later le_rfl (by norm_num) X p x

theorem AncientFlow.KappaSolution.fixed_pairing (h : F.KappaSolution J κ) (t : ℝ)
    (x : M) (v : TangentSpace I x) (hv : v ∈ (ricciSharp (F.pastFamily.metric 0) x).ker)
    (w : TangentSpace I x) :
    (F.pastFamily.metric t).inner x v w = (F.pastFamily.metric 0).inner x v w := by
  let f := fun s => (F.S.metric s).inner x v w
  have hd (s : ℝ) (hs : s ∈ Iic (0:ℝ)) : HasDerivWithinAt f 0 (Iic 0) s := by
    apply (F.equation s hs x v w).congr_deriv
    have mem : v ∈ (ricciSharp (F.S.metric s) x).ker := by
      rw [← F.past_metric hs,← h.common_kernel.fixed 0 s x]
      exact hv
    have eq : ricciSharp (F.S.metric s) x v = 0 := mem
    rw [metricRicciAt_apply_eq_ricciTensor,← inner_ricciSharp,eq,map_zero]
    simp
  rw [F.past_metric (le_refl (0:ℝ))]
  refine (convex_Iic (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hd s hs).differentiableWithinAt) ?_
    (mem_Iic.mpr (min_le_right t 0)) Set.self_mem_Iic
  intro s hs
  rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic _ s hs)]
  simp

end AncientKRF
end
