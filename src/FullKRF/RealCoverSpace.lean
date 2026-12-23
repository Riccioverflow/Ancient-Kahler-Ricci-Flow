import FullKRF.RealFlowCover
import FullKRF.RealSimply

/-! # The compact and simply connected cases of the real flow model -/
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

theorem proper_of_finite_quotient {D X Γ : Type*} [TopologicalSpace D]
    [TopologicalSpace X] [Group Γ] [MulAction Γ D] [Finite Γ] {p : D → X}
    (h : IsQuotientCoveringMap p Γ) : IsProperMap p := by
  let : ContinuousConstSMul Γ D := h.toContinuousConstSMul
  have hq := h.toIsQuotientMap
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,?_,?_⟩
  · intro s hsc
    apply hq.isCoinducing.isClosed_preimage.mp
    have he : p ⁻¹' (p '' s) = ⋃ a : Γ, (fun x : D => a • x) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨a,ha⟩ := h.apply_eq_iff_mem_orbit.mp he
        change a • x = y at ha
        exact mem_iUnion.mpr ⟨a,show a • x ∈ s by rwa [ha]⟩
      · intro hx
        obtain ⟨a,ha⟩ := mem_iUnion.mp hx
        exact ⟨a • x,ha,h.apply_eq_iff_mem_orbit.mpr ⟨a,rfl⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun a => hsc.preimage (continuous_const_smul a)
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    apply Set.Finite.isCompact
    apply (Set.finite_range fun a : Γ => a • x).subset
    intro z hz
    exact h.apply_eq_iff_mem_orbit.mp (show p z = p x from hz)

namespace RealFlowCover
variable (P : RealFlowCover F)

theorem proper : IsProperMap P.projection := by
  let := P.finite
  exact proper_of_finite_quotient P.quotient_map

theorem compact_iff : CompactSpace M ↔ P.m = 0 := by
  constructor
  · intro hc
    let : CompactSpace (P.N.X × EuclideanSpace ℝ (Fin P.m)) :=
      ⟨P.proper.isCompact_preimage isCompact_univ⟩
    by_contra hn
    let : NeZero P.m := ⟨hn⟩
    let q : P.N.X × EuclideanSpace ℝ (Fin P.m) → EuclideanSpace ℝ (Fin P.m) := Prod.snd
    have hs : Function.Surjective q := by
      obtain ⟨p⟩ := (inferInstance : Nonempty P.N.X)
      exact fun v => ⟨(p,v),rfl⟩
    have hk := isCompact_range (show Continuous q from continuous_snd)
    rw [hs.range_eq] at hk
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace
      (EuclideanSpace ℝ (Fin P.m)))) (isCompact_univ_iff.mp hk)
  · intro hm
    let : Subsingleton (EuclideanSpace ℝ (Fin P.m)) := by rw [hm]; infer_instance
    let : CompactSpace (EuclideanSpace ℝ (Fin P.m)) := ⟨Set.Subsingleton.isCompact
      (fun _ _ _ _ => Subsingleton.elim _ _)⟩
    have hk := isCompact_range P.cover.continuous
    rw [P.surj.range_eq] at hk
    exact isCompact_univ_iff.mp hk

theorem trivial_cover [SimplyConnectedSpace M] :
    ∃ e : (P.N.X × EuclideanSpace ℝ (Fin P.m)) ≃ₘ⟮(𝓡 P.k).prod (𝓡 P.m),𝓡 n⟯ M,
      (∀ x, e x = P.projection x) ∧
      ∀ t ≤ (0:ℝ), ∀ x v w, (pullbackMetricCross (F.S.metric t) e).inner x v w =
        P.N.g.inner x.1 v.1 w.1 - 2*t * ricciTensor P.N.g x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))).inner x.2 v.2 w.2 := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  let : SimplyConnectedSpace (P.N.X × EuclideanSpace ℝ (Fin P.m)) := P.simply
  let e := P.cover.diffeomorphSc P.localD
  have he : ⇑e = P.projection := P.cover.coe_diffeomorph_sc _
  refine ⟨e,congrFun he,?_⟩
  intro t ht x v w
  rw [← P.evolution t ht x v w,pullbackMetricCross_inner,localPullMetric_inner,he]

end RealFlowCover

end Paper
end AncientKRF
end
