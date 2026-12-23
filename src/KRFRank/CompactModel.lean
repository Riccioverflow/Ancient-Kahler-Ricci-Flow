import KRFRank.PlaneLimit

/-! # A rank criterion for compactness of the entire positive Ricci factor -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere

variable {d : ℕ} {c : ℝ}

open DifferentialGeometry.Topology.Covering

/-- The compact part of the global product has dimension d. Hermitian symmetry
of that part is a separate conclusion, not included in this predicate. -/
def CompactModel (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (κ : ℝ) (d : ℕ) : Prop :=
  SimplyConnectedSpace M ∧ ∃ (k : ℕ) (a : ℝ) (A : RicciFactor.{u} d a),
    n = d + 2*k ∧ a = κ / 4^k ∧ CompactSpace A.N ∧ Product.Models A k F J

omit [ConnectedSpace M] in
theorem CompactModel.uniform (h : CompactModel F J κ d) :
    ∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ hT : 0 < T, ∀ x,
      LowerPlane ((F.dilate hT).metric 0) x d a := by
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := h
  exact lower_of_compact_model hm

/-- A single limit preserving the rank suffices. Conversely the compact model
prevents any loss of rank for any choice of diverging scales and center. -/
theorem Blowdown.compact_model_iff (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (hu : Tendsto T atTop atTop)
    {t : ℝ} (ht' : t ≤ 0) (y : M) (x : P.M) :
    CompactModel F J κ (ricciRank (F.S.metric t) y) ↔
      ricciRank P.metric x = ricciRank (F.S.metric t) y := by
  obtain ⟨d,r,hd,hr,_,_,_,hl,hc⟩ := h.rank_alternative hs
  rw [hd x,hr t ht' y]
  constructor
  · intro hm
    obtain ⟨a,ha,hL⟩ := hm.uniform
    have hp := h.plane_limit ha ((hu.eventually hL).mono fun i hi => hi (ht i) p)
    have hr' := hp.rank (by positivity)
    rw [hd] at hr'
    exact le_antisymm hl hr'
  · intro he
    exact (hc.resolve_right (by omega)).2

omit [ConnectedSpace M] in
theorem rank_zero_of_euclidean (h : ComplexEuclidean F J p) {t : ℝ} (ht : t ≤ 0) :
    ricciRank (F.S.metric t) p = 0 := by
  obtain ⟨m,_,e,he,_,hg⟩ := h
  rw [← he]
  let D := e.mfderivToContinuousLinearEquiv (by decide) 0
  have hzero : (ricciSharp (F.S.metric t) (e 0)).toLinearMap = 0 := by
    apply LinearMap.ext
    intro v
    apply inner_ext_at (F.S.metric t) (e 0)
    intro w
    change (F.S.metric t).inner (e 0) (ricciSharp (F.S.metric t) (e 0) v) w =
      (F.S.metric t).inner (e 0) 0 w
    rw [inner_ricciSharp,map_zero ((F.S.metric t).inner (e 0)),zero_apply]
    obtain ⟨a,rfl⟩ := D.surjective v
    obtain ⟨b,rfl⟩ := D.surjective w
    have hric := ricciTensor_pullbackCross (F.S.metric t) e 0 a b
    rw [hg t ht,euclideanMetric_ricciTensor] at hric
    exact hric.symm
  exact Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr hzero)

theorem compact_model_zero (hs : F.KappaSolution J κ) {t : ℝ} (ht : t ≤ 0) (x : M)
    (hr : ricciRank (F.S.metric t) x = 0) : CompactModel F J κ 0 := by
  let : Inhabited M := ⟨x⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,a,A,hd,_,ha,hr',hm⟩ := hs.cover_model
  have hz := (hr' t ht x).symm.trans hr
  subst d
  let : Subsingleton A.N := Whole.point (𝓡 0) A.N (by simp)
  let : CompactSpace A.N := isCompact_univ_iff.mp Set.finite_univ.isCompact
  obtain ⟨hsc,hdown⟩ := hs.descend_compact_factor A hm
  exact ⟨hsc,k,a,A,hd,ha,inferInstance,hdown⟩

/-- An arbitrary unbounded set of times at one point suffices to obtain the
compact model. The reverse implication holds uniformly in space and time. -/
theorem compact_model_iff_planes (hs : F.KappaSolution J κ) (p : M)
    {t : ℝ} (ht' : t ≤ 0) (y : M) :
    CompactModel F J κ (ricciRank (F.S.metric t) y) ↔
      ∃ a > (0:ℝ), ∃ᶠ T in atTop, ∃ hT : 0 < T,
        LowerPlane ((F.dilate hT).metric 0) p (ricciRank (F.S.metric t) y) a := by
  constructor
  · intro hm
    obtain ⟨a,ha,h⟩ := hm.uniform
    refine ⟨a,ha,Eventually.frequently ?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T h' hT
    exact ⟨hT,h' hT p⟩
  rintro ⟨a,ha,hf⟩
  choose T hT ht hl using fun i : ℕ => frequently_atTop.mp hf (i:ℝ)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono hT tendsto_natCast_atTop_atTop
  rcases flat_or_blowdown hs p ht hu with he | ⟨P,B,u,V,h⟩
  · have hz := rank_zero_of_euclidean (he y) ht'
    rw [hz]
    exact compact_model_zero hs ht' y hz
  apply (h.compact_model_iff hs hu ht' y P.basepoint).mpr
  have hp := h.plane_limit ha (Eventually.of_forall hl)
  obtain ⟨_,_,hd,hr,_,_,_,hle,_⟩ := h.rank_alternative hs
  exact le_antisymm (by rw [hd,hr _ ht']; exact hle) (hp.rank (by positivity))

end Backward
end AncientKRF
end
