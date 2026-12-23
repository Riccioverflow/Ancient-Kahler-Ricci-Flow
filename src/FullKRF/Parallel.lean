import FullKRF.Fiber
import KRFParallel.Kahler
import KRFEternal.Bisection

/-! # Parallelism, the Kähler condition and bisectional curvature on each limit slice -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
open LinearLimit
open AncientKRF.Parallel
variable (c : Extract B)

theorem local_pullbacks {t : ℝ} (ht : t ≤ 0) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G (c.S.metric t) (c.S.metric t) ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        IsKahler ((B.flow (c.index i)).S.metric t) J ∧
        ∃ U : Set c.P.M, IsOpen U ∧ K ⊆ U ∧
          U ⊆ c.maps.source (c.ψ i) ∧
          IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (c.map i) U ∧
          (∀ x ∈ U, ∀ v w, (G i).inner x v w =
            ((B.flow (c.index i)).S.metric t).inner (c.map i x)
              (dmap c i x v) (dmap c i x w)) ∧
          (∀ x ∈ U, ∀ v, dmap c i x (pulledJ c i x v) =
            J (c.map i x) (dmap c i x v)) := by
  obtain ⟨G,hG,he⟩ := c.smooth_slice ht
  refine ⟨G,hG,?_⟩
  intro K hK
  obtain ⟨N,hN⟩ := c.maps.source_subset hK
  filter_upwards [he K hK,good_times c ht,eventually_ge_atTop N] with i hi hk hN'
  obtain ⟨U,hU,hKU,hp⟩ := hi
  have hm := hN _ (hN'.trans (c.strict.id_le i))
  let V := U ∩ c.maps.source (c.ψ i)
  have hd : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (c.map i) V := by
    rintro ⟨x,hx⟩
    let D : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M M ∞ := c.maps.partialDiffeomorph (c.ψ i)
    exact PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      D hx.2
  refine ⟨hk.1,V,hU.inter (c.maps.source_open _),Set.subset_inter hKU hm,
    Set.inter_subset_right,hd,fun x hx => hp x hx.1,?_⟩
  intro x hx v
  have hb : Function.Bijective (dmap c i x) :=
    ((hd ⟨x,hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  unfold pulledJ
  rw [dite_eq_left hb]
  exact (LinearEquiv.ofBijective (dmap c i x) hb).apply_symm_apply _

theorem pulled_parallel {t : ℝ} (ht : t ≤ 0) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G (c.S.metric t) (c.S.metric t) ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        ∀ x ∈ K, ParallelAt (G i) (pulledJ c i) x := by
  obtain ⟨G,hG,hp⟩ := local_pullbacks c ht
  refine ⟨G,hG,?_⟩
  intro K hK
  filter_upwards [hp K hK] with i hi x hx
  obtain ⟨hk,U,ho,hs,hd,_,hm,hj⟩ := hi
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M M ∞ :=
    c.maps.partialDiffeomorph (c.ψ i)
  exact parallel_pullback (D := D) (J := J) (g := G i) (K := pulledJ c i)
    (h := (B.flow (c.index i)).S.metric t) ho hd hm hk hj (hs hx)

theorem complex_parallel {t : ℝ} (ht : t ≤ 0) (x : c.P.M) :
    ParallelAt (c.S.metric t) (complex c) x := by
  obtain ⟨G,hG,hp⟩ := pulled_parallel c ht
  exact stable (K := pulledJ c) (J := complex c) LinearLimit.cofinal hG (complex_limit c)
    (fun K hK => (hp K hK).filter_mono LinearLimit.cofinal) x

theorem kahler {t : ℝ} (ht : t ≤ 0) : IsKahler (c.S.metric t) (complex c) where
  square := square c
  orthogonal := orthogonal c ht
  smooth Y hY x := (complex_parallel c ht x Y (Eventually.of_forall hY)).1
  parallel Y hY x := (complex_parallel c ht x Y (Eventually.of_forall hY)).2

theorem bk {t : ℝ} (ht : t ≤ 0) (x : c.P.M) : BKAt (c.S.metric t) (complex c) x := by
  apply (complexBK_iff ((c.kahler ht).identities x)).mpr
  intro u v
  let A : ℕ → Form (Tg c x) := fun i =>
    let D := dmap c i x
    (Eternal.mixedPair (Eternal.algebraic ((B.flow (c.index i)).S.metric t) (c.map i x)) (D u) (D v)).compl₁₂ D D
  let G := Eternal.mixedPair (Eternal.algebraic (c.S.metric t) x) u v
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (tensor_limit c ht x u a v b).mono_left cofinal
  refine ge_of_tendsto (moving_form (g := A) (G := G) ha (complex_limit c x u) (complex_limit c x v))
    (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, good_times c ht] with i hi h
  let T := paperRm ((B.flow (c.index i)).S.metric t) (c.map i x)
  change 0 ≤ T (dmap c i x u) (dmap c i x (pulledJ c i x u))
    (dmap c i x v) (dmap c i x (pulledJ c i x v))
  rw [hi,hi]
  exact (complexBK_iff (h.1.identities _)).mp (h.2 _) _ _

end Extract

end Paper
end AncientKRF
end
