import KRFBackward.Fiber

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train F J κ)

open LinearLimit
open Eternal (smul_two firstPair mixedPair algebraic)
variable {B} (c : Seed B)

theorem tensor_limit (t : ℝ) (ht : t < 1) (x : (space c).M) (u v w z : V c x) :
    Tendsto (fun i => pullTensor c (diag c i) t x u v w z)
      atTop (𝓝 (paperRm (metric c t) x u v w z)) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_)
    (((row c j).tensor t hj x u v w z).comp hf.tendsto_atTop)
  exact congrArg (fun k => pullTensor c k t x u v w z) (he i).symm

theorem invariant (t : ℝ) (ht : t < 1) (x : (space c).M) (u v w z : V c x) :
    paperRm (metric c t) x (complex c x u) (complex c x v) w z =
    paperRm (metric c t) x u v w z := by
  let A : ℕ → Form (V c x) := fun i =>
    let D := dmap c i x
    (firstPair (algebraic ((B.term (index c i)).metric t) (compare c i x)) (D w) (D z)).compl₁₂ D D
  let G := firstPair (algebraic (metric c t) x) w z
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (tensor_limit c t ht x a b w z).mono_left cofinal
  apply tendsto_nhds_unique (moving_form (g := A) (G := G) ha (complex_limit c x u) (complex_limit c x v))
  refine (ha u v).congr' (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, good_times c t ht] with i hi h
  let T := paperRm ((B.term (index c i)).metric t) (compare c i x)
  let D := dmap c i x
  change T (D u) (D v) (D w) (D z) =
    T (dmap c i x (pulledJ c i x u)) (dmap c i x (pulledJ c i x v)) (D w) (D z)
  rw [hi,hi]
  exact ((h.1.identities _).invariant _ _ _ _).symm

theorem identities (t : ℝ) (ht : t < 1) (x : (space c).M) :
    KahlerIdentities (paperRm (metric c t) x) (complex c x) := by
  have h := algebraic (metric c t) x
  exact ⟨square c x,h.add_left,h.anti_first,h.pair_swap,h.bianchi,invariant c t ht x⟩

theorem bk (t : ℝ) (ht : t < 1) (x : (space c).M) : BKAt (metric c t) (complex c) x := by
  apply (complexBK_iff (identities c t ht x)).mpr
  intro u v
  let A : ℕ → Form (V c x) := fun i =>
    let D := dmap c i x
    (mixedPair (algebraic ((B.term (index c i)).metric t) (compare c i x)) (D u) (D v)).compl₁₂ D D
  let G := mixedPair (algebraic (metric c t) x) u v
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (tensor_limit c t ht x u a v b).mono_left cofinal
  refine ge_of_tendsto (moving_form (g := A) (G := G) ha (complex_limit c x u) (complex_limit c x v))
    (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, good_times c t ht] with i hi h
  let T := paperRm ((B.term (index c i)).metric t) (compare c i x)
  change 0 ≤ T (dmap c i x u) (dmap c i x (pulledJ c i x u))
    (dmap c i x v) (dmap c i x (pulledJ c i x v))
  rw [hi,hi]
  exact (complexBK_iff (h.1.identities _)).mp (h.2 _) _ _

end Backward
end AncientKRF
