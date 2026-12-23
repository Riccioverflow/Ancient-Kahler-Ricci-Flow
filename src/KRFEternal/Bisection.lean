import KRFEternal.Fiber

/-!
# Algebraic Kähler identities and nonnegative bisectional curvature

The two varying slots in each identity are treated as a bilinear form.
At this stage J is a section defined pointwise. Smoothness and
parallelism of this section are separate questions.
-/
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
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

open LinearLimit
section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T : W → W → W → W → ℝ} (hT : IsAlgCurvForm T)

include hT in
theorem smul_two (a : ℝ) (x y z w : W) : T x (a • y) z w = a * T x y z w := by
  rw [hT.anti_first,hT.smul_left,hT.anti_first y x]
  ring

def firstPair (h : IsAlgCurvForm T) (z w : W) : Form W :=
  LinearMap.mk₂ ℝ (fun u v => T u v z w)
    (fun a b c => h.add_left a b c z w) (fun a b c => h.smul_left a b c z w)
    (fun a b c => h.add_two a b c z w) (fun a b c => smul_two h a b c z w)

def mixedPair (h : IsAlgCurvForm T) (x z : W) : Form W :=
  LinearMap.mk₂ ℝ (fun u v => T x u z v)
    (fun a b c => h.add_two x a b z c) (fun a b c => smul_two h a x b z c)
    (fun a b c => h.add_four x a z b c)
    (fun a b c => by rw [h.pair_swap, smul_two h, h.pair_swap z c]; rfl)

end

omit [NeZero n] in
theorem algebraic {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] [T2Space X] (g : SmoothRiemannianMetric (𝓡 n) X) (x : X) :
    IsAlgCurvForm (paperRm g x) := by
  have h : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  unfold paperRm
  simpa only [neg_one_mul] using h.smul (-1)

variable {B} (c : Seed B)

theorem tensor_limit (t : ℝ) (x : (space c).M) (u v w z : V c x) :
    Tendsto (fun i => pullTensor c (diag c i) t x u v w z)
      atTop (𝓝 (paperRm (metric c t) x u v w z)) := by
  obtain ⟨j,hj⟩ := covers t
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_)
    (((row c j).tensor t hj x u v w z).comp hf.tendsto_atTop)
  exact congrArg (fun k => pullTensor c k t x u v w z) (he i).symm

theorem invariant (t : ℝ) (x : (space c).M) (u v w z : V c x) :
    paperRm (metric c t) x (complex c x u) (complex c x v) w z =
    paperRm (metric c t) x u v w z := by
  let A : ℕ → Form (V c x) := fun i =>
    let D := dmap c i x
    (firstPair (algebraic ((B.term (index c i)).metric t) (compare c i x)) (D w) (D z)).compl₁₂ D D
  let G := firstPair (algebraic (metric c t) x) w z
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (tensor_limit c t x a b w z).mono_left cofinal
  apply tendsto_nhds_unique (moving_form (g := A) (G := G) ha (complex_limit c x u) (complex_limit c x v))
  refine (ha u v).congr' (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, good_times c t] with i hi h
  let T := paperRm ((B.term (index c i)).metric t) (compare c i x)
  let D := dmap c i x
  change T (D u) (D v) (D w) (D z) =
    T (dmap c i x (pulledJ c i x u)) (dmap c i x (pulledJ c i x v)) (D w) (D z)
  rw [hi,hi]
  exact ((h.1.identities _).invariant _ _ _ _).symm

theorem identities (t : ℝ) (x : (space c).M) :
    KahlerIdentities (paperRm (metric c t) x) (complex c x) := by
  have h := algebraic (metric c t) x
  exact ⟨square c x,h.add_left,h.anti_first,h.pair_swap,h.bianchi,invariant c t x⟩

theorem bk (t : ℝ) (x : (space c).M) : BKAt (metric c t) (complex c) x := by
  apply (complexBK_iff (identities c t x)).mpr
  intro u v
  let A : ℕ → Form (V c x) := fun i =>
    let D := dmap c i x
    (mixedPair (algebraic ((B.term (index c i)).metric t) (compare c i x)) (D u) (D v)).compl₁₂ D D
  let G := mixedPair (algebraic (metric c t) x) u v
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (tensor_limit c t x u a v b).mono_left cofinal
  refine ge_of_tendsto (moving_form (g := A) (G := G) ha (complex_limit c x u) (complex_limit c x v))
    (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, good_times c t] with i hi h
  let T := paperRm ((B.term (index c i)).metric t) (compare c i x)
  change 0 ≤ T (dmap c i x u) (dmap c i x (pulledJ c i x u))
    (dmap c i x v) (dmap c i x (pulledJ c i x v))
  rw [hi,hi]
  exact (complexBK_iff (h.1.identities _)).mp (h.2 _) _ _

end Eternal
end AncientKRF
