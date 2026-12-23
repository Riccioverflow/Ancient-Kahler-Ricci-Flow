import FullKRF.RealFactorDiameter

/-! # Diameter bounds for the Einstein factors following Definition 3.4 -/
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

open DifferentialGeometry.Geometry.Comparison.BonnetMyers
variable {m k : ℕ} {a R : ℝ}

/-- A common bound in terms of ambient complex dimension and a positive
lower bound for the scalar curvature of a compact factor. -/
def leafDiameter (m : ℕ) (a : ℝ) : ℝ := 2*m * Real.sqrt (1/a) * Real.pi

theorem leafDiameter_nonneg (m : ℕ) (a : ℝ) : 0 ≤ leafDiameter m a := by
  unfold leafDiameter
  positivity

theorem leafDiameter_maximal (m : ℕ) :
    leafDiameter m (1/m) = 2*m * Real.sqrt m * Real.pi := by
  simp [leafDiameter]

omit [SigmaCompactSpace M] in
theorem einstein_diameter [CompactSpace M] [ConnectedSpace M] (hd : 2 ≤ n) (hr : 0 < R)
    (he : ∀ x (v : TangentSpace (𝓡 n) x), ricciTensor G x v v = R/n * G.inner x v v)
    (x y : M) :
    riemannianEDistOf G x y ≤ ENNReal.ofReal (Real.sqrt (n*((n:ℝ)-1)/R) * Real.pi) := by
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hd
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hd)
  have hp := sub_pos.mpr hn'
  have hn0 : (0:ℝ) < n := by linarith
  let K := (n*((n:ℝ)-1)/R)⁻¹
  have hk : 0 < K := by unfold K; positivity
  have hb : RicciBoundedBelow G
      (((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)):ℝ)-1) * K) := by
    intro p v
    rw [he,finrank_euclideanSpace_fin]
    apply le_of_eq
    unfold K
    field_simp
  have hq : Real.sqrt (n*((n:ℝ)-1)/R) * Real.pi = Real.pi / Real.sqrt K := by
    unfold K
    rw [Real.sqrt_inv,div_inv_eq_mul,mul_comm]
  rw [hq]
  exact bonnet_myers_pairwise_edist_le_of_complete_metric G
    (RiemannianMetricComplete.of_compact _) hn hk hb x y

omit [SigmaCompactSpace M] in
theorem leaf_diameter [CompactSpace M] [ConnectedSpace M] (hd : 2 ≤ n) (hm : n ≤ 2*m)
    (ha : 0 < a) (hr : a ≤ R)
    (he : ∀ x (v : TangentSpace (𝓡 n) x), ricciTensor G x v v = R/n * G.inner x v v)
    (x y : M) : riemannianEDistOf G x y ≤ ENNReal.ofReal (leafDiameter m a) := by
  apply (einstein_diameter hd (ha.trans_le hr) he x y).trans
  apply ENNReal.ofReal_le_ofReal
  unfold leafDiameter
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  have hn : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2*m),← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [← div_eq_mul_one_div]
  apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn')) ha hr)
  apply div_le_div_of_nonneg_right _ ha.le
  rw [sq]
  exact mul_le_mul hn (by linarith) (by linarith) (by positivity)

end Paper
end AncientKRF
end
