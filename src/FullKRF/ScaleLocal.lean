import KRFFactor.Bishop
import FullKRF.ScaleVolume
import FullKRF.SpreadVolume

/-! # The two local volume comparisons in equation (2.3) -/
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
open Factor DifferentialGeometry.RicciFlow
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ball is defined using the earlier metric. Its measure can be
taken at either time, as in the proof of Theorem 2.10. -/
def Equation23 (F : AncientFlow (𝓡 n) M) (A κ : ℝ) (m : ℕ) : Prop :=
  ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ p : M,
    (∀ x ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t x ≤ 1/r^2) →
    let s := t-A*r^2
    let U := riemannianBallOf (F.S.metric s) p r
    U ⊆ riemannianBallOf (F.S.metric t) p r ∧
    ENNReal.ofReal (Real.exp (-A)*κ / unitVol m) * ENNReal.ofReal r^n ≤
      ENNReal.ofReal (Real.exp (-A)) * vol (F.S.metric s) p r ∧
    ENNReal.ofReal (Real.exp (-A)) * vol (F.S.metric s) p r ≤
      riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) U ∧
    riemannianVolumeMeasure (𝓡 n) M (F.S.metric t) U ≤ vol (F.S.metric t) p r

private theorem coefficient {D B : ℝ} (h : (n:ℝ)*D ≤ B) (hp : 1 ≤ B) :
    Real.sqrt (Real.exp (D*B)^n) ≤ Real.exp (B^2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ B by linarith)]

theorem equation23_of_metric [ConnectedSpace M] {D B : ℝ} {m : ℕ}
    (h : RealPropagation.Nonneg F) (hd : (n:ℝ)*D ≤ B) (hp : 1 ≤ B)
    (hm : ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ x, F.S.scalar t x ≤ 1/r^2 →
      ∀ v : TangentSpace (𝓡 n) x, (F.S.metric (t-B^2*r^2)).inner x v v ≤
      Real.exp (D*B) * (F.S.metric t).inner x v v)
    (hv : ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ p,
      ENNReal.ofReal (κ / unitVol m) * ENNReal.ofReal r^n ≤
        vol (F.S.metric (t-B^2*r^2)) p r) :
    Equation23 F (B^2) κ m := by
  intro t ht r hr p hs s U
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have ha : s ≤ t := sub_le_self _ (by positivity)
  have sub : U ⊆ riemannianBallOf (F.S.metric t) p r := by
    intro y hy
    have h₁ := riemannianEDistOf_antitone_of_ricci_nonnegative F.S F.onPast
      (a := s) (b := t) (fun _ hu => hu.2.trans ht) (fun _ hu => hu.2.trans_le ht)
      (by
        intro u hu z v
        rw [← metricRicciAt_apply_eq_ricciTensor]
        exact h u (hu.2.le.trans ht) z v) p y
    exact lt_of_le_of_lt (h₁ ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha) hy
  refine ⟨sub,?_,?_,MeasureTheory.measure_mono sub⟩
  · rw [mul_div_assoc,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
    exact mul_le_mul_right (hv t ht r hr p) _
  · have hu := riemannianVolumeMeasure_le_on (F.S.metric t) (F.S.metric s)
      (Metric.isOpen_riemannianBallOf (F.S.metric s) p r).measurableSet
      (Real.exp_pos (D*B)) (fun x hx => hm t ht r hr x (hs x (sub hx)))
    rw [finrank_euclideanSpace_fin] at hu
    have hc := ENNReal.ofReal_le_ofReal (coefficient hd hp)
    have he := hu.trans (mul_le_mul_left hc _)
    refine (mul_le_mul_right he (ENNReal.ofReal (Real.exp (-(B^2))))).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]

end Paper
end AncientKRF
end
