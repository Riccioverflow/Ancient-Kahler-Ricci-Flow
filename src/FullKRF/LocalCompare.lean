import FullKRF.RightContact
import FullKRF.LocalCore
import KRFRadial.Metric

/-! # Distance control from endpoint scalar bounds on incomplete flows -/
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
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
variable {D a r : ℝ} {p x y : M}


namespace UnitFlow
variable [ConnectedSpace M] (h : UnitFlow S J p D κ)
include h

/-- Compare with an increasing function of backward time. The scalar bound
is needed only at possible contact times and only near the two endpoints. -/
theorem compare (hn : 2 ≤ n) {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ D) (hlu : l ≤ u)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l u))
    (hi : capDist S p (-l) y < f l)
    (hc : ∀ z ∈ Ioo l u, ∃ r w : ℝ, 0 < r ∧ 2*r ≤ f z ∧ f z < 1/2 ∧
      HasDerivAt f w z ∧ 16*(n:ℝ)/r < w ∧
      ∀ x, capDist S p (-z) x ≤ f z + r → S.scalar (-z) x ≤ 8/r^2) :
    capDist S p (-u) y ≤ f u := by
  have hcont : ContinuousOn (fun z => capDist S p (-z) y) (Icc l u) := by
    exact (h.toLocalKahler.continuous h.compactOne).comp'
      (f := fun z : ℝ => (-z,y)) (continuous_neg.prodMk continuous_const).continuousOn
      (fun _ hz => ⟨⟨neg_le_neg (hz.2.trans hu),neg_nonpos.mpr (hl.trans hz.1)⟩,trivial⟩)
  apply right_contact hlu hcont hf hi
  intro z hz he
  change capDist S p (-z) y = f z at he
  obtain ⟨r,w,hr,hlong,hf',hw,hcost,hR⟩ := hc z hz
  have ht : -z ∈ Ioo (-D) 0 :=
    ⟨neg_lt_neg (hz.2.trans_le hu),neg_neg_of_pos (hl.trans_lt hz.1)⟩
  have ht' := Ioo_subset_Icc_self ht
  have hne : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have heq := cap_eq (he.trans_lt hf')
  have hr_bound : 8/r^2 ≤ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)):ℝ)-1)*(8/r^2) := by
    rw [finrank_euclideanSpace_fin]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hRc (x : M) (v : TangentSpace (𝓡 n) x)
      (hx : riemannianEDistOf (S.metric (-z)) p x < ENNReal.ofReal r ∨
        riemannianEDistOf (S.metric (-z)) y x < ENNReal.ofReal r) :
      ricciTensor (S.metric (-z)) x v v ≤
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)):ℝ)-1)*(8/r^2)*
          (S.metric (-z)).inner x v v := by
    apply (Radial.ricci_diag (h.kahler _ ht') x (h.bk _ ht' x) v).trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
    refine (hR x ?_).trans hr_bound
    rcases hx with h₁ | h₂
    · exact (cap_le hr.le (show x ∈ riemannianClosedBallOf (S.metric (-z)) p r from
        h₁.le)).trans (by linarith)
    · exact (cap_step (he.trans_lt hf') hr.le h₂.le).trans (by rw [he])
  have hs := compact_upper_support S h.solves (T := 0) (tau := z) (K := 8/r^2)
    (by rw [zero_sub]; exact ht) hr p y
  simp only [zero_sub] at hs
  obtain ⟨φ,d,hφ,hup,hder,hb⟩ := hs (h.toLocalKahler.compact h.compactOne ht')
    (by rw [← heq,he]; linarith) (by rw [← heq,he]; exact hlong) hRc
  refine ⟨φ,d,w,hφ.trans heq.symm,?_,hder,hw,hb.trans_lt ?_⟩
  · filter_upwards [hup] with s hs'
    exact (ENNReal.toReal_mono (riemannianEDistOf_ne_top (S.metric (-s)) p y)
      (min_le_left _ (ENNReal.ofReal (1/2)))).trans hs'
  · rw [finrank_euclideanSpace_fin]
    apply lt_of_le_of_lt _ hcost
    field_simp
    linarith

end UnitFlow

end Paper
end AncientKRF
end
