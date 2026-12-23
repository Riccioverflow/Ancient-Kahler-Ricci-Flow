import FullKRF.LeafHomology

/-! # Lemma 3.6 with an explicit threshold depending only on m and a -/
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

variable {m : ℕ} {a ε R S : ℝ}

theorem max_factor_scalar {ι : Type*} [Fintype ι] (s : ι → ℝ) (j : ι)
    (hn : Fintype.card ι ≤ m) (hp : ∀ i, 0 ≤ s i) (hu : ∑ i, s i = 1)
    (hmax : ∀ i, s i ≤ s j) : 1/(m:ℝ) ≤ s j ∧ s j ≤ 1 := by
  have hm : (0:ℝ) < m := by
    let : Nonempty ι := ⟨j⟩
    exact_mod_cast Fintype.card_pos.trans_le hn
  refine ⟨(div_le_iff₀ hm).mpr ?_,le_trans ?_ hu.le⟩
  · calc
      1 = ∑ i, s i := hu.symm
      _ ≤ ∑ _i : ι, s j := Finset.sum_le_sum fun i _ => hmax i
      _ = s j * Fintype.card ι := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
      _ ≤ s j * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (hp j)
  · exact Finset.single_le_sum (s := Finset.univ) (f := s) (fun i _ => hp i) (Finset.mem_univ j)

def tubeThreshold (m : ℕ) (a : ℝ) : ℝ :=
  min 1 (12 * (1 + leafDiameter m (1/m) + leafDiameter m a))⁻¹

theorem tubeThreshold_pos (m : ℕ) (a : ℝ) : 0 < tubeThreshold m a := by
  have h₁ := leafDiameter_nonneg m (1/m)
  have h₂ := leafDiameter_nonneg m a
  unfold tubeThreshold
  positivity

theorem tube_margins (he : 0 < ε) (hs : ε ≤ tubeThreshold m a) :
    leafDiameter m (1/m) + ε⁻¹ / 4 < ε⁻¹ / 3 ∧
    ε⁻¹ / 3 + leafDiameter m a < ε⁻¹ / 2 ∧
    leafDiameter m (1/m) + ε⁻¹ / 2 < ε⁻¹ - ε := by
  have h₁ := leafDiameter_nonneg m (1/m)
  have h₂ := leafDiameter_nonneg m a
  obtain ⟨hle,hs'⟩ := le_min_iff.mp hs
  have h := one_div_le_one_div_of_le he hs'
  rw [one_div ε,one_div (_⁻¹),inv_inv] at h
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

omit [T2Space M] [SigmaCompactSpace M]
variable {A B : LeafProduct G}

theorem LeafProduct.Einstein.maximal_small (h : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) :
    A.Small (leafDiameter m (1/m)) := by
  have hd := h.upper
  have hn := h.lower
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact h.small (by positivity) hS

/-- A and B are the product decompositions associated to the maximal
factor and to the chosen factor. They need not agree. -/
theorem lemma_3_6 (ha : 0 < a) (he : 0 < ε) (hs : ε ≤ tubeThreshold m a)
    (hA : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) (hB : B.Einstein m R) (hR : a ≤ R)
    (p : M) {q z : M} (hq : q ∈ A.tube p (ε⁻¹ / 4)) (hz : z ∈ A.tube p (ε⁻¹ / 4)) :
    B.Homologous q z (A.tube p (ε⁻¹ / 2)) := by
  obtain ⟨h₁,h₂,_⟩ := tube_margins he hs
  have hi : A.tube p (ε⁻¹ / 4) ⊆ riemannianBallOf G p (ε⁻¹ / 3) :=
    A.tube_subset_ball (hA.maximal_small hS) (leafDiameter_nonneg _ _) (by positivity) h₁
  exact B.leaves_in_ball (hB.small ha hR) (leafDiameter_nonneg _ _) (by positivity) h₂
    (A.ball_subset_tube p _) (hi hq) (hi hz)

theorem model_tube_inner (he : 0 < ε) (hs : ε ≤ tubeThreshold m a)
    (hA : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) (p : M) :
    A.tube p (ε⁻¹ / 2) ⊆ riemannianBallOf G p (ε⁻¹ - ε) :=
  A.tube_subset_ball (hA.maximal_small hS) (leafDiameter_nonneg _ _) (by positivity)
    (tube_margins he hs).2.2

end Paper
end AncientKRF
end
