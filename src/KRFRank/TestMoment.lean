import KRFRank.LevelVolume
import KRFRank.TrimBound

/-! # The signed moment detected by the two endpoint multiplicities -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


section
omit [ConnectedSpace M]
variable {σ a b : ℝ} {k l : ℕ}


def testMoment (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (m : ℕ) (P : ℝ → ℝ) :=
  ∫ x, iteratedDeriv m P (f x) ∂μg g

theorem test_integrable (G : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯)
    (m : ℕ) {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    Integrable (fun x => iteratedDeriv m P (f x)) (μg G) :=
  int_of_cont G ((hP.continuous_iteratedDeriv m (by simp)).comp f.contMDiff.continuous)

theorem testMoment_sub (G : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯)
    (m : ℕ) {P Q : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) :
    testMoment G f m (P-Q) = testMoment G f m P - testMoment G f m Q := by
  have he (x) := iteratedDeriv_sub (n := m)
    ((hP.of_le (by simp)).contDiffAt (x := f x)) ((hQ.of_le (by simp)).contDiffAt (x := f x))
  unfold testMoment
  simp_rw [he]
  exact integral_sub (test_integrable G f m hP) (test_integrable G f m hQ)

end
theorem TwoLevels.positive_test (h : TwoLevels G f m d e r p q)
    (hs : gradientRicciSoliton G f 1) (hn : hamiltonNormalized G f 1)
    (hgap : f p < f q) :
    0 < testMoment G f m (endPoly (f p) (f q) e (m+1-e)) := by
  let l := m+1-e
  have hel := h.right.2
  have he : e + l = m+1 := by unfold l; omega
  have hld : l ≤ d := by unfold l; have := h.sum; omega
  have hle : (l:ℝ) ≤ d := by exact_mod_cast hld
  have h₀ := first_moment_pos hs hn ⟨p,q,hgap.ne⟩
  have heq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)/2 = m := by
    rw [finrank_euclideanSpace_fin,h.dim,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [heq] at h₀
  let C := (m.factorial:ℝ)*((e:ℝ)+l)
  have hC : 0 < C := by
    have := h.right.1
    unfold C
    positivity
  have hi : Integrable (fun x => f x - (m:ℝ)) (μg G) :=
    int_of_cont G (f.contMDiff.continuous.sub continuous_const)
  have ht := mul_pos hC h₀
  rw [← integral_const_mul] at ht
  apply ht.trans_le
  apply integral_mono (hi.const_mul C) (test_integrable G f m (endPoly_smooth _ _ _ _))
  intro x
  change C * (f x - m) ≤ iteratedDeriv m (endPoly (f p) (f q) e l) (f x)
  rw [endPoly_top _ _ _ _ _ _ he,h.lower,h.upper]
  have hw := h.speed.1
  unfold C
  linear_combination (2*(m.factorial:ℝ)*(e:ℝ)*r) * hle

end Soliton
end AncientKRF
end
