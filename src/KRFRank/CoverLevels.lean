import KRFRank.FiniteMoment
import KRFRank.RootsDerivative

/-! # Counting roots with the required multiplicities at critical levels -/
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


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

def CoversLevels (G : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯)
    (m : ℕ) (L : List ℝ) : Prop :=
  ∀ x, gradFun G f x = 0 → ∃ z : ℕ, z < m ∧
    (∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) ≤ 2*z) ∧
    SmoothRoot (rootsProduct L) (f x) (z+1)

theorem FastSlice.roots_sum (H : FastSlice h p q r) (hm : n = 2*m)
    (hL : CoversLevels G f m L) (hl : L.length = m+1) :
    ((m:ℝ)+1)*m < L.sum := by
  have h₀ := first_moment_pos h.soliton h.normalized ⟨p,q,H.gap.ne⟩
  have heq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)/2 = m := by
    rw [finrank_euclideanSpace_fin,hm,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [heq] at h₀
  let C := (m.factorial:ℝ)*((m:ℝ)+1)
  have hC : 0 < C := by unfold C; positivity
  have hi : Integrable (fun x => f x - (m:ℝ)) (μg G) :=
    int_of_cont G (f.contMDiff.continuous.sub continuous_const)
  have ht := mul_pos hC h₀
  rw [← integral_const_mul] at ht
  have he := H.finite_moment hm (rootsProduct_smooth L) hL
  by_contra! hu
  apply ht.not_ge
  rw [← he]
  apply integral_mono (hi.const_mul C) (test_integrable G f m (rootsProduct_smooth L))
  intro x
  change C * (f x - m) ≤ iteratedDeriv m (rootsProduct L) (f x)
  rw [rootsProduct_near_top L m hl]
  unfold C
  linarith only [mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ m.factorial by positivity)]

theorem FastSlice.roots_count (H : FastSlice h p q r) (hm : n = 2*m)
    (hL : CoversLevels G f m L) : m+1 ≤ L.length := by
  by_contra! hl
  let k := m+1-L.length
  let a := -(1+|L.sum|)
  let T := List.replicate k a
  have hc : CoversLevels G f m (L ++ T) := by
    intro x hx
    obtain ⟨z,hz,hr,hp⟩ := hL x hx
    refine ⟨z,hz,hr,?_⟩
    rw [show rootsProduct (L ++ T) = _ from funext (rootsProduct_append L T)]
    exact hp.mul (rootsProduct_smooth T)
  have hs := H.roots_sum hm hc (by simp only [T,List.length_append,List.length_replicate,k]; omega)
  unfold T at hs
  rw [List.sum_append,List.sum_replicate,nsmul_eq_mul] at hs
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have ha : a < 0 := by unfold a; exact neg_neg_of_pos (by positivity)
  have hu := mul_le_mul_of_nonpos_right hk ha.le
  unfold a at hs hu
  linarith only [hs,hu,le_abs_self L.sum,show (0:ℝ) ≤ ((m:ℝ)+1)*m by positivity]


end Soliton
end AncientKRF
end
