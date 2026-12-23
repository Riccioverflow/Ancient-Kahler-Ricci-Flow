import KRFRank.CombinedLimit
import KRFRank.IsolatedMajorant

/-! # Localization at isolated critical points with roots on the other levels -/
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
variable {P : ℝ → ℝ} [NeZero n]

theorem FastSlice.localized_moment {h : StrictShrinker G J f} (H : FastSlice h p q r)
    (hm : n = 2*m) (hP : ContDiff ℝ ∞ P)
    (S : Finset M)
    (hS : ∀ x ∈ S, gradFun G f x = 0 ∧ Module.finrank ℝ (weightSpace G x 0) = 0)
    (hz : ∀ x, gradFun G f x = 0 →
      (x ∈ S ∧ ∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) = 0) ∨
      ∃ z : ℕ, z < m ∧
        (∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) ≤ 2*z) ∧
        SmoothRoot P (f x) (z+1)) :
    testMoment G f m P = (-2)^m * m.factorial *
      (Localization.mass n m * ∑ x ∈ S, P (f x) / coeff G x m) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2*m := by
    rw [finrank_euclideanSpace_fin,hm]
  have hb (y) (v : TangentSpace (𝓡 n) y) (b) (hv : v ≠ 0) (hw : Weight G y v b) :
      |b| < 1 := (H.bound y v b hv hw).trans_lt (H.small.trans (by norm_num))
  refine integral_residue h.kahler h.positive h.soliton hd hP ?_ ?_
  · intro k i hi hk
    have hp := smooth_deriv_iter hP i
    refine majorant_limit (fun _ hε => residue_integrable hp hε k) ?_
    intro x
    by_cases hx : gradFun G f x = 0
    · rcases hz x hx with ⟨_,hr⟩|⟨z,hz',hr,hz''⟩
      · exact isolated_majorant h.kahler h.positive h.soliton hb hd hk hr hp
      exact critical_majorant h.kahler h.positive h.soliton hb hx hd hi hz' hr hz''
    exact regular_majorant hp hx k
  have hn (x) (hx : x ∈ S) (v) (hv : Weight G x v 0) : v = 0 := by
    have he := weight_mem.mpr hv
    rw [Submodule.finrank_eq_zero.mp (hS x hx).2] at he
    exact he
  obtain ⟨U,hU,hsub,_,hu⟩ := Localization.finite_contribution h.soliton hm h.kahler h.positive
    hP S (fun x hx => ⟨(hS x hx).1, hn x hx⟩) (W := univ) (fun _ _ => univ_mem)
  have hi (ε) (he : 0 < ε) : Integrable (Newton.residue G f P m ε) (μg G) :=
    residue_integrable hP he m
  have hl (x) (hu : x ∉ U) : MajorizedAt (μg G) (Newton.residue G f P m) x := by
    by_cases hx : gradFun G f x = 0
    · rcases hz x hx with ⟨hs,_⟩|⟨z,hz',hr,hz''⟩
      · exact (hu (hsub hs)).elim
      simpa using critical_majorant h.kahler h.positive h.soliton hb hx hd
        (Nat.add_zero m) hz' hr hz''
    exact regular_majorant hP hx m
  have ht := hu.add (majorant_compl hU hi hl)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_add_compl hU.measurableSet (hi ε hε)

end Soliton
end AncientKRF
end
