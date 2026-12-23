import KRFRank.NewtonIntegral

/-! # Vanishing of the regular test moment on a compact strict shrinker -/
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

omit [ConnectedSpace M] in
theorem StrictShrinker.regular_moment (h : StrictShrinker G J f)
    (hm : n = 2*m) (hP : ContDiff ℝ ∞ P)
    (hz : ∀ x, gradFun G f x = 0 → P =ᶠ[𝓝 (f x)] 0) :
    testMoment G f m P = 0 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2*m := by
    rw [finrank_euclideanSpace_fin,hm]
  have he : (fun x => iteratedDeriv m P (f x)) = term G f (iteratedDeriv m P) 0 := by
    funext x
    have hr : response G f 0 x = gradSq G f x := rfl
    rw [term,multiplier,hr,zero_add,pow_one]
    by_cases hx : gradFun G f x = 0
    · have hh : P =ᶠ[𝓝 (f x)] fun _ => 0 := hz x hx
      rw [hh.iteratedDeriv_eq]
      simp
    have hg : gradSq G f x ≠ 0 := (G.pos x (gradFun G f x) hx).ne'
    rw [mul_assoc,inv_mul_cancel₀ hg,mul_one]
  unfold testMoment
  rw [he]
  exact integral_term_zero h.kahler h.positive h.soliton hd hP hz 0 m (zero_add m)

theorem FastSlice.nontrivial {h : StrictShrinker G J f} (H : FastSlice h p q r) :
    (action h.kahler f (2*Real.pi/r) : M → M) ≠ id := by
  intro hA
  obtain ⟨m,d,e,hL⟩ := H.two_levels hA
  obtain ⟨P,hP,hz,hpos⟩ := hL.regular_test h.soliton h.normalized H.gap
  exact hpos.ne' (h.regular_moment hL.dim hP hz)

end Soliton
end AncientKRF
end
