import KRFRank.NewtonTest

/-! # At every critical point a nonzero speed is strictly below the largest one -/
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


open Rectangles
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable [CompactSpace M] [NeZero n] {h : StrictShrinker G J f} {p q : M} {r : ℝ}

theorem Soliton.FastSlice.slower (H : FastSlice h p q r)
    {x : M} (hx : gradFun G f x = 0) :
    ∃ (a : ℝ) (v : TangentSpace I₁ x), G.inner x v v = 1 ∧ Weight G x v a ∧ 0 < |a| ∧ |a| < r := by
  let : NeZero (Module.finrank ℝ Eu) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  by_contra! hn
  apply H.nontrivial
  let t := 2*Real.pi/r
  let A := action h.kahler f t
  have hr := Rigid.of_norm A.contMDiff (g := G)
    (fun y v => action_isometry h.kahler h.soliton t y v v)
  obtain ⟨e,d,he,hd⟩ := weight_basis h.kahler h.positive x
  have hl (i) : d i = 0 ∨ |d i| = r := by
    have hu : G.inner x (e i) (e i) = 1 := (he i i).trans (ite_eq_left rfl)
    by_cases hi : d i = 0
    · exact Or.inl hi
    exact Or.inr (le_antisymm (H.bound x _ _ (unit_nonzero hu) (hd i))
      (hn (d i) (e i) hu (hd i) (abs_pos.mpr hi)))
  have hd' : mfderiv I₁ I₁ A x = mfderiv I₁ I₁ (@id M) x := by
    rw [mfderiv_id]
    have hh (i) : (mfderiv I₁ I₁ A x (e i) : Eu) = (e i : Eu) := by
      have ha := angle_at_period H.pos (hl i)
      unfold A t
      rw [(hd i).linearization h.kahler h.soliton hx,ha.1,ha.2,one_smul,zero_smul,add_zero]
    apply ContinuousLinearMap.ext
    intro z
    change (mfderiv I₁ I₁ A x z : Eu) = (z : Eu)
    conv_lhs => arg 2; rw [← e.sum_repr z]
    simp only [map_sum,map_smul,hh]
    exact e.sum_repr z
  exact funext fun y => Rectangles.rigid_open isOpen_univ isPreconnected_univ (mem_univ x)
    (fun y _ => hr y) (fun y _ => Rigid.refl G y) (action_fixed h.kahler hx t) hd' (mem_univ y)

end AncientKRF
end
