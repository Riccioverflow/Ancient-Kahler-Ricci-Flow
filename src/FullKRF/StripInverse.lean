import FullKRF.StripLift
import FullKRF.FactorIsometry

/-! # Composition of the pointed lifts is the identity on each inner strip -/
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
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}

variable {a : P.N.total P.m} {b : Q.N.total Q.m} {R W L : ℝ}

namespace StripLift

omit [T2Space M] [T2Space N] in
theorem left_inverse (T : StripLift C P Q a b R W L)
    (U : StripLift C.reverse Q P b a R W L)
    (hw : ∀ z w, P.N.d z w ≤ W) (hp : 0 ≤ W) (hr : 0 < R)
    (hl : L ≤ 2) (z : P.N.total P.m) (hz : dist z.2 a.2 < R) :
    U.F (T.F z) = z := by
  let S := 6*(W+R)
  have hrs : R ≤ S := by unfold S; linarith
  let A := P.strip a R
  let : SimplyConnectedSpace A := P.box_simply a.2 hr
  have ha : dist a.2 a.2 < R := by simpa using hr
  have him (x : A) : dist (T.F x.val).2 b.2 < S := by
    have hx := T.bound x.val a x.property ha
    rw [T.center] at hx
    apply ((Q.N.snd_le _ _).trans hx).trans_lt
    apply (mul_le_mul_of_nonneg_right hl (P.N.D_nonneg _ _)).trans_lt
    have h := P.strip_radius a hw (z := x.val) x.property
    rw [P.N.D_comm] at h
    unfold S
    linarith
  have hcont : Continuous (T.F ∘ (Subtype.val : A → _)) := by
    let i : A → P.strip a S := fun x => ⟨x.val,(show dist x.val.2 a.2 < R from x.property).trans_le hrs⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    exact T.continuous.comp hi
  let f : A → Q.strip b S := fun x => ⟨T.F x.val,him x⟩
  have hc : Continuous f := hcont.subtype_mk _
  have h := U.continuous.comp hc
  let a₀ : A := ⟨a,ha⟩
  have he : (U.F ∘ (Subtype.val : Q.strip b S → _) ∘ f) = (Subtype.val : A → _) := by
    apply P.cover.eq_of_comp_eq h continuous_subtype_val _ a₀
    · exact (congrArg U.F T.center).trans U.center
    refine funext fun x => ?_
    obtain ⟨hx,hf⟩ := T.compatible x.val
      ((show dist x.val.2 a.2 < R from x.property).trans_le hrs)
    obtain ⟨hy,hg⟩ := U.compatible (T.F x.val) (him x)
    have eq : (⟨Q.projection (T.F x.val),hy⟩ : C.V) =
        C.φ ⟨P.projection x.val,hx⟩ := Subtype.ext hf
    change P.projection (U.F (T.F x.val)) =
      (C.φ.symm ⟨Q.projection (T.F x.val),hy⟩).val at hg
    rw [eq,C.φ.symm_apply_apply] at hg
    exact hg
  exact congrFun he (⟨z,hz⟩ : A)

theorem pair (C : PointedComparison G x H y ε)
    (ha : P.projection a = x) (hb : Q.projection b = y)
    (hw : ∀ z w, P.N.d z w ≤ W) (hw' : ∀ z w, Q.N.d z w ≤ W)
    (hp : 0 ≤ W) (hr : 0 < R) (hε : W+6*(W+R) ≤ ε⁻¹-ε)
    (he : ∀ z : C.U, C.errorSq z ≤ ε^2) (hs : (n:ℝ)*ε ≤ 1/2) :
    Nonempty (RealFactor.StripPair P.N Q.N a b R (1+2*((n:ℝ)*ε))) := by
  have h₀ := C.positive
  have hl : 0 ≤ 1+2*((n:ℝ)*ε) := by positivity
  have hl' : 1+2*((n:ℝ)*ε) ≤ 2 := by linarith
  obtain ⟨h₁,h₂⟩ := C.stretches he hs
  obtain ⟨T⟩ := exists_lift ha hb hw hp hr hε hl h₁
  obtain ⟨U⟩ := exists_lift hb ha hw' hp hr hε hl h₂
  exact ⟨⟨T.F,U.F,T.center,U.center,T.bound,U.bound,
    T.left_inverse U hw hp hr hl',U.left_inverse T hw' hp hr hl'⟩⟩

end StripLift

end Paper
end AncientKRF
end
