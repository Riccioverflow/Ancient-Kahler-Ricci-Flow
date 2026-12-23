import KRFRank.OtherTriple

/-! # The strict deficit in the linear moment forces another directed saddle -/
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
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}
variable {D : SixSpectrum H P Q σ a b c d}
variable [SigmaCompactSpace M] {S : Finset M}
variable {U : UpperPair D x}
variable {V : OtherTriple U y}

omit [SigmaCompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem OtherTriple.deficit (V : OtherTriple U y) :
    (3-f y)/coeff G y 3 < 2*(-d+a+(c-d))/(-d*a*(c-d)) := by
  rw [D.axis.term V.critical V.weights]
  have hd := D.bounds.2.2.1
  have ha := D.left
  have hl := sub_pos.mpr D.mid
  have he := sub_pos.mpr U.order
  have ht := U.speeds.2.1.trans U.order
  rw [show c-d = -(b-a) by linarith only [D.inner,D.outer],
    show d-a = -(a-d) by ring]
  have hh : 0 < 2*(a-(b-a))/(d*(b-a)*(a-d)) := by
    have h' := sub_pos.mpr ht
    positivity
  have eq : 2*(-d+a+ -(b-a))/(-d*a* -(b-a)) -
      2*(-a+(b-a)+ -(a-d))/(-a*(b-a)* -(a-d)) =
      2*(a-(b-a))/(d*(b-a)*(a-d)) := by
    field_simp
    ring
  rw [← eq] at hh
  exact sub_pos.mp hh

theorem OtherTriple.positive_point (V : OtherTriple U y) :
    ∃ z, DirectedSaddle D.axis z d ∧ 0 < (3-f z)/coeff G z 3 := by
  classical
  obtain ⟨T,hT,he⟩ := U.middle.residual
  have hy := (hT y).mpr ⟨V.critical,V.saddle.high,V.saddle.side.ne,V.different⟩
  have hh : 0 < ∑ z ∈ T.erase y, (3-f z)/coeff G z 3 := by
    rw [← Finset.add_sum_erase T _ hy] at he
    have hv := V.deficit.trans_eq he.symm
    linarith only [hv]
  by_contra! hn
  apply hh.not_ge
  refine Finset.sum_nonpos fun z hz => ?_
  obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨hz,hp,hq,hx⟩ := (hT z).mp hz
  rcases V.remaining hz hp hq hx hzy with ⟨t,Z⟩|Z
  · exact (Z.negative H D.axis.dim hz).le
  exact hn z Z


end Soliton
end AncientKRF
end
