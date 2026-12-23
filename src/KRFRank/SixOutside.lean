import KRFRank.SixBalanced

/-! # Residue data outside the unique possible singular critical level -/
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
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

omit [SigmaCompactSpace M] in
theorem RankFourPoint.six_isolated (S : RankFourPoint H x a b) (hn : n = 6)
    (hy : gradFun G f y = 0) (he : f y ≠ f x) :
    Module.finrank ℝ (weightSpace G y 0) = 0 := by
  rcases H.nullity_at_six hn hy with h₀|⟨h₀,hy₁,hy₂⟩
  · exact h₀
  exact (he (H.large_unique hn.ge S.critical S.lower S.upper hy hy₁ hy₂ S.rank (by omega))).elim

omit [SigmaCompactSpace M] in
theorem RankFourPoint.six_outside (S : RankFourPoint H x a b) (hn : n = 6)
    (hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1)
    (hu : Real.cos (b*(2*Real.pi/|a|)) ≠ 1) :
    ∃ t, 0 < t ∧ 4*t < r ∧ (f x ≤ 3 - 2*t ∨ 3 + 2*t ≤ f x) ∧
      (f x-f p)^2 / coeff G p 3 = 64/r ∧ (f x-f q)^2 / coeff G q 3 = -(64/r) ∧
      ∀ y, gradFun G f y = 0 → f y ≠ f x → y ≠ p → y ≠ q →
        (f y = 3 - 2*t ∧ coeff G y 3 = -t^3) ∨ (f y = 3 + 2*t ∧ coeff G y 3 = t^3) := by
  obtain ⟨t,ht,hb⟩ := S.least_speed hn.ge hl hu
  obtain ⟨hw,hg⟩ := S.separated_gaps hn.ge hl hu ht
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := S.separate hn.ge hl hu
  have ha := S.pos
  have hd := S.neg
  have hr := H.pos
  have hn' : (n:ℝ) = 6 := by exact_mod_cast hn
  refine ⟨t,ht.1,hw,?_,?_,?_,?_⟩
  · rw [three_trace h S.critical S.pos S.neg S.spectrum,hn',S.plus,S.minus]
    push_cast
    rcases abs_choice (a+b) with e|e
    · exact .inl (by linarith only [e,hg])
    exact .inr (by linarith only [e,hg])
  · obtain ⟨v,hv,hv'⟩ := H.first
    have hc := h.weight_product (m := 2) hn
      (show Module.finrank ℝ (weightSpace G p (-b)) = 4 by omega)
      (unit_nonzero hv) hv' (by linarith only [ha,he])
    rw [show 3 = (2:ℕ)+1 by decide,hc,h₁,hn']
    field_simp [hd.ne]
    ring
  · obtain ⟨v,hv,hv'⟩ := H.last
    have hc := h.weight_product (m := 2) hn
      (show Module.finrank ℝ (weightSpace G q (-a)) = 4 by omega)
      (unit_nonzero hv) hv' (by linarith only [hd,he])
    rw [show 3 = (2:ℕ)+1 by decide,hc,← neg_sub (f q),h₂,hn']
    field_simp
    ring
  intro y hy hy' hp hq
  obtain ⟨hz,hz'⟩ := H.nullity_six hn
  have hy₁ := (H.range y).1.lt_of_ne (fun e =>
    hp (H.isolated_extreme (.inl fun z => (H.range z).1) hz e.symm))
  have hy₂ := (H.range y).2.lt_of_ne (fun e =>
    hq (H.isolated_extreme (.inr fun z => (H.range z).2) hz' e))
  obtain ⟨h₁,h₂,h₃⟩ := hb y hy hy₁ hy₂ hy'
  exact h.balanced_six hn hy ht.1 (S.six_isolated hn hy hy') h₁ h₂ h₃


end Soliton
end AncientKRF
end
