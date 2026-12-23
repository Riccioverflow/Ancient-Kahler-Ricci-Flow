import KRFRank.SolitonRegular

/-! # Concentration on the critical set as the parameter decreases to zero -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

open TwoPlanes
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
variable {J : TangentJ I M}

variable [CompactSpace M]

variable {φ : ℝ → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem regular_part (hn : hamiltonNormalized g f 1) (hφ : ContDiff ℝ ∞ φ)
    {s : Set M} (hs : IsClosed s) (hx : ∀ x ∈ s, gradFun g f x = 0 → f x ∉ tsupport φ) :
    Tendsto (fun ε => ∫ x in s, localTerm φ ε g f x ∂μg g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hc : ContinuousOn (fun p : ℝ × M => localTerm φ p.1 g f p.2)
      (Icc 0 1 ×ˢ s) :=
    fun p hp => (localTerm_regular hn hφ p hp.1.1 (hx _ hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hs.isCompact).exists_bound_of_continuousOn hc
  have hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Icc (0 : ℝ) 1 :=
    mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (localTerm φ ε g f)
      ((μg g).restrict s) := by
    filter_upwards [hi] with ε hε
    have h : ContinuousOn (localTerm φ ε g f) s :=
      hc.comp (f := fun x : M => (ε,x)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ h => ⟨hε,h⟩)
    exact h.aestronglyMeasurable hs.measurableSet
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(μg g).restrict s,
      ‖localTerm φ ε g f x‖ ≤ C := by
    filter_upwards [hi] with ε hε
    filter_upwards [ae_restrict_mem hs.measurableSet] with x h
    exact hC (ε,x) ⟨hε,h⟩
  have hl : ∀ᵐ x ∂(μg g).restrict s, Tendsto (fun ε => localTerm φ ε g f x)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x h
    have hd : ContinuousAt (fun ε => localTerm φ ε g f x) 0 :=
      (localTerm_regular hn hφ (0,x) le_rfl (hx x h)).comp (f := fun t : ℝ => (t,x))
        (continuousAt_id.prodMk continuousAt_const)
    have he := hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [localTerm,zero_mul] using he
  simpa using
    (tendsto_integral_filter_of_dominated_convergence (F := fun ε => localTerm φ ε g f) (μ := (μg g).restrict s) (fun _ => C) hm hb (integrable_const C)
      (f := fun _ => (0 : ℝ)) hl)

theorem concentration (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (hb : ∀ x, BKAt g J x)
    (hφ : ContDiff ℝ ∞ φ) {u : Set M} (hu : IsOpen u)
    (hx : ∀ x, gradFun g f x = 0 → f x ∈ tsupport φ → x ∈ u) :
    Tendsto (fun ε => ∫ x in u, localTerm φ ε g f x ∂μg g) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, deriv (deriv φ) (f x) ∂μg g)) := by
  have hc := regular_part hn hφ hu.isClosed_compl (fun x h h₁ h₂ => h (hx x h₁ h₂))
  have ht := (tendsto_const_nhds (x := ∫ x, deriv (deriv φ) (f x) ∂μg g)).sub hc
  rw [sub_zero] at ht
  refine ht.congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨hi,he⟩ := localization hs hn hk hd hb hφ (show 0 < ε from hε)
    rw [← he,← integral_add_compl hu.measurableSet hi,add_sub_cancel_right]

/-- Away from critical values the pushforward of volume has vanishing second
distributional derivative. No finiteness assumption on the critical set is needed. -/
theorem regular_test (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (hb : ∀ x, BKAt g J x)
    (hφ : ContDiff ℝ ∞ φ) (hx : ∀ x, gradFun g f x = 0 → f x ∉ tsupport φ) :
    (∫ x, deriv (deriv φ) (f x) ∂μg g) = 0 := by
  have ht := concentration hs hn hk hd hb hφ isOpen_empty (fun x h h' => (hx x h h').elim)
  simp only [setIntegral_empty] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end AncientKRF.Soliton
end
