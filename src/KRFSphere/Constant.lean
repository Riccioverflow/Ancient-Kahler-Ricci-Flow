import KRFSphere.StrongMax

/-! # Every Busemann function is constant on the embedded sphere -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry
namespace AncientKRF.Sphere.Ray
open Geometry Geometry.Metric.TensorInner.Tangent Geometry.Comparison
open Geometry.Exponential.Intrinsic.Geodesic Calculus Dolbeault

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}
open scoped NNReal



variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [CompactSpace Y]
  {U : TangentJ 𝓘(ℝ,D) Y} {f : Y → M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,D)
local notation "I₀" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem constant (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hbk : ∀ x, BKAt g J x)
    {a : ℝ≥0 → M} (ha : Isometry a)
    (C : TwoCharts U) (hf : ComplexEmbedding (D := D) J f) (y y' : Y) :
    Busemann.Ray.busemann a (f y) = Busemann.Ray.busemann a (f y') := by
  let : PreconnectedSpace Y := C.e.surjective.denseRange.preconnectedSpace C.e.continuous
  let φ := Busemann.Ray.busemann a
  have hφ : Continuous φ := (Busemann.Ray.lipschitzWith_busemann ha).continuous
  let R := φ ∘ f
  have hR : Continuous R := hφ.comp hf.embedding.continuous
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Y).Nonempty from ⟨y,mem_univ y⟩) hR.continuousOn
  let S := {y | R y = R x}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨b,z,hb,he⟩ : ∃ (b : ℂ → Y) (z : ℂ), (∀ w, IsLocalDiffeomorphAt I₀ I₂ ∞ b w) ∧
        b z = y := by
      obtain ⟨q,rfl⟩ := C.e.surjective y
      induction q using OnePoint.rec with
      | coe q => exact ⟨C.a,q,C.da,C.coe q⟩
      | infty => exact ⟨C.b,0,C.db,C.pole⟩
    subst y
    have hu : ∀ w, ComplexAt (D := ℂ) J (f ∘ b) w := by
      intro w
      have ha := hf.complex (b w)
      have hd := (hb w).contMDiffAt
      have h := mfderiv_comp w (ha.regular.mdifferentiableAt (by decide))
        (hd.mdifferentiableAt (by decide))
      let L := (hb w).mfderivToContinuousLinearEquiv (by decide)
      refine ⟨ha.regular.comp w (hd.of_le (by decide)),?_,?_⟩
      · rw [h]
        exact ha.injective.comp L.injective
      intro v
      obtain ⟨a,ha'⟩ := ha.invariant (L v)
      obtain ⟨s,hs⟩ := L.surjective a
      refine ⟨s,?_⟩
      rw [h]
      exact (congrArg (mfderiv I₂ I₁ f (b w)) hs).trans ha'
    have hm (w : ℂ) : φ ((f ∘ b) w) ≤ φ ((f ∘ b) z) :=
      (show R (b w) ≤ R x from hx (mem_univ _)).trans_eq (Eq.symm hy)
    have hh := const_near_max hk hu hφ (subharmonic hn hk hbk ha hu) hm
    let D' := (hb z).localInverse
    have hd : Tendsto D' (𝓝 (b z)) (𝓝 z) := by
      have h₁ := (hb z).contMDiffAt_localInverse.continuousAt
      rw [ContinuousAt,(hb z).localInverse_left_inv (hb z).localInverse_mem_target] at h₁
      exact h₁
    filter_upwards [hd.eventually hh,D'.open_source.mem_nhds (hb z).localInverse_mem_source] with t ht ht'
    change R (b (D' t)) = R (b z) at ht
    rw [(hb z).localInverse_right_inv ht'] at ht
    exact ht.trans hy
  have hu : S = univ := (isClopen_iff.mp (show IsClopen S from ⟨isClosed_eq hR continuous_const,ho⟩)).resolve_left
    (nonempty_iff_ne_empty.mp ⟨x,rfl⟩)
  have h (w : Y) : R w = R x := show w ∈ S from by rw [hu]; exact mem_univ w
  exact (h y).trans (h y').symm

end AncientKRF.Sphere.Ray
end
