import KRFIdentify.Separation
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction

/-! # Smooth coordinates from finitely many squared distances -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF.Identify
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {g : SmoothRiemannianMetric I M}

private theorem finite_test (hc : RiemannianMetricComplete g) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ s : Finset U, ∀ v : E, v ≠ 0 → ∃ y : s,
      mfderiv I 𝓘(ℝ,ℝ) (distSq g y.val.val) p v ≠ 0 := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let V (y : U) : Set E := {v | mfderiv I 𝓘(ℝ,ℝ) (distSq g y.val) p v ≠ 0}
  have ho (y : U) : IsOpen (V y) :=
    isOpen_ne_fun (mfderiv I 𝓘(ℝ,ℝ) (distSq g y.val) p).continuous continuous_const
  have hs : Metric.sphere (0 : E) 1 ⊆ ⋃ y, V y := by
    intro v hv
    have hn : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
    obtain ⟨y,hy,hd⟩ := separates hc p hU v
      (show v ≠ 0 from fun h => by rw [h,norm_zero] at hn; exact zero_ne_one hn)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hd⟩
  obtain ⟨s,hs'⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover V ho hs
  refine ⟨s,fun v hv => ?_⟩
  have h1 : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm hv
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hs' h1)
  refine ⟨⟨y,hy⟩,fun he => hd ?_⟩
  change mfderiv I 𝓘(ℝ,ℝ) (distSq g y.val) p v = 0 at he
  rw [map_smul,he,smul_zero]

/-- In any prescribed neighborhood pick finitely many reference points and
combine their squared distances linearly into a local diffeomorphism. -/
theorem coordinates (hc : RiemannianMetricComplete g) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ (s : Finset U) (L : (↥s → ℝ) →L[ℝ] E), IsLocalDiffeomorphAt I 𝓘(ℝ,E) ∞
      (fun x => L (fun y : s => distSq g y.val.val x)) p := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨V,ho,hp,hsm⟩ := smooth_distances g p
  obtain ⟨t,ht⟩ := finite_test hc p (inter_mem hU (ho.mem_nhds hp))
  let e : ↥(U ∩ V) ↪ U := ⟨fun y => ⟨y.val,y.property.1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)⟩
  let s := t.map e
  let f (x : M) (y : s) := distSq g y.val.val x
  have hf : ContMDiffOn I 𝓘(ℝ,↥s → ℝ) ∞ f V := by
    apply contMDiffOn_pi_module_iff.mpr
    intro y
    have hy := y.property
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hy
    exact hsm _ (show y.val.val ∈ V by rw [← hz]; exact z.property.2)
  let D : E →L[ℝ] (↥s → ℝ) := mfderiv I 𝓘(ℝ,↥s → ℝ) f p
  have hd : HasMFDerivAt I 𝓘(ℝ,↥s → ℝ) f p D :=
    ((hf.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by decide)).hasMFDerivAt
  have hk : D.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    obtain ⟨z,hz⟩ := ht v hn
    let y : s := ⟨e z.val,Finset.mem_map.mpr ⟨z.val,z.property,rfl⟩⟩
    let P : (↥s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj y
    have h : HasMFDerivAt I 𝓘(ℝ,ℝ) (distSq g z.val.val) p (P.comp D) :=
      P.hasMFDerivAt.comp p hd
    apply hz
    change D v = 0 at hv
    rw [h.mfderiv]
    change P (D v) = 0
    rw [hv,map_zero]
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective hk
  let L := l.toContinuousLinearMap
  refine ⟨s,L,Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    ho hp (L.contMDiff.comp_contMDiffOn hf) ?_⟩
  have ha : HasMFDerivAt I 𝓘(ℝ,E) (fun x => L (f x)) p (L.comp D) :=
    L.hasMFDerivAt.comp p hd
  refine ⟨ContinuousLinearEquiv.refl ℝ E,?_⟩
  rw [ha.mfderiv]
  exact ContinuousLinearMap.ext (fun v => (LinearMap.congr_fun hl v).symm)

end AncientKRF.Identify
end
