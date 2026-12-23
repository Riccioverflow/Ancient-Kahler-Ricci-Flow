import KRFRank.SectionRange

/-! # Uniform estimates on a compact parameter space for sectional positivity -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology


def SectionLower (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) (r : ℝ) : Prop :=
  ∀ y z, testValue g J x y z ≤ (1-r) * weight g x y z ^ 2

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem SectionLower.mono {a b : ℝ} (h : SectionLower g J x b) (ha : a ≤ b) :
    SectionLower g J x a :=
  fun y z => (h y z).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (sq_nonneg _))

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lower_zero (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z) :
    SectionLower g J x 0 := by
  intro y z
  rw [testValue,onPair_rm]
  unfold overlap
  linarith only [hp y z,sq_nonneg (g.inner x y z),sq_nonneg (g.inner x y (J x z))]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lower_of_values {r : ℝ} (hb : ∀ z ∈ sectionValues g J x r, z ≤ 1) :
    SectionLower g J x r := by
  intro y z
  by_cases hh : 0 < weight g x y z
  · have he := hb _ (normalized_mem J hh r)
    exact (div_le_iff₀ (pow_pos hh 2)).mp (le_sub_iff_add_le.mpr he)
  rw [weight_pos_iff] at hh
  push Not at hh
  obtain ⟨rfl,rfl⟩ := hh
  have he := value_scale g J x 0 0 0
  simp only [zero_smul,zero_pow (by decide : 4 ≠ 0),zero_mul] at he
  rw [he]
  simp [weight]

variable [SigmaCompactSpace M] {F : AncientFlow I M}
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {τ : P → ℝ} {b : P → M} {f : P → ℝ}

omit [BoundarylessManifold I M] in
theorem section_max (hk : F.Kahler J) (hf : Continuous f) (hτ : Continuous τ)
    (hb : Continuous b) (ht : ∀ q, τ q ≤ 0)
    {p : P} (hp : ¬ SectionLower (F.S.metric (τ p)) J (b p) (f p)) :
    ∃ c > (1:ℝ), ∃ q : P, ∃ y z, weight (F.S.metric (τ q)) (b q) y z = 1 ∧
      testValue (F.S.metric (τ q)) J (b q) y z = c - f q ∧
      ∀ w : P, ∀ u v, testValue (F.S.metric (τ w)) J (b w) u v ≤
        (c - f w) * weight (F.S.metric (τ w)) (b w) u v ^ 2 := by
  have hn := mt lower_of_values hp
  push Not at hn
  obtain ⟨d,hd,hd'⟩ := hn
  have hmem : d ∈ ⋃ q, sectionValues (F.S.metric (τ q)) J (b q) (f q) :=
    mem_iUnion.mpr ⟨p,hd⟩
  obtain ⟨c,hc,hmax⟩ := (section_range hk hf hτ hb ht).exists_isMaxOn ⟨d,hmem⟩ continuousOn_id
  obtain ⟨q,y,z,hw,he⟩ := mem_iUnion.mp hc
  refine ⟨c,hd'.trans_le (hmax hmem),q,y,z,hw,eq_sub_of_add_eq he,?_⟩
  intro w u v
  have hl : SectionLower (F.S.metric (τ w)) J (b w) (1-(c-f w)) := by
    apply lower_of_values
    rintro l ⟨r,s,hh,rfl⟩
    have hy : testValue (F.S.metric (τ w)) J (b w) r s + f w ≤ c :=
      hmax (mem_iUnion.mpr ⟨w,r,s,hh,rfl⟩)
    linarith only [hy]
  simpa only [sub_sub_cancel] using hl u v

end AncientKRF.TwoPlanes
end
