import KRFFields.Field
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # Parallel fields on open sets and uniqueness from one value. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {U : Set M}
  {X Y : ∀ x : M, TangentSpace I x}

structure ParallelOn (g : SmoothRiemannianMetric I M) (U : Set M)
    (X : ∀ x : M, TangentSpace I x) : Prop where
  smooth : ∀ x ∈ U, ContMDiffAt I I.tangent ∞ (T% X) x
  zero : ∀ x ∈ U, ∀ v : TangentSpace I x, leviCivitaConnection g X x v = 0

omit [CompleteSpace E] [T2Space M] [FiniteDimensional ℝ E] in
theorem constant_on_open (o : IsOpen U) (c : IsPreconnected U) {f : M → ℝ}
    (s : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (d : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x = 0)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  let V : TopologicalSpace.Opens M := ⟨U,o⟩
  have sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : V => f z) := fun z =>
    (contMDiffAt_subtype_iff (U := V) (f := f)).mpr (s z z.2)
  have lc : IsLocallyConstant (fun z : V => f z) := by
    apply isLocallyConstant_of_mfderiv_eq_zero (sm.mdifferentiable (by simp))
    intro z
    change mfderiv I 𝓘(ℝ, ℝ) (f ∘ (Subtype.val : V → M)) z = 0
    rw [mfderiv_comp z ((s z z.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := I) (U := V) (n := ∞)).mdifferentiableAt (by simp)),
      d z z.2]
    simp
  let : PreconnectedSpace V := Subtype.preconnectedSpace c
  exact lc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (⟨x,hx⟩ : V)) (Set.mem_univ (⟨y,hy⟩ : V))

omit [CompleteSpace E] [T2Space M] in
theorem ParallelOn.inner_eq (p : ParallelOn g U X) (q : ParallelOn g U Y)
    (o : IsOpen U) (c : IsPreconnected U) {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    g.inner x (X x) (Y x) = g.inner y (X y) (Y y) := by
  refine constant_on_open (I := I) o c (f := fun z => g.inner z (X z) (Y z)) ?_ ?_ hx hy
  · intro z hz
    have e := g.contMDiff.contMDiffAt.clm_bundle_apply₂ (p.smooth z hz) (q.smooth z hz)
    exact (contMDiffAt_totalSpace_iff.mp e).2
  · intro z hz
    ext v
    rw [leviCivitaConnection_isMetricCompatible g
      ((p.smooth z hz).mdifferentiableAt (by simp))
      ((q.smooth z hz).mdifferentiableAt (by simp)) (Set.mem_univ z) v, p.zero z hz, q.zero z hz]
    simp
    rfl

omit [CompleteSpace E] [T2Space M] in
theorem ParallelOn.unique (p : ParallelOn g U X) (q : ParallelOn g U Y)
    (o : IsOpen U) (c : IsPreconnected U) {x : M} (hx : x ∈ U)
    (e : X x = Y x) : ∀ y ∈ U, X y = Y y := by
  intro y hy
  by_contra ne
  have pos := g.pos y _ (sub_ne_zero.mpr ne)
  simp only [map_sub, sub_apply,
    p.inner_eq p o c hy hx, p.inner_eq q o c hy hx,
    q.inner_eq p o c hy hx, q.inner_eq q o c hy hx, e] at pos
  simp at pos

end AncientKRF
