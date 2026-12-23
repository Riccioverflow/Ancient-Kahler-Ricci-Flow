import KRFEternal.LinearLimit
import KRFEternal.Consequences

/-!
# One time-independent endomorphism field

The same ultrafilter is chosen for all base points. The value assigned
to a pulled-back endomorphism outside its domain is immaterial, since
every fixed point eventually belongs to the domains.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

open LinearLimit
variable {B} (c : Seed B)
abbrev V (x : (space c).M) := TangentSpace (𝓡 n) x

def dmap (i : ℕ) (x : (space c).M) : V c x →ₗ[ℝ] TangentSpace (𝓡 n) (compare c i x) :=
  (mfderiv (𝓡 n) (𝓡 n) (compare c i) x).toLinearMap

theorem eventually_bijective (x : (space c).M) :
    ∀ᶠ i in atTop, Function.Bijective (dmap c i x) := by
  obtain ⟨N,hN⟩ := (maps c).source_subset (K := {x}) isCompact_singleton
  filter_upwards [eventually_ge_atTop N] with i hi
  have hx := hN (diag c i) (hi.trans ((diag_mono c).id_le i)) (Set.mem_singleton x)
  let F : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ := (maps c).partialDiffeomorph (diag c i)
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ F (x := x) hx
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

def pulledJ (i : ℕ) (x : (space c).M) : V c x →ₗ[ℝ] V c x := by
  classical
  exact if h : Function.Bijective (dmap c i x) then
    ((LinearEquiv.ofBijective _ h).symm.toLinearMap).comp ((J (compare c i x)).comp (dmap c i x))
  else 0

theorem intertwines (x : (space c).M) :
    ∀ᶠ i in atTop, ∀ v : V c x,
      dmap c i x (pulledJ c i x v) = J (compare c i x) (dmap c i x v) := by
  filter_upwards [eventually_bijective c x] with i hi v
  unfold pulledJ
  rw [dite_eq_left hi]
  exact (LinearEquiv.ofBijective (dmap c i x) hi).apply_symm_apply _

theorem good_times (t : ℝ) :
    ∀ᶠ i in atTop, IsKahler ((B.term (index c i)).metric t) J ∧
      ∀ y, BKAt ((B.term (index c i)).metric t) J y := by
  obtain ⟨N,hN⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop N] with i hi
  have h : (N : ℝ) ≤ index c i := by exact_mod_cast hi.trans ((increasing c).id_le i)
  have ht : |t| ≤ 1 + (index c i : ℝ) := by linarith
  exact ⟨(B.window (index c i)).kahler t ht, (B.window (index c i)).bk t ht⟩

def form {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] (g : SmoothRiemannianMetric (𝓡 n) X) (x : X) :
    Form (TangentSpace (𝓡 n) x) :=
  LinearMap.mk₂ ℝ (fun v w => g.inner x v w)
    (fun u v w => by simp) (fun a v w => by simp) (fun v u w => by simp) (fun v a w => by simp)

def pulledForm (i : ℕ) (t : ℝ) (x : (space c).M) : Form (V c x) :=
  (form ((B.term (index c i)).metric t) (compare c i x)).compl₁₂ (dmap c i x) (dmap c i x)

theorem form_limit (t : ℝ) (x : (space c).M) (u v : V c x) :
    Tendsto (fun i => pulledForm c i t x u v) L (𝓝 (form (metric c t) x u v)) :=
  (pull_converges c t x u v).mono_left cofinal

theorem pulled_orthogonal (t : ℝ) (x : (space c).M) :
    ∀ᶠ i in L, ∀ u v : V c x,
      pulledForm c i t x (pulledJ c i x u) (pulledJ c i x v) = pulledForm c i t x u v := by
  apply Filter.Eventually.filter_mono cofinal
  filter_upwards [intertwines c x, good_times c t] with i hi h u v
  let a := ((B.term (index c i)).metric t).inner (compare c i x)
  change a (dmap c i x (pulledJ c i x u)) (dmap c i x (pulledJ c i x v)) =
    a (dmap c i x u) (dmap c i x v)
  rw [hi, hi]
  exact h.1.orthogonal _ _ _

theorem fiber_exists (x : (space c).M) :
    ∃ A : V c x →ₗ[ℝ] V c x, ∀ v, Tendsto (fun i => pulledJ c i x v) L (𝓝 (A v)) :=
  endomorphism_limit (g := fun i => pulledForm c i 0 x) (G := form (metric c 0) x)
    (form_limit c 0 x) (fun v hv => (metric c 0).pos x v hv) (fun i => pulledJ c i x)
    ((pulled_orthogonal c 0 x).mono (fun _ h v => h v v))

def complex : TangentJ (𝓡 n) (space c).M := fun x => (fiber_exists c x).choose

theorem complex_limit (x : (space c).M) (v : V c x) :
    Tendsto (fun i => pulledJ c i x v) L (𝓝 (complex c x v)) :=
  (fiber_exists c x).choose_spec v

theorem square (x : (space c).M) (v : V c x) :
    complex c x (complex c x v) = -v := by
  apply tendsto_nhds_unique (moving (A := fun i => pulledJ c i x) (B := complex c x)
    (complex_limit c x) (complex_limit c x v))
  refine tendsto_const_nhds.congr' (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, eventually_bijective c x, good_times c 0] with i hi he h
  apply he.1
  rw [map_neg,hi,hi,h.1.square]

theorem orthogonal (t : ℝ) (x : (space c).M) (u v : V c x) :
    (metric c t).inner x (complex c x u) (complex c x v) = (metric c t).inner x u v := by
  exact tendsto_nhds_unique
    (moving_form (g := fun i => pulledForm c i t x) (G := form (metric c t) x)
      (form_limit c t x) (complex_limit c x u) (complex_limit c x v))
    ((form_limit c t x u v).congr' ((pulled_orthogonal c t x).mono fun _ h => (h u v).symm))

end Eternal
end AncientKRF
