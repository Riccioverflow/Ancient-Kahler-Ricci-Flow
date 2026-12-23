import FullKRF.WindowTensors
import FullKRF.Parallel

/-! # Limit parallel complex structure and bisectional inequality on varying manifolds -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}

namespace WindowExtraction
open LinearLimit
variable (c : WindowExtraction B)

abbrev Tg (x : c.P.M) := TangentSpace (𝓡 n) x

def dmap (i : ℕ) (x : c.P.M) : Tg c x →ₗ[ℝ] TangentSpace (𝓡 n) (c.map i x) :=
  (mfderiv (𝓡 n) (𝓡 n) (c.map i) x).toLinearMap

theorem eventually_bijective (x : c.P.M) :
    ∀ᶠ i in atTop, Function.Bijective (dmap c i x) := by
  obtain ⟨N,hN⟩ := c.maps.source_subset (K := {x}) isCompact_singleton
  filter_upwards [eventually_ge_atTop N] with i hi
  have hx := hN (c.ψ i) (hi.trans (c.strict.id_le i)) (Set.mem_singleton x)
  let F : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M (B.M (c.index i)) ∞ := c.maps.partialDiffeomorph (c.ψ i)
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ F (x := x) hx
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

def pulledJ (i : ℕ) (x : c.P.M) : Tg c x →ₗ[ℝ] Tg c x := by
  classical
  exact if h : Function.Bijective (dmap c i x) then
    ((LinearEquiv.ofBijective _ h).symm.toLinearMap).comp ((B.J (c.index i) (c.map i x)).comp (dmap c i x))
  else 0

theorem intertwines (x : c.P.M) :
    ∀ᶠ i in atTop, ∀ v : Tg c x,
      dmap c i x (pulledJ c i x v) = B.J (c.index i) (c.map i x) (dmap c i x v) := by
  filter_upwards [eventually_bijective c x] with i hi v
  unfold pulledJ
  rw [dite_eq_left hi]
  exact (LinearEquiv.ofBijective (dmap c i x) hi).apply_symm_apply _

theorem good_times {t : ℝ} (ht : t ≤ 0) :
    ∀ᶠ i in atTop, IsKahler ((B.S (c.index i)).metric t) (B.J (c.index i)) ∧
      ∀ y, BKAt ((B.S (c.index i)).metric t) (B.J (c.index i)) y := by
  have hl : Tendsto (fun i => (c.index i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp c.increasing.tendsto_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (-t))] with i hi
  have ht' : t ∈ Icc (-(c.index i:ℝ)) 0 :=
    ⟨by change -t ≤ (c.index i:ℝ) at hi; linarith,ht⟩
  exact ⟨B.kahler (c.index i) t ht',B.bk (c.index i) t ht'⟩

def pulledForm (i : ℕ) (t : ℝ) (x : c.P.M) : Form (Tg c x) :=
  (Eternal.form ((B.S (c.index i)).metric t) (c.map i x)).compl₁₂ (dmap c i x) (dmap c i x)

theorem form_limit {t : ℝ} (ht : t ≤ 0) (x : c.P.M) (u v : Tg c x) :
    Tendsto (fun i => pulledForm c i t x u v) L (𝓝 (Eternal.form (c.S.metric t) x u v)) :=
  (pull_converges c ht x u v).mono_left cofinal

theorem pulled_orthogonal {t : ℝ} (ht : t ≤ 0) (x : c.P.M) :
    ∀ᶠ i in L, ∀ u v : Tg c x,
      pulledForm c i t x (pulledJ c i x u) (pulledJ c i x v) = pulledForm c i t x u v := by
  apply Filter.Eventually.filter_mono cofinal
  filter_upwards [intertwines c x, good_times c ht] with i hi h u v
  let a := ((B.S (c.index i)).metric t).inner (c.map i x)
  change a (dmap c i x (pulledJ c i x u)) (dmap c i x (pulledJ c i x v)) =
    a (dmap c i x u) (dmap c i x v)
  rw [hi, hi]
  exact h.1.orthogonal _ _ _

theorem fiber_exists (x : c.P.M) :
    ∃ A : Tg c x →ₗ[ℝ] Tg c x, ∀ v, Tendsto (fun i => pulledJ c i x v) L (𝓝 (A v)) :=
  endomorphism_limit (g := fun i => pulledForm c i 0 x) (G := Eternal.form (c.S.metric 0) x)
    (form_limit c le_rfl x) (fun v hv => (c.S.metric 0).pos x v hv) (fun i => pulledJ c i x)
    ((pulled_orthogonal c le_rfl x).mono (fun _ h v => h v v))

def complex : TangentJ (𝓡 n) c.P.M := fun x => (fiber_exists c x).choose

theorem complex_limit (x : c.P.M) (v : Tg c x) :
    Tendsto (fun i => pulledJ c i x v) L (𝓝 (complex c x v)) :=
  (fiber_exists c x).choose_spec v

theorem square (x : c.P.M) (v : Tg c x) :
    complex c x (complex c x v) = -v := by
  apply tendsto_nhds_unique (moving (A := fun i => pulledJ c i x) (B := complex c x)
    (complex_limit c x) (complex_limit c x v))
  refine tendsto_const_nhds.congr' (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, eventually_bijective c x, good_times c (le_refl 0)] with i hi he h
  apply he.1
  rw [map_neg,hi,hi,h.1.square]

theorem orthogonal {t : ℝ} (ht : t ≤ 0) (x : c.P.M) (u v : Tg c x) :
    (c.S.metric t).inner x (complex c x u) (complex c x v) = (c.S.metric t).inner x u v := by
  exact tendsto_nhds_unique
    (moving_form (g := fun i => pulledForm c i t x) (G := Eternal.form (c.S.metric t) x)
      (form_limit c ht x) (complex_limit c x u) (complex_limit c x v))
    ((form_limit c ht x u v).congr' ((pulled_orthogonal c ht x).mono fun _ h => (h u v).symm))

end WindowExtraction

namespace WindowExtraction
open LinearLimit
open AncientKRF.Parallel
variable (c : WindowExtraction B)

theorem local_pullbacks {t : ℝ} (ht : t ≤ 0) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G (c.S.metric t) (c.S.metric t) ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        IsKahler ((B.S (c.index i)).metric t) (B.J (c.index i)) ∧
        ∃ U : Set c.P.M, IsOpen U ∧ K ⊆ U ∧
          U ⊆ c.maps.source (c.ψ i) ∧
          IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (c.map i) U ∧
          (∀ x ∈ U, ∀ v w, (G i).inner x v w =
            ((B.S (c.index i)).metric t).inner (c.map i x)
              (dmap c i x v) (dmap c i x w)) ∧
          (∀ x ∈ U, ∀ v, dmap c i x (pulledJ c i x v) =
            B.J (c.index i) (c.map i x) (dmap c i x v)) := by
  obtain ⟨G,hG,he⟩ := c.smooth_slice ht
  refine ⟨G,hG,?_⟩
  intro K hK
  obtain ⟨N,hN⟩ := c.maps.source_subset hK
  filter_upwards [he K hK,good_times c ht,eventually_ge_atTop N] with i hi hk hN'
  obtain ⟨U,hU,hKU,hp⟩ := hi
  have hm := hN _ (hN'.trans (c.strict.id_le i))
  let V := U ∩ c.maps.source (c.ψ i)
  have hd : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (c.map i) V := by
    rintro ⟨x,hx⟩
    let D : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M (B.M (c.index i)) ∞ := c.maps.partialDiffeomorph (c.ψ i)
    exact PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      D hx.2
  refine ⟨hk.1,V,hU.inter (c.maps.source_open _),Set.subset_inter hKU hm,
    Set.inter_subset_right,hd,fun x hx => hp x hx.1,?_⟩
  intro x hx v
  have hb : Function.Bijective (dmap c i x) :=
    ((hd ⟨x,hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  unfold pulledJ
  rw [dite_eq_left hb]
  exact (LinearEquiv.ofBijective (dmap c i x) hb).apply_symm_apply _

theorem pulled_parallel {t : ℝ} (ht : t ≤ 0) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G (c.S.metric t) (c.S.metric t) ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        ∀ x ∈ K, ParallelAt (G i) (pulledJ c i) x := by
  obtain ⟨G,hG,hp⟩ := local_pullbacks c ht
  refine ⟨G,hG,?_⟩
  intro K hK
  filter_upwards [hp K hK] with i hi x hx
  obtain ⟨hk,U,ho,hs,hd,_,hm,hj⟩ := hi
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M (B.M (c.index i)) ∞ :=
    c.maps.partialDiffeomorph (c.ψ i)
  exact parallel_pullback (D := D) (J := B.J (c.index i)) (g := G i) (K := pulledJ c i)
    (h := (B.S (c.index i)).metric t) ho hd hm hk hj (hs hx)

theorem complex_parallel {t : ℝ} (ht : t ≤ 0) (x : c.P.M) :
    ParallelAt (c.S.metric t) (complex c) x := by
  obtain ⟨G,hG,hp⟩ := pulled_parallel c ht
  exact stable (K := pulledJ c) (J := complex c) LinearLimit.cofinal hG (complex_limit c)
    (fun K hK => (hp K hK).filter_mono LinearLimit.cofinal) x

theorem kahler {t : ℝ} (ht : t ≤ 0) : IsKahler (c.S.metric t) (complex c) where
  square := square c
  orthogonal := orthogonal c ht
  smooth Y hY x := (complex_parallel c ht x Y (Eventually.of_forall hY)).1
  parallel Y hY x := (complex_parallel c ht x Y (Eventually.of_forall hY)).2

theorem bk {t : ℝ} (ht : t ≤ 0) (x : c.P.M) : BKAt (c.S.metric t) (complex c) x := by
  apply (complexBK_iff ((c.kahler ht).identities x)).mpr
  intro u v
  let A : ℕ → Form (Tg c x) := fun i =>
    let D := dmap c i x
    (Eternal.mixedPair (Eternal.algebraic ((B.S (c.index i)).metric t) (c.map i x)) (D u) (D v)).compl₁₂ D D
  let G := Eternal.mixedPair (Eternal.algebraic (c.S.metric t) x) u v
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (tensor_limit c ht x u a v b).mono_left cofinal
  refine ge_of_tendsto (moving_form (g := A) (G := G) ha (complex_limit c x u) (complex_limit c x v))
    (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, good_times c ht] with i hi h
  let T := paperRm ((B.S (c.index i)).metric t) (c.map i x)
  change 0 ≤ T (dmap c i x u) (dmap c i x (pulledJ c i x u))
    (dmap c i x v) (dmap c i x (pulledJ c i x v))
  rw [hi,hi]
  exact (complexBK_iff (h.1.identities _)).mp (h.2 _) _ _

end WindowExtraction

end Paper
end AncientKRF
end
