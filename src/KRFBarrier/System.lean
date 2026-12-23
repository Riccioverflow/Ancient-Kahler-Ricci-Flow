import KRFBarrier.Charts

/-! # The moving paired tests on a finite time interval. -/
noncomputable section
namespace AncientKRF.Harnack
open Set Filter
open scoped Topology

variable {M : Type*} {T : M → Type*} [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]

structure TestSystem {M : Type*} (T : M → Type*) [∀ x, AddCommGroup (T x)]
    [∀ x, Module ℝ (T x)] where
  g : ℝ → ∀ x, Form (T x)
  J : ∀ x, T x →ₗ[ℝ] T x
  D : ℝ → ∀ x, Data (T x)
  euclidean : ∀ t x, Euclidean (g t x) (J x)
  positive : ∀ t x w, w ≠ 0 → 0 < g t x w w

namespace TestSystem
variable (F : TestSystem T)

def test (ρ : ℝ → M → ℝ) (ε L a t : ℝ) (x : M) (w z : T x) : ℝ :=
  perturbed (F.D t x) (F.J x) (F.g t x) (deltaFactor ε L a t * ρ t x) (psi ε L a t) w z

theorem scale (ρ : ℝ → M → ℝ) (ε L a t : ℝ) (x : M) (r : ℝ) (w z : T x) :
    F.test ρ ε L a t x (r • w) z = r^2 * F.test ρ ε L a t x w z :=
  perturbed_scale _ _ _ _ _ _ _ _

variable {ρ : ℝ → M → ℝ} {ε L a b C : ℝ}

theorem localization (he : 0 < ε) (hl : 0 ≤ L)
    (hr : ∀ t > a, ∀ x, 1 ≤ ρ t x)
    (bounds : ∀ t ∈ Ioc a (b+1), ∀ x,
      TestBounds (F.D t x) (F.J x) (F.g t x) (t-a)⁻¹ C)
    (t : ℝ) (ht : t ∈ Ioc a (b+1)) (x : M) (w z : T x)
    (hw : F.g t x w w = 1) (hz : F.test ρ ε L a t x w z ≤ 0) :
    ε / level C ε ≤ t-a ∧ ρ t x ≤ level C ε / ε ∧ F.g t x z z ≤ 2 * level C ε / ε :=
  (bounds t ht x).localize (F.euclidean t x) he (psi_lower he hl ht.1.le)
    (sub_pos.mpr ht.1) (hr t ht.1 x) le_rfl hw hz

theorem remove_weight (ρ : ℝ → M → ℝ) (L a t : ℝ) (x : M) (w z : T x)
    (pos : ∀ ε : ℝ, 0 < ε → 0 ≤ F.test ρ ε L a t x w z) :
    0 ≤ (F.D t x).pair (F.J x) w z := by
  have hm : Continuous (fun ε => F.test ρ ε L a t x w z) := by
    simp only [test,perturbed,penalty,deltaFactor,psi]
    fun_prop
  have hlim := hm.continuousWithinAt (x := 0) (s := Ioi 0)
  have hn := ge_of_tendsto hlim (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ F.test ρ ε L a t x w z from
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).mono pos)
  simpa [test,perturbed,penalty,deltaFactor,psi] using hn

end TestSystem
end AncientKRF.Harnack
