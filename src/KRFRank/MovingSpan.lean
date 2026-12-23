import KRFRank.LineKernel

/-! # The ranges of line operators which move a specified vector form an invariant span -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

open NormedSpace
variable {A B : V →L[ℝ] V}

def movingSpan (L : Submodule ℝ EndV) (J : EndV) (u : V) : Submodule ℝ V :=
  Submodule.span ℝ {w | ∃ B ∈ L, LineRange J B ∧ B u ≠ 0 ∧ ∃ v, B v = w}

omit [FiniteDimensional ℝ V] in
theorem movingSpan_mem (hb : B ∈ L) (hr : LineRange J B) (hu : B u ≠ 0) (z : V) :
    B z ∈ movingSpan L J u :=
  Submodule.subset_span ⟨B,hb,hr,hu,z,rfl⟩

theorem movingSpan_invariant (hl : CommutatorClosed L) (hj : ComplexLinear L J) (u : V) :
    Invariant L (movingSpan L J u) := by
  intro A ha
  suffices movingSpan L J u ≤ (movingSpan L J u).comap A.toLinearMap from
    fun _ hv => this hv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨B,hb,hr,hu,z,rfl⟩
  obtain ⟨C,h₀,hc,hd⟩ := hr.variation hj hl ha hb
  have hne : ∀ᶠ t in 𝓝 (0:ℝ), C t u ≠ 0 :=
    (hd.clm_apply (hasDerivAt_const (0:ℝ) u)).continuousAt.eventually_ne
      (show C 0 u ≠ 0 by rw [h₀]; exact hu)
  have he := hd.clm_apply (hasDerivAt_const (0:ℝ) z)
  rw [map_zero,add_zero] at he
  have hq : A (B z) - B (A z) ∈ movingSpan L J u := by
    apply (movingSpan L J u).isClosed_of_finiteDimensional.mem_of_tendsto he.tendsto_slope_zero
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with t ht
    rw [zero_add,h₀]
    exact (movingSpan L J u).smul_mem _ ((movingSpan L J u).sub_mem
      (movingSpan_mem (hc t).1 (hc t).2 ht z) (movingSpan_mem hb hr hu z))
  have hh := (movingSpan L J u).add_mem hq (movingSpan_mem hb hr hu (A z))
  rw [sub_add_cancel] at hh
  exact hh

theorem Irreducible.moving_span (hi : Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L J) (m : Hermitian G J)
    (hx : G x x = 1) (hy : G y y = 1) (hr : lineMap G J x y ∈ L) (hu : u ≠ 0) :
    movingSpan L J u = ⊤ := by
  obtain ⟨B,hb,h₁,h₂⟩ := hi.moves hl hj m hx hy hr hu
  refine (hi _ (movingSpan_invariant hl hj u)).resolve_left ?_
  intro he
  have hh := movingSpan_mem hb h₁ h₂ u
  rw [he,Submodule.mem_bot] at hh
  exact h₂ hh

end AncientKRF.Holonomy
end
