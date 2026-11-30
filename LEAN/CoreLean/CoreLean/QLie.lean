/-
The averages of `1`-forms preserve the values in `𝔤` at real configurations (BALABAN_CORE.tex `prop:relative-average`,
`(1/i)log𝓜_𝐔(A)(c) ∈ 𝔤` for gauge fields; the input of the reality of `T(𝐔)` in `thm:small-field`(i)).

* `fderiv_mem_real`: if `f(tv)` lies in a closed real subspace `S` for all small real `t`, then so does `Df(0)v`;
* `RayLie`: `(1/i)log𝓜_V(tB)(c) ∈ 𝔤` for small real `t` and `B` with values in `𝔤`; `Qlin_mem_lie`;
* `QGoodLie`: the recursive cone condition (`RayLie` at the bond and `QGoodLie` at the bonds of its box);
  `Qcomp_mem_lie`: `Q_j(U)B(κ, y) ∈ 𝔤` under `QGoodLie` at `(κ, y)`;
* `rayLie_of_regular`: `RayLie` at one bond for a configuration which agrees on the box with `e^{iaA'}U`, `U` with values
  in `G`, `A'` with values in `𝔤`, from `relative_average_lie`.
-/
import CoreLean.RelAvgLie
import CoreLean.RelativeAverageCoreAnalytic

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace QLie

open Lattices MultiscaleAverages RelativeAverage LocalLevels LatticePaths LatticeKappa RegularAverages BlockPaths
  AverageHolo MeanTransports AxialReference AxialStraightLattice BoxGeometry StraightExtension

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The derivative along a real ray stays in a closed real subspace.** -/
lemma fderiv_mem_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → Mat) {S : Set Mat}
    (hS : IsClosed S) (h0 : (0 : Mat) ∈ S) (hsub : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S)
    (hsm : ∀ (r : ℝ) (a : Mat), a ∈ S → (r : ℂ) • a ∈ S) (v : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f ((t : ℂ) • v) ∈ S) : fderiv ℂ f 0 v ∈ S := by
  by_cases hd : DifferentiableAt ℂ f 0
  · have hl : HasDerivAt (fun t : ℝ => ((t : ℂ) • v)) v 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).smul_const v
      simpa using this
    have hd' : HasFDerivAt f (fderiv ℂ f 0) ((fun t : ℝ => (t : ℂ) • v) 0) := by simpa using hd.hasFDerivAt
    have hg := (hd'.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hl
    have hT := hasDerivAt_iff_tendsto_slope.1 hg
    have hf0 : f (((0 : ℝ) : ℂ) • v) ∈ S := h.self_of_nhds
    have key : ((fderiv ℂ f 0).restrictScalars ℝ) v ∈ S := by
      refine hS.mem_of_tendsto hT ?_
      filter_upwards [nhdsWithin_le_nhds h] with t ht
      rw [slope_def_module]
      simp only [Function.comp_apply, sub_zero]
      rw [← Complex.coe_smul]
      exact hsm _ _ (hsub _ ht _ hf0)
    exact key
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact h0

variable {G : GaugeGroup N}

/-- `(1/i)log𝓜_V(tB)(c) ∈ 𝔤` for small real `t` and every `B` with values in `𝔤`. -/
def RayLie (G : GaugeGroup N) {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (κ : Fin 4) (h : ℕ) : Prop :=
  ∀ B : Form1 N n, (∀ ρ z, B ρ z ∈ G.lie) → ∀ᶠ t : ℝ in 𝓝 0, relLog V ((t : ℂ) • B) y κ h ∈ G.lie

/-- **`Q(V)` preserves the values in `𝔤`** under `RayLie`. -/
lemma Qlin_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) {n : ℕ} [NeZero n] {V : Config N n} {h : ℕ}
    {y : Site n} {κ : Fin 4} (hV : RayLie G V y κ h) {B : Form1 N n} (hB : ∀ ρ z, B ρ z ∈ G.lie) :
    Qlin V y κ h B ∈ G.lie := by
  have hd := fderiv_mem_real (fun B' => relLog V B' y κ h) (GaugeGroup.isClosed_lie hGc) G.zero_mem_lie
    (fun a ha b hb => by simpa [sub_eq_add_neg] using hG.add_mem _ ha _ (G.neg_mem_lie hb))
    (fun r a ha => G.smul_mem_lie ha r) B (hV B hB)
  simp only [Qlin, ContinuousLinearMap.smul_apply]
  have e : (((2 * h + 1 : ℕ) : ℂ))⁻¹ = (((((2 * h + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact G.smul_mem_lie hd _

variable (G) (h m k : ℕ)

/-- **The cone condition for the reality of `Q_j`**: `RayLie` at the bond and the condition at the bonds of its box. -/
def QGoodLie (U : Config N (nn h m k 0)) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, _, _ => True
  | j + 1, κ, y => RayLie G (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) κ h ∧
      ∀ ρ z, InBoxB (up h m k j y) h κ z → InBoxB (up h m k j y) h κ (z + unit _ ρ) → QGoodLie U j ρ z

variable {G h m k}

/-- **`Q_j(U)B` has values in `𝔤` at a bond with the cone condition**, for `B` with values in `𝔤`. -/
theorem Qcomp_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) (U : Config N (nn h m k 0))
    {B : Form1 N (nn h m k 0)} (hB : ∀ ρ z, B ρ z ∈ G.lie) :
    ∀ j ≤ k, ∀ κ y, QGoodLie G h m k U j κ y →
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j B κ y ∈ G.lie
  | 0, _ => fun κ y _ => by rw [Qcomp_zero]; exact hB κ y
  | j + 1, hj => fun κ y hy => by
      rw [Qcomp_succ, LinearMap.comp_apply, Qstep_apply, Qlin_restrict (nn_ge h m k j (by omega))]
      refine Qlin_mem_lie hG hGc hy.1 fun ρ z => ?_
      simp only [restrictF]
      split_ifs with hz
      · exact Qcomp_mem_lie hG hGc U hB j (by omega) ρ z (hy.2 ρ z hz.1 hz.2)
      · exact G.zero_mem_lie

/-- **`RayLie` at one bond** for a configuration which agrees on the box with `e^{iaA'}U`, `U` with values in `G`,
`A'` with values in `𝔤`, under the bounds of `prop:relative-average` on the box. -/
theorem rayLie_of_regular (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), IsGField G U → 4 * h + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z → hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, A' ρ z ∈ G.lie) → (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ V : Config N n, (∀ ν z, InBoxB y h μ z → InBoxB y h μ (z + unit n ν) → V ν z = moveC U A' ν z) →
          RayLie G V y μ h := by
  obtain ⟨c, hc, hmem⟩ := relative_average_lie (N := N) G hGc h μ
  refine ⟨c, hc, ?_⟩
  intro n _ U hU hn y α₀ α₁ h0 h1 hα₀ hα₁ hplq A' hA'l hA V hV B hB
  have hfun := relLog_fun_local (V := V) (V' := moveC U A') (y := y) (μ := μ) (h := h) (by omega) hV
  set R := restrictF B (InBoxB y h μ)
  have hR : ∀ t : ℂ, restrictF (t • B) (InBoxB y h μ) = t • R := fun t => by
    funext ρ z
    simp only [restrictF, R, Pi.smul_apply]
    split_ifs <;> simp
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ * ‖R‖ < c := by
    have hT : Tendsto (fun t : ℝ => ‖(t : ℂ)‖ * ‖R‖) (𝓝 0) (𝓝 (‖((0 : ℝ) : ℂ)‖ * ‖R‖)) :=
      ((continuous_norm.comp Complex.continuous_ofReal).mul continuous_const).tendsto 0
    rw [Complex.ofReal_zero, norm_zero, zero_mul] at hT
    exact hT (Iio_mem_nhds hc)
  filter_upwards [hev] with t ht
  have e := congrFun hfun ((t : ℂ) • B)
  rw [e]
  refine hmem U hU hn y α₀ α₁ h0 h1 hα₀ hα₁ hplq A' hA'l hA ((t : ℂ) • B) (fun ρ z => ?_) ?_
  · rw [Pi.smul_apply, Pi.smul_apply]
    exact G.smul_mem_lie (hB ρ z) t
  · rw [hR, norm_smul]
    exact ht

end QLie
end CoreLean

end
