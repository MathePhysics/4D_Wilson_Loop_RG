module

public import CoreLean.RetainedLandauBoxRegular

@[expose] public section

/-! Restrict the auxiliary torus gauge and its estimates to the covering box. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages RelativeAverage PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "FineN" => SequenceAverages.N0

/-- The conclusion on the cover follows from the torus Landau gauge of the axial
extension. The change of scale costs the cube of the spacing ratio. -/
theorem boxGauge_restrict_torus (S : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (U : Fin 4 → CoverSite → GLN) (P Pe : Set CoverSite)
    (hInj : Set.InjOn (reduceCover (FineN S)) Pe)
    (w u₁ : Site (FineN S) → GLN) (hw : ∀ x, w x ∈ G.carrier) (hu₁ : ∀ x, u₁ x ∈ G.carrier)
    (active : ℕ) (hActive : active ≤ S.k) (hP : ∀ x ∈ P, S.ef (reduceCover (FineN S) x) ∈ S.Ω active)
    (a q ε B₂ : ℝ) (ha : 0 ≤ a) (hq : 1 ≤ q) (hRatio : a ≤ q * sp S.L S.k active)
    (hε : 0 ≤ ε) (hB₂ : 0 ≤ B₂)
    (hLandau : RetainedLandauGaugeAt S hG Set.univ oneC ((gaugedCoverExtension Pe U w).gauge u₁) ε B₂) :
    ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
      (∀ x ∈ Pe, u x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe →
        (u x)⁻¹ * U μ x * u (x + coverUnit μ) = expU (Complex.I • ((a0 S : ℂ) • A μ x))) ∧
      CoverGaugeBounds P (a0 S) a (q ^ 3 * (B₂ * ε)) A := by
  obtain ⟨u₂, A, hu₂, -, hA, hGauge, -, hBounds, -⟩ := hLandau
  let v : Site (FineN S) → GLN := fun y => (u₂ y)⁻¹ * u₁ y * w y
  let u : CoverSite → GLN := fun x => (v (reduceCover (FineN S) x))⁻¹
  have hv (y : Site (FineN S)) : v y ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hu₂ y)) (hu₁ y)) (hw y)
  refine ⟨u, fun μ x => A μ (reduceCover (FineN S) x), fun x _ => G.carrier.inv_mem (hv _),
    fun μ x => hA μ _, ?_, ?_⟩
  · intro μ x hx hx'
    let z := reduceCover (FineN S) x
    let z' := reduceCover (FineN S) (x + coverUnit μ)
    have hStep : z + unit (FineN S) μ = z' := (reduceCover_step _ _ _).symm
    have H := congrFun (congrFun hGauge μ) z
    simp only [Config.gauge, hStep, inv_inv, AverageHolo.moveC, RelativeAverage.oneC, mul_one] at H
    rw [show gaugedCoverExtension Pe U w μ z = w z * U μ x * (w z')⁻¹ from
      gaugedCoverExtension_inside Pe U w hInj μ hx hx'] at H
    refine Eq.trans ?_ H
    change ((v z)⁻¹)⁻¹ * U μ x * (v z')⁻¹ = _
    dsimp only [v]
    group
  · apply coverGaugeBounds_pullback
    intro μ x hx
    let y := reduceCover (FineN S) x
    let a' := sp S.L S.k active
    let K := B₂ * ε
    obtain ⟨hV, hD, hD₂, hLap⟩ := hBounds active hActive μ y (hP x hx)
    have hK : 0 ≤ K := mul_nonneg hB₂ hε
    have ha' : 0 < a' := Lattices.sp_pos S.Lpos _
    have hScale {r : ℕ} (hr : r ≤ 3) (Z : Mat) (hZ : a' ^ r * ‖Z‖ ≤ K) : a ^ r * ‖Z‖ ≤ q ^ 3 * K := by
      calc
        _ ≤ (q * a') ^ r * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hRatio _) (norm_nonneg _)
        _ = q ^ r * (a' ^ r * ‖Z‖) := by rw [mul_pow, mul_assoc]
        _ ≤ q ^ r * K := mul_le_mul_of_nonneg_left hZ (pow_nonneg (zero_le_one.trans hq) _)
        _ ≤ q ^ 3 * K := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hr) hK
    exact ⟨by simpa only [pow_one] using hScale (r := 1) (by decide) (A μ y) (by simpa only [pow_one] using hV),
      fun ν => hScale (r := 2) (by decide) _ (hD ν), hScale le_rfl _ hD₂, hScale le_rfl _ hLap⟩

end

end CoreLean.RetainedGauge
