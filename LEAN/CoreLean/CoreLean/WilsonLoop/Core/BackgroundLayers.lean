module

public import CoreLean.WilsonLoop.Core.LocalisedBackground
public import CoreLean.WilsonLoop.Core.LocalisedPlaquettes

@[expose] public section

/-!
# The plaquettes of the minimisers of two nested sequences, layer by layer

Core (`BALABAN_CORE.tex`), `lem:step-plaquettes`: a step adds the domain `Ω_{n+1}` to the sequence of a label. The background of the new label is a critical field of the new sequence; its averages on
the layers of the old sequence are the old data, except on the bonds of `Ω_n` which the step integrates. So its plaquettes with the lowest layer `l` differ from those of the old background by a number
which decays in `n - l`.

* `MinimiserConstants.IsMinimalOrbit.axialMinimiser_spec`: the minimiser in the axial gauge is critical, regular, and in the axial gauge.
* `MinimiserConstants.IsLayerPlaqConstants`, `MinimiserConstants.exists_isLayerPlaqConstants`: the comparison at the numbers of `thm:minimiser`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices Blocks DomainSeq

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The minimiser in the axial gauge** (Core, `thm:minimiser`, `thm:support`) for regular data on a support, at the numbers `K`: it is critical, regular with the constant `B₃ε`, and in the axial
gauge. -/
theorem IsMinimalOrbit.axialMinimiser_spec [ConnectedSpace G.carrier] {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) {S : Scales} (hSL : S.L = L) {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (h1 : K.eM₁ ≤ e) (h2 : 27 * (K.R₂ * S.L ^ K.eM₁) ≤ R * S.L ^ e)
    (hLe : 6 * S.L ≤ R * S.L ^ e) (hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε) :
    IsCritical hr D W.sites hG K.a₀v V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) ∧
      axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V ∈ regularFields D W.sites hG (K.B₃ * ε) ∧
      D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) := by
  subst hSL
  have hB1 := K.one_le_B₃
  have hB0 : 0 < K.B₃ := one_pos.trans_le hB1
  have ha₁ := K.a₁v_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos hB0 ha₁
    linarith only [h1, h2]
  have h3L := S.three_le_L
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hO : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ := hK D ⟨rfl, h1, (Nat.le_mul_of_pos_left _ (by norm_num)).trans h2, hTen⟩ heM₁ W
  have hRM₁ : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hLe
  have hWL := W.containsLayerBlocks hRM₁ hR2
  have hWO := W.containsΩOneBonds (by omega : 0 < K.R₂)
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr hG) hRM₁ hWL hWO hO ha₁.le (hV.mono hε')
  have hreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM₁ hWL hWO hO hε hε' hV
  exact ⟨hmin.isCritical (le_trans (by omega) hLe) (W.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
    (regularFields_mono (mul_le_mul_of_nonneg_left hε' hB0.le) hreg), hreg, hax⟩

/-- **The numbers of the comparison of the plaquettes of two minimisers, layer by layer** (Core, `lem:step-plaquettes`): the domains of `D'` lie in those of `D`, `Ω_{n+1}(D') = ∅`, `U` and `U'` are the
minimisers of `D` and `D'` in the axial gauge for regular data on supports `W ⊇ W'`, and the averages of `U` differ from the data of `U'` by at most `β`, on the bonds of `Ω_n` only. Then the plaquettes
with the lowest layer `l` differ in size by at most `C L^{-16 max(n-l-1,0)} β (a₀/a_l)²`. -/
def IsLayerPlaqConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c Cp : ℝ) : Prop :=
  0 < c ∧ 0 < Cp ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D D' : DomainSeq S e he R), eMc ≤ e → 27 ≤ R → (∀ i, D'.Ω i ⊆ D.Ω i) →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W.sites →
    ∀ {V V' : Data G S} {ε : ℝ}, 0 ≤ ε → ε ≤ c → IsRegularData hr D W.sites V ε → IsRegularData hr D' W'.sites V' ε →
    ∀ F F' : GField G S.size, F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend V.background →
      F' = (axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend V'.background →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ c → ∀ {n : ℕ}, n ≤ S.k → D'.Ω (n + 1) = ∅ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi F b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β ∧
        (fieldAverage S hr i hi F b.1 b.2 ≠ V' i b.1 b.2 → (S.cells i hi).centre b.2 ∈ D'.Ω n)) →
    ∀ (μ ν : Fin 4) (x : Site S.size) (l : ℕ), l ≤ n → plaqCorners x μ ν ⊆ W'.sites ∩ D'.Ω l → ¬ plaqCorners x μ ν ⊆ D'.Ω (l + 1) →
      |hs (((CoreLean.plaq F'.toConfig μ ν x : GLN) : Mat) - 1) - hs (((CoreLean.plaq F.toConfig μ ν x : GLN) : Mat) - 1)| ≤
        Cp * ((((S.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * β) * (S.spacing 0 / S.spacing l) ^ 2

/-- **Numbers of the comparison exist** for the numbers `K` of `thm:minimiser` with `M₁`, `R₂` large and a block size `M_c` large for `K`. -/
theorem exists_isLayerPlaqConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
      ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c Cp : ℝ, K.IsLayerPlaqConstants hr hG eMc c Cp := by
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, -, hR₂, ha₀, hβ₀, -, hC, Hcmp⟩ := exists_comparison_plaqDev hG hr L 2
  refine ⟨m₁, R₂ + 1, fun K hK hKe hKR' => ⟨m₁ + Q + K.eM₁ + K.R₂ + 3, fun eMc heMc₀ => ?_⟩⟩
  have hB0 : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  refine ⟨min (min K.a₁v (a₀ / K.B₃)) β₀, C, lt_min (lt_min K.a₁v_pos (div_pos ha₀ hB0)) hβ₀, hC, ?_⟩
  intro S hSL e he R _ D D' hle hR hΩ heM₁ W W' hW'W V V' ε hε hεc hV hV' F F' hF hF' β hβ hβc n hn hJ hdiff μ ν x l hl hx hxl
  have hεa₁ : ε ≤ K.a₁v := hεc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBε : K.B₃ * ε ≤ a₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB0).1 (hεc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := by
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hRe : 27 * S.L ^ eMc ≤ R * S.L ^ e := Nat.mul_le_mul hR (hple hle)
  have hLe : 6 * S.L ≤ R * S.L ^ e := by
    have h1 : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
    omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  obtain ⟨hcU, hrU, haxU⟩ := hK.axialMinimiser_spec hSL D W (by omega) ((Nat.mul_le_mul_left _ hMc).trans hRe) hLe hTen hε hεa₁ hV
  obtain ⟨hcU', hrU', haxU'⟩ := hK.axialMinimiser_spec hSL D' W' (by omega) ((Nat.mul_le_mul_left _ hMc).trans hRe) hLe hTen hε hεa₁ hV'
  have hm₁k : m₁ ≤ S.mT + S.k := hKe.trans heM₁
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) :=
    { sites := W'.sites
      isUnion := W'.isUnion.of_dvd (Scales.grid_side_dvd _ _ hKe)
      mem_of_dinf_le := fun x y hy h => W'.mem_of_dinf_le x y hy (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hKR' (hple hKe)))) }
  rw [hF, hF']
  subst hF
  exact Hcmp hSL ((Nat.mul_le_mul_left 10 (hple hKe)).trans_lt hTen) D D' (by omega) (by omega)
    (((Nat.lt_pow_self (by omega : 1 < S.L)).le.trans (hple (by omega : R₂ ≤ e - m₁))).trans (Nat.le_mul_of_pos_left _ (by omega))) (le_trans (by omega) hLe) hΩ
    (W.supportCollar hR2) Wm hW'W hcU (regularFields_mono hBε hrU) haxU hcU' (regularFields_mono hBε hrU') haxU' hβ (hβc.trans (min_le_right _ _))
    (fun i hi b hb h1 h2 => (hdiff i hi b hb h1 h2).1) hn hJ (fun i hi b hb h1 h2 => (hdiff i hi b hb h1 h2).2) μ ν x l hl hx hxl

end MinimiserConstants

end WilsonLoop

end CoreLean

end
