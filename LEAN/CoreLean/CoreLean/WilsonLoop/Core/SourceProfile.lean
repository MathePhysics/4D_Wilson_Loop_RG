module

public import CoreLean.WilsonLoop.Core.BoxDecay
public import CoreLean.WilsonLoop.Core.PointFamily

/-!
# The profile of the sources of the second link

Core, `prop:chain-excess` (the proof, "The sources of the links") and `prop:membership-moves` (the three kinds of sites).

The sources of a link at a site `x` consist of a part which is small against the profile `2^{-(n-m)}ρ_{0,m}` of the layers, and of a part from the boxes of the treated components, which is not small but decays with the distance from
the boxes. Both carry the ratio of the units of the old and the new sequence.

## Main statements

* `Label.AreSmallOld.sourceProfile`: `(A + B sup_z e^{-c|x-z|_∞/L^n}) (a(x)/a'(x)) 2^{-(n-m)}ρ_{0,m}`.
* `Label.AreSmallOld.exp_mul_sourceProfile_le`: this function with the kernel `e^{-sd(x,y)}`.
* `Label.AreSmallOld.HasProfile.firstBound_le`: the bound of the first configuration.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Cubes LatticePaths

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

section Kernel

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {ρ₀ : ℕ → ℝ} {A B c d r s : ℝ} {x y : Site C.size}

/-- **The profile of the sources of the second link** with the numbers `A` and `B`: `(A + B sup_z e^{-c|x-z|_∞/L^n}) (a(x)/a'(x)) 2^{-(n-m)}ρ_{0,m}`, with the units `a` of the old and `a'` of the new sequence, and the layer `m` of the new sequence. -/
def sourceProfile (ρ₀ : ℕ → ℝ) (c A B : ℝ) (x : Site C.size) : ℝ :=
  (A + B * ℓ.boxDecay P.toOperationParams 𝒳 c x) * ((h𝒳.chainOldSeq hL).spacingAt x / (h𝒳.chainNewSeq hL).spacingAt x) * h𝒳.layerProfile hL ρ₀ x

include h𝒳

/-- The unit of the old sequence is at most that of the new sequence. -/
theorem old_spacingAt_le (x : Site C.size) : (h𝒳.chainOldSeq hL).spacingAt x ≤ (h𝒳.chainNewSeq hL).spacingAt x :=
  DomainSeq.spacingAt_le_of_Ω_subset (D := h𝒳.chainNewSeq hL) (D' := h𝒳.chainOldSeq hL) (fun i ↦ chainOldΩ_subset_chainNewΩ i) x

theorem spacing_ratio_mem (x : Site C.size) : (h𝒳.chainOldSeq hL).spacingAt x / (h𝒳.chainNewSeq hL).spacingAt x ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨div_pos ((h𝒳.chainOldSeq hL).spacingAt_pos x) ((h𝒳.chainNewSeq hL).spacingAt_pos x), (div_le_one ((h𝒳.chainNewSeq hL).spacingAt_pos x)).2 (h𝒳.old_spacingAt_le hL x)⟩

theorem layerProfile_nonneg (hρ : ∀ i, 0 ≤ ρ₀ i) (x : Site C.size) : 0 ≤ h𝒳.layerProfile hL ρ₀ x :=
  mul_nonneg (by positivity) (hρ _)

theorem sourceProfile_nonneg (hρ : ∀ i, 0 ≤ ρ₀ i) (hA : 0 ≤ A) (hB : 0 ≤ B) (x : Site C.size) : 0 ≤ h𝒳.sourceProfile hL ρ₀ c A B x :=
  mul_nonneg (mul_nonneg (add_nonneg hA (mul_nonneg hB boxDecay_nonneg)) (h𝒳.spacing_ratio_mem hL x).1.le) (h𝒳.layerProfile_nonneg hL hρ x)

/-- A larger pair of numbers gives a larger profile. -/
theorem sourceProfile_mono (hρ : ∀ i, 0 ≤ ρ₀ i) {A' B' : ℝ} (hA : A ≤ A') (hB : B ≤ B') (x : Site C.size) : h𝒳.sourceProfile hL ρ₀ c A B x ≤ h𝒳.sourceProfile hL ρ₀ c A' B' x :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add hA (mul_le_mul_of_nonneg_right hB boxDecay_nonneg)) (h𝒳.spacing_ratio_mem hL x).1.le) (h𝒳.layerProfile_nonneg hL hρ x)

/-- A site of a treated component has the profile `ρ_{0,n}`. -/
theorem layerProfile_of_mem (hx : x ∈ ℓ.treatedRegion 𝒳) : h𝒳.layerProfile hL ρ₀ x = ρ₀ n := by
  rw [layerProfile, h𝒳.sc_chainNewSeq_of_mem hL hx, Nat.sub_self, pow_zero, one_mul]

/-- **The profile with the kernel of a move of the site** (Core, `lem:move-sources`(i), `eq:excess-profile`): `e^{-sd}` times the profile at `y` is at most `4L²` times the profile at `x`, for `d(x, y) ≤ d` and `s ≥ 3r/8`. An eighth of the rate `r`
is used for the radii of the layers, an eighth for the two units, and an eighth for the distance from the boxes. -/
theorem exp_mul_sourceProfile_le (hr : 0 < r) (hlog : 16 * Real.log C.L ≤ r * (27 * (C.L : ℝ) ^ C.eM)) (hρ : ∀ i, 0 ≤ ρ₀ i)
    (hprof : ∀ (x y : Site C.size) (d : ℝ), (h𝒳.chainNewSeq hL).siteDist x y ≤ d → Real.exp (-(r / 8) * d) * h𝒳.layerProfile hL ρ₀ y ≤ 4 * h𝒳.layerProfile hL ρ₀ x)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : (h𝒳.chainOldSeq hL).siteDist x y ≤ d) (hs : 3 * r / 8 ≤ s) :
    Real.exp (-s * d) * h𝒳.sourceProfile hL ρ₀ (r / 8) A B y ≤ 4 * (C.L : ℝ) ^ 2 * h𝒳.sourceProfile hL ρ₀ (r / 8) A B x := by
  obtain ⟨O, hO⟩ : ∃ O, O = h𝒳.chainOldSeq hL := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = h𝒳.chainNewSeq hL := ⟨_, rfl⟩
  have hOW : W.siteDist x y ≤ O.siteDist x y := by
    subst hO hW
    exact DomainSeq.siteDist_le_of_Ω_subset (D := h𝒳.chainNewSeq hL) (D' := h𝒳.chainOldSeq hL) (fun i ↦ chainOldΩ_subset_chainNewΩ i) x y
  have hd' : O.siteDist x y ≤ d := hO ▸ hd
  have hd₀ : 0 ≤ d := (O.siteDist_nonneg x y).trans hd'
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hlog' : Real.log C.L ≤ r / 16 * (((27 : ℕ) : ℝ) * (C.L : ℝ) ^ C.eM) := by
    push_cast
    linarith only [hlog]
  -- the units
  have hu : Real.exp (-(r / 8 * d)) * (O.spacingAt y / W.spacingAt y) ≤ (C.L : ℝ) ^ 2 * (O.spacingAt x / W.spacingAt x) := by
    have h₁ : O.spacingAt y ≤ C.L * Real.exp (r / 16 * O.siteDist x y) * O.spacingAt x := O.spacingAt_le_mul_exp hlog' x y
    have h₂ : W.spacingAt x ≤ C.L * Real.exp (r / 16 * W.siteDist y x) * W.spacingAt y := W.spacingAt_le_mul_exp hlog' y x
    rw [W.siteDist_comm y x] at h₂
    have hOx := O.spacingAt_pos x
    have hWx := W.spacingAt_pos x
    have hWy := W.spacingAt_pos y
    have e₁ : Real.exp (r / 16 * O.siteDist x y) ≤ Real.exp (r / 16 * d) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd' (by linarith only [hr]))
    have e₂ : Real.exp (r / 16 * W.siteDist x y) ≤ Real.exp (r / 16 * d) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hOW.trans hd') (by linarith only [hr]))
    have k₁ : O.spacingAt y ≤ C.L * Real.exp (r / 16 * d) * O.spacingAt x := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₁ hL₀.le) hOx.le)
    have k₂ : W.spacingAt x ≤ C.L * Real.exp (r / 16 * d) * W.spacingAt y := h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₂ hL₀.le) hWy.le)
    have hE : Real.exp (-(r / 8 * d)) * (Real.exp (r / 16 * d) * Real.exp (r / 16 * d)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hWy hWx]
    calc Real.exp (-(r / 8 * d)) * O.spacingAt y * W.spacingAt x
        ≤ Real.exp (-(r / 8 * d)) * (C.L * Real.exp (r / 16 * d) * O.spacingAt x) * (C.L * Real.exp (r / 16 * d) * W.spacingAt y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left k₁ (Real.exp_pos _).le) k₂ hWx.le (by positivity)
      _ = Real.exp (-(r / 8 * d)) * (Real.exp (r / 16 * d) * Real.exp (r / 16 * d)) * ((C.L : ℝ) ^ 2 * O.spacingAt x * W.spacingAt y) := by ring
      _ = (C.L : ℝ) ^ 2 * O.spacingAt x * W.spacingAt y := by rw [hE, one_mul]
  -- the distance from the boxes
  have hb : Real.exp (-(r / 8 * d)) * (A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) y) ≤ A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) x := by
    have hOe : O.Ω (n + 1) = ∅ := by
      subst hO
      exact chainOldΩ_of_gt n.lt_succ_self
    have h₁ : Real.exp (-(r / 8 * d)) * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) y ≤ ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) x :=
      exp_mul_boxDecay_le (by linarith only [hr]) ((O.dinf_div_pow_le_siteDist hOe x y).trans hd')
    have h₂ : Real.exp (-(r / 8 * d)) * A ≤ A := mul_le_of_le_one_left hA (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith only [hr]) hd₀)))
    have h₃ := mul_le_mul_of_nonneg_left h₁ hB
    rw [mul_add]
    refine add_le_add h₂ (le_trans (le_of_eq ?_) h₃)
    ring
  have hp := hprof x y d (hW ▸ hOW.trans hd')
  have hp₀ : 0 ≤ h𝒳.layerProfile hL ρ₀ y := h𝒳.layerProfile_nonneg hL hρ y
  have hAB : 0 ≤ A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) y := add_nonneg hA (mul_nonneg hB boxDecay_nonneg)
  have hABx : 0 ≤ A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) x := add_nonneg hA (mul_nonneg hB boxDecay_nonneg)
  have hq (z : Site C.size) : 0 ≤ O.spacingAt z / W.spacingAt z := (div_pos (O.spacingAt_pos z) (W.spacingAt_pos z)).le
  have hexp : Real.exp (-s * d) ≤ Real.exp (-(r / 8 * d)) * Real.exp (-(r / 8 * d)) * Real.exp (-(r / 8) * d) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_right hs hd₀
    linarith only [h]
  rw [sourceProfile, sourceProfile, ← hO, ← hW]
  calc Real.exp (-s * d) * ((A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) y) * (O.spacingAt y / W.spacingAt y) * h𝒳.layerProfile hL ρ₀ y)
      ≤ Real.exp (-(r / 8 * d)) * Real.exp (-(r / 8 * d)) * Real.exp (-(r / 8) * d) * ((A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) y) * (O.spacingAt y / W.spacingAt y) * h𝒳.layerProfile hL ρ₀ y) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg (mul_nonneg hAB (hq y)) hp₀)
    _ = Real.exp (-(r / 8 * d)) * (A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) y) * (Real.exp (-(r / 8 * d)) * (O.spacingAt y / W.spacingAt y)) * (Real.exp (-(r / 8) * d) * h𝒳.layerProfile hL ρ₀ y) := by ring
    _ ≤ (A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) x) * ((C.L : ℝ) ^ 2 * (O.spacingAt x / W.spacingAt x)) * (4 * h𝒳.layerProfile hL ρ₀ x) :=
        mul_le_mul (mul_le_mul hb hu (mul_nonneg (Real.exp_pos _).le (hq y)) hABx) hp (mul_nonneg (Real.exp_pos _).le hp₀) (mul_nonneg hABx (mul_nonneg (by positivity) (hq x)))
    _ = 4 * (C.L : ℝ) ^ 2 * ((A + B * ℓ.boxDecay P.toOperationParams 𝒳 (r / 8) x) * (O.spacingAt x / W.spacingAt x) * h𝒳.layerProfile hL ρ₀ x) := by ring

end Kernel

/-- The factor of the field of the first link in the source of the second link, for the constant `C_fl` of `lem:collar-flow` (Core) and the block size `L`: the field is read also at the sites next to the support of the first link. -/
def _root_.CoreLean.WilsonLoop.FlowNumbers.nearFactor (ν : FlowNumbers) (L : ℕ) (Cfl : ℝ) : ℝ :=
  128 * Real.exp (8 * L * ν.rate) ^ 2 * (1 + Cfl)

theorem _root_.CoreLean.WilsonLoop.FlowNumbers.nearFactor_nonneg {ν : FlowNumbers} {L : ℕ} {Cfl : ℝ} (hCfl : 0 ≤ Cfl) : 0 ≤ ν.nearFactor L Cfl := by
  unfold FlowNumbers.nearFactor; positivity

/-- The factor contains `32 e^{8Lδ}C_fl` and `64 e^{8Lδ}`, and `e^{8Lδ} ≥ 1`. -/
theorem _root_.CoreLean.WilsonLoop.FlowNumbers.le_nearFactor {ν : FlowNumbers} {L : ℕ} {Cfl : ℝ} (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) :
    1 ≤ Real.exp (8 * L * ν.rate) ∧ 32 * (Real.exp (8 * L * ν.rate) * Cfl) ≤ ν.nearFactor L Cfl ∧ 64 * Real.exp (8 * L * ν.rate) ≤ ν.nearFactor L Cfl := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (8 * L * ν.rate) := ⟨_, rfl⟩
  have h₁ : 1 ≤ E := hE ▸ Real.one_le_exp (by positivity)
  have h₂ : E ≤ E ^ 2 := le_self_pow₀ h₁ two_ne_zero
  have h₃ : E * Cfl ≤ E ^ 2 * Cfl := mul_le_mul_of_nonneg_right h₂ hCfl
  have h₄ : 0 ≤ E * Cfl := mul_nonneg (zero_le_one.trans h₁) hCfl
  rw [FlowNumbers.nearFactor, ← hE]
  refine ⟨h₁, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, h₄]

/-! ### The first link -/

section First

variable [NeZero N] [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Y₁ : Finset (Site C.size)} {Z : ℓ.ChainCentre G}
  {ρ₀ : ℕ → ℝ} {cb : ℝ} {𝔄 : Form1 N C.size} {A : ℓ.ChainArguments N} {J : LinkArgument N C.toScales} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {χ₂ : Site C.size → ℝ} {𝒜 : Form1 N C.size}

omit [CompactSpace G.carrier] in
omit [NeZero N] in
/-- **The sources of the first configuration are bounded by the profile** (Core, the proof of `prop:chain-excess`, the source `S₃`): at most `4((1 + C_l)c_b + C_ςe^{r/4}b(y))` times the profile of the layers, where `b` is the decay from the boxes. -/
theorem HasProfile.firstSource_le (hP : h𝒳.HasProfile hL 𝔫 ν.βd Y Y₂ Z ρ₀ cb 𝔄 A J χ₂ 𝒜) {Cl e₃ Cς : ℝ} (hCl : 0 ≤ Cl) (hcb : 0 ≤ cb) (he : 0 ≤ e₃) (heς : e₃ ≤ Cς * ρ₀ n) (hr : 0 < ν.rate) (hρ : ∀ i, 0 ≤ ρ₀ i)
    (hprof : ∀ (x y : Site C.size) (d : ℝ), (h𝒳.chainNewSeq hL).siteDist x y ≤ d → Real.exp (-(ν.rate / 8) * d) * h𝒳.layerProfile hL ρ₀ y ≤ 4 * h𝒳.layerProfile hL ρ₀ x)
    (hCς : 0 ≤ Cς) (y : Site C.size) :
    let 𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)
    𝔖.weightedUnitNorm ν.rate ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig 𝔄 y + Cl * 𝔖.unitNormOn (𝔖.boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig A.form₃ y +
        e₃ * 𝔖.bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ 𝔖.Y)) y ≤
      4 * (((1 + Cl) * cb + Cς * Real.exp (ν.rate / 4) * ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y) * h𝒳.layerProfile hL ρ₀ y) := by
  intro 𝔖₀
  obtain ⟨𝔖, h𝔖⟩ : ∃ 𝔖, 𝔖 = 𝔖₀ := ⟨_, rfl⟩
  have hdist (z : Site C.size) : (h𝒳.chainNewSeq hL).siteDist y z ≤ 𝔖.D'.siteDist y z := by
    subst h𝔖
    exact DomainSeq.siteDist_le_of_Ω_subset (D := h𝒳.chainNewSeq hL) (LocalisedSetting.Ω_subset _) y z
  have hp₀ : 0 ≤ h𝒳.layerProfile hL ρ₀ y := h𝒳.layerProfile_nonneg hL hρ y
  have hker (z : Site C.size) : Real.exp (-ν.rate * 𝔖.D'.siteDist y z) * (cb * h𝒳.layerProfile hL ρ₀ z) ≤ 4 * cb * h𝒳.layerProfile hL ρ₀ y := by
    have h₀ : 0 ≤ 𝔖.D'.siteDist y z := 𝔖.D'.siteDist_nonneg y z
    have h₁ : Real.exp (-ν.rate * 𝔖.D'.siteDist y z) ≤ Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hr]) h₀)
    have h₂ := hprof y z _ (hdist z)
    calc Real.exp (-ν.rate * 𝔖.D'.siteDist y z) * (cb * h𝒳.layerProfile hL ρ₀ z)
        ≤ Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z) * (cb * h𝒳.layerProfile hL ρ₀ z) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hcb (h𝒳.layerProfile_nonneg hL hρ z))
      _ = cb * (Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z) * h𝒳.layerProfile hL ρ₀ z) := by ring
      _ ≤ cb * (4 * h𝒳.layerProfile hL ρ₀ y) := mul_le_mul_of_nonneg_left h₂ hcb
      _ = 4 * cb * h𝒳.layerProfile hL ρ₀ y := by ring
  have hc₀ : 0 ≤ 4 * cb * h𝒳.layerProfile hL ρ₀ y := mul_nonneg (by linarith only [hcb]) hp₀
  -- the move of the argument
  have h₁ : 𝔖.weightedUnitNorm ν.rate ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig 𝔄 y ≤ 4 * cb * h𝒳.layerProfile hL ρ₀ y :=
    (LocalisedSetting.weightedUnitNorm_le_iff hc₀).2 fun z hz ↦ (mul_le_mul_of_nonneg_left (by subst h𝔖; exact hP.move_le z hz) (Real.exp_pos _).le).trans (hker z)
  -- the boundary field
  have h₂ : 𝔖.unitNormOn (𝔖.boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig A.form₃ y ≤ 4 * cb * h𝒳.layerProfile hL ρ₀ y := by
    refine (LocalisedSetting.unitNormOn_le_iff hc₀).2 fun z hz ↦ (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans (hker z)
    obtain ⟨hz₁, hz₂⟩ := mem_inter.1 hz
    subst h𝔖
    refine (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hP.first_le z hz₁ (siteNbhd_mono Subset.rfl ?_ hz₂))
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  -- the boxes
  have h₃ : e₃ * 𝔖.bondDecay ν.rate ℓ.ord_le (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ 𝔖.Y)) y ≤
      4 * (Cς * Real.exp (ν.rate / 4) * ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y) * h𝒳.layerProfile hL ρ₀ y := by
    have hB₀ : 0 ≤ ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y := boxDecay_nonneg
    have hR₀ : 0 ≤ 4 * (Cς * Real.exp (ν.rate / 4) * ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y) * h𝒳.layerProfile hL ρ₀ y := by positivity
    rcases he.eq_or_lt with h0 | he₀
    · rw [← h0, zero_mul]
      exact hR₀
    rw [← le_div_iff₀' he₀]
    refine Real.sSup_le (fun t ht ↦ ?_) (div_nonneg hR₀ he)
    obtain ⟨b, hb, rfl⟩ := ht
    rw [le_div_iff₀' he₀]
    obtain ⟨z, hz⟩ : ∃ z, z = (C.cells n ℓ.ord_le).centre b.2 := ⟨_, rfl⟩
    obtain ⟨w, hw, hzw⟩ : ∃ w ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳, Blocks.dinf z w ≤ C.L ^ n := by
      rcases Scales.mem_bondsMeeting.1 (show b ∈ C.bondsMeeting n ℓ.ord_le _ from hb) with h | h
      · exact ⟨_, (mem_inter.1 h).1, by rw [hz, Blocks.dinf_self]; exact Nat.zero_le _⟩
      · exact ⟨_, (mem_inter.1 h).1, hz ▸ (C.cells n ℓ.ord_le).dinf_centre_add_unit_le b.2 b.1⟩
    have hLn : 0 < C.L ^ n := pow_pos C.L_pos n
    have hzT : z ∈ ℓ.treatedRegion 𝒳 := by
      obtain ⟨X, hX, hwX⟩ := mem_treatedBoxRegion.1 hw
      have hX' := h𝒳 X hX
      have hw₀ : w ∈ ℓ.oldNbhd X (n - 1) 0 := hX'.oldNbhd_subset_oldNbhd hX'.isActive.oldOrder_lt_baseOrder.le (by have := hX'.isActive.baseOrder_add_one_lt; omega) (by have := hX'.isActive.baseOrder_add_one_lt; omega) (by norm_num) hwX
      by_contra hzT
      have hd := hX'.distGE_oldNbhd_last_compl w hw₀ z (mem_compl.2 fun h ↦ hzT (mem_treatedRegion.2 ⟨X, hX, h⟩))
      rw [Blocks.dinf_comm] at hd
      have hMR : 1 * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
      omega
    have hd₀ : 0 ≤ 𝔖.D'.siteDist y z := 𝔖.D'.siteDist_nonneg y z
    have hWe : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := by rw [chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)]
    have hLr : (0 : ℝ) < (C.L : ℝ) ^ n := by exact_mod_cast hLn
    have hyw : (Blocks.dinf y w : ℝ) / (C.L : ℝ) ^ n ≤ 𝔖.D'.siteDist y z + 1 := by
      have k₁ : (Blocks.dinf y w : ℝ) ≤ Blocks.dinf y z + (C.L : ℝ) ^ n := by exact_mod_cast (Blocks.dinf_triangle y z w).trans (Nat.add_le_add_left hzw _)
      have k₂ := ((h𝒳.chainNewSeq hL).dinf_div_pow_le_siteDist hWe y z).trans (hdist z)
      rw [div_le_iff₀ hLr] at k₂ ⊢
      linarith only [k₁, k₂]
    have hb₁ : Real.exp (-(ν.rate / 8 * (𝔖.D'.siteDist y z + 1))) ≤ ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y :=
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hyw (by linarith only [hr])))).trans (exp_le_boxDecay hw)
    have hb₂ : Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z) * ρ₀ n ≤ 4 * h𝒳.layerProfile hL ρ₀ y := by
      have h := hprof y z _ (hdist z)
      rwa [h𝒳.layerProfile_of_mem hL hzT] at h
    have hsplit : Real.exp (-ν.rate * 𝔖.D'.siteDist y z) ≤ Real.exp (ν.rate / 4) * Real.exp (-(ν.rate / 8 * (𝔖.D'.siteDist y z + 1))) * Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h := mul_nonneg hr.le hd₀
      linarith only [h, hr]
    calc e₃ * Real.exp (-ν.rate * 𝔖.D'.siteDist y ((C.cells n ℓ.ord_le).centre b.2))
        ≤ Cς * ρ₀ n * (Real.exp (ν.rate / 4) * Real.exp (-(ν.rate / 8 * (𝔖.D'.siteDist y z + 1))) * Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z)) := by
          rw [← hz]
          exact mul_le_mul heς hsplit (Real.exp_pos _).le (mul_nonneg hCς (hρ n))
      _ = Cς * Real.exp (ν.rate / 4) * Real.exp (-(ν.rate / 8 * (𝔖.D'.siteDist y z + 1))) * (Real.exp (-(ν.rate / 8) * 𝔖.D'.siteDist y z) * ρ₀ n) := by ring
      _ ≤ Cς * Real.exp (ν.rate / 4) * ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y * (4 * h𝒳.layerProfile hL ρ₀ y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hCς (Real.exp_pos _).le)) hb₂ (mul_nonneg (Real.exp_pos _).le (hρ n)) (mul_nonneg (mul_nonneg hCς (Real.exp_pos _).le) hB₀)
      _ = _ := by ring
  rw [← h𝔖]
  have h₄ := mul_le_mul_of_nonneg_left h₂ hCl
  linarith only [h₁, h₃, h₄]

end First

end CoreLean.WilsonLoop.Label.AreSmallOld

end
