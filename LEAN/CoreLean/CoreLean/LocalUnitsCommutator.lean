module

public import CoreLean.LocalUnitsUnitBound
public import CoreLean.WalkVecKSite
public import CoreLean.WalkVecConstr
public import CoreLean.WalkConstrLocal

@[expose] public section

/-! # `lem:local-units`(iii): `lem:vector-commutator`(i) with hypotheses near the bond

BALABAN_CORE.tex, l. 10051: "For the commutator we use Lemma `vector-commutator`(i), whose proof uses the configuration
on `□̃⁵` only". The Lean form of that lemma (`retained_vector_commutator_pointwise_of_inputs`, through `commDD_site` and
`comm_constraint_bound`) assumes the link bound `‖Ad_{𝐔(b)}^{±1}‖ ≤ 2` at every bond and the kernel bound of `Q` at
every box. Its proof uses the links at the bonds based within `|·|_∞ ≤ 2` of the site, and the kernel bound at the boxes
`c ∋ (x, μ)` (at the other boxes it gives only `Q(B*)(c) = 0` for the form `B*` of one bond, which is the locality
`Qat_congrB`). Here: the product commutators with the links near `x` only (`commDD_site_loc`, from `commDD_site` at the
configuration `cutCfg U x`, equal to `𝐔` near `x` and to `1` elsewhere, and the locality `commDD_cut`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators WalkCommutators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The configuration `𝐔` near `x`**: `𝐔` on the bonds based within `|·|_∞ ≤ 2` of `x`, `1` on the others. -/
def cutCfg {n : ℕ} [NeZero n] (U : Config N n) (x : Site n) : Config N n :=
  fun μ z => if Blocks.dinf z x ≤ 2 then U μ z else 1

/-- The shifts of the differences at `cutCfg U x` are those at `𝐔` at the sites within `|·|_∞ ≤ 1` of `x`. -/
lemma sD_cut (T : SeqDom) (b : Bool) (U : Config N (SequenceAverages.N0 T)) (κ : Fin 4)
    (x z : Site (SequenceAverages.N0 T)) (hz : Blocks.dinf z x ≤ 1) :
    (sD b (cutCfg U x) κ).W z = (sD b U κ).W z := by
  cases b
  · show (cutCfg U x).val ⟨z, κ, false⟩ = U.val ⟨z, κ, false⟩
    have h1 : Blocks.dinf (z - unit _ κ) x ≤ 2 := by
      have h2 := Blocks.dinf_triangle (z - unit _ κ) z x
      have h3 : Blocks.dinf (z - unit _ κ) z ≤ 1 := by
        have := SFBounds.dinf_add_unit' T (z - unit _ κ) κ
        rwa [sub_add_cancel, Blocks.dinf_comm] at this
      omega
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte, cutCfg, if_pos h1]
  · show cutCfg U x κ z = U κ z
    simp only [cutCfg, if_pos (show Blocks.dinf z x ≤ 2 by omega)]

lemma sD_cut_σ {n : ℕ} [NeZero n] (b : Bool) (U : Config N n) (κ : Fin 4) (x : Site n) :
    (sD b (cutCfg U x) κ).σ = (sD b U κ).σ := by
  cases b <;> rfl

/-- **`commDD` at `x` reads the links near `x` only.** -/
lemma commDD_cut (T : SeqDom) (a : ℂ) (h : Site (SequenceAverages.N0 T) → ℂ)
    (u : Site (SequenceAverages.N0 T) → Mat) (U : Config N (SequenceAverages.N0 T)) (x : Site (SequenceAverages.N0 T))
    (b₁ : Bool) (κ₁ : Fin 4) (b₂ : Bool) (κ₂ : Fin 4) :
    commDD a (sD b₁ (cutCfg U x) κ₁) (sD b₂ (cutCfg U x) κ₂) h u x =
      commDD a (sD b₁ U κ₁) (sD b₂ U κ₂) h u x := by
  have hσ1 := sD_cut_σ b₁ U κ₁ x
  have hσ2 := sD_cut_σ b₂ U κ₂ x
  have hx0 : Blocks.dinf x x ≤ 1 := by rw [SFBounds.dinf_self'']; omega
  have hx1 : Blocks.dinf ((sD b₁ U κ₁).σ x) x ≤ 1 := by rw [sD_σ]; exact dinf_shv_le T b₁ κ₁ x
  have hW1 := sD_cut T b₁ U κ₁ x x hx0
  have hW2 := sD_cut T b₂ U κ₂ x x hx0
  have hW2' := sD_cut T b₂ U κ₂ x _ hx1
  simp only [commDD, Pi.sub_apply, mulF, Shift.D, Shift.T, hσ1, hσ2, hW1, hW2, hW2']

/-- **One product commutator of `K(h)` at a site, with the links near the site only** (`commDD_site` at `cutCfg U x`). -/
theorem commDD_site_loc (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T))
    (h : Site (SequenceAverages.N0 T) → ℝ) (u : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T))
    (b₁ : Bool) (κ₁ : Fin 4) (b₂ : Bool) (κ₂ : Fin 4) {a m m₂ G : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hlink : ∀ μ z (Z : Mat), Blocks.dinf z x ≤ 2 → ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : ∀ b κ z, |h (z + sh b κ) - h z| ≤ a * m)
    (h2 : |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x| ≤ a ^ 2 * m₂)
    (hG : ∀ ν z, Blocks.dinf z x ≤ 2 → ‖Dfw (a : ℂ) U ν u z‖ ≤ G) :
    ‖commDD (a : ℂ) (sD b₁ U κ₁) (sD b₂ U κ₂) (fun z => ((h z : ℝ) : ℂ)) u x‖ ≤ 8 * m * (2 * G) + m₂ * ‖u x‖ := by
  have hlink' : ∀ μ z (Z : Mat), ‖Ad (cutCfg U x μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (cutCfg U x μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    intro μ z Z
    by_cases hz : Blocks.dinf z x ≤ 2
    · simp only [cutCfg, if_pos hz]
      exact hlink μ z Z hz
    · simp only [cutCfg, if_neg hz, inv_one, Ad_one]
      constructor <;> linarith [norm_nonneg Z]
  have hG' : ∀ ν z, Blocks.dinf z x ≤ 2 → ‖Dfw (a : ℂ) (cutCfg U x) ν u z‖ ≤ G := by
    intro ν z hz
    have e : Dfw (a : ℂ) (cutCfg U x) ν u z = Dfw (a : ℂ) U ν u z := by
      simp only [Dfw, cutCfg, if_pos hz]
    rw [e]
    exact hG ν z hz
  have H := commDD_site T (cutCfg U x) h u x b₁ κ₁ b₂ κ₂ ha hm hlink' h1 h2 hG'
  rwa [commDD_cut] at H

end WalkLocal
end CoreLean

end
