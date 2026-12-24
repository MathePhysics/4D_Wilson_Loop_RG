module

public import CoreLean.BlockInverseTransfer

@[expose] public section

/-! # `lem:block-inverse-walks`: two auxiliary facts

* `qu_U`, `qu_loc`, `admissible_Qu_of_QY`: the membership of `𝔔_u(□, r)` depends on the configuration only, and on the
  bonds of `□̃^{r+9}` only; a quadruple admissible for `𝔔_Y` is admissible for `𝔔_u` (`𝔔_Y(□, 0) ⊂ 𝔔_u(□)`, and
  `𝔔_u(□, r)` is everything for `r ≥ 1`). These are the hypotheses `h𝔔U`, `h𝔔loc` of `transfer_inverse`.
* `zop_off`, `restr_zsum_eq` (P3 at the level of operators): on the bonds with the first end in `□̃⁰` the complement
  terms `𝒵_{□'}` with `□̃'⁹ ⊄ □̃^{32L}` vanish, so `1_□(Σ_{□' ∈ I_□}𝒵_{□'})1_□ = 1_□(Σ_{□'}𝒵_{□'})1_□`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity
open scoped Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The membership of `𝔔_u(□, r)` depends on the configuration only. -/
lemma qu_U (ccube : ℝ) (q : Cube S hM hR) (r : ℕ) (Φ Φ' : Quad S N) (h : Φ.U = Φ'.U) :
    Φ ∈ Qu (hM := hM) (hR := hR) G ccube q r ↔ Φ' ∈ Qu (hM := hM) (hR := hR) G ccube q r := by
  unfold Qu QSmall
  split_ifs
  · simp only [Set.mem_setOf_eq, h]
  · exact Iff.rfl

/-- The membership of `𝔔_u(□, r)` depends on the configuration on the bonds of `□̃^{r+9}` only. -/
lemma qu_loc (ccube : ℝ) (q : Cube S hM hR) (r : ℕ) (Φ Φ' : Quad S N) (h : Φ.EqOn Φ' (enl q (r + 9))) :
    Φ ∈ Qu (hM := hM) (hR := hR) G ccube q r ↔ Φ' ∈ Qu (hM := hM) (hR := hR) G ccube q r := by
  unfold Qu QSmall
  split_ifs with hr
  · subst hr
    rw [zero_add] at h
    have hU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → Φ.U μ x = Φ'.U μ x :=
      fun μ x hx hx' => (h.2.1 μ x hx hx').1
    constructor
    · rintro ⟨α, α₁, h0, h1, hlt, U0, B, hUB, hSW⟩
      exact ⟨α, α₁, h0, h1, hlt, U0, B, fun μ x hx hx' => (hU μ x hx hx').symm.trans (hUB μ x hx hx'), hSW⟩
    · rintro ⟨α, α₁, h0, h1, hlt, U0, B, hUB, hSW⟩
      exact ⟨α, α₁, h0, h1, hlt, U0, B, fun μ x hx hx' => (hU μ x hx hx').trans (hUB μ x hx hx'), hSW⟩
  · exact Iff.rfl

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **A quadruple admissible for `𝔔_Y` is admissible for `𝔔_u`.** -/
lemma admissible_Qu_of_QY {ccube cE : ℝ} {RX : ℕ} {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (h : Admissible hD RW (QY (hM := hM) (hR := hR) G ccube cE RX) Y Φ) :
    Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) Y Φ := fun q r hq hr hsub => by
  have h' := h q r hq hr hsub
  unfold Qu
  unfold QY at h'
  split_ifs with h0
  · rw [if_pos h0] at h'
    exact h'.1
  · exact Set.mem_univ _

variable [NeZero N] {G} (hG : G.LieInput)

include hD in
/-- **The complement terms outside `I_□` vanish at the bonds with the first end in `□̃⁰`.** -/
lemma zop_off (m : ℝ) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q q' : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hq' : (toDomainsDirichlet S hM hR hD).InD q')
    (hout : ¬ enl q' 9 ⊆ enl q (32 * S.L)) {c : LBond S} (hc : cm c ∈ enl q 0) (f : LBond S → Mat) :
    zop hG m hD q' f c = 0 := by
  have h0 : hWDir S hM hR hD q' (cm c) = 0 := by
    by_contra hne
    exact hout (zop_walk_sub hD (RW := RW) hsepR hq hq' hc hne)
  rw [zop_apply, zcoef, h0]
  simp

/-- **`1_□(Σ_{I_□}𝒵)1_□ = 1_□(Σ𝒵)1_□`** on a set `T` of bonds with the first ends in `□̃⁰`. -/
theorem restr_zsum_eq (m : ℝ) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (T : Set (LBond S)) (hT : ∀ c ∈ T, cm c ∈ enl q 0) :
    (restrBonds T).comp ((∑ q' ∈ Finset.univ.filter
        (fun q' : {q' : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q'} => enl q'.1 9 ⊆ enl q (32 * S.L)),
        zop hG m hD q'.1).comp (restrBonds T)) =
      (restrBonds T).comp ((zsum hG m hD).comp (restrBonds T)) := by
  ext1 f
  funext c
  simp only [ContinuousLinearMap.comp_apply, restr_apply]
  split_ifs with hc
  · rw [zsum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q' _ hq' => ?_)
    have hout : ¬ enl q'.1 9 ⊆ enl q (32 * S.L) := fun h =>
      hq' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact zop_off hG m hsepR hq q'.2 hout (hT c hc) _
  · rfl

end WalkFamilies
end CoreLean

end
