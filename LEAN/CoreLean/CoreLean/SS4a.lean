module

public import CoreLean.SS3
public import CoreLean.HolderTelescope

@[expose] public section

/-! # `prop:space-stability`, SS4a: the covariant differences along a shortest path

Proof of `prop:space-stability`(i), "The second entry": "let `x`, `x'` be a pair of sites and `γ` a shortest path as in
Definition `def:local-divergence-form`, for the plaquettes `p_{μν}(x)` and `p_{μν}(x')`. Summing the covariant
differences along `γ` we get `‖Ad_{U(γ)}𝔷_μ(x') − 𝔷_μ(x)‖ ≤ |x − x'|₁‖∇_U𝔷‖_∞`." The sites of `γ` and their translates by
an offset of the box lie in the box of the pair (`pairBox_offset`, the proof of `shortest_pairBox` with the offset), so
each bond difference of `γ` is `a₀` times a component of `∇_U𝔷` whose cell lies in `X`; `Transports.telescope_le`
with `C = 1` (`U ∈ G`) sums them (`path_difference_le`). Here `|x − x'|₁ = a₀d`, `d` the number of bonds of `γ`.
* `pairBox_offset`, `unit_eq_single`, `ladderIn_of_pairBox`, `path_difference_le`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- **A site between the two sites of a pair, translated by an offset of the box, lies in the box.** -/
theorem pairBox_offset {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {o : Fin 4 → ℤ} (ho : o ∈ O)
    {x x' p : Site (SequenceAverages.N0 S)} (hp : Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x')
    (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S) :
    S.ef (p + fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ pairBox S O hO x x' := by
  have hbet : ∀ ν, min 0 (x' ν - x ν).valMinAbs ≤ (p ν - x ν).valMinAbs ∧
      (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs := fun ν =>
    valMinAbs_between (Transports.coord_between hp ν)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Blocks.cd_le_d1 x x' ν)) hn)
  have hinf : ∀ ν, O.inf' hO (fun o => o ν) ≤ o ν := fun ν => Finset.inf'_le (fun o => o ν) ho
  have hsup : ∀ ν, o ν ≤ O.sup' hO (fun o => o ν) := fun ν => Finset.le_sup' (fun o => o ν) ho
  set Y : Fin 4 → ℤ := fun ν => ((x ν).val : ℤ) + (p ν - x ν).valMinAbs + o ν with hY
  have hproj : WalkFamilies.projZ S Y = p + fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    funext ν
    simp only [WalkFamilies.projZ, hY, Pi.add_apply]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have ha := a0_pos S
  simp only [pairBox, mem_ofPred_eq]
  refine ⟨fun ν => a0 S * (Y ν : ℝ), fun ν => ⟨?_, ?_⟩, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have h1 : min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ (p ν - x ν).valMinAbs + o ν := by
      linarith only [(hbet ν).1, hinf ν]
    have h1' : ((min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) : ℤ) : ℝ) ≤
        (((p ν - x ν).valMinAbs + o ν : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [hY]; push_cast at h1' ⊢; linarith only [h1']
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have h1 : (p ν - x ν).valMinAbs + o ν ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) := by
      linarith only [(hbet ν).2, hsup ν]
    have h1' : (((p ν - x ν).valMinAbs + o ν : ℤ) : ℝ) ≤
        ((max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [hY]; push_cast at h1' ⊢; linarith only [h1']
  · funext ν
    rw [← hproj, WalkFamilies.ef_proj]
    simp only [a0]
    ring_nf

theorem unit_eq_single (μ : Fin 4) :
    (fun ν => (((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ZMod (SequenceAverages.N0 S))) = unit _ μ := by
  funext ν
  simp only [unit, Pi.single_apply]
  split_ifs <;> simp

/-- **The squares between a shortest path whose box lies in `X` and its translate by an offset of the box lie in `X`.** -/
theorem ladderIn_of_pairBox {X : Set (Tor (ellT S.L S.mT))} {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    (h0 : (0 : Fin 4 → ℤ) ∈ O) {o : Fin 4 → ℤ} (ho : o ∈ O) {x x' : Site (SequenceAverages.N0 S)}
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsShortest x x' γ)
    (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S) (hbox : pairBox S O hO x x' ⊆ X) :
    LadderIn (fineSet S X) (fun ν => ((o ν : ℤ) : ZMod (SequenceAverages.N0 S))) γ := by
  have e0 : ∀ p : Site (SequenceAverages.N0 S),
      (p + fun ν => (((0 : Fin 4 → ℤ) ν : ℤ) : ZMod (SequenceAverages.N0 S))) = p := fun p => by
    funext ν; simp
  intro t ht
  obtain ⟨hs, hp⟩ := Transports.between_of_shortest hγ t ht
  have a1 := pairBox_offset S hO h0 hs hn
  have a2 := pairBox_offset S hO h0 hp hn
  rw [e0] at a1 a2
  exact ⟨hbox a1, hbox a2, hbox (pairBox_offset S hO ho hs hn), hbox (pairBox_offset S hO ho hp hn)⟩

/-- **The covariant differences of a component of a `1`-form along a path whose squares with `e_μ` lie in `X`.** -/
theorem path_difference_le {X : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) (z : Form1 N (SequenceAverages.N0 S)) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsPath x γ)
    (hL : LadderIn (fineSet S X) (unit _ μ) γ) :
    ‖Ad (U.hol γ) (z μ (Transports.pend x γ)) - z μ x‖ ≤ a0 S * γ.length * supGradOn S X U z := by
  have ha := a0_pos S
  have hgrad : ∀ (κ : Fin 4) (w : Site (SequenceAverages.N0 S)), w ∈ fineSet S X → w + unit _ κ ∈ fineSet S X →
      w + unit _ μ ∈ fineSet S X → w + unit _ κ + unit _ μ ∈ fineSet S X →
      ‖Ad (U κ w) (z μ (w + unit _ κ)) - z μ w‖ ≤ a0 S * supGradOn S X U z := fun κ w h1 h2 h3 h4 => by
    have hg : ‖Transports.gradU (aC S) U z (κ, μ) w‖ ≤ supGradOn S X U z :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (f := fun q => ‖Transports.gradU (aC S) U z (q.1, q.2.1) q.2.2‖)
        (a := (κ, μ, w)) ⟨h1, h2, h3, h4⟩
    have e : ‖Ad (U κ w) (z μ (w + unit _ κ)) - z μ w‖ = a0 S * ‖Transports.gradU (aC S) U z (κ, μ) w‖ := by
      show _ = a0 S * ‖(aC S)⁻¹ • (Ad (U κ w) (z μ (w + unit _ κ)) - z μ w)‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_inv_cancel_left₀ ha.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_left hg ha.le
  have hbond : ∀ b ∈ γ, ‖Transports.bondDiff U (z μ) b‖ ≤ a0 S * supGradOn S X U z := by
    intro b hb
    obtain ⟨hs1, hp1, hs2, hp2⟩ := hL b hb
    obtain ⟨y, κ, s⟩ := b
    cases s
    · -- a negative bond: `b⁺ = y − e_κ`
      have hpl : Bond.plus ⟨y, κ, false⟩ = y - unit _ κ := by simp [Bond.plus]
      rw [hpl] at hp1 hp2
      have hy : y - unit _ κ + unit _ κ = y := sub_add_cancel _ _
      have e : Transports.bondDiff U (z μ) ⟨y, κ, false⟩ =
          -Ad ((U κ (y - unit _ κ))⁻¹) (Ad (U κ (y - unit _ κ)) (z μ (y - unit _ κ + unit _ κ)) -
            z μ (y - unit _ κ)) := by
        simp only [Transports.bondDiff, Config.val, Bool.false_eq_true, ↓reduceIte, hpl, hy, Ad_sub,
          ← Ad_mul, inv_mul_cancel, Ad_one]
        abel
      rw [e, norm_neg, GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hU _ _))]
      refine hgrad κ (y - unit _ κ) hp1 (by rw [hy]; exact hs1) hp2 ?_
      rw [hy]; exact hs2
    · have hpl : Bond.plus ⟨y, κ, true⟩ = y + unit _ κ := by simp [Bond.plus]
      rw [hpl] at hp1 hp2
      have e : Transports.bondDiff U (z μ) ⟨y, κ, true⟩ = Ad (U κ y) (z μ (y + unit _ κ)) - z μ y := by
        simp [Transports.bondDiff, Config.val, hpl]
      rw [e]
      exact hgrad κ y hs1 hp1 hs2 hp2
  have htel := Transports.telescope_le U (z μ) (C := 1) γ x 1 hγ fun π _ Z => by
    rw [Ad_one, one_mul, GaugeGroup.opNorm_Ad (hU.hol_mem π)]
  rw [Ad_one, one_mul] at htel
  refine htel.trans ?_
  have hsum := List.sum_le_card_nsmul (γ.map fun b => ‖Transports.bondDiff U (z μ) b‖) (a0 S * supGradOn S X U z)
    (fun t ht => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      exact hbond b hb)
  rw [List.length_map, nsmul_eq_mul] at hsum
  have e : (γ.length : ℝ) * (a0 S * supGradOn S X U z) = a0 S * γ.length * supGradOn S X U z := by ring
  linarith only [hsum, e]

end RetainedSmallField
end CoreLean

end
