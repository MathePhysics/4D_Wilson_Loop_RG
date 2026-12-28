module

public import CoreLean.ParamZ
public import CoreLean.RetainedPairGeometry
public import CoreLean.BlockInverseGamFam

@[expose] public section

/-! # The bonds of `Z(σ)` are interior bonds of every set containing `Y(σ)`

`Z(σ)` consists of the points of the cubes `□̃⁴` of cubes `□` of `𝒟` with `□̃⁹ ⊂ Y(σ)`. A bond of `Z(σ)` therefore has
its first end in `□̃⁴`, and the sites of its six plaquettes are at most two unit steps away, in `□̃⁶ ⊂ □̃⁹ ⊂ Y(σ)`
(`enl_succ_of_dinf`). So it is an interior bond of every set `W ⊃ Y(σ)` (`Z_bond_interior`). Likewise a bond whose six
plaquettes lie in a set `X ⊂ W` is an interior bond of `W` (`six_interior`).
* `enl_step`, `Z_bond_interior`, `six_interior`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators RetainedSmallField
  LatticePaths

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **A unit step from `□̃^r` lands in `□̃^{r+1}`.** -/
theorem enl_step (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} {r : ℕ} {z : Site (SequenceAverages.N0 S)} (hz : z ∈ enl q r)
    (ν : Fin 4) : z + unit _ ν ∈ enl q (r + 1) ∧ z - unit _ ν ∈ enl q (r + 1) := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have h2 : (1 : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
    have := one_le_pow₀ (n := (q.1 : ℕ) + 2) hL; linarith
  refine ⟨enl_succ_of_dinf hM3 hz ?_, enl_succ_of_dinf hM3 hz ?_⟩
  · have : (Blocks.dinf (z + unit _ ν) z : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit z ν
    linarith
  · have : (Blocks.dinf (z - unit _ ν) z : ℝ) ≤ 1 := by exact_mod_cast dinf_sub_unit z ν
    linarith

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}

/-- **A bond of `Z(σ)` is an interior bond of `W`**, if `W` contains the enlargements `□^{(9)} ⊂ Y(σ)` of the walk
cubes. -/
theorem Z_bond_interior_cubes (hM3 : 3 ≤ S.mM) {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))}
    {W : Set (Site (SequenceAverages.N0 S))} (hW : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
      enl q 9 ⊆ YSigma (S := S) m n Yc σ → enl q 9 ⊆ W) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ) :
    IsInteriorBond S W μ x := by
  obtain ⟨⟨q, hq, hY, x', hx', hxe⟩, -⟩ := hx
  have hx4 : x ∈ enl q 4 := by
    show dist (S.ef x) _ ≤ _
    rw [← hxe]; exact hx'
  have hin : ∀ {z : Site (SequenceAverages.N0 S)} {r : ℕ}, r ≤ 9 → z ∈ enl q r → z ∈ W := fun hr hz =>
    hW q hq hY (CoreLean.WalkFamilies.enl_mono q hr hz)
  have hμ := enl_step hM3 hx4 μ
  refine ⟨⟨hin (by norm_num) hx4, hin (by norm_num) hμ.1⟩, fun ν _ => ?_⟩
  have hν := enl_step hM3 hx4 ν
  have hμν := enl_step hM3 hμ.1 ν
  have hνμ := enl_step hM3 hν.2 μ
  refine ⟨⟨hin (by norm_num) hx4, hin (by norm_num) hμ.1, hin (by norm_num) hν.1, hin (by norm_num) hμν.1⟩,
    ⟨hin (by norm_num) hν.2, hin (by norm_num) hνμ.1, ?_, ?_⟩⟩
  · rw [sub_add_cancel]; exact hin (by norm_num) hx4
  · have e : x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ := by abel
    rw [e]; exact hin (by norm_num) hμ.1

/-- **A bond of `Z(σ)` is an interior bond of every set containing `Y(σ)`.** -/
theorem Z_bond_interior (hM3 : 3 ≤ S.mM) {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))}
    {W : Set (Site (SequenceAverages.N0 S))} (hW : YSigma (S := S) m n Yc σ ⊆ W) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ) :
    IsInteriorBond S W μ x :=
  Z_bond_interior_cubes hM3 (fun _ _ h => h.trans hW) hx

/-- **A bond whose six plaquettes lie in `X ⊂ W` is an interior bond of `W`.** -/
theorem six_interior {W X : Set (Site (SequenceAverages.N0 S))} (hXW : X ⊆ W) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : SupportCont.Six (PlaqIn X) μ x) : IsInteriorBond S W μ x := by
  have hP : ∀ {ν : Fin 4} {y : Site (SequenceAverages.N0 S)}, PlaqIn X ν μ y → PlaqIn W μ ν y := fun hp =>
    ⟨hXW hp.1, hXW hp.2.2.1, hXW hp.2.1, by rw [add_right_comm]; exact hXW hp.2.2.2⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := ⟨if μ = 0 then 1 else 0, by split_ifs with h0 <;> simp [h0, eq_comm]⟩
  have h0 := (h ν hν).1
  exact ⟨⟨hXW h0.1, hXW h0.2.2.1⟩, fun ν' hν' => ⟨hP (h ν' hν').1, hP (h ν' hν').2⟩⟩

end WalkFamilies
end CoreLean
