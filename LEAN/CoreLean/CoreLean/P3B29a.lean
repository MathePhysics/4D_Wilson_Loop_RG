module

public import CoreLean.P3B27b
public import CoreLean.SFWfReal

@[expose] public section

/-! # `lem:layer-pair`(i), P3B29a: the moved levels and their transports are `G`-valued for a real move

For a gauge field `U` with small plaquettes on the region of a bond of the level `n` and a form `X` which agrees on the
bonds of the region with a form `X_l` with values in `𝔤` and `‖X_l‖_∞ < tL^{-n}`:
* the levels `M^l(e^{iX}U)` take values in `G` on the bonds of the region: they agree there with those of `e^{iX_l}U`
  (`Mpow_local`, `coneB_region_all`), which are `G`-valued by `levels_real_G`;
* the composite transports `W(y, ·)` of the levels lie in `G` (`block_transports_mem_G_region`): on the box of every
  region bond, the level is `e^{iA'}U_l` (`fluct_lieC_from_data`, `‖A'‖ ≤ K_ot`) with the chart level `U_l` (`G`-valued,
  plaquettes `≤ 2α`), so the field equal to the level on the box and to `U_l` elsewhere is `G`-valued with plaquettes
  `≤ 4(e^{K_ot} − 1) + 2α` on the box (`hs_plaq_sub_le`).
* `hs_move_sub_le`, `levels_real_moved`. -/

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension SFLocality

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- A bond of a box moved by `e^{iA'}`: `|e^{iA'}V − V| ≤ e^{b} − 1` for unitary `V` and `‖A'‖ ≤ b`. -/
theorem hs_move_sub_le [NeZero N] (A' : Mat) (V : GLN) (hV : (V : Mat) ∈ unitaryGroup (Fin N) ℂ) {b : ℝ}
    (hA : ‖A'‖ ≤ b) :
    hs (((expU (Complex.I • A') * V : GLN) : Mat) - (V : Mat)) ≤ Real.exp b - 1 := by
  rw [Units.val_mul, expU_val]
  have e : NormedSpace.exp (Complex.I • A') * (V : Mat) - (V : Mat) =
      1 * (NormedSpace.exp (Complex.I • A') - 1) * (V : Mat) := by noncomm_ring
  rw [e, hs_unitary_mul _ _ _ (one_mem _) hV]
  refine (hs_le_opNorm (NeZero.pos N) _).trans
    ((BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • A')).trans ?_)
  gcongr
  rw [norm_smul, Complex.norm_I, one_mul]
  exact hA

/-- A field equal to `V_l` on a set of bonds and to a `G`-valued `U_l` elsewhere, with `|V_l − U_l| ≤ e^b − 1` on the set:
`G`-valued, with plaquettes at most `4(e^b − 1) + a` where those of `U_l` are at most `a`. -/
theorem box_field_real [NeZero N] (G : GaugeGroup N) {n : ℕ} [NeZero n] (Vl Ul : Config N n) (hUl : IsGField G Ul)
    (B : Fin 4 → Site n → Prop) (P : Fin 4 → Fin 4 → Site n → Prop) {a b : ℝ} (hb0 : 0 ≤ b)
    (hV : ∀ ν z, B ν z → Vl ν z ∈ G.carrier ∧ hs (((Vl ν z : GLN) : Mat) - ((Ul ν z : GLN) : Mat)) ≤ Real.exp b - 1)
    (hP : ∀ μ' ν' z, P μ' ν' z → hs (((plaq Ul μ' ν' z : GLN) : Mat) - 1) ≤ a) :
    ∃ U' : Config N n, IsGField G U' ∧ (∀ ν z, B ν z → U' ν z = Vl ν z) ∧
      ∀ μ' ν' z, P μ' ν' z → hs (((plaq U' μ' ν' z : GLN) : Mat) - 1) ≤ 4 * (Real.exp b - 1) + a := by
  classical
  have he0 : 0 ≤ Real.exp b - 1 := by have := Real.add_one_le_exp b; linarith
  let U' : Config N n := fun ν z => if B ν z then Vl ν z else Ul ν z
  have hU'G : IsGField G U' := fun ν z => by
    simp only [U']
    split_ifs with hb
    · exact (hV ν z hb).1
    · exact hUl ν z
  have hbond : ∀ ν z, hs (((U' ν z : GLN) : Mat) - ((Ul ν z : GLN) : Mat)) ≤ Real.exp b - 1 := fun ν z => by
    simp only [U']
    split_ifs with hb
    · exact (hV ν z hb).2
    · rw [sub_self, CoreLean.SupportCont.hs_zero]; exact he0
  refine ⟨U', hU'G, fun ν z hb => if_pos hb, fun μ' ν' z hz => ?_⟩
  have hun : ∀ W ∈ [U' μ' z, U' ν' (z + unit _ μ'), U' μ' (z + unit _ ν'), U' ν' z],
      ((W : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact G.unitary _ (hU'G _ _)
  have hon : ∀ W ∈ [Ul μ' z, Ul ν' (z + unit _ μ'), Ul μ' (z + unit _ ν'), Ul ν' z],
      ((W : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact G.unitary _ (hUl _ _)
  have hp := SupportCont.hs_plaq_sub_le U' Ul μ' ν' z hun hon
  have hsplit : ((plaq U' μ' ν' z : GLN) : Mat) - 1 =
      (((plaq U' μ' ν' z : GLN) : Mat) - ((plaq Ul μ' ν' z : GLN) : Mat)) +
        (((plaq Ul μ' ν' z : GLN) : Mat) - 1) := by abel
  rw [hsplit]
  refine (hs_add_le _ _).trans ?_
  have b1 := hbond μ' z
  have b2 := hbond ν' (z + unit _ μ')
  have b3 := hbond μ' (z + unit _ ν')
  have b4 := hbond ν' z
  have := hP μ' ν' z hz
  linarith

end CoreLean.RetainedRegionalRegularAverages

end
